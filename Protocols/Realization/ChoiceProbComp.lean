/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Aeneas
import VCVio.OracleComp.Constructions.SampleableType.Basic
import Protocols.Realization.RustOracleComp

/-!
# Fault-preserving probability semantics for Aeneas choice trees

Aeneas models operating-system randomness through the choice effect (`ChoiceEffect`), translating
functions that call `rand_core::OsRng` or generic `rand_core::RngCore` methods into interaction
trees of type `ITree (RustEffect ⊕ₑ ChoiceEffect) α`. Aeneas's built-in specification predicate
`Choice.spec` is demonic: a postcondition must hold for every value the environment might return.

This file provides a probabilistic semantics for those trees into `RustOracleComp unifSpec`
(`ExceptT Fault ProbComp`), preserving all panic, divergence, and handler-fault probability mass
without renormalizing:

* `ChoiceHandler`: assigns a (possibly faulting) `RustOracleComp unifSpec β` to each choice request
  `(β, hβ)`.
* `interpretFuel h n t`: fuel-bounded interpreter that turns fuel exhaustion, `.div`, and `.fail e`
  into `Fault` (missing mass).
* `FuelSuffices n t`: inductive fuel bound guaranteeing stabilization (`interpretFuel_stable`) and
  exact two-sided bind composition (`interpretFuel_bind`).
* `choiceProbOutput h t a` and `choicePrFail h t`: fuel-free output and fault probabilities defined
  as monotone limits over fuel, satisfying mass conservation (`choice_mass`) and exact agreement
  with `liftResult` on choice-free `Result.toChoice` computations.
* `ChoiceHandler.Answers`, `IsIdealOsRngHandler`, and `IsFallibleOsRngHandler`: handler
  specifications for Aeneas's `rand_core::os::OsRng` request types (`osU32`, `osU64`, and
  `osFill n` for `9 ≤ n`), with unconditional single-type witnesses (`ChoiceHandler.exists_answers`)
  and a joint witness (`exists_idealOsRngHandler`) parameterized by `Finite rand_core.os.OsError`.

## Scope and limits

* `IsIdealOsRngHandler` idealizes exact uniformity and infallibility of the operating-system
  CSPRNG; `IsFallibleOsRngHandler` tracks `OsError` results and handler faults in `prFail`.
* Aeneas's model of `rand_core::os::OsRng` assumes every OS request eventually returns (it does not
  model indefinite blocking at early boot).
* This file does not model randomness revelation, wall-clock time, or memory zeroization.
-/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive OracleSpec OracleComp ENNReal MeasureTheory

namespace Protocols.Realization

attribute [local implicit_reducible] SumE

/-! ## Local byte and word sampling instances -/

/-- Local uniform sampler for `U8`, definitionally matching `Protocols.PQXDH.Params`. -/
local instance : SampleableType Aeneas.Std.U8 :=
  SampleableType.ofEquiv (α := BitVec 8)
    ⟨fun bv => ⟨bv⟩, fun x => x.bv, fun _ => rfl, fun _ => rfl⟩

/-- Local `Fintype` instance for `U8`, definitionally matching `Protocols.PQXDH.Params`. -/
local instance : Fintype Aeneas.Std.U8 :=
  Fintype.ofEquiv (BitVec 8) ⟨fun bv => ⟨bv⟩, fun x => x.bv, fun _ => rfl, fun _ => rfl⟩

/-- Uniform sampling of a 32-bit unsigned word, through `BitVec 32`. -/
instance : SampleableType Aeneas.Std.U32 :=
  SampleableType.ofEquiv (α := BitVec 32)
    ⟨fun bv => ⟨bv⟩, fun x => x.bv, fun _ => rfl, fun _ => rfl⟩

/-- Uniform sampling of a 64-bit unsigned word, through `BitVec 64`. -/
instance : SampleableType Aeneas.Std.U64 :=
  SampleableType.ofEquiv (α := BitVec 64)
    ⟨fun bv => ⟨bv⟩, fun x => x.bv, fun _ => rfl, fun _ => rfl⟩

/-- The 32-bit unsigned words form a finite type. -/
instance : Fintype Aeneas.Std.U32 :=
  Fintype.ofEquiv (BitVec 32) ⟨fun bv => ⟨bv⟩, fun x => x.bv, fun _ => rfl, fun _ => rfl⟩

/-- The 64-bit unsigned words form a finite type. -/
instance : Fintype Aeneas.Std.U64 :=
  Fintype.ofEquiv (BitVec 64) ⟨fun bv => ⟨bv⟩, fun x => x.bv, fun _ => rfl, fun _ => rfl⟩

/-! ## Choice handlers and fuel-bounded interpretation -/

/-- A probabilistic handler assigning a (possibly faulting) `RustOracleComp unifSpec` distribution
to each `ChoiceEffect` request `(β, hβ)`. Lives in `Type 1` because `ChoiceEffect.Input : Type 1`.
-/
structure ChoiceHandler : Type 1 where
  /-- The distribution sampled for a `choose β` node. -/
  sample : (β : Type) → Nonempty β → RustOracleComp unifSpec β

/-- Fuel-bounded fault-preserving interpreter of an Aeneas choice tree into
`RustOracleComp unifSpec` (`ExceptT Fault ProbComp`):
* fuel `0` and `.div` map to `RustOracleComp.div` (missing mass);
* `.ret a` maps to `pure a`;
* `.vis (.inl (.fail e)) _` maps to `throw (.panic e)` (missing mass);
* `.vis (.inr (.choice β hβ)) k` samples `b ← h.sample β hβ` and continues with fuel `n`. -/
noncomputable def interpretFuel (h : ChoiceHandler) :
    ℕ → {α : Type} → ITree (RustEffect ⊕ₑ ChoiceEffect) α → RustOracleComp unifSpec α
  | 0, _, _ => RustOracleComp.div
  | n + 1, _, t =>
    match t.unfold with
    | .ret a => pure a
    | .div => RustOracleComp.div
    | .vis (.inl (.fail e)) _ => throw (.panic e)
    | .vis (.inr (.choice β hβ)) k => do
        let b ← h.sample β hβ
        interpretFuel h n (k ⟨b⟩)

@[simp] theorem interpretFuel_zero (h : ChoiceHandler) {α : Type}
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) :
    interpretFuel h 0 t = RustOracleComp.div := rfl

@[simp] theorem interpretFuel_ret (h : ChoiceHandler) (n : ℕ) {α : Type} (a : α) :
    interpretFuel h (n + 1) (ITree.ret a) = pure a := by
  simp [interpretFuel]

@[simp] theorem interpretFuel_pure (h : ChoiceHandler) (n : ℕ) {α : Type} (a : α) :
    interpretFuel h (n + 1) (pure a) = pure a := by
  simp [interpretFuel]

@[simp] theorem interpretFuel_div (h : ChoiceHandler) (n : ℕ) {α : Type} :
    interpretFuel h (n + 1) (ITree.div : ITree (RustEffect ⊕ₑ ChoiceEffect) α) =
      RustOracleComp.div := by
  simp [interpretFuel]

@[simp] theorem interpretFuel_fail (h : ChoiceHandler) (n : ℕ) {α : Type} (e : Error)
    (k : PEmpty → ITree (RustEffect ⊕ₑ ChoiceEffect) α) :
    interpretFuel h (n + 1)
      (ITree.vis (E := RustEffect ⊕ₑ ChoiceEffect) (R := α) (.inl (.fail e)) k) =
      throw (.panic e) := by
  simp [interpretFuel]

@[simp] theorem interpretFuel_choice (h : ChoiceHandler) (n : ℕ) {α : Type}
    (β : Type) (hβ : Nonempty β) (k : ULift β → ITree (RustEffect ⊕ₑ ChoiceEffect) α) :
    interpretFuel h (n + 1)
      (ITree.vis (E := RustEffect ⊕ₑ ChoiceEffect) (.inr (.choice β hβ)) k) =
      h.sample β hβ >>= fun b => interpretFuel h n (k ⟨b⟩) := by
  simp [interpretFuel]

@[simp] theorem interpretFuel_choose (h : ChoiceHandler) (n : ℕ) (β : Type) [hβ : Nonempty β] :
    interpretFuel h (n + 2) (choose β : ITree (RustEffect ⊕ₑ ChoiceEffect) β) =
      h.sample β hβ := by
  rw [choose_eq_vis, interpretFuel_choice]
  simp

/-! ## Fuel monotonicity and fuel-free limits -/

private theorem interpretFuel_evalDist_measure_mono (h : ChoiceHandler) {α : Type}
    [MeasurableSpace α] (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α)
    {m n : ℕ} (hmn : m ≤ n) :
    evalDist (interpretFuel h m t) ≤ evalDist (interpretFuel h n t) := by
  induction m generalizing n t with
  | zero =>
    simp only [interpretFuel_zero, RustOracleComp.div, ExceptT.evalDist_throw]
    exact Measure.zero_le _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ k =>
      cases t using ITree.cases with
      | ret a =>
        simp only [interpretFuel_pure]
        exact le_rfl
      | div =>
        simp only [interpretFuel_div]
        exact le_rfl
      | vis i cont =>
        cases i with
        | inl e =>
          cases e with
          | fail err =>
            simp only [interpretFuel_fail]
            exact le_rfl
        | inr c =>
          cases c with
          | choice β hβ =>
            simp only [interpretFuel_choice]
            exact evalDist_bind_le_of_le le_rfl
              (fun b => ih (cont ⟨b⟩) (Nat.le_of_succ_le_succ hmn))

/-- Monotonicity in fuel: extra fuel can only replace `div` leaves with further computation, so
the output probability of every event is monotone non-decreasing in the fuel bound. -/
theorem interpretFuel_evalDist_mono (h : ChoiceHandler) {α : Type}
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) (S : Set α) [MeasurableSpace α]
    {m n : ℕ} (hmn : m ≤ n) :
    rustRuntime.evalDist (interpretFuel h m t) S ≤
      rustRuntime.evalDist (interpretFuel h n t) S :=
  Measure.le_iff'.mp (interpretFuel_evalDist_measure_mono h t hmn) S

/-- Antitonicity of `prFail` in fuel: more fuel can only decrease missing mass. -/
theorem interpretFuel_prFail_anti (h : ChoiceHandler) {α : Type}
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) [MeasurableSpace α]
    {m n : ℕ} (hmn : m ≤ n) :
    rustRuntime.prFail (interpretFuel h n t) ≤ rustRuntime.prFail (interpretFuel h m t) :=
  tsub_le_tsub_left (interpretFuel_evalDist_mono h t Set.univ hmn) 1

/-- Fuel-free output probability of `a` (supremum over fuel `n`), keeping all panic, divergence,
and handler-fault mass as missing probability mass. -/
noncomputable def choiceProbOutput (h : ChoiceHandler) {α : Type}
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) (a : α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  ⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) {a}

/-- Fuel-free fault probability (infimum of `prFail` over fuel `n`): exact probability of panic,
divergence, or handler fault. -/
noncomputable def choicePrFail (h : ChoiceHandler) {α : Type}
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  ⨅ n : ℕ, rustRuntime.prFail (interpretFuel h n t)

/-! ## Finite fuel sufficiency, stabilization, and bind -/

/-- `FuelSuffices n t` means fuel `n` reaches every terminal leaf (`.ret`, `.div`, `.fail`) of
`t` without exhausting fuel. Fuel `0` never suffices; terminal nodes require at least `1`; each
choice node requires `n + 1` whenever every continuation satisfies `FuelSuffices n`. -/
inductive FuelSuffices : ℕ → {α : Type} → ITree (RustEffect ⊕ₑ ChoiceEffect) α → Prop where
  | ret {α : Type} (n : ℕ) (a : α) : FuelSuffices (n + 1) (ITree.ret a)
  | div {α : Type} (n : ℕ) : FuelSuffices (n + 1) (ITree.div : ITree (RustEffect ⊕ₑ ChoiceEffect) α)
  | fail {α : Type} (n : ℕ) (e : Error) (k) :
      FuelSuffices (n + 1) (ITree.vis (E := RustEffect ⊕ₑ ChoiceEffect) (R := α) (.inl (.fail e)) k)
  | choice {α : Type} (n : ℕ) (β : Type) (hβ : Nonempty β)
      (k : ULift β → ITree (RustEffect ⊕ₑ ChoiceEffect) α) :
      (∀ b, FuelSuffices n (k b)) →
      FuelSuffices (n + 1) (ITree.vis (E := RustEffect ⊕ₑ ChoiceEffect) (.inr (.choice β hβ)) k)

/-- `FuelSuffices` is upward closed in the fuel bound. -/
theorem FuelSuffices.mono {α : Type} {n m : ℕ} {t : ITree (RustEffect ⊕ₑ ChoiceEffect) α}
    (ht : FuelSuffices n t) (hnm : n ≤ m) : FuelSuffices m t := by
  induction ht generalizing m with
  | ret n a =>
    cases m with
    | zero => omega
    | succ m' => exact .ret m' a
  | div n =>
    cases m with
    | zero => omega
    | succ m' => exact .div m'
  | fail n e k =>
    cases m with
    | zero => omega
    | succ m' => exact .fail m' e k
  | choice n β hβ k _ ih =>
    cases m with
    | zero => omega
    | succ m' => exact .choice m' β hβ k (fun b => ih b (Nat.le_of_succ_le_succ hnm))

/-- Any choice-free `Result.toChoice` computation needs only fuel `n + 1`. -/
theorem FuelSuffices.of_toChoice {α : Type} (n : ℕ) (r : Result α) :
    FuelSuffices (n + 1) r.toChoice := by
  cases r using Result.cases with
  | ret a =>
    rw [Result.toChoice_ok, ITree.pure_eq_ret]
    exact .ret n a
  | div =>
    rw [Result.toChoice_div]
    exact .div n
  | vis i k =>
    cases i with
    | fail e =>
      have hk : Result.vis (.fail e) k = (Result.fail e : Result α) := by
        rw [Result.fail_eq_vis]
        congr 1
        funext x
        exact x.elim
      rw [hk, Result.toChoice_fail]
      exact .fail n e _

/-- A single `choose β` node needs fuel `n + 2`. -/
theorem FuelSuffices.choose (n : ℕ) (β : Type) [hβ : Nonempty β] :
    FuelSuffices (n + 2) (Aeneas.Std.choose β : ITree (RustEffect ⊕ₑ ChoiceEffect) β) := by
  rw [choose_eq_vis]
  exact .choice (n + 1) β hβ _ (fun b => .ret n b.down)

/-- `FuelSuffices` composes additively under `ITree.bind`. -/
theorem FuelSuffices.bind {α β : Type} {n₁ n₂ : ℕ}
    {t : ITree (RustEffect ⊕ₑ ChoiceEffect) α} {k : α → ITree (RustEffect ⊕ₑ ChoiceEffect) β}
    (ht : FuelSuffices n₁ t) (hk : ∀ a, FuelSuffices n₂ (k a)) :
    FuelSuffices (n₁ + n₂) (ITree.bind t k) := by
  induction ht with
  | ret n a =>
    rw [itree_ret_bind]
    exact (hk a).mono (by omega)
  | div n =>
    rw [itree_div_bind, Nat.succ_add]
    exact .div (n + n₂)
  | fail n e f =>
    rw [itree_vis_bind, Nat.succ_add]
    exact .fail (n + n₂) e _
  | choice n γ hγ f _ ih =>
    rw [itree_vis_bind, Nat.succ_add]
    exact .choice (n + n₂) γ hγ _ (fun b => ih b hk)

/-- Once fuel suffices for `t`, adding further fuel leaves `interpretFuel` unchanged. -/
theorem interpretFuel_stable (h : ChoiceHandler) {α : Type} {n : ℕ}
    {t : ITree (RustEffect ⊕ₑ ChoiceEffect) α} (ht : FuelSuffices n t) :
    ∀ m, n ≤ m → interpretFuel h m t = interpretFuel h n t := by
  induction ht with
  | ret n a =>
    intro m hnm
    cases m with
    | zero => omega
    | succ m' => simp
  | div n =>
    intro m hnm
    cases m with
    | zero => omega
    | succ m' => simp
  | fail n e k =>
    intro m hnm
    cases m with
    | zero => omega
    | succ m' => simp
  | choice n β hβ k _ ih =>
    intro m hnm
    cases m with
    | zero => omega
    | succ m' =>
      simp only [interpretFuel_choice]
      congr 1
      funext b
      exact ih ⟨b⟩ m' (Nat.le_of_succ_le_succ hnm)

/-- On a tree with sufficient fuel `n`, `choiceProbOutput` equals the fuel-`n` distribution. -/
theorem choiceProbOutput_eq_of_fuelSuffices (h : ChoiceHandler) {α : Type} {n : ℕ}
    {t : ITree (RustEffect ⊕ₑ ChoiceEffect) α} (ht : FuelSuffices n t) (a : α) :
    letI : MeasurableSpace α := ⊤
    choiceProbOutput h t a = rustRuntime.evalDist (interpretFuel h n t) {a} := by
  let _ : MeasurableSpace α := ⊤
  unfold choiceProbOutput
  apply le_antisymm
  · refine iSup_le fun m => ?_
    rcases le_total m n with hmn | hnm
    · exact interpretFuel_evalDist_mono h t {a} hmn
    · rw [interpretFuel_stable h ht m hnm]
  · exact le_iSup (fun m => rustRuntime.evalDist (interpretFuel h m t) {a}) n

/-- On a tree with sufficient fuel `n`, `choicePrFail` equals the fuel-`n` fault probability. -/
theorem choicePrFail_eq_of_fuelSuffices (h : ChoiceHandler) {α : Type} {n : ℕ}
    {t : ITree (RustEffect ⊕ₑ ChoiceEffect) α} (ht : FuelSuffices n t) :
    letI : MeasurableSpace α := ⊤
    choicePrFail h t = rustRuntime.prFail (interpretFuel h n t) := by
  let _ : MeasurableSpace α := ⊤
  unfold choicePrFail
  apply le_antisymm
  · exact iInf_le (fun m => rustRuntime.prFail (interpretFuel h m t)) n
  · refine le_iInf fun m => ?_
    rcases le_total m n with hmn | hnm
    · exact interpretFuel_prFail_anti h t hmn
    · rw [interpretFuel_stable h ht m hnm]

/-- Exact bind composition for bounded-depth choice trees: requires sufficient fuel on both the
prefix `t` and every continuation `k a`. -/
theorem interpretFuel_bind (h : ChoiceHandler) {α β : Type}
    {t : ITree (RustEffect ⊕ₑ ChoiceEffect) α} (k : α → ITree (RustEffect ⊕ₑ ChoiceEffect) β)
    {n₁ : ℕ} (n₂ : ℕ) (ht : FuelSuffices n₁ t) (hk : ∀ a, FuelSuffices n₂ (k a)) :
    interpretFuel h (n₁ + n₂) (ITree.bind t k) =
      (interpretFuel h n₁ t) >>= fun a => interpretFuel h n₂ (k a) := by
  induction ht with
  | ret n a =>
    rw [itree_ret_bind, interpretFuel_ret, pure_bind]
    exact interpretFuel_stable h (hk a) (n + 1 + n₂) (by omega)
  | div n =>
    rw [itree_div_bind, Nat.succ_add, interpretFuel_div, interpretFuel_div]
    rfl
  | fail n e f =>
    rw [itree_vis_bind, Nat.succ_add, interpretFuel_fail, interpretFuel_fail]
    rfl
  | choice n γ hγ f _ ih =>
    rw [itree_vis_bind, Nat.succ_add, interpretFuel_choice, interpretFuel_choice, bind_assoc]
    congr 1
    funext b
    exact ih ⟨b⟩ k hk

/-! ## Agreement with `liftResult` on choice-free computations -/

/-- Exact syntactic agreement with `liftResult` on choice-free code (`Result.toChoice`),
for every handler `h` and every fuel `n + 1`. -/
theorem interpretFuel_toChoice (h : ChoiceHandler) (n : ℕ) {α : Type} (r : Result α) :
    interpretFuel h (n + 1) r.toChoice = liftResult r := by
  cases r using Result.cases with
  | ret a =>
    rw [Result.toChoice_ok, interpretFuel_pure, liftResult_ok]
  | div =>
    rw [Result.toChoice_div, interpretFuel_div, liftResult_div]
  | vis i k =>
    cases i with
    | fail e =>
      have hk : Result.vis (.fail e) k = (Result.fail e : Result α) := by
        rw [Result.fail_eq_vis]
        congr 1
        funext x
        exact x.elim
      rw [hk, Result.toChoice_fail, interpretFuel_fail, liftResult_fail]

/-- Sequencing a choice-free `Result` before a choice tree consumes no extra fuel. -/
theorem interpretFuel_toChoice_bind (h : ChoiceHandler) (n : ℕ) {α β : Type} (r : Result α)
    (k : α → ITree (RustEffect ⊕ₑ ChoiceEffect) β) :
    interpretFuel h (n + 1) (ITree.bind r.toChoice k) =
      liftResult r >>= fun a => interpretFuel h (n + 1) (k a) := by
  cases r using Result.cases with
  | ret a =>
    rw [Result.toChoice_ok, ITree.pure_eq_ret, itree_ret_bind, liftResult_ok, pure_bind]
  | div =>
    rw [Result.toChoice_div, itree_div_bind, interpretFuel_div, liftResult_div]
    rfl
  | vis i f =>
    cases i with
    | fail e =>
      have hf : Result.vis (.fail e) f = (Result.fail e : Result α) := by
        rw [Result.fail_eq_vis]
        congr 1
        funext x
        exact x.elim
      rw [hf, Result.toChoice_fail_bind, Result.toChoice_fail, interpretFuel_fail, liftResult_fail]
      rfl

/-- Fuel-free output probability agrees with `liftResult` on choice-free code. -/
theorem choiceProbOutput_toChoice (h : ChoiceHandler) {α : Type} (r : Result α) (a : α) :
    letI : MeasurableSpace α := ⊤
    choiceProbOutput h r.toChoice a = rustRuntime.evalDist (liftResult r) {a} := by
  let _ : MeasurableSpace α := ⊤
  rw [choiceProbOutput_eq_of_fuelSuffices h (FuelSuffices.of_toChoice 0 r) a,
    interpretFuel_toChoice h 0 r]

/-- Fuel-free fault probability agrees with `liftResult` on choice-free code. -/
theorem choicePrFail_toChoice (h : ChoiceHandler) {α : Type} (r : Result α) :
    letI : MeasurableSpace α := ⊤
    choicePrFail h r.toChoice = rustRuntime.prFail (liftResult r) := by
  let _ : MeasurableSpace α := ⊤
  rw [choicePrFail_eq_of_fuelSuffices h (FuelSuffices.of_toChoice 0 r),
    interpretFuel_toChoice h 0 r]

/-! ## Mass conservation and unrestricted fuel-free bind -/

/-- Mass conservation: the output probabilities and the fault probability sum to `1`. No fault
mass is ever discarded or renormalized away. -/
theorem choice_mass (h : ChoiceHandler) {α : Type} [Countable α]
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) :
    (∑' a, choiceProbOutput h t a) + choicePrFail h t = 1 := by
  let _ : MeasurableSpace α := ⊤
  have htsum_univ : ∀ n : ℕ,
      (∑' a : α, rustRuntime.evalDist (interpretFuel h n t) {a}) =
        rustRuntime.evalDist (interpretFuel h n t) Set.univ := by
    intro n
    have huniv : (⋃ a : α, ({a} : Set α)) = Set.univ := by
      ext x
      simp
    have hdisj : Pairwise (Function.onFun Disjoint fun a : α => ({a} : Set α)) := by
      intro a b hab
      exact Set.disjoint_singleton.mpr hab
    rw [← huniv, measure_iUnion hdisj (fun _ => MeasurableSet.of_discrete)]
  have hmono : Monotone fun n : ℕ => fun a : α =>
      rustRuntime.evalDist (interpretFuel h n t) {a} :=
    fun m n hmn a => interpretFuel_evalDist_mono h t {a} hmn
  have hsum_iSup :
      (∑' a : α, choiceProbOutput h t a) =
        ⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) Set.univ := by
    simp only [choiceProbOutput]
    calc
      (∑' a : α, ⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) {a})
          = ∫⁻ a, (⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) {a}) ∂Measure.count := by
            rw [lintegral_count]
      _ = ⨆ n : ℕ, ∫⁻ a, rustRuntime.evalDist (interpretFuel h n t) {a} ∂Measure.count :=
            lintegral_iSup (fun _ => Measurable.of_discrete) hmono
      _ = ⨆ n : ℕ, ∑' a : α, rustRuntime.evalDist (interpretFuel h n t) {a} := by
            simp_rw [lintegral_count]
      _ = ⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) Set.univ := by
            simp_rw [htsum_univ]
  have hle_one : (⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) Set.univ) ≤ 1 :=
    iSup_le fun n => evalDist_apply_univ_le_one (interpretFuel h n t)
  have hfail_eq :
      choicePrFail h t =
        1 - ⨆ n : ℕ, rustRuntime.evalDist (interpretFuel h n t) Set.univ := by
    unfold choicePrFail
    apply le_antisymm
    · refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hle_one) ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun n => ?_
      calc
        (⨅ m : ℕ, rustRuntime.prFail (interpretFuel h m t)) +
            rustRuntime.evalDist (interpretFuel h n t) Set.univ
            ≤ rustRuntime.prFail (interpretFuel h n t) +
                rustRuntime.evalDist (interpretFuel h n t) Set.univ :=
              add_le_add_left (iInf_le _ n) _
        _ = 1 := tsub_add_cancel_of_le (evalDist_apply_univ_le_one (interpretFuel h n t))
    · refine le_iInf fun n => ?_
      exact tsub_le_tsub_left
        (le_iSup (fun m => rustRuntime.evalDist (interpretFuel h m t) Set.univ) n) 1
  rw [hsum_iSup, hfail_eq, add_tsub_cancel_of_le hle_one]

/-- Unrestricted fuel-free bind law for `choiceProbOutput`.
Proof deferred: combine two-sided finite-fuel approximation inequalities on `ITree.bind` with
`interpretFuel_evalDist_mono`, `ENNReal.iSup_mul`, and monotone convergence (`tsum_iSup`). -/
theorem choiceProbOutput_bind (h : ChoiceHandler) {α β : Type} [Countable α]
    (t : ITree (RustEffect ⊕ₑ ChoiceEffect) α) (k : α → ITree (RustEffect ⊕ₑ ChoiceEffect) β)
    (b : β) :
    choiceProbOutput h (ITree.bind t k) b =
      ∑' a : α, choiceProbOutput h t a * choiceProbOutput h (k a) b := by
  sorry

/-! ## `OsRng` handler specifications and satisfiability witnesses -/

/-- Distribution-level specification that handler `h` answers requests of type `β` with the same
output measure as `c : ProbComp β` (and hence with zero fault mass on `β`). -/
def ChoiceHandler.Answers (h : ChoiceHandler) (β : Type) (c : ProbComp β) : Prop :=
  letI : MeasurableSpace β := ⊤
  ∀ hne : Nonempty β, rustRuntime.evalDist (h.sample β hne) = evalDist c

/-- Unconditional single-type satisfiability witness: for any type `β` and `ProbComp β`, there
exists a handler answering `β` with `c`. -/
theorem ChoiceHandler.exists_answers (β : Type) (c : ProbComp β) :
    ∃ h : ChoiceHandler, h.Answers β c := by
  classical
  refine ⟨⟨fun γ hγ =>
    if hEq : β = γ then
      hEq ▸ (liftM c : RustOracleComp unifSpec β)
    else
      pure (Classical.choice hγ)⟩, ?_⟩
  intro hne
  let _ : MeasurableSpace β := ⊤
  change evalDist (if hEq : β = β then hEq ▸ (liftM c : RustOracleComp unifSpec β)
    else pure (Classical.choice hne)) = evalDist c
  rw [dite_eq_left_of_eq_true (eq_true rfl), ExceptT.evalDist_liftM]

/-- Specification of an ideal (infallible, uniform) handler for Aeneas's `rand_core::os::OsRng`
choice requests: `try_next_u32`, `try_next_u64`, and `try_fill_bytes` for cryptographic buffer
lengths `9 ≤ n` (covering 16-, 32-, and 64-byte draws). Exact uniformity and infallibility are
idealizations of the operating-system CSPRNG. -/
structure IsIdealOsRngHandler (h : ChoiceHandler) : Prop where
  /-- `try_next_u32` returns `.Ok` of a uniform `U32`. -/
  osU32 : h.Answers (core.result.Result U32 rand_core.os.OsError)
    (core.result.Result.Ok <$> ($ᵗ U32))
  /-- `try_next_u64` returns `.Ok` of a uniform `U64`. -/
  osU64 : h.Answers (core.result.Result U64 rand_core.os.OsError)
    (core.result.Result.Ok <$> ($ᵗ U64))
  /-- `try_fill_bytes` for `9 ≤ n` returns `.Ok ()` paired with a uniform `Vector U8 n`. -/
  osFill : ∀ (n : ℕ), 9 ≤ n →
    h.Answers (core.result.Result Unit rand_core.os.OsError × Vector U8 n)
      ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 n)))

/-- Specification of a fallible `OsRng` handler whose per-request OS error plus handler-fault
probability is bounded by `p` on `try_next_u32`, `try_next_u64`, and `try_fill_bytes` (`9 ≤ n`).
Models `OsRng.unwrap_err()` panics and handler faults explicitly as missing mass without assuming
uniformity. -/
structure IsFallibleOsRngHandler (h : ChoiceHandler) (p : ℝ≥0∞) : Prop where
  /-- Error + fault bound on `try_next_u32`. -/
  osU32 :
    letI : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
    ∀ hne,
      rustRuntime.evalDist (h.sample (core.result.Result U32 rand_core.os.OsError) hne)
        { x | ∃ e, x = .Err e } +
      rustRuntime.prFail (h.sample (core.result.Result U32 rand_core.os.OsError) hne) ≤ p
  /-- Error + fault bound on `try_next_u64`. -/
  osU64 :
    letI : MeasurableSpace (core.result.Result U64 rand_core.os.OsError) := ⊤
    ∀ hne,
      rustRuntime.evalDist (h.sample (core.result.Result U64 rand_core.os.OsError) hne)
        { x | ∃ e, x = .Err e } +
      rustRuntime.prFail (h.sample (core.result.Result U64 rand_core.os.OsError) hne) ≤ p
  /-- Error + fault bound on `try_fill_bytes` for `9 ≤ n`. -/
  osFill : ∀ (n : ℕ), 9 ≤ n →
    letI : MeasurableSpace (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := ⊤
    ∀ hne,
      rustRuntime.evalDist
        (h.sample (core.result.Result Unit rand_core.os.OsError × Vector U8 n) hne)
        { x | ∃ e, x.1 = .Err e } +
      rustRuntime.prFail
        (h.sample (core.result.Result Unit rand_core.os.OsError × Vector U8 n) hne) ≤ p

/-- Every ideal `OsRng` handler is fallible with failure bound `0`. -/
theorem IsIdealOsRngHandler.isFallible {h : ChoiceHandler} (hh : IsIdealOsRngHandler h) :
    IsFallibleOsRngHandler h 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    let _ : MeasurableSpace U32 := ⊤
    let _ : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
    have heq := hh.osU32 hne
    have hfail : rustRuntime.prFail (h.sample _ hne) = 0 := by
      change 1 - rustRuntime.evalDist (h.sample _ hne) Set.univ = 0
      rw [heq, measure_univ, tsub_self]
    have herr : rustRuntime.evalDist (h.sample _ hne) { x | ∃ e, x = .Err e } = 0 := by
      rw [heq, evalDist_map_of_discrete, Measure.map_apply Measurable.of_discrete
        MeasurableSet.of_discrete]
      have hemp : (core.result.Result.Ok ⁻¹' { x : core.result.Result U32 rand_core.os.OsError |
          ∃ e, x = .Err e }) = ∅ := by
        ext x
        simp
      rw [hemp, measure_empty]
    simp [herr, hfail]
  · intro hne
    let _ : MeasurableSpace U64 := ⊤
    let _ : MeasurableSpace (core.result.Result U64 rand_core.os.OsError) := ⊤
    have heq := hh.osU64 hne
    have hfail : rustRuntime.prFail (h.sample _ hne) = 0 := by
      change 1 - rustRuntime.evalDist (h.sample _ hne) Set.univ = 0
      rw [heq, measure_univ, tsub_self]
    have herr : rustRuntime.evalDist (h.sample _ hne) { x | ∃ e, x = .Err e } = 0 := by
      rw [heq, evalDist_map_of_discrete, Measure.map_apply Measurable.of_discrete
        MeasurableSet.of_discrete]
      have hemp : (core.result.Result.Ok ⁻¹' { x : core.result.Result U64 rand_core.os.OsError |
          ∃ e, x = .Err e }) = ∅ := by
        ext x
        simp
      rw [hemp, measure_empty]
    simp [herr, hfail]
  · intro n hn hne
    let _ : MeasurableSpace (Vector U8 n) := ⊤
    let _ : MeasurableSpace (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := ⊤
    have heq := hh.osFill n hn hne
    have hfail : rustRuntime.prFail (h.sample _ hne) = 0 := by
      change 1 - rustRuntime.evalDist (h.sample _ hne) Set.univ = 0
      rw [heq, measure_univ, tsub_self]
    have herr : rustRuntime.evalDist (h.sample _ hne) { x | ∃ e, x.1 = .Err e } = 0 := by
      rw [heq, evalDist_map_of_discrete, Measure.map_apply Measurable.of_discrete
        MeasurableSet.of_discrete]
      have hemp : ((fun v : Vector U8 n =>
          ((core.result.Result.Ok () : core.result.Result Unit rand_core.os.OsError), v)) ⁻¹'
          { x | ∃ e, x.1 = .Err e }) = ∅ := by
        ext x
        simp
      rw [hemp, measure_empty]
    simp [herr, hfail]

/-- Monotonicity of `IsFallibleOsRngHandler` in the failure bound `p`. -/
theorem IsFallibleOsRngHandler.mono {h : ChoiceHandler} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hh : IsFallibleOsRngHandler h p) : IsFallibleOsRngHandler h q :=
  ⟨fun hne => (hh.osU32 hne).trans hpq,
   fun hne => (hh.osU64 hne).trans hpq,
   fun n hn hne => (hh.osFill n hn hne).trans hpq⟩

/-! ## Cardinality separation and joint `OsRng` witness -/

private def coreResultEquivSum (α β : Type) : core.result.Result α β ≃ α ⊕ β where
  toFun
    | .Ok a => .inl a
    | .Err e => .inr e
  invFun
    | .inl a => .Ok a
    | .inr e => .Err e
  left_inv
    | .Ok _ => rfl
    | .Err _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

private theorem natCard_u32 : Nat.card U32 = 2 ^ 32 := by
  rw [Nat.card_eq_fintype_card]
  have e : U32 ≃ BitVec 32 := ⟨fun x => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_bitVec]

private theorem natCard_u64 : Nat.card U64 = 2 ^ 64 := by
  rw [Nat.card_eq_fintype_card]
  have e : U64 ≃ BitVec 64 := ⟨fun x => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_bitVec]

private theorem natCard_vecU8 (n : ℕ) : Nat.card (Vector U8 n) = 2 ^ (8 * n) := by
  rw [Nat.card_eq_fintype_card]
  have eU8 : U8 ≃ BitVec 8 := ⟨fun x => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩
  have hU8 : Fintype.card U8 = 2 ^ 8 := by rw [Fintype.card_congr eU8, Fintype.card_bitVec]
  rw [Fintype.card_congr (arrayVectorEquivFin U8 n), Fintype.card_fun, Fintype.card_fin, hU8,
    ← pow_mul]

private theorem natCard_osResult {α : Type} [Finite α] (hFin : Finite rand_core.os.OsError) :
    Nat.card (core.result.Result α rand_core.os.OsError) =
      Nat.card α + Nat.card rand_core.os.OsError := by
  rw [Nat.card_congr (coreResultEquivSum α rand_core.os.OsError), Nat.card_sum]

private theorem natCard_osFill (n : ℕ) (hFin : Finite rand_core.os.OsError) :
    Nat.card (core.result.Result Unit rand_core.os.OsError × Vector U8 n) =
      (1 + Nat.card rand_core.os.OsError) * 2 ^ (8 * n) := by
  rw [Nat.card_prod, natCard_osResult hFin, Nat.card_unique, natCard_vecU8]

/-- Joint satisfiability witness for `IsIdealOsRngHandler`: whenever the outside-crate error type
`rand_core.os.OsError` is finite (matching Rust's `NonZeroU32`-backed `OsError`), `Nat.card`
separates `Result U32 OsError`, `Result U64 OsError`, and `Result Unit OsError × Vector U8 n` for
all `9 ≤ n`, yielding a single handler satisfying all three ideal specifications simultaneously. -/
theorem exists_idealOsRngHandler (hFin : Finite rand_core.os.OsError) :
    ∃ h : ChoiceHandler, IsIdealOsRngHandler h := by
  classical
  have hk_pos : 0 < Nat.card rand_core.os.OsError := Nat.card_pos
  have h32_ne_64 :
      core.result.Result U32 rand_core.os.OsError ≠
        core.result.Result U64 rand_core.os.OsError := by
    intro hEq
    have hc := congrArg Nat.card hEq
    rw [natCard_osResult hFin, natCard_osResult hFin, natCard_u32, natCard_u64] at hc
    omega
  have h64_lt_fill : ∀ n : ℕ, 9 ≤ n →
      Nat.card (core.result.Result U64 rand_core.os.OsError) <
        Nat.card (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := by
    intro n hn
    rw [natCard_osResult hFin, natCard_u64, natCard_osFill n hFin]
    have hpow : 2 ^ 72 ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (1 + Nat.card rand_core.os.OsError) * 2 ^ 72 ≤
        (1 + Nat.card rand_core.os.OsError) * 2 ^ (8 * n) :=
      Nat.mul_le_mul_left _ hpow
    have hlt : 2 ^ 64 + Nat.card rand_core.os.OsError <
        (1 + Nat.card rand_core.os.OsError) * 2 ^ 72 := by
      have : 2 ^ 64 < 2 ^ 72 := Nat.pow_lt_pow_right (by omega) (by omega)
      nlinarith
    exact lt_of_lt_of_le hlt hmul
  have h32_ne_fill : ∀ n : ℕ, 9 ≤ n →
      core.result.Result U32 rand_core.os.OsError ≠
        (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := by
    intro n hn hEq
    have hc := congrArg Nat.card hEq
    have hlt := h64_lt_fill n hn
    rw [natCard_osResult hFin, natCard_u64] at hlt
    rw [natCard_osResult hFin, natCard_u32] at hc
    omega
  have h64_ne_fill : ∀ n : ℕ, 9 ≤ n →
      core.result.Result U64 rand_core.os.OsError ≠
        (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := by
    intro n hn hEq
    exact ne_of_lt (h64_lt_fill n hn) (congrArg Nat.card hEq)
  have hfill_inj : ∀ {n m : ℕ},
      (core.result.Result Unit rand_core.os.OsError × Vector U8 n) =
        (core.result.Result Unit rand_core.os.OsError × Vector U8 m) → n = m := by
    intro n m hEq
    have hc := congrArg Nat.card hEq
    rw [natCard_osFill n hFin, natCard_osFill m hFin] at hc
    have hpow := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + Nat.card rand_core.os.OsError) hc
    have hexp : 8 * n = 8 * m := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
    omega
  let h : ChoiceHandler := ⟨fun β hβ =>
    if h32 : β = core.result.Result U32 rand_core.os.OsError then
      h32 ▸ liftM (core.result.Result.Ok <$> ($ᵗ U32))
    else if h64 : β = core.result.Result U64 rand_core.os.OsError then
      h64 ▸ liftM (core.result.Result.Ok <$> ($ᵗ U64))
    else if hF : ∃ n : ℕ, 9 ≤ n ∧
        β = (core.result.Result Unit rand_core.os.OsError × Vector U8 n) then
      let n := Classical.choose hF
      let hn := Classical.choose_spec hF
      hn.2 ▸ liftM ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 n)))
    else
      pure (Classical.choice hβ)⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · intro hne
    let _ : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
    have hs : h.sample (core.result.Result U32 rand_core.os.OsError) hne =
        liftM (core.result.Result.Ok <$> ($ᵗ U32)) := by
      dsimp only [h]
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    change evalDist (h.sample _ hne) = _
    rw [hs, ExceptT.evalDist_liftM]
  · intro hne
    let _ : MeasurableSpace (core.result.Result U64 rand_core.os.OsError) := ⊤
    have hs : h.sample (core.result.Result U64 rand_core.os.OsError) hne =
        liftM (core.result.Result.Ok <$> ($ᵗ U64)) := by
      dsimp only [h]
      rw [dite_eq_right_of_eq_false (eq_false (Ne.symm h32_ne_64)),
        dite_eq_left_of_eq_true (eq_true rfl)]
    change evalDist (h.sample _ hne) = _
    rw [hs, ExceptT.evalDist_liftM]
  · intro n hn hne
    let _ : MeasurableSpace (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := ⊤
    have hex : ∃ m : ℕ, 9 ≤ m ∧
        (core.result.Result Unit rand_core.os.OsError × Vector U8 n) =
          (core.result.Result Unit rand_core.os.OsError × Vector U8 m) :=
      ⟨n, hn, rfl⟩
    have hcast : ∀ {m : ℕ}
        (heq : (core.result.Result Unit rand_core.os.OsError × Vector U8 n) =
          (core.result.Result Unit rand_core.os.OsError × Vector U8 m)),
        (heq ▸ (liftM ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 m))) :
          RustOracleComp unifSpec (core.result.Result Unit rand_core.os.OsError × Vector U8 m))) =
        liftM ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 n))) := by
      intro m heq
      cases hfill_inj heq
      rfl
    have hs : h.sample (core.result.Result Unit rand_core.os.OsError × Vector U8 n) hne =
        liftM ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 n))) := by
      dsimp only [h]
      rw [dite_eq_right_of_eq_false (eq_false (Ne.symm (h32_ne_fill n hn))),
        dite_eq_right_of_eq_false (eq_false (Ne.symm (h64_ne_fill n hn))),
        dite_eq_left_of_eq_true (eq_true hex)]
      exact hcast (Classical.choose_spec hex).2
    change evalDist (h.sample _ hne) = _
    rw [hs, ExceptT.evalDist_liftM]

end Protocols.Realization
