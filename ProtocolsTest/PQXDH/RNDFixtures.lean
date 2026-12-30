/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.ChoiceProbComp
import Protocols.PQXDH.Security.ChoiceDraws

/-!
# Fixtures for fault-preserving choice-tree probability semantics

Zero-`sorry` fixtures checking:
* unconditional single-type handler witnesses (`ChoiceHandler.exists_answers`);
* conditional joint satisfiability (`exists_idealOsRngHandler` under `Finite rand_core.os.OsError`);
* nontrivial fallible handler satisfiability at `p = 1 / 256` with non-trivial schedule bound
  `33 / 256 < 1 / 2` on `[true]`;
* exact agreement with `liftResult` on `ok`, `fail`, and `div` (including fuel-zero fault mass);
* half-fault choice control (`output = 1 / 2`, `prFail = 1 / 2`, no renormalization);
* unused-draw fault preservation (an ignored faulting OS draw still propagates `prFail = 1`);
* two-equal-draws independence (`Pr[x = y] = 1 / 2^32 < 1` on two `UnwrapErr.next_u32` calls on
  `()`) contrasted with a collapsed single-draw control (`Pr[x = x] = 1`);
* non-vacuous completion of a nonempty `choiceDrawSchedule` (`[false]`).
-/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive OracleSpec OracleComp ENNReal MeasureTheory
  ProbabilityTheory
open Protocols.Realization Protocols.PQXDH

namespace Protocols.PQXDH.RNDFixtures

attribute [local implicit_reducible] SumE

/-! ## Helper lemmas on `osRngUnwrapCore` -/

private theorem osRngUnwrapCore_next_u32_eq :
    osRngUnwrapCore.next_u32 () =
      ITree.bind (Aeneas.Std.choose (core.result.Result U32 rand_core.os.OsError)) fun r =>
        match r with
        | .Ok x => ITree.ret (x, ())
        | .Err _ => (Result.fail .panic : Result (U32 × Unit)).toChoice := by
  change rand_core.UnwrapErr.next_u32 osRngTryCore () = _
  unfold rand_core.UnwrapErr.next_u32 osRngTryCore rand_core.os.OsRng.try_next_u32
  simp only [Choice.bind_assoc, ITree.pure_eq_ret, itree_ret_bind]
  congr 1
  funext r
  cases r <;> rfl

private theorem fuelSuffices_osRng_next_u32 :
    FuelSuffices 2 (osRngUnwrapCore.next_u32 ()) := by
  rw [osRngUnwrapCore_next_u32_eq, choose_eq_vis, itree_vis_bind]
  refine FuelSuffices.choice 1 _ _ _ fun b => ?_
  rw [itree_ret_bind]
  cases b.down with
  | Ok x => exact FuelSuffices.ret 0 (x, ())
  | Err _ => exact FuelSuffices.of_toChoice 0 (Result.fail .panic)

private theorem interpretFuel_osRng_next_u32 (h : ChoiceHandler) :
    interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) =
      h.sample (core.result.Result U32 rand_core.os.OsError) inferInstance >>= fun r =>
        match r with
        | .Ok x => pure (x, ())
        | .Err _ => throw (.panic .panic) := by
  rw [osRngUnwrapCore_next_u32_eq, choose_eq_vis, itree_vis_bind, interpretFuel_choice]
  congr 1
  funext r
  rw [itree_ret_bind]
  cases r with
  | Ok x => simp
  | Err _ => rw [interpretFuel_toChoice, liftResult_fail]

private theorem evalDist_osRng_next_u32_ideal (h : ChoiceHandler)
    (hh : h.Answers (core.result.Result U32 rand_core.os.OsError)
      (core.result.Result.Ok <$> ($ᵗ U32))) :
    letI : MeasurableSpace (U32 × Unit) := ⊤
    rustRuntime.evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ())) =
      evalDist ((fun x : U32 => (x, ())) <$> ($ᵗ U32)) := by
  let _ : MeasurableSpace (U32 × Unit) := ⊤
  let _ : MeasurableSpace U32 := ⊤
  let _ : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
  rw [interpretFuel_osRng_next_u32]
  change evalDist (h.sample _ inferInstance >>= fun r => _) = _
  rw [evalDist_bind_of_discrete]
  have hs : evalDist (h.sample (core.result.Result U32 rand_core.os.OsError) inferInstance) =
      evalDist (core.result.Result.Ok <$> ($ᵗ U32)) := hh inferInstance
  rw [hs, evalDist_map_of_discrete,
    Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  rw [evalDist_map_of_discrete]
  have hcont : (fun x : U32 =>
      evalDist (match (core.result.Result.Ok x : core.result.Result U32 rand_core.os.OsError) with
        | .Ok y => (pure (y, ()) : RustOracleComp unifSpec (U32 × Unit))
        | .Err _ => throw (Fault.panic .panic))) =
      fun x : U32 => Measure.dirac (x, ()) := by
    funext x
    simp [evalDist_pure]
  rw [hcont, Measure.bind_dirac_eq_map _ Measurable.of_discrete]

/-! ## 1. Single-type and joint satisfiability witnesses -/

/-- Unconditional single-type witness for `OsRng.try_next_u32`. -/
theorem rnd_exists_answers_u32 :
    ∃ h : ChoiceHandler,
      h.Answers (core.result.Result U32 rand_core.os.OsError)
        (core.result.Result.Ok <$> ($ᵗ U32)) :=
  ChoiceHandler.exists_answers _ _

/-- Unconditional single-type witness for 32-byte `OsRng.try_fill_bytes`. -/
theorem rnd_exists_answers_fill32 :
    ∃ h : ChoiceHandler,
      h.Answers (core.result.Result Unit rand_core.os.OsError × Vector U8 32)
        ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 32))) :=
  ChoiceHandler.exists_answers _ _

/-- Unconditional single-type witness for uniform `Bool`. -/
theorem rnd_exists_answers_bool :
    ∃ h : ChoiceHandler, h.Answers Bool ($ᵗ Bool) :=
  ChoiceHandler.exists_answers Bool ($ᵗ Bool)

/-- Conditional joint satisfiability of `IsIdealOsRngHandler` (and `IsFallibleOsRngHandler h 0`)
under outside-crate `Finite rand_core.os.OsError`. -/
theorem rnd_jointSat_idealOsRng (hFin : Finite rand_core.os.OsError) :
    ∃ h : ChoiceHandler, IsIdealOsRngHandler h ∧ IsFallibleOsRngHandler h 0 := by
  obtain ⟨h, hh⟩ := exists_idealOsRngHandler hFin
  exact ⟨h, hh, hh.isFallible⟩

/-- Wrap a computation so it throws `.panic` with probability `1 / 256` and runs `c` otherwise. -/
private noncomputable def withPanic1Of256 {β : Type} (c : RustOracleComp unifSpec β) :
    RustOracleComp unifSpec β := do
  let b ← (liftM ($ᵗ U8) : RustOracleComp unifSpec U8)
  if b = 0#u8 then throw (.panic .panic) else c

private theorem evalDist_withPanic1Of256 {β : Type} [MeasurableSpace β]
    (c : RustOracleComp unifSpec β) (S : Set β) (hS : MeasurableSet S) :
    evalDist (withPanic1Of256 c) S = (255 / 256 : ℝ≥0∞) * evalDist c S := by
  let _ : MeasurableSpace U8 := ⊤
  unfold withPanic1Of256
  rw [evalDist_bind_of_discrete, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  have hf : (fun b : U8 => evalDist (if b = 0#u8 then (throw (.panic .panic) :
      RustOracleComp unifSpec β) else c) S) =
      Set.indicator ({0#u8}ᶜ : Set U8) (fun _ => evalDist c S) := by
    funext b
    by_cases hb : b = 0#u8
    · subst hb
      simp [ExceptT.evalDist_throw]
    · simp [hb]
  rw [hf, lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
    Measure.restrict_apply_univ, ExceptT.evalDist_liftM, SampleableType.evalDist_uniformSample]
  have hcardU8 : Fintype.card U8 = 256 := by
    have e : U8 ≃ BitVec 8 := ⟨fun x => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_bitVec]
    norm_num
  have h0 : uniformOn (Set.univ : Set U8) {0#u8} = (256 : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ_apply_singleton, hcardU8]
    norm_num
  have hcompl : uniformOn (Set.univ : Set U8) ({0#u8}ᶜ) = (255 / 256 : ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, h0]
    have h1 : (1 : ℝ≥0∞) = (256 : ℝ≥0∞) / 256 := by
      rw [ENNReal.div_self (by norm_num) (by norm_num)]
    have hinv : (256 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞) / 256 := by simp [div_eq_mul_inv]
    have h255 : (256 : ℝ≥0∞) - 1 = 255 := by
      rw [show (256 : ℝ≥0∞) = 255 + 1 by norm_num, ENNReal.add_sub_cancel_right (by norm_num)]
    rw [h1, hinv, ← ENNReal.sub_div fun _ _ => by norm_num, h255]
  rw [hcompl, mul_comm]

/-- Nontrivial fallible handler witness at `p = 1 / 256`: exhibits a handler with exact per-call
fault probability `1 / 256` satisfying `IsFallibleOsRngHandler h (1 / 256)`, together with the
non-trivial schedule bound `33 / 256 < 1 / 2` on `sched = [true]`. -/
theorem rnd_fallible_witness_and_bound_lt_half (hFin : Finite rand_core.os.OsError) :
    (∃ h : ChoiceHandler,
      IsFallibleOsRngHandler h (256 : ℝ≥0∞)⁻¹ ∧
      (letI : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
       rustRuntime.prFail
         (h.sample (core.result.Result U32 rand_core.os.OsError) inferInstance) =
         (256 : ℝ≥0∞)⁻¹)) ∧
    (let sched : List Bool := [true]
     ((sched.length + 32 * sched.count true : ℕ) : ℝ≥0∞) * (256 : ℝ≥0∞)⁻¹ <
       (2 : ℝ≥0∞)⁻¹) := by
  constructor
  · obtain ⟨h₀, hh₀⟩ := exists_idealOsRngHandler hFin
    let h : ChoiceHandler := ⟨fun β hβ => withPanic1Of256 (h₀.sample β hβ)⟩
    have hsub : (1 : ℝ≥0∞) - 255 / 256 = (256 : ℝ≥0∞)⁻¹ := by
      have h1 : (1 : ℝ≥0∞) = (256 : ℝ≥0∞) / 256 := by
        rw [ENNReal.div_self (by norm_num) (by norm_num)]
      have h256 : (256 : ℝ≥0∞) - 255 = 1 := by
        rw [show (256 : ℝ≥0∞) = 1 + 255 by norm_num, ENNReal.add_sub_cancel_right (by norm_num)]
      rw [h1, ← ENNReal.sub_div fun _ _ => by norm_num, h256, one_div]
    have hprFail_of_answers : ∀ {β : Type} (c : ProbComp β) (hne : Nonempty β),
        h₀.Answers β c →
        (letI : MeasurableSpace β := ⊤
         rustRuntime.prFail (h.sample β hne) = (256 : ℝ≥0∞)⁻¹) := by
      intro β c hne hans
      let _ : MeasurableSpace β := ⊤
      change 1 - evalDist (withPanic1Of256 (h₀.sample β hne)) Set.univ = _
      rw [evalDist_withPanic1Of256 _ _ MeasurableSet.univ]
      have huniv : evalDist (h₀.sample β hne) Set.univ = 1 := by
        change rustRuntime.evalDist (h₀.sample β hne) Set.univ = 1
        rw [hans hne, measure_univ]
      rw [huniv, mul_one, hsub]
    have hfall0 := hh₀.isFallible
    refine ⟨h, ⟨?_, ?_, ?_⟩, hprFail_of_answers _ _ hh₀.osU32⟩
    · intro hne
      let _ : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
      have herr0 : evalDist (h₀.sample (core.result.Result U32 rand_core.os.OsError) hne)
          { x | ∃ e, x = .Err e } = 0 := by
        have hle := hfall0.osU32 hne
        exact le_antisymm ((le_add_right le_rfl).trans hle) bot_le
      change evalDist (withPanic1Of256 (h₀.sample _ hne)) _ +
          rustRuntime.prFail (h.sample _ hne) ≤ _
      rw [evalDist_withPanic1Of256 _ _ MeasurableSet.of_discrete, herr0, mul_zero, zero_add,
        hprFail_of_answers _ _ hh₀.osU32]
    · intro hne
      let _ : MeasurableSpace (core.result.Result U64 rand_core.os.OsError) := ⊤
      have herr0 : evalDist (h₀.sample (core.result.Result U64 rand_core.os.OsError) hne)
          { x | ∃ e, x = .Err e } = 0 := by
        have hle := hfall0.osU64 hne
        exact le_antisymm ((le_add_right le_rfl).trans hle) bot_le
      change evalDist (withPanic1Of256 (h₀.sample _ hne)) _ +
          rustRuntime.prFail (h.sample _ hne) ≤ _
      rw [evalDist_withPanic1Of256 _ _ MeasurableSet.of_discrete, herr0, mul_zero, zero_add,
        hprFail_of_answers _ _ hh₀.osU64]
    · intro n hn hne
      let _ : MeasurableSpace (core.result.Result Unit rand_core.os.OsError × Vector U8 n) := ⊤
      have herr0 : evalDist
          (h₀.sample (core.result.Result Unit rand_core.os.OsError × Vector U8 n) hne)
          { x | ∃ e, x.1 = .Err e } = 0 := by
        have hle := hfall0.osFill n hn hne
        exact le_antisymm ((le_add_right le_rfl).trans hle) bot_le
      change evalDist (withPanic1Of256 (h₀.sample _ hne)) _ +
          rustRuntime.prFail (h.sample _ hne) ≤ _
      rw [evalDist_withPanic1Of256 _ _ MeasurableSet.of_discrete, herr0, mul_zero, zero_add,
        hprFail_of_answers _ _ (hh₀.osFill n hn)]
  · simp only [List.length_cons, List.length_nil, List.count_cons, beq_self_eq_true,
      List.count_nil, ↓reduceIte]
    rw [show ((0 + 1 + 32 * (0 + 1) : ℕ) : ℝ≥0∞) = 33 by norm_num]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = (256 : ℝ≥0∞)⁻¹ * 128 := by
      rw [show (256 : ℝ≥0∞) = 2 * 128 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    rw [mul_comm, hhalf]
    exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (by norm_num)

/-! ## 2. Exact agreement with `liftResult` and fuel-zero fault mass -/

/-- Choice-free `Result.ok` agrees syntactically and probabilistically with `liftResult`. -/
theorem rnd_ok_agrees (h : ChoiceHandler) (a : U32) :
    interpretFuel h 1 (Result.ok a).toChoice = liftResult (Result.ok a) ∧
    choiceProbOutput h (Result.ok a).toChoice a = 1 ∧
    choicePrFail h (Result.ok a).toChoice = 0 := by
  let _ : MeasurableSpace U32 := ⊤
  refine ⟨interpretFuel_toChoice h 0 (Result.ok a), ?_, ?_⟩
  · rw [choiceProbOutput_toChoice, liftResult_ok]
    change evalDist (pure a : RustOracleComp unifSpec U32) {a} = 1
    rw [evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  · rw [choicePrFail_toChoice, liftResult_ok]
    exact prFail_eq_zero_of_noError (pure a) (noError_pure a)

/-- Choice-free `Result.fail` agrees with `liftResult` and preserves fault mass `1`. -/
theorem rnd_fail_agrees (h : ChoiceHandler) :
    interpretFuel h 1 (Result.fail .panic : Result U32).toChoice =
      liftResult (Result.fail .panic) ∧
    (∀ a : U32, choiceProbOutput h (Result.fail .panic : Result U32).toChoice a = 0) ∧
    choicePrFail h (Result.fail .panic : Result U32).toChoice = 1 := by
  let _ : MeasurableSpace U32 := ⊤
  refine ⟨interpretFuel_toChoice h 0 (Result.fail .panic), ?_, ?_⟩
  · intro a
    rw [choiceProbOutput_toChoice, probOutput_rustRuntime_liftResult_fail]
  · rw [choicePrFail_toChoice, liftResult_fail]
    change 1 - evalDist (throw (.panic .panic) : RustOracleComp unifSpec U32) Set.univ = 1
    simp [ExceptT.evalDist_throw]

/-- Choice-free `Result.div` agrees with `liftResult` and preserves fault mass `1`. -/
theorem rnd_div_agrees (h : ChoiceHandler) :
    interpretFuel h 1 (Result.div : Result U32).toChoice = liftResult Result.div ∧
    (∀ a : U32, choiceProbOutput h (Result.div : Result U32).toChoice a = 0) ∧
    choicePrFail h (Result.div : Result U32).toChoice = 1 := by
  let _ : MeasurableSpace U32 := ⊤
  refine ⟨interpretFuel_toChoice h 0 Result.div, ?_, ?_⟩
  · intro a
    rw [choiceProbOutput_toChoice, probOutput_rustRuntime_liftResult_div]
  · rw [choicePrFail_toChoice, liftResult_div, RustOracleComp.div]
    change 1 - evalDist (throw Fault.divergence : RustOracleComp unifSpec U32) Set.univ = 1
    simp [ExceptT.evalDist_throw]

/-- Fuel exhaustion counts as fault mass (`prFail = 1`), never renormalized away. -/
theorem rnd_fuel_zero_is_fault (h : ChoiceHandler) :
    letI : MeasurableSpace Bool := ⊤
    rustRuntime.prFail (interpretFuel h 0 (pure true : ITree (RustEffect ⊕ₑ ChoiceEffect) Bool)) =
      1 := by
  let _ : MeasurableSpace Bool := ⊤
  change 1 - evalDist (throw Fault.divergence : RustOracleComp unifSpec Bool) Set.univ = 1
  simp [ExceptT.evalDist_throw]

/-! ## 3. Fault-preservation controls -/

/-- A choice tree that returns `true` on `true` and panics on `false`. -/
def halfFaultTree : ITree (RustEffect ⊕ₑ ChoiceEffect) Bool :=
  ITree.bind (Aeneas.Std.choose Bool) fun b =>
    if b then pure true else (Result.fail .panic : Result Bool).toChoice

/-- Half-fault choice control: output `true` has probability `1 / 2` and `choicePrFail` is `1 / 2`
(fault mass is never renormalized away). -/
theorem rnd_half_fault_choice (h : ChoiceHandler) (hh : h.Answers Bool ($ᵗ Bool)) :
    choiceProbOutput h halfFaultTree true = (2 : ℝ≥0∞)⁻¹ ∧
    choicePrFail h halfFaultTree = (2 : ℝ≥0∞)⁻¹ := by
  classical
  let _ : MeasurableSpace Bool := ⊤
  have hf : FuelSuffices 2 halfFaultTree := by
    unfold halfFaultTree
    rw [choose_eq_vis, itree_vis_bind]
    refine FuelSuffices.choice 1 _ _ _ fun b => ?_
    rw [itree_ret_bind]
    cases b.down with
    | true => exact FuelSuffices.ret 0 true
    | false => exact FuelSuffices.of_toChoice 0 (Result.fail .panic)
  have hinterp : interpretFuel h 2 halfFaultTree =
      h.sample Bool inferInstance >>= fun b =>
        if b then pure true else throw (.panic .panic) := by
    unfold halfFaultTree
    rw [choose_eq_vis, itree_vis_bind, interpretFuel_choice]
    congr 1
    funext b
    rw [itree_ret_bind]
    cases b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, interpretFuel_toChoice, liftResult_fail]
  have heval : ∀ (S : Set Bool), MeasurableSet S →
      rustRuntime.evalDist (interpretFuel h 2 halfFaultTree) S =
        if true ∈ S then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro S hS
    rw [hinterp]
    change evalDist (h.sample Bool inferInstance >>= _) S = _
    rw [evalDist_bind_of_discrete, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
    have hs : evalDist (h.sample Bool inferInstance) = evalDist ($ᵗ Bool) := hh inferInstance
    rw [hs, SampleableType.evalDist_uniformSample]
    have hfun : (fun b : Bool =>
        evalDist (if b then (pure true : RustOracleComp unifSpec Bool)
          else throw (.panic .panic)) S) =
        Set.indicator ({true} : Set Bool) (fun _ => if true ∈ S then (1 : ℝ≥0∞) else 0) := by
      funext b
      cases b with
      | true =>
        simp [evalDist_pure, Measure.dirac_apply' _ hS, Set.indicator]
      | false =>
        simp [ExceptT.evalDist_throw]
    rw [hfun, lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
      Measure.restrict_apply_univ, uniformOn_univ_apply_singleton]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    split_ifs <;> simp
  constructor
  · rw [choiceProbOutput_eq_of_fuelSuffices h hf true, heval {true} MeasurableSet.of_discrete]
    simp
  · rw [choicePrFail_eq_of_fuelSuffices h hf]
    change 1 - rustRuntime.evalDist (interpretFuel h 2 halfFaultTree) Set.univ = (2 : ℝ≥0∞)⁻¹
    rw [heval Set.univ MeasurableSet.univ]
    simp only [Set.mem_univ, ↓reduceIte]
    have h1 : (1 : ℝ≥0∞) = (2 : ℝ≥0∞) / 2 := by
      rw [ENNReal.div_self (by norm_num) (by norm_num)]
    have hinv : (2 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞) / 2 := by simp [div_eq_mul_inv]
    have h2 : (2 : ℝ≥0∞) - 1 = 1 := by
      rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right (by norm_num)]
    rw [h1, hinv, ← ENNReal.sub_div fun _ _ => by norm_num, h2]

/-- A choice tree that calls `OsRng.unwrap_err().next_u32()`, ignores the returned word, and
returns `42`. -/
def unusedDrawTree : ITree (RustEffect ⊕ₑ ChoiceEffect) U32 :=
  ITree.bind (osRngUnwrapCore.next_u32 ()) fun _ => pure 42#u32

/-- Unused-draw fault preservation: when the OS RNG returns an `OsError`, `UnwrapErr.next_u32`
panics and the panic fault mass `1` is preserved even though the drawn word is ignored. -/
theorem rnd_unused_draw_fault_preserved (h : ChoiceHandler)
    (hh : h.Answers (core.result.Result U32 rand_core.os.OsError)
      (pure (.Err (Classical.choice inferInstance)))) :
    choicePrFail h unusedDrawTree = 1 ∧ choiceProbOutput h unusedDrawTree 42#u32 = 0 := by
  let _ : MeasurableSpace U32 := ⊤
  let _ : MeasurableSpace (U32 × Unit) := ⊤
  let _ : MeasurableSpace (core.result.Result U32 rand_core.os.OsError) := ⊤
  have hf : FuelSuffices 3 unusedDrawTree :=
    FuelSuffices.bind fuelSuffices_osRng_next_u32 (fun _ => FuelSuffices.ret 0 42#u32)
  have hinterp : interpretFuel h 3 unusedDrawTree =
      interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun _ => pure 42#u32 :=
    interpretFuel_bind h (fun _ => pure 42#u32) 1 fuelSuffices_osRng_next_u32
      (fun _ => FuelSuffices.ret 0 42#u32)
  have heval_zero : evalDist (interpretFuel h 3 unusedDrawTree) = 0 := by
    rw [hinterp, interpretFuel_osRng_next_u32, bind_assoc]
    rw [evalDist_bind_of_discrete]
    have hs : evalDist (h.sample (core.result.Result U32 rand_core.os.OsError) inferInstance) =
        evalDist (pure (core.result.Result.Err (Classical.choice inferInstance) :
          core.result.Result U32 rand_core.os.OsError)) := hh inferInstance
    rw [hs, evalDist_pure, Measure.dirac_bind Measurable.of_discrete]
    change evalDist ((throw (.panic .panic) : RustOracleComp unifSpec (U32 × Unit)) >>=
      fun _ => pure 42#u32) = 0
    have hthrow : ((throw (.panic .panic) : RustOracleComp unifSpec (U32 × Unit)) >>=
        fun _ => (pure 42#u32 : RustOracleComp unifSpec U32)) = throw (.panic .panic) := rfl
    rw [hthrow, ExceptT.evalDist_throw]
  constructor
  · rw [choicePrFail_eq_of_fuelSuffices h hf]
    change 1 - evalDist (interpretFuel h 3 unusedDrawTree) Set.univ = 1
    rw [heval_zero]
    simp
  · rw [choiceProbOutput_eq_of_fuelSuffices h hf 42#u32]
    change evalDist (interpretFuel h 3 unusedDrawTree) {42#u32} = 0
    rw [heval_zero]
    simp

/-! ## 4. Two-equal-draws independence fixture and collapsed control -/

/-- Two identical `OsRng.unwrap_err().next_u32()` calls on the same `()` state, returning whether
the two drawn words are equal. -/
def twoEqualDrawsU32 : ITree (RustEffect ⊕ₑ ChoiceEffect) Bool :=
  ITree.bind (osRngUnwrapCore.next_u32 ()) fun (x, _) =>
  ITree.bind (osRngUnwrapCore.next_u32 ()) fun (y, _) =>
  pure (decide (x = y))

/-- Collapsed single-draw control: draws once and compares the word with itself. -/
def collapsedSingleDrawU32 : ITree (RustEffect ⊕ₑ ChoiceEffect) Bool :=
  ITree.bind (osRngUnwrapCore.next_u32 ()) fun (x, _) =>
  pure (decide (x = x))

/-- Two-equal-draws independence: two calls to `osRngUnwrapCore.next_u32 ()` produce independent
uniform words with collision probability `1 / 2^32 < 1` and zero fault mass. -/
theorem rnd_two_equal_draws_distinct (h : ChoiceHandler)
    (hh : h.Answers (core.result.Result U32 rand_core.os.OsError)
      (core.result.Result.Ok <$> ($ᵗ U32))) :
    choiceProbOutput h twoEqualDrawsU32 true = ((2 ^ 32 : ℕ) : ℝ≥0∞)⁻¹ ∧
    choiceProbOutput h twoEqualDrawsU32 true < 1 ∧
    choicePrFail h twoEqualDrawsU32 = 0 := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace U32 := ⊤
  let _ : MeasurableSpace (U32 × Unit) := ⊤
  have hfInner : ∀ p : U32 × Unit,
      FuelSuffices 3 (ITree.bind (osRngUnwrapCore.next_u32 ()) fun (y, _) =>
        pure (decide (p.1 = y))) :=
    fun p => FuelSuffices.bind fuelSuffices_osRng_next_u32
      (fun q => FuelSuffices.ret 0 (decide (p.1 = q.1)))
  have hf : FuelSuffices 5 twoEqualDrawsU32 :=
    FuelSuffices.bind fuelSuffices_osRng_next_u32 hfInner
  have hinterp : interpretFuel h 5 twoEqualDrawsU32 =
      interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (x, _) =>
      interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (y, _) =>
      pure (decide (x = y)) := by
    change interpretFuel h (2 + 3) (ITree.bind (osRngUnwrapCore.next_u32 ()) _) = _
    rw [interpretFuel_bind h _ 3 fuelSuffices_osRng_next_u32 hfInner]
    congr 1
    funext ⟨x, u⟩
    exact interpretFuel_bind h _ 1 fuelSuffices_osRng_next_u32
      (fun q => FuelSuffices.ret 0 (decide (x = q.1)))
  have hcard32 : Fintype.card U32 = 2 ^ 32 := by
    have e : U32 ≃ BitVec 32 := ⟨fun x => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_bitVec]
  have hstep : evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ())) =
      evalDist ((fun x : U32 => (x, ())) <$> ($ᵗ U32)) :=
    evalDist_osRng_next_u32_ideal h hh
  have hprob : rustRuntime.evalDist (interpretFuel h 5 twoEqualDrawsU32) {true} =
      ((2 ^ 32 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hinterp]
    change evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (x, _) => _) {true} = _
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable, hstep, evalDist_map_of_discrete,
      lintegral_map Measurable.of_discrete Measurable.of_discrete]
    have hinner : ∀ x : U32,
        evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (y, _) =>
          (pure (decide (x = y)) : RustOracleComp unifSpec Bool)) {true} =
        ((2 ^ 32 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro x
      rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable, hstep, evalDist_map_of_discrete,
        lintegral_map Measurable.of_discrete Measurable.of_discrete,
        SampleableType.evalDist_uniformSample]
      have hind : (fun y : U32 =>
          evalDist (pure (decide (x = y)) : RustOracleComp unifSpec Bool) {true}) =
          Set.indicator ({x} : Set U32) (fun _ => (1 : ℝ≥0∞)) := by
        funext y
        by_cases hxy : x = y
        · subst hxy
          simp [evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        · simp [hxy, evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      rw [hind, lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
        Measure.restrict_apply_univ, one_mul, uniformOn_univ_apply_singleton, hcard32]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  have huniv : rustRuntime.evalDist (interpretFuel h 5 twoEqualDrawsU32) Set.univ = 1 := by
    rw [hinterp]
    change evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (x, _) => _)
      Set.univ = 1
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.univ
      Measurable.of_discrete.aemeasurable, hstep, evalDist_map_of_discrete,
      lintegral_map Measurable.of_discrete Measurable.of_discrete]
    have hinner : ∀ x : U32,
        evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (y, _) =>
          (pure (decide (x = y)) : RustOracleComp unifSpec Bool)) Set.univ = 1 := by
      intro x
      rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.univ
        Measurable.of_discrete.aemeasurable, hstep, evalDist_map_of_discrete,
        lintegral_map Measurable.of_discrete Measurable.of_discrete]
      simp only [evalDist_pure, measure_univ, lintegral_const, mul_one]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [choiceProbOutput_eq_of_fuelSuffices h hf true, hprob]
  · rw [choiceProbOutput_eq_of_fuelSuffices h hf true, hprob]
    rw [ENNReal.inv_lt_one]
    norm_num
  · rw [choicePrFail_eq_of_fuelSuffices h hf]
    change 1 - rustRuntime.evalDist (interpretFuel h 5 twoEqualDrawsU32) Set.univ = 0
    rw [huniv, tsub_self]

/-- Collapsed single-draw control: drawing once and comparing with itself gives probability `1`. -/
theorem rnd_collapsed_single_draw_eq_one (h : ChoiceHandler)
    (hh : h.Answers (core.result.Result U32 rand_core.os.OsError)
      (core.result.Result.Ok <$> ($ᵗ U32))) :
    choiceProbOutput h collapsedSingleDrawU32 true = 1 ∧
    choicePrFail h collapsedSingleDrawU32 = 0 := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace U32 := ⊤
  let _ : MeasurableSpace (U32 × Unit) := ⊤
  have hf : FuelSuffices 3 collapsedSingleDrawU32 :=
    FuelSuffices.bind fuelSuffices_osRng_next_u32
      (fun q => FuelSuffices.ret 0 (decide (q.1 = q.1)))
  have hinterp : interpretFuel h 3 collapsedSingleDrawU32 =
      interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (x, _) => pure (decide (x = x)) :=
    interpretFuel_bind h _ 1 fuelSuffices_osRng_next_u32
      (fun q => FuelSuffices.ret 0 (decide (q.1 = q.1)))
  have hstep : evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ())) =
      evalDist ((fun x : U32 => (x, ())) <$> ($ᵗ U32)) :=
    evalDist_osRng_next_u32_ideal h hh
  have heval_true : rustRuntime.evalDist (interpretFuel h 3 collapsedSingleDrawU32) {true} = 1 := by
    rw [hinterp]
    change evalDist (interpretFuel h 2 (osRngUnwrapCore.next_u32 ()) >>= fun (x, _) => _) {true} = 1
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable, hstep, evalDist_map_of_discrete,
      lintegral_map Measurable.of_discrete Measurable.of_discrete]
    simp [evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete, measure_univ]
  have huniv : rustRuntime.evalDist (interpretFuel h 3 collapsedSingleDrawU32) Set.univ = 1 := by
    apply le_antisymm (evalDist_apply_univ_le_one _)
    rw [← heval_true]
    exact measure_mono (Set.subset_univ _)
  exact ⟨by rw [choiceProbOutput_eq_of_fuelSuffices h hf true, heval_true],
    by
      rw [choicePrFail_eq_of_fuelSuffices h hf]
      change 1 - rustRuntime.evalDist (interpretFuel h 3 collapsedSingleDrawU32) Set.univ = 0
      rw [huniv, tsub_self]⟩

/-! ## 5. Non-vacuous completion of a nonempty `choiceDrawSchedule` -/

/-- Non-vacuous completion fixture: the nonempty schedule `[false]` on `choiceDrawSchedule`
completes with zero fault mass and assigns positive probability to a concrete output list. -/
theorem rnd_schedule_single_step_completes (h : ChoiceHandler)
    (hh : h.Answers (core.result.Result Unit rand_core.os.OsError × Vector U8 32)
      ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 32)))) :
    choicePrFail h (choiceDrawSchedule osRngUnwrapCore [false] ()) = 0 ∧
    ∃ ys : List (Key × Option Key),
      0 < choiceProbOutput h (choiceDrawSchedule osRngUnwrapCore [false] ()) ys := by
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  let _ : MeasurableSpace (Vector U8 32) := ⊤
  let _ : MeasurableSpace (core.result.Result Unit rand_core.os.OsError × Vector U8 32) := ⊤
  let buf : Key := Aeneas.Std.Array.repeat 32#usize 0#u8
  have hlen : (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice.length = 32 := by
    simp [Slice.length]
  have h32max : 32 ≤ Usize.max := hlen ▸ (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice.property
  let mkSlice : Vector U8 32 → Slice U8 := fun bytes =>
    Slice.from bytes.toList (by simpa using h32max)
  have hsched : choiceDrawSchedule osRngUnwrapCore [false] () =
      ITree.bind (Aeneas.Std.choose
        (core.result.Result Unit rand_core.os.OsError × Vector U8 32)) fun (r, bytes) =>
      match r with
      | .Ok _ => ITree.ret [(Aeneas.Std.Array.from_slice buf (mkSlice bytes), none)]
      | .Err _ => (Result.fail .panic : Result (List (Key × Option Key))).toChoice := by
    unfold choiceDrawSchedule choiceDrawStep osRngUnwrapCore rand_core.UnwrapErr.fill_bytes
      osRngTryCore rand_core.os.OsRng.try_fill_bytes
    simp only [Bool.false_eq_true, ↓reduceIte, Choice.bind_assoc,
      ITree.pure_eq_ret, itree_ret_bind]
    have hne0 : ¬ (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice.length = 0 := by
      rw [hlen]; omega
    rw [ite_eq_right_iff.mpr (fun h0 => (hne0 h0).elim)]
    simp only [Choice.bind_assoc]
    have hchooseAux : ∀ (L : ℕ) (hL : L = 32) (hmax : L ≤ Usize.max),
        (ITree.bind (Aeneas.Std.choose
            (core.result.Result Unit rand_core.os.OsError × Vector U8 L)) fun x =>
          match x.1 with
          | .Ok _ => ITree.ret [(Aeneas.Std.Array.from_slice buf
              (Slice.from x.2.toList (by simpa using hmax)), none)]
          | .Err _ => (Result.fail .panic : Result (List (Key × Option Key))).toChoice) =
        ITree.bind (Aeneas.Std.choose
          (core.result.Result Unit rand_core.os.OsError × Vector U8 32)) fun (r, bytes) =>
        match r with
        | .Ok _ => ITree.ret [(Aeneas.Std.Array.from_slice buf (mkSlice bytes), none)]
        | .Err _ => (Result.fail .panic : Result (List (Key × Option Key))).toChoice := by
      intro L hL hmax
      subst hL
      rfl
    rw [← hchooseAux (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice.length hlen
      (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice.property]
    change ITree.bind (Aeneas.Std.choose _) _ = ITree.bind (Aeneas.Std.choose _) _
    congr 1
    funext ⟨r, bytes⟩
    change ITree.bind (ITree.ret (r, (), Slice.from bytes.toList _)) _ = _
    rw [itree_ret_bind]
    cases r with
    | Ok _ =>
      change ITree.bind (ITree.ret ((), Slice.from bytes.toList _)) _ = _
      simp only [itree_ret_bind, choiceDrawSchedule, ITree.pure_eq_ret]
      rfl
    | Err _ =>
      simp only [Result.toChoice_fail_bind]
  have hf : FuelSuffices 2 (choiceDrawSchedule osRngUnwrapCore [false] ()) := by
    rw [hsched, choose_eq_vis, itree_vis_bind]
    refine FuelSuffices.choice 1 _ _ _ fun b => ?_
    rw [itree_ret_bind]
    rcases b with ⟨⟨r, bytes⟩⟩
    cases r with
    | Ok _ => exact FuelSuffices.ret 0 _
    | Err _ => exact FuelSuffices.of_toChoice 0 (Result.fail .panic)
  have hinterp : interpretFuel h 2 (choiceDrawSchedule osRngUnwrapCore [false] ()) =
      h.sample (core.result.Result Unit rand_core.os.OsError × Vector U8 32) inferInstance >>=
        fun (r, bytes) =>
          match r with
          | .Ok _ => pure [(Aeneas.Std.Array.from_slice buf (mkSlice bytes), none)]
          | .Err _ => throw (Fault.panic .panic) := by
    rw [hsched, choose_eq_vis, itree_vis_bind, interpretFuel_choice]
    congr 1
    funext ⟨r, bytes⟩
    rw [itree_ret_bind]
    cases r with
    | Ok _ => simp
    | Err _ => rw [interpretFuel_toChoice, liftResult_fail]
  let f : Vector U8 32 → List (Key × Option Key) := fun bytes =>
    [(Aeneas.Std.Array.from_slice buf (mkSlice bytes), none)]
  have heval : rustRuntime.evalDist
      (interpretFuel h 2 (choiceDrawSchedule osRngUnwrapCore [false] ())) =
      (evalDist ($ᵗ (Vector U8 32))).map f := by
    rw [hinterp]
    change evalDist (h.sample _ inferInstance >>= _) = _
    rw [evalDist_bind_of_discrete]
    have hs : evalDist (h.sample (core.result.Result Unit rand_core.os.OsError × Vector U8 32)
        inferInstance) =
        evalDist ((fun v => (core.result.Result.Ok (), v)) <$> ($ᵗ (Vector U8 32))) :=
      hh inferInstance
    rw [hs, evalDist_map_of_discrete,
      Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hcont : (fun v : Vector U8 32 =>
        evalDist (match ((core.result.Result.Ok () :
            core.result.Result Unit rand_core.os.OsError), v) with
          | (.Ok _, bytes) => (pure (f bytes) : RustOracleComp unifSpec (List (Key × Option Key)))
          | (.Err _, _) => throw (Fault.panic .panic))) =
        fun v : Vector U8 32 => Measure.dirac (f v) := by
      funext v
      simp [evalDist_pure]
    rw [hcont, Measure.bind_dirac_eq_map _ Measurable.of_discrete]
  constructor
  · rw [choicePrFail_eq_of_fuelSuffices h hf]
    change 1 - rustRuntime.evalDist
      (interpretFuel h 2 (choiceDrawSchedule osRngUnwrapCore [false] ())) Set.univ = 0
    rw [heval, Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ, tsub_self]
  · let v₀ : Vector U8 32 := Vector.replicate 32 0#u8
    refine ⟨f v₀, ?_⟩
    rw [choiceProbOutput_eq_of_fuelSuffices h hf (f v₀), heval,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      SampleableType.evalDist_uniformSample]
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr rfl))
    rw [uniformOn_univ_apply_singleton]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

end Protocols.PQXDH.RNDFixtures
