/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Lift

/-!
# Flattened stages and their query bounds

A reduction runs the UAKE experiment over `n := StateT ρ (OracleComp (unifSpec + S))`, so each
stage of `simRun` or `simChallenge` is a simulation over `StateT E n` with the environment
`E`. `run_run_simulateQ_eq_map_flat` rewrites the nested run of such a stage as the run of the
flattened handler over `StateT (E × ρ) (OracleComp (unifSpec + S))`, so the transfer theorems
of `QueryBoundTransfer` apply to each stage.

`SBound x q k` states that every run of `x : n α` makes at most `k` queries in `q`, from every
reduction state. `EBound` is the same statement for a computation over `StateT E n`, and
`EPresAt inv e x` states that every run of `x` from `e` ends in a state with `inv`.
`CredBound` is the continuation form of a bound whose residual credit depends on the output.

`stage_bound` bounds one stage by `transfer_const_cost`, from bounds of the handler's steps on
the states with an invariant. `stage_credit` does the same with `transfer_credit` for steps whose
cost is paid by a credit. `simRun_sbound` and `simChallenge_sbound` add the bounds of the stages
of `simRun` and `simChallenge`: the setup, the coin, the replacement key and Alice's
initialization and output make no query of `q`, and the second stage starts from an environment
with `challengeDone`.

**Runs over `StateT σ ProbComp`.** For a scheme `uakeSim prm H` with hooks over
`StateT σ ProbComp`, a run of `simRun` or `simChallenge` from `s₀` is a `ProbComp` computation.
`runNF` writes it with flattened stages: the setup, the coin `b`, the challenge stage from
`initE uk`, the draw of `K1` exactly when Alice has a key, and the key-distinguishing stage from
`doneE` of the environment after the challenge stage. Its result `NFRun` also keeps the state of
`σ` after each stage. `simRun_logged` and `simChallenge_logged` state that the runs are images of
`runNF` and `chNF`, by `mkRun` and `crOf`.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Flatten

variable {ιS : Type} {S : OracleSpec.{0, 0} ιS} {ρ α β : Type}
variable {q : ℕ ⊕ ιS → Prop} [DecidablePred q]

/-- Every run of `x`, from every state, makes at most `k` queries in `q`. -/
def SBound (x : StateT ρ (OracleComp (unifSpec + S)) α) (q : ℕ ⊕ ιS → Prop) [DecidablePred q]
    (k : ℕ) : Prop :=
  ∀ r, (x.run r).IsQueryBoundP q k

/-- A larger bound also holds. -/
theorem SBound.mono {x : StateT ρ (OracleComp (unifSpec + S)) α} {k k' : ℕ}
    (h : SBound x q k) (hk : k ≤ k') : SBound x q k' := fun r => (h r).mono hk

/-- The bound of a bind: the first part spends `k₁`, the continuation the rest. -/
theorem SBound.bind {x : StateT ρ (OracleComp (unifSpec + S)) α}
    {f : α → StateT ρ (OracleComp (unifSpec + S)) β} {k₁ k : ℕ}
    (h : SBound x q k₁) (hf : ∀ a, SBound (f a) q (k - k₁)) (hk : k₁ ≤ k) :
    SBound (x >>= f) q k := fun r => by
  rw [StateT.run_bind]
  exact (isQueryBoundP_bind (h r) fun z _ => hf z.1 z.2).mono (by omega)

/-- A bind whose first part makes no query in `q`. -/
theorem SBound.bind_zero {x : StateT ρ (OracleComp (unifSpec + S)) α}
    {f : α → StateT ρ (OracleComp (unifSpec + S)) β} {k : ℕ}
    (h : SBound x q 0) (hf : ∀ a, SBound (f a) q k) : SBound (x >>= f) q k :=
  SBound.bind h (by simpa using hf) (Nat.zero_le _)

/-- `pure` makes no query. -/
theorem SBound.pure (a : α) (k : ℕ) :
    SBound (Pure.pure a : StateT ρ (OracleComp (unifSpec + S)) α) q k :=
  fun r => by simp [isQueryBoundP_pure]

/-- `get` makes no query. -/
theorem SBound.get : SBound (MonadState.get : StateT ρ (OracleComp (unifSpec + S)) ρ) q 0 :=
  fun r => by simp [isQueryBoundP_pure]

/-- `set` makes no query. -/
theorem SBound.set (r' : ρ) :
    SBound (MonadStateOf.set r' : StateT ρ (OracleComp (unifSpec + S)) PUnit) q 0 :=
  fun r => by simp [isQueryBoundP_pure]

/-- `modify` makes no query. -/
theorem SBound.modify (f : ρ → ρ) :
    SBound (modify f : StateT ρ (OracleComp (unifSpec + S)) PUnit) q 0 :=
  fun r => by simp [isQueryBoundP_pure]

/-- A bound that holds in both branches holds for the conditional. -/
theorem SBound.ite {c : Prop} [Decidable c] {x y : StateT ρ (OracleComp (unifSpec + S)) α}
    {k : ℕ} (hx : SBound x q k) (hy : SBound y q k) : SBound (if c then x else y) q k := by
  split <;> assumption

/-- A lifted draw makes no query in `q` when `q` holds of no uniform-sampling query. -/
theorem SBound.liftProb (hq : ∀ i, ¬ q (Sum.inl i)) (x : ProbComp α) :
    SBound (_root_.liftM x : StateT ρ (OracleComp (unifSpec + S)) α) q 0 := fun r =>
  (Lift.isQueryBoundP_liftM_run_zero x r).of_imp fun i hi => by
    cases i with
    | inl i => exact absurd hi (hq i)
    | inr i => rfl

/-- One query of index `i` counts once if `q i` holds. -/
theorem SBound.oneQuery (i : ℕ ⊕ ιS) :
    SBound (_root_.liftM (query (m := OracleComp (unifSpec + S)) (spec := unifSpec + S) i) :
      StateT ρ (OracleComp (unifSpec + S)) _) q (if q i then 1 else 0) := fun r => by
  simp only [StateT.run_monadLift, monadLift_self]
  by_cases h : q i <;> simp [h]

/-- One query of index `i` within the bound `k`. -/
theorem SBound.oneQuery_le (i : ℕ ⊕ ιS) {k : ℕ} (hk : (if q i then 1 else 0) ≤ k) :
    SBound (_root_.liftM (query (m := OracleComp (unifSpec + S)) (spec := unifSpec + S) i) :
      StateT ρ (OracleComp (unifSpec + S)) _) q k :=
  (SBound.oneQuery i).mono hk

/-- One query of index `i` followed by `f`. -/
theorem SBound.bind_oneQuery {i : ℕ ⊕ ιS} {f : (unifSpec + S).Range i →
      StateT ρ (OracleComp (unifSpec + S)) β} {k : ℕ}
    (hk : (if q i then 1 else 0) ≤ k) (hf : ∀ a, SBound (f a) q (k - if q i then 1 else 0)) :
    SBound (_root_.liftM (query (m := OracleComp (unifSpec + S)) (spec := unifSpec + S) i) >>= f)
      q k :=
  SBound.bind (SBound.oneQuery i) hf hk

/-- The lift of `ProbCompLift.ofMonadLift` on the route of the reduction bodies makes no query
in `q` when `q` holds of no uniform-sampling query. -/
theorem SBound.liftRoute (hq : ∀ i, ¬ q (Sum.inl i)) {γ : Type} (x : ProbComp γ) :
    SBound ((letI : MonadLiftT ProbComp (StateT ρ (OracleComp (unifSpec + S))) :=
      instMonadLiftTOfMonadLift ProbComp (OracleComp (unifSpec + S)) _
      ProbCompLift.ofMonadLift (StateT ρ (OracleComp (unifSpec + S)))).liftProbComp x) q 0 := by
  have h := SBound.liftProb (S := S) (ρ := ρ) hq x
  rw [Lift.liftM_eq_letI_route] at h
  exact h

/-- Every run of `x` over `StateT E n`, from every environment, makes at most `k` queries in
`q`. -/
def EBound {E : Type} (x : StateT E (StateT ρ (OracleComp (unifSpec + S))) α)
    (q : ℕ ⊕ ιS → Prop) [DecidablePred q] (k : ℕ) : Prop :=
  ∀ e, SBound (x.run e) q k

section Env

variable {E : Type}

/-- The bound of a bind over the environment. -/
theorem EBound.bind {x : StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    {f : α → StateT E (StateT ρ (OracleComp (unifSpec + S))) β} {k₁ k : ℕ}
    (h : EBound x q k₁) (hf : ∀ a, EBound (f a) q (k - k₁)) (hk : k₁ ≤ k) :
    EBound (x >>= f) q k := fun e => by
  rw [StateT.run_bind]
  exact SBound.bind (h e) (fun z => hf z.1 z.2) hk

/-- A bind over the environment whose first part makes no query in `q`. -/
theorem EBound.bind_zero {x : StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    {f : α → StateT E (StateT ρ (OracleComp (unifSpec + S))) β} {k : ℕ}
    (h : EBound x q 0) (hf : ∀ a, EBound (f a) q k) : EBound (x >>= f) q k :=
  EBound.bind h (by simpa using hf) (Nat.zero_le _)

/-- `pure` makes no query. -/
theorem EBound.pure (a : α) (k : ℕ) :
    EBound (Pure.pure a : StateT E (StateT ρ (OracleComp (unifSpec + S))) α) q k :=
  fun e => by rw [StateT.run_pure]; exact SBound.pure _ _

/-- `get` makes no query. -/
theorem EBound.get :
    EBound (MonadState.get : StateT E (StateT ρ (OracleComp (unifSpec + S))) E) q 0 :=
  fun e => by rw [StateT.run_get]; exact SBound.pure _ _

/-- `set` makes no query. -/
theorem EBound.set (e' : E) :
    EBound (MonadStateOf.set e' : StateT E (StateT ρ (OracleComp (unifSpec + S))) PUnit) q 0 :=
  fun e => by rw [StateT.run_set]; exact SBound.pure _ _

/-- A bound that holds in both branches holds for the conditional. -/
theorem EBound.ite {c : Prop} [Decidable c]
    {x y : StateT E (StateT ρ (OracleComp (unifSpec + S))) α} {k : ℕ}
    (hx : EBound x q k) (hy : EBound y q k) : EBound (if c then x else y) q k := by
  split <;> assumption

/-- The run of a lifted computation has the bound of the computation. -/
theorem SBound.runLift {y : StateT ρ (OracleComp (unifSpec + S)) α} {k : ℕ}
    (h : SBound y q k) (e : E) :
    SBound ((_root_.liftM y : StateT E (StateT ρ (OracleComp (unifSpec + S))) α).run e) q k := by
  change SBound ((StateT.lift y : StateT E (StateT ρ (OracleComp (unifSpec + S))) α).run e) q k
  rw [StateT.run_lift]
  exact SBound.bind h (fun _ => SBound.pure _ _) (le_refl _)

/-- A lifted computation has the bound of the computation. -/
theorem EBound.lift {y : StateT ρ (OracleComp (unifSpec + S)) α} {k : ℕ} (h : SBound y q k) :
    EBound (_root_.liftM y : StateT E (StateT ρ (OracleComp (unifSpec + S))) α) q k :=
  fun e => SBound.runLift h e

variable (inv : E → Prop)

/-- Every run of `x` from `e` ends in an environment with `inv`. -/
def EPresAt (e : E) (x : StateT E (StateT ρ (OracleComp (unifSpec + S))) α) : Prop :=
  ∀ r, ∀ z ∈ support ((x.run e).run r), inv z.1.2

variable {inv}

/-- `pure` keeps the environment. -/
theorem EPresAt.pure {e : E} (he : inv e) (a : α) :
    EPresAt inv e (Pure.pure a : StateT E (StateT ρ (OracleComp (unifSpec + S))) α) := by
  intro r z hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact he

/-- `get` passes the current environment to the continuation. -/
theorem EPresAt.get_bind {e : E} {f : E → StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    (h : EPresAt inv e (f e)) : EPresAt inv e (MonadState.get >>= f) := by
  intro r z hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  exact h r z hz

/-- `set e'` continues from `e'`. -/
theorem EPresAt.set_bind {e e' : E}
    {f : PUnit → StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    (h : EPresAt inv e' (f ())) : EPresAt inv e (MonadStateOf.set e' >>= f) := by
  intro r z hz
  simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
  exact h r z hz

/-- `set e'` ends in `e'`. -/
theorem EPresAt.set {e e' : E} (h : inv e') :
    EPresAt inv e
      (MonadStateOf.set e' : StateT E (StateT ρ (OracleComp (unifSpec + S))) PUnit) := by
  intro r z hz
  simp only [StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact h

/-- A lifted computation keeps the environment. -/
theorem EPresAt.lift_bind {e : E} {y : StateT ρ (OracleComp (unifSpec + S)) β}
    {f : β → StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    (h : ∀ a, EPresAt inv e (f a)) : EPresAt inv e (_root_.liftM y >>= f) := by
  intro r z hz
  change z ∈ support (((StateT.lift y >>= f).run e).run r) at hz
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hz
  obtain ⟨a, -, hz⟩ := hz
  exact h a.1 a.2 z hz

/-- A lifted computation keeps the environment. -/
theorem EPresAt.lift {e : E} (he : inv e) (y : StateT ρ (OracleComp (unifSpec + S)) β) :
    EPresAt inv e (_root_.liftM y : StateT E (StateT ρ (OracleComp (unifSpec + S))) β) := by
  have h := EPresAt.lift_bind (inv := inv) (e := e) (y := y) (f := Pure.pure)
    (fun a => EPresAt.pure he a)
  simpa using h

end Env

section Credit

variable {ιT : Type} {T : OracleSpec.{0, 0} ιT} {qT : ιT → Prop} [DecidablePred qT]
  {γ δ : Type}

/-- Continuation form of a bound with an output-dependent residual credit `Ψ`: followed by any
continuation that makes at most `c + Ψ z` queries after the output `z`, the computation makes at
most `c + k` queries. -/
def CredBound (oa : OracleComp T γ) (qT : ιT → Prop) [DecidablePred qT] (Ψ : γ → ℕ) (k : ℕ) :
    Prop :=
  ∀ (β : Type) (cont : γ → OracleComp T β) (c : ℕ),
    (∀ z ∈ support oa, (cont z).IsQueryBoundP qT (c + Ψ z)) →
    (oa >>= cont).IsQueryBoundP qT (c + k)

/-- A computation with at most `k₁` queries, whose outputs each leave a credit of at most
`k - k₁`. -/
theorem CredBound.of_bound {oa : OracleComp T γ} {Ψ : γ → ℕ} {k₁ k : ℕ}
    (h : oa.IsQueryBoundP qT k₁) (hk₁ : k₁ ≤ k) (hk : ∀ z ∈ support oa, k₁ + Ψ z ≤ k) :
    CredBound oa qT Ψ k := by
  intro β cont c hc
  refine (isQueryBoundP_bind (m := c + (k - k₁)) h fun z hz => (hc z hz).mono ?_).mono ?_
  · have := hk z hz; omega
  · omega

/-- `pure a` with the credit `Ψ a ≤ k`. -/
theorem CredBound.pure (a : γ) {Ψ : γ → ℕ} {k : ℕ} (hk : Ψ a ≤ k) :
    CredBound (Pure.pure a : OracleComp T γ) qT Ψ k := by
  intro β cont c hc
  simp only [pure_bind]
  exact (hc a (by simp)).mono (by omega)

/-- The credit of a bind: the first part hands the credit `Ψx a` to the continuation. -/
theorem CredBound.bind {x : OracleComp T γ} {f : γ → OracleComp T δ} {Ψx : γ → ℕ}
    {Ψ : δ → ℕ} {k : ℕ} (hx : CredBound x qT Ψx k)
    (hf : ∀ a ∈ support x, CredBound (f a) qT Ψ (Ψx a)) :
    CredBound (x >>= f) qT Ψ k := by
  intro β cont c hc
  rw [bind_assoc]
  refine hx β (fun a => f a >>= cont) c fun a ha => hf a ha β cont c fun z hz => hc z ?_
  rw [mem_support_bind_iff]
  exact ⟨a, ha, hz⟩

/-- The credit of a mapped computation. -/
theorem CredBound.map {x : OracleComp T γ} (f : γ → δ) {Ψ : δ → ℕ} {k : ℕ}
    (h : CredBound x qT (Ψ ∘ f) k) : CredBound (f <$> x) qT Ψ k := by
  intro β cont c hc
  rw [bind_map_left]
  exact h β (cont ∘ f) c fun z hz => hc (f z) (by simp only [support_map]; exact ⟨z, hz, rfl⟩)

/-- A larger bound also holds. -/
theorem CredBound.mono {oa : OracleComp T γ} {Ψ : γ → ℕ} {k k' : ℕ}
    (h : CredBound oa qT Ψ k) (hk : k ≤ k') : CredBound oa qT Ψ k' :=
  fun β cont c hc => (h β cont c hc).mono (by omega)

end Credit

section StateCredit

variable {γ E : Type}

/-- Credit form over the reduction state: every run of `x`, followed by a continuation that
makes at most `c + Ψ a` queries after the output `a`, makes at most `c + k` queries. -/
def SCred (q : ℕ ⊕ ιS → Prop) [DecidablePred q] (Ψ : γ → ℕ) (k : ℕ)
    (x : StateT ρ (OracleComp (unifSpec + S)) γ) : Prop :=
  ∀ r, CredBound (x.run r) q (fun z => Ψ z.1) k

/-- A computation with at most `k₁` queries and a credit of at most `k - k₁` after each output. -/
theorem SCred.of_sbound {x : StateT ρ (OracleComp (unifSpec + S)) γ} {Ψ : γ → ℕ} {k₁ k : ℕ}
    (h : SBound x q k₁) (hk₁ : k₁ ≤ k) (hΨ : ∀ a, k₁ + Ψ a ≤ k) : SCred q Ψ k x :=
  fun r => CredBound.of_bound (h r) hk₁ fun z _ => hΨ z.1

/-- `pure a` with the credit `Ψ a ≤ k`. -/
theorem SCred.pure {Ψ : γ → ℕ} {k : ℕ} (a : γ) (h : Ψ a ≤ k) :
    SCred q Ψ k (Pure.pure a : StateT ρ (OracleComp (unifSpec + S)) γ) := fun r => by
  rw [StateT.run_pure]
  exact CredBound.pure _ h

/-- The credit of a bind: the first part hands the credit `Ψx a` to the continuation. -/
theorem SCred.bind {x : StateT ρ (OracleComp (unifSpec + S)) γ}
    {f : γ → StateT ρ (OracleComp (unifSpec + S)) α} {Ψx : γ → ℕ} {Ψ : α → ℕ} {k : ℕ}
    (hx : SCred q Ψx k x) (hf : ∀ a, SCred q Ψ (Ψx a) (f a)) : SCred q Ψ k (x >>= f) :=
  fun r => by
    rw [StateT.run_bind]
    exact CredBound.bind (hx r) fun z _ => hf z.1 z.2

/-- Credit form over an environment `E`, from the environment `e`, with the credit `Φ` of the
final environment. -/
def ECred (q : ℕ ⊕ ιS → Prop) [DecidablePred q] (Φ : E → ℕ) (k : ℕ) (e : E)
    (x : StateT E (StateT ρ (OracleComp (unifSpec + S))) α) : Prop :=
  ∀ r, CredBound ((x.run e).run r) q (fun z => Φ z.1.2) k

variable {Φ : E → ℕ} {k : ℕ}

/-- `pure` keeps the environment, whose credit is at most `k`. -/
theorem ECred.pure {e : E} (a : α) (h : Φ e ≤ k) :
    ECred q Φ k e (Pure.pure a : StateT E (StateT ρ (OracleComp (unifSpec + S))) α) :=
  fun r => by
    simp only [StateT.run_pure]
    exact CredBound.pure _ h

/-- `get` passes the current environment to the continuation. -/
theorem ECred.get_bind {e : E} {f : E → StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    (h : ECred q Φ k e (f e)) : ECred q Φ k e (MonadState.get >>= f) := fun r => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact h r

/-- `set e'` continues from `e'`. -/
theorem ECred.set_bind {e e' : E}
    {f : PUnit → StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    (h : ECred q Φ k e' (f ())) : ECred q Φ k e (MonadStateOf.set e' >>= f) := fun r => by
  simp only [StateT.run_bind, StateT.run_set, pure_bind]
  exact h r

/-- A lifted computation with the credit `Ψ` keeps the environment. -/
theorem ECred.lift_bind {e : E} {y : StateT ρ (OracleComp (unifSpec + S)) β}
    {f : β → StateT E (StateT ρ (OracleComp (unifSpec + S))) α} {Ψ : β → ℕ}
    (hy : SCred q Ψ k y) (hf : ∀ a, ECred q Φ (Ψ a) e (f a)) :
    ECred q Φ k e (_root_.liftM y >>= f) := fun r => by
  change CredBound (((StateT.lift y >>= f).run e).run r) q _ k
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact CredBound.bind (hy r) fun z _ => hf z.1 z.2

/-- A lifted computation that makes no query keeps the environment. -/
theorem ECred.lift_bind_zero {e : E} {y : StateT ρ (OracleComp (unifSpec + S)) β}
    {f : β → StateT E (StateT ρ (OracleComp (unifSpec + S))) α}
    (hy : SBound y q 0) (hf : ∀ a, ECred q Φ k e (f a)) :
    ECred q Φ k e (_root_.liftM y >>= f) :=
  ECred.lift_bind (Ψ := fun _ => k)
    (SCred.of_sbound hy (Nat.zero_le _) fun _ => le_of_eq (Nat.zero_add _)) hf

/-- A lifted computation that makes no query keeps the environment. -/
theorem ECred.lift {e : E} {y : StateT ρ (OracleComp (unifSpec + S)) β} (hy : SBound y q 0)
    (h : Φ e ≤ k) :
    ECred q Φ k e (_root_.liftM y : StateT E (StateT ρ (OracleComp (unifSpec + S))) β) := by
  have := ECred.lift_bind (Φ := Φ) (e := e) (f := Pure.pure) (Ψ := fun _ => k)
    (SCred.of_sbound hy (Nat.zero_le _) fun _ => le_of_eq (Nat.zero_add _))
    fun a => ECred.pure a h
  simpa using this

end StateCredit

section Stage

variable {ιA : Type} {specA : OracleSpec.{0, 0} ιA} {E : Type}

/-- The nested run of a stage is the run of the flattened handler, reassociated. -/
theorem run_run_simulateQ_eq_map_flat
    (impl : QueryImpl specA (StateT E (StateT ρ (OracleComp (unifSpec + S)))))
    (oa : OracleComp specA α) (e : E) (r : ρ) :
    ((simulateQ impl oa).run e).run r =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ impl.flattenStateT oa).run (e, r) := by
  rw [simulateQ_flattenStateT_run]
  simp

/-- One step of the flattened handler is the nested step, reassociated. -/
theorem flattenStateT_run
    (impl : QueryImpl specA (StateT E (StateT ρ (OracleComp (unifSpec + S))))) (i : ιA)
    (e : E) (r : ρ) :
    (impl.flattenStateT i).run (e, r) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> ((impl i).run e).run r := rfl

/-- **Stage bound.** If every step from an environment with `inv` keeps `inv` and makes at most
`cost i ≤ [p i]` queries in `q`, then a run of `oa` that makes at most `n` queries in `p` makes
at most `n` queries in `q` from every environment with `inv`. -/
theorem stage_bound (impl : QueryImpl specA (StateT E (StateT ρ (OracleComp (unifSpec + S)))))
    (inv : E → Prop) (cost : ιA → ℕ) {p : ιA → Prop} [DecidablePred p]
    (hpres : ∀ i e, inv e → EPresAt inv e (impl i))
    (hstep : ∀ i e, inv e → SBound ((impl i).run e) q (cost i))
    (hp : ∀ i, cost i ≤ if p i then 1 else 0)
    (oa : OracleComp specA α) (n : ℕ) (h : oa.IsQueryBoundP p n) (e : E) (he : inv e) :
    SBound ((simulateQ impl oa).run e) q n := by
  intro r
  rw [run_run_simulateQ_eq_map_flat, isQueryBoundP_map_iff]
  have key := transfer_const_cost impl.flattenStateT (q := q) (fun s => inv s.1) (fun _ => 0)
    (fun i s hs z hz => by
      rw [flattenStateT_run, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hpres i s.1 hs s.2 w hw)
    (fun i s hs => ⟨cost i, by simpa using hp i, by
      rw [flattenStateT_run, isQueryBoundP_map_iff]; exact hstep i s.1 hs s.2,
      fun _ _ => Nat.zero_le _⟩)
    oa n h (e, r) he
  simpa using key

/-- **Stage bound with a credit.** If every step, followed by a continuation, satisfies the credit
condition for `Φ`, then a run of `oa` that makes at most `n` queries in `p` makes at most
`n + Φ e` queries in `q`. -/
theorem stage_credit (impl : QueryImpl specA (StateT E (StateT ρ (OracleComp (unifSpec + S)))))
    (Φ : E → ℕ) {p : ιA → Prop} [DecidablePred p]
    (hstep : ∀ i e r, CredBound (((impl i).run e).run r) q (fun z => Φ z.1.2)
      ((if p i then 1 else 0) + Φ e))
    (oa : OracleComp specA α) (n : ℕ) (h : oa.IsQueryBoundP p n) (e : E) :
    SBound ((simulateQ impl oa).run e) q (n + Φ e) := by
  intro r
  rw [run_run_simulateQ_eq_map_flat, isQueryBoundP_map_iff]
  have key := transfer_credit impl.flattenStateT (q := q) (fun _ => True) (fun s => Φ s.1)
    (fun _ _ _ _ _ => trivial)
    (fun i s _ β k c hk => by
      have hc := (CredBound.map (fun z : (specA.Range i × E) × ρ => (z.1.1, (z.1.2, z.2)))
        (Ψ := fun s => Φ s.2.1)
        (hstep i s.1 s.2)) β k c (by rw [← flattenStateT_run]; exact hk)
      rw [← flattenStateT_run] at hc
      exact hc.mono (by dsimp only; omega))
    oa n h (e, r) trivial
  simpa using key

end Stage

section Runs

variable {K UK TK W : Type}

/-- `simRun` makes at most `nch + npo` queries in `q` when the challenge stage makes at most
`nch` from every environment, the key-distinguishing stage at most `npo` from every environment
with `challengeDone`, and the other parts none. -/
theorem simRun_sbound [SampleableType K]
    (lift : ProbCompLift (StateT ρ (OracleComp (unifSpec + S))))
    {proto : AKE.UAKE.Scheme (StateT ρ (OracleComp (unifSpec + S))) K UK TK W}
    (A : AKE.UAKE.Adversary proto) (nch npo : ℕ)
    (hsetup : SBound proto.setup q 0)
    (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hinit : ∀ uk, SBound (proto.U.init uk) q 0)
    (hout : ∀ st, SBound (proto.U.output st) q 0)
    (hch : ∀ tk uk w e,
      SBound ((simulateQ (AKE.UAKE.oracleImpl lift proto tk) (A.challenge uk w)).run e) q nch)
    (hpo : ∀ tk st k (e : AKE.UAKE.Env proto), e.challengeDone = true →
      SBound ((simulateQ (AKE.UAKE.oracleImpl lift proto tk) (A.post st k)).run e) q npo) :
    SBound (simRun lift A) q (nch + npo) := by
  unfold simRun AKE.UAKE.challengeSession
  simp only [bind_assoc]
  refine SBound.bind_zero hsetup fun ukt => ?_
  refine SBound.bind_zero (hlift _) fun b => ?_
  refine SBound.bind_zero (hinit _) fun u0 => ?_
  refine SBound.bind (hch _ _ _ _) (fun z => ?_) (Nat.le_add_right _ _)
  refine SBound.bind_zero (hout _) fun k0 => ?_
  simp only [pure_bind, Nat.add_sub_cancel_left]
  split
  · exact SBound.bind (hpo _ _ _ _ rfl) (fun _ => SBound.pure _ _) (le_refl _)
  · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    exact SBound.bind_zero (hlift _) fun _ =>
      SBound.bind (hpo _ _ _ _ rfl) (fun _ => SBound.pure _ _) (le_refl _)

/-- `simChallenge` makes at most `nch` queries in `q` when its challenge stage does and the
other parts make none. -/
theorem simChallenge_sbound (lift : ProbCompLift (StateT ρ (OracleComp (unifSpec + S))))
    {proto : AKE.UAKE.Scheme (StateT ρ (OracleComp (unifSpec + S))) K UK TK W}
    (A : AKE.UAKE.Adversary proto) (nch : ℕ)
    (hsetup : SBound proto.setup q 0)
    (hinit : ∀ uk, SBound (proto.U.init uk) q 0)
    (hout : ∀ st, SBound (proto.U.output st) q 0)
    (hch : ∀ tk uk w e,
      SBound ((simulateQ (AKE.UAKE.oracleImpl lift proto tk) (A.challenge uk w)).run e) q nch) :
    SBound (simChallenge lift A) q nch := by
  unfold simChallenge AKE.UAKE.challengeSession
  simp only [bind_assoc]
  refine SBound.bind_zero hsetup fun ukt => ?_
  refine SBound.bind_zero (hinit _) fun u0 => ?_
  refine SBound.bind (hch _ _ _ _) (fun z => ?_) (le_refl _)
  refine SBound.bind_zero (hout _) fun k0 => ?_
  simp only [pure_bind]
  exact SBound.pure _ _

end Runs

section Logged

/-- A flattened run of the two stages: the environments after each stage, Bob's long-term input,
the challenge bit, the guess, and the state of `σ` after each stage. -/
structure NFRun (E TK σ : Type) where
  /-- The environment after the challenge stage. -/
  envCh : E
  /-- Bob's long-term input. -/
  tk : TK
  /-- The environment after the key-distinguishing stage. -/
  envPo : E
  /-- The challenge bit. -/
  b : Bool
  /-- The guess. -/
  guess : Bool
  /-- The state after the challenge stage. -/
  sCh : σ
  /-- The state after the key-distinguishing stage. -/
  sPo : σ

section NF

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ E UK TK St K : Type} [SampleableType K]

/-- The replacement key: drawn exactly when the challenge key `k` exists. -/
noncomputable def drawK1 (k : Option K) : ProbComp (Option K) :=
  if k.isNone then pure none else some <$> ($ᵗ K)

/-- The flattened run of `simRun`. -/
noncomputable def runNF (setupR : ProbComp ((UK × TK) × σ))
    (impl : TK → QueryImpl spec (StateT (E × σ) ProbComp))
    (initE : UK → E) (doneE : E → E) (keyOf : E → Option K)
    (ch : UK → OracleComp spec St) (po : St → Option K → OracleComp spec Bool) :
    ProbComp (NFRun E TK σ) := do
  let p ← setupR
  let b ← $ᵗ Bool
  let z ← (simulateQ (impl p.1.2) (ch p.1.1)).run (initE p.1.1, p.2)
  let K1 ← drawK1 (keyOf z.2.1)
  let w ← (simulateQ (impl p.1.2) (po z.1 (if b then K1 else keyOf z.2.1))).run
    (doneE z.2.1, z.2.2)
  pure ⟨z.2.1, p.1.2, w.2.1, b, w.1, z.2.2, w.2.2⟩

/-- The flattened run of `simChallenge`. -/
noncomputable def chNF (setupR : ProbComp ((UK × TK) × σ))
    (impl : TK → QueryImpl spec (StateT (E × σ) ProbComp))
    (initE : UK → E) (ch : UK → OracleComp spec St) : ProbComp ((E × TK) × σ) := do
  let p ← setupR
  let z ← (simulateQ (impl p.1.2) (ch p.1.1)).run (initE p.1.1, p.2)
  pure ((z.2.1, p.1.2), z.2.2)

end NF

variable {σ : Type}

/-- The nested run of a stage over `StateT σ ProbComp` is the run of the flattened handler,
reassociated. -/
theorem run_run_flat {ι : Type} {spec : OracleSpec.{0, 0} ι} {E α : Type}
    (impl : QueryImpl spec (StateT E (StateT σ ProbComp))) (oa : OracleComp spec α) (e : E)
    (s : σ) : ((simulateQ impl oa).run e).run s =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ impl.flattenStateT oa).run (e, s) := by
  rw [simulateQ_flattenStateT_run]
  simp

/-- A draw lifted into `StateT σ ProbComp` keeps the state. -/
theorem liftRun {α : Type} (x : ProbComp α) (s : σ) :
    ((ProbCompLift.ofMonadLift (StateT σ ProbComp)).liftProbComp.toFun α x).run s =
      (fun a => (a, s)) <$> x := by
  change (StateT.lift x).run s = _
  simp [StateT.run_lift]

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {η τ : Type}
  {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n}

/-- Alice's output on a state. -/
def aliceOut {τ : Type} : AliceState t Msg τ → Option (Option t.Key)
  | .done _ av _ _ => some (some av.keys.root)
  | _ => none

/-- Alice's key on an environment. -/
def keyOf (e : AKE.UAKE.Env (uakeSim prm H)) : Option t.Key :=
  (aliceOut (e.challenge.state : AliceState t Msg τ)).join

/-- The environment at the start of the challenge stage. -/
def initE (uk : AliceLT t Msg) : AKE.UAKE.Env (uakeSim prm H) :=
  ⟨0, ⟨.start uk, ⟨[]⟩⟩, false, []⟩

/-- The environment at the start of the key-distinguishing stage. -/
def doneE (e : AKE.UAKE.Env (uakeSim prm H)) : AKE.UAKE.Env (uakeSim prm H) :=
  { e with challengeDone := true }

/-- The challenge result of an environment after the challenge stage. -/
def crOf (e : AKE.UAKE.Env (uakeSim prm H)) : AKE.UAKE.ChallengeResult (uakeSim prm H) :=
  ⟨keyOf e, e.challenge.transcript, e.tSessions.map (·.transcript)⟩

/-- The run of `simRun` that a flattened run describes. -/
def mkRun {σ : Type} (y : NFRun (AKE.UAKE.Env (uakeSim prm H)) (BobLT t) σ) :
    SimRun (uakeSim prm H) :=
  ⟨crOf y.envCh, y.envCh, y.tk, y.envPo, y.b, y.guess⟩

theorem uakeSim_U_init (uk : AliceLT t Msg) :
    (uakeSim prm H).U.init uk = pure (.waitForMsg (.start uk)) := rfl

theorem uakeSim_U_output (st : (uakeSim prm H).U.State) :
    (uakeSim prm H).U.output st = pure (aliceOut (st : AliceState t Msg τ)) := by
  cases (st : AliceState t Msg τ) <;> rfl

variable [SampleableType t.Key] {H : Hooks t Msg C η τ (StateT σ ProbComp)}

/-- **`simRun` over `StateT σ ProbComp`**: the run from `s₀` is the image of `runNF`. -/
theorem simRun_logged (A : AKE.UAKE.Adversary (uakeSim prm H)) (s₀ : σ) :
    (simRun (ProbCompLift.ofMonadLift (StateT σ ProbComp)) A).run s₀ =
      (fun y => (mkRun y, y.sPo)) <$> runNF (H.setup.run s₀)
        (fun tk => (AKE.UAKE.oracleImpl (ProbCompLift.ofMonadLift (StateT σ ProbComp))
          (uakeSim prm H) tk).flattenStateT) initE doneE keyOf
        (fun uk => A.challenge uk none) A.post := by
  simp only [simRun, AKE.UAKE.challengeSession, runNF, StateT.run_bind, map_bind, liftRun,
    bind_map_left]
  congr 1; funext p
  congr 1; funext b
  simp only [uakeSim_U_init, uakeSim_U_output, StateT.run_pure, pure_bind, bind_assoc,
    run_run_flat, bind_map_left]
  congr 1; funext x
  by_cases hk : (aliceOut (x.2.1.challenge.state : AliceState t Msg τ)).join.isNone = true
  · simp only [drawK1, hk, ↓reduceIte, keyOf, StateT.run_bind, run_run_flat,
      bind_map_left, StateT.run_pure, map_pure, pure_bind]
    rfl
  · simp only [drawK1, hk, Bool.false_eq_true, ↓reduceIte, keyOf, StateT.run_bind, run_run_flat,
      bind_map_left, StateT.run_pure, map_pure, liftRun]
    rfl

omit [SampleableType t.Key] in
/-- **`simChallenge` over `StateT σ ProbComp`**: the run from `s₀` is the image of `chNF`. -/
theorem simChallenge_logged (A : AKE.UAKE.Adversary (uakeSim prm H)) (s₀ : σ) :
    (simChallenge (ProbCompLift.ofMonadLift (StateT σ ProbComp)) A).run s₀ =
      (fun y => ((crOf y.1.1, y.1.1, y.1.2), y.2)) <$> chNF (H.setup.run s₀)
        (fun tk => (AKE.UAKE.oracleImpl (ProbCompLift.ofMonadLift (StateT σ ProbComp))
          (uakeSim prm H) tk).flattenStateT) initE (fun uk => A.challenge uk none) := by
  simp only [simChallenge, AKE.UAKE.challengeSession, chNF, StateT.run_bind, map_bind,
    bind_map_left, uakeSim_U_init, uakeSim_U_output, StateT.run_pure, pure_bind, bind_assoc,
    run_run_flat, map_pure]
  rfl

end Logged

end Flatten

end Protocols.Models.PQXDHGen.UAKE
