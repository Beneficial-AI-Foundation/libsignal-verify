/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Transfer of query bounds through a stateful simulation with a credit

A handler `impl : QueryImpl spec (StateT σ (OracleComp spec'))` answers the source queries of a
computation with target queries. `transfer_credit` bounds the target queries of the simulated
computation by the source budget plus a credit `Φ s` of the start state. The step condition
`StepCredit` is stated against an arbitrary continuation: if the continuation makes at most
`c + Φ z.2` target queries after every step output `z`, then the step followed by the
continuation makes at most `c + [p t] + Φ s`. So the cost of one step may differ between its
outputs, as long as each output pays with the credit it leaves. No query index needs a
`Fintype` instance.

`transfer_const_cost` is the special case of a step whose cost is bounded by a constant.
`isQueryBoundP_liftComp_inr_zero` shows that a lifted `ProbComp` asks no query of the right
summand, and `IsQueryBoundP.or_add` adds the budgets of two predicates.
-/

open OracleSpec

namespace OracleComp

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {σ α : Type}

/-- The step condition with credit `Φ`, in continuation-passing form: from a state `s` with
`inv s`, a step on the source query `t` followed by any continuation that makes at most
`c + Φ z.2` target queries after each output `z` makes at most `c + [p t] + Φ s` target
queries. -/
def StepCredit (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (p : ι → Prop)
    [DecidablePred p] (q : ι' → Prop) [DecidablePred q] (inv : σ → Prop) (Φ : σ → ℕ) : Prop :=
  ∀ t s, inv s → ∀ (β : Type) (k : spec.Range t × σ → OracleComp spec' β) (c : ℕ),
    (∀ z ∈ support ((impl t).run s), (k z).IsQueryBoundP q (c + Φ z.2)) →
    ((impl t).run s >>= k).IsQueryBoundP q (c + (if p t then 1 else 0) + Φ s)

/-- Transfer with a credit, in continuation-passing form: a source budget `n` and the credit
`Φ s` of the start state pay for the simulation and for any continuation that is bounded by its
own budget `c` plus the credit left in the final state. -/
theorem transfer_credit_cont (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    (inv : σ → Prop) (Φ : σ → ℕ)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hstep : StepCredit impl p q inv Φ) (oa : OracleComp spec α) :
    ∀ (n : ℕ), oa.IsQueryBoundP p n → ∀ s, inv s → ∀ (β : Type)
      (k : α × σ → OracleComp spec' β) (c : ℕ),
      (∀ z ∈ support ((simulateQ impl oa).run s), (k z).IsQueryBoundP q (c + Φ z.2)) →
      ((simulateQ impl oa).run s >>= k).IsQueryBoundP q (c + n + Φ s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ s _ β k c hk
    simp only [simulateQ_pure, StateT.run_pure, pure_bind] at hk ⊢
    exact (hk (a, s) (by simp)).mono (by dsimp only; omega)
  | query_bind t mx ih =>
    intro n hn s hs β k c hk
    rw [isQueryBoundP_query_bind_iff] at hn
    rw [run_simulateQ_query_bind, bind_assoc]
    -- the source budget left after this query
    have hcont : ∀ z ∈ support ((impl t).run s),
        ((simulateQ impl (mx z.1)).run z.2 >>= k).IsQueryBoundP q
          ((c + if p t then n - 1 else n) + Φ z.2) := by
      intro z hz
      refine (ih z.1 _ (hn.2 z.1) z.2 (hinv t s hs z hz) β k c fun w hw => hk w ?_).mono
        (by omega)
      rw [run_simulateQ_query_bind, mem_support_bind_iff]
      exact ⟨z, hz, hw⟩
    refine (hstep t s hs β _ _ hcont).mono ?_
    rcases hn.1 with h | h <;> by_cases hpt : p t <;> simp_all

/-- Transfer with a credit: the simulation makes at most `n + Φ s` target queries. -/
theorem transfer_credit (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    (inv : σ → Prop) (Φ : σ → ℕ)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hstep : StepCredit impl p q inv Φ) (oa : OracleComp spec α) (n : ℕ)
    (h : oa.IsQueryBoundP p n) (s : σ) (hs : inv s) :
    ((simulateQ impl oa).run s).IsQueryBoundP q (n + Φ s) := by
  have := transfer_credit_cont impl inv Φ hinv hstep oa n h s hs _ pure 0
    (fun z _ => by simp [isQueryBoundP_pure])
  simpa using this

/-- A step whose target queries are bounded by a constant `k`, with the credit after the step at
most the budget left, satisfies the step condition. -/
theorem stepCredit_of_const_cost (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    (inv : σ → Prop) (Φ : σ → ℕ)
    (hstep : ∀ t s, inv s → ∃ k, k ≤ (if p t then 1 else 0) + Φ s ∧
      ((impl t).run s).IsQueryBoundP q k ∧
      ∀ z ∈ support ((impl t).run s), Φ z.2 ≤ (if p t then 1 else 0) + Φ s - k) :
    StepCredit impl p q inv Φ := by
  intro t s hs β kc c hk
  obtain ⟨k, hk₁, hb, hΦ⟩ := hstep t s hs
  refine (isQueryBoundP_bind hb fun z hz => (hk z hz).mono
    (Nat.add_le_add_left (hΦ z hz) c)).mono ?_
  omega

/-- Transfer for steps whose target queries are bounded by a constant. -/
theorem transfer_const_cost (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    (inv : σ → Prop) (Φ : σ → ℕ)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hstep : ∀ t s, inv s → ∃ k, k ≤ (if p t then 1 else 0) + Φ s ∧
      ((impl t).run s).IsQueryBoundP q k ∧
      ∀ z ∈ support ((impl t).run s), Φ z.2 ≤ (if p t then 1 else 0) + Φ s - k)
    (oa : OracleComp spec α) (n : ℕ) (h : oa.IsQueryBoundP p n) (s : σ) (hs : inv s) :
    ((simulateQ impl oa).run s).IsQueryBoundP q (n + Φ s) :=
  transfer_credit impl inv Φ hinv (stepCredit_of_const_cost impl inv Φ hstep) oa n h s hs

section

variable {ι₀ : Type} (S : OracleSpec ι₀)

/-- A `ProbComp` lifted to `unifSpec + S` asks no query of `S`. -/
theorem isQueryBoundP_liftComp_inr_zero {β : Type} (y : ProbComp β) :
    (liftComp y (unifSpec + S)).IsQueryBoundP (· matches Sum.inr _) 0 := by
  induction y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      rw [liftComp_bind, liftComp_query]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (by
          rw [OracleComp.isQueryBoundP_map_iff]
          change (liftM (OracleSpec.query (spec := unifSpec + S) (Sum.inl t)) :
            OracleComp (unifSpec + S) _).IsQueryBoundP _ 0
          rw [OracleComp.isQueryBoundP_query_iff]; simp)
        (fun u _ => by simpa using ih u)).mono le_rfl

end

/-- Bounds for two predicates add up to a bound for their disjunction. -/
theorem IsQueryBoundP.or_add {oa : OracleComp spec α} {p p' : ι → Prop} [DecidablePred p]
    [DecidablePred p'] {n m : ℕ} (h : oa.IsQueryBoundP p n) (h' : oa.IsQueryBoundP p' m) :
    oa.IsQueryBoundP (fun t => p t ∨ p' t) (n + m) := by
  induction oa using OracleComp.inductionOn generalizing n m with
  | pure x => trivial
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h h' ⊢
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h1', h2'⟩ := h'
    refine ⟨?_, fun u => (ih u (h2 u) (h2' u)).mono ?_⟩
    · by_cases hp : p t <;> by_cases hp' : p' t <;> simp_all
    · by_cases hp : p t <;> by_cases hp' : p' t <;> simp_all <;> omega

end OracleComp
