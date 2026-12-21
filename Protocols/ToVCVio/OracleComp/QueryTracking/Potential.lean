/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.OracleComp.QueryTracking.QueryBound

/-!
# Potential bounds for bad events of stateful simulations

`probEvent_simulateQ_le_potential` bounds the probability that a simulation ends in a bad state
by a potential `Φ b s`, where `b` is the remaining budget of counted queries: `Φ` dominates the
bad indicator, a counted step does not raise the expected potential above `Φ (b + 1) s`, and an
uncounted step does not raise it above `Φ b s`. The expectation after a step is written with
`Pr{let y ← mx}[y = z]`, the form of `OracleComp.lintegral_evalDist_eq_tsum_aux`.

`probEvent_simulateQ_bad_le_linear` is the linear-hazard case with potential `1{bad} + ε b`:
uncounted steps from a good state stay good, and each counted step from a good state turns bad
with probability at most `ε`. No hypothesis is needed from a bad state.
-/
open OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

/-- **Supermartingale bound.** -/
theorem probEvent_simulateQ_le_potential (impl : QueryImpl spec (StateT σ ProbComp))
    (isCounted : ι → Prop) [DecidablePred isCounted] (inv bad : σ → Prop)
    (Φ : ℕ → σ → ℝ≥0∞)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hdom : ∀ b s, inv s → bad s → 1 ≤ Φ b s)
    (hcount : ∀ t s b, inv s → isCounted t →
      ∑' z, Pr{let y ← (impl t).run s}[y = z] * Φ b z.2 ≤ Φ (b + 1) s)
    (hfree : ∀ t s b, inv s → ¬isCounted t →
      ∑' z, Pr{let y ← (impl t).run s}[y = z] * Φ b z.2 ≤ Φ b s)
    {α : Type} (oa : OracleComp spec α) :
    ∀ b : ℕ, oa.IsQueryBoundP isCounted b → ∀ s, inv s →
      Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤ Φ b s := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro b _ s hs
    rw [simulateQ_pure, StateT.run_pure, prEvent_pure]
    split_ifs with h
    · exact hdom b s hs h
    · exact zero_le
  | query_bind t k ih =>
    intro b hb s hs
    rw [isQueryBoundP_query_bind_iff] at hb
    obtain ⟨hvalid, hcont⟩ := hb
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases ht : isCounted t
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
        ⟨b - 1, by have := hvalid.resolve_left (not_not.mpr ht); omega⟩
      simp only [ht, ite_true, Nat.add_sub_cancel] at hcont
      calc _ ≤ ∑' z, Pr{let y ← (impl t).run s}[y = z] * Φ b' z.2 :=
            probEvent_bind_le_tsum _ fun z hz => ih z.1 b' (hcont z.1) z.2 (hinv t s hs z hz)
        _ ≤ Φ (b' + 1) s := hcount t s b' hs ht
    · simp only [ht, ite_false] at hcont
      calc _ ≤ ∑' z, Pr{let y ← (impl t).run s}[y = z] * Φ b z.2 :=
            probEvent_bind_le_tsum _ fun z hz => ih z.1 b (hcont z.1) z.2 (hinv t s hs z hz)
        _ ≤ Φ b s := hfree t s b hs ht

/-- The expectation of `1{bad} + c` after one step. -/
theorem tsum_indicator_add_le {β : Type} (mx : ProbComp β) (bad : β → Bool) (c : ℝ≥0∞) :
    ∑' z, Pr{let y ← mx}[y = z] * ((if bad z then 1 else 0) + c) ≤
      Pr{let y ← mx}[bad y = true] + c := by
  let _ : MeasurableSpace β := ⊤
  rw [← lintegral_evalDist_eq_tsum_aux, MeasureTheory.lintegral_add_right _ measurable_const,
    MeasureTheory.lintegral_const]
  have hp := prEvent_bind_eq_lintegral_of_discrete mx pure (fun z : β => bad z = true)
  simp only [bind_pure, prEvent_pure] at hp
  rw [hp]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le MeasureTheory.prob_le_one)

/-- **Linear hazard.** Each counted query from a good state turns bad with probability at most
`ε`; an uncounted query from a good state stays good; nothing is assumed from a bad state. -/
theorem probEvent_simulateQ_bad_le_linear (impl : QueryImpl spec (StateT σ ProbComp))
    (isCounted : ι → Prop) [DecidablePred isCounted] (inv : σ → Prop) (bad : σ → Bool)
    (ε : ℝ≥0∞)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (h_free : ∀ t s, ¬isCounted t → inv s → bad s = false →
      ∀ z ∈ support ((impl t).run s), bad z.2 = false)
    (h_hit : ∀ t s, isCounted t → inv s → bad s = false →
      Pr{let z ← (impl t).run s}[bad z.2 = true] ≤ ε)
    {α : Type} (oa : OracleComp spec α) (b : ℕ) (hb : oa.IsQueryBoundP isCounted b) (s : σ)
    (hs : inv s) :
    Pr{let z ← (simulateQ impl oa).run s}[bad z.2 = true] ≤ (if bad s then 1 else 0) + ε * b := by
  refine probEvent_simulateQ_le_potential impl isCounted inv (fun s => bad s = true)
    (fun b s => (if bad s then 1 else 0) + ε * b) hinv ?_ ?_ ?_ oa b hb s hs
  · intro b s _ h
    simp [h]
  · intro t s b hs ht
    refine (tsum_indicator_add_le ((impl t).run s) (fun z => bad z.2) (ε * b)).trans ?_
    cases hb : bad s
    · simp only [Bool.false_eq_true, ite_false, zero_add, Nat.cast_add, Nat.cast_one]
      calc Pr{let y ← (impl t).run s}[bad y.2 = true] + ε * b ≤ ε + ε * b := by
            gcongr; exact h_hit t s ht hs hb
        _ = ε * (b + 1) := by ring
    · simp only [ite_true, Nat.cast_add, Nat.cast_one]
      calc Pr{let y ← (impl t).run s}[bad y.2 = true] + ε * b ≤ 1 + ε * b := by
            gcongr; exact MeasureTheory.prob_le_one
        _ ≤ 1 + ε * (b + 1) := by gcongr; exact le_self_add
  · intro t s b hs ht
    refine (tsum_indicator_add_le ((impl t).run s) (fun z => bad z.2) (ε * b)).trans ?_
    cases hb : bad s
    · simp only [Bool.false_eq_true, ite_false, zero_add]
      rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz h => by
        rw [h_free t s ht hs hb z hz] at h; exact Bool.false_ne_true h, zero_add]
    · simp only [ite_true]
      gcongr
      exact MeasureTheory.prob_le_one

end OracleComp
