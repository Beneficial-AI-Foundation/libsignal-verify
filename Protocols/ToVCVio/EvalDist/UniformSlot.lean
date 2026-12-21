/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# Averaging over a uniform index

`prEvent_uniformSlot_eq_avg` writes the probability of an event after a uniform draw of an index
below `N` (for `0 < N`) as the average over the indices of the probabilities of the event.
-/
open OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp

theorem prEvent_uniformSlot_eq_avg (N : ℕ) (hN : 0 < N) {α : Type} (X : ℕ → ProbComp α)
    (E : α → Prop) :
    Pr{let i ← ((fun i => i.val) <$> $[0..N - 1] : ProbComp ℕ); let a ← X i}[E a] =
      (N : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range N, Pr{let a ← X i}[E a] := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let _ : MeasurableSpace (Fin (n + 1)) := ⊤
  have h : Pr{let i ← ((fun i => i.val) <$> $[0..n + 1 - 1] : ProbComp ℕ); let a ← X i}[E a] =
      prEvent ($[0..n] >>= fun i => E <$> X i.val) := by
    simp only [bind_map_left]
    rfl
  rw [h, prEvent_bind_of_discrete, ProbComp.lintegral_evalDist_uniformFin,
    Fin.sum_univ_eq_sum_range (fun i => prEvent (E <$> X i)) (n + 1), ENNReal.div_eq_inv_mul]
  push_cast
  rfl

end OracleComp
