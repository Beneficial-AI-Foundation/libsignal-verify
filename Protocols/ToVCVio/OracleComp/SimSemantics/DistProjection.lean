/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Distributional projection of a stateful simulation

`map_run_simulateQ_evalDistEq` projects the states of a simulation along `proj`: if every step
from a state with the invariant `inv`, projected, has the distribution of the step of the second
handler from the projected state, then so does the whole projected run. This is the
distributional form of `map_run_simulateQ_eq_of_query_map_eq_inv'`, which needs equality of the
projected steps.
-/
open OracleSpec OracleComp

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ₁ σ₂ α : Type}

/-- Distributional projection with a reachable-state invariant. -/
theorem map_run_simulateQ_evalDistEq (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp)) (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hstep : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =ᵈ (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, map_bind]
    calc ((impl₁ t).run s >>= fun z => Prod.map id proj <$> (simulateQ impl₁ (k z.1)).run z.2)
        =ᵈ ((impl₁ t).run s >>= fun z => (simulateQ impl₂ (k z.1)).run (proj z.2)) :=
          EvalDistEq.bind_congr_of_support _ fun z hz => ih z.1 z.2 (hinv t s hs z hz)
      _ = (Prod.map id proj <$> (impl₁ t).run s >>= fun z =>
            (simulateQ impl₂ (k z.1)).run z.2) := by
          simp only [bind_map_left, Prod.map_fst, Prod.map_snd, id_eq]
      _ =ᵈ ((impl₂ t).run (proj s) >>= fun z => (simulateQ impl₂ (k z.1)).run z.2) :=
          EvalDistEq.bind (hstep t s hs) fun _ => EvalDistEq.rfl

end OracleComp
