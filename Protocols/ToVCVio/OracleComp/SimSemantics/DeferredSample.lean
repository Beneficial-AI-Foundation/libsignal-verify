/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Deferred sampling in a stateful simulation

An eager world draws a hidden value `v ← D` before the simulation and runs the handler
`implE v`; a lazy world runs one handler `implL` that draws `v` at the step that first uses it
(the firing step) and stores it in the state through `stored`. `deferred_sample` shows that the
two runs have the same distribution when, before firing, both steps share a `v`-free prefix
`pre`, and after firing the two handlers agree (`after_fire`). `deferred_sample_cont` adds a
continuation that reads `v` only through the state, and `deferred_two_stage` extends the
statement to two simulation stages joined by a `v`-free boundary draw and a boundary map that
keeps the stored value.
-/
open OracleSpec OracleComp

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ β α Y : Type}

/-- After firing: the lazy handler and the eager handler with the stored value agree. -/
theorem after_fire (implE : β → QueryImpl spec (StateT σ ProbComp))
    (implL : QueryImpl spec (StateT σ ProbComp)) (stored : σ → Option β) (inv : σ → Prop)
    (h_after : ∀ t s v, inv s → stored s = some v → (implL t).run s =ᵈ (implE v t).run s)
    (h_keep : ∀ t s v, inv s → stored s = some v →
      ∀ z ∈ support ((implE v t).run s), inv z.2 ∧ stored z.2 = some v)
    (v : β) (oa : OracleComp spec α) (s : σ) (hs : inv s) (hv : stored s = some v) :
    (simulateQ implL oa).run s =ᵈ (simulateQ (implE v) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]; rfl
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    calc ((implL t).run s >>= fun z => (simulateQ implL (k z.1)).run z.2)
        =ᵈ ((implE v t).run s >>= fun z => (simulateQ implL (k z.1)).run z.2) :=
          EvalDistEq.bind (h_after t s v hs hv) fun _ => EvalDistEq.rfl
      _ =ᵈ ((implE v t).run s >>= fun z => (simulateQ (implE v) (k z.1)).run z.2) :=
          EvalDistEq.bind_congr_of_support _ fun z hz =>
            ih z.1 z.2 (h_keep t s v hs hv z hz).1 (h_keep t s v hs hv z hz).2

/-- Deferred sampling. The eager world draws `v ← D` before the simulation; the lazy world draws
it at the firing step. Hypotheses `hE` and `hL` say that before firing the two steps share the
`v`-free prefix `pre`, including the probability of not firing. -/
theorem deferred_sample (D : ProbComp β) (implE : β → QueryImpl spec (StateT σ ProbComp))
    (implL : QueryImpl spec (StateT σ ProbComp)) (stored : σ → Option β) (inv : σ → Prop)
    (pre : (t : spec.Domain) → σ → ProbComp ((spec.Range t × σ) ⊕ Y))
    (fire : (t : spec.Domain) → σ → Y → β → ProbComp (spec.Range t × σ))
    (hE : ∀ t s v, inv s → stored s = none →
      (implE v t).run s =ᵈ (pre t s >>= Sum.elim pure fun y => fire t s y v))
    (hL : ∀ t s, inv s → stored s = none →
      (implL t).run s =ᵈ (pre t s >>= Sum.elim pure fun y => D >>= fire t s y))
    (h_pre : ∀ t s, inv s → stored s = none →
      ∀ z, Sum.inl z ∈ support (pre t s) → inv z.2 ∧ stored z.2 = none)
    (h_fire : ∀ t s y v, inv s → stored s = none →
      ∀ z ∈ support (fire t s y v), inv z.2 ∧ stored z.2 = some v)
    (h_after : ∀ t s v, inv s → stored s = some v → (implL t).run s =ᵈ (implE v t).run s)
    (h_keep : ∀ t s v, inv s → stored s = some v →
      ∀ z ∈ support ((implE v t).run s), inv z.2 ∧ stored z.2 = some v)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) (hn : stored s = none) :
    (D >>= fun v => (simulateQ (implE v) oa).run s) =ᵈ (simulateQ implL oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact EvalDistEq.bind_const D _
  | query_bind t k ih =>
    simp only [run_simulateQ_query_bind]
    -- the continuations of the two worlds
    let cE : β → spec.Range t × σ → ProbComp (α × σ) := fun v z =>
      (simulateQ (implE v) (k z.1)).run z.2
    let cL : spec.Range t × σ → ProbComp (α × σ) := fun z => (simulateQ implL (k z.1)).run z.2
    calc (D >>= fun v => (implE v t).run s >>= cE v)
        =ᵈ (D >>= fun v => (pre t s >>= Sum.elim pure fun y => fire t s y v) >>= cE v) :=
          EvalDistEq.bind EvalDistEq.rfl fun v =>
            EvalDistEq.bind (hE t s v hs hn) fun _ => EvalDistEq.rfl
      _ = (D >>= fun v => pre t s >>= fun c =>
            (Sum.elim pure (fun y => fire t s y v) c) >>= cE v) := by
          simp only [bind_assoc]
      _ =ᵈ (pre t s >>= fun c => D >>= fun v =>
            (Sum.elim pure (fun y => fire t s y v) c) >>= cE v) :=
          EvalDistEq.bind_bind_swap D (pre t s) _
      _ =ᵈ (pre t s >>= fun c => (Sum.elim pure (fun y => D >>= fire t s y) c) >>= cL) := by
          refine EvalDistEq.bind_congr_of_support _ fun c hc => ?_
          rcases c with z | y
          · have hz := h_pre t s hs hn z hc
            simpa only [Sum.elim_inl, pure_bind] using ih z.1 z.2 hz.1 hz.2
          · simp only [Sum.elim_inr, bind_assoc]
            refine EvalDistEq.bind EvalDistEq.rfl fun v => ?_
            refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
            have hz' := h_fire t s y v hs hn z hz
            exact (after_fire implE implL stored inv h_after h_keep v (k z.1) z.2
              hz'.1 hz'.2).symm
      _ = ((pre t s >>= Sum.elim pure fun y => D >>= fire t s y) >>= cL) := by
          simp only [bind_assoc]
      _ =ᵈ ((implL t).run s >>= cL) :=
          EvalDistEq.bind (hL t s hs hn).symm fun _ => EvalDistEq.rfl

/-- Deferred sampling with a continuation. -/
theorem deferred_sample_cont (D : ProbComp β) (implE : β → QueryImpl spec (StateT σ ProbComp))
    (implL : QueryImpl spec (StateT σ ProbComp)) (stored : σ → Option β) (inv : σ → Prop)
    (pre : (t : spec.Domain) → σ → ProbComp ((spec.Range t × σ) ⊕ Y))
    (fire : (t : spec.Domain) → σ → Y → β → ProbComp (spec.Range t × σ))
    (hE : ∀ t s v, inv s → stored s = none →
      (implE v t).run s =ᵈ (pre t s >>= Sum.elim pure fun y => fire t s y v))
    (hL : ∀ t s, inv s → stored s = none →
      (implL t).run s =ᵈ (pre t s >>= Sum.elim pure fun y => D >>= fire t s y))
    (h_pre : ∀ t s, inv s → stored s = none →
      ∀ z, Sum.inl z ∈ support (pre t s) → inv z.2 ∧ stored z.2 = none)
    (h_fire : ∀ t s y v, inv s → stored s = none →
      ∀ z ∈ support (fire t s y v), inv z.2 ∧ stored z.2 = some v)
    (h_after : ∀ t s v, inv s → stored s = some v → (implL t).run s =ᵈ (implE v t).run s)
    (h_keep : ∀ t s v, inv s → stored s = some v →
      ∀ z ∈ support ((implE v t).run s), inv z.2 ∧ stored z.2 = some v)
    {γ : Type} (kE : β → α × σ → ProbComp γ) (kL : α × σ → ProbComp γ)
    (hk_some : ∀ v z, inv z.2 → stored z.2 = some v → kE v z =ᵈ kL z)
    (hk_none : ∀ z, inv z.2 → stored z.2 = none → (D >>= fun v => kE v z) =ᵈ kL z)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) (hn : stored s = none) :
    (D >>= fun v => (simulateQ (implE v) oa).run s >>= kE v) =ᵈ
      ((simulateQ implL oa).run s >>= kL) := by
  -- after firing, the eager run followed by its continuation agrees with the lazy one
  have fired : ∀ (v : β) (oa' : OracleComp spec α) (s' : σ), inv s' → stored s' = some v →
      ((simulateQ (implE v) oa').run s' >>= kE v) =ᵈ ((simulateQ implL oa').run s' >>= kL) := by
    intro v oa' s' hs' hv
    calc ((simulateQ (implE v) oa').run s' >>= kE v)
        =ᵈ ((simulateQ (implE v) oa').run s' >>= kL) := by
          refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
          have hw' := simulateQ_run_preserves_inv_of_query (implE v)
            (fun s => inv s ∧ stored s = some v) (fun t s h z hz => h_keep t s v h.1 h.2 z hz)
            oa' s' ⟨hs', hv⟩ w hw
          exact hk_some v w hw'.1 hw'.2
      _ =ᵈ ((simulateQ implL oa').run s' >>= kL) :=
          EvalDistEq.bind (after_fire implE implL stored inv h_after h_keep v oa' s' hs' hv).symm
            fun _ => EvalDistEq.rfl
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hk_none (a, s) hs hn
  | query_bind t k ih =>
    simp only [run_simulateQ_query_bind, bind_assoc]
    let cE : β → spec.Range t × σ → ProbComp γ := fun v z =>
      (simulateQ (implE v) (k z.1)).run z.2 >>= kE v
    let cL : spec.Range t × σ → ProbComp γ := fun z => (simulateQ implL (k z.1)).run z.2 >>= kL
    calc (D >>= fun v => (implE v t).run s >>= cE v)
        =ᵈ (D >>= fun v => (pre t s >>= Sum.elim pure fun y => fire t s y v) >>= cE v) :=
          EvalDistEq.bind EvalDistEq.rfl fun v =>
            EvalDistEq.bind (hE t s v hs hn) fun _ => EvalDistEq.rfl
      _ = (D >>= fun v => pre t s >>= fun c =>
            (Sum.elim pure (fun y => fire t s y v) c) >>= cE v) := by
          simp only [bind_assoc]
      _ =ᵈ (pre t s >>= fun c => D >>= fun v =>
            (Sum.elim pure (fun y => fire t s y v) c) >>= cE v) :=
          EvalDistEq.bind_bind_swap D (pre t s) _
      _ =ᵈ (pre t s >>= fun c => (Sum.elim pure (fun y => D >>= fire t s y) c) >>= cL) := by
          refine EvalDistEq.bind_congr_of_support _ fun c hc => ?_
          rcases c with z | y
          · have hz := h_pre t s hs hn z hc
            simpa only [Sum.elim_inl, pure_bind] using ih z.1 z.2 hz.1 hz.2
          · simp only [Sum.elim_inr, bind_assoc]
            refine EvalDistEq.bind EvalDistEq.rfl fun v => ?_
            refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
            have hz' := h_fire t s y v hs hn z hz
            exact fired v (k z.1) z.2 hz'.1 hz'.2
      _ = ((pre t s >>= Sum.elim pure fun y => D >>= fire t s y) >>= cL) := by
          simp only [bind_assoc]
      _ =ᵈ ((implL t).run s >>= cL) :=
          EvalDistEq.bind (hL t s hs hn).symm fun _ => EvalDistEq.rfl

/-- Deferred sampling across a stage boundary, in the shape of `simRun`. -/
theorem deferred_two_stage (D : ProbComp β) (implE : β → QueryImpl spec (StateT σ ProbComp))
    (implL : QueryImpl spec (StateT σ ProbComp)) (stored : σ → Option β) (inv : σ → Prop)
    (pre : (t : spec.Domain) → σ → ProbComp ((spec.Range t × σ) ⊕ Y))
    (fire : (t : spec.Domain) → σ → Y → β → ProbComp (spec.Range t × σ))
    (hE : ∀ t s v, inv s → stored s = none →
      (implE v t).run s =ᵈ (pre t s >>= Sum.elim pure fun y => fire t s y v))
    (hL : ∀ t s, inv s → stored s = none →
      (implL t).run s =ᵈ (pre t s >>= Sum.elim pure fun y => D >>= fire t s y))
    (h_pre : ∀ t s, inv s → stored s = none →
      ∀ z, Sum.inl z ∈ support (pre t s) → inv z.2 ∧ stored z.2 = none)
    (h_fire : ∀ t s y v, inv s → stored s = none →
      ∀ z ∈ support (fire t s y v), inv z.2 ∧ stored z.2 = some v)
    (h_after : ∀ t s v, inv s → stored s = some v → (implL t).run s =ᵈ (implE v t).run s)
    (h_keep : ∀ t s v, inv s → stored s = some v →
      ∀ z ∈ support ((implE v t).run s), inv z.2 ∧ stored z.2 = some v)
    {α₂ M γ : Type} (oa₁ : OracleComp spec α) (mid : α × σ → ProbComp M)
    (oa₂ : α → M → OracleComp spec α₂) (bnd : σ → σ)
    (hbnd_inv : ∀ s, inv s → inv (bnd s)) (hbnd_st : ∀ s, stored (bnd s) = stored s)
    (fin : α₂ × σ → ProbComp γ) (s : σ) (hs : inv s) (hn : stored s = none) :
    (D >>= fun v => (simulateQ (implE v) oa₁).run s >>= fun z => mid z >>= fun m =>
        (simulateQ (implE v) (oa₂ z.1 m)).run (bnd z.2) >>= fin) =ᵈ
      ((simulateQ implL oa₁).run s >>= fun z => mid z >>= fun m =>
        (simulateQ implL (oa₂ z.1 m)).run (bnd z.2) >>= fin) := by
  refine deferred_sample_cont D implE implL stored inv pre fire hE hL h_pre h_fire h_after h_keep
    (fun v z => mid z >>= fun m => (simulateQ (implE v) (oa₂ z.1 m)).run (bnd z.2) >>= fin)
    (fun z => mid z >>= fun m => (simulateQ implL (oa₂ z.1 m)).run (bnd z.2) >>= fin)
    ?_ ?_ oa₁ s hs hn
  · -- fired in the challenge stage
    intro v z hz hv
    refine EvalDistEq.bind EvalDistEq.rfl fun m => ?_
    exact EvalDistEq.bind (after_fire implE implL stored inv h_after h_keep v (oa₂ z.1 m)
      (bnd z.2) (hbnd_inv _ hz) (by rw [hbnd_st]; exact hv)).symm fun _ => EvalDistEq.rfl
  · -- unopened at the boundary: the value may fire in the post stage, or never
    intro z hz hn'
    calc (D >>= fun v => mid z >>= fun m =>
          (simulateQ (implE v) (oa₂ z.1 m)).run (bnd z.2) >>= fin)
        =ᵈ (mid z >>= fun m => D >>= fun v =>
          (simulateQ (implE v) (oa₂ z.1 m)).run (bnd z.2) >>= fin) :=
          EvalDistEq.bind_bind_swap D (mid z) _
      _ =ᵈ (mid z >>= fun m => (simulateQ implL (oa₂ z.1 m)).run (bnd z.2) >>= fin) := by
          refine EvalDistEq.bind EvalDistEq.rfl fun m => ?_
          exact deferred_sample_cont D implE implL stored inv pre fire hE hL h_pre h_fire
            h_after h_keep (fun _ => fin) fin (fun _ _ _ _ => EvalDistEq.rfl)
            (fun w _ _ => EvalDistEq.bind_const D (fin w)) (oa₂ z.1 m) (bnd z.2)
            (hbnd_inv _ hz) (by rw [hbnd_st]; exact hn')

end OracleComp
