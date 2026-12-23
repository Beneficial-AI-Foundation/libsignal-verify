/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Ops
import Protocols.ToVCVio.OracleComp.SimSemantics.DistProjection
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Projections between `uakeSim` worlds

A projection maps the whole state of one simulation to the state of another, step by step, so
that the image of a run of the first is a run of the second. `proj_sim` is the syntactic form
(VCVio's `map_run_simulateQ_eq_of_query_map_eq_inv'`, equal computations) and `proj_sim_dist`
the distributional form (`map_run_simulateQ_evalDistEq`, equal distributions), both for any map
of the whole state.

For two schemes `uakeSim prm H₁` and `uakeSim prm H₂`, the map of environments is `envMap fA fB`
and the steps reduce to the party steps (`OpSteps`):
- `flat_plain_step`: from the flattened handler of `H₁` over `StateT σ ProbComp` to the handler of
  `H₂` over `ProbComp`, forgetting `σ`. Its hypotheses state that each party step of `H₁`, run
  from any `σ` and with its state forgotten, is the mapped party step of `H₂`.
- `flat_flat_step`: between the flattened handlers of `H₁` and `H₂` over the same
  `StateT σ ProbComp`, keeping `σ`, at one state `(e, s)`. Its hypotheses are stated at that state
  only: Alice's step, the step of each session of `e` without a key, and Bob's initialization.

`Obl x₁ x₂ f` states that `x₁ : StateT σ ProbComp α`, run from any state, with its state
forgotten and its result mapped by `f`, is `x₂ : ProbComp β`. It is closed under `bind`
(`Obl.bind`), so a run built from such steps maps to the run built from their images.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Proj

open EnvMap OpSteps

section General

variable {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ α : Type}

/-- The syntactic projection: equal steps on the states with `inv` give equal runs. -/
theorem proj_sim (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp)) (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hstep : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (proj s) :=
  map_run_simulateQ_eq_of_query_map_eq_inv' impl₁ impl₂ inv proj hinv hstep oa s hs

/-- The distributional projection: steps with equal distributions on the states with `inv` give
runs with equal distributions. -/
theorem proj_sim_dist (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp)) (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hstep : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =ᵈ (simulateQ impl₂ oa).run (proj s) :=
  map_run_simulateQ_evalDistEq impl₁ impl₂ inv proj hinv hstep oa s hs

end General

/-- The image of one flattened step whose nested form is `x` followed by a pure update, with the
inner state forgotten. -/
theorem map_flat_bind_pure {σ α α' R E₁ E₂ : Type} (x : StateT σ ProbComp α)
    (g : α → R × E₁) (h : E₁ → E₂) (g₂ : α' → R × E₂) (m : α → α')
    (hg : ∀ a, Prod.map id h (g a) = g₂ (m a)) (y : ProbComp α') (s : σ)
    (hy : (fun z => m z.1) <$> x.run s = y) :
    Prod.map id (fun z => h z.1) <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (x >>= fun a => pure (g a)).run s) = y >>= fun a => pure (g₂ a) := by
  subst hy
  simp only [StateT.run_bind, Functor.map_map, bind_map_left, map_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  congr 1
  funext z
  rw [← hg z.1]
  simp only [StateT.run_pure, pure_bind]
  rfl

/-- The image of one flattened step whose nested form is `x` followed by a pure update, with the
inner state kept. -/
theorem map_flat_bind_pure' {σ α α' R E₁ E₂ : Type} (x : StateT σ ProbComp α)
    (g : α → R × E₁) (h : E₁ → E₂) (g₂ : α' → R × E₂) (m : α → α')
    (hg : ∀ a, Prod.map id h (g a) = g₂ (m a)) (y : StateT σ ProbComp α') (s : σ)
    (hy : (fun z => (m z.1, z.2)) <$> x.run s = y.run s) :
    Prod.map id (fun z => (h z.1, z.2)) <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (x >>= fun a => pure (g a)).run s) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (y >>= fun a => pure (g₂ a)).run s := by
  simp only [StateT.run_bind, ← hy, Functor.map_map, map_bind, bind_map_left]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  congr 1
  funext z
  change (Pure.pure (g z.1, z.2) >>= fun x =>
      Pure.pure (Prod.map id (fun z => (h z.1, z.2)) (x.1.1, x.1.2, x.2))) =
    (Pure.pure (g₂ (m z.1), z.2) >>= fun x => Pure.pure (x.1.1, x.1.2, x.2) : ProbComp _)
  rw [pure_bind, pure_bind, ← hg z.1]
  rfl

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}

section FlatPlain

variable {σ η₁ τ₁ η₂ τ₂ : Type}
  {H₁ : Hooks t Msg C η₁ τ₁ (StateT σ ProbComp)} {H₂ : Hooks t Msg C η₂ τ₂ ProbComp}
  (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)

/-- **Projection step, forgetting the inner state.** If every party step of `H₁`, with its
state forgotten, is the mapped party step of `H₂`, and the map of Bob's states keeps his output,
then every step of the flattened handler of `H₁` maps to the step of the handler of `H₂`. -/
theorem flat_plain_step
    (hU : ∀ st w s, (fun z => mapR fA z.1) <$> ((initiator prm H₁).step st w).run s =
      (initiator prm H₂).step (fA st) w)
    (hT : ∀ st w s, (fun z => mapR fB z.1) <$> ((recipient prm H₁).step st w).run s =
      (recipient prm H₂).step (fB st) w)
    (hI : ∀ tk s, (fun z => mapI fB z.1) <$> ((recipient prm H₁).init tk).run s =
      (recipient prm H₂).init tk)
    (hout : ∀ st, bobOut (fB st) = bobOut st)
    (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (s : σ) :
    Prod.map id (fun z => envMap fA fB z.1) <$> ((flatImpl (prm := prm) H₁ tk) q).run (e, s) =
      ((plainImpl (prm := prm) H₂ tk) q).run (envMap fA fB e) := by
  rcases q with u | op
  · rw [flatImpl_inl_run, plainImpl_inl_run]
    simp
  rw [flatImpl_inr_run, plainImpl_inr_run]
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run, opImpl_openT_run]
    exact map_flat_bind_pure _ _ _ _ _ (openNext_envMap fA fB e) _ s (hI tk s)
  · rw [opImpl_stepT_run, opImpl_stepT_run, envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp; rfl
    · rcases hk : ts.key with _ | k
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = none := hk
        simp only [Option.map_some, hk', hk]
        exact map_flat_bind_pure _ _ _ _ _ (tNext_envMap fA fB hout e sid ts w) _ s
          (hT ts.state w s)
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = some k := hk
        simp only [Option.map_some, hk', hk]
        simp; rfl
  · rw [opImpl_revealT_run, opImpl_revealT_run, ← revealNext_envMap fA fB]
    simp; rfl
  · rw [opImpl_stepChallenge_run, opImpl_stepChallenge_run, envMap_challengeDone]
    split
    · simp; rfl
    · exact map_flat_bind_pure _ _ _ _ _ (chalNext_envMap fA fB e w) _ s
        (hU e.challenge.state w s)

/-- The run of a flattened simulation maps to the run of the plain one, under the hypotheses of
`flat_plain_step`. -/
theorem flat_plain_sim
    (hU : ∀ st w s, (fun z => mapR fA z.1) <$> ((initiator prm H₁).step st w).run s =
      (initiator prm H₂).step (fA st) w)
    (hT : ∀ st w s, (fun z => mapR fB z.1) <$> ((recipient prm H₁).step st w).run s =
      (recipient prm H₂).step (fB st) w)
    (hI : ∀ tk s, (fun z => mapI fB z.1) <$> ((recipient prm H₁).init tk).run s =
      (recipient prm H₂).init tk)
    (hout : ∀ st, bobOut (fB st) = bobOut st) {α : Type}
    (tk : BobLT t) (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (e : AKE.UAKE.Env (uakeSim prm H₁)) (s : σ) :
    Prod.map id (fun z => envMap fA fB z.1) <$>
        (simulateQ (flatImpl (prm := prm) H₁ tk) oa).run (e, s) =
      (simulateQ (plainImpl (prm := prm) H₂ tk) oa).run (envMap fA fB e) :=
  proj_sim (flatImpl H₁ tk) (plainImpl H₂ tk) (fun _ => True) (fun z => envMap fA fB z.1)
    (fun _ _ _ _ _ => trivial)
    (fun q x _ => flat_plain_step fA fB hU hT hI hout tk q x.1 x.2) oa (e, s) trivial

end FlatPlain

section FlatFlat

variable {σ η₁ τ₁ η₂ τ₂ : Type}
  {H₁ : Hooks t Msg C η₁ τ₁ (StateT σ ProbComp)} {H₂ : Hooks t Msg C η₂ τ₂ (StateT σ ProbComp)}
  (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)

/-- **Projection step, keeping the inner state.** At a state `(e, s)`, if Alice's step, the step
of each session of `e` without a key, and Bob's initialization of `H₁` map to those of `H₂` from
`s`, and the map of Bob's states keeps his output, then every step of the flattened handler of
`H₁` from `(e, s)` maps to the step of the flattened handler of `H₂` from `(envMap fA fB e, s)`. -/
theorem flat_flat_step (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁)) (s : σ)
    (hU : ∀ w, e.challengeDone = false →
      (fun z => (mapR fA z.1, z.2)) <$> ((initiator prm H₁).step e.challenge.state w).run s =
        ((initiator prm H₂).step (fA e.challenge.state) w).run s)
    (hT : ∀ (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C),
      e.tSessions[sid]? = some ts →
      ts.key = none →
      (fun z => (mapR fB z.1, z.2)) <$> ((recipient prm H₁).step ts.state w).run s =
        ((recipient prm H₂).step (fB ts.state) w).run s)
    (hI : (fun z => (mapI fB z.1, z.2)) <$> ((recipient prm H₁).init tk).run s =
      ((recipient prm H₂).init tk).run s)
    (hout : ∀ st, bobOut (fB st) = bobOut st) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) :
    Prod.map id (fun z => (envMap fA fB z.1, z.2)) <$>
        ((flatImpl (prm := prm) H₁ tk) q).run (e, s) =
      ((flatImpl (prm := prm) H₂ tk) q).run (envMap fA fB e, s) := by
  rcases q with u | op
  · rw [flatImpl_inl_run, flatImpl_inl_run]
    simp
  rw [flatImpl_inr_run, flatImpl_inr_run]
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run, opImpl_openT_run]
    exact map_flat_bind_pure' _ _ _ _ _ (openNext_envMap fA fB e) _ s hI
  · rw [opImpl_stepT_run, opImpl_stepT_run, envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp; rfl
    · rcases hk : ts.key with _ | k
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = none := hk
        simp only [Option.map_some, hk', hk]
        exact map_flat_bind_pure' _ _ _ _ _ (tNext_envMap fA fB hout e sid ts w) _ s
          (hT sid ts w h hk)
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = some k := hk
        simp only [Option.map_some, hk', hk]
        simp; rfl
  · rw [opImpl_revealT_run, opImpl_revealT_run, ← revealNext_envMap fA fB]
    simp; rfl
  · rw [opImpl_stepChallenge_run, opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact map_flat_bind_pure' _ _ _ _ _ (chalNext_envMap fA fB e w) _ s (hU w hd)
    · simp; rfl

end FlatFlat

section Obl

variable {σ α β γ δ : Type}

/-- `x₁`, run from any state, with its state forgotten and its result mapped by `f`, is `x₂`. -/
def Obl (x₁ : StateT σ ProbComp α) (x₂ : ProbComp β) (f : α → β) : Prop :=
  ∀ s, (fun z => f z.1) <$> x₁.run s = x₂

theorem Obl.bind {x₁ : StateT σ ProbComp α} {x₂ : ProbComp β} {f : α → β}
    {k₁ : α → StateT σ ProbComp γ} {k₂ : β → ProbComp δ} {g : γ → δ}
    (h : Obl x₁ x₂ f) (hk : ∀ a, Obl (k₁ a) (k₂ (f a)) g) : Obl (x₁ >>= k₁) (x₂ >>= k₂) g := by
  intro s
  rw [← h s, StateT.run_bind, map_bind, bind_map_left]
  congr 1
  funext z
  exact hk z.1 z.2

theorem Obl.pure (a : α) (f : α → β) :
    Obl (Pure.pure a : StateT σ ProbComp α) (Pure.pure (f a)) f := by
  intro s
  simp [StateT.run_pure]

theorem Obl.liftM (x : ProbComp α) :
    Obl (liftM x : StateT σ ProbComp α) x id := by
  intro s
  change (fun z => z.1) <$> (StateT.lift x).run s = x
  simp [StateT.run_lift]

theorem Obl.map {x₁ : StateT σ ProbComp α} {x₂ : ProbComp β} {f : α → β} (h : Obl x₁ x₂ f)
    (g : β → γ) : Obl x₁ (g <$> x₂) (g ∘ f) := by
  intro s
  rw [← h s, Functor.map_map]
  rfl

end Obl

end Proj

end Protocols.Models.PQXDHGen.UAKE
