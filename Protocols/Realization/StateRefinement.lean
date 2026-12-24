/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.FaultRefinement

/-!
# Stateful fault refinement and support-level invariants

This file extends `Protocols.Realization.Refines` to stateful computations over one and two
`StateT` layers, matching the state stack of `AKE.UAKE.oracleImpl` over a shared-state monad:

* `RefinesS`: single-layer refinement over `StateT σ (RustOracleComp unifSpec)` against
  `StateT σ' ProbComp`.
* `RefinesS₂`: two-layer refinement over `StateT e₁ (StateT s₁ (RustOracleComp unifSpec))`
  against `StateT e₂ (StateT s₂ ProbComp)`.
* `refinesS_lift`, `refines_liftResult_bind`, `refines_pure`: elementary lifting and bind
  combinators.
* `simulateQ_refinesS`, `simulateQ_refinesS₂`: simulation theorems lifting per-query refinement to
  any `OracleComp` program.
* `PreservesInv`, `PreservesInv₂`, `simulateQ_preservesInv₂`: support-level state invariant
  preservation across one and two `StateT` layers.
* `refines_abs_sub_half`: transfers bool-bias distance from `1 / 2` across a refinement, paying
  the fault probability `rustRuntime.prFail` once.
-/

open OracleSpec OracleComp Aeneas Aeneas.Std
open OracleComp.ProgramLogic.Relational

namespace Protocols.Realization

/-- Single-layer stateful refinement. -/
def RefinesS {σ σ' α β : Type} (Rσ : σ → σ' → Prop)
    (x : StateT σ (RustOracleComp unifSpec) α) (R : α → β → Prop) (y : StateT σ' ProbComp β) :
    Prop :=
  ∀ s s', Rσ s s' → Refines (x.run s) (fun p q => R p.1 q.1 ∧ Rσ p.2 q.2) (y.run s')

/-- Two-layer stateful refinement matching `AKE.UAKE.oracleImpl` over
`StateT (Env proto) (StateT σ ...)`. -/
def RefinesS₂ {e₁ e₂ s₁ s₂ α β : Type} (Re : e₁ → e₂ → Prop) (Rs : s₁ → s₂ → Prop)
    (x : StateT e₁ (StateT s₁ (RustOracleComp unifSpec)) α) (R : α → β → Prop)
    (y : StateT e₂ (StateT s₂ ProbComp) β) : Prop :=
  ∀ ea eb sa sb, Re ea eb → Rs sa sb →
    Refines ((x.run ea).run sa) (fun p q => R p.1.1 q.1.1 ∧ Re p.1.2 q.1.2 ∧ Rs p.2 q.2)
      ((y.run eb).run sb)

/-- A pure computation returning related values refines its model counterpart. -/
theorem refines_pure {γ η : Type} (a : γ) (b : η) (S : γ → η → Prop) (h : S a b) :
    Refines (pure a : RustOracleComp unifSpec γ) S (pure b) := by
  unfold Refines
  rw [ExceptT.run_pure]
  exact relTriple_pure_pure h

/-- Binding a lifted `Result` into a continuation refines `y` whenever the continuation refines `y`
on every returned value. A panic or divergence refines any model computation. -/
theorem refines_liftResult_bind {α γ η : Type} (x : Result α)
    (k : α → RustOracleComp unifSpec γ) (S : γ → η → Prop) (y : ProbComp η)
    (h : ∀ a, x = .ok a → Refines (k a) S y) : Refines (liftResult x >>= k) S y := by
  have h1 : Refines (liftResult x) (fun a (_ : Unit) => x = .ok a) (pure ()) :=
    refines_step x (fun a _ => x = .ok a) () (fun a ha => ha)
  have h2 := refines_bind (liftResult x) _ (pure ()) k S (fun _ => y) h1 (fun a _ ha => h a ha)
  simpa using h2

/-- Lifting a single-layer refinement across an outer state layer preserves the outer relation. -/
theorem refinesS_lift {e₁ e₂ s₁ s₂ α β : Type} (Re : e₁ → e₂ → Prop) (Rs : s₁ → s₂ → Prop)
    {x : StateT s₁ (RustOracleComp unifSpec) α} {R : α → β → Prop} {y : StateT s₂ ProbComp β}
    (h : RefinesS Rs x R y) : RefinesS₂ Re Rs (StateT.lift x) R (StateT.lift y) := by
  intro ea eb sa sb hea hsb
  have hx : ((StateT.lift x : StateT e₁ (StateT s₁ (RustOracleComp unifSpec)) α).run ea).run sa =
      x.run sa >>= fun p => pure ((p.1, ea), p.2) := rfl
  have hy : ((StateT.lift y : StateT e₂ (StateT s₂ ProbComp) β).run eb).run sb =
      y.run sb >>= fun q => pure ((q.1, eb), q.2) := rfl
  rw [hx, hy]
  refine refines_bind (x.run sa) _ (y.run sb) _ _ _ (h sa sb hsb) ?_
  intro p q ⟨hpq, hrs⟩
  exact refines_pure ((p.1, ea), p.2) ((q.1, eb), q.2) _ ⟨hpq, hea, hrs⟩

/-- Single-layer simulation theorem: per-query refinement lifts to any oracle computation. -/
theorem simulateQ_refinesS {ι : Type} {spec : OracleSpec ι} {σ σ' α : Type} (Rσ : σ → σ' → Prop)
    (implC : QueryImpl spec (StateT σ (RustOracleComp unifSpec)))
    (implM : QueryImpl spec (StateT σ' ProbComp))
    (h : ∀ q, RefinesS Rσ (implC q) (· = ·) (implM q)) (oa : OracleComp spec α) :
    RefinesS Rσ (simulateQ implC oa) (· = ·) (simulateQ implM oa) := by
  sorry

/-- Two-layer simulation theorem matching `AKE.UAKE.oracleImpl`: per-query refinement across two
state layers lifts to any oracle computation. -/
theorem simulateQ_refinesS₂ {ι : Type} {spec : OracleSpec ι} {e₁ e₂ s₁ s₂ α : Type}
    (Re : e₁ → e₂ → Prop) (Rs : s₁ → s₂ → Prop)
    (implC : QueryImpl spec (StateT e₁ (StateT s₁ (RustOracleComp unifSpec))))
    (implM : QueryImpl spec (StateT e₂ (StateT s₂ ProbComp)))
    (h : ∀ q, RefinesS₂ Re Rs (implC q) (· = ·) (implM q)) (oa : OracleComp spec α) :
    RefinesS₂ Re Rs (simulateQ implC oa) (· = ·) (simulateQ implM oa) := by
  sorry

/-- Support-level state invariant preservation for one `StateT` layer over `RustOracleComp`. -/
def PreservesInv {σ α : Type} (Inv : σ → Prop)
    (x : StateT σ (RustOracleComp unifSpec) α) : Prop :=
  ∀ s, Inv s → ∀ p ∈ support (x.run s), Inv p.2

/-- Support-level state invariant preservation for two `StateT` layers over `RustOracleComp`. -/
def PreservesInv₂ {e s α : Type} (Inv : e → s → Prop)
    (x : StateT e (StateT s (RustOracleComp unifSpec)) α) : Prop :=
  ∀ ea sa, Inv ea sa → ∀ p ∈ support ((x.run ea).run sa), Inv p.1.2 p.2

/-- Two-layer support-level invariant preservation lifts across `simulateQ`. -/
theorem simulateQ_preservesInv₂ {ι : Type} {spec : OracleSpec ι} {e s α : Type}
    (Inv : e → s → Prop)
    (impl : QueryImpl spec (StateT e (StateT s (RustOracleComp unifSpec))))
    (h : ∀ q, PreservesInv₂ Inv (impl q)) (oa : OracleComp spec α) :
    PreservesInv₂ Inv (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro ea sa hInv p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hInv
  | query_bind t oa ih =>
    intro ea sa hInv p hp
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    have hq' : q ∈ support (((impl t).run ea).run sa) := by simpa using hq
    have hqInv : Inv q.1.2 q.2 := h t ea sa hInv q hq'
    exact ih q.1.1 q.1.2 q.2 hqInv p hp

/-- Bool-bias distance from `1 / 2` transfers across a refinement along equality, paying the fault
probability once. -/
theorem refines_abs_sub_half (x : RustOracleComp unifSpec Bool) (y : ProbComp Bool)
    (h : Refines x (· = ·) y) :
    |(rustRuntime.evalDist x {true}).toReal - 1 / 2| ≤
      |(Pr{let b ← y}[b = true]).toReal - 1 / 2| + (rustRuntime.prFail x).toReal := by
  have hev := refines_event x (· = ·) y h (· = true) (· = true) (fun a b hab => by rw [hab])
  have hx_eq : rustRuntime.evalDist x {true} = Pr{let a ← x}[a = true] :=
    rustRuntime_evalDist_true x
  have hle : Pr{let a ← x}[a = true] ≤ Pr{let b ← y}[b = true] := by
    simpa using hev.1
  have hge : Pr{let b ← y}[b = true] ≤ Pr{let a ← x}[a = true] + rustRuntime.prFail x := by
    simpa using hev.2
  have hpx_ne : Pr{let a ← x}[a = true] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hpy_ne : Pr{let b ← y}[b = true] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hpf_ne : rustRuntime.prFail x ≠ ⊤ := by
    rw [probFailure_rustRuntime]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hleR : (Pr{let a ← x}[a = true]).toReal ≤ (Pr{let b ← y}[b = true]).toReal :=
    ENNReal.toReal_mono hpy_ne hle
  have hgeR : (Pr{let b ← y}[b = true]).toReal ≤
      (Pr{let a ← x}[a = true]).toReal + (rustRuntime.prFail x).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpx_ne, hpf_ne⟩) hge
    rwa [ENNReal.toReal_add hpx_ne hpf_ne] at this
  have hpf0 : 0 ≤ (rustRuntime.prFail x).toReal := ENNReal.toReal_nonneg
  rw [hx_eq, abs_le]
  constructor
  · have := neg_abs_le ((Pr{let b ← y}[b = true]).toReal - 1 / 2)
    linarith
  · have := le_abs_self ((Pr{let b ← y}[b = true]).toReal - 1 / 2)
    linarith

end Protocols.Realization
