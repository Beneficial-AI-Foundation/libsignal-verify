/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Flatten
import Protocols.Models.PQXDHGen.Security.Proofs.Union
import Protocols.ToVCVio.OracleComp.SimSemantics.UntilBad

/-!
# Experiment bridges

`prEvent_partneredExp_eq_simOutcome`: over `ProbComp`, the winning probability of
`AKE.UAKE.PartneredExp` is the probability that `simOutcome` (with `forgeCoin = false`) holds on a
run of `simRun` followed by a fair coin. In the forgery branch the key-distinguishing stage is
run and discarded, which loses no mass in `ProbComp`; the coin replaces the coin of
`finalizePartnered`.

`abs_toReal_sub_le_of_agree`: two events of one computation that agree off an event `S` have
probabilities at distance at most the probability of `S`.

For the flattened runs `runNF` and `chNF` of `Flatten`:
- `runNF_marginal`: an event of the challenge stage has the same probability in `runNF` and in
  `chNF` (the coin, the replacement key and the key-distinguishing stage are dropped);
- `runNF_mem`: every run satisfies the invariants and the step relation of its stages;
- `runNF_untilBad`: two handlers that agree off an absorbing event `bad` give runs whose events
  without `bad` at the end have equal probabilities (`untilBad_inv` in each stage, joined by
  `bind_bridge` at the boundary);
- `runNF_map`: a map of environments that commutes with the stages maps one run to the other.

`pe_congr`, `pe_const`, `pe_const'`, `pe_one`, `pe_drop`, `pe_map` and `pe_pair` are the rules of
`prEvent` over a bind of `ProbComp`, which loses no mass.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Experiments

open Flatten

/-- Congruence of `prEvent` over a bind. -/
theorem pe_congr {α : Type} (mx : ProbComp α) (F G : α → ProbComp Prop)
    (h : ∀ x, prEvent (F x) = prEvent (G x)) : prEvent (mx >>= F) = prEvent (mx >>= G) := by
  have := prEvent_bind_congr mx F G id id (fun x => by simpa using h x)
  simpa using this

/-- A bind whose continuation ignores its input. -/
theorem pe_const {α : Type} (mx : ProbComp α) (my : ProbComp Prop) :
    prEvent (mx >>= fun _ => my) = prEvent my := OracleComp.prEvent_bind_const mx my

/-- A bind whose continuations all have the probability of `my`. -/
theorem pe_const' {α : Type} (mx : ProbComp α) (F : α → ProbComp Prop) (my : ProbComp Prop)
    (h : ∀ x, prEvent (F x) = prEvent my) : prEvent (mx >>= F) = prEvent my := by
  rw [pe_congr mx F (fun _ => my) h, pe_const]

/-- A bind whose continuations all have probability one. -/
theorem pe_one {α : Type} (mx : ProbComp α) (F : α → ProbComp Prop)
    (h : ∀ x, prEvent (F x) = 1) : prEvent (mx >>= F) = 1 := by
  rw [pe_congr mx F (fun _ => pure True) (fun x => by rw [h x]; simp), pe_const]
  simp

/-- A draw whose result the event does not read can be dropped. -/
theorem pe_drop {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P : α → Prop) :
    Pr{let x ← mx; let _c ← my}[P x] = Pr{let x ← mx}[P x] := by
  rw [show Pr{let x ← mx}[P x] = prEvent (mx >>= fun x => pure (P x)) by
    rw [← bind_pure_comp]]
  refine pe_congr _ _ _ fun x => ?_
  rw [map_eq_bind_pure_comp]
  exact pe_const _ _

/-- An event after a mapped draw. -/
theorem pe_map {α β γ : Type} (f : α → β) (mx : ProbComp α) (my : ProbComp γ)
    (E : β → γ → Prop) :
    Pr{let r ← f <$> mx; let c ← my}[E r c] = Pr{let x ← mx; let c ← my}[E (f x) c] := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- An event of a pair drawn in two steps. -/
theorem pe_pair {α β : Type} (mx : ProbComp α) (my : ProbComp β) (E : α × β → Prop) :
    Pr{let y ← mx >>= fun x => (fun c => (x, c)) <$> my}[E y] =
      Pr{let x ← mx; let c ← my}[E (x, c)] := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- Two events that agree off `S` have probabilities at distance at most `Pr[S]`. -/
theorem abs_toReal_sub_le_of_agree {γ : Type} (mx : ProbComp γ) (O G S : γ → Prop)
    (h : ∀ x, ¬S x → (O x ↔ G x)) :
    |(Pr{let x ← mx}[O x]).toReal - (Pr{let x ← mx}[G x]).toReal| ≤
      (Pr{let x ← mx}[S x]).toReal := by
  have h₁ : Pr{let x ← mx}[O x] ≤ Pr{let x ← mx}[G x] + Pr{let x ← mx}[S x] :=
    (prEvent_mono mx _ _ fun x hO => by
      by_cases hS : S x
      · exact Or.inr hS
      · exact Or.inl ((h x hS).1 hO)).trans (prEvent_or_le mx _ _)
  have h₂ : Pr{let x ← mx}[G x] ≤ Pr{let x ← mx}[O x] + Pr{let x ← mx}[S x] :=
    (prEvent_mono mx _ _ fun x hG => by
      by_cases hS : S x
      · exact Or.inr hS
      · exact Or.inl ((h x hS).2 hG)).trans (prEvent_or_le mx _ _)
  have r₁ := Union.toReal_le_add (Union.prEvent_ne_top _ _) (Union.prEvent_ne_top _ _) h₁
  have r₂ := Union.toReal_le_add (Union.prEvent_ne_top _ _) (Union.prEvent_ne_top _ _) h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

section Bridge

variable {K UK TK W : Type} [SampleableType K] {proto : AKE.UAKE.Scheme ProbComp K UK TK W}

/-- **`PartneredExp` as a run of `simRun`.** Over `ProbComp`, the winning probability of the
partnered experiment is the probability that `simOutcome` holds on a run of `simRun` and a fair
coin. -/
theorem prEvent_partneredExp_eq_simOutcome (π : AKE.UAKE.Partnering proto)
    (A : AKE.UAKE.Adversary proto) :
    ProbCompRuntime.probComp.evalDist
        (AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift π A) {true} =
      Pr{let r ← simRun ProbCompRuntime.probComp.toProbCompLift A; let c ← $ᵗ Bool}[
        simOutcome π r false c = true] := by
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  simp only [AKE.UAKE.PartneredExp, simRun, bind_assoc, map_bind]
  refine pe_congr _ _ _ fun ukt => ?_
  refine pe_congr _ _ _ fun b => ?_
  refine pe_congr _ _ _ fun x => ?_
  rcases x with ⟨cr, aSt, envCh, tk'⟩
  rcases hk : cr.K0 with _ | k0
  · simp only [hk, Option.isNone_none, ↓reduceIte, AKE.UAKE.finalizePartnered, bind_assoc,
      pure_bind, map_bind]
    refine pe_congr _ _ _ fun z => ?_
    simp only [simOutcome, hk, Option.isNone_none, ↓reduceIte]
    split
    · rfl
    · simp only [map_pure]
      rw [map_eq_bind_pure_comp, Function.comp_def, pe_const]
  · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hf
      have key : ∀ x : Bool × AKE.UAKE.Env proto, ∀ c,
          simOutcome π ⟨cr, envCh, tk', x.2, b, x.1⟩ false c = true := by
        intro x c
        simp [simOutcome, hk, simForge, hf]
      simp only [map_pure, bind_map_left, bind_assoc, pure_bind]
      rw [show prEvent (pure True : ProbComp Prop) = 1 by simp]
      refine (pe_one _ _ fun k => pe_one _ _ fun x => ?_).symm
      rw [map_eq_bind_pure_comp]
      exact pe_one _ _ fun c => by simp [key x c]
    · simp only [AKE.UAKE.finalizePartnered, bind_assoc, map_bind, bind_map_left, hk]
      refine pe_congr _ _ _ fun k => ?_
      refine pe_congr _ _ _ fun z => ?_
      rename_i hauth
      have ha : AKE.UAKE.authPartnered π envCh.challenge.state cr.challengeTr envCh.tSessions := by
        by_contra hc; exact hauth (by simp [hc])
      have hf : simForge π cr envCh = false := by simp [simForge, hk, ha]
      simp only [pure_bind, simOutcome, hk, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hf]
      split
      · rfl
      · simp only [map_pure]
        rw [map_eq_bind_pure_comp, Function.comp_def, pe_const]

end Bridge

section NF

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ E UK TK St K : Type} [SampleableType K]
  (setupR : ProbComp ((UK × TK) × σ)) (initE : UK → E) (doneE : E → E) (keyOf : E → Option K)
  (ch : UK → OracleComp spec St) (po : St → Option K → OracleComp spec Bool)

/-- **The challenge-stage marginal.** An event of the environment, Bob's long-term input and the
state after the challenge stage has the same probability in `runNF` and in `chNF`. -/
theorem runNF_marginal (impl : TK → QueryImpl spec (StateT (E × σ) ProbComp))
    (Q : (E × TK) × σ → Prop) :
    Pr{let y ← runNF setupR impl initE doneE keyOf ch po}[Q ((y.envCh, y.tk), y.sCh)] =
      Pr{let y ← chNF setupR impl initE ch}[Q y] := by
  simp only [runNF, chNF, map_bind]
  refine pe_congr _ _ _ fun p => ?_
  refine pe_const' _ _ _ fun b => ?_
  refine pe_congr _ _ _ fun z => ?_
  simp only [map_pure]
  exact pe_const' _ _ _ fun _ => pe_const _ _

/-- Every run satisfies the invariant `P` of its stages after each stage, and the step relation
`R` across the key-distinguishing stage. -/
theorem runNF_mem (impl : TK → QueryImpl spec (StateT (E × σ) ProbComp))
    (P : E × σ → Prop) (R : E × σ → E × σ → Prop)
    (hinit : ∀ p ∈ support setupR, P (initE p.1.1, p.2))
    (hstage : ∀ (tk : TK) (α : Type) (oa : OracleComp spec α) (x : E × σ), P x →
      ∀ z ∈ support ((simulateQ (impl tk) oa).run x), P z.2 ∧ R x z.2)
    (hdone : ∀ x, P x → P (doneE x.1, x.2))
    (y) (hy : y ∈ support (runNF setupR impl initE doneE keyOf ch po)) :
    P (y.envCh, y.sCh) ∧ P (y.envPo, y.sPo) ∧ R (doneE y.envCh, y.sCh) (y.envPo, y.sPo) := by
  unfold runNF at hy
  obtain ⟨p, hp, hy⟩ := support_bind_exists hy
  obtain ⟨b, -, hy⟩ := support_bind_exists hy
  obtain ⟨z, hz, hy⟩ := support_bind_exists hy
  obtain ⟨K1, -, hy⟩ := support_bind_exists hy
  obtain ⟨w, hw, hy⟩ := support_bind_exists hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have h1 := hstage _ _ _ _ (hinit p hp) z hz
  have h2 := hstage _ _ _ _ (hdone _ h1.1) w hw
  exact ⟨h1.1, h2.1, h2.2⟩

/-- **Until bad.** If the handlers agree on every step from a state with `inv` and without `bad`,
and `bad` is absorbing in both, then every event of the run without `bad` at the end has the same
probability in both runs. -/
theorem runNF_untilBad (impl₁ impl₂ : TK → QueryImpl spec (StateT (E × σ) ProbComp))
    (inv : E × σ → Prop) (bad : TK → E × σ → Prop)
    (hinit : ∀ p ∈ support setupR, inv (initE p.1.1, p.2))
    (hinv₁ : ∀ tk q x, inv x → ∀ z ∈ support ((impl₁ tk q).run x), inv z.2)
    (hinv₂ : ∀ tk q x, inv x → ∀ z ∈ support ((impl₂ tk q).run x), inv z.2)
    (hagree : ∀ tk q x, inv x → ¬bad tk x → ∀ Q : spec.Range q × (E × σ) → Prop,
      Pr{let z ← (impl₁ tk q).run x}[Q z ∧ ¬bad tk z.2] =
        Pr{let z ← (impl₂ tk q).run x}[Q z ∧ ¬bad tk z.2])
    (habs₁ : ∀ tk q x, inv x → bad tk x → ∀ z ∈ support ((impl₁ tk q).run x), bad tk z.2)
    (habs₂ : ∀ tk q x, inv x → bad tk x → ∀ z ∈ support ((impl₂ tk q).run x), bad tk z.2)
    (hdone : ∀ x, inv x → inv (doneE x.1, x.2))
    (hdoneBad : ∀ tk x, bad tk (doneE x.1, x.2) ↔ bad tk x)
    (Q : NFRun E TK σ → Prop) :
    Pr{let y ← runNF setupR impl₁ initE doneE keyOf ch po}[Q y ∧ ¬bad y.tk (y.envPo, y.sPo)] =
      Pr{let y ← runNF setupR impl₂ initE doneE keyOf ch po}[
        Q y ∧ ¬bad y.tk (y.envPo, y.sPo)] := by
  simp only [runNF, map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  refine pe_congr _ _ _ fun b => ?_
  have hI₁ := simulateQ_run_preserves_inv_of_query (impl₁ p.1.2) inv (hinv₁ p.1.2) (ch p.1.1)
    (initE p.1.1, p.2) (hinit p hp)
  have hI₂ := simulateQ_run_preserves_inv_of_query (impl₂ p.1.2) inv (hinv₂ p.1.2) (ch p.1.1)
    (initE p.1.1, p.2) (hinit p hp)
  have key := bind_bridge ((simulateQ (impl₁ p.1.2) (ch p.1.1)).run (initE p.1.1, p.2))
    ((simulateQ (impl₂ p.1.2) (ch p.1.1)).run (initE p.1.1, p.2))
    (fun z => drawK1 (keyOf z.2.1) >>= fun K1 =>
      (fun w => (⟨z.2.1, p.1.2, w.2.1, b, w.1, z.2.2, w.2.2⟩ : NFRun E TK σ)) <$>
        (simulateQ (impl₁ p.1.2) (po z.1 (if b then K1 else keyOf z.2.1))).run
          (doneE z.2.1, z.2.2))
    (fun z => drawK1 (keyOf z.2.1) >>= fun K1 =>
      (fun w => (⟨z.2.1, p.1.2, w.2.1, b, w.1, z.2.2, w.2.2⟩ : NFRun E TK σ)) <$>
        (simulateQ (impl₂ p.1.2) (po z.1 (if b then K1 else keyOf z.2.1))).run
          (doneE z.2.1, z.2.2))
    (fun z => inv z.2) (fun z => bad p.1.2 z.2) (fun _ y => bad p.1.2 (y.envPo, y.sPo))
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ y => Q y)
  · simpa only [map_bind, bind_map_left, map_pure, Functor.map_map, bind_assoc, bind_pure_comp,
      Function.comp_def] using key
  · exact hI₁
  · exact hI₂
  · exact untilBad_inv (impl₁ p.1.2) (impl₂ p.1.2) inv (bad p.1.2) (hinv₁ p.1.2) (hinv₂ p.1.2)
      (hagree p.1.2) (habs₁ p.1.2) (habs₂ p.1.2) (ch p.1.1) _ (hinit p hp)
  · intro z hz hnb q
    simp only [map_bind]
    refine pe_congr _ _ _ fun K1 => ?_
    have := untilBad_inv (impl₁ p.1.2) (impl₂ p.1.2) inv (bad p.1.2) (hinv₁ p.1.2) (hinv₂ p.1.2)
      (hagree p.1.2) (habs₁ p.1.2) (habs₂ p.1.2) (po z.1 (if b then K1 else keyOf z.2.1))
      (doneE z.2.1, z.2.2) (hdone _ hz)
      (fun w => q ⟨z.2.1, p.1.2, w.2.1, b, w.1, z.2.2, w.2.2⟩)
    simpa only [map_bind, bind_map_left, map_pure, Functor.map_map, bind_assoc, bind_pure_comp,
      Function.comp_def, hdoneBad] using this
  · intro z hz hb y hy
    obtain ⟨K1, -, hy⟩ := support_bind_exists hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (simulateQ_run_preserves_inv_of_query (impl₁ p.1.2) (fun x => inv x ∧ bad p.1.2 x)
      (fun q x hx z hz => ⟨hinv₁ _ q x hx.1 z hz, habs₁ _ q x hx.1 hx.2 z hz⟩) _ _
      ⟨hdone _ (hI₁ z hz), (hdoneBad _ _).2 hb⟩ w hw).2
  · intro z hz hb y hy
    obtain ⟨K1, -, hy⟩ := support_bind_exists hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (simulateQ_run_preserves_inv_of_query (impl₂ p.1.2) (fun x => inv x ∧ bad p.1.2 x)
      (fun q x hx z hz => ⟨hinv₂ _ q x hx.1 z hz, habs₂ _ q x hx.1 hx.2 z hz⟩) _ _
      ⟨hdone _ (hI₂ z hz), (hdoneBad _ _).2 hb⟩ w hw).2

/-- Map the environments of a flattened run. -/
def mapNF {E₁ E₂ : Type} (π : E₁ → E₂) (y : NFRun E₁ TK σ) : NFRun E₂ TK σ :=
  ⟨π y.envCh, y.tk, π y.envPo, y.b, y.guess, y.sCh, y.sPo⟩

/-- A map of environments that commutes with both stages, with the initial and final
environments and with Alice's key maps the run of `impl₁` to the run of `impl₂`. -/
theorem runNF_map {E₁ E₂ : Type} (π : E₁ → E₂)
    (impl₁ : TK → QueryImpl spec (StateT (E₁ × σ) ProbComp))
    (impl₂ : TK → QueryImpl spec (StateT (E₂ × σ) ProbComp))
    (initE₁ : UK → E₁) (initE₂ : UK → E₂) (doneE₁ : E₁ → E₁) (doneE₂ : E₂ → E₂)
    (keyOf₁ : E₁ → Option K) (keyOf₂ : E₂ → Option K)
    (hstage : ∀ (tk : TK) (α : Type) (oa : OracleComp spec α) (x : E₁ × σ),
      (fun z => (z.1, (π z.2.1, z.2.2))) <$> (simulateQ (impl₁ tk) oa).run x =
        (simulateQ (impl₂ tk) oa).run (π x.1, x.2))
    (hinit : ∀ uk, initE₂ uk = π (initE₁ uk)) (hdone : ∀ e, doneE₂ (π e) = π (doneE₁ e))
    (hkey : ∀ e, keyOf₂ (π e) = keyOf₁ e) :
    mapNF π <$> runNF setupR impl₁ initE₁ doneE₁ keyOf₁ ch po =
      runNF setupR impl₂ initE₂ doneE₂ keyOf₂ ch po := by
  simp only [runNF, map_bind]
  congr 1; funext p
  congr 1; funext b
  rw [hinit, ← hstage p.1.2 _ (ch p.1.1) (initE₁ p.1.1, p.2), bind_map_left]
  congr 1; funext z
  simp only [hkey]
  congr 1; funext K1
  rw [hdone, ← hstage p.1.2 _ _ (doneE₁ z.2.1, z.2.2), bind_map_left]
  simp only [map_pure]
  rfl


end NF

end Experiments

end Protocols.Models.PQXDHGen.UAKE
