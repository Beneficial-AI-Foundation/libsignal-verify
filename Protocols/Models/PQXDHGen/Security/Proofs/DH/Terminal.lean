/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Forge
import Protocols.Models.PQXDHGen.Security.Proofs.SymbolicRoot

/-!
# The terminal of the indistinguishability bound of the Diffie-Hellman notion

`tok_ineq` and `nq_le_ctxt` bound the score of `odhRed₆` in the ideal `GenODH` game: four times
the score is within twice the charged mass of twice the mass off the game's mark, and the charged
mass is at most the INT-CTXT win of `aeRed₆`.

The root of the challenge keys is drawn before the run (`defer_root`). The token world `implT`
runs `odhRed₆` with a placeholder root at the token positions: the challenge keys, Alice's view on
the challenge path, and every session of Bob done with tag `true`. It answers `ρ` to a reveal of a
session holding the token and then sets the reveal mark. Mapped by `interp ρ`, every step from a
state with `TInv` is the step of `odhRed₆` under the game whose challenge has the root `ρ`
(`nat_step`). Every other step does not read `ρ`, so the token game `symG` satisfies the hypotheses
of the symbolic-root theorem (`symG_good`). Its masks hold on a fallback key (`symG_hmF`) and on a
reveal of the token without the charged event `NqE` (`symG_hmS`).

For the charged mass, the chain key of the challenge is drawn before the run (`defer_chain`). The
joint world runs `aeRed₆` under the INT-CTXT game with the game state of `odhRed₆` as a ghost
(`jaImpl6`), and every step maps to `odhRed₆` under the game whose challenge has the chain key `k`
(`ja6_step`). On every run, `NqE` implies the INT-CTXT flag (`nq_flag`): the only encryption under
the game key is Alice's, and a session of Bob done with tag `true` decrypted a pair under the game
key.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace DH.Terminal

open EnvMap OpSteps Flatten Coupling Forge

noncomputable section

section Interp

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
  {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t)))}

/-- Keys with the root key replaced by `ρ`. -/
def setRoot (ρ : t.Key) (ks : Keys t) : Keys t := { ks with root := ρ }

/-- Alice's state with the root of her view replaced by `ρ` when `a` holds. -/
def aI (ρ : t.Key) (a : Bool) : AliceState t Msg Bool → AliceState t Msg Bool
  | .start uk => .start uk
  | .sent uk av enc g => .sent uk (if a then { av with keys := setRoot ρ av.keys } else av) enc g
  | .done uk av enc g => .done uk (if a then { av with keys := setRoot ρ av.keys } else av) enc g

/-- A session of Bob done with tag `true`. -/
def tokB : BobState t Unit Bool → Bool
  | .done _ _ _ _ true => true
  | _ => false

/-- Bob's state with the root of his view replaced by `ρ` when he is done with tag `true`. -/
def bI (ρ : t.Key) : BobState t Unit Bool → BobState t Unit Bool
  | .done tk s h bv true => .done tk s h { bv with keys := setRoot ρ bv.keys } true
  | st => st

/-- A session of Bob with the root of its view and its key replaced by `ρ` when it is done with
tag `true`. -/
def tsI (ρ : t.Key) (ts : AKE.UAKE.TSession (uakeSim prm H)) : AKE.UAKE.TSession (uakeSim prm H) :=
  ⟨bI ρ ts.state, ts.transcript,
    if tokB (ts.state : BobState t Unit Bool) then ts.key.map fun _ => some ρ else ts.key,
    ts.revealed⟩

/-- The environment with every root of the token positions replaced by `ρ`. -/
def envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H)) :
    AKE.UAKE.Env (uakeSim prm H) :=
  ⟨e.clock, ⟨aI ρ a e.challenge.state, e.challenge.transcript⟩, e.challengeDone,
    e.tSessions.map (tsI ρ)⟩

/-- The reduction state with the root of the challenge keys replaced by `ρ`. -/
def redI (ρ : t.Key) (r : RedState t) : RedState t :=
  { r with chalKeys := r.chalKeys.map (setRoot ρ) }

theorem bobOut_bI (ρ : t.Key) (st : BobState t Unit Bool) :
    bobOut (bI ρ st) = if tokB st then (bobOut st).map fun _ => some ρ else bobOut st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, _ | _⟩ <;> rfl

theorem tokB_bI (ρ : t.Key) (st : BobState t Unit Bool) : tokB (bI ρ st) = tokB st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, _ | _⟩ <;> rfl

theorem chalNext_envI (ρ : t.Key) (a a' : Bool) (e : AKE.UAKE.Env (uakeSim prm H))
    (w : UMsg t C) (r : AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C))
    (hrej : r = .reject → aI ρ a' e.challenge.state = aI ρ a e.challenge.state) :
    Prod.map id (envI ρ a') (chalNext prm H e w r) =
      chalNext prm H (envI ρ a e) w (mapR (aI ρ a') r) := by
  cases r with
  | reject =>
    simp only [chalNext, Prod.map, id, envI, mapR]
    rw [hrej rfl]
  | acceptAndSend => rfl
  | complete => rfl

theorem tNext_envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ)
    (ts : AKE.UAKE.TSession (uakeSim prm H)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (BobState t Unit Bool) (UMsg t C)) (hk : ts.key = none) :
    Prod.map id (envI ρ a) (tNext prm H e sid ts w r) =
      tNext prm H (envI ρ a e) sid (tsI ρ ts) w (mapR (bI ρ) r) := by
  cases r with
  | reject => rfl
  | acceptAndSend st w' d =>
    simp only [tNext, Prod.map, id, envI, List.map_set, mapR, tsI, bobOut_bI, tokB_bI]
    cases d <;> simp [hk]
  | complete st =>
    simp only [tNext, Prod.map, id, envI, List.map_set, mapR, tsI, bobOut_bI, tokB_bI]

theorem openNext_envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H))
    (r : AKE.UAKE.Party.InitResult (BobState t Unit Bool) (UMsg t C))
    (hr : tokB (r.state : BobState t Unit Bool) = false) :
    Prod.map id (envI ρ a) (openNext prm H e r) = openNext prm H (envI ρ a e) (mapI (bI ρ) r) := by
  have hb : ∀ st : BobState t Unit Bool, tokB st = false → bI ρ st = st := by
    intro st h
    rcases st with _ | _ | ⟨tk, s, h', bv, _ | _⟩ <;> first | rfl | simp [tokB] at h
  cases r with
  | speakFirst st op =>
    simp only [AKE.UAKE.Party.InitResult.state] at hr
    simp [openNext, envI, mapI, tsI, hb _ hr, hr]
  | waitForMsg st =>
    simp only [AKE.UAKE.Party.InitResult.state] at hr
    simp [openNext, envI, mapI, tsI, hb _ hr, hr]

theorem revealNext_envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) :
    (revealNext prm H (envI ρ a e) sid).2 = envI ρ a (revealNext prm H e sid).2 := by
  simp only [revealNext, envI, List.getElem?_map]
  rcases h : e.tSessions[sid]? with _ | ts
  · rfl
  · simp only [Option.map_some]
    rcases hk : ts.key with _ | k
    · simp [tsI, hk]
    · by_cases hb : tokB (ts.state : BobState t Unit Bool) = true
      · simp [tsI, hk, hb, List.map_set]
      · simp [tsI, hk, hb, List.map_set]

end Interp


section Run2Mem

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S St K : Type} [SampleableType K]

/-- An invariant kept by every step and by the boundary holds at both states of a run. -/
theorem run2_mem_inv (impl : QueryImpl spec (StateT S ProbComp)) (inv : S → Prop)
    (hinv : ∀ q s, inv s → ∀ z ∈ support ((impl q).run s), inv z.2) (done : S → S)
    (hdone : ∀ s, inv s → inv (done s)) (key : S → Option K) (ch : OracleComp spec St)
    (po : St → Option K → OracleComp spec Bool) (s₀ : S) (h₀ : inv s₀) :
    ∀ w ∈ support (run2 impl s₀ done key ch po), inv w.sCh ∧ inv w.sPo := by
  intro w hw
  simp only [run2, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
  obtain ⟨b, -, z, hz, K1, -, w', hw', rfl⟩ := hw
  have hc := simulateQ_run_preserves_inv_of_query impl inv hinv ch s₀ h₀ z hz
  exact ⟨hc, simulateQ_run_preserves_inv_of_query impl inv hinv _ _ (hdone _ hc) w' hw'⟩

/-- A relation that every run of the second stage gives with its start state holds on every
run. -/
theorem run2_mem_post (impl : QueryImpl spec (StateT S ProbComp)) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (s₀ : S) (P : S → S → Prop)
    (hP : ∀ s (oa : OracleComp spec Bool), ∀ z ∈ support ((simulateQ impl oa).run (done s)),
      P s z.2) :
    ∀ w ∈ support (run2 impl s₀ done key ch po), P w.sCh w.sPo := by
  intro w hw
  simp only [run2, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
  obtain ⟨b, -, z, -, K1, -, w', hw', rfl⟩ := hw
  exact hP _ _ w' hw'

/-- **A frozen mark across both stages.** Two handlers that keep an invariant and a set mark,
agree on every event that keeps the mark unset and put the same mass on each newly set mark give
both stages the same mass on each final mark, when the boundary keeps the invariant and the mark. -/
theorem run2_mark (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp)) (inv : S → Prop)
    (G : S → Option Bool)
    (hinv₁ : ∀ q s, inv s → ∀ z ∈ support ((impl₁ q).run s), inv z.2)
    (hinv₂ : ∀ q s, inv s → ∀ z ∈ support ((impl₂ q).run s), inv z.2)
    (hfr₁ : ∀ q s w, inv s → G s = some w → ∀ z ∈ support ((impl₁ q).run s), G z.2 = some w)
    (hfr₂ : ∀ q s w, inv s → G s = some w → ∀ z ∈ support ((impl₂ q).run s), G z.2 = some w)
    (hagree : ∀ q s, inv s → G s = none → ∀ E : spec.Range q × S → Prop,
      Pr{let z ← (impl₁ q).run s}[E z ∧ G z.2 = none] =
        Pr{let z ← (impl₂ q).run s}[E z ∧ G z.2 = none])
    (hfire : ∀ q s, inv s → G s = none → ∀ w,
      Pr{let z ← (impl₁ q).run s}[G z.2 = some w] = Pr{let z ← (impl₂ q).run s}[G z.2 = some w])
    (done : S → S) (hdi : ∀ s, inv s → inv (done s)) (hdG : ∀ s, G (done s) = G s)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (s₀ : S) (h₀ : inv s₀) (v : Bool) :
    Pr{let w ← run2 impl₁ s₀ done key ch po}[G w.sPo = some v] =
      Pr{let w ← run2 impl₂ s₀ done key ch po}[G w.sPo = some v] := by
  have stay : ∀ (impl : QueryImpl spec (StateT S ProbComp)),
      (∀ q s, inv s → ∀ z ∈ support ((impl q).run s), inv z.2) →
      (∀ q s w, inv s → G s = some w → ∀ z ∈ support ((impl q).run s), G z.2 = some w) →
      ∀ {α : Type} (oa : OracleComp spec α) s w, inv s → G s = some w →
        ∀ z ∈ support ((simulateQ impl oa).run s), G z.2 = some w := by
    intro impl hi hf α oa s w hs hw z hz
    exact (simulateQ_run_preserves_inv_of_query impl (fun s => inv s ∧ G s = some w)
      (fun q s h z hz => ⟨hi q s h.1 z hz, hf q s w h.1 h.2 z hz⟩) oa s ⟨hs, hw⟩ z hz).2
  have mark : ∀ {α : Type} (oa : OracleComp spec α) s, inv s → ∀ w,
      Pr{let z ← (simulateQ impl₁ oa).run s}[G z.2 = some w] =
        Pr{let z ← (simulateQ impl₂ oa).run s}[G z.2 = some w] :=
    fun oa s hs w => prEvent_simulateQ_frozen_eq impl₁ impl₂ inv G hinv₁ hinv₂ hfr₁ hfr₂
      hagree hfire oa s hs w
  unfold run2
  rw [map_bind, map_bind]
  refine Experiments.pe_congr _ _ _ fun b => ?_
  have key' := prEvent_bind_frozen_eq ((simulateQ impl₁ ch).run s₀) ((simulateQ impl₂ ch).run s₀)
    (fun z => drawK1 (key z.2) >>= fun K1 =>
      (simulateQ impl₁ (po z.1 (if b then K1 else key z.2))).run (done z.2) >>= fun w =>
        pure (⟨b, z.1, z.2, w.1, w.2⟩ : Run2 S St))
    (fun z => drawK1 (key z.2) >>= fun K1 =>
      (simulateQ impl₂ (po z.1 (if b then K1 else key z.2))).run (done z.2) >>= fun w =>
        pure (⟨b, z.1, z.2, w.1, w.2⟩ : Run2 S St))
    (fun z => G z.2) (fun r => G r.sPo) (fun z => inv z.2)
    (fun a ha => simulateQ_run_preserves_inv_of_query impl₁ inv hinv₁ ch s₀ h₀ a ha)
    (fun a ha => simulateQ_run_preserves_inv_of_query impl₂ inv hinv₂ ch s₀ h₀ a ha)
    (fun a ha w hw r hr => by
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
      obtain ⟨K1, -, w', hw', rfl⟩ := hr
      exact stay impl₁ hinv₁ hfr₁ _ _ w
        (hdi _ (simulateQ_run_preserves_inv_of_query impl₁ inv hinv₁ ch s₀ h₀ a ha))
        (by rw [hdG]; exact hw) w' hw')
    (fun a ha w hw r hr => by
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
      obtain ⟨K1, -, w', hw', rfl⟩ := hr
      exact stay impl₂ hinv₂ hfr₂ _ _ w
        (hdi _ (simulateQ_run_preserves_inv_of_query impl₂ inv hinv₂ ch s₀ h₀ a ha))
        (by rw [hdG]; exact hw) w' hw')
    (fun Q => by
      have := untilBad_inv impl₁ impl₂ inv (fun s => G s ≠ none) hinv₁ hinv₂
        (fun q s hs hb E => by
          have := hagree q s hs (not_not.1 hb) E
          simpa only [ne_eq, not_not] using this)
        (fun q s hs hb z hz => by
          obtain ⟨w₀, hw₀⟩ := Option.ne_none_iff_exists'.1 hb
          rw [hfr₁ q s w₀ hs hw₀ z hz]; simp)
        (fun q s hs hb z hz => by
          obtain ⟨w₀, hw₀⟩ := Option.ne_none_iff_exists'.1 hb
          rw [hfr₂ q s w₀ hs hw₀ z hz]; simp) ch s₀ h₀ Q
      simpa only [ne_eq, not_not] using this)
    (fun w => mark ch s₀ h₀ w)
    (fun a ha hn w => by
      rw [map_bind, map_bind]
      refine Experiments.pe_congr _ _ _ fun K1 => ?_
      simp only [map_bind, map_pure]
      have := mark (po a.1 (if b then K1 else key a.2)) (done a.2) (hdi _ ha) w
      simp only [bind_pure_comp] at this ⊢
      exact this)
    v
  rw [map_bind, map_bind]
  exact key'

end Run2Mem

section WorldRun

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ A K : Type} [SampleableType K]

/-- The worlds of a token game, averaged over the bit, are `run2` of the handler for a uniform
interpretation of the token. -/
theorem world_run2 (G : SymbolicRoot.SymGame ι spec σ A K)
    (E : Bool → (A × σ) × (Bool × σ) → Prop) :
    Pr{let b ← ($ᵗ Bool); let y ← G.world b}[E b y] =
      prEvent (($ᵗ K) >>= fun ρ => (fun w : Run2 σ A => E w.b ((w.st, w.sCh), (w.guess, w.sPo))) <$>
        run2 (G.impl ρ) G.s₀ G.bnd (fun s => (G.kind s).key ρ) G.chal G.post) := by
  simp only [SymbolicRoot.SymGame.world, SymbolicRoot.SymGame.chalRun,
    SymbolicRoot.SymGame.postRun, SymbolicRoot.SymGame.k1Draw, SymbolicRoot.SymGame.testKey, run2,
    map_bind, bind_map_left, map_pure]
  rw [prEvent_bind_bind_swap]
  refine Experiments.pe_congr _ _ _ fun ρ => Experiments.pe_congr _ _ _ fun b => ?_
  refine Experiments.pe_congr _ _ _ fun z => ?_
  simp only [drawK1, Functor.map_map, bind_pure_comp, map_bind]

/-- `world_run2` with a continuation. -/
theorem world_run2' (G : SymbolicRoot.SymGame ι spec σ A K)
    (f : Bool → (A × σ) × (Bool × σ) → ProbComp Prop) :
    prEvent (($ᵗ Bool) >>= fun b => G.world b >>= f b) =
      prEvent (($ᵗ K) >>= fun ρ => run2 (G.impl ρ) G.s₀ G.bnd (fun s => (G.kind s).key ρ) G.chal
        G.post >>= fun w => f w.b ((w.st, w.sCh), (w.guess, w.sPo))) := by
  simp only [SymbolicRoot.SymGame.world, SymbolicRoot.SymGame.chalRun,
    SymbolicRoot.SymGame.postRun, SymbolicRoot.SymGame.k1Draw, SymbolicRoot.SymGame.testKey, run2,
    bind_assoc, bind_map_left, pure_bind]
  rw [prEvent_bind_bind_swap]
  refine Experiments.pe_congr _ _ _ fun ρ => Experiments.pe_congr _ _ _ fun b => ?_
  refine Experiments.pe_congr _ _ _ fun z => ?_
  simp only [drawK1]

/-- The support of a world: an invariant kept by every step and by the boundary holds at both
states, and a relation that every run of the second stage gives with the boundary of the first
holds. -/
theorem world_mem (G : SymbolicRoot.SymGame ι spec σ A K) (inv : σ → Prop) (R : σ → σ → Prop)
    (h₀ : inv G.s₀)
    (hstep : ∀ ρ q s, inv s → ∀ z ∈ support ((G.impl ρ q).run s), inv z.2)
    (hbnd : ∀ s, inv s → inv (G.bnd s))
    (hpost : ∀ ρ s, inv s → ∀ (oa : OracleComp spec Bool),
      ∀ z ∈ support ((simulateQ (G.impl ρ) oa).run (G.bnd s)), R s z.2) (b : Bool) :
    ∀ y ∈ support (G.world b), inv y.1.2 ∧ inv y.2.2 ∧ R y.1.2 y.2.2 := by
  intro y hy
  simp only [SymbolicRoot.SymGame.world, SymbolicRoot.SymGame.chalRun,
    SymbolicRoot.SymGame.postRun, support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hy
  obtain ⟨ρ, -, z, hz, w, ⟨K1, -, hw⟩, rfl⟩ := hy
  have hc := simulateQ_run_preserves_inv_of_query (G.impl ρ) inv (hstep ρ) G.chal G.s₀ h₀ z hz
  exact ⟨hc, simulateQ_run_preserves_inv_of_query (G.impl ρ) inv (hstep ρ) _ _ (hbnd _ hc) w hw,
    hpost ρ z.2 hc _ w hw⟩

/-- The support of `run2`: an invariant kept by every step and by the boundary holds at both
states, and a relation that every run of the second stage gives with the first state holds. -/
theorem run2_mem3 {St K : Type} [SampleableType K] (impl : QueryImpl spec (StateT σ ProbComp))
    (s₀ : σ) (done : σ → σ) (key : σ → Option K) (ch : OracleComp spec St)
    (po : St → Option K → OracleComp spec Bool) (inv : σ → Prop) (R : σ → σ → Prop)
    (h₀ : inv s₀) (hstep : ∀ q s, inv s → ∀ z ∈ support ((impl q).run s), inv z.2)
    (hbnd : ∀ s, inv s → inv (done s))
    (hpost : ∀ s, inv s → ∀ (oa : OracleComp spec Bool),
      ∀ z ∈ support ((simulateQ impl oa).run (done s)), R s z.2) :
    ∀ w ∈ support (run2 impl s₀ done key ch po), inv w.sCh ∧ inv w.sPo ∧ R w.sCh w.sPo := by
  intro w hw
  simp only [run2, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
  obtain ⟨b, -, z, hz, K1, -, w', hw', rfl⟩ := hw
  have hc := simulateQ_run_preserves_inv_of_query impl inv hstep ch s₀ h₀ z hz
  exact ⟨hc, simulateQ_run_preserves_inv_of_query impl inv hstep _ _ (hbnd _ hc) w' hw',
    hpost z.2 hc _ w' hw'⟩

end WorldRun

section Invariance

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq Msg]
  {prm : UParams t} {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t)))}

theorem bobPair_bI (ρ : t.Key) (st : BobState t Unit Bool) : bobPair (bI ρ st) = bobPair st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, _ | _⟩ <;> rfl

theorem aliceView_aI (ρ : t.Key) (a : Bool) (st : AliceState t Msg Bool) :
    (aliceView (aI ρ a st)).map AView.params = (aliceView st).map AView.params := by
  rcases st with _ | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩ <;> cases a <;> rfl

theorem sigBad_envI (kind : PrekeyKind) (tk : BobLT t) (ρ : t.Key) (a : Bool)
    (e : AKE.UAKE.Env (uakeSim prm H)) : sigBad kind tk (envI ρ a e) = sigBad kind tk e := by
  have hk : sessionKybers (envI ρ a e) = sessionKybers e := by
    simp only [sessionKybers, envI, List.filterMap_map]
    congr 1
    funext ts
    exact congrArg _ (bobPair_bI ρ ts.state)
  simp only [sigBad, hk]
  have hv := aliceView_aI ρ a (e.challenge.state : AliceState t Msg Bool)
  change (match aliceView (aI ρ a (e.challenge.state : AliceState t Msg Bool)) with
    | none => false
    | some av => !(decide (av.params.signed = tk.spk.1) &&
        kyberPublished kind tk (sessionKybers e) av.params.kyber)) = _
  rcases h1 : aliceView (aI ρ a (e.challenge.state : AliceState t Msg Bool)) with _ | av' <;>
    rcases h2 : aliceView (e.challenge.state : AliceState t Msg Bool) with _ | av <;>
    rw [h1, h2] at hv <;> simp at hv
  all_goals first | rfl | simp only [hv]

theorem partner_envI (ρ : t.Key) (a : Bool) (A : AliceState t Msg Bool) (B : BobState t Unit Bool) :
    (tagPartnering prm H).partner (aI ρ a A) (bI ρ B) ↔ (tagPartnering prm H).partner A B := by
  constructor
  · rintro ⟨uk, av, enc, tk, s, h, bv, g, hA, hB, had⟩
    rcases A with _ | _ | ⟨uk', av', enc', gA⟩ <;> simp only [aI, reduceCtorEq] at hA
    injection hA with e1 e2 e3 e4
    have hadA : aliceAD av = aliceAD av' := by rw [← e2]; cases a <;> rfl
    rcases B with _ | _ | ⟨tk', s', h', bv', gB⟩
    · simp [bI] at hB
    · simp [bI] at hB
    have hB' : bI ρ (.done tk' s' h' bv' gB) = .done tk s h bv g := hB
    have key : gB = g ∧ bobAD bv = bobAD bv' := by
      rcases gB <;> simp only [bI] at hB' <;> injection hB' with f1 f2 f3 f4 f5 <;>
        exact ⟨f5, by rw [← f4]; try rfl⟩
    refine ⟨uk', av', enc', tk', s', h', bv', gA, rfl, ?_, ?_⟩
    · show BobState.done tk' s' h' bv' gB = BobState.done tk' s' h' bv' gA
      rw [key.1, ← e4]
    · rw [← hadA, had, key.2]
  · rintro ⟨uk, av, enc, tk, s, h, bv, g, hA, hB, had⟩
    subst hA hB
    refine ⟨uk, if a then { av with keys := setRoot ρ av.keys } else av, enc, tk, s, h,
      if g then { bv with keys := setRoot ρ bv.keys } else bv, g, rfl, ?_, ?_⟩
    · cases g <;> rfl
    · cases a <;> cases g <;> exact had

/-- No session key is `some none`. -/
def KInv (e : AKE.UAKE.Env (uakeSim prm H)) : Prop := ∀ ts ∈ e.tSessions, ts.key ≠ some none

theorem bobOut_ne (st : BobState t Unit Bool) : bobOut st ≠ some none := by
  rcases st with _ | _ | ⟨tk, s, h, bv, g⟩ <;> simp [bobOut]

theorem kinv_tNext (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim
    prm H))
    (w : UMsg t C) (r : AKE.UAKE.Party.StepResult (BobState t Unit Bool) (UMsg t C))
    (he : KInv e) : KInv (tNext prm H e sid ts w r).2 := by
  intro ts' hts'
  cases r with
  | reject => exact he ts' hts'
  | acceptAndSend st w' dn =>
    simp only [tNext] at hts'
    rcases List.mem_or_eq_of_mem_set hts' with h | rfl
    · exact he ts' h
    · cases dn
      · simp
      · exact bobOut_ne st
  | complete st =>
    simp only [tNext] at hts'
    rcases List.mem_or_eq_of_mem_set hts' with h | rfl
    · exact he ts' h
    · exact bobOut_ne st

theorem kinv_chalNext (e : AKE.UAKE.Env (uakeSim prm H)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C)) (he : KInv e) :
    KInv (chalNext prm H e w r).2 := by
  cases r <;> exact he

theorem kinv_openNext (e : AKE.UAKE.Env (uakeSim prm H))
    (r : AKE.UAKE.Party.InitResult (BobState t Unit Bool) (UMsg t C)) (he : KInv e) :
    KInv (openNext prm H e r).2 := by
  intro ts hts
  simp only [openNext, List.mem_append, List.mem_singleton] at hts
  rcases hts with h | rfl
  · exact he ts h
  · simp

theorem kinv_revealNext (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (he : KInv e) :
    KInv (revealNext prm H e sid).2 := by
  intro ts hts
  simp only [revealNext] at hts
  rcases h : e.tSessions[sid]? with _ | ts₁ <;> simp only [h] at hts
  · exact he ts hts
  · rcases hk : ts₁.key with _ | k <;> simp only [hk] at hts
    · exact he ts hts
    · rcases List.mem_or_eq_of_mem_set hts with h' | rfl
      · exact he ts h'
      · have := he ts₁ (List.mem_of_getElem? h)
        rw [hk] at this
        simpa using this

theorem revP_envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H)) :
    AKE.UAKE.revealedPartnered (tagPartnering prm H) (envI ρ a e).challenge.state
        (envI ρ a e).tSessions ↔
      AKE.UAKE.revealedPartnered (tagPartnering prm H) e.challenge.state e.tSessions := by
  simp only [AKE.UAKE.revealedPartnered, envI, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hr, hp⟩
    exact ⟨ts, hts, hr, (partner_envI ρ a _ _).1 hp⟩
  · rintro ⟨ts, hts, hr, hp⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, hr, (partner_envI ρ a _ _).2 hp⟩

theorem authP_envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H))
    (he : KInv e) (tr : AKE.UAKE.Transcript (UMsg t C)) :
    AKE.UAKE.authPartnered (tagPartnering prm H) (envI ρ a e).challenge.state tr
        (envI ρ a e).tSessions ↔
      AKE.UAKE.authPartnered (tagPartnering prm H) e.challenge.state tr e.tSessions := by
  have hkey : ∀ ts ∈ e.tSessions, (∃ k, (tsI ρ ts).key = some (some k)) ↔
      ∃ k, ts.key = some (some k) := by
    intro ts hts
    simp only [tsI]
    split
    · constructor
      · rintro ⟨k, hk⟩
        rcases h : ts.key with _ | _ | k'
        · rw [h] at hk; cases hk
        · exact absurd h (he ts hts)
        · exact ⟨k', rfl⟩
      · rintro ⟨k, hk⟩
        exact ⟨ρ, by rw [hk]; rfl⟩
    · exact Iff.rfl
  simp only [AKE.UAKE.authPartnered, envI, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hk, hp, ht⟩
    exact ⟨ts, hts, (hkey ts hts).1 hk, (partner_envI ρ a _ _).1 hp, ht⟩
  · rintro ⟨ts, hts, hk, hp, ht⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, (hkey ts hts).2 hk, (partner_envI ρ a _ _).2 hp, ht⟩

theorem keyOf_envI_isSome (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H)) :
    (keyOf (envI ρ a e)).isSome = (keyOf e).isSome := by
  simp only [keyOf, envI]
  rcases (e.challenge.state : AliceState t Msg Bool) with _ | _ | _ <;> cases a <;> rfl

open Classical in
/-- `simForge` reads no root of a token position. -/
theorem simForge_envI (ρ : t.Key) (a : Bool) (e : AKE.UAKE.Env (uakeSim prm H)) (he : KInv e) :
    simForge (tagPartnering prm H) (crOf (envI ρ a e)) (envI ρ a e) =
      simForge (tagPartnering prm H) (crOf e) e := by
  have h := authP_envI ρ a e he e.challenge.transcript
  have h' : (envI ρ a e).challenge.transcript = e.challenge.transcript := rfl
  simp only [simForge, crOf, keyOf_envI_isSome, h']
  by_cases hp : AKE.UAKE.authPartnered (tagPartnering prm H) e.challenge.state
    e.challenge.transcript e.tSessions
  · simp [hp, h.2 hp]
  · have hp' : ¬AKE.UAKE.authPartnered (tagPartnering prm H) (envI ρ a e).challenge.state
        e.challenge.transcript (envI ρ a e).tSessions := fun h2 => hp (h.1 h2)
    simp [hp, hp']

end Invariance

section Outcome

variable {m : Type → Type} {K UK TK W : Type} {proto : AKE.UAKE.Scheme m K UK TK W}

open Classical in
/-- The outcome of a run with a coin on a win without a partner: the coin under the reveal of a
partner or a win without a partner, and the guess otherwise. -/
theorem simOutcome_true (π : AKE.UAKE.Partnering proto) (r : SimRun proto) (c : Bool) :
    simOutcome π r true c =
      if decide (AKE.UAKE.revealedPartnered π r.envPo.challenge.state r.envPo.tSessions) ||
        simForge π r.cr r.envCh then c else (r.guess == r.b) := by
  unfold simOutcome
  by_cases hK : r.cr.K0.isNone = true
  · have hf : simForge π r.cr r.envCh = false := by
      simp [simForge, Option.isNone_iff_eq_none.1 hK]
    simp [hK, hf]
  · simp only [hK, Bool.false_eq_true, ↓reduceIte]
    by_cases hf : simForge π r.cr r.envCh = true <;> simp [hf]

end Outcome

section Token

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (valid : EC t → Prop)
  (good : t.Bytes → Prop)

/-- The keys of the challenge with the root fixed to `ρ`. -/
def kfR (ρ : t.Key) : ProbComp (Keys t) := do
  let c ← $ᵗ t.Key
  let p ← $ᵗ t.Key
  pure ⟨ρ, c, 0, p⟩

theorem kfR_eq (ρ ρ₀ : t.Key) : kfR ρ = setRoot ρ <$> kfR ρ₀ := by
  simp [kfR, setRoot, map_bind]

/-- The state of `odhRed₆` under the game. -/
abbrev OState (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :=
  (AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) × RedState t) ×
    GODHState t

/-- The handler of `odhRed₆` under the game whose challenge has the root `ρ`. -/
noncomputable abbrev compR (ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :=
  compI (prm := prm) (godhWith o good tk.spk (kfR ρ)) (odhH o ae prm msg hasOPK kind uk tk d)
    (scrubSpk d tk)

/-- Bob's step under the game whose challenge has the root `ρ`, from the reduction state with the
root of the challenge keys replaced by `ρ`, is his step under the game with the root `ρ₀`, with
the roots of his token positions replaced by `ρ`. -/
theorem bob_nat (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (ρ ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (st : BobState t Unit Bool)
    (hst : ∀ tk' s h, st = .awaiting tk' s h →
      tk' = scrubSpk d tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k)
    (w : UMsg t C) (r : RedState t) (g : GODHState t)
    (hcons : ∀ km, g.chal = some km → ∃ ks, r.chalKeys = some ks) :
    (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).step (bI ρ st) w).run
        (redI ρ r))).run g =
      (fun z => ((mapR (bI ρ) z.1.1, redI ρ z.1.2), z.2)) <$>
        (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
          (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).step st w).run r)).run g := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, bI, mapR]; done)
  all_goals try (cases g' <;> simp [recipient, bI, mapR]; done)
  obtain ⟨rfl, hpq, hopk⟩ := hst _ _ _ rfl
  cases h
  simp only [recipient, bI, StateT.run_bind, simulateQ_bind]
  rw [odh_bobKeys_run₂ o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk d hik hspk sess hpq
      hopk wi ⟨none, []⟩ (godhWith o good tk.spk (kfR ρ)) (fun _ => rfl) (redI ρ r) g
      (fun km h => by obtain ⟨ks, hks⟩ := hcons km h; exact ⟨setRoot ρ ks, by simp [redI, hks]⟩),
    odh_bobKeys_run₂ o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk d hik hspk sess hpq
      hopk wi ⟨none, []⟩ (godhWith o good tk.spk (kfR ρ₀)) (fun _ => rfl) r g hcons]
  simp only [pure_bind]
  rcases hlb : loggedBob o prm false ⟨none, []⟩ tk sess wi with _ | ⟨bv, km⟩
  · simp [mapR]
  · by_cases hm : g.chal = some km
    · obtain ⟨ks, hks⟩ := hcons km hm
      simp only [odhBobOut, hm, ↓reduceIte, redI, hks, Option.map_some]
      have had1 : bobAD (⟨scrubPS d bv.params, setRoot ρ ks⟩ : BView t) =
          bobAD (⟨scrubPS d bv.params, ks⟩ : BView t) := rfl
      have hch : (setRoot ρ ks).chain = ks.chain := rfl
      have hpq' : (setRoot ρ ks).pqr = ks.pqr := rfl
      simp only [odhH, odhHooks, had1, hch, hpq']
      rcases hd : ae.decrypt ks.chain (bobAD (⟨scrubPS d bv.params, ks⟩ : BView t)) c with _ | m
      · simp [hd, mapR, hks]
      · simp [hd, liftM_odh_run', StateT.run_bind, mapR, bI, hks]
    · simp only [odhBobOut, hm, ↓reduceIte]
      simp only [odhH, odhHooks]
      rcases hd : ae.decrypt (scrubVS d bv).keys.chain (bobAD (scrubVS d bv)) c with _ | m
      · simp [hd, mapR, redI]
      · simp [hd, liftM_odh_run', StateT.run_bind, mapR, bI, redI]

/-- Alice is in `start`. -/
def isStart : AliceState t Msg Bool → Bool
  | .start _ => true
  | _ => false

/-- Alice has sent her message. -/
def aliceSent : AliceState t Msg Bool → Bool
  | .sent .. => true
  | _ => false

/-- A step result of Alice that sends from `sent`. -/
def sentR : AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C) → Bool
  | .acceptAndSend st _ _ => aliceSent st
  | .complete st => aliceSent st
  | .reject => false

/-- The token flag of Alice's view after her step from `st` with reduction states `r` and `r'`:
set when she leaves `start` on the challenge path. -/
def aflag (a : Bool) (st : AliceState t Msg Bool) (r r' : RedState t)
    (res : AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C)) : Bool :=
  a || (isStart st && r.chalKeys.isNone && r'.chalKeys.isSome && sentR res)

/-- Alice's step under the game whose challenge has the root `ρ`, from her state and the
reduction state with their token roots replaced by `ρ`, is her step under the game with the root
`ρ₀`, with the token roots replaced by `ρ`. -/
theorem alice_nat (hAG : AgreeGood o valid good) (ρ ρ₀ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (a : Bool) (st : AliceState t Msg Bool) (w : UMsg t C)
    (r : RedState t) (g : GODHState t)
    (hst : ∀ uk', st = .start uk' →
      valid uk'.ik ∧ g.chal = none ∧ r.chalKeys = none ∧ a = false) :
    (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
      (((initiator prm (odhH o ae prm msg hasOPK kind uk tk d)).step (aI ρ a st) w).run
        (redI ρ r))).run g =
      (fun z => ((mapR (aI ρ (aflag a st r z.1.2 z.1.1)) z.1.1, redI ρ z.1.2), z.2)) <$>
        (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
          (((initiator prm (odhH o ae prm msg hasOPK kind uk tk d)).step st w).run r)).run g := by
  rcases st with uk' | ⟨uk', av, enc, g'⟩ | ⟨uk', av, enc, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, aI, mapR]; done)
  · obtain ⟨hik, hgc, hrc, rfl⟩ := hst uk' rfl
    have hrc' : (redI ρ r).chalKeys = none := by simp [redI, hrc]
    simp only [initiator, aI, StateT.run_bind, simulateQ_bind]
    rw [odh_alice_eager o ae prm msg hasOPK kind valid good hAG uk tk d (kfR ρ) uk' hik B
        (redI ρ r) g hgc,
      odh_alice_eager o ae prm msg hasOPK kind valid good hAG uk tk d (kfR ρ₀) uk' hik B r g hgc]
    simp only [map_bind, bind_assoc]
    refine bind_congr fun z => ?_
    rcases hacc : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp [mapR]
    by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
    · simp only [hG, ↓reduceIte, kfR_eq ρ ρ₀, bind_map_left, map_bind]
      refine bind_congr fun ks => ?_
      simp only [odhH, odhHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run', bind_map_left,
        map_bind, pure_bind, simulateQ_pure, StateT.run_pure]
      have hk1 : ({ scrubBase uk'.ik.2 av with keys := setRoot ρ ks } : AView t).keys.chain =
          ({ scrubBase uk'.ik.2 av with keys := ks } : AView t).keys.chain := rfl
      have had : aliceAD ({ scrubBase uk'.ik.2 av with keys := setRoot ρ ks } : AView t) =
          aliceAD ({ scrubBase uk'.ik.2 av with keys := ks } : AView t) := rfl
      have hw : wireOf prm B ({ scrubBase uk'.ik.2 av with keys := setRoot ρ ks } : AView t) =
          wireOf prm B ({ scrubBase uk'.ik.2 av with keys := ks } : AView t) := rfl
      simp only [hk1, had, hw]
      refine bind_congr fun cc => ?_
      simp [mapR, aI, redI, aflag, isStart, sentR, aliceSent, hrc]
    · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure_bind]
      simp only [odhH, odhHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run', bind_map_left,
        map_bind, pure_bind, simulateQ_pure, StateT.run_pure]
      refine bind_congr fun cc => ?_
      simp [mapR, aI, redI, aflag, isStart, sentR, aliceSent, hrc]
  · simp only [initiator, aI, odhH, odhHooks]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd, mapR, aflag, isStart]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aI, aflag, isStart]
    · have hk1 : ({ av with keys := setRoot ρ av.keys } : AView t).keys.pqr = av.keys.pqr := rfl
      have had : aliceAD ({ av with keys := setRoot ρ av.keys } : AView t) = aliceAD av := rfl
      have hk2 : (setRoot ρ av.keys).pqr = av.keys.pqr := rfl
      simp only [↓reduceIte, hk1, had, hk2]
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd, mapR, aflag, isStart]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aI, aflag, isStart]

theorem init_nat (ρ ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (r : RedState t) (g : GODHState t) :
    (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).init (scrubSpk d tk)).run
        (redI ρ r))).run g =
      (fun z => ((mapI (bI ρ) z.1.1, redI ρ z.1.2), z.2)) <$>
        (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
          (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).init (scrubSpk d tk)).run
            r)).run g := by
  simp only [recipient]
  rcases (scrubSpk d tk).spkSig with e | σ
  · simp [mapI, bI]
  · simp only [odhH, odhHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run', bind_map_left,
      map_bind, bind_assoc]
    refine bind_congr fun s? => ?_
    rcases s? with _ | sess
    · simp [mapI, bI]
    · simp [mapI, bI]

theorem init_tok (ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (r : RedState t) (g : GODHState t) :
    ∀ z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).init (scrubSpk d tk)).run
        r)).run g), tokB (z.1.1.state : BobState t Unit Bool) = false ∧ z.1.2 = r ∧ z.2 = g := by
  intro z hz
  simp only [recipient] at hz
  rcases hσ : (scrubSpk d tk).spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, rfl⟩
  · simp only [odhH, odhHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run', bind_map_left,
      map_bind, bind_assoc] at hz
    obtain ⟨s?, -, hz⟩ := support_bind_exists hz
    rcases s? with _ | sess
    · simp at hz; subst hz; exact ⟨rfl, rfl, rfl⟩
    · simp at hz; subst hz; exact ⟨rfl, rfl, rfl⟩

/-- The token state: the state of `odhRed₆`, whether Alice's view holds the root token, and
whether a session holding the token was revealed. -/
abbrev TState (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :=
  OState o ae prm msg hasOPK kind uk tk d × (Bool × Bool)

/-- The state of `odhRed₆` that a token state means when the token is `ρ`. -/
def interp (ρ : t.Key) {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) : OState o ae prm msg hasOPK kind uk tk d :=
  ((envI ρ s.2.1 s.1.1.1, redI ρ s.1.1.2), s.1.2)

/-- The answer of a query with a revealed root replaced by `ρ`. -/
def relabel (ρ : t.Key) : (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) →
    (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)).Range q →
      (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)).Range q
  | .inr (.revealT _), _ => some ρ
  | _, x => x

/-- The session `sid` holds the token and has a key. -/
def tokAt {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t)))}
    (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) : Bool :=
  match e.tSessions[sid]? with
  | some ts => tokB (ts.state : BobState t Unit Bool) && ts.key.isSome
  | none => false

/-- The query reveals a session holding the token. -/
def isTokRev {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t)))}
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H)) : Bool :=
  match q with
  | .inr (.revealT sid) => tokAt prm e sid
  | _ => false

/-- The token flag of Alice after a step from `pre` to `post`. -/
def updA {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv} (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (pre post : OState o ae prm msg hasOPK kind uk tk d) (a : Bool) : Bool :=
  match q with
  | .inr (.stepChallenge _) => a || (isStart (pre.1.1.challenge.state : AliceState t Msg Bool) &&
      pre.1.2.chalKeys.isNone && post.1.2.chalKeys.isSome &&
      aliceSent (post.1.1.challenge.state : AliceState t Msg Bool))
  | _ => a

/-- **The token handler** for the interpretation `ρ` of the token: the handler of `odhRed₆` with
the placeholder root `ρ₀`, which answers `ρ` to a reveal of a session holding the token and then
sets the reveal mark. -/
noncomputable def implT (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (TState o ae prm msg hasOPK kind uk tk d) ProbComp) := fun q => StateT.mk fun s =>
  (fun z => (if isTokRev prm q s.1.1.1 then relabel ρ q z.1 else z.1,
      (z.2, updA o ae prm msg hasOPK kind q s.1 z.2 s.2.1, s.2.2 || isTokRev prm q s.1.1.1))) <$>
    ((compR o ae prm msg hasOPK kind good ρ₀ uk tk d) q).run s.1

/-- The invariant of the token world for the projection: Alice in `start` has a valid identity
key pair, no challenge, no challenge keys and no token; every waiting session of Bob holds the
reduction's long-term input, a drawn Kyber pair and a valid one-time key; and a challenge has its
keys. -/
def TInv {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) : Prop :=
  (∀ uk', (s.1.1.1.challenge.state : AliceState t Msg Bool) = .start uk' →
      valid uk'.ik ∧ s.1.2.chal = none ∧ s.1.1.2.chalKeys = none ∧ s.2.1 = false) ∧
  (∀ ts ∈ s.1.1.1.tSessions, ∀ tk' s' h,
      (ts.state : BobState t Unit Bool) = .awaiting tk' s' h →
      tk' = scrubSpk d tk ∧ s'.pq ∈ support o.pqKeys ∧ ∀ k, s'.opk = some k → valid k) ∧
  (∀ km, s.1.2.chal = some km → ∃ ks, s.1.1.2.chalKeys = some ks)

theorem implT_run_of_not (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (s : TState o ae prm msg hasOPK kind uk tk d)
    (h : isTokRev prm q s.1.1.1 = false) :
    Prod.map id (interp o ae prm msg hasOPK kind ρ) <$>
        ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) q).run s =
      Prod.map id (fun post => interp o ae prm msg hasOPK kind ρ
        (post, updA o ae prm msg hasOPK kind q s.1 post s.2.1, s.2.2)) <$>
        ((compR o ae prm msg hasOPK kind good ρ₀ uk tk d) q).run s.1 := by
  simp only [implT, StateT.run_mk, h, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
    Functor.map_map]
  rfl

theorem updA_chal {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv} (w : UMsg t C)
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (r r' : RedState t)
    (g g' : GODHState t) (a : Bool)
    (res : AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C)) :
    updA o ae prm msg hasOPK kind (.inr (.stepChallenge w)) ((e, r), g)
        (((chalNext prm _ e w res).2, r'), g') a =
      aflag a (e.challenge.state : AliceState t Msg Bool) r r' res := by
  rcases res with _ | ⟨st, w', dn⟩ | st <;>
    rcases hs : (e.challenge.state : AliceState t Msg Bool) with uk' | _ | _ <;>
    simp [updA, aflag, chalNext, isStart, sentR, aliceSent, hs]


theorem compR_reveal (ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (sid : ℕ)
    (x : OState o ae prm msg hasOPK kind uk tk d) :
    ((compR o ae prm msg hasOPK kind good ρ uk tk d) (.inr (.revealT sid))).run x =
      pure (((revealNext prm _ x.1.1 sid).1 :
          (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)).Range (.inr (.revealT sid))),
        (((revealNext prm _ x.1.1 sid).2, x.1.2), x.2)) := by
  rcases x with ⟨⟨e, r⟩, g⟩
  rw [compI_inr_run, opImpl_revealT_run]
  rfl

theorem implT_run (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (s : TState o ae prm msg hasOPK kind uk tk d) :
    ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) q).run s =
      (fun z => (if isTokRev prm q s.1.1.1 then relabel ρ q z.1 else z.1,
        (z.2, updA o ae prm msg hasOPK kind q s.1 z.2 s.2.1, s.2.2 || isTokRev prm q s.1.1.1))) <$>
      ((compR o ae prm msg hasOPK kind good ρ₀ uk tk d) q).run s.1 := rfl

theorem nat_reveal (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (sid : ℕ)
    (s : TState o ae prm msg hasOPK kind uk tk d) :
    Prod.map id (interp o ae prm msg hasOPK kind ρ) <$>
        ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) (.inr (.revealT sid))).run s =
      ((compR o ae prm msg hasOPK kind good ρ uk tk d) (.inr (.revealT sid))).run
        (interp o ae prm msg hasOPK kind ρ s) := by
  rcases s with ⟨⟨⟨e, r⟩, g⟩, a, bd⟩
  have hrev := revealNext_envI (prm := prm) ρ a e sid
  have hget : (envI ρ a e).tSessions[sid]? = (e.tSessions[sid]?).map (tsI ρ) := by
    simp [envI]
  have hfst : (revealNext prm _ (envI ρ a e) sid).1 =
      if tokAt prm e sid then some ρ else (revealNext prm _ e sid).1 := by
    unfold revealNext tokAt
    rw [hget]
    rcases h : e.tSessions[sid]? with _ | ts
    · rfl
    · simp only [Option.map_some]
      rcases hk : ts.key with _ | kk
      · by_cases hb : tokB (ts.state : BobState t Unit Bool) = true <;> simp [tsI, hk, hb]
      · by_cases hb : tokB (ts.state : BobState t Unit Bool) = true <;> simp [tsI, hk, hb]
  rw [implT_run, compR_reveal, compR_reveal]
  erw [map_pure]
  try erw [map_pure]
  congr 1
  change (_, _) = ((revealNext prm _ (envI ρ a e) sid).1, (((revealNext prm _ (envI ρ a e) sid).2,
    redI ρ r), g))
  rw [hrev, hfst]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1) | (exfalso; exact h1 h2)

theorem nat_open (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (s : TState o ae prm msg hasOPK kind uk tk d) :
    Prod.map id (interp o ae prm msg hasOPK kind ρ) <$>
        ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) (.inr .openT)).run s =ᵈ
      ((compR o ae prm msg hasOPK kind good ρ uk tk d) (.inr .openT)).run
        (interp o ae prm msg hasOPK kind ρ s) := by
  rcases s with ⟨⟨⟨e, r⟩, g⟩, a, bd⟩
  rw [implT_run_of_not _ _ _ _ _ _ _ _ _ _ _ _ (.inr .openT) _ rfl]
  rw [compI_inr_run, interp, compI_inr_run, opImpl_openT_run, opImpl_openT_run]
  refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
    rw [init_nat o ae prm msg hasOPK kind good ρ ρ₀ uk tk d r g]; exact EvalDistEq.rfl)
    fun z hz => ?_
  obtain ⟨htok, -, -⟩ := init_tok o ae prm msg hasOPK kind good ρ₀ uk tk d r g z hz
  have h := openNext_envI ρ a e z.1.1 htok
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.map, id] at h1 h2
  exact ⟨h1, by simp only [interp, updA, h2]⟩

theorem nat_stepT (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (sid : ℕ) (w : UMsg t C)
    (s : TState o ae prm msg hasOPK kind uk tk d) (hs : TInv o ae prm msg hasOPK kind valid s) :
    Prod.map id (interp o ae prm msg hasOPK kind ρ) <$>
        ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) (.inr (.stepT sid w))).run s =ᵈ
      ((compR o ae prm msg hasOPK kind good ρ uk tk d) (.inr (.stepT sid w))).run
        (interp o ae prm msg hasOPK kind ρ s) := by
  rcases s with ⟨⟨⟨e, r⟩, g⟩, a, bd⟩
  obtain ⟨-, hB, hcons⟩ := hs
  rw [implT_run_of_not _ _ _ _ _ _ _ _ _ _ _ _ (.inr (.stepT sid w)) _ rfl]
  rw [compI_inr_run, interp, compI_inr_run, opImpl_stepT_run, opImpl_stepT_run]
  have hget : (envI ρ a e).tSessions[sid]? = (e.tSessions[sid]?).map (tsI ρ) := by
    simp [envI]
  rw [hget]
  rcases h : e.tSessions[sid]? with _ | ts
  · simp [updA]
    exact EvalDistEq.rfl
  rcases hk : ts.key with _ | kk
  · have hk' : (tsI ρ ts).key = none := by simp [tsI, hk]
    simp only [Option.map_some, hk', hk]
    have hst' : (tsI ρ ts).state = bI ρ ts.state := rfl
    rw [hst']
    refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
      rw [bob_nat o ae prm msg hasOPK kind valid good hAG hDG hDR ρ ρ₀ uk tk d hik hspk ts.state
        (fun tk' s' h' hst => hB ts (List.mem_of_getElem? h) tk' s' h' hst) w r g hcons]
      exact EvalDistEq.rfl) fun z _ => ?_
    have h1 := tNext_envI ρ a e sid ts w z.1.1 hk
    have h3 := congrArg Prod.fst h1
    have h2 := congrArg Prod.snd h1
    simp only [Prod.map, id] at h2 h3
    exact ⟨h3, by simp only [interp, updA, h2]⟩
  · have hk' : ∃ k', (tsI ρ ts).key = some k' := by
      by_cases hb : tokB (ts.state : BobState t Unit Bool) = true <;> simp [tsI, hk, hb]
    obtain ⟨k', hk'⟩ := hk'
    simp only [Option.map_some, hk', hk]
    simp [updA]
    exact EvalDistEq.rfl

theorem nat_chal (hAG : AgreeGood o valid good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (w : UMsg t C)
    (s : TState o ae prm msg hasOPK kind uk tk d) (hs : TInv o ae prm msg hasOPK kind valid s) :
    Prod.map id (interp o ae prm msg hasOPK kind ρ) <$>
        ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) (.inr (.stepChallenge w))).run s =ᵈ
      ((compR o ae prm msg hasOPK kind good ρ uk tk d) (.inr (.stepChallenge w))).run
        (interp o ae prm msg hasOPK kind ρ s) := by
  rcases s with ⟨⟨⟨e, r⟩, g⟩, a, bd⟩
  obtain ⟨hA, -, -⟩ := hs
  rw [implT_run_of_not _ _ _ _ _ _ _ _ _ _ _ _ (.inr (.stepChallenge w)) _ rfl]
  rw [compI_inr_run, interp, compI_inr_run, opImpl_stepChallenge_run,
    opImpl_stepChallenge_run]
  have hdone : (envI ρ a e).challengeDone = e.challengeDone := rfl
  have hcs : ((envI ρ a e).challenge.state : AliceState t Msg Bool) =
      aI ρ a (e.challenge.state : AliceState t Msg Bool) := rfl
  rw [hdone, hcs]
  rcases hd : e.challengeDone
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
      rw [alice_nat o ae prm msg hasOPK kind valid good hAG ρ ρ₀ uk tk d a e.challenge.state w
        r g hA]
      exact EvalDistEq.rfl) fun z _ => ?_
    have h1 := chalNext_envI ρ a (aflag a e.challenge.state r z.1.2 z.1.1) e w z.1.1
      (fun h => by rw [h]; simp [aflag, sentR])
    have h3 := congrArg Prod.fst h1
    have h2 := congrArg Prod.snd h1
    simp only [Prod.map, id] at h2 h3
    refine ⟨h3, ?_⟩
    erw [updA_chal]
    exact congrArg (fun x => ((x, redI ρ z.1.2), z.2)) h2
  · simp only [↓reduceIte]
    have hu : updA o ae prm msg hasOPK kind (.inr (.stepChallenge w)) ((e, r), g) ((e, r), g) a =
        a := by
      simp only [updA]; rcases r.chalKeys <;> simp
    have hl : (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
        ((fun z => (z.1.1, z.1.2, z.2)) <$> (pure (Sum.inr (), e) :
          StateT (RedState t) (OracleComp (GODHSpec t)) _).run r)).run g =
        pure (((Sum.inr () : UMsg t C ⊕ Unit), (e, r)), g) := rfl
    have hr : (simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
        ((fun z => (z.1.1, z.1.2, z.2)) <$> (pure (Sum.inr (), envI ρ a e) :
          StateT (RedState t) (OracleComp (GODHSpec t)) _).run (redI ρ r))).run g =
        pure (((Sum.inr () : UMsg t C ⊕ Unit), (envI ρ a e, redI ρ r)), g) := rfl
    erw [hl, hr, map_pure, map_pure]
    try erw [map_pure]
    simp only [Prod.map, id, hu, interp]
    exact EvalDistEq.rfl

/-- **The projection of the token world.** Every step of the token handler, mapped by `interp ρ`,
is the step of `odhRed₆` under the game whose challenge has the root `ρ`, from a state with
`TInv`. -/
theorem nat_step (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (s : TState o ae prm msg hasOPK kind uk tk d) (hs : TInv o ae prm msg hasOPK kind valid s) :
    Prod.map id (interp o ae prm msg hasOPK kind ρ) <$>
        ((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) q).run s =ᵈ
      ((compR o ae prm msg hasOPK kind good ρ uk tk d) q).run
        (interp o ae prm msg hasOPK kind ρ s) := by
  rcases q with u | op
  · rw [implT_run_of_not _ _ _ _ _ _ _ _ _ _ _ _ (.inl u) _ rfl, compI_inl_run, compI_inl_run,
      Functor.map_map]
    rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · exact nat_open o ae prm msg hasOPK kind good ρ₀ ρ uk tk d s
  · exact nat_stepT o ae prm msg hasOPK kind valid good hAG hDG hDR ρ₀ ρ uk tk d hik hspk sid w s
      hs
  · rw [nat_reveal]
  · exact nat_chal o ae prm msg hasOPK kind valid good hAG ρ₀ ρ uk tk d w s hs

theorem odhE_init_mem (ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (r : RedState t) (g : GODHState t) (z)
    (hz : z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).init (scrubSpk d tk)).run
        r)).run g)) :
    z.1.2 = r ∧ z.2 = g ∧ ((z.1.1.state : BobState t Unit Bool) = .dead ∨ ∃ sess,
      (z.1.1.state : BobState t Unit Bool) = .awaiting (scrubSpk d tk) sess () ∧
        some sess ∈ support (openDraw o hasOPK kind (scrubSpk d tk))) := by
  simp only [recipient] at hz
  rcases hσ : (scrubSpk d tk).spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, Or.inl rfl⟩
  · simp only [odhH, odhHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run', bind_map_left,
      map_bind, bind_assoc] at hz
    obtain ⟨s?, hs?, hz⟩ := support_bind_exists hz
    rcases s? with _ | sess
    · simp at hz; subst hz; exact ⟨rfl, rfl, Or.inl rfl⟩
    · simp at hz; subst hz; exact ⟨rfl, rfl, Or.inr ⟨sess, rfl, hs?⟩⟩

theorem odhE_bob_mem (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (ρ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (st : BobState t Unit Bool)
    (hst : ∀ tk' s h, st = .awaiting tk' s h →
      tk' = scrubSpk d tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k)
    (w : UMsg t C) (r : RedState t) (g : GODHState t)
    (hcons : ∀ km, g.chal = some km → ∃ ks, r.chalKeys = some ks) (z)
    (hz : z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).step st w).run r)).run g)) :
    z.1.2 = r ∧ z.2.chal = g.chal ∧ z.2.hit = g.hit ∧
      (z.1.1 = .reject ∨ ∃ tk' sess h bv f c, st = .awaiting tk' sess h ∧
        z.1.1 = .acceptAndSend (.done tk' sess h bv f) c true) := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient] at hz; subst hz; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩)
  obtain ⟨rfl, hpq, hopk⟩ := hst _ _ _ rfl
  cases h
  simp only [recipient, StateT.run_bind, simulateQ_bind] at hz
  rw [odh_bobKeys_run₂ o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk d hik hspk sess hpq
    hopk wi ⟨none, []⟩ (godhWith o good tk.spk (kfR ρ)) (fun _ => rfl) r g hcons] at hz
  simp only [pure_bind] at hz
  rcases hlb : loggedBob o prm false ⟨none, []⟩ tk sess wi with _ | ⟨bv, km⟩ <;>
    simp only [hlb] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · generalize hres : odhBobOut d g r bv km = res at hz
    rcases res with _ | ⟨bv', f⟩
    · simp at hz; subst hz
      exact ⟨rfl, by dsimp only; split <;> rfl, by dsimp only; split <;> rfl, Or.inl rfl⟩
    · simp only [odhH, odhHooks] at hz
      rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m
      · simp [hd] at hz; subst hz
        exact ⟨rfl, by dsimp only; split <;> rfl, by dsimp only; split <;> rfl, Or.inl rfl⟩
      · simp [hd, StateT.run_bind, liftM_odh_run'] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact ⟨rfl, by dsimp only; split <;> rfl, by dsimp only; split <;> rfl,
          Or.inr ⟨_, _, _, _, _, _, rfl, rfl⟩⟩

theorem odhE_alice_mem (hAG : AgreeGood o valid good) (ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (st : AliceState t Msg Bool) (w : UMsg t C) (r : RedState t)
    (g : GODHState t) (hst : ∀ uk', st = .start uk' → valid uk'.ik ∧ g.chal = none) (z)
    (hz : z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ)))
      (((initiator prm (odhH o ae prm msg hasOPK kind uk tk d)).step st w).run r)).run g)) :
    (z.1.1 = .reject ∧ z.1.2 = r ∧ z.2 = g) ∨
    (∃ uk' av enc c, st = .start uk' ∧ z.1.1 = .acceptAndSend (.sent uk' av enc true) c false ∧
      ((∃ km ks, z.1.2 = { r with chalKeys := some ks } ∧
        z.2 = ⟨g.log, some km, decide (km ∈ g.log)⟩) ∨
      (z.1.2 = r ∧ z.2 = g ∧ ∃ B y, w = .bundle B ∧ y ∈ support (o.aliceDraw B.kyber) ∧
        aliceTry o prm uk' B y.1 y.2 = .ok av ∧ chalGuard o prm uk' B tk.spk.1 = false))) ∨
    (∃ uk' av enc g', st = .sent uk' av enc g' ∧ z.1.1 = .complete (.done uk' av enc g') ∧
      z.1.2 = r ∧ z.2 = g) := by
  rcases st with uk' | ⟨uk', av, enc, g'⟩ | ⟨uk', av, enc, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator] at hz; subst hz; exact Or.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨hik, hgc⟩ := hst uk' rfl
    simp only [initiator, StateT.run_bind, simulateQ_bind] at hz
    rw [odh_alice_eager o ae prm msg hasOPK kind valid good hAG uk tk d (kfR ρ) uk' hik B r g
      hgc] at hz
    simp only [bind_assoc] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rcases hacc : aliceAccept o prm uk' B y.1 y.2 with _ | ⟨av, rec⟩ <;> simp only [hacc] at hz
    · simp at hz; subst hz; exact Or.inl ⟨rfl, rfl, rfl⟩
    · by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
      · simp only [hG, ↓reduceIte, bind_map_left] at hz
        obtain ⟨ks, -, hz⟩ := support_bind_exists hz
        simp [odhH, odhHooks, StateT.run_bind, liftM_odh_run'] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩)
      · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure_bind] at hz
        simp [odhH, odhHooks, StateT.run_bind, liftM_odh_run'] at hz
        obtain ⟨c', -, rfl⟩ := hz
        have hm := Invariants.aliceAccept_map_fst o prm uk' B y.1 y.2
        rw [hacc] at hm
        have hok : aliceTry o prm uk' B y.1 y.2 = .ok av := by
          rcases ha : aliceTry o prm uk' B y.1 y.2 with e | av'
          · rw [ha] at hm; simp [Except.toOption] at hm
          · rw [ha] at hm; simp [Except.toOption] at hm; rw [hm]
        exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, Or.inr ⟨rfl, rfl, B, y, rfl, hy, hok,
          by simpa using hG⟩⟩)
  · simp only [initiator, odhH, odhHooks] at hz
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp [hd] at hz; subst hz; exact Or.inl ⟨rfl, rfl, rfl⟩
    · by_cases hm : m = uk'.msg <;> simp [hd, hm] at hz <;> subst hz
      · exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- The invariant of the token world: `TInv`; Alice off the token holds a view accepted off the
challenge guard; every Kyber pair of Bob is a drawn pair; and the reveal mark has a revealed
session holding the token, with a key. -/
def MInv {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) : Prop :=
  TInv o ae prm msg hasOPK kind valid s ∧
  (∀ uk' av enc g, ((s.1.1.1.challenge.state : AliceState t Msg Bool) = .sent uk' av enc g ∨
      (s.1.1.1.challenge.state : AliceState t Msg Bool) = .done uk' av enc g) → s.2.1 = false →
    valid uk'.ik ∧ ∃ B y, y ∈ support (o.aliceDraw B.kyber) ∧
      aliceTry o prm uk' B y.1 y.2 = .ok av ∧ chalGuard o prm uk' B tk.spk.1 = false) ∧
  (∀ ts ∈ s.1.1.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Unit Bool) = some pq →
    pq ∈ support o.pqKeys) ∧
  (s.2.2 = true → ∃ ts ∈ s.1.1.1.tSessions, ts.revealed = true ∧
    tokB (ts.state : BobState t Unit Bool) = true ∧ ts.key ≠ none)

/-- The token-world invariant on a state of `odhRed₆` and flags. -/
abbrev MInvF {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv} (a bd : Bool)
    (x : OState o ae prm msg hasOPK kind uk tk d) : Prop :=
  MInv o ae prm msg hasOPK kind valid (x, a, bd)

theorem revealNext_mem {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (sid : ℕ) :
    ∀ ts ∈ (revealNext prm _ e sid).2.tSessions, ∃ ts₀ ∈ e.tSessions,
      ts.state = ts₀.state ∧ ts.key = ts₀.key ∧ (ts₀.revealed = true → ts.revealed = true) := by
  intro ts hts
  simp only [revealNext] at hts
  rcases h : e.tSessions[sid]? with _ | ts₁ <;> simp only [h] at hts
  · exact ⟨ts, hts, rfl, rfl, id⟩
  · rcases hk : ts₁.key with _ | k <;> simp only [hk] at hts
    · exact ⟨ts, hts, rfl, rfl, id⟩
    · rcases List.mem_or_eq_of_mem_set hts with hm | rfl
      · exact ⟨ts, hm, rfl, rfl, id⟩
      · exact ⟨ts₁, List.mem_of_getElem? h, rfl, hk.symm, fun _ => rfl⟩

theorem revealNext_key {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (sid : ℕ)
    (ts : AKE.UAKE.TSession (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (k : Option
        t.Key)
    (h : e.tSessions[sid]? = some ts) (hk : ts.key = some k) :
    (revealNext prm _ e sid).2.tSessions = e.tSessions.set sid { ts with revealed := true } := by
  simp [revealNext, h, hk]

theorem revealNext_nokey {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (sid : ℕ)
    (h : ∀ ts, e.tSessions[sid]? = some ts → ts.key = none) :
    (revealNext prm _ e sid).2 = e := by
  unfold revealNext
  split
  · rfl
  · next ts hts => rw [h ts hts]

theorem revealNext_challenge {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (sid : ℕ) :
    (revealNext prm _ e sid).2.challenge = e.challenge := by
  unfold revealNext; split
  · rfl
  · split <;> rfl

theorem revealNext_tok {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (sid : ℕ)
    (h : tokAt prm e sid = true) :
    ∃ ts ∈ (revealNext prm _ e sid).2.tSessions, ts.revealed = true ∧
      tokB (ts.state : BobState t Unit Bool) = true ∧ ts.key ≠ none := by
  unfold tokAt at h
  rcases hg : e.tSessions[sid]? with _ | ts <;> simp only [hg] at h
  · cases h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hb, hk⟩ := h
  obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.1 hk
  refine ⟨{ ts with revealed := true }, ?_, rfl, hb, by simp [hkk]⟩
  simp only [revealNext, hg, hkk]
  obtain ⟨i, hi⟩ : ∃ i, i = sid := ⟨sid, rfl⟩
  have hlt : sid < e.tSessions.length := (List.getElem?_eq_some_iff.1 hg).1
  exact List.mem_set hlt _

theorem minv_alice (hAG : AgreeGood o valid good) (ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (a bd : Bool)
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (r : RedState t)
    (g : GODHState t) (w : UMsg t C) (hx : MInvF o ae prm msg hasOPK kind valid a bd ((e, r), g))
    (z) (hz : z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
      (((initiator prm (odhH o ae prm msg hasOPK kind uk tk d)).step e.challenge.state w).run
        r)).run g)) :
    MInvF o ae prm msg hasOPK kind valid
      (updA o ae prm msg hasOPK kind (.inr (.stepChallenge w)) ((e, r), g)
        (((chalNext prm _ e w z.1.1).2, z.1.2), z.2) a)
      (bd || isTokRev prm (.inr (.stepChallenge w)) e) (((chalNext prm _ e w z.1.1).2, z.1.2), z.2)
          := by
  obtain ⟨⟨hA, hB, hcons⟩, m1, m2, m3⟩ := hx
  erw [updA_chal]
  simp only [isTokRev, Bool.or_false]
  rcases odhE_alice_mem o ae prm msg hasOPK kind valid good hAG ρ₀ uk tk d e.challenge.state w r g
    (fun uk' h => ⟨(hA uk' h).1, (hA uk' h).2.1⟩) z hz with
    ⟨h1, h2, h3⟩ | ⟨uk', av, enc, c, hst, h1, hpath⟩ | ⟨uk', av, enc, g', hst, h1, h2, h3⟩
  · rw [h1, h2, h3]
    simp only [chalNext, aflag, sentR, Bool.and_false, Bool.or_false]
    exact ⟨⟨hA, hB, hcons⟩, m1, m2, m3⟩
  · obtain ⟨-, -, hrc, ha⟩ := hA uk' hst
    simp only at hrc ha
    rw [h1]
    rcases hpath with ⟨km, ks, h2, h3⟩ | ⟨h2, h3, B, y, -, hy, hok, hG⟩
    · rw [h2, h3]
      have hfl : aflag a e.challenge.state r { r with chalKeys := some ks }
          (.acceptAndSend (.sent uk' av enc true) c false :
            AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C)) = true := by
        simp [aflag, hst, isStart, hrc, sentR, aliceSent]
      erw [hfl]
      refine ⟨⟨fun uk'' h => by simp [chalNext] at h, hB, fun km' h => ⟨ks, rfl⟩⟩,
        fun _ _ _ _ _ h => by simp at h, m2, m3⟩
    · rw [h2, h3]
      have hfl : aflag a e.challenge.state r r
          (.acceptAndSend (.sent uk' av enc true) c false :
            AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C)) = a := by
        simp [aflag, hrc]
      erw [hfl]
      refine ⟨⟨fun uk'' h => by simp [chalNext] at h, hB, hcons⟩, fun uk'' av' enc' g'' h _ => ?_,
        m2, m3⟩
      simp only [chalNext] at h
      rcases h with h | h
      · injection h with e1 e2 e3 e4
        subst e1 e2
        exact ⟨(hA uk' hst).1, B, y, hy, hok, hG⟩
      · cases h
  · rw [h1, h2, h3]
    have hfl : aflag a e.challenge.state r r (.complete (.done uk' av enc g') :
        AKE.UAKE.Party.StepResult (AliceState t Msg Bool) (UMsg t C)) = a := by
      simp [aflag, hst, isStart]
    erw [hfl]
    refine ⟨⟨fun uk'' h => by simp [chalNext] at h, hB, hcons⟩, fun uk'' av' enc' g'' h ha => ?_,
      m2, m3⟩
    simp only [chalNext] at h
    rcases h with h | h
    · cases h
    · injection h with e1 e2 e3 e4
      subst e1 e2 e3 e4
      exact m1 uk' av enc g' (Or.inl hst) ha

theorem minv_bob (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (a bd : Bool)
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (r : RedState t)
    (g : GODHState t) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm (odhH o ae prm msg hasOPK
      kind uk tk d))) (w : UMsg t C)
    (hx : MInvF o ae prm msg hasOPK kind valid a bd ((e, r), g)) (hts : e.tSessions[sid]? = some ts)
    (hk : ts.key = none) (z)
    (hz : z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).step ts.state w).run r)).run g)) :
    MInvF o ae prm msg hasOPK kind valid
      (updA o ae prm msg hasOPK kind (.inr (.stepT sid w)) ((e, r), g)
        (((tNext prm _ e sid ts w z.1.1).2, z.1.2), z.2) a)
      (bd || isTokRev prm (.inr (.stepT sid w)) e) (((tNext prm _ e sid ts w z.1.1).2, z.1.2), z.2)
          := by
  obtain ⟨⟨hA, hB, hcons⟩, m1, m2, m3⟩ := hx
  have hmem : ts ∈ e.tSessions := List.mem_of_getElem? hts
  obtain ⟨hr, hc, hh, hres⟩ := odhE_bob_mem o ae prm msg hasOPK kind valid good hAG hDG hDR ρ₀ uk tk
    d hik hspk ts.state (fun tk' s' h' hst => hB ts hmem tk' s' h' hst) w r g hcons z hz
  simp only [updA, isTokRev, Bool.or_false]
  rw [hr]
  have hch : (tNext prm _ e sid ts w z.1.1).2.challenge = e.challenge := by
    unfold tNext; split <;> rfl
  rcases hres with h1 | ⟨tk', sess, h', bv, f, c, hst, h1⟩
  · rw [h1]
    simp only [tNext]
    exact ⟨⟨fun uk' h => by rw [hc]; exact hA uk' h, hB, fun km h => hcons km (hc ▸ h)⟩, m1, m2,
      m3⟩
  · rw [h1]
    have hsess : ∀ ts' ∈ (tNext prm _ e sid ts w (.acceptAndSend (.done tk' sess h' bv f) c true :
        AKE.UAKE.Party.StepResult (BobState t Unit Bool) (UMsg t C))).2.tSessions,
        ts' ∈ e.tSessions ∨ (ts'.state : BobState t Unit Bool) = .done tk' sess h' bv f := by
      intro ts' h
      simp only [tNext] at h
      rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    refine ⟨⟨fun uk' h => by rw [hc]; exact hA uk' (by simpa [tNext] using h), ?_,
      fun km h => hcons km (hc ▸ h)⟩, fun uk' av enc g' h ha => m1 uk' av enc g'
        (by simpa [tNext] using h) ha, ?_, fun hb => ?_⟩
    · intro ts' hts' tk'' s' h'' hst'
      rcases hsess ts' hts' with hm | he
      · exact hB ts' hm tk'' s' h'' hst'
      · rw [he] at hst'; cases hst'
    · intro ts' hts' pq hpq
      rcases hsess ts' hts' with hm | he
      · exact m2 ts' hm pq hpq
      · rw [he] at hpq
        simp only [bobPair, Option.some.injEq] at hpq
        exact m2 ts hmem pq (by rw [hst]; simp [bobPair, hpq])
    · obtain ⟨ts', hts', hrv, htb, hkey⟩ := m3 hb
      refine ⟨ts', ?_, hrv, htb, hkey⟩
      simp only [tNext]
      exact mem_set_of_key (fun t' => t'.key ≠ none) hts' hkey
        (fun t' h2 => by rw [hts] at h2; cases h2; simp [hk])

theorem minv_init (hEC : EcKeysValid o valid) (ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) (a bd : Bool)
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (r : RedState t)
    (g : GODHState t) (hx : MInvF o ae prm msg hasOPK kind valid a bd ((e, r), g)) (z)
    (hz : z ∈ support ((simulateQ (AEAD.withUnif (godhWith o good tk.spk (kfR ρ₀)))
      (((recipient prm (odhH o ae prm msg hasOPK kind uk tk d)).init (scrubSpk d tk)).run
        r)).run g)) :
    MInvF o ae prm msg hasOPK kind valid
      (updA o ae prm msg hasOPK kind (.inr .openT) ((e, r), g)
        (((openNext prm _ e z.1.1).2, z.1.2), z.2) a)
      (bd || isTokRev prm (.inr .openT) e) (((openNext prm _ e z.1.1).2, z.1.2), z.2) := by
  obtain ⟨⟨hA, hB, hcons⟩, m1, m2, m3⟩ := hx
  obtain ⟨hr, hg, hst⟩ := odhE_init_mem o ae prm msg hasOPK kind good ρ₀ uk tk d r g z hz
  simp only [updA, isTokRev, Bool.or_false]
  rw [hr, hg]
  have hsess : ∀ ts ∈ (openNext prm _ e z.1.1).2.tSessions, ts ∈ e.tSessions ∨
      ts.state = z.1.1.state := by
    intro ts h
    simp only [openNext, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact Or.inl h
    · exact Or.inr rfl
  refine ⟨⟨fun uk' h => hA uk' h, ?_, hcons⟩, fun uk' av enc g' h ha => m1 uk' av enc g' h ha, ?_,
    fun hb => ?_⟩
  · intro ts hts tk' s' h hst'
    rcases hsess ts hts with hm | he
    · exact hB ts hm tk' s' h hst'
    · rw [he] at hst'
      rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> rw [hst] at hst'
      · cases hst'
      · cases hst'
        refine ⟨rfl, ?_, fun k hk => hEC k (openDraw_opk o hasOPK kind _ _ hsupp k hk)⟩
        rcases SigBad.openDraw_pair o hasOPK kind _ _ hsupp _ rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · intro ts hts pq hpq
    rcases hsess ts hts with hm | he
    · exact m2 ts hm pq hpq
    · rw [he] at hpq
      rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> rw [hst] at hpq
      · cases hpq
      · simp only [bobPair, Option.some.injEq] at hpq
        subst hpq
        rcases SigBad.openDraw_pair o hasOPK kind _ _ hsupp _ rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · obtain ⟨ts', hts', h1, h2, h3⟩ := m3 hb
    exact ⟨ts', by simp [openNext, hts'], h1, h2, h3⟩

theorem minv_reveal {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv} (a bd : Bool)
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) (r : RedState t)
    (g : GODHState t) (sid : ℕ) (hx : MInvF o ae prm msg hasOPK kind valid a bd ((e, r), g)) :
    MInvF o ae prm msg hasOPK kind valid
      (updA o ae prm msg hasOPK kind (.inr (.revealT sid)) ((e, r), g)
        (((revealNext prm _ e sid).2, r), g) a)
      (bd || isTokRev prm (.inr (.revealT sid)) e) (((revealNext prm _ e sid).2, r), g) := by
  obtain ⟨⟨hA, hB, hcons⟩, m1, m2, m3⟩ := hx
  have hc := revealNext_challenge o ae prm msg hasOPK kind e sid
  have hmem := revealNext_mem o ae prm msg hasOPK kind e sid
  simp only [updA]
  refine ⟨⟨fun uk' h => hA uk' (by simpa only [hc] using h), fun ts hts tk' s' h hst => ?_, hcons⟩,
    fun uk' av enc g' h ha => m1 uk' av enc g' (by simpa only [hc] using h) ha,
    fun ts hts pq hpq => ?_, fun hb => ?_⟩
  · obtain ⟨ts₀, h0, hs, -, -⟩ := hmem ts hts
    exact hB ts₀ h0 tk' s' h (by rw [← hs]; exact hst)
  · obtain ⟨ts₀, h0, hs, -, -⟩ := hmem ts hts
    exact m2 ts₀ h0 pq (by rw [← hs]; exact hpq)
  · simp only [isTokRev, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · obtain ⟨ts', hts', h1, h2, h3⟩ := m3 hb
      by_cases hall : ∀ ts, e.tSessions[sid]? = some ts → ts.key = none
      · rw [revealNext_nokey o ae prm msg hasOPK kind e sid hall]
        exact ⟨ts', hts', h1, h2, h3⟩
      push_neg at hall
      obtain ⟨ts₁, h, hk⟩ := hall
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
      rw [revealNext_key o ae prm msg hasOPK kind e sid ts₁ k h hk]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hts'
      by_cases hs : i = sid
      · subst hs
        rw [List.getElem?_eq_getElem hi] at h
        cases h
        exact ⟨{ e.tSessions[i] with revealed := true }, List.mem_set hi _, rfl, h2, h3⟩
      · refine ⟨e.tSessions[i], ?_, h1, h2, h3⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by simpa using hi, by rw [List.getElem_set_ne (Ne.symm hs)]⟩
    · exact revealNext_tok o ae prm msg hasOPK kind e sid hb

/-- **The invariant of the token world** is kept by every step of the token handler. -/
theorem minv_step (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (s : TState o ae prm msg hasOPK kind uk tk d)
    (hs : MInv o ae prm msg hasOPK kind valid s) :
    ∀ z ∈ support (((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) q).run s),
      MInv o ae prm msg hasOPK kind valid z.2 := by
  intro z hz
  rw [implT_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases s with ⟨x, a, bd⟩
  exact comp_rel (prm := prm) (godhWith o good tk.spk (kfR ρ₀))
    (odhH o ae prm msg hasOPK kind uk tk d) (scrubSpk d tk)
    (MInvF o ae prm msg hasOPK kind valid a bd)
    (fun q x y => MInvF o ae prm msg hasOPK kind valid (updA o ae prm msg hasOPK kind q x y a)
      (bd || isTokRev prm q x.1.1) y)
    (fun u x hx => by simpa [updA, isTokRev] using hx)
    (fun e r g w hx z hz _ => minv_alice o ae prm msg hasOPK kind valid good hAG ρ₀ uk tk d a bd e
      r g w hx z hz)
    (fun e r g w hx _ => by
      have hu : updA o ae prm msg hasOPK kind (.inr (.stepChallenge w)) ((e, r), g) ((e, r), g) a =
          a := by
        simp only [updA]; rcases r.chalKeys <;> simp
      rw [hu]; simpa [isTokRev] using hx)
    (fun e r g sid ts w hx hts hk z hz => minv_bob o ae prm msg hasOPK kind valid good hAG hDG hDR
      ρ₀ uk tk d hik hspk a bd e r g sid ts w hx hts hk z hz)
    (fun e r g sid w hx _ => by simpa [updA, isTokRev] using hx)
    (fun e r g hx z hz => minv_init o ae prm msg hasOPK kind valid good hEC ρ₀ uk tk d hlr a bd e r
      g hx z hz)
    (fun e r g sid hx => minv_reveal o ae prm msg hasOPK kind valid a bd e r g sid hx)
    q x hs y hy

/-- Alice's output for her state and token flag. -/
def kindA (a : Bool) : AliceState t Msg Bool → SymbolicRoot.K0Kind t.Key
  | .done _ av _ _ => if a then .sym else .fallback av.keys.root
  | _ => .none

/-- Alice's output at the stage boundary, read from the token state. -/
def kindT {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) : SymbolicRoot.K0Kind t.Key :=
  kindA s.2.1 (s.1.1.1.challenge.state : AliceState t Msg Bool)

/-- The stage boundary of the token world. -/
def bndT {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) : TState o ae prm msg hasOPK kind uk tk d :=
  (((doneE s.1.1.1, s.1.1.2), s.1.2), s.2)

/-- The start state of the token world. -/
def s₀T (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :
    TState o ae prm msg hasOPK kind uk tk d :=
  (((initE uk, RedState.init), ⟨[], none, false⟩), false, false)

/-- **The token game** of the challenge stage and the key-distinguishing stage of `odhRed₆`. -/
noncomputable def symG (ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    SymbolicRoot.SymGame (ℕ ⊕ AKE.UAKE.Op (UMsg t C))
      (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) (TState o ae prm msg hasOPK kind uk tk d)
      A.State t.Key where
  impl ρ := implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d
  chal := A.challenge uk none
  post := A.post
  s₀ := s₀T o ae prm msg hasOPK kind uk tk d
  bnd := bndT o ae prm msg hasOPK kind
  kind := kindT o ae prm msg hasOPK kind

theorem minv_s₀ (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) :
    MInv o ae prm msg hasOPK kind valid (s₀T o ae prm msg hasOPK kind uk tk d) :=
  ⟨⟨fun uk' h => by simp only [s₀T, initE] at h; cases h; exact ⟨huk, rfl, rfl, rfl⟩,
    fun ts hts => by simp [s₀T, initE] at hts, fun km h => by simp [s₀T] at h⟩,
    fun _ _ _ _ h => by simp [s₀T, initE] at h, fun ts hts => by simp [s₀T, initE] at hts,
    fun h => by simp [s₀T] at h⟩

/-- **The token game satisfies the hypotheses of the symbolic-root theorem**, with the invariant
`MInv` and the reveal mark. -/
theorem symG_good (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).Good
      (MInv o ae prm msg hasOPK kind valid) (fun s => s.2.2 = true) where
  inv₀ := minv_s₀ o ae prm msg hasOPK kind valid uk tk d huk
  hinv ρ q s hs := minv_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d hik
    hspk hlr q s hs
  habs ρ q s _ hb z hz := by
    simp only [symG] at hz
    rw [implT_run, support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    simp [hb]
  hagree ρ ρ' q s _ hb E := by
    simp only [symG]
    rw [implT_run, implT_run, prEvent_map, prEvent_map]
    by_cases ht : isTokRev prm q s.1.1.1 = true
    · rw [prEvent_eq_zero_of_forall_not _ _ fun y h => h.2 (by simp [ht]),
        prEvent_eq_zero_of_forall_not _ _ fun y h => h.2 (by simp [ht])]
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
  bnd_inv s hs := hs
  bnd_bad s hs := hs

theorem keyOf_interp (ρ : t.Key) {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) :
    keyOf (interp o ae prm msg hasOPK kind ρ s).1.1 =
      (kindT o ae prm msg hasOPK kind s).key ρ := by
  have h : ∀ (a : Bool) (st : AliceState t Msg Bool), (aliceOut (aI ρ a st)).join =
      (kindA a st).key ρ := by
    intro a st
    rcases st with _ | _ | ⟨uk', av, enc, g'⟩ <;> try rfl
    cases a <;> rfl
  exact h s.2.1 s.1.1.1.challenge.state

/-- **The token game projects to `odhRed₆`.** For each interpretation `ρ`, both stages of the token
game, mapped by `interp ρ`, have the distribution of both stages of `odhRed₆` under the game whose
challenge has the root `ρ`. -/
theorem symG_run2 (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Run2.map (interp o ae prm msg hasOPK kind ρ) <$>
        run2 (implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d)
          (s₀T o ae prm msg hasOPK kind uk tk d) (bndT o ae prm msg hasOPK kind)
          (fun s => (kindT o ae prm msg hasOPK kind s).key ρ) (A.challenge uk none) A.post =ᵈ
      run2 (compR o ae prm msg hasOPK kind good ρ uk tk d)
        (((initE uk : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))),
          RedState.init), (⟨[], none, false⟩ : GODHState t))
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) (A.challenge uk none)
        A.post :=
  run2_dist (implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d)
    (compR o ae prm msg hasOPK kind good ρ uk tk d) (MInv o ae prm msg hasOPK kind valid)
    (interp o ae prm msg hasOPK kind ρ)
    (fun q s hs z hz => minv_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d
      hik hspk hlr q s hs z hz)
    (fun q s hs => nat_step o ae prm msg hasOPK kind valid good hAG hDG hDR ρ₀ ρ uk tk d hik hspk q
      s hs.1)
    (bndT o ae prm msg hasOPK kind) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun s => (kindT o ae prm msg hasOPK kind s).key ρ) (fun x => keyOf x.1.1)
    (fun _ hs => ⟨hs, rfl⟩) (fun s => keyOf_interp o ae prm msg hasOPK kind ρ s)
    (A.challenge uk none) A.post (s₀T o ae prm msg hasOPK kind uk tk d)
    (minv_s₀ o ae prm msg hasOPK kind valid uk tk d huk)

/-- The invariant of the token world for the score: `MInv`, no session key is `some none`, and
Alice's tag is `true`. -/
def SInv {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s : TState o ae prm msg hasOPK kind uk tk d) : Prop :=
  MInv o ae prm msg hasOPK kind valid s ∧ KInv s.1.1.1 ∧
  ∀ uk' av enc g, ((s.1.1.1.challenge.state : AliceState t Msg Bool) = .sent uk' av enc g ∨
    (s.1.1.1.challenge.state : AliceState t Msg Bool) = .done uk' av enc g) → g = true

/-- The fields that the key-distinguishing stage keeps. -/
def FrameT {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (s s' : TState o ae prm msg hasOPK kind uk tk d) : Prop :=
  s'.1.1.1.challengeDone = s.1.1.1.challengeDone ∧ s'.1.1.1.challenge = s.1.1.1.challenge ∧
    s'.1.2.chal = s.1.2.chal ∧ s'.1.2.hit = s.1.2.hit ∧ s'.2.1 = s.2.1

theorem sinv_frame_step (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (s : TState o ae prm msg hasOPK kind uk tk d)
    (hs : SInv o ae prm msg hasOPK kind valid s) :
    ∀ z ∈ support (((implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d) q).run s),
      SInv o ae prm msg hasOPK kind valid z.2 ∧
        (s.1.1.1.challengeDone = true → FrameT o ae prm msg hasOPK kind s z.2) := by
  intro z hz
  have hM := minv_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d hik hspk
    hlr q s hs.1 z hz
  rw [implT_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases s with ⟨x, a, bd⟩
  obtain ⟨⟨⟨hA, hB, hcons⟩, -, -, -⟩, hK, hT⟩ := hs
  refine (fun h => ⟨⟨hM, h.1, h.2.1⟩, h.2.2⟩) (comp_rel (prm := prm)
    (godhWith o good tk.spk (kfR ρ₀)) (odhH o ae prm msg hasOPK kind uk tk d) (scrubSpk d tk)
    (fun x => KInv x.1.1 ∧ (∀ uk' av enc g, ((x.1.1.challenge.state : AliceState t Msg Bool) =
      .sent uk' av enc g ∨ (x.1.1.challenge.state : AliceState t Msg Bool) = .done uk' av enc g) →
        g = true) ∧ TInv o ae prm msg hasOPK kind valid (x, a, bd))
    (fun q x x' => KInv x'.1.1 ∧ (∀ uk' av enc g, ((x'.1.1.challenge.state : AliceState t Msg Bool)
        =
      .sent uk' av enc g ∨ (x'.1.1.challenge.state : AliceState t Msg Bool) = .done uk' av enc g) →
        g = true) ∧ (x.1.1.challengeDone = true →
          FrameT o ae prm msg hasOPK kind (x, a, bd) (x', updA o ae prm msg hasOPK kind q x x' a,
            bd || isTokRev prm q x.1.1)))
    (fun u x hx => ⟨hx.1, hx.2.1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) ?_ ?_ ?_ ?_ ?_ ?_ q x
    ⟨hK, hT, hA, hB, hcons⟩ y hy)
  · intro e r g w hx z hz hd
    refine ⟨kinv_chalNext e w z.1.1 hx.1, ?_, fun h => by rw [hd] at h; cases h⟩
    intro uk' av enc g' hA'
    rcases odhE_alice_mem o ae prm msg hasOPK kind valid good hAG ρ₀ uk tk d e.challenge.state w r
      g (fun uk'' h => ⟨(hx.2.2.1 uk'' h).1, (hx.2.2.1 uk'' h).2.1⟩) z hz with
      ⟨h1, -, -⟩ | ⟨uk'', av', enc', c, hst, h1, -⟩ | ⟨uk'', av', enc', g'', hst, h1, -, -⟩
    · rw [h1] at hA'; exact hx.2.1 uk' av enc g' hA'
    · rw [h1] at hA'
      simp only [chalNext] at hA'
      rcases hA' with h | h
      · injection h with e1 e2 e3 e4; exact e4.symm
      · cases h
    · rw [h1] at hA'
      simp only [chalNext] at hA'
      rcases hA' with h | h
      · cases h
      · injection h with e1 e2 e3 e4
        subst e4
        exact hx.2.1 uk'' av' enc' g'' (Or.inl hst)
  · intro e r g w hx hd
    have hu : updA o ae prm msg hasOPK kind (.inr (.stepChallenge w)) ((e, r), g) ((e, r), g) a =
        a := by
      simp only [updA]; rcases r.chalKeys <;> simp
    exact ⟨hx.1, hx.2.1, fun _ => ⟨rfl, rfl, rfl, rfl, by rw [hu]⟩⟩
  · intro e r g sid ts w hx hts hk z hz
    obtain ⟨-, hc, hh, -⟩ := odhE_bob_mem o ae prm msg hasOPK kind valid good hAG hDG hDR ρ₀ uk tk d
      hik hspk ts.state (fun tk' s' h' hst => hx.2.2.2.1 ts (List.mem_of_getElem? hts) tk' s' h'
          hst)
      w r g hx.2.2.2.2 z hz
    have hch : (tNext prm _ e sid ts w z.1.1).2.challenge = e.challenge := by
      unfold tNext; split <;> rfl
    have hcd : (tNext prm _ e sid ts w z.1.1).2.challengeDone = e.challengeDone := by
      unfold tNext; split <;> rfl
    exact ⟨kinv_tNext e sid ts w z.1.1 hx.1, fun uk' av enc g' h => hx.2.1 uk' av enc g'
      (by simpa only [hch] using h), fun _ => ⟨hcd, hch, hc, hh, rfl⟩⟩
  · intro e r g sid w hx _
    exact ⟨hx.1, hx.2.1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro e r g hx z hz
    obtain ⟨-, hg, -⟩ := odhE_init_mem o ae prm msg hasOPK kind good ρ₀ uk tk d r g z hz
    have hch : (openNext prm _ e z.1.1).2.challenge = e.challenge := rfl
    have hcd : (openNext prm _ e z.1.1).2.challengeDone = e.challengeDone := rfl
    exact ⟨kinv_openNext e z.1.1 hx.1, fun uk' av enc g' h => hx.2.1 uk' av enc g'
      (by simpa only [hch] using h), fun _ => ⟨hcd, hch, by rw [hg], by rw [hg], rfl⟩⟩
  · intro e r g sid hx
    have hch := revealNext_challenge o ae prm msg hasOPK kind e sid
    have hcd : (revealNext prm _ e sid).2.challengeDone = e.challengeDone := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    exact ⟨kinv_revealNext e sid hx.1, fun uk' av enc g' h => hx.2.1 uk' av enc g'
      (by simpa only [hch] using h), fun _ => ⟨hcd, hch, rfl, rfl, rfl⟩⟩

open Classical in
/-- The mask of the score on the environments after each stage: `sigBad`, a revealed partner, or
a win without a partner. -/
def mkE {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (eC eP : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) : Bool :=
  sigBad kind (scrubSpk d tk) eC ||
    (decide (AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
      eP.challenge.state eP.tSessions) ||
    simForge (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d)) (crOf eC) eC)

/-- The charged event: Alice is done, and a session of Bob with tag `true` is done with associated
data other than hers. -/
def NqE {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) : Prop :=
  ∃ uk' av enc g, (e.challenge.state : AliceState t Msg Bool) = .done uk' av enc g ∧
    ∃ ts ∈ e.tSessions, ∃ tk' s' h bv, (ts.state : BobState t Unit Bool) = .done tk' s' h bv true ∧
      bobAD bv ≠ aliceAD av

/-- The score of `odhRed₆` with the game's mark on its run. -/
def scoreR (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) {St : Type}
    (w : Run2 (OState o ae prm msg hasOPK kind uk tk d) St) (c : Bool) : Bool :=
  (if sigBad kind (scrubSpk d tk) w.sCh.1.1 then c
    else simOutcome (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
      ⟨crOf w.sCh.1.1, w.sCh.1.1, scrubSpk d tk, w.sPo.1.1, w.b, w.guess⟩ true c) &&
    !w.sPo.2.hit

open Classical in
/-- **The score on a token run.** The score of `odhRed₆` on a run of the token game mapped by
`interp ρ` is the coin under the mask and the guess otherwise, off the game's mark at the stage
boundary. -/
theorem score_tok (ρ : t.Key) {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv} {St : Type}
    (w : Run2 (TState o ae prm msg hasOPK kind uk tk d) St)
    (hK : KInv w.sCh.1.1.1)
    (hF : FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind w.sCh) w.sPo) (c : Bool) :
    scoreR o ae prm msg hasOPK kind uk tk d (Run2.map (interp o ae prm msg hasOPK kind ρ) w) c =
      ((if mkE o ae prm msg hasOPK kind w.sCh.1.1.1 w.sPo.1.1.1 then c else (w.guess == w.b)) &&
        !w.sCh.1.2.hit) := by
  have hh : w.sPo.1.2.hit = w.sCh.1.2.hit := hF.2.2.2.1
  simp only [scoreR, Run2.map, interp, simOutcome_true, sigBad_envI]
  have hr := revP_envI (H := odhH o ae prm msg hasOPK kind uk tk d) ρ w.sPo.2.1 w.sPo.1.1.1
  have hf := simForge_envI (H := odhH o ae prm msg hasOPK kind uk tk d) ρ w.sCh.2.1 w.sCh.1.1.1 hK
  have hr' : decide (AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk
      tk d)) (envI ρ w.sPo.2.1 w.sPo.1.1.1).challenge.state (envI ρ w.sPo.2.1
          w.sPo.1.1.1).tSessions)
      = decide (AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk
          d))
        w.sPo.1.1.1.challenge.state w.sPo.1.1.1.tSessions) := by
    by_cases h : AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk
      d)) w.sPo.1.1.1.challenge.state w.sPo.1.1.1.tSessions
    · simp [h, hr.2 h]
    · have h2 : ¬AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk
          tk d)) (envI ρ w.sPo.2.1 w.sPo.1.1.1).challenge.state
          (envI ρ w.sPo.2.1 w.sPo.1.1.1).tSessions := fun h' => h (hr.1 h')
      simp [h, h2]
  simp only [hr', hf, hh, mkE]
  by_cases hs : sigBad kind (scrubSpk d tk) w.sCh.1.1.1 = true
  · simp [hs]
  · simp [hs]

theorem sinv_s₀ (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) :
    SInv o ae prm msg hasOPK kind valid (s₀T o ae prm msg hasOPK kind uk tk d) :=
  ⟨minv_s₀ o ae prm msg hasOPK kind valid uk tk d huk, fun ts hts => by simp [s₀T, initE] at hts,
    fun _ _ _ _ h => by simp [s₀T, initE] at h⟩

/-- Every run of a world of the token game has `SInv` at both states, and the second stage keeps
the frame of the boundary. -/
theorem symG_mem (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    ∀ y ∈ support ((symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b),
      SInv o ae prm msg hasOPK kind valid y.1.2 ∧ SInv o ae prm msg hasOPK kind valid y.2.2 ∧
        FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind y.1.2) y.2.2 := by
  refine world_mem _ (SInv o ae prm msg hasOPK kind valid)
    (fun s s' => FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind s) s')
    (sinv_s₀ o ae prm msg hasOPK kind valid uk tk d huk)
    (fun ρ q s hs z hz => (sinv_frame_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀
      ρ uk tk d hik hspk hlr q s hs z hz).1) (fun s hs => hs) ?_ b
  intro ρ s hs oa z hz
  have := simulateQ_run_preserves_inv_of_query _
    (fun y => SInv o ae prm msg hasOPK kind valid y ∧
      FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind s) y)
    (fun q y hy z hz => by
      obtain ⟨h1, h2⟩ := sinv_frame_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk
        tk d hik hspk hlr q y hy.1 z hz
      have hd : y.1.1.1.challengeDone = true := hy.2.1
      obtain ⟨f1, f2, f3, f4, f5⟩ := h2 hd
      exact ⟨h1, f1.trans hy.2.1, f2.trans hy.2.2.1, f3.trans hy.2.2.2.1, f4.trans hy.2.2.2.2.1,
        f5.trans hy.2.2.2.2.2⟩) oa (bndT o ae prm msg hasOPK kind s) ⟨hs, rfl, rfl, rfl, rfl, rfl⟩ z
      hz
  exact this.2

/-- **The fallback path is masked** in the token world. -/
theorem fallback_sigBad_T (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) {uk : AliceLT t Msg} (tk : BobLT t) {d : t.Priv}
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (s : TState o ae prm msg hasOPK kind uk tk d) (hM : MInv o ae prm msg hasOPK kind valid s)
    (uk' : AliceLT t Msg) (av : AView t) (enc : Ans t (t.Bytes × t.CT)) (g : Bool)
    (hA : (s.1.1.1.challenge.state : AliceState t Msg Bool) = .sent uk' av enc g ∨
      (s.1.1.1.challenge.state : AliceState t Msg Bool) = .done uk' av enc g)
    (ha : s.2.1 = false) : sigBad kind (scrubSpk d tk) s.1.1.1 = true := by
  obtain ⟨huk, B, y, hy, hok, hG⟩ := hM.2.1 uk' av enc g hA ha
  obtain ⟨-, -, -, hsg, hky, -, -⟩ := SigBad.aliceTry_ok_facts o prm uk' B y.1 y.2 av hok
  have hview : aliceView (s.1.1.1.challenge.state : AliceState t Msg Bool) = some av := by
    rcases hA with hst | hst <;> rw [hst] <;> rfl
  simp only [sigBad, hview, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases hs : av.params.signed = (scrubSpk d tk).spk.1
  swap
  · left; exact decide_eq_false hs
  right
  have hel : aliceEligible o prm uk' B = false := by
    simp only [chalGuard, Bool.and_eq_false_iff] at hG
    rcases hG with hG | hG
    · exact hG
    · rw [hsg] at hs; simp [scrubSpk] at hs; simp [hs] at hG
  have hpub : ∀ pq, pq ∈ support o.pqKeys → B.kyber = pq.1 → False := by
    intro pq hpq hB
    have := Eligible.aliceStep_ok_iff_eligible_aux o prm valid shape good cipher
      h.aliceDrawValid h.agreeGood h.agreeErrorPublic h.deriveReturns uk' huk B pq
      (h.pqShape pq hpq) hB y hy
    rw [hok, hel] at this
    simp [Except.isOk, Except.toBool] at this
  rw [hky]
  cases kind
  · simp only [kyberPublished, decide_eq_false_iff_not]
    intro hmem
    obtain ⟨ts, hts, hts'⟩ := List.mem_filterMap.1 hmem
    rcases hb : bobPair (ts.state : BobState t Unit Bool) with _ | pq <;> rw [hb] at hts'
    · cases hts'
    · simp only [Option.map_some, Option.some.injEq] at hts'
      exact hpub pq (hM.2.2.1 ts hts pq hb) hts'.symm
  · simp only [kyberPublished, scrubSpk]
    rcases hlr' : tk.lr with _ | ⟨pq, σ⟩
    · rfl
    · simp only [Option.any_some, decide_eq_false_iff_not]
      exact fun hB => hpub pq (hlr pq σ hlr') hB.symm

theorem tokB_eq {st : BobState t Unit Bool} (h : tokB st = true) :
    ∃ tk s h' bv, st = .done tk s h' bv true := by
  rcases st with _ | _ | ⟨tk, s, h', bv, _ | _⟩ <;> simp [tokB] at h
  exact ⟨tk, s, h', bv, rfl⟩

/-- **The fallback mask.** On every run with a fallback key, the mask holds. -/
theorem symG_hmF (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (shape : PQ t → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (ρ₀ : t.Key)
    (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik)
    (hspk : valid tk.spk) (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    ∀ y ∈ support ((symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b), ∀ k,
      (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).kind y.1.2 = .fallback k →
        mkE o ae prm msg hasOPK kind y.1.2.1.1.1 y.2.2.1.1.1 = true := by
  intro y hy k hk
  obtain ⟨hC, -, -⟩ := symG_mem o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk
    hik hspk hlr A b y hy
  change kindA y.1.2.2.1 (y.1.2.1.1.1.challenge.state : AliceState t Msg Bool) = _ at hk
  rcases hst : (y.1.2.1.1.1.challenge.state : AliceState t Msg Bool) with _ | _ |
    ⟨uk', av, enc, g⟩ <;> rw [hst] at hk <;> simp only [kindA, reduceCtorEq] at hk
  rcases ha : y.1.2.2.1 <;> rw [ha] at hk <;> simp only [Bool.false_eq_true, ↓reduceIte,
    reduceCtorEq] at hk
  have := fallback_sigBad_T o ae prm msg hasOPK kind valid good shape cipher h tk hlr y.1.2 hC.1
    uk' av enc g (Or.inr hst) ha
  simp [mkE, this]

/-- **The revealed-partner mask.** On every run on the token branch with a reveal of the token and
without the charged event, the mask holds. -/
theorem symG_hmS (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ : t.Key)
    (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik)
    (hspk : valid tk.spk) (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    ∀ y ∈ support ((symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b),
      (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).kind y.1.2 = .sym → y.2.2.2.2 = true →
        ¬NqE o ae prm msg hasOPK kind y.2.2.1.1.1 →
          mkE o ae prm msg hasOPK kind y.1.2.1.1.1 y.2.2.1.1.1 = true := by
  classical
  intro y hy hk hb hnq
  obtain ⟨-, hP, hF⟩ := symG_mem o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk
    hik hspk hlr A b y hy
  change kindA y.1.2.2.1 (y.1.2.1.1.1.challenge.state : AliceState t Msg Bool) = _ at hk
  have hch : y.2.2.1.1.1.challenge = y.1.2.1.1.1.challenge := hF.2.1
  rcases hst : (y.1.2.1.1.1.challenge.state : AliceState t Msg Bool) with _ | _ |
    ⟨uk', av, enc, g⟩ <;> rw [hst] at hk <;> simp only [kindA, reduceCtorEq] at hk
  have hst' : (y.2.2.1.1.1.challenge.state : AliceState t Msg Bool) = .done uk' av enc g := by
    rw [hch]; exact hst
  have hg : g = true := hP.2.2 uk' av enc g (Or.inr hst')
  subst hg
  obtain ⟨ts, hts, hrv, htb, -⟩ := hP.1.2.2.2 hb
  obtain ⟨tk', s', h', bv, hts'⟩ := tokB_eq htb
  have had : bobAD bv = aliceAD av := by
    by_contra hne
    exact hnq ⟨uk', av, enc, true, hst', ts, hts, tk', s', h', bv, hts', hne⟩
  have hrev : AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
      y.2.2.1.1.1.challenge.state y.2.2.1.1.1.tSessions :=
    ⟨ts, hts, hrv, uk', av, enc, tk', s', h', bv, true, hst', hts', had.symm⟩
  simp [mkE, hrev]

/-- The run of `simRun` that a run of both stages of `odhRed₆` describes, with the final reduction
and game states. -/
def runOf (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) {St : Type}
    (w : Run2 (OState o ae prm msg hasOPK kind uk tk d) St) :
    (SimRun (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) × RedState t) × GODHState t :=
  ((⟨crOf w.sCh.1.1, w.sCh.1.1, scrubSpk d tk, w.sPo.1.1, w.b, w.guess⟩, w.sPo.1.2), w.sPo.2)

/-- Both stages of `odhRed₆` under the game `Jg`. -/
noncomputable abbrev runG (Jg : GameImpl t) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  run2 (compI (prm := prm) Jg (odhH o ae prm msg hasOPK kind uk tk d) (scrubSpk d tk))
    (((initE uk : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))),
      RedState.init), (⟨[], none, false⟩ : GODHState t))
    (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) (A.challenge uk none) A.post

/-- **The deferred root.** On every event of the run of `simRun`, drawing the root before both
stages and fixing it at the challenge is the ideal game. -/
theorem defer_root (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (E : (SimRun (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) × RedState t) × GODHState t →
      ProbComp Prop) :
    prEvent (($ᵗ t.Key) >>= fun ρ => runG o ae prm msg hasOPK kind
      (godhWith o good tk.spk (kfR ρ)) uk tk d A >>= fun w =>
        E (runOf o ae prm msg hasOPK kind uk tk d w)) =
      prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>= fun w =>
        E (runOf o ae prm msg hasOPK kind uk tk d w)) := by
  have hc : ∀ Jg : GameImpl t, (runG o ae prm msg hasOPK kind Jg uk tk d A >>= fun w =>
      E (runOf o ae prm msg hasOPK kind uk tk d w)) =
      (simulateQ (AEAD.withUnif Jg) ((simRun liftS (⟨A.State, A.challenge, A.post⟩ :
        AKE.UAKE.Adversary (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)))).run
          RedState.init)).run ⟨[], none, false⟩ >>= E := by
    intro Jg
    rw [simRun_comp (prm := prm) Jg (odhH o ae prm msg hasOPK kind uk tk d) uk (scrubSpk d tk) rfl]
    simp only [bind_map_left]
    rfl
  rw [hc, godhImpl_false]
  simp only [hc]
  have hk : keysDist t = ($ᵗ t.Key) >>= kfR := rfl
  rw [hk]
  refine (Forge.prEvent_congr_dist ?_).symm
  refine EvalDistEq.trans (EvalDistEq.bind (godh_defer o good tk.spk ($ᵗ t.Key) kfR _ _)
    fun _ => EvalDistEq.rfl) ?_
  rw [bind_assoc]

theorem nqE_envI (ρ : t.Key) (a : Bool) {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}
    (e : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))) :
    NqE o ae prm msg hasOPK kind (envI ρ a e) ↔ NqE o ae prm msg hasOPK kind e := by
  have hA : ∀ uk' av' enc g, (aI ρ a (e.challenge.state : AliceState t Msg Bool) =
      .done uk' av' enc g) → ∃ av, (e.challenge.state : AliceState t Msg Bool) = .done uk' av enc g
          ∧
        aliceAD av = aliceAD av' := by
    intro uk' av' enc g h
    rcases hst : (e.challenge.state : AliceState t Msg Bool) with _ | _ | ⟨u, av, en, gg⟩ <;>
      rw [hst] at h <;> simp only [aI, reduceCtorEq] at h
    injection h with e1 e2 e3 e4
    subst e1 e3 e4
    exact ⟨av, rfl, by rw [← e2]; cases a <;> rfl⟩
  have hB : ∀ st : BobState t Unit Bool, ∀ tk' s' h bv, bI ρ st = .done tk' s' h bv true →
      ∃ bv', st = .done tk' s' h bv' true ∧ bobAD bv' = bobAD bv := by
    intro st tk' s' h bv hs
    rcases st with _ | _ | ⟨t1, s1, h1, bv1, _ | _⟩ <;> simp only [bI, reduceCtorEq] at hs
    · injection hs with e1 e2 e3 e4 e5; cases e5
    · injection hs with e1 e2 e3 e4 e5
      subst e1 e2 e3
      exact ⟨bv1, rfl, by rw [← e4]; rfl⟩
  constructor
  · rintro ⟨uk', av', enc, g, hst, ts', hts', tk', s', h, bv, hts, hne⟩
    obtain ⟨av, hav, hadA⟩ := hA uk' av' enc g hst
    simp only [envI, List.mem_map] at hts'
    obtain ⟨ts, hts₀, rfl⟩ := hts'
    obtain ⟨bv', hbv, hadB⟩ := hB ts.state tk' s' h bv hts
    exact ⟨uk', av, enc, g, hav, ts, hts₀, tk', s', h, bv', hbv, by rw [hadA, hadB]; exact hne⟩
  · rintro ⟨uk', av, enc, g, hst, ts, hts, tk', s', h, bv, hbs, hne⟩
    refine ⟨uk', if a then { av with keys := setRoot ρ av.keys } else av, enc, g, ?_,
      tsI ρ ts, ?_, tk', s', h, { bv with keys := setRoot ρ bv.keys }, ?_, ?_⟩
    · show aI ρ a (e.challenge.state : AliceState t Msg Bool) = _
      rw [hst]; rfl
    · simp only [envI, List.mem_map]; exact ⟨ts, hts, rfl⟩
    · show bI ρ (ts.state : BobState t Unit Bool) = _
      rw [hbs]; rfl
    · cases a <;> exact hne

/-- Every token run has `SInv` at both states and keeps the frame of the boundary. -/
theorem tokrun_mem (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    ∀ w ∈ support (run2 (implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d)
        (s₀T o ae prm msg hasOPK kind uk tk d) (bndT o ae prm msg hasOPK kind)
        (fun s => (kindT o ae prm msg hasOPK kind s).key ρ) (A.challenge uk none) A.post),
      SInv o ae prm msg hasOPK kind valid w.sCh ∧ SInv o ae prm msg hasOPK kind valid w.sPo ∧
        FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind w.sCh) w.sPo := by
  refine run2_mem3 _ _ _ _ _ _ (SInv o ae prm msg hasOPK kind valid)
    (fun s s' => FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind s) s')
    (sinv_s₀ o ae prm msg hasOPK kind valid uk tk d huk)
    (fun q s hs z hz => (sinv_frame_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk
      tk d hik hspk hlr q s hs z hz).1) (fun s hs => hs) ?_
  intro s hs oa z hz
  have := simulateQ_run_preserves_inv_of_query _
    (fun y => SInv o ae prm msg hasOPK kind valid y ∧
      FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind s) y)
    (fun q y hy z hz => by
      obtain ⟨g1, g2⟩ := sinv_frame_step o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ
        uk tk d hik hspk hlr q y hy.1 z hz
      obtain ⟨f1, f2, f3, f4, f5⟩ := g2 hy.2.1
      exact ⟨g1, f1.trans hy.2.1, f2.trans hy.2.2.1, f3.trans hy.2.2.2.1,
        f4.trans hy.2.2.2.2.1, f5.trans hy.2.2.2.2.2⟩) oa (bndT o ae prm msg hasOPK kind s)
    ⟨hs, rfl, rfl, rfl, rfl, rfl⟩ z hz
  exact this.2

/-- **From token runs to the game.** An event of both stages of `odhRed₆` under the game with the
root `ρ` has the probability of an event of the token game that agrees with it on every token
run mapped by `interp ρ`. -/
theorem tok_conv (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (ρ₀ ρ : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (Kt : Run2 (TState o ae prm msg hasOPK kind uk tk d) A.State → ProbComp Prop)
    (Ko : Run2 (OState o ae prm msg hasOPK kind uk tk d) A.State → ProbComp Prop)
    (hK : ∀ w : Run2 (TState o ae prm msg hasOPK kind uk tk d) A.State,
      SInv o ae prm msg hasOPK kind valid w.sCh → SInv o ae prm msg hasOPK kind valid w.sPo →
      FrameT o ae prm msg hasOPK kind (bndT o ae prm msg hasOPK kind w.sCh) w.sPo →
        prEvent (Ko (Run2.map (interp o ae prm msg hasOPK kind ρ) w)) = prEvent (Kt w)) :
    prEvent (run2 (implT o ae prm msg hasOPK kind good ρ₀ ρ uk tk d)
        (s₀T o ae prm msg hasOPK kind uk tk d) (bndT o ae prm msg hasOPK kind)
        (fun s => (kindT o ae prm msg hasOPK kind s).key ρ) (A.challenge uk none) A.post >>= Kt) =
      prEvent (runG o ae prm msg hasOPK kind (godhWith o good tk.spk (kfR ρ)) uk tk d A >>= Ko) :=
          by
  have hrun := symG_run2 o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d huk hik
    hspk hlr A
  have h1 := Forge.prEvent_congr_dist (EvalDistEq.bind hrun (g := Ko) fun _ => EvalDistEq.rfl)
  rw [bind_map_left] at h1
  rw [← h1]
  refine (prEvent_bind_congr_of_support _ _ _ fun w hw => ?_).symm
  obtain ⟨g1, g2, g3⟩ := tokrun_mem o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk
    d huk hik hspk hlr A w hw
  exact hK w g1 g2 g3

section Ineq

variable (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
  (hDR : DeriveReturns o good) (ρ₀ : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
  (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
  (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
  (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))

include hEC hAG hDG hDR huk hik hspk hlr

/-- The score of the token game is the score of `odhRed₆` in the ideal game. -/
theorem tok_P :
    prEvent (($ᵗ Bool) >>= fun b => (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b >>=
      fun y => (fun c => (if mkE o ae prm msg hasOPK kind y.1.2.1.1.1 y.2.2.1.1.1 then c
        else (y.2.1 == b)) = true ∧ y.1.2.1.2.hit = false) <$> ($ᵗ Bool)) =
      prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>= fun w =>
        (fun c => scoreR o ae prm msg hasOPK kind uk tk d w c = true) <$> ($ᵗ Bool)) := by
  have e1 := world_run2' (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A)
    (fun b y => (fun c => (if mkE o ae prm msg hasOPK kind y.1.2.1.1.1 y.2.2.1.1.1 then c
      else (y.2.1 == b)) = true ∧ y.1.2.1.2.hit = false) <$> ($ᵗ Bool))
  refine e1.trans ((Experiments.pe_congr _ _ _ fun ρ => ?_).trans
    ((defer_root o ae prm msg hasOPK kind good uk tk d A (fun z => (fun c =>
      ((if sigBad kind (scrubSpk d tk) z.1.1.envCh then c
        else simOutcome (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d)) z.1.1 true c) &&
          !z.2.hit) = true) <$> ($ᵗ Bool))).trans rfl))
  refine tok_conv o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d huk hik hspk hlr
    A _ _ fun w hC hP hF => ?_
  refine prEvent_congr _ _ _ fun c => ?_
  have := score_tok o ae prm msg hasOPK kind ρ w hC.2.1 hF c
  change scoreR o ae prm msg hasOPK kind uk tk d (Run2.map (interp o ae prm msg hasOPK kind ρ) w) c
      =
    true ↔ _
  rw [this]
  simp

/-- The mass off the game's mark in the token game is that of the ideal game. -/
theorem tok_V :
    Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world false}[
        y.1.2.1.2.hit = false] =
      prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>= fun w =>
        pure (w.sPo.2.hit = false)) := by
  have hW : ∀ b, Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b}[
      y.1.2.1.2.hit = false] = Pr{let z ← ($ᵗ t.Key) >>=
        (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).chalRun}[z.2.1.2.hit = false] :=
    fun b => (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world_prefix b
      (fun z => z.2.1.2.hit = false)
  have hb : prEvent (($ᵗ Bool) >>= fun b => (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world
      b
      >>= fun y => pure (y.1.2.1.2.hit = false)) =
      Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world false}[
        y.1.2.1.2.hit = false] := by
    rw [SymbolicRoot.prEvent_uniformBool_bind]
    simp only [bind_pure_comp]
    rw [hW false, hW true, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [← hb, world_run2']
  refine (Experiments.pe_congr _ _ _ fun ρ => ?_).trans
    ((defer_root o ae prm msg hasOPK kind good uk tk d A (fun z => pure (z.2.hit = false))).trans
      rfl)
  refine tok_conv o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d huk hik hspk hlr
    A _ _ fun w hC hP hF => ?_
  have hh : w.sPo.1.2.hit = w.sCh.1.2.hit := hF.2.2.2.1
  simp only [runOf, Run2.map, interp, hh]

/-- The charged mass of the token game, summed over both worlds, is twice that of the ideal
game. -/
theorem tok_N :
    Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world false}[
        NqE o ae prm msg hasOPK kind y.2.2.1.1.1] +
      Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world true}[
        NqE o ae prm msg hasOPK kind y.2.2.1.1.1] =
      2 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>=
        fun w => pure (NqE o ae prm msg hasOPK kind w.sPo.1.1)) := by
  have hb : prEvent (($ᵗ Bool) >>= fun b => (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world
      b
      >>= fun y => pure (NqE o ae prm msg hasOPK kind y.2.2.1.1.1)) =
      2⁻¹ * (Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world false}[
        NqE o ae prm msg hasOPK kind y.2.2.1.1.1] +
      Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world true}[
        NqE o ae prm msg hasOPK kind y.2.2.1.1.1]) := by
    rw [SymbolicRoot.prEvent_uniformBool_bind]
    simp only [bind_pure_comp]
  have h2 : ∀ x : ℝ≥0∞, x = 2 * (2⁻¹ * x) := fun x => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [h2 (_ + _), ← hb, world_run2']
  congr 1
  refine (Experiments.pe_congr _ _ _ fun ρ => ?_).trans
    ((defer_root o ae prm msg hasOPK kind good uk tk d A
      (fun z => pure (NqE o ae prm msg hasOPK kind z.1.1.envPo))).trans rfl)
  refine tok_conv o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ ρ uk tk d huk hik hspk hlr
    A _ _ fun w hC hP hF => ?_
  simp only [runOf, Run2.map, interp]
  rw [propext (nqE_envI o ae prm msg hasOPK kind ρ w.sPo.2.1 w.sPo.1.1.1)]

omit hEC hAG hDG hDR in
/-- **The terminal for fixed long-term inputs.** In the ideal game, four times the score is within
twice the charged mass of twice the mass off the game's mark. -/
theorem tok_ineq (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good) :
    4 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>= fun w =>
        (fun c => scoreR o ae prm msg hasOPK kind uk tk d w c = true) <$> ($ᵗ Bool)) ≤
      2 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>=
        fun w => pure (w.sPo.2.hit = false)) +
      2 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>=
        fun w => pure (NqE o ae prm msg hasOPK kind w.sPo.1.1)) ∧
    2 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>=
        fun w => pure (w.sPo.2.hit = false)) ≤
      4 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>= fun w
          =>
        (fun c => scoreR o ae prm msg hasOPK kind uk tk d w c = true) <$> ($ᵗ Bool)) +
      2 * prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>=
        fun w => pure (NqE o ae prm msg hasOPK kind w.sPo.1.1)) := by
  obtain ⟨ρ₀, -⟩ := support_nonempty ($ᵗ t.Key : ProbComp t.Key)
  have hEC := h.ecValid
  have hAG := h.agreeGood
  have hDR := h.deriveReturns
  have key := SymbolicRoot.SymGame.symroot_weighted_marginal
    (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A)
    (symG_good o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk hik hspk hlr A)
    (fun s => s.1.2.hit = false) (fun y => mkE o ae prm msg hasOPK kind y.1.2.1.1.1 y.2.2.1.1.1)
    (fun y => NqE o ae prm msg hasOPK kind y.2.2.1.1.1)
    (fun b => symG_hmF o ae prm msg hasOPK kind valid good hEC hAG hDG hDR shape cipher h ρ₀ uk tk d
      huk hik hspk hlr A b)
    (fun b => symG_hmS o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk hik hspk
      hlr A b)
  have eP := tok_P o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk hik hspk hlr A
  have eV := tok_V o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk hik hspk hlr A
  have eN := tok_N o ae prm msg hasOPK kind valid good hEC hAG hDG hDR ρ₀ uk tk d huk hik hspk hlr A
  have hNb : ∀ b, Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b}[
      y.1.2.1.2.hit = false ∧ ((symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).kind y.1.2 = .sym ∧
        y.2.2.2.2 = true ∧ NqE o ae prm msg hasOPK kind y.2.2.1.1.1)] ≤
      Pr{let y ← (symG o ae prm msg hasOPK kind good ρ₀ uk tk d A).world b}[
        NqE o ae prm msg hasOPK kind y.2.2.1.1.1] :=
    fun b => prEvent_mono _ _ _ fun y h => h.2.2.2
  have hN := add_le_add (hNb false) (hNb true)
  rw [eN] at hN
  obtain ⟨k1, k2⟩ := key
  rw [eP, eV] at k1 k2
  exact ⟨k1.trans (add_le_add le_rfl hN), k2.trans (add_le_add le_rfl hN)⟩

end Ineq

end Token

section AE6

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- Keys with the chain key replaced by `k`. -/
def keysC (k : t.Key) (ks : Keys t) : Keys t := { ks with chain := k }

/-- The map of Alice's states of `aeRed₆` to `odhRed₆`: the tag is `true`; on the challenge path
her view carries her identity private half in the base key and the game key `k` as the chain
key. -/
def aA6 (k : t.Key) : AliceState t Msg Bool → AliceState t Msg Bool
  | .start uk => .start uk
  | .sent uk av enc g =>
      .sent uk (if g then ⟨(scrubBase uk.ik.2 av).params, keysC k av.keys, av.ct⟩ else av) enc true
  | .done uk av enc g =>
      .done uk (if g then ⟨(scrubBase uk.ik.2 av).params, keysC k av.keys, av.ct⟩ else av) enc true

/-- The map of Bob's states of `aeRed₆` to `odhRed₆`: the signed prekey's private half is `d`, and
a session with tag `true` holds the game key `k` as the chain key. -/
def bA6 (k : t.Key) (d : t.Priv) : BobState t Unit Bool → BobState t Unit Bool
  | .dead => .dead
  | .awaiting tk s h => .awaiting (scrubSpk d tk) s h
  | .done tk s h bv g =>
      .done (scrubSpk d tk) s h (scrubVS d (if g then ⟨bv.params, keysC k bv.keys⟩ else bv)) g

/-- The reduction state of `odhRed₆` for a reduction state of `aeRed₆`. -/
def redA6 (k : t.Key) (r : RedState t) : RedState t :=
  { RedState.init with chalKeys := r.chalKeys.map (keysC k) }

theorem bobOut_bA6 (k : t.Key) (d : t.Priv) (st : BobState t Unit Bool) :
    bobOut (bA6 k d st) = bobOut st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, g⟩
  · rfl
  · rfl
  · cases g <;> rfl

theorem ae6_bobKeys_run (k dk : t.Key) (uk : AliceLT t Msg) (tk tk' : BobLT t) (s : BobSession t)
    (w : Wire t) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k)
      (((aeHooks o ae prm msg hasOPK kind .dh true dk uk tk).bobKeys tk' s () w).run r)).run L =
      pure (match loggedBob o prm false ⟨none, []⟩ tk' s w with
        | some (bv, km) => ((some (match r.chalKeys with
            | some ks => if r.chalKm = some km then ({ bv with keys := ks }, true) else (bv, false)
            | none => (bv, false)), r), L)
        | none => ((none, r), L)) := by
  unfold loggedBob
  simp only [Invariants.loggedOps_false, aeHooks]
  rcases hb : bobTry o prm tk' s w with e | _ | bv
  · simp
  · simp
  · rcases hc : bobCore o bv.params with e | ⟨ks, km⟩
    · simp [hc]
    · rcases hk : r.chalKeys with _ | ks'
      · simp [StateT.run_bind, hk, hc]
      · by_cases hm : r.chalKm = some km <;> simp [StateT.run_bind, hk, hm, hc]


/-- The keys of the challenge with the chain key `k` fixed. -/
def kfC (k : t.Key) : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let p ← $ᵗ t.Key
  pure ⟨r, k, 0, p⟩

/-- The game of `odhRed₆` with the challenge's chain key fixed to `k`. -/
abbrev Wo6 (b : EC t) (k : t.Key) := AEAD.withUnif (godhWith o good b (kfC k))


theorem init_ae6 (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (g : GODHState t) :
    (simulateQ (Wo6 o good tk.spk k)
      (((recipient prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).init
        (scrubSpk d tk)).run (redA6 k r))).run g =
      (fun z => ((mapI (bA6 k d) z.1.1, redA6 k z.1.2), g)) <$>
        (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .dh true dk uk
          tk)).init tk).run r)).run L := by
  have hσ : (scrubSpk d tk).spkSig = tk.spkSig := rfl
  simp only [recipient, hσ]
  rcases tk.spkSig with e | σ
  · simp [mapI, bA6]
  · simp only [odhHooks, aeHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run',
      liftM_ae_run, bind_map_left, map_bind, bind_assoc]
    refine bind_congr (m := ProbComp) fun s? => ?_
    rcases s? with _ | sess
    · simp [mapI, bA6]
    · simp [mapI, bA6, bundleOf, scrubSpk, StateT.run_modify, redA6]

/-- Bob's step of `odhRed₆` with the eager game is his step in `aeRed₆`, mapped, when his session
holds his long-term input, a drawn Kyber pair and a valid one-time key, the game's challenge is
the challenge key material of `aeRed₆`, and the challenge keys are stored with it. -/
theorem bob_ae6 (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (st : BobState t Unit Bool)
    (hst : ∀ tk' s h, st = .awaiting tk' s h →
      tk' = tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k)
    (w : UMsg t C) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool)
    (g : GODHState t) (hc1 : g.chal = r.chalKm)
    (hc2 : ∀ km, r.chalKm = some km → ∃ ks, r.chalKeys = some ks) :
    (simulateQ (Wo6 o good tk.spk k)
      (((recipient prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).step (bA6 k d st)
        w).run (redA6 k r))).run g =
      (fun z => ((mapR (bA6 k d) z.1.1, redA6 k z.1.2), ghostOf o prm st w g)) <$>
        (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .dh true dk uk
          tk)).step st w).run r)).run L := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, bA6, mapR, ghostOf]; done)
  obtain ⟨rfl, hpq, hopk⟩ := hst _ _ _ rfl
  cases h
  simp only [recipient, bA6, StateT.run_bind, simulateQ_bind]
  rw [odh_bobKeys_run₂ o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk' d hik hspk sess hpq
    hopk wi ⟨none, []⟩ (godhWith o good tk'.spk (kfC k)) (fun _ => rfl) (redA6 k r) g (fun km h =>
        by
      obtain ⟨ks, hks⟩ := hc2 km (hc1 ▸ h); exact ⟨keysC k ks, by simp [redA6, hks]⟩),
    ae6_bobKeys_run o ae prm msg hasOPK kind k dk uk tk' tk' sess wi r L]
  simp only [pure_bind, ghostOf]
  rcases hlb : loggedBob o prm false ⟨none, []⟩ tk' sess wi with _ | ⟨bv, km⟩
  · simp [mapR]
  · by_cases hm : r.chalKm = some km
    · obtain ⟨ks, hks⟩ := hc2 km hm
      have hg : g.chal = some km := hc1.trans hm
      simp only [odhBobOut, hg, ↓reduceIte, redA6, hks, Option.map_some, hm, pure_bind]
      have had1 : bobAD (⟨scrubPS d bv.params, keysC k ks⟩ : BView t) = bobAD bv := rfl
      have had2 : bobAD (⟨bv.params, ks⟩ : BView t) = bobAD bv := rfl
      have hch : (keysC k ks).chain = k := rfl
      have hpq' : (keysC k ks).pqr = ks.pqr := rfl
      simp only [odhHooks, aeHooks, had1, had2, hch, hpq', Bool.not_true, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
        aeDecQ_run, pure_bind]
      rcases hd : ae.decrypt k (bobAD bv) c with _ | m
      · simp [hd, mapR, hks]
      · simp [hd, liftM_ae_run, liftM_odh_run', StateT.run_bind, mapR, bA6, scrubVS, hks, keysC]
    · have hg : ¬ g.chal = some km := by rw [hc1]; exact hm
      simp only [odhBobOut, hg, ↓reduceIte, pure_bind]
      have hae : (match r.chalKeys with
          | some ks => if r.chalKm = some km then (({ bv with keys := ks } : BView t), true)
            else (bv, false)
          | none => (bv, false)) = (bv, false) := by
        rcases r.chalKeys with _ | ks <;> simp [hm]
      rw [hae]
      have had1 : bobAD (scrubVS d bv) = bobAD bv := rfl
      simp only [odhHooks, aeHooks, had1, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      have hk : (scrubVS d bv).keys = bv.keys := rfl
      rw [hk]
      rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
      · simp [hd, mapR, redA6]
      · simp [hd, liftM_ae_run, liftM_odh_run', StateT.run_bind, mapR, bA6, redA6]


/-- The challenge keys of `aeRed₆`: fresh root and post-quantum ratchet keys and the placeholder
`dk` as the chain key. -/
def hk6 (dk : t.Key) : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let x ← $ᵗ t.Key
  pure ⟨r, dk, 0, x⟩

theorem kfC_eq (k dk : t.Key) : kfC k = keysC k <$> hk6 dk := by
  simp [kfC, hk6, keysC, map_bind]


theorem ae6_alice_run (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (uk' : AliceLT t Msg)
    (B : Bundle t) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k)
      (((aeHooks o ae prm msg hasOPK kind .dh true dk uk tk).alice uk' B).run r)).run L =
      o.aliceDraw B.kyber >>= fun z => (match aliceAccept o prm uk' B z.1 z.2 with
        | some (av, rec) => if chalGuard o prm uk' B tk.spk.1 = true then
            (fun ks => ((some ({ av with keys := ks }, z.2, true),
              { r with chalKm := some rec.km, chalKeys := some ks }), L)) <$> hk6 dk
          else pure ((some (av, z.2, false), r), L)
        | none => pure ((none, r), L)) := by
  simp only [aeHooks]
  by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
  · have hG' : (aliceEligible o prm uk' B && decide (B.signed = tk.spk.1)) = true := hG
    simp only [hG', ↓reduceIte, StateT.run_bind, simulateQ_bind, liftM_ae_run, bind_map_left]
    refine bind_congr fun z => ?_
    obtain ⟨key, enc⟩ := z
    simp only
    rcases ha : aliceTry o prm uk' B key enc with e | av
    · have : aliceAccept o prm uk' B key enc = none := by unfold aliceAccept; rw [ha]
      simp [this]
    rcases hc : (aliceCore o av.params enc).1 with e | ⟨kk, cc, km⟩
    · have : aliceAccept o prm uk' B key enc = none := by
        unfold aliceAccept; rw [ha]
        rcases enc with e' | ⟨ss, ct⟩
        · rfl
        · simp [hc]
      simp [this, hc]
    · rcases enc with e' | ⟨ss, ct⟩
      · exact absurd hc (Invariants.aliceCore_error_enc o _ _ _)
      have : aliceAccept o prm uk' B key (.ok (ss, ct)) =
          some (av, ⟨av.params.kyber, ct, ss, aliceAD av, km⟩) := by
        unfold aliceAccept; rw [ha]; simp [hc]
      simp [this, hG, hk6, hc, StateT.run_bind, StateT.run_modify, liftM_ae_run, map_bind]
  · have hG' : (aliceEligible o prm uk' B && decide (B.signed = tk.spk.1)) = false :=
      Bool.eq_false_iff.mpr hG
    simp only [hG', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
      liftM_ae_run, bind_map_left]
    refine bind_congr fun z => ?_
    have hm := Invariants.aliceAccept_map_fst o prm uk' B z.1 z.2
    rcases ha : aliceTry o prm uk' B z.1 z.2 with e | av <;>
      rcases hb : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av', rec⟩ <;>
      rw [ha, hb] at hm <;> simp [Except.toOption] at hm
    · simp [hG]
    · subst hm
      simp [hG]


/-- Alice's step of `odhRed₆` with the eager game is her step in `aeRed₆`, mapped. -/
theorem alice_ae6 (hAG : AgreeGood o valid good) (k dk : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (st : AliceState t Msg Bool) (w : UMsg t C) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (g : GODHState t)
    (hst : ∀ uk', st = .start uk' →
      valid uk'.ik ∧ r.chalKm = none ∧ r.chalKeys = none ∧ g.chal = none) :
    (simulateQ (Wo6 o good tk.spk k)
      (((initiator prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).step (aA6 k st)
        w).run (redA6 k r))).run g =ᵈ
      (fun z => ((mapR (aA6 k) z.1.1, redA6 k z.1.2), ghostA r z.1.2 g)) <$>
        (simulateQ (ctxJ ae k) (((initiator prm (aeHooks o ae prm msg hasOPK kind .dh true dk uk
          tk)).step st w).run r)).run L := by
  rcases st with uk' | ⟨uk', av, enc, g'⟩ | ⟨uk', av, enc, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (first
    | (simp [initiator, aA6, mapR, ghostA_same]; done)
    | (simp [initiator, aA6, mapR, ghostA_same]; exact EvalDistEq.rfl))
  · obtain ⟨hik, hkm, hks, hgc⟩ := hst uk' rfl
    simp only [initiator, aA6, StateT.run_bind, simulateQ_bind]
    rw [odh_alice_eager o ae prm msg hasOPK kind valid good hAG uk tk d (kfC k) uk' hik B (redA6 k
        r) g
      hgc,
      ae6_alice_run o ae prm msg hasOPK kind k dk uk tk uk' B r L]
    simp only [map_bind, bind_assoc]
    refine EvalDistEq.bind_right _ fun z => ?_
    rcases hacc : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp [mapR, ghostA_same]
    by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
    · simp only [hG, ↓reduceIte, kfC_eq k dk, bind_map_left, map_bind]
      refine EvalDistEq.bind_right _ fun ks => ?_
      have hk1 : (keysC k ks).chain = k := rfl
      have had : aliceAD ({ scrubBase uk'.ik.2 av with keys := keysC k ks } : AView t) =
          aliceAD av := rfl
      have hw : wireOf prm B ({ scrubBase uk'.ik.2 av with keys := keysC k ks } : AView t) =
          wireOf prm B av := rfl
      simp only [odhHooks, aeHooks, hk1, had, hw, Bool.true_and, ↓reduceIte,
        StateT.run_bind, simulateQ_bind, liftM_odh_run', aeEncQ_run, bind_map_left, map_bind,
        pure_bind, simulateQ_pure, StateT.run_pure]
      have hw' : wireOf prm B ({ av with keys := ks } : AView t) = wireOf prm B av := rfl
      have had' : aliceAD ({ av with keys := ks } : AView t) = aliceAD av := rfl
      simp only [hw', had']
      refine EvalDistEq.bind_right _ fun cc => ?_
      simp [mapR, aA6, redA6, ghostA, hkm, hks, keysC, scrubBase]
    · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure_bind]
      simp only [odhHooks, aeHooks, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, simulateQ_bind, liftM_odh_run', liftM_ae_run, bind_map_left, map_bind,
        pure_bind, simulateQ_pure, StateT.run_pure]
      refine EvalDistEq.bind_right _ fun cc => ?_
      simp [mapR, aA6, redA6, ghostA_same]
  · simp only [initiator, aA6]
    cases g'
    · simp only [Bool.false_eq_true, ↓reduceIte, odhHooks, aeHooks, Bool.not_false,
        Bool.true_and, Bool.false_and]
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd, mapR, ghostA_same]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aA6, ghostA_same]
    · have hk2 : (keysC k av.keys).pqr = av.keys.pqr := rfl
      have had : aliceAD (⟨(scrubBase uk'.ik.2 av).params, keysC k av.keys, av.ct⟩ : AView t) =
          aliceAD av := rfl
      simp only [↓reduceIte, odhHooks, aeHooks, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        hk2, had]
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd, mapR, ghostA_same]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aA6, ghostA_same]


/-- The hooks of `aeRed₆`. -/
abbrev aeH6 (dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) :=
  aeHooks o ae prm msg hasOPK kind .dh true dk uk tk

/-- The handler of `aeRed₆` under the INT-CTXT game for the key `k`. -/
noncomputable abbrev compA6 (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) :=
  compI (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH6 o ae prm msg hasOPK kind dk uk tk) tk

/-- The handler of `odhRed₆` under the game whose challenge has the chain key `k`. -/
noncomputable abbrev compOC (k : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :=
  compI (prm := prm) (godhWith o good tk.spk (kfC k))
    (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)) (scrubSpk d tk)


/-- The joint world: `aeRed₆` with the game state of `odhRed₆` as a ghost. -/
noncomputable abbrev jaImpl6 (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) :=
  ghostImpl (compA6 o ae prm msg hasOPK kind k dk uk tk)
    (upd o prm (H := aeH6 o ae prm msg hasOPK kind dk uk tk))

/-- The map of a state of the joint world to the state of `odhRed₆`. -/
def πA6 (k : t.Key) (d : t.Priv) {dk : t.Key} {uk : AliceLT t Msg} {tk : BobLT t}
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t) :
    (AKE.UAKE.Env (uakeSim prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))) ×
      RedState t) × GODHState t :=
  ((envMap (aA6 k) (bA6 k d) x.1.1.1, redA6 k x.1.1.2), x.2)

/-- The invariant of the joint world for the projection to `odhRed₆`. -/
def JAInv6 (tk : BobLT t) {dk : t.Key} {uk : AliceLT t Msg}
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t) : Prop :=
  (∀ uk', (x.1.1.1.challenge.state : AliceState t Msg Bool) = .start uk' →
      valid uk'.ik ∧ x.1.1.2.chalKm = none ∧ x.1.1.2.chalKeys = none) ∧
  (∀ ts ∈ x.1.1.1.tSessions, ∀ tk' s h,
      (ts.state : BobState t Unit Bool) = .awaiting tk' s h →
      tk' = tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k) ∧
  x.2.chal = x.1.1.2.chalKm ∧
  (∀ km, x.1.1.2.chalKm = some km → ∃ ks, x.1.1.2.chalKeys = some ks)

theorem jaImpl6_run (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t) :
    Prod.map id (πA6 o ae prm msg hasOPK kind k d) <$>
        ((jaImpl6 o ae prm msg hasOPK kind k dk uk tk) q).run x =
      Prod.map id (fun post => πA6 o ae prm msg hasOPK kind k d
        (post, upd o prm (H := aeH6 o ae prm msg hasOPK kind dk uk tk) q x.1 post x.2)) <$>
        ((compA6 o ae prm msg hasOPK kind k dk uk tk) q).run x.1 := by
  simp only [jaImpl6, ghostImpl, StateT.run_mk, Functor.map_map]
  rfl

/-- **Every step** of the joint world, mapped to `odhRed₆`, has the distribution of the step of
`odhRed₆` under the eager game, from a state with `JAInv6`. -/
theorem ja6_step (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t)
    (hx : JAInv6 o ae prm msg hasOPK kind valid tk x) :
    Prod.map id (πA6 o ae prm msg hasOPK kind k d) <$>
        ((jaImpl6 o ae prm msg hasOPK kind k dk uk tk) q).run x =ᵈ
      ((compOC o ae prm msg hasOPK kind good k uk tk d) q).run
        (πA6 o ae prm msg hasOPK kind k d x) := by
  rw [jaImpl6_run]
  rcases x with ⟨⟨⟨e, r⟩, L⟩, g⟩
  obtain ⟨hA, hB, hc1, hc2⟩ := hx
  rcases q with u | op
  · rw [compI_inl_run, compI_inl_run, Functor.map_map]
    rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [compI_inr_run, πA6, compI_inr_run, opImpl_openT_run, opImpl_openT_run]
    refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
      rw [init_ae6 o ae prm msg hasOPK kind good k dk uk tk d r L g]; exact EvalDistEq.rfl)
      fun z _ => ?_
    have h := openNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
      (aA6 k) (bA6 k d) e z.1.1
    refine ⟨congrArg Prod.fst h, ?_⟩
    have h2 := congrArg Prod.snd h
    simp only [Prod.map, id] at h2
    simp only [πA6, upd, h2]
  · rw [compI_inr_run, πA6, compI_inr_run, opImpl_stepT_run, opImpl_stepT_run,
      envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp [upd, h]
      exact EvalDistEq.rfl
    rcases hk : ts.key with _ | kk
    · have hk' : (tsMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
          (bA6 k d) ts).key = none := hk
      simp only [Option.map_some, hk', hk]
      refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
        erw [bob_ae6 o ae prm msg hasOPK kind valid good hAG hDG hDR k dk uk tk d hik hspk ts.state
          (fun tk' s' h' hst => hB ts (List.mem_of_getElem? h) tk' s' h' hst) w r L g hc1 hc2]
        exact EvalDistEq.rfl) fun z _ => ?_
      have h1 := tNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
        (aA6 k) (bA6 k d) (bobOut_bA6 k d) e sid ts w z.1.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [πA6, upd, h2, h, hk, ↓reduceIte]
    · have hk' : (tsMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
          (bA6 k d) ts).key = some kk := hk
      simp only [Option.map_some, hk', hk]
      simp [upd, h, hk]
      exact EvalDistEq.rfl
  · rw [compI_inr_run, πA6, compI_inr_run, opImpl_revealT_run, opImpl_revealT_run,
      ← revealNext_envMap (aA6 k) (bA6 k d)]
    simp [upd]
    exact EvalDistEq.rfl
  · rw [compI_inr_run, πA6, compI_inr_run, opImpl_stepChallenge_run,
      opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _
        (alice_ae6 o ae prm msg hasOPK kind valid good hAG k dk uk tk d e.challenge.state w r L g
          (fun uk' h => ⟨(hA uk' h).1, (hA uk' h).2.1, (hA uk' h).2.2, hc1.trans (hA uk' h).2.1⟩))
        fun z _ => ?_
      have h1 := chalNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
        (aA6 k) (bA6 k d) e w z.1.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [πA6, upd, h2, hd, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [↓reduceIte, upd, hd]
      exact EvalDistEq.rfl


theorem ae6_init_mem (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (z)
    (hz : z ∈ support ((simulateQ (ctxJ ae k) (((recipient prm (aeH6 o ae prm msg hasOPK kind dk uk
      tk)).init tk).run r)).run L)) :
    z.1.2.chalKm = r.chalKm ∧ z.1.2.chalKeys = r.chalKeys ∧ z.2 = L ∧
      ((z.1.1.state : BobState t Unit Bool) = .dead ∨ ∃ sess,
        (z.1.1.state : BobState t Unit Bool) = .awaiting tk sess () ∧
          some sess ∈ support (openDraw o hasOPK kind tk)) := by
  simp only [recipient, aeH6, aeHooks] at hz
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · simp only [StateT.run_bind, simulateQ_bind, liftM_ae_run, bind_map_left] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    obtain ⟨s?, hs?, hy⟩ := support_bind_exists hy
    rcases s? with _ | sess
    · simp at hy; subst hy; simp at hz; subst hz; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · simp [StateT.run_modify, StateT.run_bind] at hy; subst hy
      simp at hz; subst hz
      exact ⟨rfl, rfl, rfl, Or.inr ⟨sess, rfl, hs?⟩⟩

theorem ae6_bob_mem (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (st : BobState t Unit Bool)
    (w : UMsg t C) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (z)
    (hz : z ∈ support ((simulateQ (ctxJ ae k) (((recipient prm (aeH6 o ae prm msg hasOPK kind dk uk
      tk)).step st w).run r)).run L)) :
    z.1.2 = r ∧ z.2.1 = L.1 ∧ (L.2 = true → z.2.2 = true) ∧ (z.1.1 = .reject ∨ ∃ tk' sess h bv g c',
      st = .awaiting tk' sess h ∧ z.1.1 = .acceptAndSend (.done tk' sess h bv g) c' true ∧
      (g = true → z.2.2 = true ∨ ∃ c, (bobAD bv, c) ∈ L.1)) := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient] at hz; subst hz; exact ⟨rfl, rfl, id, Or.inl rfl⟩)
  cases h
  simp only [recipient, StateT.run_bind, simulateQ_bind, aeH6,
    ae6_bobKeys_run o ae prm msg hasOPK kind k dk uk tk tk' sess wi r L, pure_bind] at hz
  rcases hlb : loggedBob o prm false ⟨none, []⟩ tk' sess wi with _ | ⟨bv, km⟩ <;>
    simp only [hlb] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, id, Or.inl rfl⟩
  · generalize hres : (match r.chalKeys with
        | some ks => if r.chalKm = some km then (({ bv with keys := ks } : BView t), true)
          else (bv, false)
        | none => (bv, false)) = res at hz
    obtain ⟨bv', g⟩ := res
    cases g
    · simp only [aeHooks, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        Bool.false_and] at hz
      rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m
      · simp [hd] at hz; subst hz; exact ⟨rfl, rfl, id, Or.inl rfl⟩
      · simp [hd, StateT.run_bind, liftM_ae_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact ⟨rfl, rfl, id, Or.inr ⟨_, _, _, _, _, _, rfl, rfl, fun h => by cases h⟩⟩
    · simp only [aeHooks, Bool.true_and, ↓reduceIte, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, StateT.run_bind, simulateQ_bind, aeDecQ_run, pure_bind] at hz
      rcases hd : ae.decrypt k (bobAD bv') c with _ | m
      · simp [hd] at hz; subst hz; exact ⟨rfl, rfl, fun h => by simp [h], Or.inl rfl⟩
      · simp [hd, StateT.run_bind, liftM_ae_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        refine ⟨rfl, rfl, fun h => by simp [h], Or.inr ⟨_, _, _, _, _, _, rfl, rfl, fun _ => ?_⟩⟩
        by_cases hin : (bobAD bv', c) ∈ L.1
        · exact Or.inr ⟨c, hin⟩
        · exact Or.inl (by simp [hin])

theorem ae6_alice_mem (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (st : AliceState t Msg Bool) (w : UMsg t C) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (z)
    (hz : z ∈ support ((simulateQ (ctxJ ae k) (((initiator prm (aeH6 o ae prm msg hasOPK kind dk uk
      tk)).step st w).run r)).run L)) :
    z.2.2 = L.2 ∧
    ((z.1.1 = .reject ∧ z.1.2 = r ∧ z.2.1 = L.1) ∨
      (∃ uk' av enc g c, st = .start uk' ∧ z.1.1 = .acceptAndSend (.sent uk' av enc g) c false ∧
        (z.1.2 = r ∨ ∃ km ks, z.1.2 = { r with chalKm := some km, chalKeys := some ks }) ∧
        (g = false → z.2.1 = L.1 ∧ ∃ B y, w = .bundle B ∧ y ∈ support (o.aliceDraw B.kyber) ∧
          aliceTry o prm uk' B y.1 y.2 = .ok av ∧ chalGuard o prm uk' B tk.spk.1 = false) ∧
        (g = true → ∃ c', z.2.1 = L.1 ++ [(aliceAD av, c')])) ∨
      (∃ uk' av enc g, st = .sent uk' av enc g ∧ z.1.1 = .complete (.done uk' av enc g) ∧
        z.1.2 = r ∧ z.2.1 = L.1)) := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator] at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
  · simp only [initiator, StateT.run_bind, simulateQ_bind, aeH6,
      ae6_alice_run o ae prm msg hasOPK kind k dk uk tk uk' B r L, bind_assoc] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rcases hacc : aliceAccept o prm uk' B y.1 y.2 with _ | ⟨av, rec⟩ <;> simp only [hacc] at hz
    · simp at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
      · simp only [hG, ↓reduceIte, bind_map_left] at hz
        obtain ⟨ks, -, hz⟩ := support_bind_exists hz
        simp [aeHooks, StateT.run_bind, aeEncQ_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact ⟨rfl, Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, Or.inr ⟨_, _, rfl⟩,
          fun h => by simp at h, fun _ => ⟨c', rfl⟩⟩)⟩
      · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure_bind] at hz
        simp [aeHooks, StateT.run_bind, liftM_ae_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        have hm := Invariants.aliceAccept_map_fst o prm uk' B y.1 y.2
        rw [hacc] at hm
        have hok : aliceTry o prm uk' B y.1 y.2 = .ok av := by
          rcases ha : aliceTry o prm uk' B y.1 y.2 with e | av'
          · rw [ha] at hm; simp [Except.toOption] at hm
          · rw [ha] at hm; simp [Except.toOption] at hm; rw [hm]
        exact ⟨rfl, Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, Or.inl rfl,
          fun _ => ⟨rfl, B, y, rfl, hy, hok, by simpa using hG⟩, fun h => by simp at h⟩)⟩
  · simp only [initiator, aeH6, aeHooks, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at hz
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp [hd] at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases hm : m = uk'.msg <;> simp [hd, hm] at hz <;> subst hz
      · exact ⟨rfl, Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)⟩
      · exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩


/-- **The invariant of the joint world** is kept by every step. -/
theorem jainv6_step (hEC : EcKeysValid o valid) (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t)
    (hx : JAInv6 o ae prm msg hasOPK kind valid tk x) (z)
    (hz : z ∈ support (((jaImpl6 o ae prm msg hasOPK kind k dk uk tk) q).run x)) :
    JAInv6 o ae prm msg hasOPK kind valid tk z.2 := by
  obtain ⟨pre, g⟩ := x
  simp only [jaImpl6, ghostImpl, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine comp_rel (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH6 o ae prm msg hasOPK kind dk uk tk) tk
    (fun y => JAInv6 o ae prm msg hasOPK kind valid tk (y, g))
    (fun q y y' => JAInv6 o ae prm msg hasOPK kind valid tk
      (y', upd o prm (H := aeH6 o ae prm msg hasOPK kind dk uk tk) q y y' g))
    (fun u y hy => hy) ?_ ?_ ?_ ?_ ?_ ?_ q pre hx w hw
  · intro e r L w' hy z hz hd
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    obtain ⟨-, hcase⟩ := ae6_alice_mem o ae prm msg hasOPK kind k dk uk tk _ w' r L z hz
    have hch : ∀ res, (chalNext prm (aeH6 o ae prm msg hasOPK kind dk uk tk) e w' res).2.tSessions =
        e.tSessions := by intro res; cases res <;> rfl
    simp only [upd, hd, Bool.false_eq_true, ↓reduceIte]
    rcases hcase with ⟨h1, h2, -⟩ | ⟨uk', av, enc, g', c, hst, h1, h2, -⟩ |
      ⟨uk', av, enc, g', hst, h1, h2, -⟩
    · rw [h1, h2, ghostA_same]
      exact ⟨hA, hB, hc1, hc2⟩
    · rw [h1]
      refine ⟨fun uk'' h => by simp [chalNext] at h, fun ts hts => hB ts (by rw [← hch]; exact hts),
        ?_, ?_⟩
      · rcases h2 with h2 | ⟨km, ks, h2⟩
        · rw [h2, ghostA_same]; exact hc1
        · have hr : r.chalKm = none := (hA uk' hst).2.1
          rw [h2]; simp [ghostA, hr]
      · rcases h2 with h2 | ⟨km, ks, h2⟩
        · rw [h2]; exact hc2
        · rw [h2]; simp
    · rw [h1, h2, ghostA_same]
      exact ⟨fun uk'' h => by simp [chalNext] at h, fun ts hts => hB ts (by rw [← hch]; exact hts),
        hc1, hc2⟩
  · intro e r L w' hy hd
    simp only [upd, hd, ↓reduceIte]
    exact hy
  · intro e r L sid ts w' hy hts hk z hz
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    obtain ⟨h1, -, -, hres⟩ := ae6_bob_mem o ae prm msg hasOPK kind k dk uk tk _ w' r L z hz
    simp only [upd, hts, hk, ↓reduceIte]
    have hc : (tNext prm (aeH6 o ae prm msg hasOPK kind dk uk tk) e sid ts w' z.1.1).2.challenge =
        e.challenge := by cases z.1.1 <;> rfl
    refine ⟨fun uk' h => by rw [hc] at h; rw [h1]; exact hA uk' h, ?_, by
      show (ghostOf o prm ts.state w' g).chal = z.1.2.chalKm
      rw [h1]; exact (ghostOf_chal o prm _ _ g).trans hc1,
      by rw [h1]; exact hc2⟩
    intro ts' hts' tk' s' h' hst
    rcases hres with h2 | ⟨tk'', sess, hh, bv, gg, c, -, h2, -⟩
    · rw [h2] at hts'; exact hB ts' hts' tk' s' h' hst
    · rw [h2] at hts'
      simp only [tNext] at hts'
      rcases List.mem_or_eq_of_mem_set hts' with h3 | h3
      · exact hB ts' h3 tk' s' h' hst
      · subst h3; cases hst
  · intro e r L sid w' hy hnone
    simp only [upd]
    rcases h : e.tSessions[sid]? with _ | ts
    · simpa [h] using hy
    · have := hnone ts h
      simpa [h, this] using hy
  · intro e r L hy z hz
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    obtain ⟨h1, h2, -, hst⟩ := ae6_init_mem o ae prm msg hasOPK kind k dk uk tk r L z hz
    simp only [upd]
    refine ⟨fun uk' h => by rw [h1, h2]; exact hA uk' h, ?_, by rw [h1]; exact hc1,
      fun km h => by rw [h1] at h; rw [h2]; exact hc2 km h⟩
    intro ts hts tk' s' h hst'
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact hB ts hts tk' s' h hst'
    · rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> erw [hst] at hst'
      · cases hst'
      · cases hst'
        refine ⟨rfl, ?_, fun k hk => hEC k (Coupling.openDraw_opk o hasOPK kind tk _ hsupp k hk)⟩
        rcases SigBad.openDraw_pair o hasOPK kind tk _ hsupp _ rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · intro e r L sid hy
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    simp only [upd]
    have hc : (revealNext prm (aeH6 o ae prm msg hasOPK kind dk uk tk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    refine ⟨fun uk' h => hA uk' (by simpa only [hc] using h), ?_, hc1, hc2⟩
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact hB
    · rcases hk : ts.key with _ | kk <;> simp only [hk]
      · exact hB
      · intro ts' hts' tk' s' h hst
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact hB ts' h1 tk' s' h hst
        · subst h1
          exact hB ts (List.mem_of_getElem? hts) tk' s' h hst


/-- The flag invariant of `aeRed₆`: without Alice's view the log is empty; every logged pair has
the associated data of Alice's view on the challenge path; and a session of Bob done with tag
`true` set the flag or decrypted a logged pair with its associated data. -/
def FInv6 {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (x : AState prm H) : Prop :=
  (∀ uk', (x.1.1.challenge.state : AliceState t Msg Bool) = .start uk' → x.2.1 = []) ∧
  (∀ p ∈ x.2.1, ∃ uk av enc, ((x.1.1.challenge.state : AliceState t Msg Bool) = .sent uk av enc
      true ∨
    (x.1.1.challenge.state : AliceState t Msg Bool) = .done uk av enc true) ∧ p.1 = aliceAD av) ∧
  (∀ ts ∈ x.1.1.tSessions, ∀ tk s h bv,
    (ts.state : BobState t Unit Bool) = .done tk s h bv true →
      x.2.2 = true ∨ ∃ c, (bobAD bv, c) ∈ x.2.1)

theorem finv6_step (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk))
    (hx : FInv6 prm x) (z)
    (hz : z ∈ support (((compA6 o ae prm msg hasOPK kind k dk uk tk) q).run x)) :
    FInv6 prm z.2 := by
  refine comp_rel (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH6 o ae prm msg hasOPK kind dk uk tk) tk
    (FInv6 prm) (fun _ _ y => FInv6 prm y) (fun _ _ h => h) ?_ (fun _ _ _ _ h _ => h) ?_
    (fun _ _ _ _ _ h _ => h) ?_ ?_ q x hx z hz
  · intro e r L w hy z hz _
    obtain ⟨f0, f1, f2⟩ := hy
    obtain ⟨hfl, hcase⟩ := ae6_alice_mem o ae prm msg hasOPK kind k dk uk tk _ w r L z hz
    have hch : ∀ res, (chalNext prm (aeH6 o ae prm msg hasOPK kind dk uk tk) e w res).2.tSessions =
        e.tSessions := by intro res; cases res <;> rfl
    rcases hcase with ⟨h1, -, h3⟩ | ⟨uk', av, enc, g, c, hst, h1, -, hgf, hgt⟩ |
      ⟨uk', av, enc, g, hst, h1, -, h3⟩
    · rw [h1]
      refine ⟨fun uk' h => by rw [h3]; exact f0 uk' h, fun p hp => by rw [h3] at hp; exact f1 p hp,
        fun ts hts tk' s' h' bv hb => ?_⟩
      rcases f2 ts hts tk' s' h' bv hb with h | ⟨c, hc⟩
      · exact Or.inl (by rw [hfl]; exact h)
      · exact Or.inr ⟨c, by rw [h3]; exact hc⟩
    · rw [h1]
      have hL0 : L.1 = [] := f0 uk' hst
      refine ⟨fun uk'' h => by simp [chalNext] at h, fun p hp => ?_,
        fun ts hts tk' s' h' bv hb => ?_⟩
      · cases g
        · rw [(hgf rfl).1, hL0] at hp; cases hp
        · obtain ⟨c', hc'⟩ := hgt rfl
          rw [hc', hL0] at hp
          simp only [List.nil_append, List.mem_singleton] at hp
          subst hp
          exact ⟨uk', av, enc, Or.inl rfl, rfl⟩
      · have hts2 : ts ∈ e.tSessions := by rw [← hch]; exact hts
        show z.2.2 = true ∨ ∃ c, (bobAD bv, c) ∈ z.2.1
        rcases f2 ts hts2 tk' s' h' bv hb with h | ⟨c', hc'⟩
        · exact Or.inl (by rw [hfl]; exact h)
        · rw [hL0] at hc'; cases hc'
    · rw [h1]
      refine ⟨fun uk'' h => by simp [chalNext] at h, fun p hp => ?_,
        fun ts hts tk' s' h' bv hb => ?_⟩
      · rw [h3] at hp
        obtain ⟨u, a, en, hA, hp⟩ := f1 p hp
        rcases hA with hA | hA
        · rw [hst] at hA
          injection hA with e1 e2 e3 e4
          subst e1 e2 e3 e4
          exact ⟨uk', av, enc, Or.inr rfl, hp⟩
        · rw [hst] at hA; cases hA
      · have hts2 : ts ∈ e.tSessions := by rw [← hch]; exact hts
        show z.2.2 = true ∨ ∃ c, (bobAD bv, c) ∈ z.2.1
        rcases f2 ts hts2 tk' s' h' bv hb with h | ⟨c', hc'⟩
        · exact Or.inl (by rw [hfl]; exact h)
        · exact Or.inr ⟨c', by rw [h3]; exact hc'⟩
  · intro e r L sid ts w hy hts hk z hz
    obtain ⟨f0, f1, f2⟩ := hy
    obtain ⟨-, h2, hfl, hres⟩ := ae6_bob_mem o ae prm msg hasOPK kind k dk uk tk _ w r L z hz
    have hc : (tNext prm (aeH6 o ae prm msg hasOPK kind dk uk tk) e sid ts w z.1.1).2.challenge =
        e.challenge := by cases z.1.1 <;> rfl
    refine ⟨fun uk' h => by rw [h2]; exact f0 uk' (by simpa only [hc] using h),
      fun p hp => by rw [h2] at hp; simpa only [hc] using f1 p hp, ?_⟩
    intro ts' hts' tk' s' h' bv hb
    rcases hres with h3 | ⟨tk'', sess, hh, bv', gg, c', -, h3, hg⟩
    · rw [h3] at hts'
      rcases f2 ts' hts' tk' s' h' bv hb with h | ⟨c, hc'⟩
      · exact Or.inl (hfl h)
      · exact Or.inr ⟨c, by rw [h2]; exact hc'⟩
    · rw [h3] at hts'
      simp only [tNext] at hts'
      rcases List.mem_or_eq_of_mem_set hts' with h4 | h4
      · rcases f2 ts' h4 tk' s' h' bv hb with h | ⟨c, hc'⟩
        · exact Or.inl (hfl h)
        · exact Or.inr ⟨c, by rw [h2]; exact hc'⟩
      · subst h4
        injection hb with e1 e2 e3 e4 e5
        subst e4 e5
        rcases hg rfl with h | ⟨c, hc'⟩
        · exact Or.inl h
        · exact Or.inr ⟨c, by rw [h2]; exact hc'⟩
  · intro e r L hy z hz
    obtain ⟨f0, f1, f2⟩ := hy
    obtain ⟨-, -, h3, hst⟩ := ae6_init_mem o ae prm msg hasOPK kind k dk uk tk r L z hz
    refine ⟨fun uk' h => by rw [h3]; exact f0 uk' h, fun p hp => by rw [h3] at hp; exact f1 p hp,
      fun ts hts tk' s' h bv hb => ?_⟩
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · rw [h3]; exact f2 ts hts tk' s' h bv hb
    · rcases hst with hst | ⟨sess, hst, -⟩ <;> erw [hst] at hb <;> cases hb
  · intro e r L sid hy
    obtain ⟨f0, f1, f2⟩ := hy
    have hc : (revealNext prm (aeH6 o ae prm msg hasOPK kind dk uk tk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    refine ⟨fun uk' h => f0 uk' (by simpa only [hc] using h),
      fun p hp => by simpa only [hc] using f1 p hp, fun ts hts tk' s' h bv hb => ?_⟩
    simp only [revealNext] at hts
    rcases hts' : e.tSessions[sid]? with _ | ts₁ <;> simp only [hts'] at hts
    · exact f2 ts hts tk' s' h bv hb
    · rcases hk : ts₁.key with _ | kk <;> simp only [hk] at hts
      · exact f2 ts hts tk' s' h bv hb
      · rcases List.mem_or_eq_of_mem_set hts with h1 | rfl
        · exact f2 ts h1 tk' s' h bv hb
        · exact f2 ts₁ (List.mem_of_getElem? hts') tk' s' h bv hb

/-- **The charged event sets the flag.** On a state of `aeRed₆` with the flag invariant, the charged
event of `odhRed₆`'s view of the state implies the INT-CTXT flag. -/
theorem nq_flag (k : t.Key) (d : t.Priv) {dk : t.Key} {uk : AliceLT t Msg} {tk : BobLT t}
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk)) (hF : FInv6 prm x)
    (h : NqE o ae prm msg hasOPK kind (uk := uk) (tk := tk) (d := d)
      (envMap (aA6 k) (bA6 k d) x.1.1)) : x.2.2 = true := by
  obtain ⟨uk', av', enc, g, hA, ts', hts', tk', s', h', bv', hB, hne⟩ := h
  erw [envMap_challenge_state] at hA
  rcases hst : (x.1.1.challenge.state : AliceState t Msg Bool) with _ | _ | ⟨u, av, en, gA⟩ <;>
    rw [hst] at hA <;> simp only [aA6, reduceCtorEq] at hA
  injection hA with e1 e2 e3 e4
  have hadA : aliceAD av' = aliceAD av := by rw [← e2]; cases gA <;> rfl
  simp only [envMap, List.mem_map] at hts'
  obtain ⟨ts, hts, rfl⟩ := hts'
  have hB' : bA6 k d (ts.state : BobState t Unit Bool) = .done tk' s' h' bv' true := hB
  rcases hsb : (ts.state : BobState t Unit Bool) with _ | _ | ⟨t1, s1, h1, bv, gB⟩ <;>
    rw [hsb] at hB' <;> simp only [bA6, reduceCtorEq] at hB'
  injection hB' with f1 f2 f3 f4 f5
  subst f5
  have hadB : bobAD bv' = bobAD bv := by rw [← f4]; rfl
  rcases hF.2.2 ts hts t1 s1 h1 bv hsb with hfl | ⟨c, hc⟩
  · exact hfl
  · exfalso
    obtain ⟨u2, a2, en2, hA2, hp⟩ := hF.2.1 _ hc
    rw [hst] at hA2
    rcases hA2 with hA2 | hA2
    · cases hA2
    · injection hA2 with g1 g2 g3 g4
      subst g2
      exact hne (by rw [hadB, hadA]; exact hp)

/-- Both stages of `aeRed₆` under the INT-CTXT game for the key `k`. -/
noncomputable abbrev runA6 (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  run2 (compA6 o ae prm msg hasOPK kind k dk uk tk)
    (((initE uk : AKE.UAKE.Env (uakeSim prm (aeH6 o ae prm msg hasOPK kind dk uk tk))),
      RedState.init), (([], false) : List ((t.Pub × t.Pub × t.PK) × C) × Bool))
    (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) (A.challenge uk none) A.post

theorem keyOf_A6 (k : t.Key) (d : t.Priv) {dk : t.Key} {uk : AliceLT t Msg} {tk : BobLT t}
    (e : AKE.UAKE.Env (uakeSim prm (aeH6 o ae prm msg hasOPK kind dk uk tk))) :
    keyOf (envMap (H₂ := odhH o ae prm msg hasOPK kind uk tk d) (aA6 k) (bA6 k d) e) = keyOf e := by
  simp only [keyOf]
  erw [envMap_challenge_state]
  rcases (e.challenge.state : AliceState t Msg Bool) with _ | _ | ⟨_, av, _, g⟩ <;> try rfl
  cases g <;> rfl

theorem jaImpl6_fst (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t) :
    Prod.map id Prod.fst <$> ((jaImpl6 o ae prm msg hasOPK kind k dk uk tk) q).run x =
      ((compA6 o ae prm msg hasOPK kind k dk uk tk) q).run x.1 := by
  simp only [jaImpl6, ghostImpl, StateT.run_mk, Functor.map_map]
  exact (id_map _)

/-- **The charged mass is at most the INT-CTXT flag**, for fixed long-term inputs and keys: in the
game whose challenge has the chain key `k`, the charged event of `odhRed₆` has at most the
probability of the flag of `aeRed₆` for the game key `k`. -/
theorem nq_le_flag (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (k dk : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let w ← runG o ae prm msg hasOPK kind (godhWith o good tk.spk (kfC k)) uk tk d A}[
        NqE o ae prm msg hasOPK kind w.sPo.1.1] ≤
      Pr{let w ← runA6 o ae prm msg hasOPK kind k dk uk tk A}[w.sPo.2.2 = true] := by
  let x₀ : AState prm (aeH6 o ae prm msg hasOPK kind dk uk tk) × GODHState t :=
    (((initE uk, RedState.init), ([], false)), ⟨[], none, false⟩)
  have hJ : JAInv6 o ae prm msg hasOPK kind valid tk x₀ :=
    ⟨fun uk' h' => by simp only [x₀, initE] at h'; cases h'; exact ⟨huk, rfl, rfl⟩,
      fun ts hts => by simp [x₀, initE] at hts, rfl, fun km h' => by simp [x₀, RedState.init] at h'⟩
  have hO := run2_dist (jaImpl6 o ae prm msg hasOPK kind k dk uk tk)
    (compOC o ae prm msg hasOPK kind good k uk tk d) (JAInv6 o ae prm msg hasOPK kind valid tk)
    (πA6 o ae prm msg hasOPK kind k d)
    (fun q y hy z hz => jainv6_step o ae prm msg hasOPK kind valid hEC k dk uk tk hlr q y hy z hz)
    (fun q y hy => ja6_step o ae prm msg hasOPK kind valid good hAG hDG hDR k dk uk tk d hik hspk q
      y hy)
    (fun x => (((doneE x.1.1.1, x.1.1.2), x.1.2), x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun x => keyOf x.1.1.1) (fun x => keyOf x.1.1) (fun _ hy => ⟨hy, rfl⟩)
    (fun x => keyOf_A6 o ae prm msg hasOPK kind k d x.1.1.1) (A.challenge uk none) A.post x₀ hJ
  have hA := run2_dist (jaImpl6 o ae prm msg hasOPK kind k dk uk tk)
    (compA6 o ae prm msg hasOPK kind k dk uk tk) (fun _ => True) Prod.fst
    (fun _ _ _ _ _ => trivial)
    (fun q y _ => by rw [jaImpl6_fst])
    (fun x => (((doneE x.1.1.1, x.1.1.2), x.1.2), x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun x => keyOf x.1.1.1) (fun x => keyOf x.1.1) (fun _ _ => ⟨trivial, rfl⟩) (fun _ => rfl)
    (A.challenge uk none) A.post x₀ trivial
  have hinv := run2_mem_inv (jaImpl6 o ae prm msg hasOPK kind k dk uk tk) (fun x => FInv6 prm x.1)
    (fun q y hy z hz => by
      have hz' : (z.1, z.2.1) ∈ support (((compA6 o ae prm msg hasOPK kind k dk uk tk) q).run y.1)
          := by
        rw [← jaImpl6_fst, support_map]; exact ⟨z, hz, rfl⟩
      have := finv6_step o ae prm msg hasOPK kind k dk uk tk q y.1 hy (z.1, z.2.1) hz'
      exact this)
    (fun x => (((doneE x.1.1.1, x.1.1.2), x.1.2), x.2)) (fun _ h => h) (fun x => keyOf x.1.1.1)
    (A.challenge uk none) A.post x₀
    ⟨fun _ _ => rfl, fun p hp => by simp [x₀] at hp, fun ts hts => by simp [x₀, initE] at hts⟩
  have e1 : πA6 o ae prm msg hasOPK kind k d x₀ =
      (((initE uk : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))),
        RedState.init), (⟨[], none, false⟩ : GODHState t)) := rfl
  rw [e1] at hO
  rw [← EvalDistEq.prEvent_eq hO, ← EvalDistEq.prEvent_eq hA, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun w hw hq => ?_
  exact nq_flag o ae prm msg hasOPK kind k d w.sPo.1 (hinv w hw).2 hq

/-- `aeRed₆` under the INT-CTXT game for the key `k`. -/
theorem aeRed₆_run (k : t.Key) (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (simulateQ (ctxJ ae k) (aeRed₆ o ae prm msg hasOPK kind .dh A).run).run ([], false) = (do
      let dk ← ($ᵗ t.Key : ProbComp t.Key)
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let spk ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind ikB
      let w ← runA6 o ae prm msg hasOPK kind k dk (ukOf msg ikA ikB) ⟨ikB, spk, σ, lr⟩ A
      pure ((), w.sPo.2)) := by
  unfold aeRed₆
  simp only [simulateQ_bind, StateT.run_bind]
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List ((t.Pub × t.Pub × t.PK) × C) × Bool),
      (simulateQ (ctxJ ae k) (liftM x : OracleComp (AESpec t Msg C) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left]
  refine bind_congr fun dk => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun spk => bind_congr fun σ => bind_congr fun lr => ?_
  rw [simRun_comp (prm := prm) (AEAD.ctxtDecImpl ae k) (aeHooks o ae prm msg hasOPK kind .dh true dk
    ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σ, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σ, lr⟩ rfl]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure]
  rfl

/-- **The deferred chain key.** On every event of the run of `simRun`, the ideal game is the game
whose challenge has a chain key drawn before both stages. -/
theorem defer_chain (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (E : (SimRun (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) × RedState t) × GODHState t →
      ProbComp Prop) :
    prEvent (runG o ae prm msg hasOPK kind (godhImpl o good tk.spk false) uk tk d A >>= fun w =>
        E (runOf o ae prm msg hasOPK kind uk tk d w)) =
      prEvent (($ᵗ t.Key) >>= fun k => runG o ae prm msg hasOPK kind
        (godhWith o good tk.spk (kfC k)) uk tk d A >>= fun w =>
          E (runOf o ae prm msg hasOPK kind uk tk d w)) := by
  have hc : ∀ Jg : GameImpl t, (runG o ae prm msg hasOPK kind Jg uk tk d A >>= fun w =>
      E (runOf o ae prm msg hasOPK kind uk tk d w)) =
      (simulateQ (AEAD.withUnif Jg) ((simRun liftS (⟨A.State, A.challenge, A.post⟩ :
        AKE.UAKE.Adversary (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)))).run
          RedState.init)).run ⟨[], none, false⟩ >>= E := by
    intro Jg
    rw [simRun_comp (prm := prm) Jg (odhH o ae prm msg hasOPK kind uk tk d) uk (scrubSpk d tk) rfl]
    simp only [bind_map_left]
    rfl
  rw [hc, godhImpl_false]
  simp only [hc]
  have hk : keysDist t =ᵈ (($ᵗ t.Key : ProbComp t.Key) >>= kfC) := by
    simp only [keysDist, kfC]
    exact EvalDistEq.bind_bind_swap _ _ _
  refine Forge.prEvent_congr_dist ?_
  refine EvalDistEq.trans (EvalDistEq.bind (godh_congr o good tk.spk _ _ hk _ _)
    fun _ => EvalDistEq.rfl) ?_
  refine EvalDistEq.trans (EvalDistEq.bind (godh_defer o good tk.spk ($ᵗ t.Key) kfC _ _)
    fun _ => EvalDistEq.rfl) ?_
  rw [bind_assoc]

/-- **The charged mass of the ideal game is at most the INT-CTXT win of `aeRed₆`.** -/
theorem nq_le_ctxt (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    prEvent (do
      let b ← o.ecKeys
      let dummy ← o.ecKeys
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC b.1)
      let lr ← lastResortDraw o kind ikB
      let w ← runG o ae prm msg hasOPK kind (godhImpl o good b false) (ukOf msg ikA ikB)
        ⟨ikB, b, σ, lr⟩ dummy.2 A
      pure (NqE o ae prm msg hasOPK kind w.sPo.1.1)) ≤
      Pr{let x ← AEAD.INT_CTXT_D_Game ae (aeRed₆ o ae prm msg hasOPK kind .dh A)}[x = true] := by
  unfold AEAD.INT_CTXT_D_Game
  simp only [map_bind, map_pure]
  simp only [aeRed₆_run, bind_assoc, pure_bind]
  refine (prEvent_bind_mono_of_support _ _ (fun b => o.ecKeys >>= fun _ => o.ecKeys >>= fun ikA =>
      o.ecKeys >>= fun ikB => o.sign ikB.2 (o.encodeEC b.1) >>= fun σ =>
      lastResortDraw o kind ikB >>= fun lr => ($ᵗ t.Key : ProbComp t.Key) >>= fun k =>
      ($ᵗ t.Key : ProbComp t.Key) >>= fun dk =>
      runA6 o ae prm msg hasOPK kind k dk (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ A >>= fun w =>
      pure (w.sPo.2.2 = true)) fun b hb =>
    prEvent_bind_mono_of_support _ _ _ fun dummy _ =>
    prEvent_bind_mono_of_support _ _ _ fun ikA hA =>
    prEvent_bind_mono_of_support _ _ _ fun ikB hB =>
    prEvent_bind_mono_of_support _ _ _ fun σ _ =>
    prEvent_bind_mono_of_support _ _ _ fun lr hlr => ?_) |>.trans (le_of_eq ?_)
  · have hlr' := (SigBad.lastResortDraw_mem o kind ikB lr hlr).1
    have hd := defer_chain o ae prm msg hasOPK kind good (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2
        A
      (fun z => pure (NqE o ae prm msg hasOPK kind z.1.1.envPo))
    simp only [runOf] at hd
    rw [hd]
    refine prEvent_bind_mono_of_support _ _ _ fun k _ => ?_
    rw [← Experiments.pe_const ($ᵗ t.Key : ProbComp t.Key)]
    refine prEvent_bind_mono_of_support _ _ _ fun dk _ => ?_
    have := nq_le_flag o ae prm msg hasOPK kind valid good h.ecValid h.agreeGood hDG
        h.deriveReturns k
      dk (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 (h.ecValid _ hA) (h.ecValid _ hB) (h.ecValid _
          hb)
      (fun pq σ' hl => hlr' pq σ' hl) A
    simpa only [bind_pure_comp] using this
  · let T : EC t → EC t → EC t → Ans t t.Sig → Option (PQ t × Ans t t.Sig) → t.Key → t.Key →
        ProbComp Prop := fun ikA ikB b σ lr k dk =>
      runA6 o ae prm msg hasOPK kind k dk (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ A >>= fun w =>
        pure (w.sPo.2.2 = true)
    let U : ProbComp (EC t) := o.ecKeys
    let K : ProbComp t.Key := $ᵗ t.Key
    change prEvent (U >>= fun b => U >>= fun _ => U >>= fun ikA => U >>= fun ikB =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        K >>= fun k => K >>= fun dk => T ikA ikB b σ lr k dk) =
      prEvent (K >>= fun k => K >>= fun dk => U >>= fun ikA => U >>= fun ikB => U >>= fun b =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        T ikA ikB b σ lr k dk)
    open Experiments in
    calc prEvent (U >>= fun b => U >>= fun _ => U >>= fun ikA => U >>= fun ikB =>
          o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
          K >>= fun k => K >>= fun dk => T ikA ikB b σ lr k dk)
        = prEvent (U >>= fun b => U >>= fun ikA => U >>= fun ikB =>
          o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
          K >>= fun k => K >>= fun dk => T ikA ikB b σ lr k dk) :=
          pe_congr _ _ _ fun b => pe_const _ _
      _ = prEvent (U >>= fun b => K >>= fun k => K >>= fun dk => U >>= fun ikA => U >>= fun ikB =>
          o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
          T ikA ikB b σ lr k dk) := by
          refine pe_congr _ _ _ fun b => ?_
          rw [pe_congr _ _ _ fun ikA => pe_congr _ _ _ fun ikB => pe_congr _ _ _ fun σ =>
            prEvent_bind_bind_swap _ _ _]
          rw [pe_congr _ _ _ fun ikA => pe_congr _ _ _ fun ikB => prEvent_bind_bind_swap _ _ _]
          rw [pe_congr _ _ _ fun ikA => prEvent_bind_bind_swap _ _ _]
          rw [prEvent_bind_bind_swap]
          refine pe_congr _ _ _ fun k => ?_
          rw [pe_congr _ _ _ fun ikA => pe_congr _ _ _ fun ikB => pe_congr _ _ _ fun σ =>
            prEvent_bind_bind_swap _ _ _]
          rw [pe_congr _ _ _ fun ikA => pe_congr _ _ _ fun ikB => prEvent_bind_bind_swap _ _ _]
          rw [pe_congr _ _ _ fun ikA => prEvent_bind_bind_swap _ _ _]
          rw [prEvent_bind_bind_swap]
      _ = prEvent (K >>= fun k => K >>= fun dk => U >>= fun b => U >>= fun ikA => U >>= fun ikB =>
          o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
          T ikA ikB b σ lr k dk) := by
          rw [prEvent_bind_bind_swap]
          refine pe_congr _ _ _ fun k => ?_
          rw [prEvent_bind_bind_swap]
      _ = prEvent (K >>= fun k => K >>= fun dk => U >>= fun ikA => U >>= fun ikB => U >>= fun b =>
          o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
          T ikA ikB b σ lr k dk) := by
          refine pe_congr _ _ _ fun k => pe_congr _ _ _ fun dk => ?_
          rw [prEvent_bind_bind_swap]
          refine pe_congr _ _ _ fun ikA => ?_
          rw [prEvent_bind_bind_swap]

end AE6

end

end DH.Terminal

end Protocols.Models.PQXDHGen.UAKE
