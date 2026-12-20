/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Erasure

/-!
# The good experiment, the forgery and the indistinguishability experiments

The good and the indistinguishability experiments run the same logged run and coin and differ
only by `forgeCoin` in `simOutcome`, which matters only when Alice accepted with no partner that
accepted no later (`simForge`) and no coin event of the notion holds. So the distance of their
winning probabilities is at most the probability of that event (`split_core`,
`simOutcome_forge_eq`).

That event is an event of the challenge stage once the coin events of the run are replaced by
those of the challenge stage: in the key-distinguishing stage the list of key material only
grows and Alice's record is kept (`preHit_lstep`), and the sessions grow while the challenge is
kept (`predicted_grows`), so `preHit` and `collCh` at the end of the challenge stage give
`preHit` and `coll` at the end of the run. The challenge-stage marginal of the logged run is the
run of `simChallenge` (`marginal_logged`, `prefix_le`), which is the forgery experiment.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Split

open EnvMap OpSteps Proj Invariants Flatten Experiments Erasure

/-- Two experiments that differ only on `forge` when `bad` fails. -/
theorem split_core {X : Type} (L : ProbComp X) (bad : X → Bool) (Out : X → Bool → Bool → Bool)
    (forge : X → Prop) (hOut : ∀ x c, ¬forge x → Out x false c = Out x true c) :
    |(Pr{let x ← L; let c ← $ᵗ Bool}[(if bad x then c else Out x false c) = true]).toReal - 1 / 2|
      ≤ (Pr{let x ← L}[bad x = false ∧ forge x]).toReal +
        |(Pr{let x ← L; let c ← $ᵗ Bool}[(if bad x then c else Out x true c) = true]).toReal -
          1 / 2| := by
  have key := abs_toReal_sub_le_of_agree (L >>= fun x => (fun c => (x, c)) <$> ($ᵗ Bool))
    (fun y => (if bad y.1 then y.2 else Out y.1 false y.2) = true)
    (fun y => (if bad y.1 then y.2 else Out y.1 true y.2) = true)
    (fun y => bad y.1 = false ∧ forge y.1) (fun y hy => by
      by_cases hb : bad y.1 = true
      · simp [hb]
      · have hf : ¬forge y.1 := fun h => hy ⟨by simpa using hb, h⟩
        simp [hb, hOut y.1 y.2 hf])
  rw [pe_pair, pe_pair, pe_pair] at key
  dsimp only at key
  rw [pe_drop] at key
  calc _ ≤ |_ - (Pr{let x ← L; let c ← $ᵗ Bool}[(if bad x then c else Out x true c) =
        true]).toReal| + |(Pr{let x ← L; let c ← $ᵗ Bool}[(if bad x then c else Out x true c) =
        true]).toReal - 1 / 2| := abs_sub_le _ _ _
    _ ≤ _ := by gcongr

theorem simOutcome_forge_eq {m : Type → Type} {K UK TK W : Type}
    {proto : AKE.UAKE.Scheme m K UK TK W} (π : AKE.UAKE.Partnering proto) (r : SimRun proto)
    (c : Bool) (h : ¬ simForge π r.cr r.envCh = true) :
    simOutcome π r false c = simOutcome π r true c := by
  unfold simOutcome
  split
  · rfl
  · simp only [Bool.not_eq_true] at h
    simp

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (ideal : Bool)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- The empty log. -/
abbrev log₀ : UAKELog t := ⟨none, []⟩

theorem ubInv_init (p : (AliceLT t Msg × BobLT t) × UAKELog t)
    (hp : p ∈ support ((loggedHooks o ae prm msg hasOPK kind ideal).setup.run ⟨none, []⟩)) :
    UBInv o ae prm msg hasOPK kind ideal (initE p.1.1, p.2) := by
  have : p.2 = ⟨none, []⟩ := by
    simp only [loggedHooks, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl
  simp only [UBInv, this, initE, true_iff]
  exact ⟨_, rfl⟩

/-- Every run of the logged scheme satisfies `LStep` across the key-distinguishing stage. -/
theorem loggedRun_lstep (A : AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind ideal))
    (y) (hy : y ∈ support (runNF ((loggedHooks o ae prm msg hasOPK kind ideal).setup.run ⟨none, []⟩)
      (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      initE doneE keyOf (fun uk => A.challenge uk none) A.post)) :
    LStep o ae prm msg hasOPK kind ideal (doneE y.envCh, y.sCh) (y.envPo, y.sPo) :=
  (runNF_mem _ _ _ _ _ _ _ (UBInv o ae prm msg hasOPK kind ideal)
    (LStep o ae prm msg hasOPK kind ideal) (ubInv_init o ae prm msg hasOPK kind ideal)
    (fun tk _ oa x hx z hz => lstep_sim o ae prm msg hasOPK kind ideal tk oa x hx z hz)
    (fun _ hx => hx) y hy).2.2

/-- The flattened logged run. -/
noncomputable abbrev nfL (A : AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind ideal)) :=
  runNF ((loggedHooks o ae prm msg hasOPK kind ideal).setup.run log₀)
    (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
    initE doneE keyOf (fun uk => A.challenge uk none) A.post

/-- The flattened logged challenge stage. -/
noncomputable abbrev chL (A : AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind ideal)) :=
  chNF ((loggedHooks o ae prm msg hasOPK kind ideal).setup.run log₀)
    (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
    initE (fun uk => A.challenge uk none)

/-- The challenge-stage marginal of the flattened logged run. -/
theorem marginal_logged (A : AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind ideal))
    (Q : (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × BobLT t) × UAKELog t → Prop) :
    Pr{let y ← nfL o ae prm msg hasOPK kind ideal A}[Q ((y.envCh, y.tk), y.sCh)] =
      Pr{let w ← chL o ae prm msg hasOPK kind ideal A}[Q w] :=
  runNF_marginal _ _ _ _ _ _ _ Q

/-- An event of the run implied on every run by an event of the challenge stage has at most its
probability. -/
theorem prefix_le (A : AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind ideal))
    (P : NFRun (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (BobLT t) (UAKELog t) →
      Prop)
    (Q : (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × BobLT t) × UAKELog t → Prop)
    (hQ : ∀ y ∈ support (nfL o ae prm msg hasOPK kind ideal A), P y →
      Q ((y.envCh, y.tk), y.sCh)) :
    Pr{let y ← nfL o ae prm msg hasOPK kind ideal A}[P y] ≤
      Pr{let w ← chL o ae prm msg hasOPK kind ideal A}[Q w] :=
  (prEvent_mono_of_support _ _ _ hQ).trans
    (le_of_eq (marginal_logged o ae prm msg hasOPK kind ideal A Q))

theorem split_dh (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    goodAdvantage o ae prm msg hasOPK kind .dh A ≤
      forgeGoodProb o ae prm msg hasOPK kind .dh A +
        indistGoodAdvantage o ae prm msg hasOPK kind .dh A := by
  have core := split_core (loggedRun o ae prm msg hasOPK kind .dh A)
    (fun x => sigBad kind x.1.tk x.1.envCh || preHit x.2)
    (fun x fc c => simOutcome (loggedPartnering o ae prm msg hasOPK kind false) x.1 fc c)
    (fun x => simForge (loggedPartnering o ae prm msg hasOPK kind false) x.1.cr x.1.envCh = true)
    (fun x c h => simOutcome_forge_eq _ x.1 c h)
  have eG : Pr{let b ← goodExp o ae prm msg hasOPK kind .dh A}[b = true] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A; let c ← $ᵗ Bool}[
        (if (sigBad kind x.1.tk x.1.envCh || preHit x.2) then c else
          simOutcome (loggedPartnering o ae prm msg hasOPK kind false) x.1 false c) = true] := by
    simp only [goodExp, map_bind, map_pure]
    rfl
  have eI : Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .dh A}[b = true] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A; let c ← $ᵗ Bool}[
        (if (sigBad kind x.1.tk x.1.envCh || preHit x.2) then c else
          simOutcome (loggedPartnering o ae prm msg hasOPK kind false) x.1 true c) = true] := by
    simp only [indistGoodExp, map_bind, map_pure]
    rfl
  have eF : Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .dh A}[b = true] =
      Pr{let w ← chL o ae prm msg hasOPK kind false ⟨A.State, A.challenge, A.post⟩}[
        (simForge (loggedPartnering o ae prm msg hasOPK kind false) (crOf w.1.1) w.1.1 &&
          !(sigBad kind w.1.2 w.1.1 || preHit w.2)) = true] := by
    simp only [forgeGoodExp]
    rw [simChallenge_logged]
    simp only [bind_pure_comp, Functor.map_map]
    rfl
  have hle : Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A}[
      (sigBad kind x.1.tk x.1.envCh || preHit x.2) = false ∧
        simForge (loggedPartnering o ae prm msg hasOPK kind false) x.1.cr x.1.envCh = true] ≤
      Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .dh A}[b = true] := by
    rw [eF]
    change Pr{let x ← (simRun (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
      (⟨A.State, A.challenge, A.post⟩ :
        AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind false))).run log₀}[_] ≤ _
    rw [simRun_logged, Erasure.pe_map1]
    refine prefix_le o ae prm msg hasOPK kind false _ _ _ fun y hy h => ?_
    obtain ⟨h1, h2⟩ := h
    have hl := loggedRun_lstep o ae prm msg hasOPK kind false _ y hy
    simp only [mkRun, Bool.or_eq_false_iff] at h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
    refine ⟨h2, h1.1, ?_⟩
    rcases hp : preHit y.sCh
    · rfl
    · have := preHit_lstep o ae prm msg hasOPK kind false hl hp
      simp [h1.2] at this
  unfold goodAdvantage forgeGoodProb indistGoodAdvantage
  rw [eG, eI]
  have hr := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)) hle
  linarith

theorem split_pq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    goodAdvantage o ae prm msg hasOPK kind .pq A ≤
      forgeGoodProb o ae prm msg hasOPK kind .pq A +
        indistGoodAdvantage o ae prm msg hasOPK kind .pq A := by
  have core := split_core (loggedRun o ae prm msg hasOPK kind .pq A)
    (fun x => sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo)
    (fun x fc c => simOutcome (loggedPartnering o ae prm msg hasOPK kind true) x.1 fc c)
    (fun x => simForge (loggedPartnering o ae prm msg hasOPK kind true) x.1.cr x.1.envCh = true)
    (fun x c h => simOutcome_forge_eq _ x.1 c h)
  have eG : Pr{let b ← goodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A; let c ← $ᵗ Bool}[
        (if (sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo) then c else
          simOutcome (loggedPartnering o ae prm msg hasOPK kind true) x.1 false c) = true] := by
    simp only [goodExp, map_bind, map_pure]
    rfl
  have eI : Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A; let c ← $ᵗ Bool}[
        (if (sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo) then c else
          simOutcome (loggedPartnering o ae prm msg hasOPK kind true) x.1 true c) = true] := by
    simp only [indistGoodExp, map_bind, map_pure]
    rfl
  have eF : Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let w ← chL o ae prm msg hasOPK kind true ⟨A.State, A.challenge, A.post⟩}[
        (simForge (loggedPartnering o ae prm msg hasOPK kind true) (crOf w.1.1) w.1.1 &&
          !(sigBad kind w.1.2 w.1.1 || collCh kind w.1.1)) = true] := by
    simp only [forgeGoodExp]
    rw [simChallenge_logged]
    simp only [bind_pure_comp, Functor.map_map]
    rfl
  have hle : Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A}[
      (sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo) = false ∧
        simForge (loggedPartnering o ae prm msg hasOPK kind true) x.1.cr x.1.envCh = true] ≤
      Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .pq A}[b = true] := by
    rw [eF]
    change Pr{let x ← (simRun (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
      (⟨A.State, A.challenge, A.post⟩ :
        AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind true))).run log₀}[_] ≤ _
    rw [simRun_logged, Erasure.pe_map1]
    refine prefix_le o ae prm msg hasOPK kind true _ _ _ fun y hy h => ?_
    obtain ⟨h1, h2⟩ := h
    have hl := loggedRun_lstep o ae prm msg hasOPK kind true _ y hy
    simp only [mkRun, Bool.or_eq_false_iff] at h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
    refine ⟨h2, h1.1, ?_⟩
    rcases hp : collCh kind y.envCh
    · rfl
    · exfalso
      have hc : coll kind y.envCh y.envPo = true := by
        obtain ⟨hg, -, -, hd⟩ := hl
        obtain ⟨-, hch⟩ := hd rfl
        simp only [collCh, Bool.and_eq_true, Bool.or_eq_true] at hp
        simp only [coll, Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨hp.1, hp.2.imp_right fun h => ?_⟩
        exact predicted_grows o ae prm msg hasOPK kind true hg hch h
      exact Bool.false_ne_true (h1.2.symm.trans hc)
  unfold goodAdvantage forgeGoodProb indistGoodAdvantage
  rw [eG, eI]
  have hr := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)) hle
  linarith

/-- **The good experiment.** The advantage in the good experiment is at most the forgery
probability plus the advantage in the indistinguishability experiment. -/
theorem goodAdvantage_le_forge_add_indist_aux (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    goodAdvantage o ae prm msg hasOPK kind notion A ≤
      forgeGoodProb o ae prm msg hasOPK kind notion A +
        indistGoodAdvantage o ae prm msg hasOPK kind notion A := by
  cases notion
  · exact split_dh o ae prm msg hasOPK kind A
  · exact split_pq o ae prm msg hasOPK kind A

end Split

end Protocols.Models.PQXDHGen.UAKE
