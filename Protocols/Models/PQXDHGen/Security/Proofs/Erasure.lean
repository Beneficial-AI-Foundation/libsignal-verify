/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Proj
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Invariants
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Experiments

/-!
# The partnered advantage and the good experiment

**Erasure.** The logged scheme with `ideal = false` runs the scheme of the model with extra
records: its party steps, with the log and the tags forgotten, are the party steps of the model
(`aliceStep_erase`, `bobStep_erase`, `bobInit_erase`), so every run of `simRun` of the logged
scheme maps by `runMap eA eB` to a run of the model (`loggedRun_dh_erase`). On the runs of the
logged scheme the stored tags are the key material of the cores (`erInv_loggedRun`), so original-key
partnering of the image is tag partnering (`partner_erase`), and the outcome is the same
(`simOutcome_erase`). With the experiment bridge, the partnered advantage is the advantage of the
logged outcome (`partneredAdvantage_eq_logged`); the good experiment of the Diffie-Hellman notion
changes that outcome only on its coin events, so `partneredAdvantage_le_bad_add_good_dh_aux`
follows.

**Post-quantum notion.** With `ideal = true`, Bob's decapsulation of Alice's ciphertext under her
Kyber key returns her secret. When every key pair of Bob with Alice's Kyber key decapsulates her
ciphertext to her secret, this changes nothing (`loggedBob_true_eq`, through `bobTry_eq_prefix`:
the part of Bob's step before his core never decapsulates, and his core decapsulates with the
session's pair, `bobPrefix_kyber`). So the logged schemes with `ideal = false` and `ideal = true`
agree until `decapsErr`, which is absorbing.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Erasure

open EnvMap OpSteps Proj Invariants Flatten Experiments

section Prefix

variable {t : Types}

theorem bobPrefix_kyber (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t)
    (w : Wire t) (p : BParams t) (h : bobPrefix o prm tk s w = .ok (some p)) : p.kyber = s.pq := by
  unfold bobPrefix at h
  rcases hr : (o.reuse w o.fresh).1 with e | _ | _ <;> simp only [hr] at h
  · cases h
  · rcases hv : o.preKyber w.version
    · rcases hs : (storesOf o prm tk s).signed w.signedId with e | sp
      · simp [hv, hs] at h
      rcases hk : orError o.missingKyberId (w.payload.map Prod.fst) with e | kid
      · simp [hv, hs, hk] at h
      rcases hkp : (storesOf o prm tk s).kyber kid with e | kp
      · simp [hv, hs, hk, hkp] at h
      have : kp = s.pq := by
        simp only [storesOf] at hkp
        split at hkp
        · cases hkp; rfl
        · cases hkp
      subst this
      simp only [hv, hs, hk, hkp, Bool.false_eq_true, ↓reduceIte, Except.bind_ok] at h
      rcases hc : orError o.missingCiphertext (w.payload.map Prod.snd) with e | ct <;>
        simp [hc] at h
      rcases ho : Option.mapM (storesOf o prm tk s).one w.oneId with e | op <;> simp [ho] at h
      rcases hi : (storesOf o prm tk s).identity with e | ik <;> simp [hi] at h
      rcases ha : o.account ik.1 prm.b w.identity prm.a with e | self <;> simp [ha] at h
      subst h; rfl
    · simp [hv] at h; cases h
  · cases h

theorem bobCore_decaps_congr (o : Ops t) (D : t.SK → t.CT → Ans t t.Bytes) (p : BParams t)
    (h : D p.kyber.2 p.ct = o.decaps p.kyber.2 p.ct) :
    bobCore { o with decaps := D } p = bobCore o p := by
  simp only [bobCore, h]

theorem loggedBob_true_eq [DecidableEq t.PK] [DecidableEq t.CT] (o : Ops t) (prm : UParams t)
    (log : UAKELog t) (tk : BobLT t) (s : BobSession t) (w : Wire t)
    (hD : ∀ rec, log.alice = some rec → s.pq.1 = rec.pk → o.decaps s.pq.2 rec.ct = .ok rec.ss) :
    loggedBob o prm true log tk s w = loggedBob o prm false log tk s w := by
  unfold loggedBob loggedOps
  rcases hl : log.alice with _ | rec
  · rfl
  have hc : ∀ p : BParams t, p.kyber = s.pq → bobCore (substDecaps o rec s.pq.1) p = bobCore o p :=
    fun p hp => bobCore_decaps_congr o _ p (by
      rw [hp]
      split_ifs with h
      · rw [h.2, hD rec hl h.1]
      · rfl)
  have ht : bobTry (substDecaps o rec s.pq.1) prm tk s w = bobTry o prm tk s w := by
    rw [bobTry_eq_prefix, bobTry_eq_prefix]
    change (bobPrefix o prm tk s w).bind _ = _
    rcases hp : bobPrefix o prm tk s w with e | _ | p
    · rfl
    · rfl
    · show (bobCore (substDecaps o rec s.pq.1) p).map _ = (bobCore o p).map _
      rw [hc p (bobPrefix_kyber o prm tk s w p hp)]
  simp only [ht]
  rcases hb : bobTry o prm tk s w with e | _ | bv
  · rfl
  · rfl
  · rw [bobTry_eq_prefix] at hb
    rcases hp : bobPrefix o prm tk s w with e | _ | p <;> rw [hp] at hb
    · cases hb
    · cases hb
    · change (bobCore o p).map _ = _ at hb
      rcases hcore : bobCore o p with e | ⟨k, km⟩ <;> rw [hcore] at hb
      · cases hb
      · have hbv : bv = ⟨p, k⟩ := by
          injection hb with hb; injection hb with hb; exact hb.symm
        subst hbv
        show (match bobCore (substDecaps o rec s.pq.1) p with
          | .ok (_, km) => some (_, km) | .error _ => none) = (match bobCore o p with
          | .ok (_, km) => some (_, km) | .error _ => none)
        rw [hc p (bobPrefix_kyber o prm tk s w p hp)]

end Prefix

section Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- Erasure of the tags. -/
abbrev eA : AliceState t Msg (KM t) → AliceState t Msg Unit := mapA fun _ => ()
abbrev eB : BobState t Unit (KM t) → BobState t Unit Unit := mapB id fun _ => ()

theorem aliceStep_erase (st : AliceState t Msg (KM t)) (w : UMsg t C) (s : UAKELog t) :
    (fun z => mapR (eA (Msg := Msg) (t := t)) z.1) <$>
      ((initiator prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s =
    (initiator prm (realHooks o ae prm msg hasOPK kind)).step (eA st) w := by
  rcases st with uk | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try rfl
  · simp only [initiator, loggedHooks, realHooks, StateT.run_bind, eA, mapA, liftM, monadLift,
      MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    congr 1
    funext p
    rcases p with ⟨key, enc⟩
    have h := aliceAccept_map_fst o prm uk B key enc
    rcases ha : aliceAccept o prm uk B key enc with _ | ⟨av, rec⟩ <;>
      rcases ht : aliceTry o prm uk B key enc with e | av' <;> simp only [ha, ht] at h ⊢
    · rfl
    · cases h
    · cases h
    · obtain rfl : av = av' := by simpa [Except.toOption] using h
      simp [mapR, mapA, StateT.run_lift]
  all_goals simp [initiator, loggedHooks, realHooks, mapR, mapA, eA]
  rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
  · rfl
  · by_cases hm : m = uk.msg <;> simp [hm]

theorem bobStep_erase (st : BobState t Unit (KM t)) (w : UMsg t C) (s : UAKELog t) :
    (fun z => mapR (eB (t := t)) z.1) <$>
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s =
    (recipient prm (realHooks o ae prm msg hasOPK kind)).step (eB st) w := by
  rcases st with _ | ⟨tk, ss, h⟩ | ⟨tk, ss, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try rfl
  simp only [recipient, loggedHooks, realHooks, StateT.run_bind, eB, mapB, StateT.run_get,
    pure_bind]
  have hb := loggedBob_false_map_fst o prm s tk ss wi
  rcases hl : loggedBob o prm false s tk ss wi with _ | ⟨bv, km⟩ <;>
    rcases ht : bobTry o prm tk ss wi with e | _ | bv' <;> simp only [hl, ht] at hb ⊢
  all_goals try (cases hb)
  all_goals try rfl
  rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m <;>
    by_cases ha : s.alice.isNone = true <;>
    simp [ha, hd, StateT.run_set, mapR, mapB]

theorem bobInit_erase (tk : BobLT t) (s : UAKELog t) :
    (fun z => mapI (eB (t := t)) z.1) <$>
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).init tk).run s =
    (recipient prm (realHooks o ae prm msg hasOPK kind)).init tk := by
  simp only [recipient, loggedHooks, realHooks]
  rcases tk.spkSig with e | σ
  · rfl
  · simp [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
    congr 1
    funext x
    rcases x with _ | ss <;> rfl

theorem obl_stage (hU : ∀ st w s, (fun z => mapR (eA (Msg := Msg) (t := t)) z.1) <$>
      ((initiator prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s =
      (initiator prm (realHooks o ae prm msg hasOPK kind)).step (eA st) w)
    (hT : ∀ st w s, (fun z => mapR (eB (t := t)) z.1) <$>
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s =
      (recipient prm (realHooks o ae prm msg hasOPK kind)).step (eB st) w)
    (hI : ∀ tk s, (fun z => mapI (eB (t := t)) z.1) <$>
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).init tk).run s =
      (recipient prm (realHooks o ae prm msg hasOPK kind)).init tk)
    {α : Type} (tk : BobLT t)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false)) :
    Obl ((simulateQ (AKE.UAKE.oracleImpl (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
        (uakeLogged o ae prm msg hasOPK kind false) tk) oa).run e)
      ((simulateQ (AKE.UAKE.oracleImpl ProbCompRuntime.probComp.toProbCompLift
        (uakeInitiator o ae prm msg hasOPK kind) tk) oa).run (envMap eA eB e))
      (Prod.map id (envMap eA eB)) := by
  intro s
  rw [run_run_flat, Functor.map_map]
  exact flat_plain_sim eA eB hU hT hI (fun st => bobOut_mapB _ _ st) tk oa e s

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem aliceOut_mapA {τ₁ τ₂ : Type} (f : τ₁ → τ₂) (st : AliceState t Msg τ₁) :
    aliceOut (mapA f st) = aliceOut st := by
  cases st <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem Obl.pure' {σ α β : Type} (a : α) (b : β) (f : α → β) (h : f a = b) :
    Obl (Pure.pure a : StateT σ ProbComp α) (Pure.pure b) f := by
  subst h; exact Obl.pure a f

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem Obl.someLift {σ K : Type} (x : ProbComp K) :
    Obl (some <$> (ProbCompLift.ofMonadLift (StateT σ ProbComp)).liftProbComp.toFun K x)
      (some <$> x) id := by
  intro s
  rw [StateT.run_map, liftRun]
  simp

theorem transcripts_tsMap
    (l : List (AKE.UAKE.TSession (uakeLogged o ae prm msg hasOPK kind false))) :
    List.map (fun x : AKE.UAKE.TSession (uakeInitiator o ae prm msg hasOPK kind) => x.transcript)
      (l.map (tsMap (H₂ := realHooks o ae prm msg hasOPK kind) eB)) = l.map (·.transcript) := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (x.transcript :: ·) ih

theorem obl_simRun (hU : ∀ st w s, (fun z => mapR (eA (Msg := Msg) (t := t)) z.1) <$>
      ((initiator prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s =
      (initiator prm (realHooks o ae prm msg hasOPK kind)).step (eA st) w)
    (hT : ∀ st w s, (fun z => mapR (eB (t := t)) z.1) <$>
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s =
      (recipient prm (realHooks o ae prm msg hasOPK kind)).step (eB st) w)
    (hI : ∀ tk s, (fun z => mapI (eB (t := t)) z.1) <$>
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).init tk).run s =
      (recipient prm (realHooks o ae prm msg hasOPK kind)).init tk)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Obl (simRun (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
        (⟨A.State, A.challenge, A.post⟩ :
          AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind false)))
      (simRun ProbCompRuntime.probComp.toProbCompLift A) (runMap eA eB) := by
  unfold simRun AKE.UAKE.challengeSession
  refine Obl.bind (f := id) (Obl.liftM _) fun ukt => ?_
  refine Obl.bind (f := id) (Obl.liftM _) fun b => ?_
  simp only [bind_assoc]
  rw [show (uakeInitiator o ae prm msg hasOPK kind).U.init ukt.1 =
      pure (.waitForMsg (.start ukt.1)) from rfl,
    show (uakeLogged o ae prm msg hasOPK kind false).U.init ukt.1 =
      pure (.waitForMsg (.start ukt.1)) from rfl, pure_bind, pure_bind]
  refine Obl.bind (obl_stage o ae prm msg hasOPK kind hU hT hI _ _ _) fun z => ?_
  rw [show ∀ st, (uakeInitiator o ae prm msg hasOPK kind).U.output st =
      pure (aliceOut (st : AliceState t Msg Unit)) from fun st => uakeSim_U_output st,
    show ∀ st, (uakeLogged o ae prm msg hasOPK kind false).U.output st =
      pure (aliceOut (st : AliceState t Msg (KM t))) from fun st => uakeSim_U_output st]
  simp only [pure_bind, Prod.map, id]
  erw [envMap_challenge_state, aliceOut_mapA]
  split
  · refine Obl.bind (obl_stage o ae prm msg hasOPK kind hU hT hI _ _ _) fun w => ?_
    exact Obl.pure' _ _ _ (by simp only [runMap, crMap]; congr 2; exact (transcripts_tsMap ..).symm)
  · refine Obl.bind (f := id) (Obl.someLift _) fun K1 => ?_
    refine Obl.bind (obl_stage o ae prm msg hasOPK kind hU hT hI _ _ _) fun w => ?_
    exact Obl.pure' _ _ _ (by simp only [runMap, crMap]; congr 2; exact (transcripts_tsMap ..).symm)

theorem loggedRun_dh_erase (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (fun x => runMap eA eB x.1) <$> loggedRun o ae prm msg hasOPK kind .dh A =
      simRun ProbCompRuntime.probComp.toProbCompLift A :=
  obl_simRun o ae prm msg hasOPK kind (aliceStep_erase o ae prm msg hasOPK kind)
    (bobStep_erase o ae prm msg hasOPK kind) (bobInit_erase o ae prm msg hasOPK kind) A ⟨none, []⟩

theorem erInv_loggedRun (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (x) (hx : x ∈ support (loggedRun o ae prm msg hasOPK kind .dh A)) :
    ErInv o ae prm msg hasOPK kind x.1.envCh ∧ ErInv o ae prm msg hasOPK kind x.1.envPo := by
  change x ∈ support ((simRun (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
    (⟨A.State, A.challenge, A.post⟩ :
      AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind false))).run ⟨none, []⟩) at hx
  rw [simRun_logged, support_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine (fun h => ⟨h.1, h.2.1⟩) (runNF_mem _ _ _ _ _ _ _
    (fun x => ErInv o ae prm msg hasOPK kind x.1) (fun _ _ => True) ?_ ?_ ?_ y hy)
  · intro p _
    exact ⟨trivial, fun ts h => by simp [initE] at h⟩
  · exact fun tk α oa x hx z hz => ⟨erInv_sim o ae prm msg hasOPK kind tk oa x hx z hz, trivial⟩
  · exact fun x hx => hx

theorem partner_erase (sa : AliceState t Msg (KM t)) (sb : BobState t Unit (KM t))
    (ha : ErA o sa) (hb : ErB o sb) :
    (genPartnering o ae prm msg hasOPK kind).partner (eA sa) (eB sb) ↔
      (loggedPartnering o ae prm msg hasOPK kind false).partner sa sb := by
  change (∃ s, aliceSid o (eA sa) = some s ∧ bobSid o (eB sb) = some s) ↔
    ∃ uk av enc tk s h bv g, sa = .done uk av enc g ∧ sb = .done tk s h bv g ∧
      aliceAD av = bobAD bv
  rcases sa with uk | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩
  · simp [aliceSid, eA, mapA]
  · simp [aliceSid, eA, mapA]
  rcases sb with _ | ⟨tk, s, h, bv⟩ | ⟨tk, s, h, bv, g'⟩
  · simp [bobSid, eB, mapB]
  · simp [bobSid, eB, mapB]
  obtain ⟨x, hx⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have hA : aliceSid o (eA (.done uk av enc g)) = some (aliceAD av, g) := by
    simp [aliceSid, eA, mapA, hx, Except.toOption]
  have hB : bobSid o (eB (.done tk s h bv g')) = some (bobAD bv, g') := by
    simp [bobSid, eB, mapB, hk, Except.toOption]
  rw [hA, hB]
  constructor
  · rintro ⟨w, h1, h2⟩
    rw [← h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    exact ⟨uk, av, enc, tk, s, h, bv, _, rfl, rfl, h3.symm⟩
  · rintro ⟨_, _, _, _, _, _, _, _, h1, h2, h3⟩
    cases h1; cases h2
    exact ⟨_, rfl, by rw [h3]⟩

theorem simOutcome_erase (r : SimRun (uakeLogged o ae prm msg hasOPK kind false))
    (hCh : ErInv o ae prm msg hasOPK kind r.envCh) (hPo : ErInv o ae prm msg hasOPK kind r.envPo)
    (fc c : Bool) :
    simOutcome (genPartnering o ae prm msg hasOPK kind) (runMap eA eB r) fc c =
      simOutcome (loggedPartnering o ae prm msg hasOPK kind false) r fc c :=
  simOutcome_runMap (H₂ := realHooks o ae prm msg hasOPK kind)
    (loggedPartnering o ae prm msg hasOPK kind false) (genPartnering o ae prm msg hasOPK kind) r
    (fun ts hts => partner_erase o ae prm msg hasOPK kind _ _ hCh.1 (hCh.2 ts hts))
    (fun ts hts => partner_erase o ae prm msg hasOPK kind _ _ hPo.1 (hPo.2 ts hts)) fc c

theorem partneredAdvantage_eq_logged
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
      (genPartnering o ae prm msg hasOPK kind) A =
      |(Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A; let c ← $ᵗ Bool}[
        simOutcome (loggedPartnering o ae prm msg hasOPK kind false) x.1 false c = true]).toReal -
        1 / 2| := by
  unfold AKE.UAKE.partneredAdvantage
  rw [prEvent_partneredExp_eq_simOutcome, ← loggedRun_dh_erase]
  congr 3
  refine (pe_map _ _ _ _).trans ?_
  refine prEvent_bind_congr_of_support _ _ _ fun x hx => ?_
  obtain ⟨h1, h2⟩ := erInv_loggedRun o ae prm msg hasOPK kind A x hx
  congr 2
  funext c
  exact congrArg (· = true) (simOutcome_erase o ae prm msg hasOPK kind x.1 h1 h2 false c)

theorem partneredAdvantage_le_bad_add_good_dh_aux
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      badProb o ae prm msg hasOPK kind .dh A + goodAdvantage o ae prm msg hasOPK kind .dh A := by
  rw [partneredAdvantage_eq_logged]
  set mx := loggedRun o ae prm msg hasOPK kind .dh A >>= fun x => (fun c => (x, c)) <$> ($ᵗ Bool)
  have key := abs_toReal_sub_le_of_agree mx
    (fun y => simOutcome (loggedPartnering o ae prm msg hasOPK kind false) y.1.1 false y.2 = true)
    (fun y => (if (sigBad kind y.1.1.tk y.1.1.envCh || preHit y.1.2) then y.2 else
      simOutcome (loggedPartnering o ae prm msg hasOPK kind false) y.1.1 false y.2) = true)
    (fun y => (sigBad kind y.1.1.tk y.1.1.envCh || preHit y.1.2) = true)
    (fun y hy => by simp only [Bool.not_eq_true] at hy; simp [hy])
  have e1 : Pr{let y ← mx}[simOutcome (loggedPartnering o ae prm msg hasOPK kind false) y.1.1
      false y.2 = true] = Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A; let c ← $ᵗ Bool}[
        simOutcome (loggedPartnering o ae prm msg hasOPK kind false) x.1 false c = true] :=
    pe_pair _ _ _
  have e2 : Pr{let y ← mx}[(if (sigBad kind y.1.1.tk y.1.1.envCh || preHit y.1.2) then y.2 else
      simOutcome (loggedPartnering o ae prm msg hasOPK kind false) y.1.1 false y.2) = true] =
      Pr{let b ← goodExp o ae prm msg hasOPK kind .dh A}[b = true] := by
    simp [mx, goodExp, map_bind]
    rfl
  have e3 : Pr{let y ← mx}[(sigBad kind y.1.1.tk y.1.1.envCh || preHit y.1.2) = true] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A}[
        (sigBad kind x.1.tk x.1.envCh || preHit x.2) = true] := by
    refine (pe_pair _ _ _).trans ?_
    dsimp only
    exact pe_drop _ _ _
  rw [e1, e2, e3] at key
  unfold badProb goodAdvantage
  calc _ ≤ |_ - (Pr{let b ← goodExp o ae prm msg hasOPK kind .dh A}[b = true]).toReal| +
        |(Pr{let b ← goodExp o ae prm msg hasOPK kind .dh A}[b = true]).toReal - 1 / 2| :=
          abs_sub_le _ _ _
    _ ≤ _ := by gcongr

/-- The cast from the environments of the scheme with `ideal = true`. -/
noncomputable abbrev cF : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true) →
    AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) := envMap id id

/-- The cast to the environments of the scheme with `ideal = true`. -/
noncomputable abbrev cT : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) →
    AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true) := envMap id id

/-- The handler of the scheme with `ideal = true`, carried to the environments of
`ideal = false`. -/
noncomputable def implC (tk : BobLT t) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t) ProbComp) :=
  fun q => StateT.mk fun x => Prod.map id (Prod.map (cF o ae prm msg hasOPK kind) id) <$>
    ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk) q).run
      (cT o ae prm msg hasOPK kind x.1, x.2)

theorem implC_sim (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t) :
    (fun z => (z.1, (cF o ae prm msg hasOPK kind z.2.1, z.2.2))) <$>
        (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk)
          oa).run x =
      (simulateQ (implC o ae prm msg hasOPK kind tk) oa).run
        (cF o ae prm msg hasOPK kind x.1, x.2) :=
  proj_sim _ _ (fun _ => True) (Prod.map (cF o ae prm msg hasOPK kind) id)
    (fun _ _ _ _ _ => trivial)
    (fun q s _ => by
      change _ = Prod.map id (Prod.map (cF o ae prm msg hasOPK kind) id) <$> _
      simp only [Prod.map, cF, cT, envMap_id_id]
      rfl) oa x trivial

theorem decapsErr_cT (tk : BobLT t) (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false))
    (s : UAKELog t) : decapsErr o tk (cT o ae prm msg hasOPK kind e) s = decapsErr o tk e s := by
  simp only [decapsErr, cT, envMap, List.filterMap_map]
  rfl

theorem recipient_step_eq (st : BobState t Unit (KM t)) (w : UMsg t C) (s : UAKELog t)
    (hD : ∀ tk' sess h, st = .awaiting tk' sess h → ∀ rec, s.alice = some rec →
      sess.pq.1 = rec.pk → o.decaps sess.pq.2 rec.ct = .ok rec.ss) :
    ((recipient prm (loggedHooks o ae prm msg hasOPK kind true)).step st w).run s =
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).step st w).run s := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try rfl
  simp only [recipient, loggedHooks, StateT.run_bind, StateT.run_get, pure_bind]
  rw [loggedBob_true_eq o prm s tk' sess wi (hD tk' sess h rfl)]

theorem decaps_ok_of_not_decapsErr (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false)) (s : UAKELog t)
    (hbad : decapsErr o tk e s = false) (pq : PQ t)
    (hpq : pq ∈ e.tSessions.filterMap fun ts => bobPair (ts.state : BobState t Unit (KM t)))
    (rec : AliceRec t) (hrec : s.alice = some rec) (hpk : pq.1 = rec.pk) :
    o.decaps pq.2 rec.ct = .ok rec.ss := by
  unfold decapsErr at hbad
  rw [hrec] at hbad
  simp only [List.any_eq_false, List.mem_append] at hbad
  have := hbad pq (Or.inr hpq)
  simp only [hpk, decide_true, Bool.true_and] at this
  rcases hd : o.decaps pq.2 rec.ct with e | ss <;> rw [hd] at this
  · simp at this
  · simp at this; rw [this]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem mapR_id_map {S W σ : Type} (X : ProbComp (AKE.UAKE.Party.StepResult S W × σ)) :
    (fun z => (mapR id z.1, z.2)) <$> X = X := by
  simp [mapR_id]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem mapI_id_map {S W σ : Type} (X : ProbComp (AKE.UAKE.Party.InitResult S W × σ)) :
    (fun z => (mapI id z.1, z.2)) <$> X = X := by
  simp [mapI_id]

theorem implC_agree (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t)
    (hbad : decapsErr o tk x.1 x.2 = false) :
    (implC o ae prm msg hasOPK kind tk q).run x =
      ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk) q).run x := by
  have key := flat_flat_step (H₁ := loggedHooks o ae prm msg hasOPK kind true)
    (H₂ := loggedHooks o ae prm msg hasOPK kind false) id id tk
    (cT o ae prm msg hasOPK kind x.1) x.2
    (fun w _ => (mapR_id_map _).trans rfl)
    (fun sid ts w hts hk => by
      refine (mapR_id_map _).trans ?_
      refine recipient_step_eq o ae prm msg hasOPK kind _ w x.2
        fun tk' sess h hst rec hrec hpk => ?_
      refine decaps_ok_of_not_decapsErr o ae prm msg hasOPK kind tk x.1 x.2 hbad sess.pq ?_ rec
        hrec hpk
      have hts' : (x.1.tSessions.map (tsMap id))[sid]? = some ts := hts
      rw [List.getElem?_map] at hts'
      rcases h0 : x.1.tSessions[sid]? with _ | ts0 <;> rw [h0] at hts'
      · cases hts'
      · simp only [Option.map_some, Option.some.injEq] at hts'
        subst hts'
        rw [List.mem_filterMap]
        exact ⟨ts0, List.mem_of_getElem? h0, by
          change bobPair (tsMap (H₂ := loggedHooks o ae prm msg hasOPK kind true) id ts0).state = _
          rw [hst]; rfl⟩)
    ((mapI_id_map _).trans rfl)
    (fun _ => rfl) q
  rw [envMap_id_id] at key
  exact key

theorem decapsErr_cF (tk : BobLT t) (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true))
    (s : UAKELog t) : decapsErr o tk (cF o ae prm msg hasOPK kind e) s = decapsErr o tk e s := by
  simp only [decapsErr, cF, envMap, List.filterMap_map]
  rfl

theorem mem_implC (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t) (z)
    (hz : z ∈ support ((implC o ae prm msg hasOPK kind tk q).run x)) :
    ∃ z' ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk) q).run
      (cT o ae prm msg hasOPK kind x.1, x.2)),
      z = (z'.1, (cF o ae prm msg hasOPK kind z'.2.1, z'.2.2)) := by
  change z ∈ support (Prod.map id (Prod.map (cF o ae prm msg hasOPK kind) id) <$> _) at hz
  rw [support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact ⟨z', hz', rfl⟩

theorem ubInv_cT (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t) :
    UBInv o ae prm msg hasOPK kind true (cT o ae prm msg hasOPK kind x.1, x.2) ↔
      UBInv o ae prm msg hasOPK kind false x := by
  simp only [UBInv, cT, envMap]
  rfl

theorem ubInv_cF (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t) :
    UBInv o ae prm msg hasOPK kind false (cF o ae prm msg hasOPK kind x.1, x.2) ↔
      UBInv o ae prm msg hasOPK kind true x := by
  simp only [UBInv, cF, envMap]
  rfl

/-- The setup of the logged scheme, from the empty log. -/
noncomputable abbrev setupL : ProbComp ((AliceLT t Msg × BobLT t) × UAKELog t) :=
  (loggedHooks o ae prm msg hasOPK kind false).setup.run ⟨none, []⟩

/-- The flattened run of the logged scheme with `ideal = false`. -/
noncomputable abbrev nfF {St : Type}
    (ch : AliceLT t Msg → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :=
  runNF (setupL o ae prm msg hasOPK kind)
    (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk)
    initE doneE keyOf ch po

/-- The flattened run of the logged scheme with `ideal = true`, carried to `ideal = false`. -/
noncomputable abbrev nfC {St : Type}
    (ch : AliceLT t Msg → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :=
  runNF (setupL o ae prm msg hasOPK kind) (implC o ae prm msg hasOPK kind) initE doneE keyOf ch po

/-- The flattened run of the logged scheme with `ideal = true`. -/
noncomputable abbrev nfT {St : Type}
    (ch : AliceLT t Msg → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :=
  runNF (setupL o ae prm msg hasOPK kind)
    (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk)
    initE doneE keyOf ch po

theorem pq_untilBad {St : Type}
    (ch : AliceLT t Msg → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (Q : NFRun (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false)) (BobLT t) (UAKELog t) →
      Prop) :
    Pr{let y ← nfF o ae prm msg hasOPK kind ch po}[Q y ∧ ¬(decapsErr o y.tk y.envPo y.sPo = true)] =
      Pr{let y ← nfC o ae prm msg hasOPK kind ch po}[
        Q y ∧ ¬(decapsErr o y.tk y.envPo y.sPo = true)] := by
  refine runNF_untilBad _ _ _ _ _ _ _ _ (UBInv o ae prm msg hasOPK kind false)
    (fun tk x => decapsErr o tk x.1 x.2 = true) ?_ ?_ ?_ ?_ ?_ ?_ (fun x hx => hx)
    (fun _ _ => Iff.rfl) Q
  · intro p hp
    have : p.2 = ⟨none, []⟩ := by
      simp only [setupL, loggedHooks, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      rfl
    simp only [UBInv, this, initE, true_iff]
    exact ⟨_, rfl⟩
  · exact fun tk q x hx z hz => (lstep_step o ae prm msg hasOPK kind false tk q x hx z hz).1
  · intro tk q x hx z hz
    obtain ⟨z', hz', rfl⟩ := mem_implC o ae prm msg hasOPK kind tk q x z hz
    exact (ubInv_cF o ae prm msg hasOPK kind _).2
      (lstep_step o ae prm msg hasOPK kind true tk q _
        ((ubInv_cT o ae prm msg hasOPK kind x).2 hx) z' hz').1
  · intro tk q x _ hnb Q'
    rw [implC_agree o ae prm msg hasOPK kind tk q x (by simpa using hnb)]
  · intro tk q x hx hb z hz
    exact decapsErr_lstep o ae prm msg hasOPK kind false tk
      (lstep_step o ae prm msg hasOPK kind false tk q x hx z hz).2 hb
  · intro tk q x hx hb z hz
    obtain ⟨z', hz', rfl⟩ := mem_implC o ae prm msg hasOPK kind tk q x z hz
    have hb' : decapsErr o tk (cT o ae prm msg hasOPK kind x.1) x.2 = true := by
      rw [decapsErr_cT]; exact hb
    have := decapsErr_lstep o ae prm msg hasOPK kind true tk
      (lstep_step o ae prm msg hasOPK kind true tk q _
        ((ubInv_cT o ae prm msg hasOPK kind x).2 hx) z' hz').2 hb'
    simpa [decapsErr_cF] using this

/-- The cast of runs from `ideal = true` to `ideal = false`. -/
noncomputable abbrev castRun : SimRun (uakeLogged o ae prm msg hasOPK kind true) →
    SimRun (uakeLogged o ae prm msg hasOPK kind false) := runMap id id

theorem mkRun_mapNF (y : NFRun (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true))
    (BobLT t) (UAKELog t)) :
    mkRun (mapNF (cF o ae prm msg hasOPK kind) y) =
      castRun o ae prm msg hasOPK kind (mkRun y) := by
  simp only [mkRun, mapNF, castRun, runMap, crMap, crOf]
  congr 2
  simp only [cF, envMap, List.map_map]
  rfl

theorem loggedRun_pq_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    loggedRun o ae prm msg hasOPK kind .pq A =
      (fun y => (mkRun y, y.sPo)) <$> runNF ((loggedHooks o ae prm msg hasOPK kind true).setup.run
        ⟨none, []⟩) (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk)
        initE doneE keyOf (fun uk => A.challenge uk none) A.post :=
  simRun_logged (H := loggedHooks o ae prm msg hasOPK kind true) ⟨A.State, A.challenge, A.post⟩ _

theorem loggedRun_dh_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    loggedRun o ae prm msg hasOPK kind .dh A =
      (fun y => (mkRun y, y.sPo)) <$> nfF o ae prm msg hasOPK kind (fun uk => A.challenge uk none)
        A.post :=
  simRun_logged (H := loggedHooks o ae prm msg hasOPK kind false) ⟨A.State, A.challenge, A.post⟩ _

theorem nfC_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    nfC o ae prm msg hasOPK kind (fun uk => A.challenge uk none) A.post =
      mapNF (cF o ae prm msg hasOPK kind) <$> runNF (setupL o ae prm msg hasOPK kind)
        (fun tk => flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk)
        initE doneE keyOf (fun uk => A.challenge uk none) A.post :=
  (runNF_map (initE₁ := initE) (initE₂ := initE) (doneE₁ := doneE) (doneE₂ := doneE)
    (keyOf₁ := keyOf) (keyOf₂ := keyOf) _ _ _ _ _ _
    (fun tk _ oa x => implC_sim o ae prm msg hasOPK kind tk oa x)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem pe_map1 {α β : Type} (f : α → β) (mx : ProbComp α) (P : β → Prop) :
    Pr{let x ← f <$> mx}[P x] = Pr{let y ← mx}[P (f y)] := by
  change prEvent ((fun x => P x) <$> (f <$> mx)) = prEvent ((fun y => P (f y)) <$> mx)
  rw [Functor.map_map]

theorem transfer (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (E : SimRun (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t → Prop) :
    Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A}[
        E x ∧ ¬(decapsErr o x.1.tk x.1.envPo x.2 = true)] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A}[
        E (castRun o ae prm msg hasOPK kind x.1, x.2) ∧
          ¬(decapsErr o x.1.tk x.1.envPo x.2 = true)] := by
  calc _ = Pr{let y ← nfF o ae prm msg hasOPK kind (fun uk => A.challenge uk none) A.post}[
          E (mkRun y, y.sPo) ∧ ¬(decapsErr o y.tk y.envPo y.sPo = true)] := by
        rw [loggedRun_dh_eq]; exact pe_map1 _ _ _
    _ = Pr{let y ← nfC o ae prm msg hasOPK kind (fun uk => A.challenge uk none) A.post}[
          E (mkRun y, y.sPo) ∧ ¬(decapsErr o y.tk y.envPo y.sPo = true)] :=
        pq_untilBad o ae prm msg hasOPK kind _ _ _
    _ = Pr{let y ← nfT o ae prm msg hasOPK kind (fun uk => A.challenge uk none) A.post}[
          E (castRun o ae prm msg hasOPK kind (mkRun y), y.sPo) ∧
            ¬(decapsErr o y.tk y.envPo y.sPo = true)] := by
        rw [nfC_eq, pe_map1]
        simp only [mkRun_mapNF]
        simp only [mapNF, decapsErr_cF]
    _ = _ := by
        rw [loggedRun_pq_eq]
        exact (pe_map1 (fun y => (mkRun y, y.sPo)) _
          (fun x => E (castRun o ae prm msg hasOPK kind x.1, x.2) ∧
            ¬(decapsErr o x.1.tk x.1.envPo x.2 = true))).symm

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem pe_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P : α → β → Prop) :
    Pr{let x ← mx; let c ← my}[P x c] = Pr{let c ← my; let x ← mx}[P x c] := by
  have := prEvent_bind_bind_swap mx my (fun a b => pure (P a b))
  simpa only [bind_pure_comp] using this

theorem transfer_coin (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (E : SimRun (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t → Bool → Prop) :
    Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A; let c ← $ᵗ Bool}[
        E x c ∧ ¬(decapsErr o x.1.tk x.1.envPo x.2 = true)] =
      Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A; let c ← $ᵗ Bool}[
        E (castRun o ae prm msg hasOPK kind x.1, x.2) c ∧
          ¬(decapsErr o x.1.tk x.1.envPo x.2 = true)] := by
  refine (pe_swap _ _ _).trans (Eq.trans ?_ (pe_swap _ _ _).symm)
  refine pe_congr _ _ _ fun c => ?_
  exact transfer o ae prm msg hasOPK kind A (fun x => E x c)

theorem simOutcome_castRun (r : SimRun (uakeLogged o ae prm msg hasOPK kind true)) (fc c : Bool) :
    simOutcome (loggedPartnering o ae prm msg hasOPK kind false)
        (castRun o ae prm msg hasOPK kind r) fc c =
      simOutcome (loggedPartnering o ae prm msg hasOPK kind true) r fc c :=
  simOutcome_runMap (H₂ := loggedHooks o ae prm msg hasOPK kind false)
    (loggedPartnering o ae prm msg hasOPK kind true)
    (loggedPartnering o ae prm msg hasOPK kind false) r (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    fc c

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem pe_true_one {α : Type} (mx : ProbComp α) : Pr{let _x ← mx}[True] = 1 :=
  prEvent_eq_one_of_forall_mem_support mx (fun _ => True) fun _ _ => trivial

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- Equal mass off `bad` gives equal mass on `bad`. -/
theorem pe_bad_eq {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P : α → Prop) (Q : β → Prop)
    (h : Pr{let x ← mx}[True ∧ ¬P x] = Pr{let y ← my}[True ∧ ¬Q y]) :
    Pr{let x ← mx}[P x] = Pr{let y ← my}[Q y] := by
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true mx P
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true my Q
  rw [pe_true_one] at h₁ h₂
  simp only [true_and] at h
  rw [h] at h₁
  have hne : Pr{let y ← my}[¬Q y] ≠ ⊤ := Union.prEvent_ne_top _ _
  exact (ENNReal.add_left_inj hne).1 (h₁.trans h₂.symm)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem pe_congr2 {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P Q : α → β → Prop)
    (h : ∀ x c, P x c ↔ Q x c) :
    Pr{let x ← mx; let c ← my}[P x c] = Pr{let x ← mx; let c ← my}[Q x c] := by
  have : P = Q := funext fun x => funext fun c => propext (h x c)
  rw [this]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem pe_mono2 {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P Q : α → β → Prop)
    (h : ∀ x c, P x c → Q x c) :
    Pr{let x ← mx; let c ← my}[P x c] ≤ Pr{let x ← mx; let c ← my}[Q x c] := by
  calc _ = Pr{let y ← mx >>= fun x => (fun c => (x, c)) <$> my}[P y.1 y.2] :=
        (pe_pair _ _ (fun y => P y.1 y.2)).symm
    _ ≤ Pr{let y ← mx >>= fun x => (fun c => (x, c)) <$> my}[Q y.1 y.2] :=
        prEvent_mono _ _ _ fun y hy => h y.1 y.2 hy
    _ = _ := pe_pair _ _ (fun y => Q y.1 y.2)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem arith_up (a g d s o' : ENNReal) (h1 : a ≤ d + o') (hO : o' ≤ g + s) : a ≤ g + (d + s) :=
  calc a ≤ d + o' := h1
    _ ≤ d + (g + s) := add_le_add le_rfl hO
    _ = g + (d + s) := by rw [add_left_comm]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem arith_dn (a g d s o' gnd : ENNReal) (hG' : g ≤ d + gnd) (hG : gnd ≤ o' + s) (h5 : o' ≤ a) :
    g ≤ a + (d + s) :=
  calc g ≤ d + gnd := hG'
    _ ≤ d + (o' + s) := add_le_add le_rfl hG
    _ ≤ d + (a + s) := add_le_add le_rfl (add_le_add h5 le_rfl)
    _ = a + (d + s) := by rw [add_left_comm]

theorem partneredAdvantage_le_bad_add_good_pq_aux
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      badProb o ae prm msg hasOPK kind .pq A + goodAdvantage o ae prm msg hasOPK kind .pq A := by
  rw [partneredAdvantage_eq_logged]
  set Lf := loggedRun o ae prm msg hasOPK kind .dh A
  set Lt := loggedRun o ae prm msg hasOPK kind .pq A
  set mT := Lt >>= fun x => (fun c => (x, c)) <$> ($ᵗ Bool)
  -- the events of the run with `ideal = true` and its coin
  let D : SimRun (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t → Prop :=
    fun x => decapsErr o x.1.tk x.1.envPo x.2 = true
  let Sb : SimRun (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t → Prop :=
    fun x => (sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo) = true
  let O : (SimRun (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t) × Bool → Prop :=
    fun y => simOutcome (loggedPartnering o ae prm msg hasOPK kind true) y.1.1 false y.2 = true
  let G : (SimRun (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t) × Bool → Prop :=
    fun y => (if (sigBad kind y.1.1.tk y.1.1.envCh || coll kind y.1.1.envCh y.1.1.envPo) then y.2
      else simOutcome (loggedPartnering o ae prm msg hasOPK kind true) y.1.1 false y.2) = true
  -- the advantage of the good experiment
  have eG : Pr{let b ← goodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let y ← mT}[G y] := by
    refine Eq.trans ?_ (pe_pair _ _ _).symm
    simp only [goodExp, map_bind, map_pure]
    rfl
  -- the logged outcome with `ideal = false` off `decapsErr`, in the run with `ideal = true`
  have eO : Pr{let x ← Lf; let c ← $ᵗ Bool}[simOutcome
        (loggedPartnering o ae prm msg hasOPK kind false) x.1 false c = true ∧
        ¬(decapsErr o x.1.tk x.1.envPo x.2 = true)] = Pr{let y ← mT}[O y ∧ ¬D y.1] := by
    refine (transfer_coin o ae prm msg hasOPK kind A _).trans ?_
    refine Eq.trans ?_ (pe_pair _ _ _).symm
    exact pe_congr2 _ _ _ _ fun x c => by
      rw [simOutcome_castRun o ae prm msg hasOPK kind x.1 false c]
      exact Iff.rfl
  -- equal mass of `decapsErr`
  have eD : Pr{let x ← Lf; let c ← $ᵗ Bool}[decapsErr o x.1.tk x.1.envPo x.2 = true] =
      Pr{let y ← mT}[D y.1] := by
    refine Eq.trans ?_ (pe_pair _ _ _).symm
    refine (pe_drop _ _ _).trans (Eq.trans ?_ (pe_drop _ _ _).symm)
    exact pe_bad_eq _ _ _ _ (transfer o ae prm msg hasOPK kind A (fun _ => True))
  -- the bad events of the notion
  have eB : Pr{let y ← mT}[D y.1] + Pr{let y ← mT}[Sb y.1 ∧ ¬D y.1] =
      Pr{let x ← Lt}[(sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo ||
        decapsErr o x.1.tk x.1.envPo x.2) = true] := by
    have hsplit := prEvent_eq_prEvent_and_add_prEvent_and_not mT (fun y => Sb y.1 ∨ D y.1)
      (fun y => D y.1)
    have e1 : Pr{let y ← mT}[(Sb y.1 ∨ D y.1) ∧ D y.1] = Pr{let y ← mT}[D y.1] :=
      prEvent_congr _ _ _ fun y => by tauto
    have e2 : Pr{let y ← mT}[(Sb y.1 ∨ D y.1) ∧ ¬D y.1] = Pr{let y ← mT}[Sb y.1 ∧ ¬D y.1] :=
      prEvent_congr _ _ _ fun y => by tauto
    rw [← e1, ← e2, ← hsplit]
    refine (pe_pair _ _ _).trans ?_
    dsimp only
    refine (pe_drop _ _ _).trans ?_
    exact prEvent_congr _ _ _ fun x => by
      simp only [D, Sb, Bool.or_eq_true, or_assoc]; exact Iff.rfl
  -- the logged outcome with `ideal = false`, split at `decapsErr`
  set a := Pr{let x ← Lf; let c ← $ᵗ Bool}[simOutcome
    (loggedPartnering o ae prm msg hasOPK kind false) x.1 false c = true]
  have h1 : a ≤ Pr{let y ← mT}[D y.1] + Pr{let y ← mT}[O y ∧ ¬D y.1] := by
    rw [← eD, ← eO]
    have := prEvent_le_prEvent_add_prEvent_and_not
      (Lf >>= fun x => (fun c => (x, c)) <$> ($ᵗ Bool))
      (fun y => simOutcome (loggedPartnering o ae prm msg hasOPK kind false) y.1.1 false y.2 = true)
      (fun y => decapsErr o y.1.1.tk y.1.1.envPo y.1.2 = true)
    simpa only [pe_pair] using this
  have h5 : Pr{let y ← mT}[O y ∧ ¬D y.1] ≤ a := by
    rw [← eO]
    exact pe_mono2 _ _ _ _ fun _ _ h => h.1
  have hO : Pr{let y ← mT}[O y ∧ ¬D y.1] ≤ Pr{let y ← mT}[G y] + Pr{let y ← mT}[Sb y.1 ∧ ¬D y.1] :=
    (prEvent_mono mT _ (fun y => G y ∨ (Sb y.1 ∧ ¬D y.1)) fun y h => by
      by_cases hs : Sb y.1
      · exact Or.inr ⟨hs, h.2⟩
      · left; simp only [Sb, Bool.not_eq_true] at hs; simp only [G, O, hs] at h ⊢; exact h.1
      ).trans (prEvent_or_le _ _ _)
  have hG : Pr{let y ← mT}[G y ∧ ¬D y.1] ≤ Pr{let y ← mT}[O y ∧ ¬D y.1] +
      Pr{let y ← mT}[Sb y.1 ∧ ¬D y.1] :=
    (prEvent_mono mT _ (fun y => (O y ∧ ¬D y.1) ∨ (Sb y.1 ∧ ¬D y.1)) fun y h => by
      by_cases hs : Sb y.1
      · exact Or.inr ⟨hs, h.2⟩
      · left; simp only [Sb, Bool.not_eq_true] at hs; simp only [G, O, hs] at h ⊢; exact h
      ).trans (prEvent_or_le _ _ _)
  have hG' := prEvent_le_prEvent_add_prEvent_and_not mT G (fun y => D y.1)
  set g := Pr{let y ← mT}[G y]
  set bad := Pr{let x ← Lt}[(sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo ||
    decapsErr o x.1.tk x.1.envPo x.2) = true]
  have up : a ≤ g + bad := by
    rw [← eB]; exact arith_up _ _ _ _ _ h1 hO
  have dn : g ≤ a + bad := by
    rw [← eB]; exact arith_dn _ _ _ _ _ _ hG' hG h5
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hg : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hb : bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have r₁ := Union.toReal_le_add hg hb up
  have r₂ := Union.toReal_le_add ha hb dn
  unfold badProb goodAdvantage
  rw [eG]
  calc |a.toReal - 1 / 2| ≤ |a.toReal - g.toReal| + |g.toReal - 1 / 2| := abs_sub_le _ _ _
    _ ≤ bad.toReal + |g.toReal - 1 / 2| := by
        gcongr
        rw [abs_sub_le_iff]; constructor <;> linarith
    _ = _ := rfl

/-- **The partnered advantage and the good experiment.** The advantage in the partnered
experiment is at most the probability of the bad events of the notion plus the advantage in the
good experiment. -/
theorem partneredAdvantage_le_bad_add_good_aux (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      badProb o ae prm msg hasOPK kind notion A +
        goodAdvantage o ae prm msg hasOPK kind notion A := by
  cases notion
  · exact partneredAdvantage_le_bad_add_good_dh_aux o ae prm msg hasOPK kind A
  · exact partneredAdvantage_le_bad_add_good_pq_aux o ae prm msg hasOPK kind A

end Logged

end Erasure

end Protocols.Models.PQXDHGen.UAKE
