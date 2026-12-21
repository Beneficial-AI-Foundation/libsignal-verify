/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Split
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Lift
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Proj

/-!
# The signature bound

`sigBadProb_le_aux` bounds the probability of `sigBad` in the logged run by the advantage of the
signature reduction `sigRed` in the joint unforgeability game.

The challenge stage of `sigRed`, run under the joint game's oracles for Bob's identity key pair,
is one simulation of a composed handler (`simChallenge_joint`, through VCVio's
`simulateQ_mapStateTBase_run_eq_map_flattenStateT`). Its states correspond to the states of the
logged scheme through `projS`: Bob's identity private key is replaced by the reduction's placeholder
(`scrubB`), the reduction state keeps Alice's record (`redOf`), and the signing log is computed
from the sessions (`signedLog`). Every step of the logged scheme, mapped by `projS`, has the
distribution of the step of the reduction (`proj_step`); the session draw `openT_joint` uses that
signing with a valid key never fails, so the two differ only on a branch of probability zero.
`main_joint` unfolds the reduction under the joint game, and `adv_joint` writes its advantage as an
event of the setup draws and the logged challenge stage. The setup draws are reordered, the
placeholder draw is added, and on `sigBad` the forgery wins (`sigBad_forgery_wins`): Alice accepted
a bundle whose signatures verify under Bob's identity key, and either its signed prekey is not
Bob's or its Kyber key was not published, so the signed message is not in the signing log.

The invariants `AliceOk` (Alice's view was accepted on the bundle at the head of her transcript,
and the log holds her record) and `PairsDrawn` (every session holds a drawn Kyber pair) are kept by
every step of the logged scheme and are used by the other bad-event bounds as well.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace SigBad

open EnvMap OpSteps Invariants Flatten

section Generic

variable {ιJ : Type} {specJ : OracleSpec.{0, 0} ιJ} {M : Type}

/-- **One composed step.** A step of a flattened handler over `StateT S₁ ProbComp` that is `x₁`
followed by a pure update `g₁`, mapped by `π`, has the distribution of the step of a flattened
handler over `StateT S₂ (OracleComp specJ)` that is `x₂` followed by `g₂`, run under the
interpretation `J` of `specJ`, when `x₂` under `J` is `x₁` mapped by `F`, and the updates agree
through `π` and `F` on the outcomes of `x₁`. -/
theorem joint_step {α₁ α₂ R E₁ E₂ S₁ S₂ : Type} (J : QueryImpl specJ (StateT M ProbComp))
    (x₁ : StateT S₁ ProbComp α₁) (x₂ : StateT S₂ (OracleComp specJ) α₂)
    (g₁ : α₁ → R × E₁) (g₂ : α₂ → R × E₂) (π : E₁ × S₁ → (E₂ × S₂) × M)
    (F : α₁ × S₁ → (α₂ × S₂) × M) (s₁ : S₁) (s₂ : S₂) (L : M)
    (hx : (simulateQ J (x₂.run s₂)).run L =ᵈ F <$> x₁.run s₁)
    (hg : ∀ z ∈ support (x₁.run s₁), (g₁ z.1).1 = (g₂ (F z).1.1).1 ∧
      π ((g₁ z.1).2, z.2) = (((g₂ (F z).1.1).2, (F z).1.2), (F z).2)) :
    Prod.map id π <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        (x₁ >>= fun a => pure (g₁ a)).run s₁) =ᵈ
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ J ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        (x₂ >>= fun a => pure (g₂ a)).run s₂)).run L := by
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_map, simulateQ_bind, simulateQ_pure,
    StateT.run_map, StateT.run_bind, StateT.run_pure, map_bind, Functor.map_map, bind_pure_comp]
  refine EvalDistEq.trans ?_ (EvalDistEq.symm (EvalDistEq.map hx _))
  rw [Functor.map_map]
  refine _root_.EvalDistEq.of_forall_prEvent_eq fun P => ?_
  rw [prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hg z hz
  simp [h1, h2]

theorem liftM_run_pc {σ α : Type} (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ ProbComp α).run s = (fun a => (a, s)) <$> x := by
  simp [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]

end Generic

section Defs

variable {t : Types}

/-- Bob's view with the private half of his identity key replaced by `d`. -/
def scrubView (d : t.Priv) (bv : BView t) : BView t :=
  { bv with params := { bv.params with identity := (bv.params.identity.1, d) } }

/-- A state of Bob with the private half of his identity key replaced by `d`. -/
def scrubB {τ : Type} (d : t.Priv) : BobState t Unit τ → BobState t Unit τ
  | .dead => .dead
  | .awaiting tk s h => .awaiting (scrubIk d tk) s h
  | .done tk s h bv g => .done (scrubIk d tk) s h (scrubView d bv) g

/-- The reduction state that carries Alice's record of `log` and nothing else. -/
def redOf (log : UAKELog t) : RedState t := { RedState.init with log := ⟨log.alice, []⟩ }

/-- The signing log of the joint game for the Kyber keys `pks` of Bob's sessions: the keys of
the sessions, newest first, for one-time keys, then the last-resort key, then the signed
prekey. -/
def signedLog (o : Ops t) (kind : PrekeyKind) (tk : BobLT t) (pks : List t.PK) :
    List t.Bytes :=
  (match kind with
    | .oneTime => (pks.map o.encodePQ).reverse
    | .lastResort => []) ++
    ((tk.lr.map fun x => o.encodePQ x.1.1).toList ++ [o.encodeEC tk.spk.1])

theorem sessionKybers_openNext {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {η τ : Type}
    {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n} (e : AKE.UAKE.Env (uakeSim prm H))
    (x : AKE.UAKE.Party.InitResult (BobState t η τ) (UMsg t C)) :
    sessionKybers (openNext prm H e x).2 =
      sessionKybers e ++ ((bobPair x.state).map Prod.fst).toList := by
  simp only [sessionKybers, openNext, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  rcases bobPair (x.state : BobState t η τ) with _ | pq <;> rfl

theorem bobPair_scrubB {τ : Type} (d : t.Priv) (st : BobState t Unit τ) :
    bobPair (scrubB d st) = bobPair st := by
  cases st <;> rfl

/-- Bob's parameters with the private half of his identity key replaced by `d`. -/
def scrubP (d : t.Priv) (p : BParams t) : BParams t :=
  { p with identity := (p.identity.1, d) }

theorem bobPrefix_scrub (o : Ops t) (prm : UParams t) (tk : BobLT t) (d : t.Priv)
    (s : BobSession t) (w : Wire t) :
    bobPrefix o prm (scrubIk d tk) s w = Option.map (scrubP d) <$> bobPrefix o prm tk s w := by
  unfold bobPrefix
  simp only [storesOf, scrubIk]
  rcases (o.reuse w o.fresh).1 with e | _ | _
  · rfl
  · cases o.preKyber w.version
    · change _ = Option.map (scrubP d) <$> (pure false >>= _)
      change (pure false >>= _) = _
      simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Option.map_some]
      rfl
    · rfl
  · rfl

theorem bobPrefix_identity (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t)
    (w : Wire t) (p : BParams t) (h : bobPrefix o prm tk s w = .ok (some p)) :
    p.identity = tk.ik := by
  have key : Option.map BParams.identity <$> bobPrefix o prm tk s w =
      Option.map (fun _ => tk.ik) <$> bobPrefix o prm tk s w := by
    unfold bobPrefix
    simp only [storesOf]
    rcases (o.reuse w o.fresh).1 with e | _ | _
    · rfl
    · cases o.preKyber w.version
      · change Option.map BParams.identity <$> (pure false >>= _) =
          Option.map (fun _ => tk.ik) <$> (pure false >>= _)
        simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Option.map_some]
        rfl
      · rfl
    · rfl
  rw [h] at key
  simpa using key

theorem filterMap_set {α β : Type} (f : α → Option β) (l : List α) (i : ℕ) (a : α)
    (h : ∀ b, l[i]? = some b → f a = f b) : (l.set i a).filterMap f = l.filterMap f := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.filterMap_cons, h x rfl]
    | succ i =>
      simp only [List.set_cons_succ, List.filterMap_cons,
        ih i (fun b hb => h b (by simpa using hb))]

/-- An accepted step of Alice trusts the bundle's identity key, verifies both signatures, and
records the bundle's signed prekey and Kyber key and the drawn base key in her parameters. -/
theorem aliceTry_ok_facts {Msg : Type} [DecidableEq t.Pub] (o : Ops t) (prm : UParams t)
    (uk : AliceLT t Msg) (B : Bundle t) (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT))
    (av : AView t) (h : aliceTry o prm uk B key enc = .ok av) :
    B.identity = uk.pin ∧ o.verify B.identity (o.encodeEC B.signed) B.signedSig = true ∧
      o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true ∧
      av.params.signed = B.signed ∧ av.params.kyber = B.kyber ∧ key = .ok av.params.base ∧
      av.params.identity = uk.ik := by
  unfold aliceTry trustOf at h
  rcases B with ⟨ident, signed, signedId, signedSig, kyber, kyberId, kyberSig, one, oneId⟩
  by_cases hpin : ident = uk.pin
  swap
  · simp [aliceStep, liftExcept, hpin] at h; cases h
  subst hpin
  by_cases h₁ : o.verify uk.pin (o.encodeEC signed) signedSig = true
  swap
  · simp [aliceStep, liftExcept, h₁] at h; cases h
  by_cases h₂ : o.verify uk.pin (o.encodePQ kyber) kyberSig = true
  swap
  · simp [aliceStep, liftExcept, h₁, h₂] at h; cases h
  refine ⟨rfl, h₁, h₂, ?_⟩
  rcases key with e | a
  · simp [aliceStep, liftExcept, h₁, h₂] at h; cases h
  cases hacc : o.account uk.ik.1 prm.a uk.pin prm.b with
  | error e => simp [aliceStep, liftExcept, h₁, h₂, hacc] at h; cases h
  | ok self =>
    simp [aliceStep, liftExcept, h₁, h₂, hacc] at h
    obtain ⟨⟨_ | ⟨k, c, km⟩, ex⟩, hc⟩ :
        ∃ r, aliceCore o ⟨uk.ik, a, uk.pin, signed, one, signed, kyber, self⟩ enc = r := ⟨_, rfl⟩
    · rw [hc] at h
      cases h
    · rw [hc] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩

end Defs

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- The lift of the reduction bodies. -/
noncomputable abbrev liftR : ProbCompLift (StateT (RedState t) (OracleComp (SigSpec t))) :=
  letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (SigSpec t))) :=
    instMonadLiftTOfMonadLift ProbComp (OracleComp (SigSpec t)) _
  ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (SigSpec t)))

/-- The handler of the challenge stage of the signature reduction, with the joint game's oracles
interpreted for the key pair `(pk, sk)`. -/
noncomputable abbrev compImpl (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t)
    (pk : t.Pub) (sk : t.Priv) :=
  ((SignatureAlg.jointImpl (sigOf o) o.agree pk sk).mapStateTBase
    (AKE.UAKE.oracleImpl liftR (uakeSim prm (sigHooks o ae prm msg hasOPK kind notion uk tk))
      tk).flattenStateT).flattenStateT

/-- The signing log after the draw of a session `s?`: its Kyber key is signed for one-time
keys. -/
def openLog (s? : Option (BobSession t)) (L : List t.Bytes) : List t.Bytes :=
  match kind, s? with
  | .oneTime, some s => o.encodePQ s.pq.1 :: L
  | _, _ => L

/-- The joint signing oracle on a message `m` runs `o.sign` and records `m`. -/
theorem run_jointImpl_sign (pk : t.Pub) (sk : t.Priv) (m : t.Bytes) (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
      (query (spec := SigSpec t) (Sum.inr (Sum.inl m)) : OracleComp (SigSpec t) _)).run L =
      (fun z => (z, m :: L)) <$> o.sign sk m := by
  simp [SignatureAlg.jointImpl, sigOf, StateT.run_bind, StateT.run_modify]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem signQ_run (m : t.Bytes) (r : RedState t) :
    (signQ m).run r = (fun a => (a, r)) <$>
      (query (spec := SigSpec t) (Sum.inr (Sum.inl m)) : OracleComp (SigSpec t) _) := by
  simp [signQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]

/-- **The session draw.** Under the joint game for Bob's identity key pair, the `openT` hook of
the signature reduction draws as `openDraw`, and records the signed Kyber key. -/
theorem openT_joint (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (valid : EC t → Prop) (hSign : SignReturns o valid) (hv : valid tk.ik)
    (r : RedState t) (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree tk.ik.1 tk.ik.2)
      (((sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk)).openT
        (scrubIk d tk)).run r)).run L =ᵈ
      (fun s? => ((s?.map fun s => (s, ()), r), openLog o kind s? L)) <$>
        openDraw o hasOPK kind tk := by
  obtain ⟨ik, spk, σs, lr⟩ := tk
  cases hasOPK <;> cases kind <;>
    simp only [sigHooks, openDraw, StateT.run_bind, Lift.liftM_run_eq_liftComp, simulateQ_bind,
      Lift.run_jointImpl_liftComp, bind_map_left, map_bind, signQ_run, simulateQ_map,
      run_jointImpl_sign, StateT.run_map, scrubIk, Bool.false_eq_true, ↓reduceIte]
  all_goals refine EvalDistEq.bind_right _ fun opk => ?_
  · refine EvalDistEq.bind_right _ fun pq => EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    obtain ⟨σ, rfl⟩ := hSign _ hv _ z hz
    simp [openLog]
  · rcases lr with _ | ⟨pq, _ | σ⟩ <;> simp [openLog]
  · refine EvalDistEq.bind_right _ fun pq => EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    obtain ⟨σ, rfl⟩ := hSign _ hv _ z hz
    simp [openLog]
  · rcases lr with _ | ⟨pq, _ | σ⟩ <;> simp [openLog]

/-- The signing log after Bob's initialization `x`: the Kyber key of a new live session is
signed for one-time keys. -/
def initLog (x : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C))
    (L : List t.Bytes) : List t.Bytes :=
  match kind, bobPair x.state with
  | .oneTime, some pq => o.encodePQ pq.1 :: L
  | _, _ => L

/-- **Bob's initialization** in the signature reduction, under the joint game, is his
initialization in the logged scheme with his identity key scrubbed, and records the signed
Kyber key. -/
theorem init_joint (ideal : Bool) (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (valid : EC t → Prop) (hSign : SignReturns o valid) (hv : valid tk.ik)
    (r : RedState t) (log : UAKELog t) (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree tk.ik.1 tk.ik.2)
      (((recipient prm (sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))).init
        (scrubIk d tk)).run r)).run L =ᵈ
      (fun z => ((mapI (scrubB d) z.1, r), initLog o kind (C := C) z.1 L)) <$>
        ((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).init tk).run log := by
  have hσ : (scrubIk d tk).spkSig = tk.spkSig := rfl
  simp only [recipient, hσ]
  rcases tk.spkSig with e | σ
  · simp [initLog, mapI, scrubB, bobPair]
  · simp only [StateT.run_bind, simulateQ_bind, StateT.run_bind]
    refine (EvalDistEq.bind (openT_joint o ae prm msg hasOPK kind notion uk tk d valid hSign hv r L)
      (g := fun z => _) fun z => EvalDistEq.rfl).trans ?_
    simp only [loggedHooks, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, map_bind,
      bind_map_left, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun s? => ?_
    rcases s? with _ | sess
    · simp [initLog, mapI, scrubB, bobPair, openLog]
    · cases kind <;> simp [initLog, mapI, scrubB, bobPair, openLog, bundleOf, scrubIk]

theorem comp_inr_run (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (pk : t.Pub)
    (sk : t.Priv) (op : AKE.UAKE.Op (UMsg t C))
    (e : AKE.UAKE.Env (uakeSim prm (sigHooks o ae prm msg hasOPK kind notion uk tk)))
    (r : RedState t) (L : List t.Bytes) :
    ((compImpl o ae prm msg hasOPK kind notion uk tk pk sk) (Sum.inr op)).run ((e, r), L) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
          ((fun z => (z.1.1, (z.1.2, z.2))) <$>
            ((AKE.UAKE.opImpl (uakeSim prm (sigHooks o ae prm msg hasOPK kind notion uk tk)) tk
              op).run e).run r)).run L := rfl

/-- The state of the challenge stage of the signature reduction, with the joint game's log, that
corresponds to a state of the logged scheme: Bob's identity key scrubbed in his states, Alice's
record, and the signed keys. -/
noncomputable def projS (notion : Notion) (uk : AliceLT t Msg) (d : t.Priv) (tk : BobLT t)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq))) ×
      UAKELog t) :
    (AKE.UAKE.Env (uakeSim prm (sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))) ×
      RedState t) × List t.Bytes :=
  ((envMap id (scrubB d) x.1, redOf x.2), signedLog o kind tk (sessionKybers x.1))

theorem signedLog_openNext {ideal : Bool} (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (x : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C)) :
    signedLog o kind tk (sessionKybers
        (openNext prm (loggedHooks o ae prm msg hasOPK kind ideal) e x).2) =
      initLog o kind x (signedLog o kind tk (sessionKybers e)) := by
  rw [sessionKybers_openNext]
  unfold signedLog initLog
  generalize bobPair x.state = b
  rcases kind <;> rcases b with _ | pq <;> simp

theorem openT_step (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (valid : EC t → Prop) (hSign : SignReturns o valid) (hv : valid tk.ik)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq))))
    (log : UAKELog t) :
    Prod.map id (projS o ae prm msg hasOPK kind notion uk d tk) <$>
        ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind (decide (notion = .pq)))
          tk) (Sum.inr .openT)).run (e, log) =ᵈ
      ((compImpl o ae prm msg hasOPK kind notion uk (scrubIk d tk) tk.ik.1 tk.ik.2)
        (Sum.inr .openT)).run (projS o ae prm msg hasOPK kind notion uk d tk (e, log)) := by
  rw [flatImpl_inr_run, projS, comp_inr_run, opImpl_openT_run, opImpl_openT_run]
  refine joint_step _ _ _ _ _ _ _ _ _ _
    (init_joint o ae prm msg hasOPK kind (decide (notion = .pq)) notion uk tk d valid hSign hv
      (redOf log) log _) fun z hz => ?_
  obtain ⟨hz2, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind _ tk log z hz
  have h := openNext_envMap (H₂ := sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))
    id (scrubB d) e z.1
  refine ⟨congrArg Prod.fst h, ?_⟩
  have h2 := congrArg Prod.snd h
  simp only [Prod.map, id] at h2
  simp only [projS, hz2, h2, Prod.mk.injEq]
  exact ⟨⟨rfl, trivial⟩, signedLog_openNext o ae prm msg hasOPK kind tk e z.1⟩

/-- **Alice's step** in the signature reduction, under the joint game, is her step in the logged
scheme, with the record kept in the reduction state. -/
theorem alice_joint (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (pk : t.Pub)
    (sk : t.Priv) (st : AliceState t Msg (KM t)) (w : UMsg t C) (log : UAKELog t)
    (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
      (((initiator prm (sigHooks o ae prm msg hasOPK kind notion uk tk)).step st w).run
        (redOf log))).run L =ᵈ
      (fun z => ((z.1, redOf z.2), L)) <$>
        ((initiator prm (loggedHooks o ae prm msg hasOPK kind (decide (notion = .pq)))).step
          st w).run log := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator]; done)
  · simp only [initiator, loggedHooks, sigHooks, StateT.run_bind, Lift.liftM_run_eq_liftComp,
      liftM_run_pc, simulateQ_bind, Lift.run_jointImpl_liftComp, bind_map_left, map_bind,
      bind_assoc]
    refine EvalDistEq.bind_right _ fun z => ?_
    rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_bind,
        simulateQ_pure, pure_bind, Lift.liftM_run_eq_liftComp, liftM_run_pc,
        Lift.run_jointImpl_liftComp, map_bind, bind_map_left, map_pure]
      rfl
  · simp only [initiator, loggedHooks, sigHooks]
    rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp
    · by_cases hm : m = uk'.msg <;> simp [hm]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key] in
theorem loggedOps_agree (ideal : Bool) (log : UAKELog t) (pk : t.PK) :
    (loggedOps o ideal log pk).agree = o.agree := by
  unfold loggedOps
  rcases ideal <;> rcases log.alice <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- Bob's key step of the signature reduction, with the agreement oracle answered by Bob's
identity key, is his logged key step with his identity key scrubbed. -/
theorem sigBob_eq (ideal : Bool) (log : UAKELog t) (tk : BobLT t) (d : t.Priv)
    (s : BobSession t) (w : Wire t) :
    (match bobPrefix (loggedOps o ideal log s.pq.1) prm (scrubIk d tk) s w with
      | .ok (some p) =>
          match bobCoreWith (loggedOps o ideal log s.pq.1) p (o.agree tk.ik.2 p.base) with
          | .ok (keys, km) => some ((⟨p, keys⟩ : BView t), km)
          | .error _ => none
      | _ => none) =
      (loggedBob o prm ideal log tk s w).map fun x => (scrubView d x.1, x.2) := by
  unfold loggedBob
  simp only []
  rw [bobTry_eq_prefix, bobPrefix_scrub]
  rcases h : bobPrefix (loggedOps o ideal log s.pq.1) prm tk s w with e | _ | p
  · rfl
  · rfl
  have hid := bobPrefix_identity _ prm tk s w p h
  have hc : bobCoreWith (loggedOps o ideal log s.pq.1) (scrubP d p) (o.agree tk.ik.2 p.base) =
      bobCore (loggedOps o ideal log s.pq.1) p := by
    rw [← bobCoreWith_agree, hid, loggedOps_agree]
    rfl
  have hm : (Option.map (scrubP d) <$> (Except.ok (some p) : Ans t (Option (BParams t)))) =
      Except.ok (some (scrubP d p)) := rfl
  have hb' : (scrubP d p).base = p.base := rfl
  simp only [hm, hb', hc, Except.bind]
  rcases hb : bobCore (loggedOps o ideal log s.pq.1) p with e | ⟨keys, km⟩
  · rfl
  · simp only [Except.map, hb]
    rfl

theorem agreeQ_run (Y : t.Pub) (r : RedState t) :
    (agreeQ Y).run r = (fun a => (a, r)) <$>
      (query (spec := SigSpec t) (Sum.inr (Sum.inr Y)) : OracleComp (SigSpec t) _) := by
  simp [agreeQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]

theorem run_jointImpl_agree (pk : t.Pub) (sk : t.Priv) (Y : t.Pub) (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
      (query (spec := SigSpec t) (Sum.inr (Sum.inr Y)) : OracleComp (SigSpec t) _)).run L =
      pure (o.agree sk Y, L) := by
  simp [SignatureAlg.jointImpl]

theorem run_jointImpl_liftM {α : Type} (pk : t.Pub) (sk : t.Priv) (x : ProbComp α)
    (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
      (liftM x : OracleComp (SigSpec t) α)).run L = (fun a => (a, L)) <$> x :=
  Lift.run_jointImpl_liftComp _ _ _ _ x L

/-- **Bob's step** in the signature reduction, under the joint game for his identity key pair, is
his step in the logged scheme on the state with his identity key scrubbed. -/
theorem bob_joint (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (st : BobState t Unit (KM t)) (htk : ∀ tk' s h, st = .awaiting tk' s h → tk' = tk)
    (w : UMsg t C) (log : UAKELog t) (L : List t.Bytes) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree tk.ik.1 tk.ik.2)
      (((recipient prm (sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))).step
        (scrubB d st) w).run (redOf log))).run L =ᵈ
      (fun z => ((mapR (scrubB d) z.1, redOf z.2), L)) <$>
        ((recipient prm (loggedHooks o ae prm msg hasOPK kind (decide (notion = .pq)))).step
          st w).run log := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, scrubB, mapR]; done)
  obtain rfl := htk _ _ _ rfl
  have hlo : loggedOps o (decide (notion = .pq)) (redOf log).log =
      loggedOps o (decide (notion = .pq)) log := by
    funext pk; unfold loggedOps redOf; rfl
  simp only [recipient, scrubB, loggedHooks, sigHooks, StateT.run_bind, StateT.run_get,
    pure_bind, simulateQ_bind, hlo]
  have h1 : (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree tk'.ik.1 tk'.ik.2)
      ((match bobPrefix (loggedOps o (decide (notion = Notion.pq)) log sess.pq.1) prm
          (scrubIk d tk') sess wi with
        | Except.ok (some p) => do
          let d₂ ← agreeQ p.base
          match bobCoreWith (loggedOps o (decide (notion = Notion.pq)) log sess.pq.1) p d₂ with
          | Except.ok (keys, km) => pure (some ((⟨p, keys⟩ : BView t), km))
          | Except.error _ => pure none
        | _ => pure none).run (redOf log))).run L =
      pure (((loggedBob o prm (decide (notion = Notion.pq)) log tk' sess wi).map
        fun x => (scrubView d x.1, x.2), redOf log), L) := by
    rw [← sigBob_eq]
    rcases bobPrefix (loggedOps o (decide (notion = Notion.pq)) log sess.pq.1) prm (scrubIk d tk')
      sess wi with e | _ | p
    · simp
    · simp
    · simp only [StateT.run_bind, agreeQ_run, simulateQ_bind, simulateQ_map, StateT.run_map,
        run_jointImpl_agree, map_pure, pure_bind]
      rcases bobCoreWith (loggedOps o (decide (notion = Notion.pq)) log sess.pq.1) p
        (o.agree tk'.ik.2 p.base) with e | ⟨keys, km⟩ <;> simp
  erw [h1, pure_bind]
  rcases loggedBob o prm (decide (notion = .pq)) log tk' sess wi with _ | ⟨bv, km⟩
  · simp [mapR]
  have hk : (scrubView d bv).keys = bv.keys := rfl
  have had : bobAD (scrubView d bv) = bobAD bv := rfl
  have hr : ∀ l : List (KM t), redOf { log with pre := l } = redOf log := fun _ => rfl
  simp only [Option.map_some, hk, had]
  by_cases ha : log.alice.isNone = true <;>
  rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m <;>
  simp [hd, ha, mapR, StateT.run_set, hr, Lift.liftM_run_eq_liftComp, liftM_run_pc,
    Lift.run_jointImpl_liftComp, scrubB, run_jointImpl_liftM]

theorem liftR_run {α : Type} (x : ProbComp α) (r : RedState t) (L : List t.Bytes) (pk : t.Pub)
    (sk : t.Priv) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
      ((liftR.liftProbComp.toFun α x).run r)).run L = (fun a => ((a, r), L)) <$> x := by
  have h : liftR.liftProbComp.toFun α x =
      (liftM x : StateT (RedState t) (OracleComp (SigSpec t)) α) :=
    (Lift.liftM_eq_letI_route x).symm
  rw [h, Lift.liftM_run_eq_liftComp, Lift.run_jointImpl_liftComp, Functor.map_map]

theorem comp_inl_run (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (pk : t.Pub)
    (sk : t.Priv) (u : ℕ)
    (x : (AKE.UAKE.Env (uakeSim prm (sigHooks o ae prm msg hasOPK kind notion uk tk)) ×
      RedState t) × List t.Bytes) :
    ((compImpl o ae prm msg hasOPK kind notion uk tk pk sk) (Sum.inl u)).run x =
      (fun a => (a, x)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := by
  rcases x with ⟨⟨e, r⟩, L⟩
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, AKE.UAKE.oracleImpl, StateT.run_lift,
    liftM, monadLift, MonadLift.monadLift, liftR_run]

/-- Every session of Bob that waits for Alice's message stores the long-term input `tk`. -/
def StoresTk {ideal : Bool} (tk : BobLT t)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : Prop :=
  ∀ ts ∈ x.1.tSessions, ∀ tk' s h,
    (ts.state : BobState t Unit (KM t)) = .awaiting tk' s h → tk' = tk

theorem storesTk_step {ideal : Bool} (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : StoresTk o ae prm msg hasOPK kind tk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal)
      tk) q).run x)) : StoresTk o ae prm msg hasOPK kind tk z.2 := by
  refine flat_rel _ tk (StoresTk o ae prm msg hasOPK kind tk)
    (fun _ y => StoresTk o ae prm msg hasOPK kind tk y) (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx _ z _
    have : (chalNext prm _ e w z.1).2.tSessions = e.tSessions := by cases z.1 <;> rfl
    intro ts hts; rw [this] at hts; exact hx ts hts
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', -, -, -, hr⟩
    · rw [hr]; exact hx
    · rw [hr]
      intro ts' hts' tk'' s' h' hst
      rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
      · exact hx ts' h1 tk'' s' h' hst
      · subst h1; cases hst
  · intro e s hx z hz
    obtain ⟨-, hst⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s z hz
    intro ts hts tk' s' h hst'
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact hx ts hts tk' s' h hst'
    · rcases hst with hst | ⟨sess, hst⟩ <;> erw [hst] at hst'
      · cases hst'
      · cases hst'; rfl
  · intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact hx
    · rcases hk : ts.key with _ | k <;> simp only [hk]
      · exact hx
      · intro ts' hts' tk' s' h hst
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact hx ts' h1 tk' s' h hst
        · subst h1
          exact hx ts (List.mem_of_getElem? hts) tk' s' h hst

theorem sessionKybers_revealNext {ideal : Bool}
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (sid : ℕ) :
    sessionKybers (revealNext prm (loggedHooks o ae prm msg hasOPK kind ideal) e sid).2 =
      sessionKybers e := by
  simp only [revealNext]
  rcases hts : e.tSessions[sid]? with _ | ts
  · rfl
  · rcases hk : ts.key with _ | k <;> simp only [hk]
    exact filterMap_set _ _ _ _ fun b hb => by rw [hts] at hb; cases hb; rfl

theorem bobOut_scrubB {τ : Type} (d : t.Priv) (st : BobState t Unit τ) :
    bobOut (scrubB d st) = bobOut st := by
  cases st <;> rfl

theorem sessionKybers_tNext {ideal : Bool}
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (sid : ℕ)
    (ts : AKE.UAKE.TSession (uakeLogged o ae prm msg hasOPK kind ideal))
    (hts : e.tSessions[sid]? = some ts) (w : UMsg t C) (s : UAKELog t) (z)
    (hz : z ∈ support (((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).step
      ts.state w).run s)) :
    sessionKybers (tNext prm (loggedHooks o ae prm msg hasOPK kind ideal) e sid ts w z.1).2 =
      sessionKybers e := by
  obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
  rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', hst, -, -, hr⟩
  · rw [hr]; rfl
  · rw [hr]
    refine filterMap_set _ _ _ _ fun b hb => ?_
    rw [hts] at hb; cases hb
    change (bobPair (BobState.done tk' sess h bv km)).map Prod.fst =
      (bobPair (ts.state : BobState t Unit (KM t))).map Prod.fst
    rw [hst]; rfl

/-- **Every step** of the logged scheme, mapped by `projS`, has the distribution of the step of
the signature reduction under the joint game for Bob's identity key pair. -/
theorem proj_step (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (valid : EC t → Prop) (hSign : SignReturns o valid) (hv : valid tk.ik)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq))) ×
      UAKELog t) (hx : StoresTk o ae prm msg hasOPK kind tk x) :
    Prod.map id (projS o ae prm msg hasOPK kind notion uk d tk) <$>
        ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind (decide (notion = .pq)))
          tk) q).run x =ᵈ
      ((compImpl o ae prm msg hasOPK kind notion uk (scrubIk d tk) tk.ik.1 tk.ik.2) q).run
        (projS o ae prm msg hasOPK kind notion uk d tk x) := by
  rcases x with ⟨e, log⟩
  rcases q with u | op
  · rw [flatImpl_inl_run, comp_inl_run, Functor.map_map]
    rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · exact openT_step o ae prm msg hasOPK kind notion uk tk d valid hSign hv e log
  · rw [flatImpl_inr_run, projS, comp_inr_run, opImpl_stepT_run, opImpl_stepT_run,
      envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp
      exact EvalDistEq.rfl
    rcases hk : ts.key with _ | k
    · have hk' : (tsMap (H₂ := sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))
          (scrubB d) ts).key = none := hk
      simp only [Option.map_some, hk', hk]
      refine joint_step _ _ _ _ _ _ _ _ _ _
        (bob_joint o ae prm msg hasOPK kind notion uk tk d ts.state
          (hx ts (List.mem_of_getElem? h)) w log _) fun z hz => ?_
      have h1 := tNext_envMap (H₂ := sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))
        id (scrubB d) (bobOut_scrubB d) e sid ts w z.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [projS, h2, Prod.mk.injEq]
      rw [sessionKybers_tNext o ae prm msg hasOPK kind e sid ts h w log z hz]
      exact ⟨⟨rfl, trivial⟩, rfl⟩
    · have hk' : (tsMap (H₂ := sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))
          (scrubB d) ts).key = some k := hk
      simp only [Option.map_some, hk', hk]
      simp
      exact EvalDistEq.rfl
  · rw [flatImpl_inr_run, projS, comp_inr_run, opImpl_revealT_run, opImpl_revealT_run,
      ← revealNext_envMap id (scrubB d)]
    rw [← sessionKybers_revealNext o ae prm msg hasOPK kind e sid]
    exact EvalDistEq.rfl
  · rw [flatImpl_inr_run, projS, comp_inr_run, opImpl_stepChallenge_run,
      opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine joint_step _ _ _ _ _ _ _ _ _ _
        (alice_joint o ae prm msg hasOPK kind notion uk (scrubIk d tk) tk.ik.1 tk.ik.2
          e.challenge.state w log _) fun z hz => ?_
      have h1 := chalNext_envMap (H₂ := sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk))
        id (scrubB d) e w z.1
      erw [mapR_id] at h1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [projS, h2, Prod.mk.injEq]
      have h3 : sessionKybers (chalNext prm (loggedHooks o ae prm msg hasOPK kind
          (decide (notion = .pq))) e w z.1).2 = sessionKybers e := by cases z.1 <;> rfl
      rw [h3]
      trivial
    · simp only [↓reduceIte]
      exact EvalDistEq.rfl

/-- **The challenge stage**, mapped by `projS`, has the distribution of the challenge stage of the
signature reduction under the joint game. -/
theorem proj_stage (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (valid : EC t → Prop) (hSign : SignReturns o valid) (hv : valid tk.ik) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq))) ×
      UAKELog t) (hx : StoresTk o ae prm msg hasOPK kind tk x) :
    Prod.map id (projS o ae prm msg hasOPK kind notion uk d tk) <$>
        (simulateQ (flatImpl (prm := prm)
          (loggedHooks o ae prm msg hasOPK kind (decide (notion = .pq))) tk) oa).run x =ᵈ
      (simulateQ (compImpl o ae prm msg hasOPK kind notion uk (scrubIk d tk) tk.ik.1 tk.ik.2)
        oa).run (projS o ae prm msg hasOPK kind notion uk d tk x) :=
  Proj.proj_sim_dist _ _ (StoresTk o ae prm msg hasOPK kind tk) _
    (fun q y hy z hz => storesTk_step o ae prm msg hasOPK kind tk q y hy z hz)
    (fun q y hy => proj_step o ae prm msg hasOPK kind notion uk tk d valid hSign hv q y hy) oa x hx

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem run_run_flat_gen {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ E α : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec (StateT E (StateT σ m))) (oa : OracleComp spec α) (e : E) (s : σ) :
    ((simulateQ impl oa).run e).run s =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ impl.flattenStateT oa).run (e, s) := by
  rw [simulateQ_flattenStateT_run]
  simp

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
/-- **The challenge stage of a reduction**, whose hooks run over `StateT σ (OracleComp spec')` and
start from fixed long-term inputs, under an interpretation `J` of `spec'`, is one simulation of
the composed handler. -/
theorem simChallenge_joint {σ ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {η τ M : Type}
    (H : Hooks t Msg C η τ (StateT σ (OracleComp spec')))
    (lift : ProbCompLift (StateT σ (OracleComp spec'))) (J : QueryImpl spec' (StateT M ProbComp))
    (uk : AliceLT t Msg) (tk : BobLT t) (hsetup : H.setup = pure (uk, tk))
    (A : AKE.UAKE.Adversary (uakeSim prm H)) (s₀ : σ) (L : M) :
    (simulateQ J ((simChallenge lift A).run s₀)).run L =
      (fun w => (((crOf w.2.1.1, w.2.1.1, tk), w.2.1.2), w.2.2)) <$>
        (simulateQ (J.mapStateTBase (AKE.UAKE.oracleImpl lift (uakeSim prm H) tk).flattenStateT
          ).flattenStateT (A.challenge uk none)).run ((initE uk, s₀), L) := by
  have hs : (uakeSim prm H).setup = pure (uk, tk) := hsetup
  simp only [simChallenge, AKE.UAKE.challengeSession, hs, uakeSim_U_init, uakeSim_U_output,
    StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
  rw [run_run_flat_gen]
  simp only [bind_pure_comp, Functor.map_map, simulateQ_map, StateT.run_map,
    simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  rfl

/-- **The signature reduction** under the joint game for the key pair `(pk, sk)`: the draws of
the setup with Bob's identity key pair `(pk, sk)`, then the challenge stage of the composed
handler from the signing log of the setup, then the forgery. -/
theorem main_joint (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (pk : t.Pub) (sk : t.Priv) :
    (simulateQ (SignatureAlg.jointImpl (sigOf o) o.agree pk sk)
      ((sigRed o ae prm msg hasOPK kind notion A).main pk)).run [] = (do
      let dummy ← o.ecKeys
      let ikA ← o.ecKeys
      let spk ← o.ecKeys
      let σspk ← o.sign sk (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind (pk, sk)
      let tk : BobLT t := ⟨(pk, sk), spk, σspk, lr⟩
      let w ← (simulateQ (compImpl o ae prm msg hasOPK kind notion ⟨ikA, pk, msg⟩
        (scrubIk dummy.2 tk) pk sk) (A.challenge ⟨ikA, pk, msg⟩ none)).run
          ((initE ⟨ikA, pk, msg⟩, RedState.init), signedLog o kind tk [])
      pure (forgery o kind (scrubIk dummy.2 tk) (sessionKybers w.2.1.1)
        w.2.1.1.challenge.transcript, w.2.2)) := by
  cases kind
  · simp only [sigRed, lastResortDraw, simulateQ_bind, StateT.run_bind, run_jointImpl_liftM,
      run_jointImpl_sign, bind_map_left, simulateQ_pure, StateT.run_pure, pure_bind]
    refine bind_congr fun dummy => bind_congr fun ikA => bind_congr fun spk =>
      bind_congr fun σspk => ?_
    rw [simChallenge_joint (H := sigHooks o ae prm msg hasOPK .oneTime notion ⟨ikA, pk, msg⟩
      ⟨(pk, dummy.2), spk, σspk, none⟩) (uk := ⟨ikA, pk, msg⟩)
      (tk := ⟨(pk, dummy.2), spk, σspk, none⟩)
      (hsetup := rfl)]
    simp only [bind_map_left]
    rfl
  · simp only [sigRed, lastResortDraw, simulateQ_bind, StateT.run_bind, run_jointImpl_liftM,
      run_jointImpl_sign, bind_map_left, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
    refine bind_congr fun dummy => bind_congr fun ikA => bind_congr fun spk =>
      bind_congr fun σspk => bind_congr fun lr => bind_congr fun σ => ?_
    rw [simChallenge_joint (H := sigHooks o ae prm msg hasOPK .lastResort notion ⟨ikA, pk, msg⟩
      ⟨(pk, dummy.2), spk, σspk, some (lr, σ)⟩) (uk := ⟨ikA, pk, msg⟩)
      (tk := ⟨(pk, dummy.2), spk, σspk, some (lr, σ)⟩) (hsetup := rfl)]
    simp only [bind_map_left]
    rfl

section Shared

variable {ideal : Bool}

/-- Alice in `start` has the long-term input `uk₀`, an empty transcript and no record; once she
has a view, it was accepted on the bundle at the head of her transcript, stamped before the
clock, with her long-term input `uk₀`, and the log holds the record of that step. -/
def AliceOk (uk₀ : AliceLT t Msg)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : Prop :=
  match (x.1.challenge.state : AliceState t Msg (KM t)) with
  | .start uk => uk = uk₀ ∧ x.1.challenge.transcript.entries = [] ∧ x.2.alice = none
  | .sent _ av enc _ | .done _ av enc _ => ∃ B c es key rec,
      x.1.challenge.transcript.entries = (UMsg.bundle B, c) :: es ∧ c < x.1.clock ∧
      aliceAccept o prm uk₀ B key enc = some (av, rec) ∧ x.2.alice = some rec

theorem aliceOk_mono (uk₀ : AliceLT t Msg)
    {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (hc : y.1.challenge = x.1.challenge) (hk : x.1.clock ≤ y.1.clock) (ha : y.2.alice = x.2.alice)
    (hx : AliceOk o ae prm msg hasOPK kind uk₀ x) : AliceOk o ae prm msg hasOPK kind uk₀ y := by
  unfold AliceOk at hx ⊢
  rw [hc, ha]
  split at hx
  · exact hx
  · obtain ⟨B, c, es, key, rec, h1, h2, h3, h4⟩ := hx
    exact ⟨B, c, es, key, rec, h1, by omega, h3, h4⟩
  · obtain ⟨B, c, es, key, rec, h1, h2, h3, h4⟩ := hx
    exact ⟨B, c, es, key, rec, h1, by omega, h3, h4⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
theorem tNext_clock {η τ : Type} {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n}
    (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H))
    (w : UMsg t C) (r : AKE.UAKE.Party.StepResult (BobState t η τ) (UMsg t C)) :
    (tNext prm H e sid ts w r).2.challenge = e.challenge ∧
      e.clock ≤ (tNext prm H e sid ts w r).2.clock := by
  cases r <;> simp [tNext, AKE.UAKE.recordOne] <;> omega

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
theorem openNext_clock {η τ : Type} {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n}
    (e : AKE.UAKE.Env (uakeSim prm H))
    (r : AKE.UAKE.Party.InitResult (BobState t η τ) (UMsg t C)) :
    (openNext prm H e r).2.challenge = e.challenge ∧ e.clock ≤ (openNext prm H e r).2.clock := by
  cases r <;>
    simp [openNext, AKE.UAKE.recordOpt, AKE.UAKE.recordOne, AKE.UAKE.Party.InitResult.opening]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
theorem revealNext_clock {η τ : Type} {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n}
    (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) :
    (revealNext prm H e sid).2.challenge = e.challenge ∧
      (revealNext prm H e sid).2.clock = e.clock := by
  simp only [revealNext]
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem aliceOk_step (uk₀ : AliceLT t Msg) (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : AliceOk o ae prm msg hasOPK kind uk₀ x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal)
      tk) q).run x)) :
    AliceOk o ae prm msg hasOPK kind uk₀ z.2 ∧ x.1.clock ≤ z.2.1.clock := by
  refine flat_rel _ tk (AliceOk o ae prm msg hasOPK kind uk₀)
    (fun x y => AliceOk o ae prm msg hasOPK kind uk₀ y ∧ x.1.clock ≤ y.1.clock)
    (fun _ h => ⟨h, le_rfl⟩) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx _ z hz
    rcases aliceStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk, B, key, enc, av, rec, c, hst, rfl, ha, h1, h2⟩ | ⟨uk, av, enc, g, hst, h1, h2⟩
    · rw [h1, h2]; exact ⟨hx, le_rfl⟩
    · rw [h1, h2]
      unfold AliceOk at hx
      rw [hst] at hx
      obtain ⟨rfl, htr, -⟩ := hx
      refine ⟨⟨B, e.clock, [(UMsg.initial (wireOf prm B av) c, e.clock + 1)], key, rec, ?_, ?_, ha,
        rfl⟩, ?_⟩
      · simp only at htr; simp [chalNext, AKE.UAKE.recordOne, htr]
      · simp [chalNext, AKE.UAKE.recordOne]
      · simp only [chalNext, AKE.UAKE.recordOne]; omega
    · rw [h1, h2]
      unfold AliceOk at hx
      rw [hst] at hx
      obtain ⟨B, c, es, key, rec, htr, hc, ha, hl⟩ := hx
      refine ⟨⟨B, c, es ++ [(w, e.clock)], key, rec, ?_, ?_, ha, hl⟩, ?_⟩
      · simp only at htr; simp [chalNext, AKE.UAKE.recordOne, htr]
      · simp only [chalNext, AKE.UAKE.recordOne]; simp only at hc; omega
      · simp only [chalNext, AKE.UAKE.recordOne]; omega
  · intro e s sid ts w hx _ _ z hz
    obtain ⟨ha, -, -, -⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    obtain ⟨h1, h2⟩ := tNext_clock prm e sid ts w z.1
    exact ⟨aliceOk_mono o ae prm msg hasOPK kind uk₀ (x := (e, s)) h1 h2 ha hx, h2⟩
  · intro e s hx z hz
    obtain ⟨h0, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s z hz
    obtain ⟨h1, h2⟩ := openNext_clock prm e z.1
    exact ⟨aliceOk_mono o ae prm msg hasOPK kind uk₀ (x := (e, s)) h1 h2 (by rw [h0]) hx, h2⟩
  · intro e s sid hx
    obtain ⟨h1, h2⟩ := revealNext_clock prm e sid
    exact ⟨aliceOk_mono o ae prm msg hasOPK kind uk₀ (x := (e, s)) h1 h2.ge rfl hx, h2.ge⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- A session drawn by `openDraw` holds a drawn Kyber pair or the last-resort pair. -/
theorem openDraw_pair (tk : BobLT t) (s? : Option (BobSession t))
    (h : s? ∈ support (openDraw o hasOPK kind tk)) (sess : BobSession t) (hs : s? = some sess) :
    sess.pq ∈ support o.pqKeys ∨ ∃ σ, tk.lr = some (sess.pq, .ok σ) := by
  subst hs
  obtain ⟨ik, spk, σs, lr⟩ := tk
  have hot : ∀ {β : Type} (opk : ProbComp β) (f : β → Option (EC t)),
      some sess ∈ support (opk >>= fun a => o.pqKeys >>= fun pq =>
        o.sign ik.2 (o.encodePQ pq.1) >>= fun σ? => match σ? with
          | .ok σ => pure (some (⟨f a, pq, σ⟩ : BobSession t))
          | .error _ => pure none) → sess.pq ∈ support o.pqKeys := by
    intro β opk f h
    obtain ⟨_, -, h⟩ := support_bind_exists h
    obtain ⟨pq, hpq, h⟩ := support_bind_exists h
    obtain ⟨σ?, -, h⟩ := support_bind_exists h
    rcases σ? with _ | σ <;> simp at h
    subst h; exact hpq
  cases kind
  · left
    cases hasOPK
    · exact hot (pure none) id h
    · exact hot (some <$> o.ecKeys) id h
  · right
    cases hasOPK <;> rcases lr with _ | ⟨pq, _ | σ⟩ <;> simp [openDraw] at h
    · subst h; exact ⟨σ, rfl⟩
    · obtain ⟨_, _, _, rfl⟩ := h; exact ⟨σ, rfl⟩

/-- Every Kyber pair of a session is a drawn pair. -/
def PairsDrawn (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    Prop :=
  ∀ ts ∈ x.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Unit (KM t)) = some pq →
    pq ∈ support o.pqKeys

/-- Bob's initialization in the logged scheme starts dead, or waiting with a session that
`openDraw` returns. -/
theorem init_sess (tk : BobLT t) (s : UAKELog t) (z)
    (hz : z ∈ support (((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).init
      tk).run s)) :
    (z.1.state : BobState t Unit (KM t)) = .dead ∨ ∃ sess,
      (z.1.state : BobState t Unit (KM t)) = .awaiting tk sess () ∧
        some sess ∈ support (openDraw o hasOPK kind tk) := by
  simp only [recipient, loggedHooks] at hz
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact Or.inl rfl
  · simp only [StateT.run_bind] at hz
    obtain ⟨⟨a, s'⟩, ha, hz⟩ := support_bind_exists hz
    simp only [liftM_run_pc, support_map, Set.mem_image] at ha
    obtain ⟨b, hb, hab⟩ := ha
    rcases a with _ | ⟨sess, u⟩
    · simp at hz; subst hz; exact Or.inl rfl
    · simp at hz; subst hz
      refine Or.inr ⟨sess, rfl, ?_⟩
      obtain ⟨x, hx, hxb⟩ := hb
      simp only [Prod.mk.injEq] at hab
      rw [hab.1] at hxb
      rcases x with _ | x
      · cases hxb
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hxb
        rw [← hxb.1]; exact hx

theorem pairsDrawn_step (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : PairsDrawn o ae prm msg hasOPK kind x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal)
      tk) q).run x)) : PairsDrawn o ae prm msg hasOPK kind z.2 := by
  refine flat_rel _ tk (PairsDrawn o ae prm msg hasOPK kind)
    (fun _ y => PairsDrawn o ae prm msg hasOPK kind y) (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx _ z _
    have : (chalNext prm _ e w z.1).2.tSessions = e.tSessions := by cases z.1 <;> rfl
    intro ts hts; rw [this] at hts; exact hx ts hts
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', hst, -, -, hr⟩
    · rw [hr]; exact hx
    · rw [hr]
      intro ts' hts' pq hpq
      rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
      · exact hx ts' h1 pq hpq
      · subst h1
        refine hx ts (List.mem_of_getElem? hts) pq ?_
        rw [hst]; exact hpq
  · intro e s hx z hz ts hts pq hpq
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact hx ts hts pq hpq
    · rcases init_sess o ae prm msg hasOPK kind tk s z hz with hst | ⟨sess, hst, hs⟩ <;>
        erw [hst] at hpq
      · cases hpq
      · cases hpq
        rcases openDraw_pair o hasOPK kind tk _ hs sess rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact hx
    · rcases hk : ts.key with _ | k <;> simp only [hk]
      · exact hx
      · intro ts' hts' pq hpq
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact hx ts' h1 pq hpq
        · subst h1
          exact hx ts (List.mem_of_getElem? hts) pq hpq

end Shared

/-- The verdict of the joint game on the forgery of the signature reduction, read from an
environment `e` of the logged scheme: the forgery verifies under Bob's identity key and its
message is not in the signing log. -/
noncomputable def winOf {ideal : Bool} (d : t.Priv) (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) : Bool :=
  (match (forgery o kind (scrubIk d tk) (sessionKybers e) e.challenge.transcript).2 with
    | .ok s => o.verify tk.ik.1
        (forgery o kind (scrubIk d tk) (sessionKybers e) e.challenge.transcript).1 s
    | .error _ => false) &&
    decide ((forgery o kind (scrubIk d tk) (sessionKybers e) e.challenge.transcript).1 ∉
      signedLog o kind tk (sessionKybers e))

omit [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq C] [SampleableType t.Key] in
theorem mem_sessionKybers {η τ : Type} {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n}
    (e : AKE.UAKE.Env (uakeSim prm H)) (pk : t.PK) (h : pk ∈ sessionKybers e) :
    ∃ ts ∈ e.tSessions, ∃ pq, bobPair (ts.state : BobState t η τ) = some pq ∧ pq.1 = pk := by
  simp only [sessionKybers, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨ts, hts, pq, hpq, rfl⟩ := h
  exact ⟨ts, hts, pq, hpq, rfl⟩

/-- **The win.** On `sigBad`, the forgery of the signature reduction wins the joint game. -/
theorem sigBad_forgery_wins {ideal : Bool} (uk₀ : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hEnc : EncodeSeparated o) (hpin : uk₀.pin = tk.ik.1) (hspk : tk.spk ∈ support o.ecKeys)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hone : kind = .oneTime → tk.lr = none)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hA : AliceOk o ae prm msg hasOPK kind uk₀ x) (hP : PairsDrawn o ae prm msg hasOPK kind x)
    (hs : sigBad kind tk x.1 = true) : winOf o ae prm msg hasOPK kind d tk x.1 = true := by
  obtain ⟨hinjE, hinjP, hdisE, hdisP⟩ := hEnc
  -- Alice's accepted bundle and its checks
  have key : ∃ av B es c,
      aliceView (x.1.challenge.state : AliceState t Msg (KM t)) = some av ∧
      x.1.challenge.transcript.entries = (UMsg.bundle B, c) :: es ∧
      B.identity = tk.ik.1 ∧ o.verify B.identity (o.encodeEC B.signed) B.signedSig = true ∧
      o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true ∧
      av.params.signed = B.signed ∧ av.params.kyber = B.kyber := by
    unfold AliceOk at hA
    unfold sigBad at hs
    split at hA
    · rename_i uk h; rw [h] at hs; cases hs
    all_goals
      rename_i uk av enc g h
      obtain ⟨B, c, es, k, rec, htr, -, ha, -⟩ := hA
      have hok := aliceAccept_map_fst o prm uk₀ B k enc
      rw [ha] at hok
      obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
        aliceTry_ok_facts o prm uk₀ B k enc av (by
          cases h' : aliceTry o prm uk₀ B k enc with
          | error e => rw [h'] at hok; cases hok
          | ok av' => rw [h'] at hok; cases hok; rfl)
      exact ⟨av, B, es, c, by rw [h]; rfl, htr, h1.trans hpin, h2, h3, h4, h5⟩
  obtain ⟨av, B, es, c, hav, htr, hid, h₁, h₂, hsg, hky⟩ := key
  have htb : transcriptBundle x.1.challenge.transcript = some B := by
    simp [transcriptBundle, htr]
  unfold sigBad at hs
  rw [hav] at hs
  simp only [hsg, hky, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
  -- every encoding in the signing log is of a drawn key
  have hlog : ∀ m ∈ signedLog o kind tk (sessionKybers x.1),
      (∃ pq ∈ support o.pqKeys, m = o.encodePQ pq.1 ∧
        ((kind = .oneTime ∧ pq.1 ∈ sessionKybers x.1) ∨ ∃ σ, tk.lr = some (pq, σ))) ∨
        m = o.encodeEC tk.spk.1 := by
    intro m hm
    simp only [signedLog, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · cases kind
      · simp only [List.mem_reverse, List.mem_map] at hm
        obtain ⟨pk, hpk, rfl⟩ := hm
        obtain ⟨ts, hts, pq, hpq, rfl⟩ := mem_sessionKybers prm x.1 pk hpk
        exact Or.inl ⟨pq, hP ts hts pq hpq, rfl, Or.inl ⟨rfl, hpk⟩⟩
      · simp at hm
    · rcases hl : tk.lr with _ | ⟨pq, σ⟩ <;> rw [hl] at hm
      · simp at hm
      · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hm
        exact Or.inl ⟨pq, hlr pq σ hl, hm, Or.inr ⟨σ, rfl⟩⟩
    · exact Or.inr hm
  have hsc : (scrubIk d tk).spk = tk.spk := rfl
  unfold winOf
  simp only [forgery, htb, hsc]
  by_cases hB : B.signed = tk.spk.1
  · have hnp : kyberPublished kind (scrubIk d tk) (sessionKybers x.1) B.kyber = false := by
      rcases hs with h | h
      · exact absurd hB h
      · exact h
    simp only [hB, ne_eq, not_true_eq_false, ↓reduceIte, hnp, Bool.not_false, ← hid, h₂,
      Bool.true_and, decide_eq_true_eq]
    intro hm
    rcases hlog _ hm with ⟨pq, hpq, he, hpub⟩ | he
    · have hk := hinjP pq hpq B.kyber he
      rcases hpub with ⟨rfl, hpub⟩ | ⟨σ, hl⟩
      · simp [kyberPublished, hk, hpub] at hnp
      · cases kind
        · simp [hone rfl] at hl
        · simp [kyberPublished, scrubIk, hl, hk] at hnp
    · exact hdisE _ hspk _ he
  · simp only [ne_eq, hB, not_false_eq_true, ↓reduceIte, ← hid, h₁, Bool.true_and,
      decide_eq_true_eq]
    intro hm
    rcases hlog _ hm with ⟨pq, hpq, he, -⟩ | he
    · exact hdisP pq hpq _ he
    · exact hB (hinjE _ hspk _ he)

/-- The challenge stage of the logged scheme from the empty log, for the long-term inputs
`uk` and `tk`. -/
noncomputable abbrev stageL (ideal : Bool)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (uk : AliceLT t Msg)
    (tk : BobLT t) :=
  (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
    (A.challenge uk none)).run (initE uk, (⟨none, []⟩ : UAKELog t))

/-- `sigBad` in the logged run, as an event of the setup draws and the challenge stage. -/
theorem sigBad_logged (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let x ← loggedRun o ae prm msg hasOPK kind notion A}[sigBad kind x.1.tk x.1.envCh = true] =
      prEvent (o.ecKeys >>= fun ikA => o.ecKeys >>= fun ikB => o.ecKeys >>= fun spk =>
        o.sign ikB.2 (o.encodeEC spk.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        stageL o ae prm msg hasOPK kind (decide (notion = .pq)) A ⟨ikA, ikB.1, msg⟩
          ⟨ikB, spk, σ, lr⟩ >>= fun z =>
        pure (sigBad kind (⟨ikB, spk, σ, lr⟩ : BobLT t) z.2.1 = true)) := by
  unfold loggedRun
  rw [simRun_logged, Erasure.pe_map1]
  have := Split.marginal_logged o ae prm msg hasOPK kind (decide (notion = .pq))
    ⟨A.State, A.challenge, A.post⟩ (fun w => sigBad kind w.1.2 w.1.1 = true)
  refine this.trans ?_
  have hs : ∀ ideal, ((loggedHooks o ae prm msg hasOPK kind ideal).setup.run ⟨none, []⟩) =
      (fun a => (a, (⟨none, []⟩ : UAKELog t))) <$> uakeSetup o msg kind :=
    fun _ => liftM_run_pc _ _
  simp only [chNF, hs, uakeSetup, map_bind, bind_assoc, bind_map_left, pure_bind, map_pure]

theorem sessionKybers_scrub {ideal : Bool} (notion : Notion) (uk : AliceLT t Msg) (d : t.Priv)
    (tk : BobLT t) (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) :
    sessionKybers (envMap (H₂ := sigHooks o ae prm msg hasOPK kind notion uk (scrubIk d tk)) id
      (scrubB d) e) = sessionKybers e := by
  simp only [sessionKybers, envMap, List.filterMap_map]
  congr 1
  funext ts
  simp only [Function.comp_apply, tsMap]
  erw [bobPair_scrubB]

/-- **The stage of the joint game.** For Bob's identity key pair `tk.ik` valid, the verdict of
the joint game after the challenge stage of the signature reduction is `winOf` after the logged
challenge stage. -/
theorem stage_joint (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (valid : EC t → Prop) (hSign : SignReturns o valid)
    (hv : valid tk.ik) :
    Pr{let w ← (simulateQ (compImpl o ae prm msg hasOPK kind notion uk (scrubIk d tk) tk.ik.1
        tk.ik.2) (A.challenge uk none)).run ((initE uk, RedState.init), signedLog o kind tk [])}[
        ((match (forgery o kind (scrubIk d tk) (sessionKybers w.2.1.1)
            w.2.1.1.challenge.transcript).2 with
          | .ok s => o.verify tk.ik.1 (forgery o kind (scrubIk d tk) (sessionKybers w.2.1.1)
              w.2.1.1.challenge.transcript).1 s
          | .error _ => false) &&
          decide ((forgery o kind (scrubIk d tk) (sessionKybers w.2.1.1)
            w.2.1.1.challenge.transcript).1 ∉ w.2.2)) = true] =
      Pr{let z ← stageL o ae prm msg hasOPK kind (decide (notion = .pq)) A uk tk}[
        winOf o ae prm msg hasOPK kind d tk z.2.1 = true] := by
  have h := proj_stage o ae prm msg hasOPK kind notion uk tk d valid hSign hv (A.challenge uk none)
    (initE uk, ⟨none, []⟩) (fun ts hts => by simp [initE] at hts)
  refine ((EvalDistEq.prEvent_eq h _).symm.trans ?_)
  rw [Erasure.pe_map1]
  congr 2
  funext y
  simp only [Prod.map, id, projS, sessionKybers_scrub, winOf]
  rfl

/-- **The advantage** of the signature reduction, as an event of the draws of its setup and of
the logged challenge stage. -/
theorem adv_joint (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (valid : EC t → Prop)
    (hEC : EcKeysValid o valid) (hSign : SignReturns o valid) :
    (sigRed o ae prm msg hasOPK kind notion A).advantage =
      prEvent (o.ecKeys >>= fun k => o.ecKeys >>= fun dummy => o.ecKeys >>= fun ikA =>
        o.ecKeys >>= fun spk => o.sign k.2 (o.encodeEC spk.1) >>= fun σ =>
        lastResortDraw o kind k >>= fun lr =>
        stageL o ae prm msg hasOPK kind (decide (notion = .pq)) A ⟨ikA, k.1, msg⟩
          ⟨k, spk, σ, lr⟩ >>= fun z =>
        pure (winOf o ae prm msg hasOPK kind dummy.2 ⟨k, spk, σ, lr⟩ z.2.1 = true)) := by
  unfold SignatureAlg.JointAdversary.advantage SignatureAlg.jointUnforgeableExp
  simp only [main_joint, bind_assoc, pure_bind, map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun k hk => ?_
  obtain ⟨pk, sk⟩ := k
  refine Experiments.pe_congr _ _ _ fun dummy => ?_
  refine Experiments.pe_congr _ _ _ fun ikA => ?_
  refine Experiments.pe_congr _ _ _ fun spk => ?_
  refine Experiments.pe_congr _ _ _ fun σ => ?_
  refine Experiments.pe_congr _ _ _ fun lr => ?_
  have := stage_joint o ae prm msg hasOPK kind notion A ⟨ikA, pk, msg⟩ ⟨(pk, sk), spk, σ, lr⟩
    dummy.2 valid hSign (hEC _ hk)
  simp only [sigOf, pure_bind] at this ⊢
  rw [bind_pure_comp]
  convert this using 2
  simp only [map_pure, bind_pure_comp]
  rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem lastResortDraw_mem (ik : EC t) (lr : Option (PQ t × Ans t t.Sig))
    (h : lr ∈ support (lastResortDraw o kind ik)) :
    (∀ pq σ, lr = some (pq, σ) → pq ∈ support o.pqKeys) ∧ (kind = .oneTime → lr = none) := by
  cases kind
  · simp only [lastResortDraw, support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  · refine ⟨fun pq σ hl => ?_, fun h => by cases h⟩
    subst hl
    simp only [lastResortDraw] at h
    obtain ⟨pq', hpq', h⟩ := support_bind_exists h
    obtain ⟨σ', -, h⟩ := support_bind_exists h
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; exact hpq'

theorem stageL_inv {ideal : Bool} (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (uk : AliceLT t Msg) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) (z)
    (hz : z ∈ support (stageL o ae prm msg hasOPK kind ideal A uk tk)) :
    AliceOk o ae prm msg hasOPK kind uk z.2 ∧ PairsDrawn o ae prm msg hasOPK kind z.2 := by
  have h0 : AliceOk o ae prm msg hasOPK kind uk (initE (prm := prm)
      (H := loggedHooks o ae prm msg hasOPK kind ideal) uk, (⟨none, []⟩ : UAKELog t)) ∧
      PairsDrawn o ae prm msg hasOPK kind (initE (prm := prm)
        (H := loggedHooks o ae prm msg hasOPK kind ideal) uk, (⟨none, []⟩ : UAKELog t)) :=
    ⟨⟨rfl, rfl, rfl⟩, fun ts hts => by simp [initE] at hts⟩
  exact simulateQ_run_preserves_inv_of_query _
    (fun x => AliceOk o ae prm msg hasOPK kind uk x ∧ PairsDrawn o ae prm msg hasOPK kind x)
    (fun q x hx y hy => ⟨(aliceOk_step o ae prm msg hasOPK kind uk tk q x hx.1 y hy).1,
      pairsDrawn_step o ae prm msg hasOPK kind tk hlr q x hx.2 y hy⟩) _ _ h0 z hz

/-- **The signature bound.** The probability of `sigBad` in the logged run is at most the
advantage of the signature reduction. -/
theorem sigBadProb_le_aux (valid : EC t → Prop) (hEC : EcKeysValid o valid)
    (hSign : SignReturns o valid) (hEnc : EncodeSeparated o) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    sigBadProb o ae prm msg hasOPK kind notion A ≤
      (sigRed o ae prm msg hasOPK kind notion A).advantage.toReal := by
  have hle : Pr{let x ← loggedRun o ae prm msg hasOPK kind notion A}[
      sigBad kind x.1.tk x.1.envCh = true] ≤
        (sigRed o ae prm msg hasOPK kind notion A).advantage := by
    rw [sigBad_logged, adv_joint o ae prm msg hasOPK kind notion A valid hEC hSign,
      prEvent_bind_bind_swap]
    refine prEvent_bind_mono_of_support _ _ _ fun ikB hB => ?_
    rw [← Experiments.pe_const o.ecKeys]
    refine prEvent_bind_mono_of_support _ _ _ fun dummy _ => ?_
    refine prEvent_bind_mono_of_support _ _ _ fun ikA _ => ?_
    refine prEvent_bind_mono_of_support _ _ _ fun spk hspk => ?_
    refine prEvent_bind_mono_of_support _ _ _ fun σ _ => ?_
    refine prEvent_bind_mono_of_support _ _ _ fun lr hlr => ?_
    obtain ⟨hlr1, hlr2⟩ := lastResortDraw_mem o kind ikB lr hlr
    refine prEvent_bind_mono_of_support _ _ _ fun z hz => ?_
    obtain ⟨hA, hP⟩ := stageL_inv o ae prm msg hasOPK kind A _ ⟨ikB, spk, σ, lr⟩ hlr1 z hz
    by_cases hs : sigBad kind (⟨ikB, spk, σ, lr⟩ : BobLT t) z.2.1 = true
    · have hw := sigBad_forgery_wins o ae prm msg hasOPK kind _ ⟨ikB, spk, σ, lr⟩ dummy.2 hEnc rfl
        hspk hlr1 hlr2 z.2 hA hP hs
      simp [hs, hw]
    · simp [hs]
  unfold sigBadProb
  have h1 : (sigRed o ae prm msg hasOPK kind notion A).advantage ≤ 1 := by
    unfold SignatureAlg.JointAdversary.advantage; exact prEvent_le_one _
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top h1) hle

end SigBad

end Protocols.Models.PQXDHGen.UAKE
