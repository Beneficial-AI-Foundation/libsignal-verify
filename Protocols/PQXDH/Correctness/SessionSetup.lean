/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Ratchet.InitializeInitiatorSession
import Libsignal.Proofs.Protocol.Ratchet.InitializeRecipientSession
import Protocols.PQXDH.Correctness.CallerSteps

/-!
# The session set-up that follows the handshake

After the two entry points return keys, `start_initiator_session` and `start_responder_session` set
up the Double Ratchet: `ratchet::initialize_initiator_session` on Alice's side and
`ratchet::initialize_recipient_session` on Bob's. This file states what the two start steps are on
the values of an observed run of the callers, and defines the experiment `sessionSetupExp` of the
honest run. `sessionSetup_returnsSessions`, which says that both return a session in that run, is
stated in `Protocols/PQXDH/Correctness.lean`.

`callerSteps_setup_eq` is stated on the views of the honest run of
`Protocols/PQXDH/Correctness/CallerSteps.lean`. Given Alice's view `a`, the fresh record and Bob's
view `b` that the steps returned, each start
step on the values of the run is the Double Ratchet set-up applied to the keys that the entry point
returned. Bob's stores return prekey records, which his step decodes with the extracted `key_pair`.
The statement takes the three records `spr`, `kpr` and `opr` that his stores hold, and the three
equations `hds`, `hdk` and `hdo` that say that the decoder returns his input pairs `c.spkB`,
`pqpkB` and `c.opkB` from them. The start of the responder on these input pairs is then the Double
Ratchet set-up on Bob's keys. `callerSteps_setup_eq_all` states the same equation for every input of
the two steps, with two independently quantified conjuncts. The first applies when Alice's step
alone returns keys, and the second when Bob's step alone returns keys. The existential values are
the lookups of the input: Alice's identity key pair is the one that her store answered, and Bob's
records are the ones that his stores returned under the IDs of the message, with the pairs that his
decoder returned from them.

`InitialStateContract` is an assumption on the extracted `spqr::initial_state`, which has no body
in the extraction and which both set-up calls reach. It says that for every parameter record of
version `V1` whose authentication key has at most `Usize.max - 32` bytes, the function returns, and
its result is an `Ok`. It is a hypothesis of `sessionSetup_returnsSessions`, and no constant of the
library states it.
Both set-up calls pass the version `V1` and a 32-byte authentication key.

`createChain_returns` says that `RootKey::create_chain` returns on two valid key pairs, under the
agreement contract and the RFC 5869 contract for the MAC interface `H`. `sessionSetupExp` is the
honest run of the callers, with the timestamps `tsS` and `tsK` of Bob's signed and Kyber prekey
records, followed by the two start steps on the values of the run: Alice's step on her actual view,
and Bob's step on the message of her run. The responder's start runs on Bob's input pairs, his
signed prekey pair `c.spkB`, his optional one-time prekey pair `c.opkB` and his Kyber pair. These
agree with the pairs that his step decoded from his records when the private keys of his signed and
one-time prekeys are clamped and the Kyber pair has the Kyber1024 shape. The experiment returns
whether both start steps returned a session. It draws no further initial state from `P.coins`.
Alice's second key generation is the draw of the ratchet inside `initialize_initiator_session`, on
the generator state that her entry point returned. `sessionSetup_returnsSessions` says that, under
the contracts of the extracted code, honest inputs with clamped signed and one-time prekeys, and
`InitialStateContract`, the experiment returns `true` with probability `1`. The experiment ends
before the `async` stores and Alice's later ID setters. `sessionSetup_returnsSessions` is stated in
`Protocols/PQXDH/Correctness.lean`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

open libsignal_protocol.state

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-- A bind of `CallerM` that returns a value: its first computation returned a value, and the
continuation returned the result from the state that the first one left. -/
private theorem callerM_bind_inv {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β) (s : σ)
    (b : β) (s' : σ) (h : (ExceptT.run (x >>= f)) s = .ok (.ok b, s')) :
    ∃ a s₁, (ExceptT.run x) s = .ok (.ok a, s₁) ∧ (ExceptT.run (f a)) s₁ = .ok (.ok b, s') := by
  rw [ExceptT.run_bind] at h
  change StateT.run (ExceptT.run x >>= _) s = _ at h
  rw [StateT.run_bind] at h
  simp only [bind_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h
  cases r with
  | error e => simp [pure_tc_eq] at h2
  | ok a => exact ⟨a, s₁, h1, h2⟩

/-- A lifted `Result` that returns `a` in `CallerM` returned `a` and left the state. -/
private theorem callerM_liftM_inv {σ α : Type} (x : Result α) (s s₁ : σ) (a : α)
    (h : (ExceptT.run (liftM x : CallerM σ α)) s = .ok (.ok a, s₁)) : x = .ok a ∧ s₁ = s := by
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk] at h
  change (StateT.map Except.ok (StateT.lift x)) s = _ at h
  unfold StateT.map StateT.lift at h
  simp only [bind_tc_eq, bind_eq_ok_iff, pure_tc_eq, Std.bind_assoc] at h
  obtain ⟨a₁, hx, a₂, h2, h3⟩ := h
  simp only [Std.Result.ok.injEq, Prod.mk.injEq, Except.ok.injEq] at h2 h3
  subst h2
  obtain ⟨rfl, rfl⟩ := h3
  exact ⟨hx, rfl⟩

/-- A lifted `Except` that returns `a` in `CallerM` is `Except.ok a` and left the state. -/
private theorem callerM_liftExcept_inv {σ α : Type} (e : Except error.SignalProtocolError α)
    (s s₁ : σ) (a : α)
    (h : (ExceptT.run (liftExcept e : CallerM σ α)) s = .ok (.ok a, s₁)) :
    e = .ok a ∧ s₁ = s := by
  cases e with
  | error e' =>
    change (Result.ok (Except.error e', s) : Result _) = _ at h
    simp at h
  | ok a' =>
    change (Result.ok (Except.ok a', s) : Result _) = _ at h
    simp only [Std.Result.ok.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1], h2.symm⟩

/-- `updateFromCall f` returns `a` with the state `s₁` only when `f` returned `Ok a` and `s₁`. -/
private theorem callerM_updateFromCall_inv {σ α : Type} (f : σ → Result (Answer α × σ))
    (s s₁ : σ) (a : α) (h : (ExceptT.run (updateFromCall f)) s = .ok (.ok a, s₁)) :
    f s = .ok (.Ok a, s₁) := by
  unfold updateFromCall at h
  simp only [ExceptT.run_mk, bind_eq_ok_iff, pure_tc_eq] at h
  obtain ⟨⟨v, s'⟩, hv, hv2⟩ := h
  have hv3 := Std.Result.ok_injective hv2
  rcases v with a' | e
  · simp only [answerExcept, Prod.mk.injEq, Except.ok.injEq] at hv3
    obtain ⟨rfl, rfl⟩ := hv3
    exact hv
  · simp [answerExcept] at hv3

/-- `get` returns the state and leaves it. -/
private theorem callerM_get_inv {σ : Type} (s s₁ s₂ : σ)
    (h : (ExceptT.run (get : CallerM σ σ)) s = .ok (.ok s₂, s₁)) : s₂ = s ∧ s₁ = s := by
  rw [CallerM.run_get] at h
  simp only [Std.Result.ok.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- If Alice's step returned the view `a`, her identity-store answer is a key pair `ik`, and the
extracted `start_initiator_session` on the values of her step is the Double Ratchet set-up on the
record and the agreement of her entry point. -/
private theorem aliceStep_setup (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) (a : AliceView Rand) (s : Rand)
    (h : aliceStep EntryPoints.extracted rng crng addrA addrB trusted ikpA stored B R =
      .ok (.ok a, s)) :
    ∃ ik, ikpA = .Ok ik ∧
      session_core.start_initiator_session rng crng addrA addrB B.identity_key ik a.ekA
          B.ec_signed_pre_key.public_key B.kyber_pre_key.public_key B a.r₁ =
        ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
          a.agreement.keys.chain_key a.agreement.keys.pqr_key
          a.agreement.kyber_ciphertext a.r' := by
  unfold aliceStep at h
  dsimp only at h
  obtain ⟨v0, s0, e0, k0⟩ := callerM_bind_inv _ _ _ _ _ h
  obtain ⟨hv0, rfl⟩ := callerM_liftM_inv _ _ _ _ e0
  obtain ⟨tik, s1, e1, k1⟩ := callerM_bind_inv _ _ _ _ _ k0
  obtain ⟨htik, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e1
  obtain ⟨tr, s2, e2, k2⟩ := callerM_bind_inv _ _ _ _ _ k1
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e2
  obtain ⟨v3, s3, e3, k3⟩ := callerM_bind_inv _ _ _ _ _ k2
  obtain ⟨-, rfl⟩ := callerM_liftM_inv _ _ _ _ e3
  obtain ⟨_, s4, e4, k4⟩ := callerM_bind_inv _ _ _ _ _ k3
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e4
  obtain ⟨v5, s5, e5, k5⟩ := callerM_bind_inv _ _ _ _ _ k4
  obtain ⟨-, rfl⟩ := callerM_liftM_inv _ _ _ _ e5
  obtain ⟨_, s6, e6, k6⟩ := callerM_bind_inv _ _ _ _ _ k5
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e6
  obtain ⟨prev, s7, e7, k7⟩ := callerM_bind_inv _ _ _ _ _ k6
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e7
  obtain ⟨_, s8, e8, k8⟩ := callerM_bind_inv _ _ _ _ _ k7
  obtain ⟨-, rfl⟩ := callerM_liftM_inv _ _ _ _ e8
  obtain ⟨keys, s9, e9, k9⟩ := callerM_bind_inv _ _ _ _ _ k8
  have hch := callerM_updateFromCall_inv _ _ _ _ e9
  obtain ⟨r₁, s10, e10, k10⟩ := callerM_bind_inv _ _ _ _ _ k9
  obtain ⟨rfl, rfl⟩ := callerM_get_inv _ _ _ e10
  obtain ⟨ikp, s11, e11, k11⟩ := callerM_bind_inv _ _ _ _ _ k10
  obtain ⟨hikp, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e11
  obtain ⟨kk, s12, e12, k12⟩ := callerM_bind_inv _ _ _ _ _ k11
  obtain ⟨hkk, rfl⟩ := callerM_liftM_inv _ _ _ _ e12
  obtain ⟨ik, s13, e13, k13⟩ := callerM_bind_inv _ _ _ _ _ k12
  obtain ⟨hik, rfl⟩ := callerM_liftM_inv _ _ _ _ e13
  obtain ⟨b, s14, e14, k14⟩ := callerM_bind_inv _ _ _ _ _ k13
  obtain ⟨hb, rfl⟩ := callerM_liftM_inv _ _ _ _ e14
  obtain ⟨p, s15, e15, k15⟩ := callerM_bind_inv _ _ _ _ _ k14
  obtain ⟨hp, rfl⟩ := callerM_liftM_inv _ _ _ _ e15
  obtain ⟨v16, s16, e16, k16⟩ := callerM_bind_inv _ _ _ _ _ k15
  obtain ⟨hv16, rfl⟩ := callerM_liftM_inv _ _ _ _ e16
  obtain ⟨opk, s17, e17, k17⟩ := callerM_bind_inv _ _ _ _ _ k16
  obtain ⟨hopk, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e17
  obtain ⟨params, s18, e18, k18⟩ := callerM_bind_inv _ _ _ _ _ k17
  obtain ⟨hparams, rfl⟩ := callerM_liftM_inv _ _ _ _ e18
  obtain ⟨ag, s19, e19, k19⟩ := callerM_bind_inv _ _ _ _ _ k18
  have hag := callerM_updateFromCall_inv _ _ _ _ e19
  obtain ⟨r', s20, e20, k20⟩ := callerM_bind_inv _ _ _ _ _ k19
  obtain ⟨rfl, rfl⟩ := callerM_get_inv _ _ _ e20
  rw [CallerM.run_pure] at k20
  have k21 := Std.Result.ok_injective k20
  simp only [Prod.mk.injEq, Except.ok.injEq] at k21
  obtain ⟨rfl, rfl⟩ := k21
  have hv0' : state.bundle.PreKeyBundle.impl.identity_key B = .ok (.Ok B.identity_key) := rfl
  rw [hv0'] at hv0
  have := Std.Result.ok_injective hv0
  subst this
  simp only [answerExcept, Except.ok.injEq] at htik
  subst htik
  have hv16' : state.bundle.PreKeyBundle.impl.pre_key_public B = .ok (.Ok B.pre_key_public) := rfl
  rw [hv16'] at hv16
  have := Std.Result.ok_injective hv16
  subst this
  simp only [answerExcept, Except.ok.injEq] at hopk
  subst hopk
  have hik' : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  rw [hik'] at hik
  have := Std.Result.ok_injective hik
  subst this
  rw [session_core.choose_initiator_keys_eq] at hch
  simp only [bind_eq_ok_iff] at hch
  obtain ⟨⟨kp, r⟩, hgen, hch⟩ := hch
  have hch' := Std.Result.ok_injective hch
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hch'
  obtain ⟨rfl, rfl⟩ := hch'
  rw [kem.Key.clone_eq] at hkk
  have := Std.Result.ok_injective hkk
  subst this
  have hp' := Std.Result.ok_injective hp
  subst hp'
  rcases ikpA with ikp' | e
  · simp only [answerExcept, Except.ok.injEq] at hikp
    subst hikp
    refine ⟨ikp', rfl, ?_⟩
    rw [session_core.start_initiator_session_eq]
    simp only [hb, Std.bind_ok]
    have hpar : params =
        { our_identity_key_pair := ikp', our_ephemeral_key_pair := kp
          their_identity_key := B.identity_key
          their_signed_pre_key := B.ec_signed_pre_key.public_key
          their_one_time_pre_key := B.pre_key_public
          their_ratchet_key := B.ec_signed_pre_key.public_key
          their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } := by
      rcases hk : B.pre_key_public with _ | key <;> rw [hk] at hparams
      · simp only [pure_tc_eq, Result.ok.injEq] at hparams
        rw [← hparams]
      · simp only [pqxdh.InitiatorParameters.set_their_one_time_pre_key, Result.ok.injEq] at hparams
        rw [← hparams]
    rw [← hpar]
    rw [show pqxdh.pqxdh_initiate rng crng params r = _ from hag]
    simp
  · simp [answerExcept] at hikp

/-- An answer whose `Except` form is `Except.ok a` is `Ok a`. -/
private theorem answerExcept_eq_ok {α ε : Type} {x : core.result.Result α ε} {a : α}
    (h : answerExcept x = .ok a) : x = .Ok a := by
  cases x <;> simp_all [answerExcept]

/-- Bob's optional lookup of a one-time prekey record followed by the decoder, run in `CallerM`,
returned `op` and left the state. Then the lookups in `Except` returned an optional record `opr`,
and `opr` and `op` are both absent, or both present with `key_pair` of the record returning the
pair. -/
private theorem callerM_mapM_liftExcept_inv {σ : Type} (S : BobStores)
    (o : Option state.prekey.PreKeyId) (s s₁ : σ) (op : Option ECKeyPair)
    (h : (ExceptT.run (o.mapM fun i => (show CallerM σ ECKeyPair from do
        let opr ← liftExcept (answerExcept (S.preKey i))
        let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
        liftExcept (answerExcept v)))) s = .ok (.ok op, s₁)) :
    ∃ opr, o.mapM (fun i => answerExcept (S.preKey i)) = .ok opr ∧
      (match (generalizing := false) opr, op with
        | none, none => True
        | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
        | _, _ => False) ∧ s₁ = s := by
  cases o with
  | none =>
    simp only [Option.mapM_none] at h ⊢
    rw [CallerM.run_pure] at h
    have h' := Std.Result.ok_injective h
    simp only [Prod.mk.injEq, Except.ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨none, rfl, trivial, rfl⟩
  | some i =>
    simp only [Option.mapM_some] at h ⊢
    rw [map_eq_bind_pure_comp] at h
    obtain ⟨x, s₂, e1, k1⟩ := callerM_bind_inv _ _ _ _ _ h
    obtain ⟨opr, s₃, e2, k2⟩ := callerM_bind_inv _ _ _ _ _ e1
    obtain ⟨hopr, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e2
    obtain ⟨v, s₄, e3, k3⟩ := callerM_bind_inv _ _ _ _ _ k2
    obtain ⟨hv, rfl⟩ := callerM_liftM_inv _ _ _ _ e3
    obtain ⟨hx, rfl⟩ := callerM_liftExcept_inv _ _ _ _ k3
    simp only [Function.comp_apply] at k1
    rw [CallerM.run_pure] at k1
    have h' := Std.Result.ok_injective k1
    simp only [Prod.mk.injEq, Except.ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨some opr, by simp [hopr], ?_, rfl⟩
    change state.prekey.PreKeyRecord.key_pair opr = .ok (.Ok x)
    rw [hv, answerExcept_eq_ok hx]

/-- If Bob's step returned the view `b`, his stores returned the records `spr` and `kpr` under the
IDs of the message and, when the message names one, the one-time record `opr`, the message has a
Kyber payload, `key_pair` decoded each record to the pair that the step used, and the extracted
`start_responder_session` on these pairs is the Double Ratchet set-up on the record and the keys of
his entry point. -/
private theorem bobStep_setup (addrA addrB : libsignal_core.address.ProtocolAddress)
    (trusted : Answer Bool) (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) (b : BobView) (rec' : state.session.SessionRecord)
    (h : bobStep (EntryPoints.extracted : EntryPoints Rand) addrA addrB trusted S m record =
      .ok (.ok (some b), rec')) :
    ∃ ik sp op kp payload spr kpr opr,
      S.identityKeyPair = .Ok ik ∧ S.signedPreKey m.signed_pre_key_id = .Ok spr ∧
      m.kyber_payload = some payload ∧ S.kyberPreKey payload.pre_key_id = .Ok kpr ∧
      m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opr ∧
      state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
        .ok (.Ok sp) ∧
      state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
        .ok (.Ok kp) ∧
      (match (generalizing := false) opr, op with
        | none, none => True
        | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
        | _, _ => False) ∧
      session_core.start_responder_session m addrA addrB ik sp op kp payload.ciphertext =
        ratchet.initialize_recipient_session b.params sp b.keys.root_key b.keys.chain_key
          b.keys.pqr_key := by
  unfold bobStep at h
  dsimp only at h
  obtain ⟨tr, s0, e0, k0⟩ := callerM_bind_inv _ _ _ _ _ h
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e0
  obtain ⟨v1, s1, e1, k1⟩ := callerM_bind_inv _ _ _ _ _ k0
  obtain ⟨-, rfl⟩ := callerM_liftM_inv _ _ _ _ e1
  obtain ⟨_, s2, e2, k2⟩ := callerM_bind_inv _ _ _ _ _ k1
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e2
  obtain ⟨reused, s3, e3, k3⟩ := callerM_bind_inv _ _ _ _ _ k2
  cases reused with
  | true =>
    simp only [ite_true] at k3
    rw [CallerM.run_pure] at k3
    have := Std.Result.ok_injective k3
    simp at this
  | false =>
  simp only [Bool.false_eq_true, ite_false] at k3
  obtain ⟨v4, s4, e4, k4⟩ := callerM_bind_inv _ _ _ _ _ k3
  obtain ⟨-, rfl⟩ := callerM_liftM_inv _ _ _ _ e4
  obtain ⟨_, s5, e5, k5⟩ := callerM_bind_inv _ _ _ _ _ k4
  obtain ⟨-, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e5
  obtain ⟨spr, s6, e6, k6⟩ := callerM_bind_inv _ _ _ _ _ k5
  obtain ⟨hspr, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e6
  obtain ⟨vs, s6a, e6a, k6a⟩ := callerM_bind_inv _ _ _ _ _ k6
  obtain ⟨hdecS, rfl⟩ := callerM_liftM_inv _ _ _ _ e6a
  obtain ⟨spk, s6b, e6b, k6b⟩ := callerM_bind_inv _ _ _ _ _ k6a
  obtain ⟨hspk, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e6b
  obtain ⟨v7, s7, e7, k7⟩ := callerM_bind_inv _ _ _ _ _ k6b
  obtain ⟨hv7, rfl⟩ := callerM_liftM_inv _ _ _ _ e7
  obtain ⟨kid, s8, e8, k8⟩ := callerM_bind_inv _ _ _ _ _ k7
  obtain ⟨hkid, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e8
  obtain ⟨kpr, s8a, e8a, k8a⟩ := callerM_bind_inv _ _ _ _ _ k8
  obtain ⟨hkpr, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e8a
  obtain ⟨vk, s8b, e8b, k8b⟩ := callerM_bind_inv _ _ _ _ _ k8a
  obtain ⟨hdecK, rfl⟩ := callerM_liftM_inv _ _ _ _ e8b
  obtain ⟨kpk, s9, e9, k9⟩ := callerM_bind_inv _ _ _ _ _ k8b
  obtain ⟨hkpk, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e9
  obtain ⟨v10, s10, e10, k10⟩ := callerM_bind_inv _ _ _ _ _ k9
  obtain ⟨hv10, rfl⟩ := callerM_liftM_inv _ _ _ _ e10
  obtain ⟨ct, s11, e11, k11⟩ := callerM_bind_inv _ _ _ _ _ k10
  obtain ⟨hct, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e11
  obtain ⟨opk, s12, e12, k12⟩ := callerM_bind_inv _ _ _ _ _ k11
  obtain ⟨opr, hopr, hdecO, rfl⟩ := callerM_mapM_liftExcept_inv _ _ _ _ _ e12
  obtain ⟨ikp, s13, e13, k13⟩ := callerM_bind_inv _ _ _ _ _ k12
  obtain ⟨hikp, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e13
  obtain ⟨ik, s14, e14, k14⟩ := callerM_bind_inv _ _ _ _ _ k13
  obtain ⟨hik, rfl⟩ := callerM_liftM_inv _ _ _ _ e14
  obtain ⟨pk, s15, e15, k15⟩ := callerM_bind_inv _ _ _ _ _ k14
  obtain ⟨hpk, rfl⟩ := callerM_liftM_inv _ _ _ _ e15
  obtain ⟨sc, s16, e16, k16⟩ := callerM_bind_inv _ _ _ _ _ k15
  obtain ⟨hsc, rfl⟩ := callerM_liftM_inv _ _ _ _ e16
  obtain ⟨ik1, s17, e17, k17⟩ := callerM_bind_inv _ _ _ _ _ k16
  obtain ⟨hik1, rfl⟩ := callerM_liftM_inv _ _ _ _ e17
  obtain ⟨bb, s18, e18, k18⟩ := callerM_bind_inv _ _ _ _ _ k17
  obtain ⟨hbb, rfl⟩ := callerM_liftM_inv _ _ _ _ e18
  obtain ⟨params, s19, e19, k19⟩ := callerM_bind_inv _ _ _ _ _ k18
  obtain ⟨hparams, rfl⟩ := callerM_liftM_inv _ _ _ _ e19
  obtain ⟨v20, s20, e20, k20⟩ := callerM_bind_inv _ _ _ _ _ k19
  obtain ⟨hv20, rfl⟩ := callerM_liftM_inv _ _ _ _ e20
  obtain ⟨hk, s21, e21, k21⟩ := callerM_bind_inv _ _ _ _ _ k20
  obtain ⟨hhk, rfl⟩ := callerM_liftExcept_inv _ _ _ _ e21
  rw [CallerM.run_pure] at k21
  have k22 := Std.Result.ok_injective k21
  simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at k22
  obtain ⟨rfl, rfl⟩ := k22
  have hik' : protocol.PreKeySignalMessage.impl.identity_key m = .ok m.identity_key := rfl
  have hpk' : protocol.PreKeySignalMessage.impl.base_key m = .ok m.base_key := rfl
  have hik1' : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  rw [hik'] at hik
  rw [hpk'] at hpk
  rw [hik1'] at hik1
  rw [BoxSlice.Insts.CoreCloneClone.clone_u8] at hsc
  obtain rfl := Std.Result.ok_injective hik
  obtain rfl := Std.Result.ok_injective hpk
  obtain rfl := Std.Result.ok_injective hik1
  obtain rfl := Std.Result.ok_injective hsc
  obtain rfl := Std.Result.ok_injective hparams
  rcases hpl : m.kyber_payload with _ | payload
  · simp only [session_core.required_kyber_pre_key_id,
      protocol.PreKeySignalMessage.kyber_pre_key_id, core.option.Option.as_ref, hpl,
      core.option.Option.map, bind_ok, bind_eq_ok_iff, Result.ok.injEq] at hv7
    obtain ⟨_, -, rfl⟩ := hv7
    simp [answerExcept] at hkid
  · rw [session_core.required_kyber_pre_key_id_some m payload hpl] at hv7
    obtain rfl := Std.Result.ok_injective hv7
    have hkid' := answerExcept_eq_ok hkid
    simp only [core.result.Result.Ok.injEq] at hkid'
    subst hkid'
    have hv10c := hv10
    unfold session_core.required_kyber_ciphertext at hv10c
    simp only [protocol.PreKeySignalMessage.kyber_ciphertext, hpl, bind_eq_ok_iff]
      at hv10c
    obtain ⟨_, -, str, hs, -⟩ := hv10c
    rw [session_core.required_kyber_ciphertext_some m payload hpl str hs] at hv10
    obtain rfl := Std.Result.ok_injective hv10
    have hct' := answerExcept_eq_ok hct
    simp only [core.result.Result.Ok.injEq] at hct'
    subst hct'
    refine ⟨ikp, spk, opk, kpk, payload, spr, kpr, opr, answerExcept_eq_ok hikp,
      answerExcept_eq_ok hspr, rfl, answerExcept_eq_ok hkpr, hopr, ?_, ?_, hdecO, ?_⟩
    · rw [hdecS, answerExcept_eq_ok hspk]
    · rw [hdecK, answerExcept_eq_ok hkpk]
    rw [session_core.start_responder_session_eq]
    have hacc : pqxdh.pqxdh_accept _ = _ := hv20
    have hhk' := answerExcept_eq_ok hhk
    subst hhk'
    simp only [hbb, Std.bind_ok]
    rw [hacc]
    simp

/-- **The start steps on the values of the honest run.** Suppose that Alice's step returned the
view `a`, that `new_fresh` returned the record `fresh`, and that Bob's step on the message of her
run and on `fresh` returned the view `b`. Then the extracted `start_initiator_session` on the
values of her run is `ratchet::initialize_initiator_session` on the record and the agreement of her
entry point, and the extracted `start_responder_session` on the message is
`ratchet::initialize_recipient_session` on the record and the keys of Bob's entry point. -/
theorem callerSteps_setup_eq (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord)
    (hds : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok c.spkB))
    (hdk : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
      .ok (.Ok pqpkB))
    (hdo : (match (generalizing := false) opr, c.opkB with
      | none, none => True
      | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
      | _, _ => False))
    (ha : aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
      (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R = .ok (some a))
    (hf : state.session.SessionRecord.new_fresh = .ok fresh)
    (hb : bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
      (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
      fresh = .ok (some b)) :
    session_core.start_initiator_session rng crng c.addrA c.addrB (identityKeyOf c.ikB)
        (identityKeyPairOf c.ikA) a.ekA c.spkB.public_key pqpkB.public_key
        (honestBundle c pqpkB σ₁ σ₂) a.r₁ =
      ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
        a.agreement.keys.chain_key a.agreement.keys.pqr_key a.agreement.kyber_ciphertext a.r' ∧
    session_core.start_responder_session
        (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
        c.addrA c.addrB (identityKeyPairOf c.ikB) c.spkB c.opkB pqpkB a.agreement.kyber_ciphertext =
      ratchet.initialize_recipient_session b.params c.spkB b.keys.root_key b.keys.chain_key
        b.keys.pqr_key := by
  have _ := hf
  unfold aliceSteps at ha
  simp only [bind_eq_ok_iff, pure_tc_eq] at ha
  obtain ⟨⟨va, sa⟩, hA, ha2⟩ := ha
  have ha3 := Std.Result.ok_injective ha2
  cases va with
  | error e => simp [Except.toOption] at ha3
  | ok a' =>
  simp only [Except.toOption, Option.some.injEq] at ha3
  subst ha3
  unfold bobSteps at hb
  simp only [bind_eq_ok_iff, pure_tc_eq] at hb
  obtain ⟨⟨vb, sb⟩, hB, hb2⟩ := hb
  have hb3 := Std.Result.ok_injective hb2
  cases vb with
  | error e => simp [Except.toOption] at hb3
  | ok ob =>
  cases ob with
  | none => simp [Except.toOption] at hb3
  | some b' =>
  simp only [Except.toOption, Option.join, Option.bind_some, id, Option.some.injEq] at hb3
  subst hb3
  obtain ⟨ik, hik, hAeq⟩ := aliceStep_setup _ _ _ _ _ _ _ _ _ _ _ hA
  obtain ⟨ikB, sp, op, kp, payload, spr', kpr', opr', hikB, hsp, hpl, hkp, hop, hds', hdk', hdo',
    hBeq⟩ := bobStep_setup _ _ _ _ _ _ _ _ hB
  simp only [core.result.Result.Ok.injEq] at hik
  subst hik
  simp only [honestBobStores, core.result.Result.Ok.injEq] at hikB
  subst hikB
  simp only [honestMessage, Option.some.injEq] at hpl
  subst hpl
  simp only [honestBobStores, honestMessage, ite_true, core.result.Result.Ok.injEq] at hsp hkp
  subst hsp
  subst hkp
  rw [hds] at hds'
  rw [hdk] at hdk'
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hds' hdk'
  subst hds'
  subst hdk'
  rcases hc : c.opkB with _ | k
  · simp only [honestMessage, honestBundle, hc, Option.map_none, Option.mapM_none] at hop
    have h1 : (none : Option state.prekey.PreKeyRecord) = opr' := by injection hop
    subst h1
    cases op with
    | some q => exact False.elim hdo'
    | none => exact ⟨hAeq, hBeq⟩
  · rw [hc] at hdo
    cases opr with
    | none => exact False.elim hdo
    | some r =>
      have hdo2 : state.prekey.PreKeyRecord.key_pair r = .ok (.Ok k) := hdo
      have h1 : some r = opr' := by
        simpa [honestMessage, honestBundle, honestBobStores, hc, Option.mapM_some, answerExcept]
          using hop
      subst h1
      cases op with
      | none => exact False.elim hdo'
      | some q =>
        have hdo3 : state.prekey.PreKeyRecord.key_pair r = .ok (.Ok q) := hdo'
        rw [hdo2] at hdo3
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hdo3
        subst hdo3
        exact ⟨hAeq, hBeq⟩

/-- **The start steps on the values of any run.** For every input, if Alice's step returned the
view `a` with the generator state `s`, then her identity-store answer is a key pair `ik`, and the
extracted `start_initiator_session` on the values of her step is
`ratchet::initialize_initiator_session` on the record and the agreement of her entry point. If
Bob's step returned the view `b` with the
record `rec'`, then his stores returned the records under the IDs of the message, `key_pair`
decoded them to the pairs that the step used, the message has a Kyber payload, and the extracted
`start_responder_session` on these pairs is `ratchet::initialize_recipient_session` on the record
and the keys of his entry point. The two
conjuncts are independent: each applies when its party alone returns keys. -/
theorem callerSteps_setup_eq_all :
    (∀ (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
      (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
      (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
      (B : state.bundle.PreKeyBundle) (R : Rand) (a : AliceView Rand) (s : Rand),
      aliceStep EntryPoints.extracted rng crng addrA addrB trusted ikpA stored B R =
        .ok (.ok a, s) →
      ∃ ik, ikpA = .Ok ik ∧
        session_core.start_initiator_session rng crng addrA addrB B.identity_key ik a.ekA
            B.ec_signed_pre_key.public_key B.kyber_pre_key.public_key B a.r₁ =
          ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
            a.agreement.keys.chain_key a.agreement.keys.pqr_key
            a.agreement.kyber_ciphertext a.r') ∧
    (∀ (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
      (S : BobStores) (m : protocol.PreKeySignalMessage)
      (record : state.session.SessionRecord) (b : BobView) (rec' : state.session.SessionRecord),
      bobStep (EntryPoints.extracted : EntryPoints Rand) addrA addrB trusted S m record =
        .ok (.ok (some b), rec') →
      ∃ ik sp op kp payload spr kpr opr,
        S.identityKeyPair = .Ok ik ∧ S.signedPreKey m.signed_pre_key_id = .Ok spr ∧
        m.kyber_payload = some payload ∧ S.kyberPreKey payload.pre_key_id = .Ok kpr ∧
        m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opr ∧
        state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
          .ok (.Ok sp) ∧
        state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
          .ok (.Ok kp) ∧
        (match (generalizing := false) opr, op with
          | none, none => True
          | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
          | _, _ => False) ∧
        session_core.start_responder_session m addrA addrB ik sp op kp payload.ciphertext =
          ratchet.initialize_recipient_session b.params sp b.keys.root_key b.keys.chain_key
            b.keys.pqr_key) :=
  ⟨fun rng crng addrA addrB trusted ikpA stored B R a s h =>
      aliceStep_setup rng crng addrA addrB trusted ikpA stored B R a s h,
    fun addrA addrB trusted S m record b rec' h =>
      bobStep_setup addrA addrB trusted S m record b rec' h⟩

/-- The honest run of the callers, with the timestamps `tsS` and `tsK` of Bob's signed and Kyber
prekey records, followed by the two start steps on the values of the run. The start of the initiator
runs on Alice's actual base key pair and generator state. The start of the responder runs on the
message of her run and on Bob's input pairs: his signed prekey pair `c.spkB`, his optional one-time
prekey pair `c.opkB` and his Kyber pair. These are the pairs that built his records, and they agree
with the pairs that his step decoded from the records when the private keys of his signed and
one-time prekeys are clamped and the Kyber pair has the Kyber1024 shape. The result is `true` if
both returned a session, and `false` if the run returned nothing or a start returned an error. -/
def sessionSetupExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) : RustOracleComp unifSpec Bool := do
  let out ← callerRunWith P E c tsS tsK fun B pq a _ => do
    let (va, _) ← liftResult (session_core.start_initiator_session P.rngInst P.cryptoRngInst
      c.addrA c.addrB (identityKeyOf c.ikB) (identityKeyPairOf c.ikA)
      a.ekA c.spkB.public_key pq.public_key B a.r₁)
    let .Ok _ := va | return (none : Option Unit)
    let vb ← liftResult (session_core.start_responder_session
      (honestMessage c B a.ekA a.agreement.kyber_ciphertext) c.addrA c.addrB
      (identityKeyPairOf c.ikB) c.spkB c.opkB pq a.agreement.kyber_ciphertext)
    let .Ok _ := vb | return none
    return some ()
  return out.isSome

/-- **Assumption on `spqr::initial_state`.** For every parameter record of version `V1` whose
authentication key has at most `Usize.max - 32` bytes, the extracted function returns, and its
result is an `Ok` holding a byte vector. A returned error of the function does not satisfy it. -/
def InitialStateContract : Prop :=
  ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
    ∃ v : alloc.vec.Vec U8, spqr.initial_state p = .ok (.Ok v)

/-- **`RootKey::create_chain` returns on valid key pairs.** Under the agreement contract and the
RFC 5869 contract for the MAC interface `H`, `create_chain` on a root key, the public key of one
valid key pair and the private key of another returns a root key and a chain key. -/
theorem createChain_returns (hA : AgreementDerived) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (root : ratchet.keys.RootKey) (x y : ECKeyPair)
    (hx : ECKeyPairValid x) (hy : ECKeyPairValid y) :
    ∃ rk ck, ratchet.keys.RootKey.create_chain root y.public_key x.private_key =
      .ok (.Ok (rk, ck)) := by
  obtain ⟨s, hs, hag, -⟩ := agreement_of_valid hA hx hy
  exact ratchet.keys.RootKey.create_chain_ok H hH root y.public_key x.private_key s hs hag

end

end Protocols.PQXDH
