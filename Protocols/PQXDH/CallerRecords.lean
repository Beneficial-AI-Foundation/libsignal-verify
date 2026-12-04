/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.State.PreKeyRecords
import Protocols.PQXDH.CallerRefinement

/-!
# The callers' steps with Bob's prekey records

In libsignal, Bob's stores return prekey records, not key pairs. `process_prekey_impl` loads his
signed prekey record, his Kyber prekey record and, when the message names one, his one-time prekey
record, and decodes each with `key_pair` right after its lookup
(`rust/protocol/src/session.rs:134-166`). This file states the callers' steps and the honest run of
`Protocols/PQXDH/CallerSteps.lean` with stores that return these records, in the namespace
`Protocols.PQXDH.StagedRecords`, beside the steps and the run whose stores return key pairs.

`BobStores` returns the three records. `bobStep` is Bob's step of `CallerSteps.lean` with each
lookup of a prekey followed by the extracted `key_pair` of its record, in the order of the Rust:
the signed record is decoded before the Kyber prekey ID is read, the Kyber record is decoded before
the ciphertext is read, and a message without a one-time prekey ID neither looks up nor decodes a
one-time record. A decoder that returns an error makes the step return that error; a decoder that
panics or does not terminate makes the step do so. `honestBobStores` holds the records that the
extracted constructors built from Bob's key pairs. `callerRunWith` is the honest run of
`CallerSteps.lean` with these constructors placed after Alice's run and before Bob's message; it
takes the timestamps `tsS` and `tsK` of the signed and the Kyber prekey record. The constructors
draw no randomness. `storesRep` gives the model's stores for these stores: it decodes each record,
keeps a returned error, and uses `InvalidKeyAgreement` for a decoder that panics or does not
terminate.

The eight theorems are the statements of `CallerSteps.lean` and `CallerRefinement.lean` on these
stores and this run. The statements on the honest run take two hypotheses on Bob's curve25519
prekeys, `hspkC` and `hopkC`: the private key of his signed prekey and of his one-time prekey is
clamped (`ECKeyPairClamped`). By `signedPreKeyRecord_key_pair_new` and
`preKeyRecord_key_pair_new`, decoding a record built from a clamped pair returns that pair. A stored
record whose private bytes are not clamped, which libsignal accepts and clamps when it decodes it,
is outside these statements. The proofs of the eight theorems are deferred; `Protocols/LEDGER.md`
lists them.

`callerFirstMessageRun` adds the first message to this honest run. After both views exist, Alice
encrypts the plaintext `m` with `P.aead` under her key of `syntheticAeadRoles` on her joint key
record, with the associated data of her identity key, Bob's identity key and Bob's Kyber prekey from
her parameter record. Bob decrypts the ciphertext under his key of `syntheticAeadRoles` on his joint
key record, with the associated data of Alice's identity key, his identity key and his Kyber prekey
from his parameter record. `pqxdh_correct_extracted` says that, with a perfectly correct `P.aead`,
Bob recovers `m`, the two joint key records agree and the chain index is `0` with probability at
least `1 - δ`. Its proof is deferred.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH.StagedRecords

open libsignal_protocol.state

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-- The answers of Bob's stores: his identity key pair, and for each ID the signed prekey record,
the Kyber prekey record and the one-time prekey record that the store returns under it, or the
error that the store returns. -/
structure BobStores where
  /-- The answer of Bob's identity store: his identity key pair or an error. -/
  identityKeyPair : Answer IdKeyPair
  /-- The signed prekey record stored under an ID, or an error. -/
  signedPreKey : state.signed_prekey.SignedPreKeyId → Answer state.signed_prekey.SignedPreKeyRecord
  /-- The Kyber prekey record stored under an ID, or an error. -/
  kyberPreKey : state.kyber_prekey.KyberPreKeyId → Answer state.kyber_prekey.KyberPreKeyRecord
  /-- The one-time prekey record stored under an ID, or an error. -/
  preKey : state.prekey.PreKeyId → Answer state.prekey.PreKeyRecord

/-- Bob's honest stores for the bundle `B`: his identity key pair, and under each of the three IDs
that `B` carries the record `spr`, `kpr` or `opr`. Under every other ID, and under the one-time ID
when `B` carries none or `opr` is `none`, a store returns the error for that kind of ID
(`InvalidSignedPreKeyId`, `InvalidKyberPreKeyId` or `InvalidPreKeyId`). In `callerRunWith` the
three records are those that the extracted constructors built from Bob's key pairs. -/
def honestBobStores (c : CallerInputs) (B : state.bundle.PreKeyBundle)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord) : BobStores where
  identityKeyPair := .Ok (identityKeyPairOf c.ikB)
  signedPreKey id := if id = B.ec_signed_pre_key.id then .Ok spr else .Err .InvalidSignedPreKeyId
  kyberPreKey id := if id = B.kyber_pre_key.id then .Ok kpr else .Err .InvalidKyberPreKeyId
  preKey id := match B.pre_key_id, opr with
    | some i, some r => if i = id then .Ok r else .Err .InvalidPreKeyId
    | _, _ => .Err .InvalidPreKeyId

/-- The model's stores for Bob's stores. The identity answer is mapped as in the stores of key
pairs. A prekey answer is the record's decoded key pair: the error of the store, the error that
`key_pair` returned, or the pair. When `key_pair` panics or does not terminate, the model's answer
is the error `InvalidKeyAgreement`; this fallback belongs to the representation only, since
`bobStep` runs the decoder and keeps its fault. -/
def storesRep (s : BobStores) : Protocols.Models.PQXDHGen.Stores codeTypes where
  identity := (answerExcept s.identityKeyPair).map idRep
  signed i := (answerExcept (s.signedPreKey i) >>= fun r =>
    returnedOr (answerExcept <$> state.signed_prekey.GenericSignedPreKey.key_pair.default
      signedRecordInst r) (.error .InvalidKeyAgreement)).map ecRep
  kyber i := (answerExcept (s.kyberPreKey i) >>= fun r =>
    returnedOr (answerExcept <$> state.signed_prekey.GenericSignedPreKey.key_pair.default
      kyberRecordInst r) (.error .InvalidKeyAgreement)).map pqRep
  one i := (answerExcept (s.preKey i) >>= fun r =>
    returnedOr (answerExcept <$> state.prekey.PreKeyRecord.key_pair r)
      (.error .InvalidKeyAgreement)).map ecRep

/-- Bob's steps in `process_prekey` and `process_prekey_impl`, up to and including the responder's
entry point `E.accept`, on the answers `trusted` and `S` of his stores. The steps are those of
`Protocols.PQXDH.bobStep`, except that each prekey lookup returns a record and is followed by the
extracted `key_pair` of that record: the signed prekey record is decoded before the Kyber prekey ID
is read, the Kyber prekey record before the ciphertext is read, and the one-time prekey record,
when the message names one, before the identity store is read. An error that a decoder returned is
the error of the step, and a panic or non-termination of a decoder is one of the run. The result is
`none` for a matching existing session, or the view, or the error that the first failing step or
store returned, with the session record that `reuse_matching_session` returned, and the given
record if that step was not reached. -/
def bobStep (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (trusted : Answer Bool) (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    Result (Except error.SignalProtocolError (Option BobView) × state.session.SessionRecord) :=
  (show CallerM state.session.SessionRecord (Option BobView) from do
    let tr ← liftExcept (answerExcept trusted)
    let v ← liftM (session_core.require_trusted_identity tr addrA)
    let _ ← liftExcept (answerExcept v)
    let reused ← updateFromCall (session_core.reuse_matching_session m)
    if reused then return none
    let v ← liftM (session_core.reject_pre_kyber_version m)
    let _ ← liftExcept (answerExcept v)
    let spr ← liftExcept (answerExcept (S.signedPreKey m.signed_pre_key_id))
    let v ← liftM (state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr)
    let spk ← liftExcept (answerExcept v)
    let v ← liftM (session_core.required_kyber_pre_key_id m)
    let kid ← liftExcept (answerExcept v)
    let kpr ← liftExcept (answerExcept (S.kyberPreKey kid))
    let v ← liftM (state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr)
    let kpk ← liftExcept (answerExcept v)
    let v ← liftM (session_core.required_kyber_ciphertext m)
    let ct ← liftExcept (answerExcept v)
    let opk ← m.pre_key_id.mapM fun i => do
      let opr ← liftExcept (answerExcept (S.preKey i))
      let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
      liftExcept (answerExcept v)
    let ikp ← liftExcept (answerExcept S.identityKeyPair)
    let ik ← liftM (protocol.PreKeySignalMessage.impl.identity_key m)
    let pk ← liftM (protocol.PreKeySignalMessage.impl.base_key m)
    let s ← liftM (BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8 core.clone.CloneGlobal ct)
    let ik1 ← liftM (identity_key.IdentityKeyPair.impl.identity_key ikp)
    let b ← liftM (identity_key.IdentityKey.is_same_account ik1 addrB ik addrA)
    let params ← liftM (pqxdh.RecipientParameters.new ikp spk opk kpk ik pk s b)
    let v ← liftM (E.accept params)
    let hk ← liftExcept (answerExcept v)
    pure (some ⟨params, hk⟩)).run record

/-- `bobStep` without the error and the record: the view, or `none` if a step, a store, a decoder
or the entry point returned an error, or if a matching existing session was found. A panic or
non-termination of any step is one of the run. -/
def bobSteps (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (trusted : Answer Bool) (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) : Result (Option BobView) := do
  let (v, _) ← bobStep E addrA addrB trusted S m record
  pure v.toOption.join

/-- One honest run of the two callers on the entry points `E`, followed by `finish` on the bundle,
Bob's Kyber key pair and the two views. Up to Alice's run it is `Protocols.PQXDH.callerRunWith`.
After Alice's run, Bob builds his three prekey records with the extracted constructors: the signed
prekey record from `c.signedPreKeyId`, the timestamp `tsS`, `c.spkB` and the signature `σ₁`; the
Kyber prekey record from `c.kyberPreKeyId`, the timestamp `tsK`, his Kyber key pair and the
signature `σ₂`; and, when he has a one-time prekey, its record from `c.preKeyId` and that pair.
Bob then runs this file's `bobSteps` on `honestMessage` with the trust answer `true` and the stores
`honestBobStores` that hold these records. The result is `none` when signing returned an error or
either run returned `none`, and `finish` on the run otherwise. A panic or non-termination of a
constructor is one of the run. -/
def callerRunWith {α : Type} (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (finish : state.bundle.PreKeyBundle → PQKeyPair → AliceView Rand → BobView →
      RustOracleComp unifSpec (Option α)) : RustOracleComp unifSpec (Option α) := do
  let spkBytes ← encodeEC c.spkB.public_key
  let sig₁ ← signBytes P c.ikB.private_key spkBytes
  let .Ok σ₁ := sig₁ | return none
  let (pqpkB, sig₂) ← signedKyberPrekey P c.ikB.private_key
  let .Ok σ₂ := sig₂ | return none
  let B := honestBundle c pqpkB σ₁ σ₂
  let R ← (liftM P.coins : RustOracleComp unifSpec Rand)
  let some a ← liftResult (aliceSteps E P.rngInst P.cryptoRngInst c.addrA c.addrB
    (.Ok true) (.Ok (identityKeyPairOf c.ikA)) (.Ok none) B R) | return none
  let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default signedRecordInst
    c.signedPreKeyId tsS c.spkB σ₁)
  let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default kyberRecordInst
    c.kyberPreKeyId tsK pqpkB σ₂)
  let opr ← liftResult (c.opkB.mapM fun k => state.prekey.PreKeyRecord.new c.preKeyId k)
  let m := honestMessage c B a.ekA a.agreement.kyber_ciphertext
  let fresh ← liftResult state.session.SessionRecord.new_fresh
  let some b ← liftResult (bobSteps E c.addrA c.addrB (.Ok true)
    (honestBobStores c B spr kpr opr) m fresh) | return none
  finish B pqpkB a b

/-- One honest run of the two callers on the entry points `E`, with the timestamps `tsS` and `tsK`
of Bob's signed and Kyber prekey records. The result is what the two runs returned, and `none` when
signing returned an error or either run returned `none`. -/
def callerRun (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) :
    RustOracleComp unifSpec (Option (AliceView Rand × BobView)) :=
  callerRunWith P E c tsS tsK fun _ _ a b => pure (some (a, b))

/-- The event that both return keys: both callers' runs reached their entry point and the entry
point returned keys. -/
def callerReturnsKeysExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) : RustOracleComp unifSpec Bool := do
  let out ← callerRun P E c tsS tsK
  pure out.isSome

/-- The joint key-record event: both callers' runs returned keys, the two joint key records are
equal, and the chain index is `0`. -/
def callerJointKeyExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) : RustOracleComp unifSpec Bool := do
  let out ← callerRun P E c tsS tsK
  pure (match out with
    | some (a, b) =>
        decide (JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
          (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
    | none => false)

/-- Bob's step on honest answers, with records in his stores. Suppose `reuse_matching_session`
returns `false` and the same record, the message version is not the pre-Kyber one, his stores
return the records `spr` and `kpr` under the IDs of the message and `key_pair` decodes them to `spk`
and `kp`, the message has a Kyber payload, `to_owned` returns a value on the text of the error for a
missing ciphertext, the lookup of the one-time prekey returns `opr` and `key_pair` decodes it to
`opk` (both absent, or both present), his identity store returns `ikp`, the account check returns
`b`, and the entry point on the parameter record that the step builds returns the keys `hk`. Then,
on the trust answer `true`, the step returns the view with that parameter record and `hk`, and the
same record. The proof is deferred. -/
theorem bobStep_ok (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (ikp : IdKeyPair) (spk : ECKeyPair) (kp : PQKeyPair) (opk : Option ECKeyPair)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord)
    (payload : protocol.KyberPayload) (b : Bool) (hk : HandshakeKeys)
    (hreuse : session_core.reuse_matching_session m record = .ok (.Ok false, record))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hspk : S.signedPreKey m.signed_pre_key_id = .Ok spr)
    (hdsp : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok spk))
    (hpay : m.kyber_payload = some payload)
    (hkp : S.kyberPreKey payload.pre_key_id = .Ok kpr)
    (hdkp : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
      .ok (.Ok kp))
    (hs : ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s)
    (hopk : m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opr)
    (hdop : (match (generalizing := false) opr, opk with
      | none, none => True
      | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
      | _, _ => False))
    (hik : S.identityKeyPair = .Ok ikp)
    (hacct : identity_key.IdentityKey.is_same_account ikp.identity_key addrB m.identity_key
      addrA = .ok b)
    (hacc : E.accept
      { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
        our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
        their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
        their_kyber_ciphertext := payload.ciphertext, self_session := b } = .ok (.Ok hk)) :
    bobStep E addrA addrB (.Ok true) S m record =
      .ok (.ok (some ⟨
        { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
          our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
          their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
          their_kyber_ciphertext := payload.ciphertext, self_session := b }, hk⟩), record) := by
  obtain ⟨s, hs'⟩ := hs
  have h1 : session_core.require_trusted_identity true addrA = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  have hrej := session_core.reject_pre_kyber_version_ok m hv
  have hkid := session_core.required_kyber_pre_key_id_some m payload hpay
  have hct := session_core.required_kyber_ciphertext_some m payload hpay s hs'
  have hmap : ∀ r : state.session.SessionRecord,
      ExceptT.run (show CallerM state.session.SessionRecord (Option ECKeyPair) from
        m.pre_key_id.mapM fun i => do
          let opr ← liftExcept (answerExcept (S.preKey i))
          let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
          liftExcept (answerExcept v)) r = .ok (.ok opk, r) := by
    intro r
    cases hm : m.pre_key_id with
    | none =>
      rw [hm] at hopk
      have hopr : opr = none := by simpa [Option.mapM] using hopk.symm
      subst hopr
      have hopk' : opk = none := by cases opk <;> simp_all
      subst hopk'
      rfl
    | some i =>
      rw [hm] at hopk
      cases hi : S.preKey i with
      | Err e => simp [Option.mapM, hi, answerExcept] at hopk
      | Ok rec =>
        have hopr : opr = some rec := by simpa [Option.mapM, hi, answerExcept] using hopk.symm
        subst hopr
        cases opk with
        | none => exact absurd hdop (by simp)
        | some pair =>
          have hdop' : state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair) := hdop
          have hf : ExceptT.run (show CallerM state.session.SessionRecord ECKeyPair from do
              let opr ← liftExcept (answerExcept (S.preKey i))
              let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
              liftExcept (answerExcept v)) r = .ok (.ok pair, r) := by
            rw [hi]
            simp only [answerExcept]
            rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
              CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hdop' _)]
            exact CallerM.run_liftExcept_ok _ _
          change ExceptT.run ((do
              let opr ← liftExcept (answerExcept (S.preKey i))
              let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
              liftExcept (answerExcept v)) >>= fun a => pure (some a) :
            CallerM state.session.SessionRecord (Option ECKeyPair)) r = _
          rw [CallerM.run_bind_ok _ _ _ _ _ hf, CallerM.run_pure]
  have hident : protocol.PreKeySignalMessage.impl.identity_key m = .ok m.identity_key := rfl
  have hbase : protocol.PreKeySignalMessage.impl.base_key m = .ok m.base_key := rfl
  have hclone := BoxSlice.Insts.CoreCloneClone.clone_u8 payload.ciphertext
  have hikp : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  have hpar : pqxdh.RecipientParameters.new ikp spk opk kp m.identity_key m.base_key
      payload.ciphertext b =
      .ok { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
            our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
            their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
            their_kyber_ciphertext := payload.ciphertext, self_session := b } := rfl
  unfold bobStep
  dsimp only
  simp only [answerExcept] at hmap ⊢
  rw [hspk, hik]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hreuse)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hrej _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hdsp _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hkid _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _)]
  simp only [hkp]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hdkp _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hct _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (hmap _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hident _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hbase _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hclone _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hikp _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hacct _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpar _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hacc _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _), CallerM.run_pure]

/-- **One honest run of the callers, with records in Bob's stores.** The hypotheses are those of
`Protocols.PQXDH.callerSteps_joint_ok`, with the private keys of Bob's signed prekey and of his
one-time prekey clamped. Then Alice's run returns an agreement `a`, Core's `generate` on `R`
returns her base key pair and the state `a.r₁`, encapsulation and decapsulation return the secrets
`ss` and `ss'` as there, and the extracted constructors return the signed prekey record `spr` (on
the timestamp `tsS`), the Kyber prekey record `kpr` (on the timestamp `tsK`) and the optional
one-time prekey record `opr`. On the fresh session record, the message built from Alice's run and
the honest stores that hold these records, Bob's run returns keys `b`, the chain index of his keys
is `0`, and the two joint key records are equal when `ss' = ss`. The proof is deferred. -/
theorem callerSteps_joint_ok (hC : CoreContracts) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (hSigRng : RngTotal rng.rand_core_1RngCoreInst Dom)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (R : Rand)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hpq : PQKeyPairShape pqpkB)
    (hσ₁ : ∃ (s : Slice U8) (r r' : Rand),
      libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₁, r'))
    (hσ₂ : ∃ (s : Slice U8) (r r' : Rand),
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pqpkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₂, r'))
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) (hR : Dom R)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    ∃ (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
      (ss ss' : Slice U8),
    ∃ (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
      (opr : Option state.prekey.PreKeyRecord),
      state.signed_prekey.GenericSignedPreKey.new.default signedRecordInst
        c.signedPreKeyId tsS c.spkB σ₁ = .ok spr ∧
      state.signed_prekey.GenericSignedPreKey.new.default kyberRecordInst
        c.kyberPreKeyId tsK pqpkB σ₂ = .ok kpr ∧
      (c.opkB.mapM fun k => state.prekey.PreKeyRecord.new c.preKeyId k) = .ok opr ∧
      aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
          (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (some a) ∧
      curve.KeyPair.generate rng crng R = .ok (a.ekA, a.r₁) ∧
      kem.KeyPublic.encapsulate crng pqpkB.public_key a.r₁ =
        .ok (.Ok (ss, a.agreement.kyber_ciphertext), a.r') ∧
      kem.KeySecret.decapsulate pqpkB.secret_key a.agreement.kyber_ciphertext = .ok (.Ok ss') ∧
      state.session.SessionRecord.new_fresh = .ok fresh ∧
      bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
          (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
          (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
          fresh = .ok (some b) ∧
      b.keys.chain_key.index = 0#u32 ∧
      (ss' = ss →
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys) := by
  sorry

/-- **Bob's step refines the model's step, on every input.** On the answers of his stores, which
return records, Alice's message and his session record, whenever the code's step returns a value,
the model's step on the representations returns the related value: the error or the view, mapped
by `bobRep`, with the same session record. The model's stores are `storesRep S`, which decode the
records. The proof is deferred. -/
theorem bobStep_refines (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    FaultsOr (bobStep (EntryPoints.extracted : EntryPoints Rand)
        addrA addrB trusted S m record)
      (fun v w => (v.1.map (Option.map bobRep), v.2) = w)
      (Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (answerExcept trusted)
        (storesRep S) (wireRep m) record) := by
  sorry

/-- **The honest run of the callers, with records in Bob's stores, refines the honest run of the
model.** Suppose `P.pqKeygen` draws Kyber1024-shaped pairs and the private keys of Bob's signed
prekey and of his one-time prekey are clamped. On the extracted entry points, the timestamps `tsS`
and `tsK`, and the representation of the inputs `c`, the run `callerRun` refines the model's
`honestRun`, with its returned pair of views mapped by `aliceRep` and `bobRep`. The proof is
deferred. -/
theorem callerRun_refines (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerRun P EntryPoints.extracted c tsS tsK)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
  sorry

/-- **The honest run of the callers, with records in Bob's stores, does not fault.** The
hypotheses are those of `Protocols.PQXDH.callerRun_noFault`, with the private keys of Bob's signed
prekey and of his one-time prekey clamped. Then, for all timestamps `tsS` and `tsK`, the run
`callerRun` on the extracted entry points neither panics nor fails to terminate. The proof is
deferred. -/
theorem callerRun_noFault (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    rustRuntime.prFail (callerRun P EntryPoints.extracted c tsS tsK) = 0 := by
  sorry

/-- **Both callers return keys, with records in Bob's stores.** The hypotheses are those of
`Protocols.PQXDH.callerReturnsKeys_extracted`, with the private keys of Bob's signed prekey and of
his one-time prekey clamped. Then, for all timestamps `tsS` and `tsK`, in the honest run
`callerRun` on the extracted entry points both callers' runs return keys with probability `1`.
The proof is deferred. -/
theorem callerReturnsKeys_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 := by
  sorry

/-- **Joint key-record agreement at the level of the callers, with records in Bob's stores.** The
hypotheses are those of `Protocols.PQXDH.callerJointKeyAgreement_extracted`, with the private keys
of Bob's signed prekey and of his one-time prekey clamped. Then, for all timestamps `tsS` and
`tsK`, in the honest run `callerRun` on the extracted entry points both callers' runs return keys,
the two joint key records agree and the chain index is `0`, with probability at least `1 - δ`. The
proof is deferred. -/
theorem callerJointKeyAgreement_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤
      rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := by
  sorry

/-- **Key agreement of PQXDH on the extracted callers' steps, with records in Bob's stores.** The
hypotheses are those of `Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted`, with the private
keys of Bob's signed prekey and of his one-time prekey clamped. Then, for all timestamps `tsS` and
`tsK` of Bob's signed and Kyber prekey records, both callers return keys with probability `1` in
one honest run on the extracted entry points, and with probability at least `1 - δ` their joint key
records agree and the chain index is `0`. The proof is deferred. -/
theorem pqxdh_keyAgreement_correct_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := by
  sorry

/-! ## The first message -/

/-- The honest run `callerRun` followed by the first message. When both callers' runs returned
views `a` and `b`, Alice encrypts `m` with `P.aead` under her key of `syntheticAeadRoles` on her
joint key record, with the associated data of her identity key, Bob's identity key and Bob's Kyber
prekey from her parameter record. Bob decrypts the ciphertext with `P.aead` under his key of
`syntheticAeadRoles` on his joint key record, with the associated data of Alice's identity key, his
identity key and his Kyber prekey from his parameter record. The result is `none` when the honest
run returned `none`; Alice's view and `none` when decryption returned `none`; and Alice's view with
Bob's view and the decrypted plaintext otherwise. -/
def callerFirstMessageRun (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg) :
    RustOracleComp unifSpec (Option (AliceView Rand × Option (BobView × Msg))) := do
  let some (a, b) ← callerRun P E c tsS tsK | return none
  let adA : ECPub × ECPub × PQPub :=
    (a.params.our_identity_key_pair.identity_key.public_key,
     a.params.their_identity_key.public_key, a.params.their_kyber_pre_key)
  let adB : ECPub × ECPub × PQPub :=
    (b.params.their_identity_key.public_key,
     b.params.our_identity_key_pair.identity_key.public_key,
     b.params.our_kyber_pre_key_pair.public_key)
  let body ← (liftM (P.aead.encrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice adA m) :
    RustOracleComp unifSpec C)
  let recovered := P.aead.decrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice adB body
  return some (a, recovered.map fun m' => (b, m'))

/-- The delivery event of the first message: Bob decrypted the plaintext `m`, the two joint key
records are equal, and the chain index is `0`. -/
def callerFirstMessageExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : Msg) : RustOracleComp unifSpec Bool := do
  let out ← callerFirstMessageRun P E c tsS tsK m
  return match out with
    | some (a, some (b, m')) =>
      decide (m' = m ∧
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
        (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
    | _ => false

/-- **Correctness of the first message of PQXDH on the extracted callers' steps, with records in
Bob's stores.** The hypotheses are those of `pqxdh_keyAgreement_correct_extracted` in this
namespace, with `P.aead` perfectly correct. Then, for all timestamps `tsS` and `tsK` of Bob's
signed and Kyber prekey records and every plaintext `m`, in one honest run on the extracted entry
points followed by the first message, Bob decrypts `m`, the two joint key records agree and the
chain index is `0`, with probability at least `1 - δ`. The proof is deferred. -/
theorem pqxdh_correct_extracted [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} := by
  sorry

end

end Protocols.PQXDH.StagedRecords
