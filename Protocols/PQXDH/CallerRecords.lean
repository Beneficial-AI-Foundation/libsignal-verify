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
is outside these statements.

`callerFirstMessageRun` adds the first message to this honest run. After both views exist, Alice
encrypts the plaintext `m` with `P.aead` under her key of `syntheticAeadRoles` on her joint key
record, with the associated data of her identity key, Bob's identity key and Bob's Kyber prekey from
her parameter record. Bob decrypts the ciphertext under the initiator-message key
`(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice`, the chain key, of his own joint key
record, with the associated data of Alice's identity key, his identity key and his Kyber prekey from
his parameter record. `pqxdh_correct_extracted` says that, with a perfectly correct `P.aead`, Bob
recovers `m`, the two joint key records agree and the chain index is `0` with probability at least
`1 - δ`. `callerRun_ad` says that, whenever the honest run returns two views, the associated data of
Alice and of Bob are the same triple, whose first two coordinates are the identity public keys of
`c`.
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
same record. -/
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

/-- A key pair whose private key holds the bytes `b` is its own update with the private bytes
`b`. -/
private theorem keyPair_update_eq (kp : ECKeyPair) (b : Array U8 32#usize)
    (hb : kp.private_key.key = .DjbPrivateKey b) :
    { kp with private_key := { key := .DjbPrivateKey b } } = kp := by
  obtain ⟨pub, ⟨k⟩⟩ := kp
  simp only at hb
  subst hb
  rfl

/-- **The records of Bob's honest run.** For Bob's clamped signed prekey and one-time prekey and his
Kyber key pair of the Kyber1024 shape, the extracted constructors return the signed prekey record
`spr`, the Kyber prekey record `kpr` and the optional one-time prekey record `opr`, on every
timestamp and signature, and the extracted `key_pair` of each record returns the pair that built
it. The decoder of the signed and of the one-time record clamps the private bytes, which the
clamped premises leave unchanged. -/
private theorem honestRecordWitness (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hpq : PQKeyPairShape pqpkB) :
    ∃ (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
      (opr : Option state.prekey.PreKeyRecord),
      state.signed_prekey.GenericSignedPreKey.new.default signedRecordInst
        c.signedPreKeyId tsS c.spkB σ₁ = .ok spr ∧
      state.signed_prekey.GenericSignedPreKey.new.default kyberRecordInst
        c.kyberPreKeyId tsK pqpkB σ₂ = .ok kpr ∧
      (c.opkB.mapM fun k => state.prekey.PreKeyRecord.new c.preKeyId k) = .ok opr ∧
      state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
        .ok (.Ok c.spkB) ∧
      state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
        .ok (.Ok pqpkB) ∧
      (match (generalizing := false) opr, c.opkB with
        | none, none => True
        | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
        | _, _ => False) := by
  obtain ⟨b, hb, hc⟩ := hspkC
  obtain ⟨spr, hspr, hdspr⟩ := signedPreKeyRecord_key_pair_new c.signedPreKeyId tsS c.spkB σ₁ b b
    hb hc
  rw [keyPair_update_eq c.spkB b hb] at hdspr
  obtain ⟨kpr, hkpr, hdkpr⟩ := kyberPreKeyRecord_key_pair_new c.kyberPreKeyId tsK pqpkB σ₂ hpq
  cases hop : c.opkB with
  | none =>
    refine ⟨spr, kpr, none, hspr, hkpr, by simp [Option.mapM]; rfl, hdspr, hdkpr, ?_⟩
    simp
  | some k =>
    obtain ⟨b', hb', hc'⟩ := hopkC k (by simp [hop])
    obtain ⟨r, hr, hdr⟩ := preKeyRecord_key_pair_new c.preKeyId k b' b' hb' hc'
    rw [keyPair_update_eq k b' hb'] at hdr
    refine ⟨spr, kpr, some r, hspr, hkpr, by simp [Option.mapM, hr, Functor.map], hdspr, hdkpr, ?_⟩
    simpa using hdr

/-- **One honest run of the callers, with records in Bob's stores.** The hypotheses are those of
`Protocols.PQXDH.callerSteps_joint_ok`, with the private keys of Bob's signed prekey and of his
one-time prekey clamped. Then Alice's run returns an agreement `a`, Core's `generate` on `R`
returns her base key pair and the state `a.r₁`, encapsulation and decapsulation return the secrets
`ss` and `ss'` as there, and the extracted constructors return the signed prekey record `spr` (on
the timestamp `tsS`), the Kyber prekey record `kpr` (on the timestamp `tsK`) and the optional
one-time prekey record `opr`. On the fresh session record, the message built from Alice's run and
the honest stores that hold these records, Bob's run returns keys `b`, the chain index of his keys
is `0`, and the two joint key records are equal when `ss' = ss`. -/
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
  obtain ⟨spr, kpr, opr, hnewS, hnewK, hnewO, hDS, hDK, hDO⟩ :=
    honestRecordWitness c tsS tsK pqpkB σ₁ σ₂ hspkC hopkC hpq
  obtain ⟨s₁, q₁, q₁', hs₁, hsig₁⟩ := hσ₁
  obtain ⟨s₂, q₂, q₂', hs₂, hsig₂⟩ := hσ₂
  have hdv₁ : alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).ec_signed_pre_key.signature =
      σ₁ := by
    simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hdv₂ : alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.signature =
      σ₂ := by
    simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hver : session_core.verify_bundle_signatures (honestBundle c pqpkB σ₁ σ₂).identity_key
      (honestBundle c pqpkB σ₁ σ₂) = .ok (.Ok ()) := by
    refine session_core.verify_bundle_signatures_ok _ _ s₁ s₂ hs₁ ?_ hs₂ ?_
    · rw [hdv₁]
      exact hSV crng rng c.ikB.private_key c.ikB.public_key s₁ σ₁ q₁ q₁' hikB hsig₁
    · rw [hdv₂]
      exact hSV crng rng c.ikB.private_key c.ikB.public_key s₂ σ₂ q₂ q₂' hikB hsig₂
  obtain ⟨⟨ekA, r₁⟩, hgen, hekA, hr₁⟩ :=
    exists_ok_of_spec (hG rng crng Dom hRng hSigRng R hR)
  obtain ⟨ss, ct, ss', r', hkA, hkB, henc, hdec, hinit0, hacc0, hidx, hkeq⟩ :=
    honest_run_ok hC H hH rng crng Dom hRng c.ikA c.ikB c.spkB ekA c.opkB pqpkB r₁
      hikA hikB hspkB hekA hopkB hpq hr₁
  obtain ⟨bA, hbA⟩ := hAcctA
  obtain ⟨bB, hbB⟩ := hAcctB
  have hinit := (pqxdh.pqxdh_initiate_self_session rng crng
    { our_identity_key_pair := identityKeyPairOf c.ikA, our_ephemeral_key_pair := ekA
      their_identity_key := identityKeyOf c.ikB, their_signed_pre_key := c.spkB.public_key
      their_one_time_pre_key := c.opkB.map (·.public_key)
      their_ratchet_key := c.spkB.public_key, their_kyber_pre_key := pqpkB.public_key
      self_session := false } bA r₁).trans hinit0
  have hA := aliceStep_ok EntryPoints.extracted rng crng c.addrA c.addrB (identityKeyPairOf c.ikA)
    (honestBundle c pqpkB σ₁ σ₂) R r₁ r' ekA bA ⟨hkA, ct⟩ hver hgen hbA hinit
  obtain ⟨P, hP⟩ : ∃ P : pqxdh.InitiatorParameters,
      aliceStep EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
        (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (.ok ⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩, r') := ⟨_, hA⟩
  have hAsteps : aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
      (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
      .ok (some ⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩) := by
    unfold aliceSteps
    rw [hP]
    simp [pure_tc_eq, Except.toOption]
  obtain ⟨fresh, hfresh⟩ : ∃ fresh, state.session.SessionRecord.new_fresh = .ok fresh :=
    ⟨_, rfl⟩
  have hreuse := session_core.reuse_matching_session_new_fresh
    (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh hfresh
  have hs : ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") =
      .ok s := hC.toOwnedTotal _
  have hspk : (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr).signedPreKey
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct).signed_pre_key_id = .Ok spr := by
    simp [honestBobStores, honestMessage]
  have hkp : (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr).kyberPreKey
      (honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.id = .Ok kpr := by
    simp [honestBobStores]
  have hopk : (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct).pre_key_id.mapM
      (fun i => answerExcept
        ((honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr).preKey i)) = .ok opr := by
    rcases hop : c.opkB with _ | k
    · rw [hop] at hDO
      cases opr with
      | none => simp [honestMessage, honestBundle, Option.mapM, hop]
      | some r => exact absurd hDO (by simp)
    · rw [hop] at hDO
      cases opr with
      | none => exact absurd hDO (by simp)
      | some r =>
        simp [honestMessage, honestBundle, honestBobStores, Option.mapM, answerExcept, hop]
  have hacc := (pqxdh.pqxdh_accept_self_session
    { our_identity_key_pair := identityKeyPairOf c.ikB, our_signed_pre_key_pair := c.spkB
      our_one_time_pre_key_pair := c.opkB, our_kyber_pre_key_pair := pqpkB
      their_identity_key := identityKeyOf c.ikA, their_ephemeral_key := ekA.public_key
      their_kyber_ciphertext := ct, self_session := false } bB).trans hacc0
  have hB := bobStep_ok (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB
    (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
    (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh (identityKeyPairOf c.ikB) c.spkB
    pqpkB c.opkB spr kpr opr ⟨(honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.id, ct⟩ bB hkB hreuse
    hv hspk hDS rfl hkp hDK hs hopk hDO rfl hbB hacc
  obtain ⟨Q, hQ⟩ : ∃ Q : pqxdh.RecipientParameters,
      bobStep (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
        (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
        (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh =
        .ok (.ok (some ⟨Q, hkB⟩), fresh) := ⟨_, hB⟩
  have hBsteps : bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
      (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh = .ok (some ⟨Q, hkB⟩) := by
    unfold bobSteps
    rw [hQ]
    simp [pure_tc_eq, Except.toOption]
  refine ⟨⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩, fresh, ⟨Q, hkB⟩, ss, ss', spr, kpr, opr, hnewS, hnewK,
    hnewO, hAsteps, hgen, henc, hdec, hfresh, hBsteps, hidx, ?_⟩
  intro h
  exact congrArg _ (hkeq h)

/-- A bind of `CallerM` that returns a value: what its first step returned. -/
private theorem recordBind_inv {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β) (s : σ)
    (v : Except error.SignalProtocolError β × σ) (h : (ExceptT.run (x >>= f)) s = .ok v) :
    ∃ r s₁, (ExceptT.run x) s = .ok (r, s₁) ∧
      match r with
      | .ok a => (ExceptT.run (f a)) s₁ = .ok v
      | .error e => v = (.error e, s₁) := by
  rw [ExceptT.run_bind] at h
  change StateT.run (ExceptT.run x >>= _) s = _ at h
  rw [StateT.run_bind] at h
  simp only [bind_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h
  refine ⟨r, s₁, h1, ?_⟩
  cases r with
  | error e =>
    simp [pure_tc_eq] at h2
    exact h2.symm
  | ok a => exact h2

/-- The model's signed prekey for a stored record that `key_pair` decodes to the answer `a`. -/
private theorem storesRep_signed_of (S : BobStores) (i : state.signed_prekey.SignedPreKeyId)
    (spr : state.signed_prekey.SignedPreKeyRecord) (hi : S.signedPreKey i = .Ok spr)
    (a : Answer ECKeyPair)
    (h : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr = .ok a) :
    (storesRep S).signed i = (answerExcept a).map ecRep := by
  simp only [storesRep, hi, answerExcept]
  change Except.map _ (returnedOr (answerExcept <$> _) _) = _
  erw [returnedOr_map_eq_of_ok answerExcept h]
  rfl

/-- The model's Kyber prekey for a stored record that `key_pair` decodes to the answer `a`. -/
private theorem storesRep_kyber_of (S : BobStores) (i : state.kyber_prekey.KyberPreKeyId)
    (kpr : state.kyber_prekey.KyberPreKeyRecord) (hi : S.kyberPreKey i = .Ok kpr)
    (a : Answer PQKeyPair)
    (h : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr = .ok a) :
    (storesRep S).kyber i = (answerExcept a).map pqRep := by
  simp only [storesRep, hi, answerExcept]
  change Except.map _ (returnedOr (answerExcept <$> _) _) = _
  erw [returnedOr_map_eq_of_ok answerExcept h]
  rfl

/-- The model's one-time prekey for a stored record that `key_pair` decodes to the answer `a`. -/
private theorem storesRep_one_of (S : BobStores) (i : state.prekey.PreKeyId)
    (opr : state.prekey.PreKeyRecord) (hi : S.preKey i = .Ok opr) (a : Answer ECKeyPair)
    (h : state.prekey.PreKeyRecord.key_pair opr = .ok a) :
    (storesRep S).one i = (answerExcept a).map ecRep := by
  simp only [storesRep, hi, answerExcept]
  change Except.map _ (returnedOr (answerExcept <$> _) _) = _
  erw [returnedOr_map_eq_of_ok answerExcept h]
  rfl

/-- The one-time prekey step of `bobStep`, on a run that returned: the model's lookup of the
one-time prekey returns the corresponding error, or the corresponding decoded pair and the run
continues on it. -/
private theorem oneStep_inv {σ β : Type} (S : BobStores) (m : protocol.PreKeySignalMessage)
    (f : Option ECKeyPair → CallerM σ β) (s : σ) (v : Except error.SignalProtocolError β × σ)
    (h : ExceptT.run ((show CallerM σ (Option ECKeyPair) from
        m.pre_key_id.mapM fun i => do
          let opr ← liftExcept (answerExcept (S.preKey i))
          let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
          liftExcept (answerExcept v)) >>= f) s = .ok v) :
    (∃ e, (wireRep m).oneId.mapM (storesRep S).one = .error e ∧ v = (.error e, s)) ∨
    (∃ opk, (wireRep m).oneId.mapM (storesRep S).one = .ok (opk.map ecRep) ∧
      ExceptT.run (f opk) s = .ok v) := by
  cases hm : m.pre_key_id with
  | none =>
    right
    refine ⟨none, ?_, ?_⟩
    · change m.pre_key_id.mapM (storesRep S).one = _
      rw [hm]
      rfl
    · rw [hm] at h
      change ExceptT.run ((pure none : CallerM σ (Option ECKeyPair)) >>= f) s = .ok v at h
      rwa [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_pure _ _)] at h
  | some i =>
    rw [hm] at h
    change ExceptT.run (((do
        let opr ← liftExcept (answerExcept (S.preKey i))
        let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
        liftExcept (answerExcept v)) >>= fun a => pure (some a) : CallerM σ (Option ECKeyPair))
      >>= f) s = .ok v at h
    obtain ⟨r, s₁, h1, h2⟩ := recordBind_inv _ _ _ _ h
    obtain ⟨r', s₂, h3, h4⟩ := recordBind_inv _ _ _ _ h1
    have hmo : (wireRep m).oneId.mapM (storesRep S).one =
        (some <$> (storesRep S).one i : Except error.SignalProtocolError _) := by
      change m.pre_key_id.mapM (storesRep S).one = _
      rw [hm]
      rfl
    cases hi : S.preKey i with
    | Err e =>
      rw [hi] at h3
      have h5 := callerM_bind_answer_err _ _ _ _ h3
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      simp only at h4
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      left
      refine ⟨e, ?_, h2⟩
      rw [hmo]
      simp only [storesRep, hi, answerExcept]
      rfl
    | Ok rec =>
      rw [hi] at h3
      have h5 := callerM_bind_answer_ok _ _ _ _ h3
      obtain ⟨a, hkey, h6⟩ := callerM_bind_liftM_inv _ _ _ _ h5
      cases a with
      | Ok pair =>
        simp only [answerExcept] at h6
        rw [CallerM.run_liftExcept_ok] at h6
        simp only [Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        simp only at h4
        have h7 := callerM_run_pure_inv _ _ _ h4
        simp only [Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        right
        refine ⟨some pair, ?_, h2⟩
        rw [hmo, storesRep_one_of S i rec hi (.Ok pair) hkey]
        rfl
      | Err e =>
        simp only [answerExcept] at h6
        have h8 : ExceptT.run
            (liftExcept (Except.error e : Except error.SignalProtocolError ECKeyPair) :
              CallerM σ ECKeyPair) s = .ok (.error e, s) := rfl
        rw [h8] at h6
        simp only [Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        left
        refine ⟨e, ?_, h2⟩
        rw [hmo, storesRep_one_of S i rec hi (.Err e) hkey]
        rfl

/-- **Bob's step refines the model's step, on every input.** On the answers of his stores, which
return records, Alice's message and his session record, whenever the code's step returns a value,
the model's step on the representations returns the related value: the error or the view, mapped
by `bobRep`, with the same session record. The model's stores are `storesRep S`, which decode the
records. -/
theorem bobStep_refines (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    FaultsOr (bobStep (EntryPoints.extracted : EntryPoints Rand)
        addrA addrB trusted S m record)
      (fun v w => (v.1.map (Option.map bobRep), v.2) = w)
      (Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (answerExcept trusted)
        (storesRep S) (wireRep m) record) := by
  intro v hv
  have hE := Protocols.Models.PQXDHGen.bobStep_eq (codeOps P) addrA addrB (answerExcept trusted)
    (storesRep S) (wireRep m) record
  unfold bobStep at hv
  rcases trusted with tr | e
  swap
  · have h0 := callerM_bind_answer_err e _ _ _ hv
    subst h0
    rw [hE]
    rfl
  have h0 := callerM_bind_answer_ok tr _ _ _ hv
  clear hv
  cases tr
  · obtain ⟨rt, hrt, h1⟩ := callerM_bind_liftM_inv _ _ _ _ h0
    clear h0
    simp only [session_core.require_trusted_identity, Bool.false_eq_true, ↓reduceIte,
      bind_eq_ok_iff, Result.ok.injEq] at hrt
    obtain ⟨pa, hpa, rfl⟩ := hrt
    have h2 := callerM_bind_answer_err _ _ _ _ h1
    subst h2
    rw [hE]
    simp only [answerExcept, codeOps_untrusted P addrA pa hpa]
    rfl
  clear hE
  change _ = Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (.ok true) (storesRep S)
    (wireRep m) record
  have h1 : session_core.require_trusted_identity true addrA = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _)] at h0
  have h2 := callerM_bind_answer_ok () _ _ _ h0
  clear h0
  obtain ⟨res, r', hreuse, h3⟩ := callerM_bind_update_inv _ _ _ _ h2
  clear h2
  have hE := Protocols.Models.PQXDHGen.bobStep_eq (codeOps P) addrA addrB (.ok true)
    (storesRep S) (wireRep m) record
  rw [codeOps_reuse P m record r' res hreuse] at hE
  rcases res with reused | e
  swap
  · subst h3
    exact hE.symm
  dsimp only at h3
  cases reused
  swap
  · simp only [↓reduceIte] at h3
    rw [callerM_run_pure_inv _ _ _ h3]
    exact hE.symm
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  obtain ⟨rr, hrr, h4⟩ := callerM_bind_liftM_inv _ _ _ _ h3
  clear h3
  rcases reject_inv m rr hrr with ⟨hver, s, hs, rfl⟩ | ⟨hver, rfl⟩
  · have h5 := callerM_bind_answer_err _ _ _ _ h4
    subst h5
    have hpk : (codeOps P).preKyber (wireRep m).version = true := by
      simp [codeOps, wireRep, hver]
    have hold : (codeOps P).oldVersion = .InvalidMessage protocol.CiphertextMessageType.PreKey s :=
      invalidPreKeyMessage_eq _ _ hs
    rw [hE]
    simp only [answerExcept, hpk, ↓reduceIte, hold]
    rfl
  clear hE
  have h5 := callerM_bind_answer_ok () _ _ _ h4
  clear h4
  have hpk : (codeOps P).preKyber (wireRep m).version = false := by
    simp [codeOps, wireRep, hver]
  have hR : (codeOps P).reuse (wireRep m) record = (.ok false, r') :=
    codeOps_reuse P m record r' (.Ok false) hreuse
  -- signed prekey record, then its decoder
  rcases hsp : S.signedPreKey m.signed_pre_key_id with spr | e
  swap
  · rw [hsp] at h5
    have h6 := callerM_bind_answer_err _ _ _ _ h5
    subst h6
    rw [Protocols.Models.PQXDHGen.bobStep_signedErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk e (by simp only [storesRep, wireRep, hsp]; rfl)]
    rfl
  rw [hsp] at h5
  have h6 := callerM_bind_answer_ok spr _ _ _ h5
  clear h5
  obtain ⟨ds, hds, h6'⟩ := callerM_bind_liftM_inv _ _ _ _ h6
  clear h6
  rcases ds with spk | e
  swap
  · have h6'' := callerM_bind_answer_err _ _ _ _ h6'
    subst h6''
    rw [Protocols.Models.PQXDHGen.bobStep_signedErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk e
      (by rw [show (wireRep m).signedId = m.signed_pre_key_id from rfl,
        storesRep_signed_of S _ spr hsp _ hds]; rfl)]
    rfl
  have h6 := callerM_bind_answer_ok spk _ _ _ h6'
  clear h6'
  have hms : (storesRep S).signed (wireRep m).signedId = .ok (ecRep spk) := by
    rw [show (wireRep m).signedId = m.signed_pre_key_id from rfl,
      storesRep_signed_of S _ spr hsp _ hds]
    rfl
  -- Kyber prekey ID
  obtain ⟨rk, hrk, h7⟩ := callerM_bind_liftM_inv _ _ _ _ h6
  clear h6
  rcases kyberId_inv m rk hrk with ⟨hp, s, hs, rfl⟩ | ⟨pl, hp, rfl⟩
  · have h8 := callerM_bind_answer_err _ _ _ _ h7
    subst h8
    rw [Protocols.Models.PQXDHGen.bobStep_kidErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms (by simp only [wireRep, hp]; rfl)]
    change _ = (Except.error (invalidPreKeyMessage _), r')
    rw [invalidPreKeyMessage_eq _ _ hs]
    rfl
  have h8 := callerM_bind_answer_ok _ _ _ _ h7
  clear h7
  have hpay : (wireRep m).payload = some (pl.pre_key_id, pl.ciphertext) := by
    simp only [wireRep, hp]; rfl
  -- Kyber prekey record, then its decoder
  rcases hkp : S.kyberPreKey pl.pre_key_id with kpr | e
  swap
  · rw [hkp] at h8
    have h9 := callerM_bind_answer_err _ _ _ _ h8
    subst h9
    rw [Protocols.Models.PQXDHGen.bobStep_kyberErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay e (by simp only [storesRep, hkp]; rfl)]
    rfl
  rw [hkp] at h8
  have h9 := callerM_bind_answer_ok kpr _ _ _ h8
  clear h8
  obtain ⟨dk, hdk, h9'⟩ := callerM_bind_liftM_inv _ _ _ _ h9
  clear h9
  rcases dk with kpk | e
  swap
  · have h9'' := callerM_bind_answer_err _ _ _ _ h9'
    subst h9''
    rw [Protocols.Models.PQXDHGen.bobStep_kyberErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay e
      (by rw [storesRep_kyber_of S _ kpr hkp _ hdk]; rfl)]
    rfl
  have h9 := callerM_bind_answer_ok kpk _ _ _ h9'
  clear h9'
  have hmk : (storesRep S).kyber pl.pre_key_id = .ok (pqRep kpk) := by
    rw [storesRep_kyber_of S _ kpr hkp _ hdk]
    rfl
  -- ciphertext
  obtain ⟨rc, hrc, h10⟩ := callerM_bind_liftM_inv _ _ _ _ h9
  clear h9
  rw [ct_inv m pl hp rc hrc] at h10
  have h11 := callerM_bind_answer_ok _ _ _ _ h10
  clear h10
  -- one-time prekey record, then its decoder
  rcases oneStep_inv S m _ r' v h11 with ⟨e, hmo, h12⟩ | ⟨opk, hmo, h12⟩
  · subst h12
    rw [Protocols.Models.PQXDHGen.bobStep_oneErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay _ hmk e hmo]
    rfl
  clear h11
  -- identity
  rcases hik : S.identityKeyPair with ikp | e
  swap
  · rw [hik] at h12
    have h13 := callerM_bind_answer_err _ _ _ _ h12
    subst h13
    rw [Protocols.Models.PQXDHGen.bobStep_identityErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay _ hmk _ hmo e
      (by simp only [storesRep, hik]; rfl)]
    rfl
  rw [hik] at h12
  have h13 := callerM_bind_answer_ok ikp _ _ _ h12
  clear h12
  have hmi : (storesRep S).identity = .ok (idRep ikp) := by simp only [storesRep, hik]; rfl
  have hident : protocol.PreKeySignalMessage.impl.identity_key m = .ok m.identity_key := rfl
  have hbase : protocol.PreKeySignalMessage.impl.base_key m = .ok m.base_key := rfl
  have hclone := BoxSlice.Insts.CoreCloneClone.clone_u8 pl.ciphertext
  have hikp : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hident _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hbase _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hclone _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hikp _)] at h13
  obtain ⟨b, hb, h14⟩ := callerM_bind_liftM_inv _ _ _ _ h13
  clear h13
  have hpar : pqxdh.RecipientParameters.new ikp spk opk kpk m.identity_key m.base_key
      pl.ciphertext b =
      .ok { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
            our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kpk
            their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
            their_kyber_ciphertext := pl.ciphertext, self_session := b } := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpar _)] at h14
  obtain ⟨res, hacc, h15⟩ := callerM_bind_liftM_inv _ _ _ _ h14
  clear h14
  have ha : (codeOps P).account (idRep ikp).1 addrB (wireRep m).identity addrA = .ok b :=
    returnedOr_map_eq_of_ok Except.ok hb
  rw [Protocols.Models.PQXDHGen.bobStep_core (codeOps P) addrA addrB (storesRep S)
    (wireRep m) record r' hR hpk _ hms _ _ hpay _ hmk _ hmo _ hmi b ha]
  set bp : Protocols.Models.PQXDHGen.BParams codeTypes :=
    ⟨idRep ikp, ecRep spk, opk.map ecRep, pqRep kpk, m.identity_key.public_key, m.base_key,
      pl.ciphertext, b⟩ with hbp
  have hcore0 := bobCore_of_accept P
    { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
      our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kpk
      their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
      their_kyber_ciphertext := pl.ciphertext, self_session := b } res hacc
  have hcore : (answerExcept res).map keyRep =
      (Protocols.Models.PQXDHGen.bobCore (codeOps P) bp).map Prod.fst := hcore0
  change _ = ((Protocols.Models.PQXDHGen.bobCore (codeOps P) bp).map
    (fun x => some (⟨bp, x.1⟩ : Protocols.Models.PQXDHGen.BView codeTypes)), r')
  rcases hbc : Protocols.Models.PQXDHGen.bobCore (codeOps P) bp with e' | ⟨keys, km⟩
  · rw [hbc] at hcore
    rcases res with hk | e
    · simp [answerExcept, Except.map] at hcore
    · have h16 := callerM_bind_answer_err _ _ _ _ h15
      subst h16
      simp only [answerExcept, Except.map] at hcore
      injection hcore with hcore
      subst hcore
      rfl
  · rw [hbc] at hcore
    rcases res with hk | e
    · have h16 := callerM_bind_answer_ok hk _ _ _ h15
      rw [callerM_run_pure_inv _ _ _ h16]
      simp only [answerExcept, Except.map] at hcore
      injection hcore with hcore
      subst hcore
      rfl
    · simp [answerExcept, Except.map] at hcore

/-- A draw refines the model that maps `f` over it, along the graph of `f`, and the drawn value is
in the support of the draw. -/
private theorem refines_draw_support {α β : Type} (x : ProbComp α) (f : α → β) :
    Refines (liftM x) (fun a b => a ∈ support x ∧ b = f a) (f <$> x) := by
  unfold Refines
  rw [ExceptT.run_liftM]
  exact OracleComp.ProgramLogic.Relational.relTriple_map
    (OracleComp.ProgramLogic.Relational.relTriple_refl_of_mem_support x fun a ha => ⟨ha, rfl⟩)

/-- The model's stores for Bob's honest stores with the records that the constructors built are the
model's honest stores: the decoder returns the pairs that built the records. -/
private theorem honest_storesRep_records (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (kp : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord)
    (hDS : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok c.spkB))
    (hDK : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
      .ok (.Ok kp))
    (hDO : (match (generalizing := false) opr, c.opkB with
      | none, none => True
      | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
      | _, _ => False)) :
    storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr) =
      Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp) := by
  classical
  have hsig : ∀ i : state.signed_prekey.SignedPreKeyId,
      (storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr)).signed i =
        (Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp)).signed i := by
    intro i
    simp only [Protocols.Models.PQXDHGen.honestStores]
    by_cases h : i = c.signedPreKeyId
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).signedPreKey i =
          .Ok spr := by simp [honestBobStores, honestBundle, h]
      rw [storesRep_signed_of _ i spr hi _ hDS,
        ite_eq_left (show @Eq codeTypes.Id i (inputsRep c).signedId from h)]
      rfl
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).signedPreKey i =
          .Err .InvalidSignedPreKeyId := by simp [honestBobStores, honestBundle, h]
      rw [ite_eq_right (show ¬ @Eq codeTypes.Id i (inputsRep c).signedId from h)]
      simp only [storesRep, hi, answerExcept]
      rfl
  have hky : ∀ i : state.kyber_prekey.KyberPreKeyId,
      (storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr)).kyber i =
        (Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp)).kyber i := by
    intro i
    simp only [Protocols.Models.PQXDHGen.honestStores]
    by_cases h : i = c.kyberPreKeyId
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).kyberPreKey i =
          .Ok kpr := by simp [honestBobStores, honestBundle, h]
      rw [storesRep_kyber_of _ i kpr hi _ hDK,
        ite_eq_left (show @Eq codeTypes.Id i (inputsRep c).kyberId from h)]
      rfl
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).kyberPreKey i =
          .Err .InvalidKyberPreKeyId := by simp [honestBobStores, honestBundle, h]
      rw [ite_eq_right (show ¬ @Eq codeTypes.Id i (inputsRep c).kyberId from h)]
      simp only [storesRep, hi, answerExcept]
      rfl
  have hone : ∀ i : state.prekey.PreKeyId,
      (storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr)).one i =
        (Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp)).one i := by
    intro i
    simp only [Protocols.Models.PQXDHGen.honestStores]
    change _ = if @Eq codeTypes.Id i (inputsRep c).oneId then
        Protocols.Models.PQXDHGen.orError (codeOps P).unknownOne (c.opkB.map ecRep)
      else .error (codeOps P).unknownOne
    rcases hc : c.opkB with _ | k
    · rw [hc] at hDO
      cases opr with
      | some r => exact absurd hDO (by simp)
      | none =>
        have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr none).preKey i =
            .Err .InvalidPreKeyId := by simp [honestBobStores, honestBundle, hc]
        simp only [storesRep, hi, answerExcept]
        by_cases h : @Eq codeTypes.Id i (inputsRep c).oneId
        · rw [ite_eq_left h]
          rfl
        · rw [ite_eq_right h]
          rfl
    · rw [hc] at hDO
      cases opr with
      | none => exact absurd hDO (by simp)
      | some r =>
        by_cases h : i = c.preKeyId
        · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr (some r)).preKey i =
              .Ok r := by simp [honestBobStores, honestBundle, hc, h]
          rw [storesRep_one_of _ i r hi _ hDO,
            ite_eq_left (show @Eq codeTypes.Id i (inputsRep c).oneId from h)]
          rfl
        · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr (some r)).preKey i =
              .Err .InvalidPreKeyId := by
            simp [honestBobStores, honestBundle, hc, Ne.symm h]
          rw [ite_eq_right (show ¬ @Eq codeTypes.Id i (inputsRep c).oneId from h)]
          simp only [storesRep, hi, answerExcept]
          rfl
  change Protocols.Models.PQXDHGen.Stores.mk _ _ _ _ = Protocols.Models.PQXDHGen.Stores.mk _ _ _ _
  congr 1
  · funext i; exact hsig i
  · funext i; exact hky i
  · funext i; exact hone i

/-- **The honest run of the callers, with records in Bob's stores, refines the honest run of the
model.** Suppose `P.pqKeygen` draws Kyber1024-shaped pairs and the private keys of Bob's signed
prekey and of his one-time prekey are clamped. On the extracted entry points, the timestamps `tsS`
and `tsK`, and the representation of the inputs `c`, the run `callerRun` refines the model's
`honestRun`, with its returned pair of views mapped by `aliceRep` and `bobRep`. -/
theorem callerRun_refines (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerRun P EntryPoints.extracted c tsS tsK)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
  unfold callerRun callerRunWith Protocols.Models.PQXDHGen.honestRun
  simp only [encodeEC, signedKyberPrekey, encodeKEM, bind_assoc, pure_bind]
  refine refines_liftResult_bind _ _ _ _ (fun spkBytes hspk => ?_)
  have hEC : (codeOps P).encodeEC (inputsRep c).spk.1 = spkBytes := returnedOr_eq_of_ok hspk
  rw [hEC]
  refine refines_sign_bind P _ _ _ _ _ (fun res => ?_)
  rcases res with σ₁ | e₁
  swap
  · exact refines_pure _ _ _ rfl
  simp only [curveAnswer]
  refine refines_bind _ _ _ _ _ _ (refines_draw_support P.pqKeygen pqRep) ?_
  intro kp pq hpq
  obtain ⟨hmem, rfl⟩ := hpq
  refine refines_liftResult_bind _ _ _ _ (fun kbytes hkb => ?_)
  have hPQ' : (codeOps P).encodePQ (pqRep kp).1 = kbytes := returnedOr_eq_of_ok hkb
  rw [hPQ']
  refine refines_sign_bind P _ _ _ _ _ (fun res => ?_)
  rcases res with σ₂ | e₂
  swap
  · exact refines_pure _ _ _ rfl
  simp only [curveAnswer]
  rw [honest_bundleRep c kp σ₁ σ₂]
  have hA := aliceSteps_refines_dist P c.addrA c.addrB (.Ok true) (.Ok (identityKeyPairOf c.ikA))
    (.Ok none) (honestBundle c kp σ₁ σ₂)
  rw [← bind_assoc]
  refine refines_bind _ _ _ _ _ _ hA ?_
  rintro ao w ⟨⟨v1, v2⟩, rfl, rfl, hek⟩
  rcases v1 with e | a
  · exact refines_pure _ _ _ rfl
  have hek' := hek a rfl
  dsimp only [Except.toOption, Except.map]
  refine refines_liftResult_bind _ _ _ _ (fun spr hspr => ?_)
  refine refines_liftResult_bind _ _ _ _ (fun kpr hkpr => ?_)
  refine refines_liftResult_bind _ _ _ _ (fun opr hopr => ?_)
  obtain ⟨spr', kpr', opr', hnS, hnK, hnO, hDS, hDK, hDO⟩ :=
    honestRecordWitness c tsS tsK kp σ₁ σ₂ hspkC hopkC (hPQ kp hmem)
  rw [hnS, Result.ok.injEq] at hspr
  rw [hnK, Result.ok.injEq] at hkpr
  rw [hnO, Result.ok.injEq] at hopr
  subst hspr hkpr hopr
  rw [show state.session.SessionRecord.new_fresh =
    .ok { current_session := none, previous_sessions := alloc.vec.Vec.new (alloc.vec.Vec U8) }
    from rfl, liftResult_ok, pure_bind]
  refine refines_liftResult_bind _ _ _ _ (fun bo hbo => ?_)
  unfold bobSteps at hbo
  simp only [bind_eq_ok_iff] at hbo
  obtain ⟨⟨w1, w2⟩, hw, hbo⟩ := hbo
  have hbo' : w1.toOption.join = bo := by simpa [pure_tc_eq] using hbo
  subst hbo'
  have hb := bobStep_refines P c.addrA c.addrB (.Ok true) (honestBobStores c
      (honestBundle c kp σ₁ σ₂) spr' kpr' opr')
    (honestMessage c (honestBundle c kp σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
    { current_session := none, previous_sessions := alloc.vec.Vec.new (alloc.vec.Vec U8) }
    (w1, w2) hw
  rw [honest_storesRep_records P c kp σ₁ σ₂ spr' kpr' opr' hDS hDK hDO,
    ← honest_wireRep c kp σ₁ σ₂ a.ekA, hek'] at hb
  have hb1 := congrArg Prod.fst hb
  dsimp only at hb1
  rcases w1 with e | _ | b
  · dsimp only [Except.toOption, Option.join, Option.bind, id]
    split
    · rename_i bv heq
      have h2 := hb1.trans heq
      cases h2
    · exact refines_pure _ _ _ rfl
  · dsimp only [Except.toOption, Option.join, Option.bind, id]
    split
    · rename_i bv heq
      have h2 := hb1.trans heq
      cases h2
    · exact refines_pure _ _ _ rfl
  · dsimp only [Except.toOption, Option.join, Option.bind, id]
    split
    · rename_i bv heq
      have h2 := hb1.trans heq
      injection h2 with h2
      injection h2 with h2
      subst h2
      exact refines_pure _ _ _ rfl
    · rename_i x heq
      exact (heq (bobRep b) hb1.symm).elim

/-- **The honest run of the callers, with records in Bob's stores, does not fault.** The
hypotheses are those of `Protocols.PQXDH.callerRun_noFault`, with the private keys of Bob's signed
prekey and of his one-time prekey clamped. Then, for all timestamps `tsS` and `tsK`, the run
`callerRun` on the extracted entry points neither panics nor fails to terminate. -/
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
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerRun callerRunWith
  simp only [signedKyberPrekey, bind_assoc, pure_bind]
  obtain ⟨s₀, hs₀, -⟩ :=
    exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec c.spkB.public_key)
  refine noError_bind _ _ (noError_liftResult _ s₀ hs₀) ?_
  intro spkBytes hspkBytes
  have hser₁ : libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok spkBytes :=
    (mem_support_liftResult _ _).mp hspkBytes
  refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
  intro sig₁ hsig₁
  cases sig₁ with
  | Err e' => exact noError_pure _
  | Ok σ₁ =>
    obtain ⟨q₁, -, q₁', hcalc₁⟩ := signBytes_support P _ _ _ hsig₁
    refine noError_bind _ _ (noError_liftM _) ?_
    intro kp hkp
    have hpq := hPQ kp (by simpa [ExceptT.support_liftM] using hkp)
    have hlen : kp.public_key.key_data.data.length < Usize.max := by
      obtain ⟨-, -, hl, -⟩ := hpq
      rw [hl]
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;>
        scalar_tac
    obtain ⟨kbytes₀, hkb₀, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key hlen)
    refine noError_bind _ _ (noError_liftResult _ kbytes₀ hkb₀) ?_
    intro kbytes hkbytes
    have hser₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key =
        .ok kbytes := (mem_support_liftResult _ _).mp hkbytes
    refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
    intro sig₂ hsig₂
    cases sig₂ with
    | Err e' => exact noError_pure _
    | Ok σ₂ =>
      obtain ⟨q₂, -, q₂', hcalc₂⟩ := signBytes_support P _ _ _ hsig₂
      refine noError_bind _ _ (noError_liftM _) ?_
      intro R hR
      have hRd : Dom R := hCoins R (by simpa [ExceptT.support_liftM] using hR)
      obtain ⟨a, fresh, b, -, -, spr, kpr, opr, hnewS, hnewK, hnewO, hAlice, -, -, -, hfresh,
          hBob, -, -⟩ :=
        callerSteps_joint_ok hC hSV hG H hH P.rngInst P.cryptoRngInst Dom hRng hSigRng c tsS tsK
          kp σ₁ σ₂ R hikA hikB hspkB hopkB hspkC hopkC hpq ⟨spkBytes, q₁, q₁', hser₁, hcalc₁⟩
          ⟨kbytes, q₂, q₂', hser₂, hcalc₂⟩ hv hRd hAcctA hAcctB
      rw [hAlice]
      simp only [liftResult_ok, pure_bind]
      rw [hnewS]
      simp only [liftResult_ok, pure_bind]
      rw [hnewK]
      simp only [liftResult_ok, pure_bind]
      rw [hnewO]
      simp only [liftResult_ok, pure_bind]
      rw [hfresh]
      simp only [liftResult_ok, pure_bind]
      rw [hBob]
      simp only [liftResult_ok, pure_bind]
      exact noError_pure _

/-- **Both callers return keys, with records in Bob's stores.** The hypotheses are those of
`Protocols.PQXDH.callerReturnsKeys_extracted`, with the private keys of Bob's signed prekey and of
his one-time prekey clamped. Then, for all timestamps `tsS` and `tsK`, in the honest run
`callerRun` on the extracted entry points both callers' runs return keys with probability `1`. -/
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
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, hDec, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_returnsKeys (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) hDec
  have hF := callerRun_noFault P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
    hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC)
    (fun v => v.isSome = true) (fun w => w.isSome = true)
    (by rintro v w rfl; cases v <;> simp)).2
  rw [hM, hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerReturnsKeysExp
  rw [bind_pure_comp, prEvent_map]
  exact le_antisymm (prEvent_le_one _) hT

/-- **Joint key-record agreement at the level of the callers, with records in Bob's stores.** The
hypotheses are those of `Protocols.PQXDH.callerJointKeyAgreement_extracted`, with the private keys
of Bob's signed prekey and of his one-time prekey clamped. Then, for all timestamps `tsS` and
`tsK`, in the honest run `callerRun` on the extracted entry points both callers' runs return keys,
the two joint key records agree and the chain index is `0`, with probability at least `1 - δ`. -/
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
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, -, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_joint (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) δ (code_same_delta P δ hδ)
  have hF := callerRun_noFault P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
    hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC) _
    Protocols.Models.PQXDHGen.joint (by rintro v w rfl; exact callerJoint_iff_joint v)).2
  rw [hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerJointKeyExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

/-- **Key agreement of PQXDH on the extracted callers' steps, with records in Bob's stores.** The
hypotheses are those of `Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted`, with the private
keys of Bob's signed prekey and of his one-time prekey clamped. Then, for all timestamps `tsS` and
`tsK` of Bob's signed and Kyber prekey records, both callers return keys with probability `1` in
one honest run on the extracted entry points, and with probability at least `1 - δ` their joint key
records agree and the chain index is `0`. -/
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
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} :=
  ⟨callerReturnsKeys_extracted P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
      hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB,
    callerJointKeyAgreement_extracted P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
      hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB δ hδ⟩

/-! ## The first message -/

/-- The honest run `callerRun` followed by the first message. When both callers' runs returned
views `a` and `b`, Alice encrypts `m` with `P.aead` under her key of `syntheticAeadRoles` on her
joint key record, with the associated data of her identity key, Bob's identity key and Bob's Kyber
prekey from her parameter record. Bob decrypts the ciphertext with `P.aead` under the
initiator-message key `(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice`, the chain
key, of his own joint key record, with the associated data of Alice's identity key, his identity key
and his Kyber prekey from his parameter record. The result is `none` when the honest run returned
`none`; Alice's view and `none` when decryption returned `none`; and Alice's view with Bob's view
and the decrypted plaintext otherwise. -/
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

/-- A value that the code can return is related, by the relation of the refinement, to a value
that the model can return. -/
private theorem refines_support_ok {α β : Type} {x : RustOracleComp unifSpec α}
    {R : α → β → Prop} {y : ProbComp β} (h : Refines x R y) {a : α}
    (ha : Except.ok a ∈ support x.run) : ∃ b ∈ support y, R a b := by
  have hle := OracleComp.ProgramLogic.Relational.prEvent_le_of_relTriple h
    (p := fun v => v = .ok a) (q := fun b => R a b) (by rintro v b hvb rfl; exact hvb)
  have hpos : 0 < Pr{let v ← x.run}[v = .ok a] := (prEvent_pos_iff _ _).2 ⟨_, ha, rfl⟩
  exact (prEvent_pos_iff _ _).1 (lt_of_lt_of_le hpos hle)

/-- **The associated data of the honest run, with records in Bob's stores.** Suppose `P.pqKeygen`
draws Kyber1024-shaped pairs and the private keys of Bob's signed prekey and of his one-time prekey
are clamped. When the honest run `callerRun` on the extracted entry points returns the views `a` and
`b`, the triple that Alice uses as associated data in `callerFirstMessageRun`, made of her identity
public key, Bob's identity public key and Bob's Kyber prekey from her parameter record, is the
triple that Bob uses, and its first two coordinates are the identity public keys of `c.ikA` and
`c.ikB`. The statement takes no hypothesis on the keys of the two views: it holds even when they
differ. The proof reads the returned pair of views in the model's run through `callerRun_refines`
and applies `Protocols.Models.PQXDHGen.honestRun_ad`. -/
theorem callerRun_ad (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    {a : AliceView Rand} {b : BobView}
    (h : Except.ok (some (a, b)) ∈ support (callerRun P EntryPoints.extracted c tsS tsK).run) :
    (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) =
      (b.params.their_identity_key.public_key,
        b.params.our_identity_key_pair.identity_key.public_key,
        b.params.our_kyber_pre_key_pair.public_key) ∧
    (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) =
      ((identityKeyOf c.ikA).public_key, (identityKeyOf c.ikB).public_key,
        a.params.their_kyber_pre_key) := by
  obtain ⟨w, hw, hrel⟩ := refines_support_ok (callerRun_refines P c tsS tsK hPQ hspkC hopkC) h
  have hw' : some (aliceRep a, bobRep b) ∈
      support (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
    rw [← hrel] at hw
    exact hw
  obtain ⟨h1, h2⟩ := Protocols.Models.PQXDHGen.honestRun_ad (codeOps P) (inputsRep c) hw'
  exact ⟨h1, h2⟩

/-- The delivery run of the first message refines the model's. After the honest run, whose views are
related by `callerRun_refines`, Alice's encryption is the same draw on both sides, under the
corresponding keys and associated data, and Bob's decryption is the same on both sides, so a
decryption that returns `none` leaves Alice's view with `none` even when the keys differ. -/
private theorem callerFirstMessageRun_refines (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerFirstMessageRun P EntryPoints.extracted c tsS tsK m)
      (fun v w => v.map (fun x => (aliceRep x.1, x.2.map fun y => (bobRep y.1, y.2))) = w)
      (Protocols.Models.PQXDHGen.honestFirstMessageRun (codeOps P) P.aead
        Protocols.Models.PQXDHGen.Keys.chain (inputsRep c) m) := by
  unfold callerFirstMessageRun Protocols.Models.PQXDHGen.honestFirstMessageRun
  refine refines_bind _ _ _ _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC) ?_
  intro v w hvw
  rcases v with _ | ⟨a, b⟩
  · subst hvw
    exact refines_pure _ _ _ rfl
  · subst hvw
    dsimp only [Option.map_some]
    unfold Protocols.Models.PQXDHGen.firstMessage
    simp only [map_bind, map_pure]
    have h := refines_draw (P.aead.encrypt
      (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice
      (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) m) id
    rw [id_map] at h
    refine refines_bind _ _ _ _ _ _ h ?_
    intro body body' hb
    subst hb
    refine refines_pure _ _ _ ?_
    simp only [Option.map_some, Option.map_map]
    rfl

/-- The delivery run of the first message does not fault under the hypotheses of
`callerRun_noFault`: the honest run does not, and the encryption is a lifted draw. -/
private theorem callerFirstMessageRun_noFault (P : Params Rand Msg C IdC IdK)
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
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
    rustRuntime.prFail (callerFirstMessageRun P EntryPoints.extracted c tsS tsK m) = 0 := by
  have hnoErr : ∀ e, Except.error e ∉
      support (callerRun P EntryPoints.extracted c tsS tsK).run := by
    have hF := callerRun_noFault P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
      hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
    let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    change rustRuntime.prFail _ = 0 at hF
    rw [probFailure_rustRuntime, prEvent_eq_zero_iff] at hF
    intro e he
    exact hF _ he (by simp [Except.toBool])
  let : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerFirstMessageRun
  refine noError_bind _ _ hnoErr ?_
  intro v _
  rcases v with _ | ⟨a, b⟩
  · exact noError_pure _
  · refine noError_bind _ _ (noError_liftM _) ?_
    intro body _
    exact noError_pure _

/-- The delivery event of the code and the model's `firstMessageDelivered` agree on related
values of the run. -/
private theorem callerFirstMessageRun_delivered_iff [DecidableEq Msg] (m : Msg)
    (v : Option (AliceView Rand × Option (BobView × Msg))) :
    (match v with
      | some (a, some (b, m')) =>
        decide (m' = m ∧
          JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
          (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
      | _ => false) = true ↔
    Protocols.Models.PQXDHGen.firstMessageDelivered m
      (v.map (fun x => (aliceRep x.1, x.2.map fun y => (bobRep y.1, y.2)))) := by
  rcases v with _ | ⟨a, _ | ⟨b, m'⟩⟩
  · simp [Protocols.Models.PQXDHGen.firstMessageDelivered]
  · simp [Protocols.Models.PQXDHGen.firstMessageDelivered]
  · simp only [Option.map_some, Protocols.Models.PQXDHGen.firstMessageDelivered,
      decide_eq_true_eq, aliceRep, bobRep, keyRep_eq_iff, keyRep_index_eq_zero_iff]

/-- **Correctness of the first message of PQXDH on the extracted callers' steps, with records in
Bob's stores.** The hypotheses are those of `pqxdh_keyAgreement_correct_extracted` in this
namespace, with `P.aead` perfectly correct. Then, for all timestamps `tsS` and `tsK` of Bob's
signed and Kyber prekey records and every plaintext `m`, in one honest run on the extracted entry
points followed by the first message, Bob decrypts `m`, the two joint key records agree and the
chain index is `0`, with probability at least `1 - δ`. The proof couples the delivery run with the
model's `honestFirstMessageRun` through `callerFirstMessageRun_refines`, shows that it does not
fault by `callerRun_noFault`, and transfers `Protocols.Models.PQXDHGen.pqxdh_correct` at the
requirements of `code_requirements`. -/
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
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, -, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.pqxdh_correct (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) P.aead hAead
    Protocols.Models.PQXDHGen.Keys.chain m δ (code_same_delta P δ hδ)
  have hF := callerFirstMessageRun_noFault P c tsS tsK m hC hST hSV hG H hH hPQ Dom hRng hSigRng
    hCoins hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
  have hT := (refines_event _ _ _ (callerFirstMessageRun_refines P c tsS tsK m hPQ hspkC hopkC) _
    (Protocols.Models.PQXDHGen.firstMessageDelivered m)
    (by rintro v w rfl; exact callerFirstMessageRun_delivered_iff m v)).2
  rw [hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerFirstMessageExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

end

end Protocols.PQXDH.StagedRecords
