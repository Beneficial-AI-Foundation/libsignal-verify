/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness.KeyAgreement
import Protocols.PQXDH.Correctness.CallerSteps
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.Security.Defs

/-!
# The extracted code as an instance of the PQXDH model with fallible primitives

`codeTypes` and `codeOps P` instantiate the model of `Protocols/Models/PQXDHGen/` with the
extracted code: the carrier types are the extracted types, and each operation is an extracted
function, read through a representation map. A returned `core.result.Result` becomes an answer of
the model (`answerExcept`). The map `returnedOr` reads a computation of `Result` as the value that
it returns, with a fallback value for a panic or non-termination. The fallback is a placeholder in
the instance, and no statement reads it as an error that the code emitted. The code experiments of
`Protocols/PQXDH/Correctness/CallerSteps.lean` run the extracted computations themselves and use no
fallback.

The operational content of two operations is in the instance and not in the model. The account
check `Ops.account` is `IdentityKey::is_same_account`, and the check of an existing session
`Ops.reuse` is `session_core::reuse_matching_session` on the message rebuilt by `wireFrom`. The
model states what it needs of them: `code_requirements` states the fresh-record requirement, which
says that the check of an existing session on the fresh record returns `false` and the same record.
The key derivation has its own specification theorem, `code_derive_spec`, which relates
`Ops.derive` to `kdfSpec`.

Alice's draw is one call. `codeGenerate` runs Core's `KeyPair::generate` on a generator state and
`codeEncaps` runs the Kyber encapsulation on the state that generation returned. `codeAliceDraw`
returns both answers. An encapsulation that returns an error returns a state, which `codeEncaps`
keeps, and the fallback value applies only to a panic or non-termination. `stateAt` gives the
generator state that the code has when Alice's step reaches a given point, so that the refinement
statements can relate the code's returned state to the model's tag `AliceExit`.

The theorems `code_requirements`, `code_derive_spec` and `code_same_delta` state that the instance
meets the requirements of the model under the contracts of the extracted code.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-- The carrier types of the extracted code. The registration ID, the embedded message and the
serialized bytes of Alice's message are the tail of the model's message. -/
def codeTypes : Protocols.Models.PQXDHGen.Types where
  Pub := ECPub
  Priv := ECPriv
  PK := PQPub
  SK := PQPriv
  Bytes := Slice U8
  CT := Slice U8
  Sig := Slice U8
  Key := Key
  Err := error.SignalProtocolError
  Addr := libsignal_core.address.ProtocolAddress
  Id := U32
  Ver := U8
  Record := state.session.SessionRecord
  Tail := U32 × protocol.SignalMessage × Slice U8

/-- A curve25519 key pair as a pair of its public key and its private key. -/
def ecRep (k : ECKeyPair) : ECPub × ECPriv := (k.public_key, k.private_key)

/-- An identity key pair as a pair of the public key and the private key. -/
def idRep (k : IdKeyPair) : ECPub × ECPriv := (k.identity_key.public_key, k.private_key)

/-- A Kyber key pair as a pair of its public key and its secret key. -/
def pqRep (k : PQKeyPair) : PQPub × PQPriv := (k.public_key, k.secret_key)

/-- The model's keys for the keys of a handshake: the root key, the chain key with its index, and
the key of the post-quantum ratchet. -/
def keyRep (k : HandshakeKeys) : Protocols.Models.PQXDHGen.Keys codeTypes :=
  let j := JointKeys.ofHandshakeKeys k
  ⟨j.root, j.chain, j.chainIndex.val, j.pqr⟩

/-- The model's bundle for Bob's bundle. -/
def bundleRep (b : state.bundle.PreKeyBundle) : Protocols.Models.PQXDHGen.Bundle codeTypes :=
  ⟨b.identity_key.public_key, b.ec_signed_pre_key.public_key, b.ec_signed_pre_key.id,
   alloc.vec.Vec.deref b.ec_signed_pre_key.signature, b.kyber_pre_key.public_key,
   b.kyber_pre_key.id, alloc.vec.Vec.deref b.kyber_pre_key.signature,
   b.pre_key_public, b.pre_key_id⟩

/-- The model's message for Alice's message. The Kyber payload is present when the message has one.
The tail holds the registration ID, the embedded message and the serialized bytes. -/
def wireRep (m : protocol.PreKeySignalMessage) : Protocols.Models.PQXDHGen.Wire codeTypes :=
  ⟨m.message_version, m.pre_key_id, m.signed_pre_key_id,
   m.kyber_payload.map (fun p => (p.pre_key_id, p.ciphertext)), m.base_key,
   m.identity_key.public_key, m.registration_id, m.message, m.serialized⟩

/-- Alice's message for the model's message. -/
def wireFrom (m : Protocols.Models.PQXDHGen.Wire codeTypes) : protocol.PreKeySignalMessage where
  message_version := m.version
  registration_id := m.tail.1
  pre_key_id := m.oneId
  signed_pre_key_id := m.signedId
  kyber_payload := m.payload.map fun p => ⟨p.1, p.2⟩
  base_key := m.base
  identity_key := ⟨m.identity⟩
  message := m.tail.2.1
  serialized := m.tail.2.2

/-- The model's inputs for the inputs of the honest run of the callers. -/
def inputsRep (c : CallerInputs) : Protocols.Models.PQXDHGen.Inputs codeTypes :=
  ⟨ecRep c.ikA, ecRep c.ikB, ecRep c.spkB, c.opkB.map ecRep,
   c.addrA, c.addrB, c.signedPreKeyId, c.kyberPreKeyId, c.preKeyId,
   c.messageVersion, c.registrationIdA, c.signalMessage, c.serialized⟩

/-- The model's view for Alice's view. The generator states of the view are not part of the model's
view. -/
def aliceRep (a : AliceView Rand) : Protocols.Models.PQXDHGen.AView codeTypes :=
  let p := a.params
  ⟨⟨idRep p.our_identity_key_pair, ecRep p.our_ephemeral_key_pair,
     p.their_identity_key.public_key, p.their_signed_pre_key, p.their_one_time_pre_key,
     p.their_ratchet_key, p.their_kyber_pre_key, p.self_session⟩,
   keyRep a.agreement.keys, a.agreement.kyber_ciphertext⟩

/-- The model's view for Bob's view. -/
def bobRep (b : BobView) : Protocols.Models.PQXDHGen.BView codeTypes :=
  let p := b.params
  ⟨⟨idRep p.our_identity_key_pair, ecRep p.our_signed_pre_key_pair,
     p.our_one_time_pre_key_pair.map ecRep, pqRep p.our_kyber_pre_key_pair,
     p.their_identity_key.public_key, p.their_ephemeral_key, p.their_kyber_ciphertext,
     p.self_session⟩, keyRep b.keys⟩

/-- The value that a computation of `Result` returns, or `fallback` if it panics or does not
terminate. The instance uses it as a placeholder. -/
def returnedOr {α : Type} (x : Result α) (fallback : α) : α :=
  match x.match with
  | .ok a => a
  | .vis (.fail _) _ => fallback
  | .div => fallback

open libsignal_protocol.state in
/-- The model's stores for Bob's stores. The identity answer is mapped by `idRep`. A prekey answer
is the record's decoded key pair: the error of the store, the error that `key_pair` returned, or
the pair. When `key_pair` panics or does not terminate, the model's answer is the error
`InvalidKeyAgreement`; this fallback belongs to the representation only, since `bobStep` runs the
decoder and keeps its fault. -/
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

/-- The error that the extracted conversion from a curve error returns, or `InvalidKeyAgreement` if
the conversion panics or does not terminate. -/
def curveErr (e : libsignal_core.curve.CurveError) : error.SignalProtocolError :=
  returnedOr (error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e) .InvalidKeyAgreement

/-- A returned `core.result.Result` of Core's curve functions as an answer of the model. -/
def curveAnswer {α : Type} :
    core.result.Result α libsignal_core.curve.CurveError → Except error.SignalProtocolError α
  | .Ok a => .ok a
  | .Err e => .error (curveErr e)

/-- The error that Bob's step raises on a malformed message, with the given text, or
`InvalidKeyAgreement` if building it panics or does not terminate. -/
def invalidPreKeyMessage (s : Str) : error.SignalProtocolError :=
  returnedOr (do
    let text ← Str.Insts.AllocBorrowToOwnedString.to_owned s
    pure (error.SignalProtocolError.InvalidMessage protocol.CiphertextMessageType.PreKey text))
    .InvalidKeyAgreement

/-- Core's `KeyPair::generate` on the generator state `r`: the answer of the model and the state
that the call returned. A panic or non-termination gives the fallback error and the state `r`. -/
def codeGenerate (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (r : Rand) : Protocols.Models.PQXDHGen.Ans codeTypes
      (Protocols.Models.PQXDHGen.EC codeTypes) × Rand :=
  returnedOr (do
    let (k, s) ← curve.KeyPair.generate rng crng r
    pure (Except.ok (ecRep k), s)) (.error .InvalidKeyAgreement, r)

/-- The Kyber encapsulation to `pk` on the generator state `r`: the answer of the model, with the
secret first and the ciphertext second, and the state that the call returned. An encapsulation that
returns an error returns a state, which the result keeps. A panic or non-termination gives the
fallback error and the state `r`. -/
def codeEncaps (crng : rand_core_1.CryptoRng Rand) (pk : PQPub) (r : Rand) :
    Protocols.Models.PQXDHGen.Ans codeTypes (Slice U8 × Slice U8) × Rand :=
  returnedOr (do
    let (v, s) ← kem.KeyPublic.encapsulate crng pk r
    pure (answerExcept v, s)) (.error .InvalidKeyAgreement, r)

/-- Alice's draw on the generator state `r`: the key generation, and then the encapsulation on the
state that generation returned if generation returned a key pair. An error of the generation is
the answer of both. -/
def codeAliceDraw (P : Params Rand Msg C IdC IdK) (pk : PQPub) (r : Rand) :
    Protocols.Models.PQXDHGen.Ans codeTypes (Protocols.Models.PQXDHGen.EC codeTypes) ×
      Protocols.Models.PQXDHGen.Ans codeTypes (Slice U8 × Slice U8) :=
  let (g, s) := codeGenerate P.rngInst P.cryptoRngInst r
  match g with
  | .error e => (.error e, .error e)
  | .ok k => (.ok k, (codeEncaps P.cryptoRngInst pk s).1)

/-- Extracted signing of the message `m` with the private key `sk` on the generator state `r`: the
answer of the model. A panic or non-termination gives the fallback error. -/
def codeSignDraw (P : Params Rand Msg C IdC IdK) (sk : ECPriv) (m : Slice U8) (r : Rand) :
    Protocols.Models.PQXDHGen.Ans codeTypes (Slice U8) :=
  returnedOr (do
    let (v, _) ← curve.PrivateKey.calculate_signature P.cryptoRngInst P.rngInst sk m r
    pure (curveAnswer v)) (.error .InvalidKeyAgreement)

/-- The generator state of the code when Alice's step has reached the given point, on the initial
state `r` and Bob's Kyber key `pk`: `r` at the start, the state that key generation returned after
generation, and the state that the encapsulation returned after the encapsulation. -/
def stateAt (P : Params Rand Msg C IdC IdK) (pk : PQPub) (r : Rand) :
    Protocols.Models.PQXDHGen.AliceExit → Rand
  | .start => r
  | .generated => (codeGenerate P.rngInst P.cryptoRngInst r).2
  | .encapsulated =>
    let (g, s) := codeGenerate P.rngInst P.cryptoRngInst r
    match g with
    | .error _ => s
    | .ok _ => (codeEncaps P.cryptoRngInst pk s).2

/-- The operations of the model, as the extracted code computes them. The draws `sign` and
`aliceDraw` run the extracted functions on a generator state from `P.coins`. -/
def codeOps (P : Params Rand Msg C IdC IdK) : Protocols.Models.PQXDHGen.Ops codeTypes where
  ecKeys := ecRep <$> P.ecKeygen
  pqKeys := pqRep <$> P.pqKeygen
  agree sk pk := returnedOr (curveAnswer <$> curve.PrivateKey.calculate_agreement sk pk)
    (.error .InvalidKeyAgreement)
  canonical pk := returnedOr (libsignal_core.curve.PublicKey.is_canonical pk) false
  encodeEC pk := returnedOr (libsignal_core.curve.PublicKey.serialize pk)
    (alloc.vec.Vec.deref (alloc.vec.Vec.new U8))
  encodePQ pk := returnedOr (kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pk)
    (alloc.vec.Vec.deref (alloc.vec.Vec.new U8))
  verify pk msg σ := returnedOr (libsignal_core.curve.PublicKey.verify_signature pk msg σ) false
  decaps sk ct := returnedOr (answerExcept <$> kem.KeySecret.decapsulate sk ct)
    (.error .InvalidKeyAgreement)
  derive d₁ d₂ d₃ d₄ ss := returnedOr (do
    let km ← kdfInput d₁ d₂ d₃ d₄ ss
    let k ← pqxdh.HandshakeKeys.derive km
    pure (Except.ok (keyRep k))) (.error .InvalidKeyAgreement)
  account x a y b := returnedOr (Except.ok <$> identity_key.IdentityKey.is_same_account
    ⟨x⟩ a ⟨y⟩ b) (.error .InvalidKeyAgreement)
  reuse m record := returnedOr (do
    let (v, record') ← session_core.reuse_matching_session (wireFrom m) record
    pure (answerExcept v, record')) (.error .InvalidKeyAgreement, record)
  fresh := { current_session := none, previous_sessions := alloc.vec.Vec.new (alloc.vec.Vec U8) }
  preKyber (v : U8) := decide (v = protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
  untrusted a := returnedOr (do
    let a' ← libsignal_core.address.ProtocolAddress.Insts.CoreCloneClone.clone a
    pure (error.SignalProtocolError.UntrustedIdentity a')) .InvalidKeyAgreement
  badSignature := .SignatureValidationFailed
  badBase := invalidPreKeyMessage (toStr "incoming base key is invalid")
  oldVersion := invalidPreKeyMessage (toStr "X3DH no longer supported")
  missingKyberId := invalidPreKeyMessage (toStr "missing pq pre-key ID")
  missingCiphertext := invalidPreKeyMessage (toStr "missing pq ciphertext")
  unknownSigned := .InvalidSignedPreKeyId
  unknownKyber := .InvalidKyberPreKeyId
  unknownOne := .InvalidPreKeyId
  sign sk m := codeSignDraw P sk m <$> P.coins
  aliceDraw pk := codeAliceDraw P pk <$> P.coins

/-- `returnedOr` of a computation that returns `a` is `a`. -/
private theorem returnedOr_of_eq_ok {α : Type} {x : Result α} {a fallback : α}
    (h : x = .ok a) : returnedOr x fallback = a := by
  subst h
  rfl

/-- `returnedOr` of the image under `g` of a computation that returns `a` is `g a`. -/
private theorem returnedOr_map_of_eq_ok {α β : Type} (g : α → β) {x : Result α} {a : α}
    {fallback : β} (h : x = .ok a) : returnedOr (g <$> x) fallback = g a := by
  subst h
  rw [← bind_pure_comp, bind_tc_eq, Aeneas.Std.bind_ok, pure_tc_eq]
  rfl

/-- The instance draws Kyber key pairs of the shape that `P.pqKeygen` draws. -/
private theorem code_pqKeysShape (P : Params Rand Msg C IdC IdK)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    Protocols.Models.PQXDHGen.PqKeysShape (codeOps P) (fun k => PQKeyPairShape ⟨k.1, k.2⟩) := by
  intro k hk
  change k ∈ support (pqRep <$> P.pqKeygen) at hk
  rw [support_map] at hk
  obtain ⟨kp, hkp, rfl⟩ := hk
  exact hPQ kp hkp

/-- Under the contract `KyberEncapsBackend` on the Kyber encapsulation backend and `GenerateTotal`,
when both views of the generator are total on `Dom` and the states that `P.coins` can draw are in
`Dom`: on a Kyber1024-shaped key pair, every draw of Alice's base key pair and encapsulation to its
public key returns a valid key pair, a 32-byte secret and a ciphertext made of the byte `8` and 1568
bytes. -/
private theorem code_aliceDrawValid_of_encaps (P : Params Rand Msg C IdC IdK)
    (hEnc : KyberEncapsBackend) (hG : GenerateTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    Protocols.Models.PQXDHGen.AliceDrawValid (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) := by
  intro k hk z hz
  change z ∈ support (codeAliceDraw P k.1 <$> P.coins) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨⟨kp, s⟩, hgen, hpost⟩ :=
    exists_ok_of_spec (hG P.rngInst P.cryptoRngInst Dom hRng hSigRng r (hCoins r hr))
  simp only [WP.uncurry'] at hpost
  obtain ⟨hkp, hs⟩ := hpost
  obtain ⟨ss, ct0, ct, r', henc, hss, hct0, hct⟩ :=
    encapsulate_ok hEnc P.cryptoRngInst Dom hRng k.1 s hk.2.2.1 hs
  refine ⟨ecRep kp, ss, ct, ?_, hkp, hss, ct0, hct0, hct⟩
  have hg : codeGenerate P.rngInst P.cryptoRngInst r = (.ok (ecRep kp), s) :=
    returnedOr_of_eq_ok (by simp [hgen]; rfl)
  have he : codeEncaps P.cryptoRngInst k.1 s = (.ok (ss, ct), r') :=
    returnedOr_of_eq_ok (by simp [henc, answerExcept]; rfl)
  simp only [codeAliceDraw, hg, he]
  rfl

/-- Under `CoreContracts` and `GenerateTotal`, when both views of the generator are total on `Dom`
and the states that `P.coins` can draw are in `Dom`: on a Kyber1024-shaped key pair, every draw of
Alice's base key pair and encapsulation to its public key returns a valid key pair, a 32-byte
secret and a ciphertext made of the byte `8` and 1568 bytes. -/
private theorem code_aliceDrawValid (P : Params Rand Msg C IdC IdK)
    (hC : CoreContracts) (hG : GenerateTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    Protocols.Models.PQXDHGen.AliceDrawValid (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) :=
  code_aliceDrawValid_of_encaps P hC.kyberEncapsBackend hG Dom hRng hSigRng hCoins

/-- On a valid key pair, every draw of the signature returns a signature that verifies. -/
private theorem code_signValid (P : Params Rand Msg C IdC IdK)
    (hST : SignTotal) (hSV : SignVerify)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    Protocols.Models.PQXDHGen.SignValid (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩) := by
  intro k hk m z hz
  change z ∈ support (codeSignDraw P k.2 m <$> P.coins) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨⟨res, r'⟩, hsig, hpost⟩ :=
    exists_ok_of_spec (hST P.cryptoRngInst P.rngInst Dom hRng hSigRng k.2 m r (hCoins r hr))
  simp only [WP.uncurry'] at hpost
  obtain ⟨⟨σ, rfl, -⟩, -⟩ := hpost
  have hv := hSV P.cryptoRngInst P.rngInst k.2 k.1 m σ r r' hk hsig
  refine ⟨σ, ?_, ?_⟩
  · exact returnedOr_of_eq_ok (by simp [hsig, curveAnswer]; rfl)
  · exact returnedOr_of_eq_ok hv

/-- Under the contract `AgreementDerived`, on two valid key pairs, the two agreements of the
instance return the same 32 bytes. -/
private theorem code_agreeSymm_of_agreement (P : Params Rand Msg C IdC IdK)
    (hAgree : AgreementDerived) :
    Protocols.Models.PQXDHGen.AgreeSymm (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun s => s.length = 32) := by
  intro x y hx hy
  obtain ⟨s, hs, h1, h2⟩ := hAgree x.2 y.2 x.1 y.1 hx hy
  exact ⟨s, hs, returnedOr_map_of_eq_ok curveAnswer h1, returnedOr_map_of_eq_ok curveAnswer h2⟩

/-- On two valid key pairs, the two agreements of the instance return the same 32 bytes. -/
private theorem code_agreeSymm (P : Params Rand Msg C IdC IdK) (hC : CoreContracts) :
    Protocols.Models.PQXDHGen.AgreeSymm (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun s => s.length = 32) :=
  code_agreeSymm_of_agreement P hC.agreementDerived

/-- The public key of a valid key pair is canonical for the instance. -/
private theorem code_pubCanonical (P : Params Rand Msg C IdC IdK) (hC : CoreContracts) :
    Protocols.Models.PQXDHGen.PubCanonical (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩) := by
  intro k hk
  exact returnedOr_of_eq_ok (hC.derivedCanonical k.2 k.1 hk)

/-- On a Kyber1024-shaped key pair and a ciphertext made of the byte `8` and 1568 bytes, the
decapsulation of the instance returns a 32-byte secret. -/
private theorem code_decapsReturns (P : Params Rand Msg C IdC IdK) (hC : CoreContracts) :
    Protocols.Models.PQXDHGen.DecapsReturns (codeOps P) (fun k => PQKeyPairShape ⟨k.1, k.2⟩)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val)
      (fun s => s.length = 32) := by
  rintro k ct hk ⟨raw, hraw, hct⟩
  obtain ⟨ss, hdec, hss⟩ :=
    decapsulate_serialized_ok hC.kyberDecaps k.2 ct raw hk.2.2.2 hct hraw
  exact ⟨ss, returnedOr_map_of_eq_ok answerExcept hdec, hss⟩

/-- On 32-byte inputs, the key derivation of the instance returns keys with chain index `0`. -/
private theorem code_deriveReturns (P : Params Rand Msg C IdC IdK) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) :
    Protocols.Models.PQXDHGen.DeriveReturns (codeOps P) (fun s => s.length = 32) := by
  intro d1 d2 d3 d4 ss h1 h2 h3 h4 hss
  obtain ⟨km, hk, hkm, hder, hidx⟩ := kdfInput_derive_ok H hH d1 d2 d3 ss d4 h1 h2 h3 h4 hss
  refine ⟨keyRep hk, returnedOr_of_eq_ok (by simp [hkm, hder]; rfl), ?_⟩
  simp [keyRep, JointKeys.ofHandshakeKeys, hidx]

/-- The check of an existing session of the instance returns `false` and the fresh record on the
fresh record. -/
private theorem code_freshNoReuse (P : Params Rand Msg C IdC IdK) :
    Protocols.Models.PQXDHGen.FreshNoReuse (codeOps P) := by
  intro m
  have h := session_core.reuse_matching_session_new_fresh (wireFrom m) _ rfl
  refine returnedOr_of_eq_ok ?_
  simp only [codeOps]
  rw [h]
  simp [answerExcept]
  rfl

/-- The bytes that `kdfInput` assembles from 32-byte arrays are `kdfInputBytes`. -/
private theorem kdfInputSliceBytes_to_slice (d1 d2 d3 : Key) (d4 : Option Key) (ss : Key) :
    kdfInputSliceBytes d1.to_slice d2.to_slice d3.to_slice (d4.map (·.to_slice)) ss.to_slice =
      kdfInputBytes d1 d2 d3 d4 ss := by
  rcases d4 with _ | d <;> simp [kdfInputSliceBytes, kdfInputBytes]

/-- An event of a draw lifted from `ProbComp` has the probability that it has in `ProbComp`. -/
private theorem prEvent_liftM_eq {α : Type} (mx : ProbComp α) (q : α → Prop) :
    Pr{let x ← (liftM mx : RustOracleComp unifSpec α)}[q x] = Pr{let x ← mx}[q x] := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, ExceptT.evalDist_liftM]

/-- Lifting a draw from `ProbComp` preserves sequencing. -/
private theorem liftM_bind_eq {α β : Type} (mx : ProbComp α) (g : α → ProbComp β) :
    (liftM (mx >>= g) : RustOracleComp unifSpec β) =
      (liftM mx : RustOracleComp unifSpec α) >>= fun a => liftM (g a) :=
  liftM_bind mx g

/-- Lifting a draw from `ProbComp` commutes with a map. -/
private theorem liftM_map_eq {α β : Type} (f : α → β) (mx : ProbComp α) :
    (liftM (f <$> mx) : RustOracleComp unifSpec β) =
      f <$> (liftM mx : RustOracleComp unifSpec α) :=
  liftM_map f mx

/-- A bound on the event after every value that an extracted computation returns bounds the event
after the lifted computation: a panic or non-termination has no output. -/
private theorem prEvent_liftResult_bind_le {α β : Type} (x : Result α)
    (f : α → RustOracleComp unifSpec β) (q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ a, x = .ok a → Pr{let y ← f a}[q y] ≤ ε) :
    Pr{let y ← liftResult x >>= f}[q y] ≤ ε :=
  prEvent_bind_le_of_forall_le_of_support _ _ _ fun a ha =>
    h a ((mem_support_liftResult x a).1 ha)

/-- **The instance meets the requirements of the model.** Under the contracts of the extracted
code, and with valid curve25519 key pairs, Kyber1024-shaped key pairs, 32-byte secrets and
ciphertexts made of the byte `8` followed by 1568 bytes as the predicates of the requirements,
`codeOps P` has the shape of the Kyber key pairs that `P.pqKeygen` draws, valid draws of
`aliceDraw`, signatures that verify, symmetric agreement, canonical public keys, a decapsulation
that returns a 32-byte secret on every Kyber1024-shaped key pair and every ciphertext of that form,
key derivation that returns keys with chain index `0`, and the fresh-record requirement on the
check of an existing session. -/
theorem code_requirements (P : Params Rand Msg C IdC IdK)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    let o := codeOps P
    Protocols.Models.PQXDHGen.PqKeysShape o (fun k => PQKeyPairShape ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.AliceDrawValid o (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) ∧
    Protocols.Models.PQXDHGen.SignValid o (fun k => ECKeyPairValid ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.AgreeSymm o (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.PubCanonical o (fun k => ECKeyPairValid ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.DecapsReturns o (fun k => PQKeyPairShape ⟨k.1, k.2⟩)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val)
      (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.DeriveReturns o (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.FreshNoReuse o :=
  ⟨code_pqKeysShape P hPQ, code_aliceDrawValid P hC hG Dom hRng hSigRng hCoins,
    code_signValid P hST hSV Dom hRng hSigRng hCoins, code_agreeSymm P hC,
    code_pubCanonical P hC, code_decapsReturns P hC, code_deriveReturns P H hH,
    code_freshNoReuse P⟩

/-- **What Alice's path requires of the instance.** Under the contracts `AgreementDerived` and
`KyberEncapsBackend`, the HKDF contract for the MAC interface `H`, the signing and
signature-completeness contracts and `GenerateTotal`, when `P.pqKeygen` draws Kyber1024-shaped pairs
and both views of the generator are total on `Dom`, which contains every state that `P.coins` can
draw: `codeOps P` has the shape of the Kyber key pairs that `P.pqKeygen` draws, valid draws of
`aliceDraw`, signatures that verify, symmetric agreement and key derivation that returns keys with
chain index `0`. These are the first four and the seventh requirement of `code_requirements`, and
the statement takes no contract on decapsulation. -/
theorem code_alice_requirements (P : Params Rand Msg C IdC IdK)
    (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    let o := codeOps P
    Protocols.Models.PQXDHGen.PqKeysShape o (fun k => PQKeyPairShape ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.AliceDrawValid o (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) ∧
    Protocols.Models.PQXDHGen.SignValid o (fun k => ECKeyPairValid ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.AgreeSymm o (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.DeriveReturns o (fun s => s.length = 32) :=
  ⟨code_pqKeysShape P hPQ, code_aliceDrawValid_of_encaps P hEnc hG Dom hRng hSigRng hCoins,
    code_signValid P hST hSV Dom hRng hSigRng hCoins, code_agreeSymm_of_agreement P hAgree,
    code_deriveReturns P H hH⟩

/-- **The key derivation of the instance.** Under the HKDF contract for the MAC interface `H`, the
key derivation of `codeOps P` is `kdfSpec H` on the keys that `Array.to_slice` encodes, with chain
index `0`. -/
theorem code_derive_spec (P : Params Rand Msg C IdC IdK) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) :
    Protocols.Models.PQXDHGen.DeriveSpec (codeOps P) (κ := Key)
      (fun k => Aeneas.Std.Array.to_slice k) (kdfSpec H) := by
  intro d1 d2 d3 d4 ss
  obtain ⟨inp, hinp, hval, hlen⟩ := exists_ok_of_spec (kdfInput_fixed_spec d1 d2 d3 d4 ss)
  have hl : inp.length + 64 < 2 ^ 61 := by rw [hlen]; split <;> omega
  obtain ⟨keys, hder, hroot, hchain, hidx, hpqr⟩ :=
    exists_ok_of_spec (pqxdh.HandshakeKeys.derive_spec H hH inp hl)
  rw [hval, kdfInputSliceBytes_to_slice] at hroot hchain hpqr
  have hlab : pqxdh.HandshakeKeys.pqxdhKdfLabel = kdfLabel := rfl
  rw [hlab] at hroot hchain hpqr
  have h96 := crypto.hkdfExpand96_length H
    (crypto.hkdfExtract H none (kdfInputBytes d1 d2 d3 d4 ss)) kdfLabel
  refine returnedOr_of_eq_ok ?_
  beta_reduce
  erw [hinp]
  rw [Aeneas.Std.bind_ok, hder, Aeneas.Std.bind_ok, pure_tc_eq]
  simp only [keyRep, JointKeys.ofHandshakeKeys, rootKeyBytes, chainKeyBytes, pqrKeyBytes,
    Result.ok.injEq, Except.ok.injEq, hidx]
  congr 1
  · refine Aeneas.Std.Array.ext _ _ ?_
    rw [hroot]
    simp [kdfSpec, kdfOfBytes, List.slice, crypto.hkdfSha256Okm96]
  · refine Aeneas.Std.Array.ext _ _ ?_
    rw [hchain]
    simp [kdfSpec, kdfOfBytes, List.slice, crypto.hkdfSha256Okm96]
  · refine Aeneas.Std.Array.ext _ _ ?_
    rw [hpqr]
    simp [kdfSpec, kdfOfBytes, List.slice, crypto.hkdfSha256Okm96, h96]

/-- **Kyber `δ`-correctness of the instance.** If the extracted Kyber operations have correctness
error at most `δ`, with encapsulation on the state that Alice's key generation returns, then
`codeOps P` meets the Kyber `δ`-correctness requirement of the model with the same `δ`. The KEM
behind the premise returns the ciphertext before the secret, and the extracted encapsulation and
`codeAliceDraw` return the secret before the ciphertext. A fault in generation, encapsulation or
decapsulation cannot give a successful Boolean result. -/
theorem code_same_delta (P : Params Rand Msg C IdC IdK) (δ : ℝ≥0∞)
    (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    Protocols.Models.PQXDHGen.KemDeltaCorrect (codeOps P) δ := by
  refine (Protocols.Models.PQXDHGen.kemOf_deltaCorrect_iff (codeOps P) δ).mpr ?_
  have h1 := KEMScheme.one_sub_le_probOutput_of_deltaCorrect hδ
  rw [rustRuntime_evalDist_true] at h1
  refine h1.trans ?_
  rw [← prEvent_liftM_eq]
  simp only [Protocols.Models.PQXDHGen.kemOK, KEMScheme.correctnessExperiment,
    kyberKemAfterGenerate, kyberKem, kyberEncapsOn, liftM_bind_eq, bind_assoc, pure_bind]
  have hpq : (codeOps P).pqKeys = pqRep <$> P.pqKeygen := rfl
  have had : ∀ pk, (codeOps P).aliceDraw pk = codeAliceDraw P pk <$> P.coins := fun _ => rfl
  rw [hpq]
  erw [liftM_map_eq]
  erw [bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun kp _ => ?_
  rw [had]
  erw [liftM_map_eq]
  erw [bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun r _ => ?_
  rw [prEvent_liftM_eq]
  refine prEvent_liftResult_bind_le _ _ _ _ fun ⟨k', r1⟩ hg => ?_
  refine prEvent_liftResult_bind_le _ _ _ _ fun ⟨res, r'⟩ he => ?_
  have hgen : codeGenerate P.rngInst P.cryptoRngInst r = (.ok (ecRep k'), r1) :=
    returnedOr_of_eq_ok (by simp [hg]; rfl)
  rcases res with ⟨ss, ct⟩ | e
  · have henc : codeEncaps P.cryptoRngInst kp.public_key r1 = (.ok (ss, ct), r') :=
      returnedOr_of_eq_ok (by simp [he, answerExcept]; rfl)
    have hcad : codeAliceDraw P (pqRep kp).1 r = (.ok (ecRep k'), .ok (ss, ct)) := by
      simp only [codeAliceDraw, hgen]
      erw [henc]
    conv_lhs => simp only [pure_bind, bind_assoc]
    refine prEvent_liftResult_bind_le _ _ _ _ fun res2 hd => ?_
    rw [hcad]
    conv_rhs => dsimp only
    rcases res2 with ss' | e'
    · have hdec : (codeOps P).decaps (pqRep kp).2 ct = .ok ss' :=
        returnedOr_map_of_eq_ok answerExcept hd
      erw [hdec]
      conv_rhs => dsimp only
      by_cases hs : ss' = ss
      · subst hs
        refine le_trans (prEvent_le_one _) (le_of_eq ?_)
        rw [prEvent_pure]
        split_ifs with h
        · rfl
        · exact (h (@decide_eq_true _ (Classical.propDecidable _) rfl)).elim
      · conv_lhs => simp [hs]
        exact bot_le
    · conv_lhs => simp
      exact bot_le
  · conv_lhs => simp
    exact bot_le

end

end Protocols.PQXDH
