/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Honest
import Protocols.PQXDH.CallerSteps
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.SecurityDefs

/-!
# The extracted code as an instance of the PQXDH model with fallible primitives

`codeTypes` and `codeOps P` instantiate the model of `Protocols/Models/PQXDHGen/` with the
extracted code: the carrier types are the extracted types, and each operation is an extracted
function, read through a representation map. A returned `core.result.Result` becomes an answer of
the model (`answerExcept`). The map `returnedOr` reads a computation of `Result` as the value that
it returns, with a fallback value for a panic or non-termination. The fallback is a placeholder in
the instance, and no statement reads it as an error that the code emitted. The code experiments of
`Protocols/PQXDH/CallerSteps.lean` run the extracted computations themselves and use no fallback.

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
meets the requirements of the model under the contracts of the extracted code. The proofs of the
three theorems are deferred.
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

/-- The model's stores for Bob's stores: each answer of a store becomes an answer of the model. -/
def storesRep (s : BobStores) : Protocols.Models.PQXDHGen.Stores codeTypes where
  identity := (answerExcept s.identityKeyPair).map idRep
  signed i := (answerExcept (s.signedPreKey i)).map ecRep
  kyber i := (answerExcept (s.kyberPreKey i)).map pqRep
  one i := (answerExcept (s.preKey i)).map ecRep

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

/-- **The instance meets the requirements of the model.** Under the contracts of the extracted
code, and with valid curve25519 key pairs, Kyber1024-shaped key pairs, 32-byte secrets and
ciphertexts made of the byte `8` followed by 1568 bytes as the predicates of the requirements,
`codeOps P` has the shape of the Kyber key pairs that `P.pqKeygen` draws, valid draws of
`aliceDraw`, signatures that verify, symmetric agreement, canonical public keys, a decapsulation
that returns a 32-byte secret on every Kyber1024-shaped key pair and every ciphertext of that form,
key derivation that returns keys with chain index `0`, and the fresh-record requirement on the
check of an existing session. Proof deferred. -/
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
    Protocols.Models.PQXDHGen.FreshNoReuse o := by
  sorry

/-- **The key derivation of the instance.** Under the HKDF contract for the MAC interface `H`, the
key derivation of `codeOps P` is `kdfSpec H` on the keys that `Array.to_slice` encodes, with chain
index `0`. Proof deferred. -/
theorem code_derive_spec (P : Params Rand Msg C IdC IdK) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) :
    Protocols.Models.PQXDHGen.DeriveSpec (codeOps P) (κ := Key)
      (fun k => Aeneas.Std.Array.to_slice k) (kdfSpec H) := by
  sorry

/-- **Kyber `δ`-correctness of the instance.** If the extracted Kyber operations have correctness
error at most `δ`, with encapsulation on the state that Alice's key generation returns, then
`codeOps P` meets the Kyber `δ`-correctness requirement of the model with the same `δ`. The KEM
behind the premise returns the ciphertext before the secret, and the extracted encapsulation and
`codeAliceDraw` return the secret before the ciphertext. A fault in generation, encapsulation or
decapsulation cannot give a successful Boolean result. Proof deferred. -/
theorem code_same_delta (P : Params Rand Msg C IdC IdK) (δ : ℝ≥0∞)
    (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    Protocols.Models.PQXDHGen.KemDeltaCorrect (codeOps P) δ := by
  sorry

end

end Protocols.PQXDH
