/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs

/-! # Spec theorem for `session_core::verify_bundle_signatures`

The initiator's check of the two signatures of Bob's bundle. `verify_bundle_signatures` serializes
the public key of the signed prekey and verifies the signature of the bundle on those bytes under
the public key of Bob's identity key. It then does the same for the public key of the Kyber prekey,
serialized with `Key::serialize`, and the signature of the bundle on it. If both verifications
return `true`, it returns `Ok ()`. If one of them returns `false`, it returns the error
`SignatureValidationFailed`. A verification that panics or does not terminate gives neither answer.

`verify_bundle_signatures_ok` states the case in which both serializations return and both
verifications return `true`. The hypotheses `h₁` and `h₂` name the bytes that the two
serializations return. `PublicKey::verify_signature` ends in
`verify_signature_for_multipart_message`, whose extracted body calls SHA-512 and curve25519-dalek
items that have no body in Lean, so the hypotheses `hv₁` and `hv₂` name the answer of each
verification and nothing else about it.

The callers of this step, `process_prekey_bundle` and its helpers, are `async` and call the stores
of the application, so the extraction leaves them out. The order of the steps, and of the store
calls between them, is read from `rust/protocol/src/session.rs`. No statement here proves it.

**Source**: rust/protocol/src/session_core.rs, lines 39:0-57:1 (`verify_bundle_signatures`) of the
work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.session_core

/-
natural language description:

• Reads the public key of Bob's identity key. Serializes the public key of the signed prekey of
  the bundle, and verifies the signature of the bundle on the bytes. Then serializes the public key
  of the Kyber prekey of the bundle, and verifies the second signature of the bundle on those
  bytes. Returns `Ok ()` if both verifications return `true`, and `SignatureValidationFailed` if
  one returns `false`.

natural language specs:

• If the serializations of the two public keys return the bytes `s₁` and `s₂`, and the verification
  of the first signature on `s₁` and of the second signature on `s₂` under the public key of the
  identity key returns `true`, the call returns `Ok ()`.
-/

/-- **Spec theorem for `session_core.verify_bundle_signatures`**, accepting branch: if both public
keys of the bundle serialize to `s₁` and `s₂`, and both signatures verify on these bytes under the
public key of the identity key, the call returns `Ok ()`. -/
theorem verify_bundle_signatures_ok (ik : identity_key.IdentityKey)
    (B : state.bundle.PreKeyBundle) (s₁ s₂ : Slice U8)
    (h₁ : libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s₁)
    (hv₁ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₁
      (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true)
    (h₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind
      B.kyber_pre_key.public_key = .ok s₂)
    (hv₂ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₂
      (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true) :
    verify_bundle_signatures ik B = .ok (.Ok ()) := by
  simp [verify_bundle_signatures, identity_key.IdentityKey.impl.public_key,
    state.bundle.PreKeyBundle.signed_pre_key_public, h₁,
    state.bundle.PreKeyBundle.signed_pre_key_signature,
    alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, hv₁,
    state.bundle.PreKeyBundle.kyber_pre_key_public, h₂,
    state.bundle.PreKeyBundle.kyber_pre_key_signature, hv₂,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- Weakest-precondition specification for `session_core.verify_bundle_signatures`: when both
bundle public keys serialize and both signatures hold under `ik`, returns `Ok ()`. -/
@[step]
theorem verify_bundle_signatures_spec (ik : identity_key.IdentityKey)
    (B : state.bundle.PreKeyBundle) (s₁ s₂ : Slice U8)
    (h₁ : libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s₁)
    (hv₁ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₁
      (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true)
    (h₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind
      B.kyber_pre_key.public_key = .ok s₂)
    (hv₂ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₂
      (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true) :
    verify_bundle_signatures ik B ⦃ r => r = .Ok () ⦄ := by
  rw [verify_bundle_signatures_ok ik B s₁ s₂ h₁ hv₁ h₂ hv₂, WP.spec_ok]

end libsignal_protocol.session_core
