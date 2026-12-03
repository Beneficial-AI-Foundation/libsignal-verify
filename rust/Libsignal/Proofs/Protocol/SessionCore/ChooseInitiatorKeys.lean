/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs

/-! # Spec theorem for `session_core::choose_initiator_keys`

The initiator's choice of keys. `choose_initiator_keys` draws Alice's base key pair with
`KeyPair::generate` on the generator state, and then reads three values from Bob's bundle: the
public key of his signed prekey, the public key of his Kyber prekey and the ID of his one-time
prekey, if the bundle has one. It returns the base key pair and the three values, together with the
generator state that `generate` returned.

`choose_initiator_keys_eq` writes the step out as that draw followed by the three values. The
accessors of the bundle return the fields of the bundle, so the equation has no hypothesis. It
keeps the draw as a call, and says nothing about whether the draw returns.

The callers of this step, `process_prekey_bundle` and its helpers, are `async` and call the stores
of the application, so the extraction leaves them out. The order of the steps, and of the store
calls between them, is read from `rust/protocol/src/session.rs`. No statement here proves it.

**Source**: rust/protocol/src/session_core.rs, lines 62:0-77:1 (`choose_initiator_keys`) of the
work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.session_core

/-
natural language description:

• Draws a curve25519 key pair on the generator state with `KeyPair::generate`. Reads the public key
  of the signed prekey of the bundle, the public key of its Kyber prekey and its optional
  one-time prekey ID. Returns the key pair and the three values with the generator state that the
  draw returned.

natural language specs:

• For all arguments, the call is the draw of `KeyPair::generate` on the generator state, followed
  by `Ok` of the new key pair, the public key of the signed prekey, the public key of the Kyber
  prekey and the one-time prekey ID, with the generator state of the draw.
-/

/-- **Spec theorem for `session_core.choose_initiator_keys`**: the step is the draw of the base key
pair, then the base key pair with the public key of the signed prekey, the public key of the Kyber
prekey and the one-time prekey ID of the bundle, and the generator state of the draw. -/
theorem choose_initiator_keys_eq {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R) (B : state.bundle.PreKeyBundle) (r : R) :
    choose_initiator_keys rng crng B r = (do
      let (kp, r₁) ← libsignal_core.curve.KeyPair.generate rng crng r
      .ok (.Ok (kp, B.ec_signed_pre_key.public_key, B.kyber_pre_key.public_key,
        B.pre_key_id), r₁)) := by
  simp [choose_initiator_keys, state.bundle.PreKeyBundle.signed_pre_key_public,
    state.bundle.PreKeyBundle.kyber_pre_key_public, state.bundle.PreKeyBundle.impl.pre_key_id,
    core.result.Result.Insts.CoreOpsTry.branch]

end libsignal_protocol.session_core
