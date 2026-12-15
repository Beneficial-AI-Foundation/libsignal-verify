/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Std.Alloc.Boxed.Clone

/-! # Spec theorem for `session_core::start_responder_session`: the call of the entry point

`start_responder_session` is the last step of `process_prekey_impl` that the extraction reaches.
It builds the parameters of the handshake from the message and from the key pairs that the stores
returned, and calls `ratchet::initialize_bob_session` with the signed prekey pair as Bob's first
ratchet key pair. That function runs the responder's entry point `pqxdh_accept` and, if the entry
point returns keys, the Double Ratchet set-up `ratchet::initialize_recipient_session` on them.

`start_responder_session_eq` writes the step out in three parts: the account check
`IdentityKey::is_same_account`, the entry point on the parameter record that the step builds, and
the set-up as a call on the result of the entry point. The record takes Alice's identity key and
base key from the message and the ciphertext from the argument, and its flag `self_session` is the
result of the account check. An error of the entry point is returned. The equation has no
hypothesis.

The step takes the remote address before the local one. The account check compares Bob's identity
key and address with the message's identity key and the remote address.

The equation keeps the account check and the set-up as calls, and says nothing about whether they
return. When the two identity keys are equal, the account check calls `uuid::Uuid::try_parse`,
which is outside libsignal and has no body in Lean. The set-up calls `spqr::initial_state`, which
has no body either.

**Source**: rust/protocol/src/session_core.rs, lines 210:0-237:1 (`start_responder_session`), and
rust/protocol/src/ratchet.rs, lines 120:0-137:1 (`initialize_bob_session`), of the work copy that
Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.session_core

/-
natural language description:

• Reads Alice's identity key and base key from the message, clones the ciphertext argument, reads
  Bob's identity key from his identity key pair, runs the account check, builds the parameter
  record and calls `initialize_bob_session` on the record and the signed prekey pair.

natural language specs:

• For all arguments, the call is the account check, then `pqxdh_accept` on the record whose flag
  is the result of the check, then `initialize_recipient_session` on the record, the signed prekey
  pair and the three keys that `pqxdh_accept` returned. An error of `pqxdh_accept` is returned.
-/

/-- **Spec theorem for `session_core.start_responder_session`**: the step is the account check,
then the responder's entry point on the parameter record that the step builds, then the Double
Ratchet set-up on the result of the entry point. -/
theorem start_responder_session_eq (message : protocol.PreKeySignalMessage)
    (remote_address local_address : libsignal_core.address.ProtocolAddress)
    (our_identity_key_pair : identity_key.IdentityKeyPair)
    (our_signed_pre_key_pair : libsignal_core.curve.KeyPair)
    (our_one_time_pre_key_pair : Option libsignal_core.curve.KeyPair)
    (our_kyber_pre_key_pair : kem.KeyPair) (kyber_ciphertext : Slice Std.U8) :
    start_responder_session message remote_address local_address our_identity_key_pair
        our_signed_pre_key_pair our_one_time_pre_key_pair our_kyber_pre_key_pair kyber_ciphertext =
      (do
        let b ← identity_key.IdentityKey.is_same_account our_identity_key_pair.identity_key
          local_address message.identity_key remote_address
        let parameters : pqxdh.RecipientParameters :=
          { our_identity_key_pair := our_identity_key_pair
            our_signed_pre_key_pair := our_signed_pre_key_pair
            our_one_time_pre_key_pair := our_one_time_pre_key_pair
            our_kyber_pre_key_pair := our_kyber_pre_key_pair
            their_identity_key := message.identity_key
            their_ephemeral_key := message.base_key
            their_kyber_ciphertext := kyber_ciphertext
            self_session := b }
        let res ← pqxdh.pqxdh_accept parameters
        match res with
        | .Ok keys =>
          ratchet.initialize_recipient_session parameters our_signed_pre_key_pair keys.root_key
            keys.chain_key keys.pqr_key
        | .Err e => .ok (.Err e)) := by
  simp only [start_responder_session, protocol.PreKeySignalMessage.impl.identity_key,
    protocol.PreKeySignalMessage.impl.base_key, BoxSlice.Insts.CoreCloneClone.clone_u8,
    identity_key.IdentityKeyPair.impl.identity_key, pqxdh.RecipientParameters.new,
    ratchet.initialize_bob_session, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, bind_ok]
  congr 1
  funext b
  congr 1
  funext r
  cases r <;> simp

end libsignal_protocol.session_core
