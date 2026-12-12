/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Protocol.Kem.Key

/-! # Spec theorem for `session_core::start_initiator_session`: the call of the entry point

`start_initiator_session` is the synchronous step of `process_prekey_bundle` that calls the
initiator's entry point, through `ratchet::initialize_alice_session`. It builds the parameters of
the handshake from its arguments and calls `ratchet::initialize_alice_session`. That function runs
the initiator's entry point
`pqxdh_initiate` and, if the entry point returns an agreement, the Double Ratchet set-up
`ratchet::initialize_initiator_session` on the keys of the agreement.

`start_initiator_session_eq` writes the step out in three parts: the account check
`IdentityKey::is_same_account`, the entry point on the parameter record that the step builds, and
the set-up as a call on the result of the entry point. The record takes the one-time prekey from
the bundle and the ratchet key from the signed prekey, and its flag `self_session` is the result
of the account check. An error of the entry point is returned with the generator state that the
entry point returned. The equation has no hypothesis.

The equation keeps the account check and the set-up as calls, and says nothing about whether they
return. When the two identity keys are equal, the account check calls `uuid::Uuid::try_parse`,
which is outside libsignal and has no body in Lean. The set-up calls `spqr::initial_state`, which
has no body either.

**Source**: rust/protocol/src/session_core.rs, lines 82:0-111:1 (`start_initiator_session`), and
rust/protocol/src/ratchet.rs, lines 45:0-67:1 (`initialize_alice_session`), of the work copy that
Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.session_core

/-
natural language description:

• Clones Alice's Kyber prekey argument, reads her identity key from her identity key pair, runs the
  account check, builds the parameter record, sets the one-time prekey of the bundle if there is
  one, and calls `initialize_alice_session` on the record and the generator state.

natural language specs:

• For all arguments, the call is the account check, then `pqxdh_initiate` on the record whose
  flag is the result of the check, then `initialize_initiator_session` on the keys and the
  ciphertext of the agreement and on the generator state that `pqxdh_initiate` returned. An error
  of `pqxdh_initiate` is returned with that generator state.
-/

/-- **Spec theorem for `session_core.start_initiator_session`**: the step is the account check,
then the initiator's entry point on the parameter record that the step builds, then the Double
Ratchet set-up on the result of the entry point. -/
theorem start_initiator_session_eq {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R)
    (local_address remote_address : libsignal_core.address.ProtocolAddress)
    (their_identity_key : identity_key.IdentityKey)
    (our_identity_key_pair : identity_key.IdentityKeyPair)
    (our_base_key_pair : libsignal_core.curve.KeyPair)
    (their_signed_prekey : libsignal_core.curve.PublicKey)
    (their_kyber_prekey : kem.Key kem.Public) (bundle : state.bundle.PreKeyBundle) (csprng : R) :
    start_initiator_session rng crng local_address remote_address their_identity_key
        our_identity_key_pair our_base_key_pair their_signed_prekey their_kyber_prekey bundle
        csprng =
      (do
        let b ← identity_key.IdentityKey.is_same_account our_identity_key_pair.identity_key
          local_address their_identity_key remote_address
        let parameters : pqxdh.InitiatorParameters :=
          { our_identity_key_pair := our_identity_key_pair
            our_ephemeral_key_pair := our_base_key_pair
            their_identity_key := their_identity_key
            their_signed_pre_key := their_signed_prekey
            their_one_time_pre_key := bundle.pre_key_public
            their_ratchet_key := their_signed_prekey
            their_kyber_pre_key := their_kyber_prekey
            self_session := b }
        let (res, csprng1) ← pqxdh.pqxdh_initiate rng crng parameters csprng
        match res with
        | .Ok agreement =>
          ratchet.initialize_initiator_session rng crng parameters agreement.keys.root_key
            agreement.keys.chain_key agreement.keys.pqr_key agreement.kyber_ciphertext csprng1
        | .Err e => .ok (.Err e, csprng1)) := by
  rcases hp : bundle.pre_key_public with _ | key
  all_goals simp only [start_initiator_session, kem.Key.clone_eq,
    identity_key.IdentityKeyPair.impl.identity_key, pqxdh.InitiatorParameters.new,
    state.bundle.PreKeyBundle.impl.pre_key_public, hp, core.result.Result.Insts.CoreOpsTry.branch,
    pqxdh.InitiatorParameters.set_their_one_time_pre_key, ratchet.initialize_alice_session,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, bind_ok]
  all_goals
    congr 1
    funext b
    congr 1
    funext p
    obtain ⟨r, cs⟩ := p
    cases r <;> simp

end libsignal_protocol.session_core
