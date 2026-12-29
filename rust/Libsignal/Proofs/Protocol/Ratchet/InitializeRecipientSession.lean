/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Ratchet.SpqrChainParams
import Libsignal.Proofs.Protocol.State.Session.SessionState.New
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetSenderChain

/-! # Spec theorem for `ratchet::initialize_recipient_session`

`initialize_recipient_session` is the Double Ratchet set-up on Bob's side, after his entry point
returned keys. It computes the chain parameters of the post-quantum ratchet, calls SPQR's
`initial_state` on the version `V1` and the 32-byte post-quantum ratchet key, builds the session
with `SessionState::new`, and stores the sender chain with his ratchet key pair and the chain key.

`spqr::initial_state` has no body in the extraction. `initialize_recipient_session_ok` takes as a
premise that it returns `Ok` on every parameter record of version `V1` with an authentication key
of at most `Usize.max - 32` bytes, and says that the set-up then returns a session.

**Source**: rust/protocol/src/ratchet.rs, lines 139:0-174:1 (`initialize_recipient_session`) of
the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.ratchet

/-
natural language description:

• Reads Bob's identity key, computes the chain parameters, calls `spqr::initial_state` on the
  direction `B2A`, the version `V1` and the post-quantum ratchet key, builds the session from the
  identity keys, the root key, Alice's base key and the SPQR state, and stores the sender chain.

natural language specs:

• If `spqr::initial_state` returns `Ok` on every parameter record of version `V1` with an
  authentication key of at most `Usize.max - 32` bytes, the call returns `Ok` of a session.
-/

/-- **Spec theorem for `ratchet.initialize_recipient_session`**: if SPQR's `initial_state` returns
`Ok` on every parameter record of version `V1` whose authentication key has at most
`Usize.max - 32` bytes, the call returns `Ok` of a session, for all other arguments. -/
theorem initialize_recipient_session_ok
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.RecipientParameters) (kp : libsignal_core.curve.KeyPair)
    (rk : keys.RootKey) (ck : keys.ChainKey) (pqr : Array Std.U8 32#usize) :
    ∃ st, initialize_recipient_session parameters kp rk ck pqr = .ok (.Ok st) := by
  obtain ⟨cp, hcp⟩ := spqr_chain_params_ok parameters.self_session
  obtain ⟨v, hv⟩ := hinit
    { direction := spqr.proto.pq_ratchet.Direction.B2A
      version := spqr.proto.pq_ratchet.Version.V1
      min_version := spqr.proto.pq_ratchet.Version.V1
      auth_key := Array.to_slice pqr, chain_params := cp } rfl (by
      change (Array.to_slice pqr).length + 32 ≤ Usize.max
      have hl : (Array.to_slice pqr).length = 32 := by simp
      rw [hl]
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits,
        U64.numBits])
  obtain ⟨ss, hss, hrc⟩ :=
    state.session.SessionState.new_ok protocol.CIPHERTEXT_MESSAGE_CURRENT_VERSION
      parameters.our_identity_key_pair.identity_key parameters.their_identity_key rk
      parameters.their_ephemeral_key v
  obtain ⟨st, hst⟩ := state.session.SessionState.set_sender_chain_ok ss kp ck
  refine ⟨st, ?_⟩
  simp [initialize_recipient_session, pqxdh.RecipientParameters.impl.our_identity_key_pair,
    identity_key.IdentityKeyPair.impl.identity_key, lift,
    pqxdh.RecipientParameters.impl.self_session,
    hcp, hv, core.result.Result.Insts.CoreOpsTry.branch,
    pqxdh.RecipientParameters.impl.their_identity_key,
    pqxdh.RecipientParameters.impl.their_ephemeral_key, hss,
    state.session.SessionState.with_sender_chain, hst]

/-- Weakest-precondition specification for `ratchet.initialize_recipient_session`: succeeds with
an `Ok` session state when SPQR's `initial_state` succeeds on `V1` parameters. -/
@[step]
theorem initialize_recipient_session_spec
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.RecipientParameters) (kp : libsignal_core.curve.KeyPair)
    (rk : keys.RootKey) (ck : keys.ChainKey) (pqr : Array Std.U8 32#usize) :
    initialize_recipient_session parameters kp rk ck pqr ⦃ res => ∃ st, res = .Ok st ⦄ := by
  obtain ⟨st, h⟩ := initialize_recipient_session_ok hinit parameters kp rk ck pqr
  rw [h, WP.spec_ok]
  exact ⟨st, rfl⟩

end libsignal_protocol.ratchet
