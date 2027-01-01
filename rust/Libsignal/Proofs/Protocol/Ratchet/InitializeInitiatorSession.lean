/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Ratchet.SpqrChainParams
import Libsignal.Proofs.Protocol.Ratchet.Keys.RootKey.CreateChain
import Libsignal.Proofs.Protocol.State.Session.SessionState.New
import Libsignal.Proofs.Protocol.State.Session.SessionState.AddReceiverChain
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetSenderChain

/-! # Spec theorem for `ratchet::initialize_initiator_session`

`initialize_initiator_session` is the Double Ratchet set-up on Alice's side, after her entry point
returned an agreement. It draws her first ratchet key pair with Core's `KeyPair::generate`, derives
a new root key and her sending chain key with `RootKey::create_chain` from that key pair and Bob's
ratchet key, calls SPQR's `initial_state` on the version `V1` and the 32-byte post-quantum ratchet
key, builds the session with `SessionState::new`, adds Bob's ratchet key as a receiver chain,
stores her sender chain, and records the Kyber ciphertext.

`initialize_initiator_session_ok` takes the call of `generate` and the agreement as premises,
together with the RFC 5869 contract for `create_chain` and the premise on `spqr::initial_state`,
which has no body in the extraction. It says that the set-up then returns a session, with the
generator state that `generate` returned.

**Source**: rust/protocol/src/ratchet.rs, lines 69:0-114:1 (`initialize_initiator_session`) of
the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.ratchet

/-
natural language description:

• Reads Alice's identity key, draws her ratchet key pair, derives the sending chain with
  `create_chain`, computes the chain parameters, calls `spqr::initial_state` on the direction
  `A2B`, builds the session, adds Bob's ratchet key as a receiver chain, stores the sender chain
  and records the Kyber ciphertext.

natural language specs:

• If `generate` returns a key pair whose agreement with Bob's ratchet key returns 32 bytes, the
  RFC 5869 contract holds and `spqr::initial_state` returns `Ok` on the records of version `V1`
  with a short authentication key, the call returns `Ok` of a session and the generator state of
  `generate`.
-/

/-- **Spec theorem for `ratchet.initialize_initiator_session`**: suppose SPQR's `initial_state`
returns `Ok` on every parameter record of version `V1` whose authentication key has at most
`Usize.max - 32` bytes, and the RFC 5869 contract holds for the MAC interface `H`. If `generate`
on `r` returns the key pair `kp` and the state `r₁`, and the agreement of `kp` with the ratchet key
of the parameters returns 32 bytes, the call returns `Ok` of a session and the state `r₁`. -/
theorem initialize_initiator_session_ok {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.InitiatorParameters) (rk : keys.RootKey) (ck : keys.ChainKey)
    (pqr : Array Std.U8 32#usize) (ct : Slice Std.U8) (r r₁ : R)
    (kp : libsignal_core.curve.KeyPair) (s : Slice Std.U8)
    (hgen : libsignal_core.curve.KeyPair.generate rng crng r = .ok (kp, r₁))
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement kp.private_key
      parameters.their_ratchet_key = .ok (.Ok s)) (hs : s.length = 32) :
    ∃ st, initialize_initiator_session rng crng parameters rk ck pqr ct r = .ok (.Ok st, r₁) := by
  obtain ⟨rk', ck', hcc⟩ :=
    keys.RootKey.create_chain_ok H hH rk parameters.their_ratchet_key kp.private_key s hs hag
  obtain ⟨cp, hcp⟩ := spqr_chain_params_ok parameters.self_session
  obtain ⟨v, hv⟩ := hinit
    { direction := spqr.proto.pq_ratchet.Direction.A2B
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
      parameters.our_identity_key_pair.identity_key parameters.their_identity_key rk'
      parameters.our_ephemeral_key_pair.public_key v
  obtain ⟨ss1, hss1⟩ :=
    state.session.SessionState.add_receiver_chain_ok ss parameters.their_ratchet_key ck hrc
  obtain ⟨st, hst⟩ := state.session.SessionState.set_sender_chain_ok ss1 kp ck'
  obtain ⟨st2, hst2⟩ : ∃ st2, state.session.SessionState.set_kyber_ciphertext st ct = .ok st2 :=
    ⟨_, rfl⟩
  refine ⟨st2, ?_⟩
  simp [initialize_initiator_session, pqxdh.InitiatorParameters.impl.our_identity_key_pair,
    identity_key.IdentityKeyPair.impl.identity_key, lift, hgen,
    pqxdh.InitiatorParameters.impl.their_ratchet_key, hcc,
    pqxdh.InitiatorParameters.impl.self_session,
    hcp, hv, core.result.Result.Insts.CoreOpsTry.branch,
    pqxdh.InitiatorParameters.impl.their_identity_key,
    pqxdh.InitiatorParameters.impl.our_ephemeral_key_pair, hss,
    state.session.SessionState.with_receiver_chain, hss1,
    state.session.SessionState.with_sender_chain, hst, hst2]

/-- Weakest-precondition specification for `ratchet.initialize_initiator_session`: succeeds with
an `Ok` session state and the updated RNG state `r₁`. -/
@[step]
theorem initialize_initiator_session_spec {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.InitiatorParameters) (rk : keys.RootKey) (ck : keys.ChainKey)
    (pqr : Array Std.U8 32#usize) (ct : Slice Std.U8) (r r₁ : R)
    (kp : libsignal_core.curve.KeyPair) (s : Slice Std.U8)
    (hgen : libsignal_core.curve.KeyPair.generate rng crng r = .ok (kp, r₁))
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement kp.private_key
      parameters.their_ratchet_key = .ok (.Ok s)) (hs : s.length = 32) :
    initialize_initiator_session rng crng parameters rk ck pqr ct r ⦃ res r' =>
      (∃ st, res = .Ok st) ∧ r' = r₁ ⦄ := by
  obtain ⟨st, h⟩ := initialize_initiator_session_ok rng crng H hH hinit parameters rk ck
    pqr ct r r₁ kp s hgen hag hs
  rw [h, WP.spec_ok]
  exact ⟨⟨st, rfl⟩, rfl⟩

end libsignal_protocol.ratchet
