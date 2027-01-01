/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Core.Curve.PublicKey

/-! # Spec theorem for `SessionState::new`

`SessionState::new` builds the session of a new Double Ratchet: it serializes the two identity
keys and Alice's base key, copies the root key, and stores them with the version and the state of
the post-quantum ratchet. The session has no sender chain and no receiver chain.

**Source**: rust/protocol/src/state/session.rs, lines 174:4-199:5
(`SessionState::new`) of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.state.session.SessionState

/-
natural language description:

• Casts the version to `u32`, serializes the local and the remote identity key and the base key,
  copies the root key into a vector, and returns the session with these fields, the state of the
  post-quantum ratchet, no sender chain and an empty list of receiver chains.

natural language specs:

• For all arguments, the call returns a session whose list of receiver chains is empty.
-/

/-- A call that satisfies a postcondition returns a value that satisfies it. -/
private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

/-- The serialization of a curve25519 public key returns. -/
private theorem serialize_ok (pk : libsignal_core.curve.PublicKey) :
    ∃ s, libsignal_core.curve.PublicKey.serialize pk = .ok s := by
  obtain ⟨s, hs, -⟩ := exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec pk)
  exact ⟨s, hs⟩

/-- Copying a byte slice into a vector returns. -/
private theorem to_vec_u8_ok (s : Slice Std.U8) :
    ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v := by
  obtain ⟨v, hv, -⟩ := exists_ok_of_spec (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s
    (fun _ _ => rfl))
  exact ⟨v, hv⟩

/-- **Spec theorem for `SessionState.new`**: for all arguments, the call returns a session whose
list of receiver chains is empty. -/
theorem new_ok (version : Std.U8) (our_identity their_identity : identity_key.IdentityKey)
    (root_key : ratchet.keys.RootKey) (alice_base_key : libsignal_core.curve.PublicKey)
    (pq_ratchet_state : alloc.vec.Vec Std.U8) :
    ∃ st, state.session.SessionState.new version our_identity their_identity root_key
        alice_base_key pq_ratchet_state = .ok st ∧
      st.session.receiver_chains = alloc.vec.Vec.new _ := by
  obtain ⟨s, hs⟩ := serialize_ok our_identity.public_key
  obtain ⟨s1, hs1⟩ := serialize_ok their_identity.public_key
  obtain ⟨s3, hs3⟩ := serialize_ok alice_base_key
  obtain ⟨v2, hv2⟩ := to_vec_u8_ok (Array.to_slice root_key.key)
  simp [state.session.SessionState.new, identity_key.IdentityKey.impl.public_key,
    identity_key.IdentityKey.serialize, ratchet.keys.RootKey.impl.key, lift, hs, hs1, hs3, hv2]

/-- Weakest-precondition specification for `SessionState.new`: succeeds with a session whose
receiver-chain list is empty. -/
@[step]
theorem new_spec (version : Std.U8) (our_identity their_identity : identity_key.IdentityKey)
    (root_key : ratchet.keys.RootKey) (alice_base_key : libsignal_core.curve.PublicKey)
    (pq_ratchet_state : alloc.vec.Vec Std.U8) :
    state.session.SessionState.new version our_identity their_identity root_key
        alice_base_key pq_ratchet_state ⦃ st =>
      st.session.receiver_chains = alloc.vec.Vec.new _ ⦄ := by
  obtain ⟨st, hst, hrc⟩ := new_ok version our_identity their_identity root_key
    alice_base_key pq_ratchet_state
  rw [hst, WP.spec_ok]
  exact hrc

end libsignal_protocol.state.session.SessionState
