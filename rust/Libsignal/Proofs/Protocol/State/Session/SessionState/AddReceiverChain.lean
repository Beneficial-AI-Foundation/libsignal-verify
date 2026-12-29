/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Core.Curve.PublicKey

/-! # Spec theorem for `SessionState::add_receiver_chain`

`SessionState::add_receiver_chain` appends a receiver chain, made of the serialized sender key and
the chain key, to the list of receiver chains, and drops the oldest chain when the list then has
more than `MAX_RECEIVER_CHAINS` (5) chains. `add_receiver_chain_ok` says that the call returns on a
session whose list is empty, as `SessionState::new` leaves it.

**Source**: rust/protocol/src/state/session.rs, lines 370:4-394:5
(`SessionState::add_receiver_chain`) of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.state.session.SessionState

/-
natural language description:

• Copies the chain key, serializes the sender's ratchet key, pushes the new chain onto the list of
  receiver chains, and removes the first chain if the list is longer than five.

natural language specs:

• On a session with no receiver chain, the call returns a session.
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

/-- **Spec theorem for `SessionState.add_receiver_chain`**: on a session with no receiver chain,
the call returns a session. -/
theorem add_receiver_chain_ok (st : state.session.SessionState)
    (sender : libsignal_core.curve.PublicKey) (chain_key : ratchet.keys.ChainKey)
    (h : st.session.receiver_chains = alloc.vec.Vec.new _) :
    ∃ st', state.session.SessionState.add_receiver_chain st sender chain_key = .ok st' := by
  obtain ⟨s1, hs1⟩ := serialize_ok sender
  obtain ⟨v, hv⟩ := to_vec_u8_ok (Array.to_slice chain_key.key)
  obtain ⟨v1, hv1⟩ := to_vec_u8_ok s1
  have h1 : 1 ≤ U32.max ∨ 1 ≤ Usize.max := Or.inl (by simp [U32.max, U32.numBits])
  simp [state.session.SessionState.add_receiver_chain, ratchet.keys.ChainKey.impl.index,
    ratchet.keys.ChainKey.impl.key, lift, hs1, hv, hv1, h, alloc.vec.Vec.push,
    consts.MAX_RECEIVER_CHAINS, h1]

/-- Weakest-precondition specification for `SessionState.add_receiver_chain`: succeeds on a
session with an empty receiver-chain list. -/
@[step]
theorem add_receiver_chain_spec (st : state.session.SessionState)
    (sender : libsignal_core.curve.PublicKey) (chain_key : ratchet.keys.ChainKey)
    (h : st.session.receiver_chains = alloc.vec.Vec.new _) :
    state.session.SessionState.add_receiver_chain st sender chain_key ⦃ _ => True ⦄ := by
  obtain ⟨st', hst'⟩ := add_receiver_chain_ok st sender chain_key h
  rw [hst', WP.spec_ok]
  trivial

end libsignal_protocol.state.session.SessionState
