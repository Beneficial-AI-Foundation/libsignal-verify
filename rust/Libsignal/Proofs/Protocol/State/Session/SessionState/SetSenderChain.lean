/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Core.Curve.PublicKey

/-! # Spec theorem for `SessionState::set_sender_chain`

`SessionState::set_sender_chain` stores the sender chain: the serialized public and private halves
of our ratchet key pair and the chain key. It changes nothing else in the session.

**Source**: rust/protocol/src/state/session.rs, lines 401:4-415:5
(`SessionState::set_sender_chain`) of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.state.session.SessionState

/-
natural language description:

• Copies the chain key, serializes the public and the private half of the sender's key pair, and
  returns the session with the new sender chain.

natural language specs:

• For all arguments, the call returns a session.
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

/-- **Spec theorem for `SessionState.set_sender_chain`**: for all arguments, the call returns a
session. -/
theorem set_sender_chain_ok (st : state.session.SessionState)
    (sender : libsignal_core.curve.KeyPair) (next_chain_key : ratchet.keys.ChainKey) :
    ∃ st', state.session.SessionState.set_sender_chain st sender next_chain_key = .ok st' := by
  obtain ⟨s1, hs1⟩ := serialize_ok sender.public_key
  obtain ⟨v, hv⟩ := to_vec_u8_ok (Array.to_slice next_chain_key.key)
  obtain ⟨v1, hv1⟩ := to_vec_u8_ok s1
  obtain ⟨v2, hv2⟩ := to_vec_u8_ok (Array.to_slice sender.private_key.1.1)
  obtain ⟨v3, hv3⟩ := to_vec_u8_ok v2.deref
  simp [state.session.SessionState.set_sender_chain, ratchet.keys.ChainKey.impl.index,
    ratchet.keys.ChainKey.impl.key, lift, hs1, hv, hv1, libsignal_core.curve.PrivateKey.serialize,
    hv2, hv3]

/-- Weakest-precondition specification for `SessionState.set_sender_chain`: succeeds for all
arguments. -/
@[step]
theorem set_sender_chain_spec (st : state.session.SessionState)
    (sender : libsignal_core.curve.KeyPair) (next_chain_key : ratchet.keys.ChainKey) :
    state.session.SessionState.set_sender_chain st sender next_chain_key ⦃ _ => True ⦄ := by
  obtain ⟨st', hst'⟩ := set_sender_chain_ok st sender next_chain_key
  rw [hst', WP.spec_ok]
  trivial

end libsignal_protocol.state.session.SessionState
