/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.State.Session.SessionState.AddReceiverChain
import Libsignal.Proofs.Protocol.State.Session.SessionState.New
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetKyberCiphertext
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetSenderChain
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetUnacknowledgedKyberPreKeyId
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetUnacknowledgedPreKeyMessage

/-!
# Spec summary: `rust/protocol/src/state/session.rs`

This file freezes the specifications of the items of `rust/protocol/src/state/session.rs`. Each
theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
-/

/-! ## `SessionState::set_unacknowledged_pre_key_message` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_unacknowledged_pre_key_message_eq
    (st : state.session.SessionState)
    (opk : Option state.prekey.PreKeyId) (spkId : state.signed_prekey.SignedPreKeyId)
    (base : libsignal_core.curve.PublicKey) (now e : std.time.SystemTime)
    (d : core.result.Result core.time.Duration std.time.SystemTimeError)
    (d' : core.time.Duration) (t : Std.U64)
    (he : std.time.SystemTime.UNIX_EPOCH = .ok e)
    (hd : std.time.SystemTime.duration_since now e = .ok d)
    (hd' : core.result.Result.unwrap_or_default
      core.time.Duration.Insts.CoreDefaultDefault d = .ok d')
    (ht : core.time.Duration.as_secs d' = .ok t) :
    st.set_unacknowledged_pre_key_message opk spkId base now = (do
      let s ← libsignal_core.curve.PublicKey.serialize base
      .ok { session := { st.session with pending_pre_key := some (
          { pre_key_id := opk, signed_pre_key_id := UScalar.hcast .I32 spkId,
            base_key := { slice := s }, timestamp := t } :
            proto.storage.session_structure.PendingPreKey) } })

/--
info: 'libsignal_protocol.state.session.SessionState.set_unacknowledged_pre_key_message_eq'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 std.time.SystemTime,
 std.time.SystemTimeError,
 core.result.Result.unwrap_or_default,
 core.time.Duration.as_secs,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 core.time.Duration.Insts.CoreDefaultDefault.default]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_unacknowledged_pre_key_message_eq

/-! ## `SessionState::set_kyber_ciphertext` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_eq
    (st : state.session.SessionState) (ct : Slice Std.U8) :
    st.set_kyber_ciphertext ct =
      .ok { session := { st.session with pending_kyber_pre_key := some (
          { pre_key_id := core.num.U32.MAX, ciphertext := alloc.slice.Slice.into_vec ct } :
            proto.storage.session_structure.PendingKyberPreKey) } }

/--
info: 'libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_eq

/-! ## `SessionState::set_unacknowledged_kyber_pre_key_id` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_some
    (st : state.session.SessionState)
    (p : proto.storage.session_structure.PendingKyberPreKey)
    (kid : state.kyber_prekey.KyberPreKeyId)
    (h : st.session.pending_kyber_pre_key = some p) :
    st.set_unacknowledged_kyber_pre_key_id kid =
      .ok { session := { st.session with
        pending_kyber_pre_key := some { p with pre_key_id := kid } } }

/--
info: 'libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_some'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_some

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_none
    (st : state.session.SessionState)
    (kid : state.kyber_prekey.KyberPreKeyId)
    (h : st.session.pending_kyber_pre_key = none) :
    st.set_unacknowledged_kyber_pre_key_id kid = .fail .panic

/--
info: 'libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_none'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_none

/-! ## `SessionState::new` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.new_ok
    (version : Std.U8) (our_identity their_identity : identity_key.IdentityKey)
    (root_key : ratchet.keys.RootKey) (alice_base_key : libsignal_core.curve.PublicKey)
    (pq_ratchet_state : alloc.vec.Vec Std.U8) :
    ∃ st, state.session.SessionState.new version our_identity their_identity root_key
        alice_base_key pq_ratchet_state = .ok st ∧
      st.session.receiver_chains = alloc.vec.Vec.new _

/--
info: 'libsignal_protocol.state.session.SessionState.new_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.new_ok


/-! ## `SessionState::add_receiver_chain` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.add_receiver_chain_ok
    (st : state.session.SessionState)
    (sender : libsignal_core.curve.PublicKey) (chain_key : ratchet.keys.ChainKey)
    (h : st.session.receiver_chains = alloc.vec.Vec.new _) :
    ∃ st', state.session.SessionState.add_receiver_chain st sender chain_key = .ok st'

/--
info: 'libsignal_protocol.state.session.SessionState.add_receiver_chain_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.remove]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.add_receiver_chain_ok


/-! ## `SessionState::set_sender_chain` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_sender_chain_ok
    (st : state.session.SessionState)
    (sender : libsignal_core.curve.KeyPair) (next_chain_key : ratchet.keys.ChainKey) :
    ∃ st', state.session.SessionState.set_sender_chain st sender next_chain_key = .ok st'

/--
info: 'libsignal_protocol.state.session.SessionState.set_sender_chain_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_sender_chain_ok

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_spec
    (st : state.session.SessionState) (ct : Slice Std.U8) :
    st.set_kyber_ciphertext ct ⦃ st' =>
      st' = { session := { st.session with pending_kyber_pre_key := some (
          { pre_key_id := core.num.U32.MAX, ciphertext := alloc.slice.Slice.into_vec ct } :
            proto.storage.session_structure.PendingKyberPreKey) } } ⦄

/--
info: 'libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_spec
    (st : state.session.SessionState)
    (p : proto.storage.session_structure.PendingKyberPreKey)
    (kid : state.kyber_prekey.KyberPreKeyId)
    (h : st.session.pending_kyber_pre_key = some p) :
    st.set_unacknowledged_kyber_pre_key_id kid ⦃ st' =>
      st' = { session := { st.session with
        pending_kyber_pre_key := some { p with pre_key_id := kid } } } ⦄

/--
info: 'libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_spec'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.new_spec
    (version : Std.U8) (our_identity their_identity : identity_key.IdentityKey)
    (root_key : ratchet.keys.RootKey) (alice_base_key : libsignal_core.curve.PublicKey)
    (pq_ratchet_state : alloc.vec.Vec Std.U8) :
    state.session.SessionState.new version our_identity their_identity root_key
        alice_base_key pq_ratchet_state ⦃ st =>
      st.session.receiver_chains = alloc.vec.Vec.new _ ⦄

/--
info: 'libsignal_protocol.state.session.SessionState.new_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.new_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.add_receiver_chain_spec
    (st : state.session.SessionState)
    (sender : libsignal_core.curve.PublicKey) (chain_key : ratchet.keys.ChainKey)
    (h : st.session.receiver_chains = alloc.vec.Vec.new _) :
    state.session.SessionState.add_receiver_chain st sender chain_key ⦃ _ => True ⦄

/--
info: 'libsignal_protocol.state.session.SessionState.add_receiver_chain_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.remove]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.add_receiver_chain_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionState in
recall libsignal_protocol.state.session.SessionState.set_sender_chain_spec
    (st : state.session.SessionState)
    (sender : libsignal_core.curve.KeyPair) (next_chain_key : ratchet.keys.ChainKey) :
    state.session.SessionState.set_sender_chain st sender next_chain_key ⦃ _ => True ⦄

/--
info: 'libsignal_protocol.state.session.SessionState.set_sender_chain_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionState.set_sender_chain_spec
