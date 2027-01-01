/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Alloc.Boxed.Clone
import Libsignal.Proofs.Std.Alloc.Str.ToOwned
import Libsignal.Proofs.Std.Alloc.String.Deref
import Libsignal.Proofs.Std.Core.Option.Try
import Libsignal.Proofs.Std.Core.Result.Ok
import Libsignal.Proofs.Std.Core.Str.Len
import Libsignal.Proofs.Std.Core.Str.SplitAt
import Libsignal.Proofs.Subtle.ConstantTimeEq
import Libsignal.Proofs.Core.Address.ParseFromServiceIdString
import Libsignal.Proofs.Core.Address.ServiceIdEq
import Libsignal.Proofs.Core.Address.StripPniPrefix
import Libsignal.Proofs.Core.Curve.PublicKeyEq
import Libsignal.Proofs.Protocol.IdentityKey.IsSameAccount
import Libsignal.Proofs.Protocol.Ratchet.SpqrChainParams
import Libsignal.Proofs.Protocol.Ratchet.Keys.RootKey.CreateChain
import Libsignal.Proofs.Protocol.Ratchet.InitializeInitiatorSession
import Libsignal.Proofs.Protocol.Ratchet.InitializeRecipientSession
import Libsignal.Proofs.Protocol.State.PreKeyRecords
import Libsignal.Proofs.Protocol.State.Session.SessionState.AddReceiverChain
import Libsignal.Proofs.Protocol.State.Session.SessionState.New
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetKyberCiphertext
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetSenderChain
import Libsignal.Proofs.Protocol.State.Session.SessionState.SetUnacknowledgedKyberPreKeyId
import Libsignal.Proofs.Protocol.SessionCore.RejectPreKyberVersion
import Libsignal.Proofs.Protocol.SessionCore.RequiredKyberCiphertext
import Libsignal.Proofs.Protocol.SessionCore.RequiredKyberPreKeyId
import Libsignal.Proofs.Protocol.SessionCore.VerifyBundleSignatures

/-!
# Fixtures for `@[step]` weakest-precondition specifications in `Libsignal`

This file checks three properties of the total weakest-precondition (`Aeneas.Std.WP.spec`)
specifications added across `Libsignal.Proofs`:

1. **Non-circular backward derivation**: every original result-equation or existential theorem is
   derived directly from its new `@[step]` theorem alone.
2. **Automatic `step` / `step*` dispatch**: each migrated `@[step]` theorem fires automatically
   inside `step*`, including concrete consumer sequences across standard-library, core, and
   protocol operations.
3. **Negative total-WP controls**: panicking calls (invalid UTF-8, mid-character split, past-end
   split, missing pending Kyber prekey record) and diverging computations (`Result.div`) do not
   satisfy total `WP.spec`.
-/

open Aeneas Aeneas.Std Result

namespace ProtocolsTest.Libsignal.StepFixtures

/-- Extract an `ok` witness and postcondition from a total weakest-precondition judgment. -/
private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

/-! ## 1. Non-circular old-from-new derivations (Batches 1–4, all 32 migrated theorems) -/

-- Batch 1 (10 theorems)

example (s : Slice U8) :
    BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8 core.clone.CloneGlobal s = ok s := by
  obtain ⟨r, hr, rfl⟩ := exists_ok_of_spec (BoxSlice.Insts.CoreCloneClone.clone_u8_spec s)
  exact hr

example (t : String) (h : t.toByteArray.size ≤ U32.max) :
    Str.Insts.AllocBorrowToOwnedString.to_owned (toStr t h) = ok t := by
  obtain ⟨s, hs, rfl⟩ :=
    exists_ok_of_spec (Str.Insts.AllocBorrowToOwnedString.to_owned_toStr_spec t h)
  exact hs

example (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    ∃ x, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok x ∧
      x.length = s.utf8ByteSize ∧
      x.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList := by
  obtain ⟨x, hx, hlen, hbytes⟩ :=
    exists_ok_of_spec (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_step_spec s h)
  exact ⟨x, hx, hlen, hbytes⟩

example {T : Type} (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) = ok (.Continue v) := by
  obtain ⟨r, hr, hsome, _⟩ := exists_ok_of_spec (core.option.Option.branch_spec (some v))
  rw [hr, hsome v rfl]

example {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none) := by
  obtain ⟨r, hr, _, hnone⟩ := exists_ok_of_spec (core.option.Option.branch_spec (none : Option T))
  rw [hr, hnone rfl]

example (T : Type) (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r =
      ok none := by
  obtain ⟨o, ho, rfl⟩ := exists_ok_of_spec (core.option.Option.from_residual_spec T r)
  exact ho

example {T E : Type} (v : T) :
    core.result.Result.ok (core.result.Result.Ok v : core.result.Result T E) = ok (some v) := by
  obtain ⟨o, ho, hok, _⟩ :=
    exists_ok_of_spec (core.result.Result.ok_spec
      (core.result.Result.Ok v : core.result.Result T E))
  rw [ho, hok v rfl]

example {T E : Type} (e : E) :
    core.result.Result.ok (core.result.Result.Err e : core.result.Result T E) = ok none := by
  obtain ⟨o, ho, _, herr⟩ :=
    exists_ok_of_spec (core.result.Result.ok_spec
      (core.result.Result.Err e : core.result.Result T E))
  rw [ho, herr e rfl]

example (s : Str) : core.str.Str.as_bytes s = ok s := by
  obtain ⟨r, hr, rfl⟩ := exists_ok_of_spec (core.str.Str.as_bytes_step_spec s)
  exact hr

example (s : Str) : ∃ n, core.str.Str.len s = ok n ∧ n.val = s.length := by
  obtain ⟨n, hn, hval⟩ := exists_ok_of_spec (core.str.Str.len_step_spec s)
  exact ⟨n, hn, hval⟩

example (s : Str) (mid : Std.Usize) (h : core.str.Str.isCharBoundary s mid = true) :
    ∃ a b, core.str.Str.split_at s mid = ok (a, b) ∧
      a.val = s.val.take mid.val ∧ b.val = s.val.drop mid.val := by
  obtain ⟨⟨a, b⟩, hsp, ha, hb⟩ := exists_ok_of_spec (core.str.Str.split_at_step_spec s mid h)
  exact ⟨a, b, hsp, ha, hb⟩

example (a b : Std.I32) :
    ∃ c, I32.Insts.SubtleConstantTimeEq.ct_eq a b = ok c ∧
      (c = 1#u8 ↔ a = b) ∧ (c = 0#u8 ↔ a ≠ b) := by
  obtain ⟨c, hc, h1, h0⟩ := exists_ok_of_spec (I32.Insts.SubtleConstantTimeEq.ct_eq_step_spec a b)
  exact ⟨c, hc, h1, h0⟩

-- Batch 2 (5 theorems)

example (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ∃ o, libsignal_core.address.strip_pni_prefix x = ok o := by
  obtain ⟨o, ho, _⟩ := exists_ok_of_spec (libsignal_core.address.strip_pni_prefix_spec x hv)
  exact ⟨o, ho⟩

example (a b : libsignal_core.address.ServiceId) :
    ∃ r, libsignal_core.address.ServiceId.Insts.CoreCmpPartialEqServiceId.eq a b = ok r := by
  obtain ⟨r, hr, _⟩ := exists_ok_of_spec (libsignal_core.address.ServiceId.eq_spec a b)
  exact ⟨r, hr⟩

example (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str) :
    ∃ o, libsignal_core.address.ServiceId.parse_from_service_id_string.try_parse_hyphenated x =
      ok o := by
  obtain ⟨o, ho, _⟩ := exists_ok_of_spec (libsignal_core.address.try_parse_hyphenated_spec hUuid x)
  exact ⟨o, ho⟩

example (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ∃ o, libsignal_core.address.ServiceId.parse_from_service_id_string x = ok o := by
  obtain ⟨o, ho, _⟩ :=
    exists_ok_of_spec (libsignal_core.address.parse_from_service_id_string_spec hUuid x hv)
  exact ⟨o, ho⟩

example (a b : libsignal_core.curve.PublicKey) :
    ∃ r, libsignal_core.curve.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq a b = ok r := by
  obtain ⟨r, hr, _⟩ := exists_ok_of_spec (libsignal_core.curve.PublicKey.eq_spec a b)
  exact ⟨r, hr⟩

-- Batch 3 (13 theorems)

example (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (self : libsignal_protocol.identity_key.IdentityKey)
    (self_addr : libsignal_core.address.ProtocolAddress)
    (other_key : libsignal_protocol.identity_key.IdentityKey)
    (other_addr : libsignal_core.address.ProtocolAddress)
    (hSelf : self_addr.name.utf8ByteSize ≤ Usize.max)
    (hOther : other_addr.name.utf8ByteSize ≤ Usize.max) :
    ∃ b, libsignal_protocol.identity_key.IdentityKey.is_same_account
      self self_addr other_key other_addr = ok b := by
  obtain ⟨b, hb, _⟩ := exists_ok_of_spec
    (libsignal_protocol.identity_key.IdentityKey.is_same_account_spec
      hUuid self self_addr other_key other_addr hSelf hOther)
  exact ⟨b, hb⟩

example (self_connection : Bool) :
    ∃ cp, libsignal_protocol.ratchet.spqr_chain_params self_connection = ok cp := by
  obtain ⟨cp, hcp, _⟩ :=
    exists_ok_of_spec (libsignal_protocol.ratchet.spqr_chain_params_spec self_connection)
  exact ⟨cp, hcp⟩

example (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256RfcContract H)
    (root : libsignal_protocol.ratchet.keys.RootKey)
    (their : libsignal_core.curve.PublicKey)
    (our : libsignal_core.curve.PrivateKey)
    (s : Slice Std.U8) (hs : s.length = 32)
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement our their = .ok (.Ok s)) :
    ∃ rk ck, libsignal_protocol.ratchet.keys.RootKey.create_chain root their our =
      .ok (.Ok (rk, ck)) := by
  obtain ⟨r, hr, rk, ck, rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.ratchet.keys.RootKey.create_chain_spec H hH root their our s hs hag)
  exact ⟨rk, ck, hr⟩

example {R : Type _} (rng : libsignal_protocol.rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R)
    (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256RfcContract H)
    (hinit : ∀ p : libsignal_protocol.spqr.Params, p.version = .V1 →
      p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : libsignal_protocol.pqxdh.InitiatorParameters)
    (rk : libsignal_protocol.ratchet.keys.RootKey)
    (ck : libsignal_protocol.ratchet.keys.ChainKey)
    (pqr : Array Std.U8 32#usize) (ct : Slice Std.U8) (r r₁ : R)
    (kp : libsignal_core.curve.KeyPair) (s : Slice Std.U8)
    (hgen : libsignal_core.curve.KeyPair.generate rng crng r = .ok (kp, r₁))
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement kp.private_key
      parameters.their_ratchet_key = .ok (.Ok s))
    (hs : s.length = 32) :
    ∃ st, libsignal_protocol.ratchet.initialize_initiator_session
      rng crng parameters rk ck pqr ct r = .ok (.Ok st, r₁) := by
  obtain ⟨⟨res, r'⟩, h, ⟨st, rfl⟩, rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.ratchet.initialize_initiator_session_spec
      rng crng H hH hinit parameters rk ck pqr ct r r₁ kp s hgen hag hs)
  exact ⟨st, h⟩

example
    (hinit : ∀ p : libsignal_protocol.spqr.Params, p.version = .V1 →
      p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : libsignal_protocol.pqxdh.RecipientParameters)
    (kp : libsignal_core.curve.KeyPair)
    (rk : libsignal_protocol.ratchet.keys.RootKey)
    (ck : libsignal_protocol.ratchet.keys.ChainKey)
    (pqr : Array Std.U8 32#usize) :
    ∃ st, libsignal_protocol.ratchet.initialize_recipient_session
      parameters kp rk ck pqr = .ok (.Ok st) := by
  obtain ⟨res, h, st, rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.ratchet.initialize_recipient_session_spec hinit parameters kp rk ck pqr)
  exact ⟨st, h⟩

example (id : libsignal_protocol.state.signed_prekey.SignedPreKeyId)
    (ts : libsignal_protocol.timestamp.Timestamp)
    (kp : libsignal_core.curve.KeyPair) (σ : Slice U8)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    ∃ r, libsignal_protocol.state.signed_prekey.GenericSignedPreKey.new.default
        libsignal_protocol.state.signedRecordInst id ts kp σ = .ok r ∧
      libsignal_protocol.state.signed_prekey.GenericSignedPreKey.key_pair.default
        libsignal_protocol.state.signedRecordInst r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) := by
  exact exists_ok_of_spec
    (libsignal_protocol.state.signedPreKeyRecord_new_spec id ts kp σ b c hb hc)

example (id : libsignal_protocol.state.kyber_prekey.KyberPreKeyId)
    (ts : libsignal_protocol.timestamp.Timestamp)
    (kp : libsignal_protocol.kem.KeyPair) (σ : Slice U8)
    (hkp : kp.public_key.key_type = .Kyber1024 ∧ kp.secret_key.key_type = .Kyber1024 ∧
      kp.public_key.key_data.data.length = 1568 ∧ kp.secret_key.key_data.data.length = 3168) :
    ∃ r, libsignal_protocol.state.signed_prekey.GenericSignedPreKey.new.default
        libsignal_protocol.state.kyberRecordInst id ts kp σ = .ok r ∧
      libsignal_protocol.state.signed_prekey.GenericSignedPreKey.key_pair.default
        libsignal_protocol.state.kyberRecordInst r = .ok (.Ok kp) := by
  exact exists_ok_of_spec (libsignal_protocol.state.kyberPreKeyRecord_new_spec id ts kp σ hkp)

example (id : libsignal_protocol.state.prekey.PreKeyId)
    (kp : libsignal_core.curve.KeyPair)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    ∃ r, libsignal_protocol.state.prekey.PreKeyRecord.new id kp = .ok r ∧
      libsignal_protocol.state.prekey.PreKeyRecord.key_pair r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) := by
  exact exists_ok_of_spec (libsignal_protocol.state.preKeyRecord_new_spec id kp b c hb hc)

example (version : Std.U8)
    (our_identity their_identity : libsignal_protocol.identity_key.IdentityKey)
    (root_key : libsignal_protocol.ratchet.keys.RootKey)
    (alice_base_key : libsignal_core.curve.PublicKey)
    (pq_ratchet_state : alloc.vec.Vec Std.U8) :
    ∃ st, libsignal_protocol.state.session.SessionState.new version our_identity their_identity
        root_key alice_base_key pq_ratchet_state = .ok st ∧
      st.session.receiver_chains = alloc.vec.Vec.new _ := by
  exact exists_ok_of_spec
    (libsignal_protocol.state.session.SessionState.new_spec version our_identity their_identity
      root_key alice_base_key pq_ratchet_state)

example (st : libsignal_protocol.state.session.SessionState)
    (sender : libsignal_core.curve.PublicKey)
    (chain_key : libsignal_protocol.ratchet.keys.ChainKey)
    (h : st.session.receiver_chains = alloc.vec.Vec.new _) :
    ∃ st', libsignal_protocol.state.session.SessionState.add_receiver_chain st sender chain_key =
      .ok st' := by
  obtain ⟨st', hst', _⟩ := exists_ok_of_spec
    (libsignal_protocol.state.session.SessionState.add_receiver_chain_spec st sender chain_key h)
  exact ⟨st', hst'⟩

example (st : libsignal_protocol.state.session.SessionState)
    (sender : libsignal_core.curve.KeyPair)
    (next_chain_key : libsignal_protocol.ratchet.keys.ChainKey) :
    ∃ st', libsignal_protocol.state.session.SessionState.set_sender_chain st sender
      next_chain_key = .ok st' := by
  obtain ⟨st', hst', _⟩ := exists_ok_of_spec
    (libsignal_protocol.state.session.SessionState.set_sender_chain_spec st sender next_chain_key)
  exact ⟨st', hst'⟩

example (st : libsignal_protocol.state.session.SessionState) (ct : Slice Std.U8) :
    st.set_kyber_ciphertext ct =
      .ok { session := { st.session with pending_kyber_pre_key := some (
          { pre_key_id := core.num.U32.MAX, ciphertext := alloc.slice.Slice.into_vec ct } :
            libsignal_protocol.proto.storage.session_structure.PendingKyberPreKey) } } := by
  obtain ⟨st', hst', rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.state.session.SessionState.set_kyber_ciphertext_spec st ct)
  exact hst'

example (st : libsignal_protocol.state.session.SessionState)
    (p : libsignal_protocol.proto.storage.session_structure.PendingKyberPreKey)
    (kid : libsignal_protocol.state.kyber_prekey.KyberPreKeyId)
    (h : st.session.pending_kyber_pre_key = some p) :
    st.set_unacknowledged_kyber_pre_key_id kid =
      .ok { session := { st.session with
        pending_kyber_pre_key := some { p with pre_key_id := kid } } } := by
  obtain ⟨st', hst', rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_spec
      st p kid h)
  exact hst'

-- Batch 4 (4 theorems, covering all 6 original branch theorems)

example (m : libsignal_protocol.protocol.PreKeySignalMessage) (s : String)
    (h : m.message_version = libsignal_protocol.protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "X3DH no longer supported") = .ok s) :
    libsignal_protocol.session_core.reject_pre_kyber_version m =
      .ok (.Err (libsignal_protocol.error.SignalProtocolError.InvalidMessage
        libsignal_protocol.protocol.CiphertextMessageType.PreKey s)) := by
  obtain ⟨r, hr, hrej, _⟩ := exists_ok_of_spec
    (libsignal_protocol.session_core.reject_pre_kyber_version_spec m s hs)
  rw [hr, hrej h]

example (m : libsignal_protocol.protocol.PreKeySignalMessage)
    (h : m.message_version ≠ libsignal_protocol.protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) :
    libsignal_protocol.session_core.reject_pre_kyber_version m = .ok (.Ok ()) := by
  have hs : Str.Insts.AllocBorrowToOwnedString.to_owned
      (toStr "X3DH no longer supported") = .ok "X3DH no longer supported" :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  obtain ⟨r, hr, _, hok⟩ := exists_ok_of_spec
    (libsignal_protocol.session_core.reject_pre_kyber_version_spec m _ hs)
  rw [hr, hok h]

example (m : libsignal_protocol.protocol.PreKeySignalMessage)
    (p : libsignal_protocol.protocol.KyberPayload) (h : m.kyber_payload = some p) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s) :
    libsignal_protocol.session_core.required_kyber_ciphertext m = .ok (.Ok p.ciphertext) := by
  obtain ⟨r, hr, rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.session_core.required_kyber_ciphertext_spec m p h s hs)
  exact hr

example (m : libsignal_protocol.protocol.PreKeySignalMessage)
    (p : libsignal_protocol.protocol.KyberPayload) (h : m.kyber_payload = some p) :
    libsignal_protocol.session_core.required_kyber_pre_key_id m = .ok (.Ok p.pre_key_id) := by
  have hs : Str.Insts.AllocBorrowToOwnedString.to_owned
      (toStr "missing pq pre-key ID") = .ok "missing pq pre-key ID" :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  obtain ⟨r, hr, hsome, _⟩ := exists_ok_of_spec
    (libsignal_protocol.session_core.required_kyber_pre_key_id_spec m _ hs)
  rw [hr, hsome p h]

example (m : libsignal_protocol.protocol.PreKeySignalMessage) (s : String)
    (h : m.kyber_payload = none)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq pre-key ID") = .ok s) :
    libsignal_protocol.session_core.required_kyber_pre_key_id m =
      .ok (.Err (libsignal_protocol.error.SignalProtocolError.InvalidMessage
        libsignal_protocol.protocol.CiphertextMessageType.PreKey s)) := by
  obtain ⟨r, hr, _, hnone⟩ := exists_ok_of_spec
    (libsignal_protocol.session_core.required_kyber_pre_key_id_spec m s hs)
  rw [hr, hnone h]

example (ik : libsignal_protocol.identity_key.IdentityKey)
    (B : libsignal_protocol.state.bundle.PreKeyBundle) (s₁ s₂ : Slice U8)
    (h₁ : libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s₁)
    (hv₁ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₁
      (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true)
    (h₂ : libsignal_protocol.kem.Key.serialize
      libsignal_protocol.kem.Public.Insts.Libsignal_protocolKemKeyKind
      B.kyber_pre_key.public_key = .ok s₂)
    (hv₂ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₂
      (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true) :
    libsignal_protocol.session_core.verify_bundle_signatures ik B = .ok (.Ok ()) := by
  obtain ⟨r, hr, rfl⟩ := exists_ok_of_spec
    (libsignal_protocol.session_core.verify_bundle_signatures_spec ik B s₁ s₂ h₁ hv₁ h₂ hv₂)
  exact hr

/-! ## 2. Automatic `step*` dispatch across all 32 migrated theorems and concrete consumers -/

/-- Batch 1 concrete consumer: `Box::<[u8]>::clone`, `to_owned`, `String::deref`, `str::as_bytes`,
and `str::len` compose automatically under `step*` on `""` and `"é"`. -/
theorem step_batch1_str_pipeline :
    (do
      let c ← BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8 core.clone.CloneGlobal
        (Slice.from ([] : List U8) (by scalar_tac))
      let s0 ← Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "")
      let s1 ← Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "é")
      let d0 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s0
      let d1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s1
      let b1 ← core.str.Str.as_bytes d1
      let n0 ← core.str.Str.len d0
      let n1 ← core.str.Str.len d1
      ok (c.length, b1.length, n0.val, n1.val)) ⦃ r => r = (0, 2, 0, 2) ⦄ := by
  have h0 : ("" : String).utf8ByteSize ≤ Usize.max := by
    change 0 ≤ Usize.max; scalar_tac
  have h1 : ("é" : String).utf8ByteSize ≤ Usize.max := by
    change 2 ≤ Usize.max; scalar_tac
  step*
  have hcl : c.length = 0 := by rw [c_post]; rfl
  have hbl : b1.length = 2 := by rw [b1_post, d1_post, s1_post]; rfl
  have hn0 : n0.val = 0 := by rw [n0_post, d0_post, s0_post]; rfl
  have hn1 : n1.val = 2 := by rw [n1_post, d1_post, s1_post]; rfl
  simp [hcl, hbl, hn0, hn1]

/-- Batch 1 concrete consumer: `str::split_at` on `"é"` at boundary offsets `0` and `2`, and on
`"PNI:é"` at offset `4`. -/
theorem step_batch1_split_at :
    (do
      let (a0, b0) ← core.str.Str.split_at (toStr "é") 0#usize
      let (a2, b2) ← core.str.Str.split_at (toStr "é") 2#usize
      let (p, q) ← core.str.Str.split_at (toStr "PNI:é") 4#usize
      ok (a0.val.length, b0.val.length, a2.val.length, b2.val.length,
        p.val.length, q.val.length)) ⦃ r => r = (0, 2, 2, 0, 4, 2) ⦄ := by
  have hb0 : core.str.Str.isCharBoundary (toStr "é") 0#usize = true := by decide +kernel
  have hb2 : core.str.Str.isCharBoundary (toStr "é") 2#usize = true := by decide +kernel
  have hb4 : core.str.Str.isCharBoundary (toStr "PNI:é") 4#usize = true := by decide +kernel
  step*
  simp only [a0_post, a0_post1, a2_post, a2_post1, p_post, p_post1, toStr,
    Slice.from_val, List.length_take, List.length_drop, List.length_map]
  decide +kernel

/-- Batch 1 concrete consumer: `Option` `Try::branch` / `FromResidual::from_residual`,
`Result::ok`, and `i32::ct_eq` on `0#i32` and `1#i32`. -/
theorem step_batch1_option_result_ct_eq :
    (do
      let bSome ← core.option.Option.Insts.CoreOpsTry_traitTry.branch (some 7#u8)
      let bNone ← core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option U8)
      let res ← core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        U8 none
      let oOk ← core.result.Result.ok (core.result.Result.Ok 7#u8 : core.result.Result U8 Unit)
      let oErr ← core.result.Result.ok (core.result.Result.Err () : core.result.Result U8 Unit)
      let cEq ← I32.Insts.SubtleConstantTimeEq.ct_eq 1#i32 1#i32
      let cNe ← I32.Insts.SubtleConstantTimeEq.ct_eq 0#i32 1#i32
      ok (bSome, bNone, res, oOk, oErr, cEq, cNe)) ⦃ r =>
        r = (.Continue 7#u8, .Break none, none, some 7#u8, none, 1#u8, 0#u8) ⦄ := by
  step*

-- Batch 2 `step*` firing checks (all 5 theorems)

theorem step_batch2_strip_pni_prefix :
    libsignal_core.address.strip_pni_prefix (toStr "PNI:é") ⦃ _ => True ⦄ := by
  have hv := alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_isValidUTF8 "PNI:é"
    (toStr "PNI:é")
    (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_toStr "PNI:é" (by
      change 6 ≤ U32.max; scalar_tac))
  step*

theorem step_batch2_address_and_pubkey
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8)
    (s1 s2 : libsignal_core.address.ServiceId)
    (pk1 pk2 : libsignal_core.curve.PublicKey) :
    (do
      let _ ← libsignal_core.address.ServiceId.parse_from_service_id_string.try_parse_hyphenated x
      let _ ← libsignal_core.address.ServiceId.parse_from_service_id_string x
      let _ ← libsignal_core.address.ServiceId.Insts.CoreCmpPartialEqServiceId.eq s1 s2
      let _ ← libsignal_core.curve.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq pk1 pk2
      ok ()) ⦃ _ => True ⦄ := by
  step*

-- Batch 3 `step*` firing checks (all 13 theorems)

theorem step_batch3_spqr_chain_params :
    (do
      let _ ← libsignal_protocol.ratchet.spqr_chain_params true
      let _ ← libsignal_protocol.ratchet.spqr_chain_params false
      ok ()) ⦃ _ => True ⦄ := by
  step*

theorem step_batch3_is_same_account
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (ik1 : libsignal_protocol.identity_key.IdentityKey)
    (a1 : libsignal_core.address.ProtocolAddress)
    (ik2 : libsignal_protocol.identity_key.IdentityKey)
    (a2 : libsignal_core.address.ProtocolAddress)
    (h1 : a1.name.utf8ByteSize ≤ Usize.max)
    (h2 : a2.name.utf8ByteSize ≤ Usize.max) :
    libsignal_protocol.identity_key.IdentityKey.is_same_account ik1 a1 ik2 a2 ⦃ _ => True ⦄ := by
  step*

theorem step_batch3_ratchet
    {R : Type _} (rng : libsignal_protocol.rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R)
    (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256RfcContract H)
    (hinit : ∀ p : libsignal_protocol.spqr.Params, p.version = .V1 →
      p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (ip : libsignal_protocol.pqxdh.InitiatorParameters)
    (rp : libsignal_protocol.pqxdh.RecipientParameters)
    (rk : libsignal_protocol.ratchet.keys.RootKey)
    (ck : libsignal_protocol.ratchet.keys.ChainKey)
    (pqr : Array Std.U8 32#usize) (ct : Slice Std.U8) (r r₁ : R)
    (kp : libsignal_core.curve.KeyPair) (s : Slice Std.U8)
    (hgen : libsignal_core.curve.KeyPair.generate rng crng r = .ok (kp, r₁))
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement kp.private_key
      ip.their_ratchet_key = .ok (.Ok s))
    (hs : s.length = 32) :
    (do
      let _ ← libsignal_protocol.ratchet.keys.RootKey.create_chain rk ip.their_ratchet_key
        kp.private_key
      let _ ← libsignal_protocol.ratchet.initialize_initiator_session
        rng crng ip rk ck pqr ct r
      let _ ← libsignal_protocol.ratchet.initialize_recipient_session rp kp rk ck pqr
      ok ()) ⦃ _ => True ⦄ := by
  step*

theorem step_batch3_prekey_records
    (sid : libsignal_protocol.state.signed_prekey.SignedPreKeyId)
    (kid : libsignal_protocol.state.kyber_prekey.KyberPreKeyId)
    (pid : libsignal_protocol.state.prekey.PreKeyId)
    (ts : libsignal_protocol.timestamp.Timestamp)
    (kp : libsignal_core.curve.KeyPair)
    (kkp : libsignal_protocol.kem.KeyPair)
    (σ : Slice U8)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c)
    (hkp : kkp.public_key.key_type = .Kyber1024 ∧ kkp.secret_key.key_type = .Kyber1024 ∧
      kkp.public_key.key_data.data.length = 1568 ∧ kkp.secret_key.key_data.data.length = 3168) :
    (do
      let _ ← libsignal_protocol.state.signed_prekey.GenericSignedPreKey.new.default
        libsignal_protocol.state.signedRecordInst sid ts kp σ
      let _ ← libsignal_protocol.state.signed_prekey.GenericSignedPreKey.new.default
        libsignal_protocol.state.kyberRecordInst kid ts kkp σ
      let _ ← libsignal_protocol.state.prekey.PreKeyRecord.new pid kp
      ok ()) ⦃ _ => True ⦄ := by
  step*

/-- Batch 3 chained consumer: all five `SessionState` setters compose sequentially inside one
`do` block using `step*`, carrying `receiver_chains = new` and `pending_kyber_pre_key = some ...`
automatically. -/
theorem step_batch3_session_state_pipeline
    (version : Std.U8)
    (our_id their_id : libsignal_protocol.identity_key.IdentityKey)
    (rk : libsignal_protocol.ratchet.keys.RootKey)
    (base : libsignal_core.curve.PublicKey)
    (pqr_state : alloc.vec.Vec Std.U8)
    (sender_pk : libsignal_core.curve.PublicKey)
    (sender_kp : libsignal_core.curve.KeyPair)
    (ck : libsignal_protocol.ratchet.keys.ChainKey)
    (ct : Slice Std.U8)
    (kid : libsignal_protocol.state.kyber_prekey.KyberPreKeyId) :
    (do
      let st0 ← libsignal_protocol.state.session.SessionState.new
        version our_id their_id rk base pqr_state
      let st1 ← libsignal_protocol.state.session.SessionState.add_receiver_chain st0 sender_pk ck
      let st2 ← libsignal_protocol.state.session.SessionState.set_sender_chain st1 sender_kp ck
      let st3 ← st2.set_kyber_ciphertext ct
      let st4 ← st3.set_unacknowledged_kyber_pre_key_id kid
      ok st4) ⦃ st4 =>
        ∃ p, st4.session.pending_kyber_pre_key = some p ∧ p.pre_key_id = kid ⦄ := by
  step*
  · exact { pre_key_id := core.num.U32.MAX, ciphertext := alloc.slice.Slice.into_vec ct }
  · simp [st3_post]
  · rw [st4_post]
    exact ⟨_, rfl, rfl⟩

-- Batch 4 `step*` firing checks (all 4 theorems, including concrete versions `3#u8` and `4#u8`)

/-- Batch 4 concrete consumer: `reject_pre_kyber_version` rejects version `3#u8` and accepts
version `4#u8` under `step*`. -/
theorem step_batch4_reject_pre_kyber_versions
    (m : libsignal_protocol.protocol.PreKeySignalMessage) :
    (do
      let r3 ← libsignal_protocol.session_core.reject_pre_kyber_version
        { m with message_version := 3#u8 }
      let r4 ← libsignal_protocol.session_core.reject_pre_kyber_version
        { m with message_version := 4#u8 }
      ok (r3, r4)) ⦃ res =>
        res = (.Err (libsignal_protocol.error.SignalProtocolError.InvalidMessage
          libsignal_protocol.protocol.CiphertextMessageType.PreKey "X3DH no longer supported"),
          .Ok ()) ⦄ := by
  have hs : Str.Insts.AllocBorrowToOwnedString.to_owned
      (toStr "X3DH no longer supported") = .ok "X3DH no longer supported" :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  step*
  have h3 : r3 = .Err (libsignal_protocol.error.SignalProtocolError.InvalidMessage
      libsignal_protocol.protocol.CiphertextMessageType.PreKey "X3DH no longer supported") :=
    r3_post (by simp [libsignal_protocol.protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION])
  have h4 : r4 = .Ok () := r4_post1 (by
    simp [libsignal_protocol.protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION])
  simp [h3, h4]

/-- Batch 4 consumer: `required_kyber_pre_key_id` and `required_kyber_ciphertext` compose under
`step*` when a Kyber payload is present. -/
theorem step_batch4_required_kyber_present
    (m : libsignal_protocol.protocol.PreKeySignalMessage)
    (p : libsignal_protocol.protocol.KyberPayload)
    (h : m.kyber_payload = some p) :
    (do
      let kid ← libsignal_protocol.session_core.required_kyber_pre_key_id m
      let ct ← libsignal_protocol.session_core.required_kyber_ciphertext m
      ok (kid, ct)) ⦃ res => res = (.Ok p.pre_key_id, .Ok p.ciphertext) ⦄ := by
  have hsId : Str.Insts.AllocBorrowToOwnedString.to_owned
      (toStr "missing pq pre-key ID") = .ok "missing pq pre-key ID" :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  have hsCt : Str.Insts.AllocBorrowToOwnedString.to_owned
      (toStr "missing pq ciphertext") = .ok "missing pq ciphertext" :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  step*

/-- Batch 4 consumer: `required_kyber_pre_key_id` rejects a message with `kyber_payload = none`
under `step*`. -/
theorem step_batch4_required_kyber_absent
    (m : libsignal_protocol.protocol.PreKeySignalMessage) :
    libsignal_protocol.session_core.required_kyber_pre_key_id
        { m with kyber_payload := none } ⦃ r =>
      r = .Err (libsignal_protocol.error.SignalProtocolError.InvalidMessage
        libsignal_protocol.protocol.CiphertextMessageType.PreKey "missing pq pre-key ID") ⦄ := by
  have hsId : Str.Insts.AllocBorrowToOwnedString.to_owned
      (toStr "missing pq pre-key ID") = .ok "missing pq pre-key ID" :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  step*

/-- Batch 4 consumer: `verify_bundle_signatures` fires automatically under `step*`. -/
theorem step_batch4_verify_bundle_signatures
    (ik : libsignal_protocol.identity_key.IdentityKey)
    (B : libsignal_protocol.state.bundle.PreKeyBundle) (s₁ s₂ : Slice U8)
    (h₁ : libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s₁)
    (hv₁ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₁
      (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true)
    (h₂ : libsignal_protocol.kem.Key.serialize
      libsignal_protocol.kem.Public.Insts.Libsignal_protocolKemKeyKind
      B.kyber_pre_key.public_key = .ok s₂)
    (hv₂ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₂
      (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true) :
    libsignal_protocol.session_core.verify_bundle_signatures ik B ⦃ r => r = .Ok () ⦄ := by
  step*

/-! ## 3. Negative controls: panics and divergence fail total `WP.spec` -/

theorem neg_invalid_utf8_to_owned :
    ¬ (Str.Insts.AllocBorrowToOwnedString.to_owned
      (Slice.from [0xFF#u8] (by scalar_tac)) ⦃ _ => True ⦄) := by
  rw [Str.Insts.AllocBorrowToOwnedString.to_owned_invalid]
  simp

theorem neg_invalid_boundary_split_at :
    ¬ (core.str.Str.split_at (toStr "é") 1#usize ⦃ _ _ => True ⦄) := by
  rw [core.str.Str.split_at_not_boundary _ _ (by decide +kernel)]
  simp

theorem neg_past_end_split_at :
    ¬ (core.str.Str.split_at (toStr "é") 3#usize ⦃ _ _ => True ⦄) := by
  rw [core.str.Str.split_at_past_end _ _ (by decide +kernel)]
  simp

theorem neg_missing_pending_kyber_id
    (st : libsignal_protocol.state.session.SessionState)
    (kid : libsignal_protocol.state.kyber_prekey.KyberPreKeyId)
    (h : st.session.pending_kyber_pre_key = none) :
    ¬ (st.set_unacknowledged_kyber_pre_key_id kid ⦃ _ => True ⦄) := by
  rw [libsignal_protocol.state.session.SessionState.set_unacknowledged_kyber_pre_key_id_none
    st kid h]
  simp

theorem neg_div_not_wp : ¬ ((Result.div : Result Nat) ⦃ _ => True ⦄) := by
  simp

theorem neg_panic_not_wp : ¬ ((Result.fail .panic : Result Nat) ⦃ _ => True ⦄) := by
  simp

/-! ## 4. Axiom checks on named fixture theorems (zero `sorryAx`) -/

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch1_str_pipeline' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch1_str_pipeline

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch1_split_at' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch1_split_at

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch1_option_result_ct_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch1_option_result_ct_eq

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch2_strip_pni_prefix' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch2_strip_pni_prefix

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch2_address_and_pubkey' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 uuid.error.Error,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch2_address_and_pubkey

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch3_spqr_chain_params' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch3_spqr_chain_params

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch3_is_same_account' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 uuid.error.Error,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch3_is_same_account

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch3_ratchet' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 alloc.vec.Vec.remove,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch3_ratchet

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch3_prekey_records' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch3_prekey_records

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch3_session_state_pipeline' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.remove]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch3_session_state_pipeline

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.neg_invalid_utf8_to_owned' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_invalid_utf8_to_owned

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.neg_invalid_boundary_split_at' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_invalid_boundary_split_at

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.neg_past_end_split_at' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_past_end_split_at

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.neg_missing_pending_kyber_id' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_missing_pending_kyber_id

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.neg_div_not_wp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_div_not_wp

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.neg_panic_not_wp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neg_panic_not_wp

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch4_reject_pre_kyber_versions' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch4_reject_pre_kyber_versions

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch4_required_kyber_present' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch4_required_kyber_present

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch4_required_kyber_absent' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch4_required_kyber_absent

/--
info: 'ProtocolsTest.Libsignal.StepFixtures.step_batch4_verify_bundle_signatures' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_batch4_verify_bundle_signatures

end ProtocolsTest.Libsignal.StepFixtures
