/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.SessionCore.ChooseInitiatorKeys
import Libsignal.Proofs.Protocol.SessionCore.RejectPreKyberVersion
import Libsignal.Proofs.Protocol.SessionCore.RequiredKyberCiphertext
import Libsignal.Proofs.Protocol.SessionCore.RequiredKyberPreKeyId
import Libsignal.Proofs.Protocol.SessionCore.ReuseMatchingSession
import Libsignal.Proofs.Protocol.SessionCore.SetUnacknowledgedPrekeyIds
import Libsignal.Proofs.Protocol.SessionCore.StartInitiatorSession
import Libsignal.Proofs.Protocol.SessionCore.StartResponderSession
import Libsignal.Proofs.Protocol.SessionCore.VerifyBundleSignatures

/-!
# Spec summary: `rust/protocol/src/session_core.rs`

This file freezes the specifications of the items of `rust/protocol/src/session_core.rs`. Each
theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
-/

/-! ## `set_unacknowledged_prekey_ids` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.set_unacknowledged_prekey_ids_eq
    (st : state.session.SessionState)
    (opkId : Option state.prekey.PreKeyId) (B : state.bundle.PreKeyBundle)
    (kp : libsignal_core.curve.KeyPair) (now : std.time.SystemTime)
    (p : proto.storage.session_structure.PendingKyberPreKey)
    (hp : st.session.pending_kyber_pre_key = some p) :
    set_unacknowledged_prekey_ids st opkId B kp now = (do
      let st₁ ← st.set_unacknowledged_pre_key_message opkId B.ec_signed_pre_key.id
        kp.public_key now
      .ok (.Ok (), { session := { st₁.session with
        pending_kyber_pre_key := some { p with pre_key_id := B.kyber_pre_key.id } } }))

/--
info: 'libsignal_protocol.session_core.set_unacknowledged_prekey_ids_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 std.time.SystemTime,
 std.time.SystemTimeError,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.unwrap_or_default,
 core.time.Duration.as_secs,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 core.time.Duration.Insts.CoreDefaultDefault.default]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.set_unacknowledged_prekey_ids_eq

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.set_unacknowledged_prekey_ids_none
    (st : state.session.SessionState)
    (opkId : Option state.prekey.PreKeyId) (B : state.bundle.PreKeyBundle)
    (kp : libsignal_core.curve.KeyPair) (now : std.time.SystemTime)
    (hp : st.session.pending_kyber_pre_key = none) :
    set_unacknowledged_prekey_ids st opkId B kp now = (do
      let _ ← st.set_unacknowledged_pre_key_message opkId B.ec_signed_pre_key.id
        kp.public_key now
      .fail .panic)

/--
info: 'libsignal_protocol.session_core.set_unacknowledged_prekey_ids_none' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 std.time.SystemTime,
 std.time.SystemTimeError,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.unwrap_or_default,
 core.time.Duration.as_secs,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 core.time.Duration.Insts.CoreDefaultDefault.default]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.set_unacknowledged_prekey_ids_none

/-! ## `reuse_matching_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.reuse_matching_session_new_fresh
    (m : protocol.PreKeySignalMessage) (fresh : state.session.SessionRecord)
    (hf : state.session.SessionRecord.new_fresh = .ok fresh) :
    reuse_matching_session m fresh = .ok (.Ok false, fresh)

/--
info: 'libsignal_protocol.session_core.reuse_matching_session_new_fresh' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.reuse_matching_session_new_fresh

/-! ## `reject_pre_kyber_version` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.reject_pre_kyber_version_x3dh
    (m : protocol.PreKeySignalMessage) (s : String)
    (h : m.message_version = protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "X3DH no longer supported") = .ok s) :
    reject_pre_kyber_version m =
      .ok (.Err (error.SignalProtocolError.InvalidMessage protocol.CiphertextMessageType.PreKey s))

/--
info: 'libsignal_protocol.session_core.reject_pre_kyber_version_x3dh' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.reject_pre_kyber_version_x3dh

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.reject_pre_kyber_version_ok
    (m : protocol.PreKeySignalMessage)
    (h : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) :
    reject_pre_kyber_version m = .ok (.Ok ())

/--
info: 'libsignal_protocol.session_core.reject_pre_kyber_version_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.reject_pre_kyber_version_ok

/-! ## `required_kyber_pre_key_id` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.required_kyber_pre_key_id_some
    (m : protocol.PreKeySignalMessage)
    (p : protocol.KyberPayload) (h : m.kyber_payload = some p) :
    required_kyber_pre_key_id m = .ok (.Ok p.pre_key_id)

/--
info: 'libsignal_protocol.session_core.required_kyber_pre_key_id_some' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.required_kyber_pre_key_id_some

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.required_kyber_pre_key_id_none
    (m : protocol.PreKeySignalMessage) (s : String)
    (h : m.kyber_payload = none)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq pre-key ID") = .ok s) :
    required_kyber_pre_key_id m =
      .ok (.Err (error.SignalProtocolError.InvalidMessage
        protocol.CiphertextMessageType.PreKey s))

/--
info: 'libsignal_protocol.session_core.required_kyber_pre_key_id_none' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.required_kyber_pre_key_id_none

/-! ## `required_kyber_ciphertext` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.required_kyber_ciphertext_some
    (m : protocol.PreKeySignalMessage)
    (p : protocol.KyberPayload) (h : m.kyber_payload = some p) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s) :
    required_kyber_ciphertext m = .ok (.Ok p.ciphertext)

/--
info: 'libsignal_protocol.session_core.required_kyber_ciphertext_some' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.required_kyber_ciphertext_some

/-! ## `verify_bundle_signatures` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.verify_bundle_signatures_ok
    (ik : identity_key.IdentityKey)
    (B : state.bundle.PreKeyBundle) (s₁ s₂ : Slice U8)
    (h₁ : libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s₁)
    (hv₁ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₁
      (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true)
    (h₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind
      B.kyber_pre_key.public_key = .ok s₂)
    (hv₂ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₂
      (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true) :
    verify_bundle_signatures ik B = .ok (.Ok ())

/--
info: 'libsignal_protocol.session_core.verify_bundle_signatures_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.verify_bundle_signatures_ok

/-! ## `choose_initiator_keys` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.choose_initiator_keys_eq {R : Type _}
    (rng : rand_1.rng.Rng R) (crng : rand_core_1.CryptoRng R) (B : state.bundle.PreKeyBundle)
    (r : R) :
    choose_initiator_keys rng crng B r = (do
      let (kp, r₁) ← libsignal_core.curve.KeyPair.generate rng crng r
      .ok (.Ok (kp, B.ec_signed_pre_key.public_key, B.kyber_pre_key.public_key,
        B.pre_key_id), r₁))

/--
info: 'libsignal_protocol.session_core.choose_initiator_keys_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.choose_initiator_keys_eq

/-! ## `start_initiator_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.start_initiator_session_eq {R : Type _}
    (rng : rand_1.rng.Rng R) (crng : rand_core_1.CryptoRng R)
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
        | .Err e => .ok (.Err e, csprng1))

/--
info: 'libsignal_protocol.session_core.start_initiator_session_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 alloc.vec.Vec.remove,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.start_initiator_session_eq

/-! ## `start_responder_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.start_responder_session_eq
    (message : protocol.PreKeySignalMessage)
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
        | .Err e => .ok (.Err e))

/--
info: 'libsignal_protocol.session_core.start_responder_session_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.start_responder_session_eq

/-! ## `reuse_matching_session` (arbitrary session record) -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.reuse_matching_session_spec
    (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hRem : state.session.SessionRecord.VecRemoveContract)
    (hPop : state.session.SessionRecord.VecPopContract)
    (hDec : ∀ s : Slice Std.U8,
      libsignal_core.curve.PublicKey.serialize m.base_key = .ok s →
      (∀ cur, record.current_session = some cur →
        ¬ state.session.SessionRecord.SessionMatches cur
            (UScalar.cast .U32 m.message_version) s) →
      state.session.SessionRecord.FindPreviousDecodeTrace record
        (UScalar.cast .U32 m.message_version) s decodePrev)
    (hEnc : ∀ s : Slice Std.U8,
      libsignal_core.curve.PublicKey.serialize m.base_key = .ok s →
      (∀ cur, record.current_session = some cur →
        ¬ state.session.SessionRecord.SessionMatches cur
            (UScalar.cast .U32 m.message_version) s) →
      state.session.SessionRecord.HasFirstArchiveMatch record
        (UScalar.cast .U32 m.message_version) s decodePrev →
      state.session.SessionRecord.PromoteOldEncodeTrace record) :
    reuse_matching_session m record ⦃ res record' =>
      (record.previous_sessions.length ≤ 40 → record'.previous_sessions.length ≤ 40) ∧
      ∃ s : Slice Std.U8,
        libsignal_core.curve.PublicKey.serialize m.base_key = .ok s ∧
        let ver := UScalar.cast .U32 m.message_version
        ( state.session.SessionRecord.promote_matching_session record ver s =
            .ok (.Ok false, record) ∧
          res = .Ok false ∧ record' = record ) ∨
        ( ∃ ss : state.session.SessionState,
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Ok true, record') ∧
            record'.current_session = some ss ∧
            state.session.SessionState.remote_identity_key ss =
              .ok (.Ok (some m.identity_key)) ∧
            res = .Ok true ) ∨
        ( ∃ ss : state.session.SessionState,
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Ok true, record') ∧
            record'.current_session = some ss ∧
            (state.session.SessionState.remote_identity_key ss = .ok (.Ok none) ∨
              ∃ ik, state.session.SessionState.remote_identity_key ss = .ok (.Ok (some ik)) ∧
                ik ≠ m.identity_key) ∧
            res = .Err (.InvalidMessage .PreKey
              "remote identity key not consistent with previously-established session") ) ∨
        ( ∃ e : state.session.InvalidSessionError,
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Err e, record) ∧
            res = .Err (.InvalidSessionStructure e) ∧ record' = record ) ∨
        ( ∃ (ss : state.session.SessionState) (e : state.session.InvalidSessionError),
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Ok true, record') ∧
            record'.current_session = some ss ∧
            state.session.SessionState.remote_identity_key ss = .ok (.Err e) ∧
            res = .Err (.InvalidSessionStructure e) ) ⦄

/--
info: 'libsignal_protocol.session_core.reuse_matching_session_spec' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.reuse_matching_session_spec

/-! ## Total weakest-precondition specifications -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.reject_pre_kyber_version_spec
    (m : protocol.PreKeySignalMessage) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "X3DH no longer supported") = .ok s) :
    reject_pre_kyber_version m ⦃ r =>
      (m.message_version = protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION →
        r = .Err (error.SignalProtocolError.InvalidMessage
          protocol.CiphertextMessageType.PreKey s)) ∧
      (m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION → r = .Ok ()) ⦄

/--
info: 'libsignal_protocol.session_core.reject_pre_kyber_version_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.reject_pre_kyber_version_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.required_kyber_pre_key_id_spec
    (m : protocol.PreKeySignalMessage) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq pre-key ID") = .ok s) :
    required_kyber_pre_key_id m ⦃ r =>
      (∀ p, m.kyber_payload = some p → r = .Ok p.pre_key_id) ∧
      (m.kyber_payload = none →
        r = .Err (error.SignalProtocolError.InvalidMessage
          protocol.CiphertextMessageType.PreKey s)) ⦄

/--
info: 'libsignal_protocol.session_core.required_kyber_pre_key_id_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.required_kyber_pre_key_id_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.required_kyber_ciphertext_spec
    (m : protocol.PreKeySignalMessage)
    (p : protocol.KyberPayload) (h : m.kyber_payload = some p) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s) :
    required_kyber_ciphertext m ⦃ r => r = .Ok p.ciphertext ⦄

/--
info: 'libsignal_protocol.session_core.required_kyber_ciphertext_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.required_kyber_ciphertext_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.session_core in
recall libsignal_protocol.session_core.verify_bundle_signatures_spec
    (ik : identity_key.IdentityKey)
    (B : state.bundle.PreKeyBundle) (s₁ s₂ : Slice U8)
    (h₁ : libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s₁)
    (hv₁ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₁
      (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true)
    (h₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind
      B.kyber_pre_key.public_key = .ok s₂)
    (hv₂ : libsignal_core.curve.PublicKey.verify_signature ik.public_key s₂
      (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true) :
    verify_bundle_signatures ik B ⦃ r => r = .Ok () ⦄

/--
info: 'libsignal_protocol.session_core.verify_bundle_signatures_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.session_core.verify_bundle_signatures_spec
