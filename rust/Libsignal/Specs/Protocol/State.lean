/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.State.PreKeyRecords

/-!
# Spec summary: the prekey records of `rust/protocol/src/state/`

This file freezes the specifications of the prekey records of `rust/protocol/src/state/`:
`signed_prekey.rs`, `kyber_prekey.rs` and `prekey.rs`. Each theorem is restated with `recall` and
has a `#guard_msgs` check on the axioms it depends on. A definition has only the axiom check. The
summary of `rust/protocol/src/state/session.rs` is `Specs/Protocol/State/Session.lean`.

The closures of the two record instances list the outside items that the instances reach through
their other methods, such as the protobuf encoding and the record decoder, as well as those that
`new` and `key_pair` call. A theorem about a record instance inherits the closure of the instance.
-/

/-! ## The record instances and clamped EC key pairs -/

/--
info: 'libsignal_protocol.state.signedRecordInst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.signedRecordInst

/--
info: 'libsignal_protocol.state.kyberRecordInst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.kyberRecordInst

/--
info: 'libsignal_protocol.state.ECKeyPairClamped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.ECKeyPairClamped

/-! ## `GenericSignedPreKey::new` and `GenericSignedPreKey::key_pair` on `SignedPreKeyRecord` -/

open Aeneas Aeneas.Std libsignal_protocol libsignal_protocol.state in
recall libsignal_protocol.state.signedPreKeyRecord_key_pair_new
    (id : signed_prekey.SignedPreKeyId)
    (ts : timestamp.Timestamp) (kp : libsignal_core.curve.KeyPair) (σ : Slice U8)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    ∃ r, signed_prekey.GenericSignedPreKey.new.default signedRecordInst id ts kp σ = .ok r ∧
      signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } })

/--
info: 'libsignal_protocol.state.signedPreKeyRecord_key_pair_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.signedPreKeyRecord_key_pair_new

/-! ## `GenericSignedPreKey::new` and `GenericSignedPreKey::key_pair` on `KyberPreKeyRecord` -/

open Aeneas Aeneas.Std libsignal_protocol libsignal_protocol.state in
recall libsignal_protocol.state.kyberPreKeyRecord_key_pair_new
    (id : kyber_prekey.KyberPreKeyId)
    (ts : timestamp.Timestamp) (kp : kem.KeyPair) (σ : Slice U8)
    (hkp : kp.public_key.key_type = .Kyber1024 ∧ kp.secret_key.key_type = .Kyber1024 ∧
      kp.public_key.key_data.data.length = 1568 ∧ kp.secret_key.key_data.data.length = 3168) :
    ∃ r, signed_prekey.GenericSignedPreKey.new.default kyberRecordInst id ts kp σ = .ok r ∧
      signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst r = .ok (.Ok kp)

/--
info: 'libsignal_protocol.state.kyberPreKeyRecord_key_pair_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.kyberPreKeyRecord_key_pair_new

/-! ## `PreKeyRecord::new` and `PreKeyRecord::key_pair` -/

open Aeneas Aeneas.Std libsignal_protocol libsignal_protocol.state in
recall libsignal_protocol.state.preKeyRecord_key_pair_new
    (id : prekey.PreKeyId) (kp : libsignal_core.curve.KeyPair)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    ∃ r, prekey.PreKeyRecord.new id kp = .ok r ∧
      prekey.PreKeyRecord.key_pair r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } })

/--
info: 'libsignal_protocol.state.preKeyRecord_key_pair_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.preKeyRecord_key_pair_new

open Aeneas Aeneas.Std libsignal_protocol libsignal_protocol.state in
recall libsignal_protocol.state.signedPreKeyRecord_new_spec
    (id : signed_prekey.SignedPreKeyId)
    (ts : timestamp.Timestamp) (kp : libsignal_core.curve.KeyPair) (σ : Slice U8)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    signed_prekey.GenericSignedPreKey.new.default signedRecordInst id ts kp σ ⦃ r =>
      signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) ⦄

/--
info: 'libsignal_protocol.state.signedPreKeyRecord_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.signedPreKeyRecord_new_spec

open Aeneas Aeneas.Std libsignal_protocol libsignal_protocol.state in
recall libsignal_protocol.state.kyberPreKeyRecord_new_spec
    (id : kyber_prekey.KyberPreKeyId)
    (ts : timestamp.Timestamp) (kp : kem.KeyPair) (σ : Slice U8)
    (hkp : kp.public_key.key_type = .Kyber1024 ∧ kp.secret_key.key_type = .Kyber1024 ∧
      kp.public_key.key_data.data.length = 1568 ∧ kp.secret_key.key_data.data.length = 3168) :
    signed_prekey.GenericSignedPreKey.new.default kyberRecordInst id ts kp σ ⦃ r =>
      signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst r = .ok (.Ok kp) ⦄

/--
info: 'libsignal_protocol.state.kyberPreKeyRecord_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.kyberPreKeyRecord_new_spec

open Aeneas Aeneas.Std libsignal_protocol libsignal_protocol.state in
recall libsignal_protocol.state.preKeyRecord_new_spec
    (id : prekey.PreKeyId) (kp : libsignal_core.curve.KeyPair)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    prekey.PreKeyRecord.new id kp ⦃ r =>
      prekey.PreKeyRecord.key_pair r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) ⦄

/--
info: 'libsignal_protocol.state.preKeyRecord_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.preKeyRecord_new_spec
