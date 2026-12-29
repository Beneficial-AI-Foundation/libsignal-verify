/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Core.Curve.PublicKey
import Libsignal.Proofs.Protocol.Kem.Key

/-! # Round trips of the prekey records

A prekey record stores the serialized halves of a key pair. Its `key_pair` method deserializes
them again. This file states that a record built from a key pair returns that key pair, for the
three records that PQXDH reads:

* `signedPreKeyRecord_key_pair_new`: the signed EC prekey record, built with the default `new` of
  `GenericSignedPreKey` and read with its default `key_pair`;
* `kyberPreKeyRecord_key_pair_new`: the signed Kyber prekey record, through the same two default
  methods;
* `preKeyRecord_key_pair_new`: the one-time EC prekey record, through `PreKeyRecord::new` and
  `PreKeyRecord::key_pair`.

`signedRecordInst` and `kyberRecordInst` name the two extracted `GenericSignedPreKey` instances.
`ECKeyPairClamped` states that the private half of an EC key pair holds bytes that
`clamp_integer` returns unchanged.

Both signed records hold for every timestamp and signature. The one-time constructor takes
neither. Reading an EC private key clamps its bytes with `clamp_integer`, an outside call, so the
two EC statements assume its return value `c` on the private bytes `b` and return the key pair with
the private bytes `c`. The public half comes back unchanged, whether or not it matches the private
half. With `c = b` the record returns the original key pair. A Kyber key pair comes back unchanged
when both keys are Kyber1024 keys with 1568 public and 3168 secret bytes.

The EC public-key decoder splits its input with `split_first` and `split_first_chunk`, whose
definitions are hand models of the Rust core slice functions. The proofs unfold them.

**Source**: rust/protocol/src/state/signed_prekey.rs, lines 59:4-74:5 (`GenericSignedPreKey::new`)
and 106:4-111:5 (`GenericSignedPreKey::key_pair`); rust/protocol/src/state/prekey.rs, lines
32:4-42:5 (`PreKeyRecord::new`) and 55:4-60:5 (`PreKeyRecord::key_pair`); rust/core/src/curve.rs,
lines 84:4-105:5 (`PublicKey::deserialize`) and 242:4-251:5 (`PrivateKey::deserialize`);
rust/protocol/src/kem.rs, lines 338:4-350:5 (`Key::deserialize`) of the work copy that Aeneas
reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.state

noncomputable section

/-- The extracted `GenericSignedPreKey` instance of the signed EC prekey record. -/
abbrev signedRecordInst :=
  signed_prekey.SignedPreKeyRecord.Insts.Libsignal_protocolStateSigned_prekeyGenericSignedPreKeyKeyPairSignedPreKeyIdPublicKeyPrivateKey

/-- The extracted `GenericSignedPreKey` instance of the signed Kyber prekey record. -/
abbrev kyberRecordInst :=
  kyber_prekey.KyberPreKeyRecord.Insts.Libsignal_protocolStateSigned_prekeyGenericSignedPreKeyKeyPairKyberPreKeyIdKeyPublicKeySecret

end

/-- The private half of the EC key pair `kp` holds bytes `b` that `clamp_integer` returns
unchanged. -/
def ECKeyPairClamped (kp : libsignal_core.curve.KeyPair) : Prop :=
  ∃ b, kp.private_key.key = .DjbPrivateKey b ∧
    curve25519_dalek.scalar.clamp_integer b = .ok b

/-! ## Serialization and deserialization of the keys -/

private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

/-- Copying a byte slice into a vector returns the vector of that slice. -/
private theorem toVec_u8 (s : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok { slice := s } := by
  obtain ⟨w, hw, hsw⟩ := exists_ok_of_spec
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
  rw [hw, hsw]

private theorem deref_mk (s : Slice U8) : alloc.vec.Vec.deref { slice := s } = s :=
  Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])

/-- Deserialization of the byte `5` followed by the 32 bytes `v` returns the Djb public key with
the bytes `v`. -/
private theorem ecPublic_deserialize (s : Slice U8) (v : Array U8 32#usize)
    (hs : s.val = 5#u8 :: v.val) :
    libsignal_core.curve.PublicKey.deserialize s = ok (.Ok { key := .DjbPublicKey v }) := by
  have hv : v.val.length = 32 := by simp
  obtain ⟨tl, htl, hsf⟩ : ∃ tl : Slice U8, tl.val = v.val ∧
      core.slice.Slice.split_first s = ok (some (5#u8, tl)) := by
    unfold core.slice.Slice.split_first
    split
    · simp_all
    · rename_i x xs h
      rw [hs] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, by simp [hs], rfl⟩
  have hchunk : core.slice.Slice.split_first_chunk 32#usize tl =
      ok (some (v, Slice.from [] (by simp))) := by
    unfold core.slice.Slice.split_first_chunk
    split
    · congr 3
      · apply Std.Array.ext
        simp [htl, hv]
      · apply Slice.ext
        simp [htl, hv]
    · simp_all [Slice.length]
  obtain ⟨i1, hlen, -⟩ := exists_ok_of_spec (UScalar.add_spec (x := Slice.len tl)
    (y := 1#usize) (by simp only [Slice.len, htl, hv]; scalar_tac))
  have htry : libsignal_core.curve.KeyType.Insts.CoreConvertTryFromU8CurveError.try_from 5#u8 =
      ok (.Ok .Djb) := rfl
  unfold libsignal_core.curve.PublicKey.deserialize
  simp [hsf, hchunk, hlen, htry, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.is_empty]

/-- Deserialization of the 32 bytes `b` returns the Djb private key with the bytes that
`clamp_integer` returns on `b`. -/
private theorem ecPrivate_deserialize (s : Slice U8) (b c : Array U8 32#usize)
    (hs : s.val = b.val) (hc : curve25519_dalek.scalar.clamp_integer b = ok c) :
    libsignal_core.curve.PrivateKey.deserialize s = ok (.Ok { key := .DjbPrivateKey c }) := by
  have htf : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 s =
      ok (.Ok b) := by
    unfold core.array.TryFromArrayCopySlice.try_from
    split
    · congr 2
      apply Std.Array.ext
      simp [hs]
    · simp_all [Slice.length]
  unfold libsignal_core.curve.PrivateKey.deserialize
  simp [htf, hc, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]

/-- Deserialization of the byte `8` followed by the bytes of the key `k` returns `k`, when `k` is a
Kyber1024 key and the key length of its kind is the number of its bytes. -/
private theorem kemKey_deserialize_spec {T : Type} (inst : kem.KeyKind T) (n : Usize)
    (hn : inst.key_length .Kyber1024 = ok n) (value : Slice U8) (k : kem.Key T)
    (hs : value.val = 8#u8 :: k.key_data.data.val) (hlen : k.key_data.data.length = n.val) :
    kem.Key.deserialize inst value ⦃ r => r = .Ok k ⦄ := by
  have hsl : value.length = n.val + 1 := by
    simp only [Slice.length, hs, List.length_cons]
    have : k.key_data.data.val.length = n.val := hlen
    omega
  have htry : kem.KeyType.Insts.CoreConvertTryFromU8SignalProtocolError.try_from 8#u8 =
      ok (core.result.Result.Ok kem.KeyType.Kyber1024) := rfl
  unfold kem.Key.deserialize
  step*
  have hi : i = 8#u8 := by simp [i_post, hs]
  subst hi
  simp only [htry, core.result.Result.Insts.CoreOpsTry.branch, hn]
  step*
  have h2 : s.val = value.val.drop 1 := by assumption
  have hs1 : s1 = k.key_data.data := by
    apply Slice.ext
    rw [s1_post1, alloc.vec.Vec.val, ← s_post, h2, hs]
    rfl
  obtain ⟨kt, ⟨d, ⟨⟩⟩⟩ := k
  cases kt
  simp only at hs1
  simp [kem.KeyMaterial.new, hs1]

/-- The public key length of the Kyber1024 key type is 1568. -/
private theorem publicKeyLength :
    kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length .Kyber1024 = ok 1568#usize := by
  unfold kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.PUBLIC_KEY_LENGTH
    libcrux_ml_kem.types.MlKemPublicKey.Insts.Libsignal_protocolKemConstantLength.LENGTH
  rfl

/-- The secret key length of the Kyber1024 key type is 3168. -/
private theorem secretKeyLength :
    kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length .Kyber1024 = ok 3168#usize := by
  unfold kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.SECRET_KEY_LENGTH
    libcrux_ml_kem.types.MlKemPrivateKey.Insts.Libsignal_protocolKemConstantLength.LENGTH
  rfl

/-- A Kyber1024 key whose number of bytes is the key length of its kind serializes, and its
serialization deserializes to the same key. -/
private theorem kemKey_roundtrip {T : Type} (inst : kem.KeyKind T) (n : Usize)
    (hn : inst.key_length .Kyber1024 = ok n) (k : kem.Key T)
    (hlen : k.key_data.data.length = n.val) (hmax : n.val < Usize.max) :
    ∃ s, kem.Key.serialize inst k = ok s ∧ kem.Key.deserialize inst s = ok (.Ok k) := by
  obtain ⟨s, hs, hsv⟩ := exists_ok_of_spec
    (libsignal_protocol.kem.Key.serialize_spec inst k (by rw [hlen]; exact hmax))
  obtain ⟨r, hr, rfl⟩ := exists_ok_of_spec (kemKey_deserialize_spec inst n hn s k hsv hlen)
  exact ⟨s, hs, hr⟩

/-! ## The record round trips -/

/-
natural language description:

• `GenericSignedPreKey::new` serializes the public half (the byte `5` and the 32 bytes of the
  key) and the private half (its 32 bytes), copies the signature and stores them with the id and
  the timestamp. `GenericSignedPreKey::key_pair` deserializes both halves again. Deserializing the
  private half clamps its bytes with `clamp_integer`.

natural language specs:

• For an EC key pair whose private half has the bytes `b`, with `clamp_integer b = ok c`, the
  record is built and returns the key pair with the same public half and the private bytes `c`.
-/

/-- **Round trip of the signed EC prekey record**: the record built from the EC key pair `kp`
returns `kp` with its private bytes `b` replaced by `c`, the value that `clamp_integer` returns on
`b`. This holds for every id, timestamp and signature. -/
theorem signedPreKeyRecord_key_pair_new (id : signed_prekey.SignedPreKeyId)
    (ts : timestamp.Timestamp) (kp : libsignal_core.curve.KeyPair) (σ : Slice U8)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    ∃ r, signed_prekey.GenericSignedPreKey.new.default signedRecordInst id ts kp σ = .ok r ∧
      signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) := by
  obtain ⟨⟨⟨v⟩⟩, ⟨sk⟩⟩ := kp
  simp only at hb
  subst hb
  obtain ⟨s, hs, hsv⟩ := exists_ok_of_spec
    (libsignal_core.curve.PublicKey.serialize_spec { key := .DjbPublicKey v })
  have hpub := ecPublic_deserialize s v (hsv v rfl)
  have hpriv := ecPrivate_deserialize b.to_slice b c (by simp) hc
  have hget : ∀ r, signedRecordInst.get_storage r = ok r.signed_pre_key := fun _ => rfl
  have hfrom : ∀ st, signedRecordInst.from_storage st = ok { signed_pre_key := st } :=
    fun _ => rfl
  dsimp only at hget hfrom
  open _root_.libsignal_core.curve in
  open _root_.libsignal_protocol.libsignal_core.curve in
  open _root_.libsignal_protocol.libsignal_core.curve.KeyPair.Insts in
  simp [signed_prekey.GenericSignedPreKey.new.default,
    signed_prekey.GenericSignedPreKey.key_pair.default, hget, hfrom,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdePublicKeyPrivateKey.get_public,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdePublicKeyPrivateKey.get_private,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdePublicKeyPrivateKey.from_public_and_private,
    PublicKey.Insts.Libsignal_protocolStateSigned_prekeyKeySerde.serialize,
    PrivateKey.Insts.Libsignal_protocolStateSigned_prekeyKeySerde.serialize,
    timestamp.Timestamp.epoch_millis, core.convert.IntoFrom.into,
    U32.Insts.CoreConvertFromSignedPreKeyId.from, core.convert.FromSame.from,
    hs, toVec_u8, PrivateKey.serialize, Std.lift, deref_mk, KeyPair.from_public_and_private,
    PublicKey.Insts.CoreConvertTryFromShared0SliceU8CurveError.try_from,
    PrivateKey.Insts.CoreConvertTryFromShared0SliceU8CurveError.try_from,
    hpub, hpriv, core.result.Result.Insts.CoreOpsTry.branch]

/-
natural language description:

• `GenericSignedPreKey::new` serializes the Kyber public key and the Kyber secret key, each as
  the key-type byte `8` followed by its bytes, copies the signature and stores them with the id
  and the timestamp. `GenericSignedPreKey::key_pair` deserializes both keys, checking the type
  byte and the length against the key length of the type, and checks that both keys have the
  same type.

natural language specs:

• For a Kyber1024 key pair with 1568 public and 3168 secret bytes, the record is built and
  returns the same key pair.
-/

/-- **Round trip of the signed Kyber prekey record**: the record built from a Kyber1024 key pair
`kp` with 1568 public and 3168 secret bytes returns `kp`. This holds for every id, timestamp and
signature. -/
theorem kyberPreKeyRecord_key_pair_new (id : kyber_prekey.KyberPreKeyId)
    (ts : timestamp.Timestamp) (kp : kem.KeyPair) (σ : Slice U8)
    (hkp : kp.public_key.key_type = .Kyber1024 ∧ kp.secret_key.key_type = .Kyber1024 ∧
      kp.public_key.key_data.data.length = 1568 ∧ kp.secret_key.key_data.data.length = 3168) :
    ∃ r, signed_prekey.GenericSignedPreKey.new.default kyberRecordInst id ts kp σ = .ok r ∧
      signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst r = .ok (.Ok kp) := by
  obtain ⟨-, -, hpl, hsl⟩ := hkp
  obtain ⟨pk, sk⟩ := kp
  obtain ⟨sp, hsp, hdp⟩ := kemKey_roundtrip kem.Public.Insts.Libsignal_protocolKemKeyKind
    1568#usize publicKeyLength pk hpl (by scalar_tac)
  obtain ⟨ss, hss, hds⟩ := kemKey_roundtrip kem.Secret.Insts.Libsignal_protocolKemKeyKind
    3168#usize secretKeyLength sk hsl (by scalar_tac)
  have hget : ∀ r, kyberRecordInst.get_storage r = ok r.signed_pre_key := fun _ => rfl
  have hfrom : ∀ st, kyberRecordInst.from_storage st = ok { signed_pre_key := st } :=
    fun _ => rfl
  dsimp only at hget hfrom
  open kem.KeyPair.Insts in
  simp [signed_prekey.GenericSignedPreKey.new.default,
    signed_prekey.GenericSignedPreKey.key_pair.default, hget, hfrom,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdeKeyPublicKeySecret.get_public,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdeKeyPublicKeySecret.get_private,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdeKeyPublicKeySecret.from_public_and_private,
    kem.KeyPublic.Insts.Libsignal_protocolStateSigned_prekeyKeySerde.serialize,
    kem.KeySecret.Insts.Libsignal_protocolStateSigned_prekeyKeySerde.serialize,
    timestamp.Timestamp.epoch_millis, core.convert.IntoFrom.into,
    U32.Insts.CoreConvertFromKyberPreKeyId.from, core.convert.FromSame.from,
    hsp, hss, toVec_u8, deref_mk, kem.KeyPair.from_public_and_private,
    kem.KeyPublic.Insts.CoreConvertTryFromShared0SliceU8SignalProtocolError.try_from,
    kem.KeySecret.Insts.CoreConvertTryFromShared0SliceU8SignalProtocolError.try_from,
    hdp, hds, core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, kem.KeyType.Insts.CoreCmpPartialEqKeyType.eq]

/-
natural language description:

• `PreKeyRecord::new` serializes the public half (the byte `5` and the 32 bytes of the key) and
  the private half (its 32 bytes), copies both into vectors and stores them with the id.
  `PreKeyRecord::key_pair` deserializes both halves again. Deserializing the private half clamps
  its bytes with `clamp_integer`.

natural language specs:

• For an EC key pair whose private half has the bytes `b`, with `clamp_integer b = ok c`, the
  record is built and returns the key pair with the same public half and the private bytes `c`.
-/

/-- **Round trip of the one-time EC prekey record**: the record built from the EC key pair `kp`
returns `kp` with its private bytes `b` replaced by `c`, the value that `clamp_integer` returns on
`b`. -/
theorem preKeyRecord_key_pair_new (id : prekey.PreKeyId) (kp : libsignal_core.curve.KeyPair)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    ∃ r, prekey.PreKeyRecord.new id kp = .ok r ∧
      prekey.PreKeyRecord.key_pair r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) := by
  obtain ⟨⟨⟨v⟩⟩, ⟨sk⟩⟩ := kp
  simp only at hb
  subst hb
  obtain ⟨s, hs, hsv⟩ := exists_ok_of_spec
    (libsignal_core.curve.PublicKey.serialize_spec { key := .DjbPublicKey v })
  have hpub := ecPublic_deserialize s v (hsv v rfl)
  have hpriv := ecPrivate_deserialize b.to_slice b c (by simp) hc
  open _root_.libsignal_core.curve in
  simp [prekey.PreKeyRecord.new, prekey.PreKeyRecord.key_pair,
    hs, toVec_u8, PrivateKey.serialize, Std.lift, deref_mk,
    U32.Insts.CoreConvertFromPreKeyId.from, core.convert.FromSame.from,
    KeyPair.from_public_and_private,
    PublicKey.Insts.CoreConvertTryFromShared0SliceU8CurveError.try_from,
    PrivateKey.Insts.CoreConvertTryFromShared0SliceU8CurveError.try_from,
    hpub, hpriv, core.result.Result.Insts.CoreOpsTry.branch]

/-- Weakest-precondition specification for constructing a signed EC prekey record: succeeds
with a record whose `key_pair` returns `kp` with clamped private bytes `c`. -/
@[step]
theorem signedPreKeyRecord_new_spec (id : signed_prekey.SignedPreKeyId)
    (ts : timestamp.Timestamp) (kp : libsignal_core.curve.KeyPair) (σ : Slice U8)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    signed_prekey.GenericSignedPreKey.new.default signedRecordInst id ts kp σ ⦃ r =>
      signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) ⦄ := by
  obtain ⟨r, hr, hkp⟩ := signedPreKeyRecord_key_pair_new id ts kp σ b c hb hc
  rw [hr, WP.spec_ok]
  exact hkp

/-- Weakest-precondition specification for constructing a signed Kyber prekey record: succeeds
with a record whose `key_pair` returns `kp`. -/
@[step]
theorem kyberPreKeyRecord_new_spec (id : kyber_prekey.KyberPreKeyId)
    (ts : timestamp.Timestamp) (kp : kem.KeyPair) (σ : Slice U8)
    (hkp : kp.public_key.key_type = .Kyber1024 ∧ kp.secret_key.key_type = .Kyber1024 ∧
      kp.public_key.key_data.data.length = 1568 ∧ kp.secret_key.key_data.data.length = 3168) :
    signed_prekey.GenericSignedPreKey.new.default kyberRecordInst id ts kp σ ⦃ r =>
      signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst r = .ok (.Ok kp) ⦄ := by
  obtain ⟨r, hr, hret⟩ := kyberPreKeyRecord_key_pair_new id ts kp σ hkp
  rw [hr, WP.spec_ok]
  exact hret

/-- Weakest-precondition specification for constructing a one-time EC prekey record: succeeds
with a record whose `key_pair` returns `kp` with clamped private bytes `c`. -/
@[step]
theorem preKeyRecord_new_spec (id : prekey.PreKeyId) (kp : libsignal_core.curve.KeyPair)
    (b c : Array U8 32#usize) (hb : kp.private_key.key = .DjbPrivateKey b)
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    prekey.PreKeyRecord.new id kp ⦃ r =>
      prekey.PreKeyRecord.key_pair r =
        .ok (.Ok { kp with private_key := { key := .DjbPrivateKey c } }) ⦄ := by
  obtain ⟨r, hr, hkp⟩ := preKeyRecord_key_pair_new id kp b c hb hc
  rw [hr, WP.spec_ok]
  exact hkp

end libsignal_protocol.state
