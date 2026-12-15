/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Pqxdh.HandshakeKeys.Derive
import Libsignal.Proofs.Protocol.Pqxdh.PqxdhAccept
import Libsignal.Proofs.Protocol.Pqxdh.PqxdhInitiate

/-!
# Spec summary: `rust/protocol/src/pqxdh.rs`

This file freezes the specifications of the items of `rust/protocol/src/pqxdh.rs`. Each theorem
is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on. A
definition, including the two extracted entry points, has only the axiom check.

The closures of `pqxdh_initiate` and `pqxdh_accept` list the logical axioms of Lean and the opaque
primitives and backend items of the extraction that the two functions call.
-/

/-! ## `HandshakeKeys::derive_with_label` and `HandshakeKeys::derive` -/

open Aeneas Aeneas.Std Result libsignal_protocol.crypto libsignal_protocol.pqxdh in
recall libsignal_protocol.pqxdh.HandshakeKeys.derive_with_label_spec (H : HmacSha256)
    (h_hkdf : HkdfSha256Contract H) (label secret_input : Slice Std.U8)
    (h_dom : HkdfSha256Domain none secret_input.val label.val) :
    HandshakeKeys.derive_with_label label secret_input ⦃ (keys : HandshakeKeys) =>
      let okm := hkdfSha256Okm96 H none secret_input.val label.val
      (keys.root_key.key).val = okm.slice 0 32 ∧
      (keys.chain_key.key).val = okm.slice 32 64 ∧
      keys.chain_key.index = 0#u32 ∧
      keys.pqr_key.val = okm.slice 64 96 ⦄

/--
info: 'libsignal_protocol.pqxdh.HandshakeKeys.derive_with_label_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.HandshakeKeys.derive_with_label_spec

open libsignal_protocol.pqxdh in
recall libsignal_protocol.pqxdh.HandshakeKeys.pqxdhKdfLabel_eq_utf8 :
    HandshakeKeys.pqxdhKdfLabel.map (·.val) =
      ("WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8.toList.map (·.toNat))

/--
info: 'libsignal_protocol.pqxdh.HandshakeKeys.pqxdhKdfLabel_eq_utf8' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.HandshakeKeys.pqxdhKdfLabel_eq_utf8

open Aeneas Aeneas.Std Result libsignal_protocol.crypto libsignal_protocol.pqxdh in
recall libsignal_protocol.pqxdh.HandshakeKeys.derive_spec (H : HmacSha256)
    (h_hkdf : HkdfSha256Contract H) (secret_input : Slice Std.U8)
    (h_len : secret_input.length + 64 < 2 ^ 61) :
    HandshakeKeys.derive secret_input ⦃ (keys : HandshakeKeys) =>
      let okm := hkdfSha256Okm96 H none secret_input.val HandshakeKeys.pqxdhKdfLabel
      (keys.root_key.key).val = okm.slice 0 32 ∧
      (keys.chain_key.key).val = okm.slice 32 64 ∧
      keys.chain_key.index = 0#u32 ∧
      keys.pqr_key.val = okm.slice 64 96 ⦄

/--
info: 'libsignal_protocol.pqxdh.HandshakeKeys.derive_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.HandshakeKeys.derive_spec

/-! ## `pqxdh_initiate` and `pqxdh_accept` -/

open libsignal_protocol libsignal_protocol.pqxdh in
recall libsignal_protocol.pqxdh.pqxdh_initiate_self_session {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R) (ip : InitiatorParameters) (b : Bool) (r : R) :
    pqxdh_initiate rng crng { ip with self_session := b } r =
      pqxdh_initiate rng crng { ip with self_session := false } r

/--
info: 'libsignal_protocol.pqxdh.pqxdh_initiate_self_session' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.pqxdh_initiate_self_session

open libsignal_protocol libsignal_protocol.pqxdh in
recall libsignal_protocol.pqxdh.pqxdh_accept_self_session (rp : RecipientParameters) (b : Bool) :
    pqxdh_accept { rp with self_session := b } =
      pqxdh_accept { rp with self_session := false }

/--
info: 'libsignal_protocol.pqxdh.pqxdh_accept_self_session' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.pqxdh_accept_self_session

/-! ## Definitions -/

/--
info: 'libsignal_protocol.pqxdh.HandshakeKeys.pqxdhKdfLabel' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.HandshakeKeys.pqxdhKdfLabel

/--
info: 'libsignal_protocol.pqxdh.pqxdh_initiate' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.pqxdh_initiate

/--
info: 'libsignal_protocol.pqxdh.pqxdh_accept' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.pqxdh.pqxdh_accept
