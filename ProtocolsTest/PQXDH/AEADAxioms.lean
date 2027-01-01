/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.MessageCipher
import Protocols.PQXDH.MessageCipher.Contracts
import ProtocolsTest.PQXDH.AEADFixtures

/-!
# Axiom checks for the scoped libsignal message cipher and fixtures

This file freezes the axiom closures of the extraction-boundary message-cipher contracts
(covering libsignal's opaque `signal_crypto` CBC wrappers and the translation-patch HMAC/HKDF
adapters) and operation-parameterized specifications
(`Protocols/PQXDH/MessageCipher/Contracts.lean`), the executable message cipher and its
round-trip correctness theorem (`Protocols/PQXDH/MessageCipher.lean`), the proved
`kyberDeltaAfterGenerate_of_libcrux` helper (`0 sorryAx`), and every named fixture theorem in
`ProtocolsTest/PQXDH/AEADFixtures.lean` (`0 sorryAx`).

Notably, every closure confirms that neither unextracted `MessageKeys.derive_keys` nor
build-generated `proto.wire.SignalMessage.Insts.ProstMessageMessage.encoded_len` appears in any
AEAD declaration or in `pqxdh_correct_extracted`.
-/

/-! ## Extraction-boundary contracts and parameterized specifications (zero `sorryAx`) -/

/--
info: 'Protocols.PQXDH.MessageCipher.Aes256CbcSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.Aes256CbcSpec

/--
info: 'Protocols.PQXDH.MessageCipher.Aes256CbcContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.Aes256CbcContract

/--
info: 'Protocols.PQXDH.MessageCipher.HmacSha256PartsSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.HmacSha256PartsSpec

/--
info: 'Protocols.PQXDH.MessageCipher.HmacSha256PartsContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hmac_sha256_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.HmacSha256PartsContract

/--
info: 'Protocols.PQXDH.MessageCipher.HkdfSha256RfcSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.HkdfSha256RfcSpec

/--
info: 'Protocols.PQXDH.MessageCipher.aes256CbcContract_iff_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.aes256CbcContract_iff_spec

/--
info: 'Protocols.PQXDH.MessageCipher.hmacSha256PartsContract_iff_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hmac_sha256_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.hmacSha256PartsContract_iff_spec

/--
info: 'Protocols.PQXDH.MessageCipher.hkdfSha256RfcContract_iff_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.hkdfSha256RfcContract_iff_spec

/-! ## Executable message cipher and proved Kyber delta bridge (zero `sorryAx`) -/

/--
info: 'Protocols.PQXDH.MessageCipher.deriveMessageKeys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.deriveMessageKeys

/--
info: 'Protocols.PQXDH.MessageCipher.encryptCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.encryptCore

/--
info: 'Protocols.PQXDH.MessageCipher.decryptCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.decryptCore

/--
info: 'Protocols.PQXDH.MessageCipher.libsignalMessageCipher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.libsignalMessageCipher

/--
info: 'Protocols.PQXDH.MessageCipher.kyberDeltaAfterGenerate_of_libcrux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.kyberDeltaAfterGenerate_of_libcrux

/-! ## Deferred round-trip correctness theorem (temporary `sorryAx`) -/

/--
info: 'Protocols.PQXDH.MessageCipher.libsignalMessageCipher_perfectlyCorrect' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.MessageCipher.libsignalMessageCipher_perfectlyCorrect

/-! ## Named `AEADFixtures` theorems (all zero `sorryAx`) -/

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_specs_match_contracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_specs_match_contracts

/--
info: 'Protocols.PQXDH.AEADFixtures.toyAes_satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.toyAes_satisfies_spec

/--
info: 'Protocols.PQXDH.AEADFixtures.toyHmacParts_satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.toyHmacParts_satisfies_spec

/--
info: 'Protocols.PQXDH.AEADFixtures.toyHkdf_satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.toyHkdf_satisfies_spec

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_contracts_consistent_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_contracts_consistent_model

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_toy_etm_perfectlyCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_toy_etm_perfectlyCorrect

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_toy_bad_padding_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_toy_bad_padding_rejected

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_toy_mac_tamper_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_toy_mac_tamper_rejected

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_whisperMessageKeysInfo_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_whisperMessageKeysInfo_bytes

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_domain_arithmetic_bounds' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_domain_arithmetic_bounds

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_nonempty_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_nonempty_domain

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_params_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_params_inhabited

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_pqxdh_correct_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_pqxdh_correct_pos

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_pqpk_ad_ignored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_pqpk_ad_ignored

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_allFault_not_perfectlyCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_allFault_not_perfectlyCorrect

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_none_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_none_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_reject_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_reject_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_fault_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_fault_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_overflow_maxLen_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_overflow_maxLen_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_encrypt_aes_error_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_encrypt_aes_error_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_encrypt_overflow_prefix_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_encrypt_overflow_prefix_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_old_generic_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_old_generic_preserved

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_specialized_of_abstract_cipher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_specialized_of_abstract_cipher

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_specialized_applies_at_bufParams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_specialized_applies_at_bufParams
