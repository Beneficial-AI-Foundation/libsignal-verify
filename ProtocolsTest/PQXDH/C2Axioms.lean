/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.State.Session.SessionRecord.PromoteMatchingSession
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.KemKeyGen
import Protocols.PQXDH.Security
import Protocols.PQXDH.Security.Full
import Protocols.PQXDH.Security.PromotionFacts
import Protocols.PQXDH.XEdDSA
import ProtocolsTest.PQXDH.C2Fixtures
import ProtocolsTest.PQXDH.FaithfulnessUAKE

/-!
# Axiom checks and live unification checks for C2

This file freezes the axiom closures of every C2 declaration in `Protocols/` (confirming zero
`sorryAx` on `Sha512PartsTotal`, `kemKeyPairGenerate_eq_of_params`,
`kemKeyPairGenerate_shape_of_params`, `promote_matching_session_current_hit_spec`,
`c2_unified_kem_witness`, `c2_rhs_lt_half_dh`, and `c2_rhs_lt_half_kem`, and recording the
expected deferred `sorryAx` and external extraction leaves on `XEdDSA`, `PromotionFacts`, and the
restated `_total` / `_extracted` bounds).

It also includes explicit type-ascribed `#check` checks confirming that the six restated theorems
(`uakeInitiator_secure_dh_total`, `uakeInitiator_secure_kem_total`, `pqxdh_secure_dh_extracted`,
`pqxdh_secure_kem_extracted`, `uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`) composed with
their `Faithfulness.*_toLegacy` adapters, the four compositions with `c2_derive_old_*` (for the
two `_total` and two `_extracted` bounds), and the
unchanged `fullExp_noLostMass` (checked directly) match the earlier-interface type abbreviations
in `ProtocolsTest/PQXDH/C2Fixtures.lean`, with zero `sorryAx`-inheriting `example` proofs.
-/

open Protocols.PQXDH
open Protocols.PQXDH.C2Fixtures
open Protocols.Models.PQXDHGen.UAKE (UParams PrekeyKind)

/-! ## Extraction-boundary SHA-512 adapter contract and Kyber packaging (zero `sorryAx`) -/

/--
info: 'Protocols.PQXDH.Sha512PartsTotal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Sha512PartsTotal

/--
info: 'Protocols.PQXDH.kemKeyPairGenerate_eq_of_params' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kemKeyPairGenerate_eq_of_params

/--
info: 'Protocols.PQXDH.kemKeyPairGenerate_shape_of_params' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kemKeyPairGenerate_shape_of_params

section
open libsignal_protocol.state.session.SessionRecord

/--
info: 'libsignal_protocol.state.session.SessionRecord.promote_matching_session_current_hit_spec'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms promote_matching_session_current_hit_spec

end

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_unified_kem_witness' depends on axioms: [propext,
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
#print axioms Protocols.PQXDH.C2Fixtures.c2_unified_kem_witness

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_dh

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_kem

/-! ## XEdDSA own-code theorems and promotion dispatch -/

/--
info: 'Protocols.PQXDH.curve25519_signVerify_clamped' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.curve25519_signVerify_clamped

/--
info: 'Protocols.PQXDH.signTotal_of_contracts' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.signTotal_of_contracts

/--
info: 'Protocols.PQXDH.verifyTotal_of_contracts' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.verifyTotal_of_contracts

/--
info: 'Protocols.PQXDH.signVerify_of_contracts' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.signVerify_of_contracts

/--
info: 'Protocols.PQXDH.signatureContracts_of_contracts' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.signatureContracts_of_contracts

/--
info: 'Protocols.PQXDH.bobStep_stored_session_reuse' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bobStep_stored_session_reuse

/-! ## Restated `_total` and `_extracted` bounds -/

/--
info: 'Protocols.PQXDH.uakeInitiator_secure_dh_total' depends on axioms: [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.uakeInitiator_secure_dh_total

/--
info: 'Protocols.PQXDH.uakeInitiator_secure_kem_total' depends on axioms: [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.uakeInitiator_secure_kem_total

/--
info: 'Protocols.PQXDH.pqxdh_secure_dh_extracted' depends on axioms: [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.pqxdh_secure_dh_extracted

/--
info: 'Protocols.PQXDH.pqxdh_secure_kem_extracted' depends on axioms: [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.pqxdh_secure_kem_extracted

/-! ## Type-ascribed live unification `#check`s for all four restated headlines and frozen forms -/

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (Faithfulness.uakeInitiator_secure_dh_total_toLegacy @uakeInitiator_secure_dh_total P prm msg
      hasOPK kind cc :
      NewTotalDHType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (Faithfulness.uakeInitiator_secure_kem_total_toLegacy @uakeInitiator_secure_kem_total P prm msg
      hasOPK kind cc :
      NewTotalKEMType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (Faithfulness.pqxdh_secure_dh_extracted_toLegacy @pqxdh_secure_dh_extracted P prm msg hasOPK
      kind cc :
      NewExtractedDHType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (Faithfulness.pqxdh_secure_kem_extracted_toLegacy @pqxdh_secure_kem_extracted P prm msg hasOPK
      kind cc :
      NewExtractedKEMType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (Faithfulness.uakeInitiator_secure_dh_toLegacy @uakeInitiator_secure_dh P prm msg hasOPK kind
      cc :
      FaultDHType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (Faithfulness.uakeInitiator_secure_kem_toLegacy @uakeInitiator_secure_kem P prm msg hasOPK kind
      cc :
      FaultKEMType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) =>
    (fullExp_noLostMass P prm msg hasOPK kind cc :
      NoLostMassType P prm msg hasOPK kind cc))

-- Live wiring type-ascription checks: `c2_derive_old_*` applies via the `Faithfulness.*_toLegacy`
-- adapters to each live restated theorem without introducing any `example` proof inheriting
-- deferred `sorryAx`.

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (hSha : Sha512PartsTotal) =>
    (c2_derive_old_total_under_sha512_dh P prm msg hasOPK kind cc
      (Faithfulness.uakeInitiator_secure_dh_total_toLegacy @uakeInitiator_secure_dh_total P prm msg
        hasOPK kind cc) hSha :
      OldTotalDHType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (hSha : Sha512PartsTotal) =>
    (c2_derive_old_total_under_sha512_kem P prm msg hasOPK kind cc
      (Faithfulness.uakeInitiator_secure_kem_total_toLegacy @uakeInitiator_secure_kem_total P prm
        msg hasOPK kind cc) hSha :
      OldTotalKEMType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (hSha : Sha512PartsTotal) =>
    (c2_derive_old_extracted_under_sha512_dh P prm msg hasOPK kind cc
      (Faithfulness.pqxdh_secure_dh_extracted_toLegacy @pqxdh_secure_dh_extracted P prm msg hasOPK
        kind cc) hSha :
      OldExtractedDHType P prm msg hasOPK kind cc))

#guard_msgs (drop info) in
#check (fun {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (hSha : Sha512PartsTotal) =>
    (c2_derive_old_extracted_under_sha512_kem P prm msg hasOPK kind cc
      (Faithfulness.pqxdh_secure_kem_extracted_toLegacy @pqxdh_secure_kem_extracted P prm msg
        hasOPK kind cc) hSha :
      OldExtractedKEMType P prm msg hasOPK kind cc))
