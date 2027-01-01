/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Agreement
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.Correctness.AccountCheck
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.PQXDH.Correctness.Refinement
import Protocols.PQXDH.Correctness.SessionSetup
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.Torsion
import ProtocolsTest.AxiomSets

/-!
# Axiom checks: correctness of PQXDH on the extracted callers' steps

This file freezes the axiom closures of the headline correctness statements of
`Protocols/PQXDH/Correctness.lean`: `callerReturnsKeys_extracted`,
`callerJointKeyAgreement_extracted`, `pqxdh_keyAgreement_correct_extracted`,
`pqxdh_correct_extracted_of_aead`, `pqxdh_correct_extracted`, and
`sessionSetup_returnsSessions`. It also freezes the closures of the
statements and definitions under them that `Protocols/LEDGER.md` and `Protocols/CONTRACTS.md`
describe by their closures: the two clamping invariants of `Protocols/PQXDH/KeyGen.lean`, the
records of Bob's stores and the runs on them, the callers' steps and the start equations of the
session set-up, the first message, the proofs of the three Kyber1024 wrapper contracts from the
contracts on `libcrux-ml-kem`, the return of the account check (`isSameAccount_returns`), and the
proofs of the curve25519 contracts from the two contracts on x25519-dalek and upstream
`dalek-cryptography/curve25519-dalek` (`clampIntegerContract`, `agreementDerived_of_contracts`,
`agreementTotal_of_contracts`, `torsionFreeTotal` and `derivedCanonical_of_contracts`). Each check
is a `guard_axioms` check against a named set of
`ProtocolsTest/AxiomSets.lean` or a `#guard_msgs` check on `#print axioms`, and the build fails
when a closure changes. Only the specialized `pqxdh_correct_extracted` carries temporary `sorryAx`
(from deferred own-code XEdDSA and message-cipher proofs); every other closure in this file,
including the preserved generic `pqxdh_correct_extracted_of_aead`, has zero `sorryAx`. The file
does not restate the statements: `Protocols/PQXDH/Correctness.lean`, the files of
`Protocols/PQXDH/Correctness/` and `Protocols/PQXDH/KeyGen.lean` hold them.
-/

open Protocols.AxiomSets

/-! ## Headline statements -/

guard_axioms Protocols.PQXDH.callerReturnsKeys_extracted = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerJointKeyAgreement_extracted = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted = subtleRecordCallerStepsAxioms

guard_axioms Protocols.PQXDH.pqxdh_correct_extracted_of_aead = subtleRecordCallerStepsAxioms

/--
info: 'Protocols.PQXDH.pqxdh_correct_extracted' depends on axioms: [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.pqxdh_correct_extracted

guard_axioms Protocols.PQXDH.sessionSetup_returnsSessions = subtleRecordSessionSetupAxioms

/-! ## Prekey records in Bob's stores -/

guard_axioms Protocols.PQXDH.generate_clamped = generateClampedAxioms

guard_axioms Protocols.PQXDH.deserialize_clamped = deserializeClampedAxioms

guard_axioms Protocols.PQXDH.BobStores = standardNonZeroAxioms

guard_axioms Protocols.PQXDH.honestBobStores = standardNonZeroAxioms

/--
info: 'Protocols.PQXDH.storesRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.storesRep

guard_axioms Protocols.PQXDH.bobStep = recordBobStepAxioms

guard_axioms Protocols.PQXDH.bobSteps = recordBobStepAxioms

guard_axioms Protocols.PQXDH.callerRunWith = recordCallerRunAxioms

guard_axioms Protocols.PQXDH.callerRun = recordCallerRunAxioms

guard_axioms Protocols.PQXDH.callerReturnsKeysExp = recordCallerRunAxioms

guard_axioms Protocols.PQXDH.callerJointKeyExp = recordCallerRunAxioms

/--
info: 'Protocols.PQXDH.honestRecordWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.honestRecordWitness

/-! ## The callers' steps and the session set-up -/

guard_axioms Protocols.PQXDH.aliceStep_ok = aliceStepAxioms

guard_axioms Protocols.PQXDH.bobStep_ok = recordBobStepAxioms

guard_axioms Protocols.PQXDH.callerSteps_joint_ok = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerAliceSteps_ok = callerAliceStepsAxioms

guard_axioms Protocols.PQXDH.bobStep_refines = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerRun_refines = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerRun_noFault = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerSteps_setup_eq = recordSetupEqAxioms

guard_axioms Protocols.PQXDH.callerSteps_setup_eq_all = recordSetupEqAxioms

/-! ## The first message -/

guard_axioms Protocols.PQXDH.honest_initiate_ok = honestInitiateAxioms

guard_axioms Protocols.PQXDH.callerFirstMessageSent_extracted = subtleCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerRun_ad = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerFirstMessageRun = recordCallerRunAxioms

guard_axioms Protocols.PQXDH.callerFirstMessageExp = recordCallerRunAxioms

/-! ## The Kyber1024 wrappers from the contracts on libcrux-ml-kem -/

/--
info: 'Protocols.PQXDH.kyberEncapsBadLength_of_libcrux' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberEncapsBadLength_of_libcrux

/--
info: 'Protocols.PQXDH.kyberEncapsBackend_of_libcrux' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberEncapsBackend_of_libcrux

/--
info: 'Protocols.PQXDH.kyberDecaps_of_libcrux' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberDecaps_of_libcrux

/-! ## The account check and the curve25519 contracts from upstream curve25519-dalek -/

/--
info: 'Protocols.PQXDH.clampIntegerContract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.clampIntegerContract

/--
info: 'Protocols.PQXDH.agreementDerived_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.agreementDerived_of_contracts

/--
info: 'Protocols.PQXDH.agreementTotal_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.agreementTotal_of_contracts

/--
info: 'Protocols.PQXDH.torsionFreeTotal' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.torsionFreeTotal

/--
info: 'Protocols.PQXDH.derivedCanonical_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.derivedCanonical_of_contracts

/--
info: 'Protocols.PQXDH.isSameAccount_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 uuid.error.Error,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.isSameAccount_returns
