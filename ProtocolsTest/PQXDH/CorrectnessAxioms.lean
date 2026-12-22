/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.PQXDH.Correctness.Refinement
import Protocols.PQXDH.Correctness.SessionSetup
import Protocols.PQXDH.KeyGen
import ProtocolsTest.AxiomSets

/-!
# Axiom checks: correctness of PQXDH on the extracted callers' steps

This file freezes the axiom closures of the five headline correctness statements of
`Protocols/PQXDH/Correctness.lean`: `callerReturnsKeys_extracted`,
`callerJointKeyAgreement_extracted`, `pqxdh_keyAgreement_correct_extracted`,
`pqxdh_correct_extracted` and `sessionSetup_returnsSessions`. It also freezes the closures of the
statements and definitions under them that `Protocols/LEDGER.md` and `Protocols/CONTRACTS.md`
describe by their closures: the two clamping invariants of `Protocols/PQXDH/KeyGen.lean`, the
records of Bob's stores and the runs on them, the callers' steps and the start equations of the
session set-up, the first message, and the proofs of the three Kyber1024 wrapper contracts from the
contracts on `libcrux-ml-kem`. Each check is a `guard_axioms` check against a named set of
`ProtocolsTest/AxiomSets.lean` or a `#guard_msgs` check on `#print axioms`, and the build fails
when a closure changes. No closure in this file has `sorryAx`. The file does not restate the
statements: `Protocols/PQXDH/Correctness.lean`, the files of `Protocols/PQXDH/Correctness/` and
`Protocols/PQXDH/KeyGen.lean` hold them.
-/

open Protocols.AxiomSets

/-! ## Headline statements -/

guard_axioms Protocols.PQXDH.callerReturnsKeys_extracted = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.callerJointKeyAgreement_extracted = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.pqxdh_correct_extracted = recordCallerStepsAxioms

guard_axioms Protocols.PQXDH.sessionSetup_returnsSessions = recordSessionSetupAxioms

/-! ## Prekey records in Bob's stores -/

guard_axioms Protocols.PQXDH.generate_clamped = generateClampedAxioms

guard_axioms Protocols.PQXDH.deserialize_clamped = deserializeClampedAxioms

guard_axioms Protocols.PQXDH.BobStores = standardNonZeroAxioms

guard_axioms Protocols.PQXDH.honestBobStores = standardNonZeroAxioms

/--
info: 'Protocols.PQXDH.storesRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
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
 curve25519_dalek.scalar.clamp_integer,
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

guard_axioms Protocols.PQXDH.callerFirstMessageSent_extracted = callerStepsAxioms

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
