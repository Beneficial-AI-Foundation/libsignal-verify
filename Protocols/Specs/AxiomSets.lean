/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Lean

/-!
# Named axiom sets and the command `guard_axioms`

A `#guard_msgs` check on `#print axioms` writes out the closure of one declaration: the axioms
that it depends on. Many declarations have the same closure. This file writes each such closure
once, as a named `AxiomSet`, and the command `guard_axioms` checks a declaration against a set
by its name.

`guard_axioms c = S` computes the axioms of `c` with `Lean.collectAxioms`, the function that
`#print axioms` uses, and compares them with the names of `S` as sets. When the two differ, it
fails with an error that names the axioms of `c` that `S` lacks (added) and the names of `S`
that are not axioms of `c` (removed). It also fails when `S` names an axiom twice. A set is
written out by hand: nothing computes it from the declarations that are checked against it.
-/

namespace Protocols.AxiomSets

open Lean Elab Command

/-- A set of axiom names, written as a list without repetitions. -/
abbrev AxiomSet := List Name

/-- `guard_axioms c = S` fails unless the axioms that `c` depends on, the names that
`#print axioms c` prints, are exactly the names of the axiom set `S`. -/
syntax (name := guardAxioms) "guard_axioms " ident " = " ident : command

@[command_elab guardAxioms]
def elabGuardAxioms : CommandElab
  | `(guard_axioms $c = $s) => do
    let cName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let sName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    let expected ← liftCoreM <| unsafe evalConstCheck AxiomSet ``AxiomSet sName
    if expected.eraseDups.length != expected.length then
      throwError "the axiom set '{sName}' names an axiom twice"
    let actual := (← liftCoreM <| collectAxioms cName).toList
    let added := (actual.filter (· ∉ expected)).mergeSort (·.lt ·)
    let removed := (expected.filter (· ∉ actual)).mergeSort (·.lt ·)
    unless added.isEmpty && removed.isEmpty do
      throwError "the axioms of '{cName}' differ from the axiom set '{sName}'\n\
        added (axioms of '{cName}' not in the set): {added}\n\
        removed (names of the set that are not axioms of '{cName}'): {removed}"
  | _ => throwUnsupportedSyntax

/-- No axioms. -/
def noAxioms : AxiomSet :=
  []

/-- Propositional extensionality only. -/
def propextOnly : AxiomSet :=
  [`propext]

/-- Propositional extensionality and the soundness of quotients. -/
def propextQuotSound : AxiomSet :=
  [`propext,
   `Quot.sound]

/-- The three standard axioms of Lean: propositional extensionality, choice and the soundness of
quotients. -/
def standardAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound]

/-- The standard axioms and the two opaque types of the extraction behind `NonZero<u8>`. -/
def standardNonZeroAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero]

/-- Propositional extensionality, the soundness of quotients and `spqr::initial_state`. -/
def initialStateContractAxioms : AxiomSet :=
  [`propext,
   `Quot.sound,
   `spqr.initial_state]

/-- The closure of `createChain_returns`. -/
def createChainAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `curve.PrivateKey.calculate_agreement,
   `curve25519_dalek.scalar.clamp_integer,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of Alice's half of one honest run (`honest_initiate_ok`). It is that of
`createChainAxioms`, with the leaf of the Kyber1024 encapsulation. The statement and its proof call
neither the decapsulation nor `pqxdh_accept`. -/
def honestInitiateAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `curve.PrivateKey.calculate_agreement,
   `curve25519_dalek.scalar.clamp_integer,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `libcrux_ml_kem.types.MlKemCiphertext,
   `libcrux_ml_kem.types.MlKemPublicKey,
   `libcrux_ml_kem.mlkem1024.kyber.encapsulate,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
   `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of Alice's step `aliceStep_ok`. -/
def aliceStepAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of Bob's step without the leaves that the prekey records add: `clamp_integer` and
the two leaves that the extracted dictionaries of the prekey records reach. `recordBobStepAxioms`
extends it and is the set of `bobStep_ok`; no statement is checked against this set. -/
def bobStepAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]

/-- The closure of the callers' run on any entry points without the two leaves that the extracted
dictionaries of the prekey records reach. `recordCallerRunAxioms` extends it and is the set of
`callerRunWith_none` and of the other statements on the run; no statement is checked against this
set. -/
def callerRunAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of the sender's run of the first message on any entry points
(`callerFirstMessageSent_acceptDiv` and `callerFirstMessageSent_neverAgrees`). It is that of
`aliceStepAxioms`, with `curve.PrivateKey.calculate_signature`, which Bob's two signatures call. -/
def callerSendRunAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of the instance of the model on the extracted code and of the refinement of the
steps (`code_requirements`, `aliceStep_refines` and `callerFirstMessageSent_extracted`), without the
two leaves that the extracted dictionaries of the prekey records reach. `recordCallerStepsAxioms`
extends it and is the set of `callerSteps_joint_ok` and of the statements on the honest run. -/
def callerStepsAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `curve.PrivateKey.calculate_agreement,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.is_torsion_free,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `libcrux_ml_kem.types.MlKemCiphertext,
   `libcrux_ml_kem.types.MlKemPrivateKey,
   `libcrux_ml_kem.types.MlKemPublicKey,
   `libcrux_ml_kem.mlkem1024.kyber.decapsulate,
   `libcrux_ml_kem.mlkem1024.kyber.encapsulate,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of Alice's run in one honest run of the callers (`callerAliceSteps_ok`). It is that of
`aliceStepAxioms`, with `curve.PrivateKey.calculate_signature`, which the hypotheses on Bob's two
signatures name, and the six leaves that `EntryPoints.extracted` reaches through `pqxdh_initiate` and
`pqxdh_accept`: the HKDF call, the key agreement, the torsion-freeness check, `Str.to_owned` and the
Kyber1024 encapsulation and decapsulation. Alice's run does not call `pqxdh_accept`. The proof adds
none to the leaves of its statement. -/
def callerAliceStepsAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `curve.PrivateKey.calculate_agreement,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.is_torsion_free,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `libcrux_ml_kem.types.MlKemCiphertext,
   `libcrux_ml_kem.types.MlKemPrivateKey,
   `libcrux_ml_kem.types.MlKemPublicKey,
   `libcrux_ml_kem.mlkem1024.kyber.decapsulate,
   `libcrux_ml_kem.mlkem1024.kyber.encapsulate,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of the start equations without the two leaves that the extracted dictionaries of the
prekey records reach. `recordSetupEqAxioms` extends it and is the set of `callerSteps_setup_eq`; no
statement is checked against this set. -/
def setupEqAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `spqr.initial_state,
   `alloc.fmt.format,
   `core.hint.must_use,
   `curve.PrivateKey.calculate_agreement,
   `curve.PublicKey.is_torsion_free,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `spqr.Error.Insts.CoreFmtDisplay.fmt,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `libcrux_ml_kem.types.MlKemCiphertext,
   `libcrux_ml_kem.types.MlKemPrivateKey,
   `libcrux_ml_kem.types.MlKemPublicKey,
   `libcrux_ml_kem.mlkem1024.kyber.decapsulate,
   `libcrux_ml_kem.mlkem1024.kyber.encapsulate,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
   `core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]

/-- The closure of the session set-up without the two leaves that the extracted dictionaries of the
prekey records reach. `recordSessionSetupAxioms` extends it and is the set of
`sessionSetup_returnsSessions`; no statement is checked against this set. -/
def sessionSetupAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `spqr.initial_state,
   `alloc.fmt.format,
   `core.hint.must_use,
   `curve.PrivateKey.calculate_agreement,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.is_torsion_free,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `spqr.Error.Insts.CoreFmtDisplay.fmt,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `libcrux_ml_kem.types.MlKemCiphertext,
   `libcrux_ml_kem.types.MlKemPrivateKey,
   `libcrux_ml_kem.types.MlKemPublicKey,
   `libcrux_ml_kem.mlkem1024.kyber.decapsulate,
   `libcrux_ml_kem.mlkem1024.kyber.encapsulate,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
   `core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]

/-- The closure of `generate_clamped` and of `exists_valid_clamped`: the standard axioms,
curve25519-dalek's `clamp_integer`, and the x25519-dalek leaves of `StaticSecret` and of the
public-key derivation. -/
def generateClampedAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve25519_dalek.scalar.clamp_integer,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of `deserialize_clamped`: the standard axioms and curve25519-dalek's
`clamp_integer`. -/
def deserializeClampedAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve25519_dalek.scalar.clamp_integer]

/-- The closure of Bob's step with prekey records in his stores (`bobStep_ok`). It is
that of `bobStepAxioms`, with `clamp_integer` and the two leaves that the extracted dictionaries of
the prekey records reach. `Shared0T.Insts.CoreConvertAsRef.as_ref` is reached through
`GenericSignedPreKey.public_key.default`, and
`state.signed_prekey.GenericSignedPreKey.deserialize.external` through
`GenericSignedPreKey.deserialize.default`. Neither method is called by the step. -/
def recordBobStepAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Shared0T.Insts.CoreConvertAsRef.as_ref,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `state.signed_prekey.GenericSignedPreKey.deserialize.external,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]

/-- The closure of the honest run of the callers' steps with prekey records in Bob's stores
(`callerSteps_joint_ok`). It is that of `callerStepsAxioms`, with the two leaves that
the extracted dictionaries of the prekey records reach and that no step calls:
`Shared0T.Insts.CoreConvertAsRef.as_ref` and
`state.signed_prekey.GenericSignedPreKey.deserialize.external`. -/
def recordCallerStepsAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `crypto.hkdf_sha256,
   `curve.PrivateKey.calculate_agreement,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.is_torsion_free,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `libcrux_ml_kem.types.MlKemCiphertext,
   `libcrux_ml_kem.types.MlKemPrivateKey,
   `libcrux_ml_kem.types.MlKemPublicKey,
   `libcrux_ml_kem.mlkem1024.kyber.decapsulate,
   `libcrux_ml_kem.mlkem1024.kyber.encapsulate,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
   `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
   `Shared0T.Insts.CoreConvertAsRef.as_ref,
   `state.signed_prekey.GenericSignedPreKey.deserialize.external]


/-- The closure of the honest run of the callers with prekey records in Bob's stores on any entry
points (`callerFirstMessage_abort` and `callerFirstMessage_neverAgrees`). It is that of
`callerRunAxioms`, with the two leaves that the extracted dictionaries of the prekey
records reach and that no step calls: `Shared0T.Insts.CoreConvertAsRef.as_ref` and
`state.signed_prekey.GenericSignedPreKey.deserialize.external`. -/
def recordCallerRunAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound,
   `curve.PrivateKey.calculate_signature,
   `curve.PublicKey.verify_signature_for_multipart_message,
   `curve25519_dalek.scalar.clamp_integer,
   `prost.encoding.DecodeContext,
   `prost.error.DecodeError,
   `prost.error.EncodeError,
   `uuid.error.Error,
   `x25519_dalek.x25519.PublicKey,
   `x25519_dalek.x25519.StaticSecret,
   `I32.Insts.SubtleConstantTimeEq.ct_eq,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
   `Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
   `Shared0T.Insts.CoreConvertAsRef.as_ref,
   `Str.Insts.AllocBorrowToOwnedString.to_owned,
   `alloc.vec.Vec.pop,
   `alloc.vec.Vec.remove,
   `bytes.buf.uninit_slice.UninitSlice,
   `core.num.niche_types.NonZeroU8Inner,
   `core.num.nonzero.NonZero,
   `core.result.Result.ok,
   `core.str.Str.as_bytes,
   `core.str.Str.len,
   `core.str.Str.split_at,
   `uuid.parser.Uuid.try_parse,
   `x25519_dalek.x25519.PublicKey.as_bytes,
   `x25519_dalek.x25519.StaticSecret.to_bytes,
   `prost.message.Message.decode.external,
   `prost.message.Message.encode.external,
   `prost.message.Message.encode_to_vec.external,
   `state.signed_prekey.GenericSignedPreKey.deserialize.external,
   `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
   `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
   `core.option.Option.Insts.CoreOpsTry_traitTry.branch,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
   `proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
   `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
   `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]

/-- The closure of the start equations with prekey records in Bob's stores
(`callerSteps_setup_eq` and `callerSteps_setup_eq_all`). It is that of `setupEqAxioms`, with the two
leaves that the extracted dictionaries of the prekey records reach and that no step calls:
`Shared0T.Insts.CoreConvertAsRef.as_ref` and
`state.signed_prekey.GenericSignedPreKey.deserialize.external`. -/
def recordSetupEqAxioms : AxiomSet :=
  setupEqAxioms ++
    [`Shared0T.Insts.CoreConvertAsRef.as_ref,
     `state.signed_prekey.GenericSignedPreKey.deserialize.external]

/-- The closure of the session set-up with prekey records in Bob's stores
(`sessionSetup_returnsSessions`, `setup_neverAgrees_zero` and `sessionSetupExp_sound`). It is that
of `sessionSetupAxioms`, with the same two leaves of the prekey record dictionaries. -/
def recordSessionSetupAxioms : AxiomSet :=
  sessionSetupAxioms ++
    [`Shared0T.Insts.CoreConvertAsRef.as_ref,
     `state.signed_prekey.GenericSignedPreKey.deserialize.external]

end Protocols.AxiomSets
