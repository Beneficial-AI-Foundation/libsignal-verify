/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerRecords
import Protocols.PQXDH.KeyGen
import Protocols.Specs.AxiomSets

/-!
# Fixtures for Bob's steps with prekey records

These fixtures exercise `Protocols.PQXDH.StagedRecords.bobStep`, whose stores return prekey records
that the step decodes with the extracted `key_pair`, and the premises on clamped keys.

- `bobStep_signed31`: a signed prekey record whose public key is the type byte `5` with 32 bytes
  and whose private key has 31 bytes makes the step return the error `BadKeyLength` of curve25519
  with the length `31`.
- `bobStep_kyberBadTag`: when the signed prekey record decodes to a key pair, a Kyber prekey record
  whose public key is the single byte `0` makes the step return the error `BadKEMKeyType 0`.
- `exists_valid_clamped`: under the contracts on `clamp_integer` and on x25519-dalek's
  `StaticSecret`, some curve25519 key pair is both valid (`ECKeyPairValid`) and clamped
  (`ECKeyPairClamped`), so the premises on clamped keys can hold together with the premises on
  valid keys.
-/

open Aeneas Aeneas.Std
open libsignal_protocol

namespace Protocols.PQXDH.StagedRecords

open libsignal_protocol.state

variable {Rand : Type}

/-- A byte vector of length `n` filled with `x`. -/
private def fillVec (n : Usize) (x : U8) : alloc.vec.Vec U8 :=
  { slice := (Aeneas.Std.Array.repeat n x).to_slice }

/-- A signed prekey record with ID `0` and timestamp `0`, whose public key is the type byte `5`
followed by 32 bytes, whose private key has 31 bytes, and whose signature is empty. -/
def signed31 : state.signed_prekey.SignedPreKeyRecord :=
  ⟨⟨0#u32, fillVec 33#usize 5#u8, fillVec 31#usize 0#u8,
    fillVec 0#usize 0#u8, 0#u64⟩⟩

/-- A Kyber prekey record with ID `0` and timestamp `0`, whose public key is the single byte `0`,
and whose secret key and signature are empty. -/
def kyberBadTag : state.kyber_prekey.KyberPreKeyRecord :=
  ⟨⟨0#u32, fillVec 1#usize 0#u8, fillVec 0#usize 0#u8,
    fillVec 0#usize 0#u8, 0#u64⟩⟩

/-- A specification of a computation that holds gives the value that the computation returns. -/
private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

/-- The extracted decoder of an EC public key returns the Djb public key of the 32 bytes `v` that
follow the type byte `5`. -/
private theorem ecPublic_deserialize (s : Slice U8) (v : Array U8 32#usize)
    (hs : s.val = 5#u8 :: v.val) :
    libsignal_core.curve.PublicKey.deserialize s = .ok (.Ok { key := .DjbPublicKey v }) := by
  have hv : v.val.length = 32 := by simp
  obtain ⟨tl, htl, hsf⟩ : ∃ tl : Slice U8, tl.val = v.val ∧
      core.slice.Slice.split_first s = .ok (some (5#u8, tl)) := by
    unfold core.slice.Slice.split_first
    split
    · simp_all
    · rename_i x xs h
      rw [hs] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, by simp [hs], rfl⟩
  have hchunk : core.slice.Slice.split_first_chunk 32#usize tl =
      .ok (some (v, Slice.from [] (by simp))) := by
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
      .ok (.Ok .Djb) := rfl
  unfold libsignal_core.curve.PublicKey.deserialize
  simp [hsf, hchunk, hlen, htry, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.is_empty]

/-- The public key of `signed31` decodes to the Djb public key of 32 bytes `5`. -/
private theorem signed31_public :
    libsignal_core.curve.PublicKey.deserialize (fillVec 33#usize 5#u8).deref =
      .ok (.Ok { key := .DjbPublicKey (Array.repeat 32#usize 5#u8) }) := by
  apply ecPublic_deserialize
  simp [fillVec, alloc.vec.Vec.deref, alloc.vec.Vec.val, Array.repeat, Array.to_slice,
    List.replicate_succ]

/-- The private key of `signed31` has 31 bytes. -/
private theorem signed31_private_length : Slice.len (fillVec 31#usize 0#u8).deref = 31#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, fillVec, alloc.vec.Vec.deref, alloc.vec.Vec.val, Array.repeat,
    Array.to_slice]

/-- The extracted decoder of an EC private key returns `BadKeyLength` on the 31 bytes of
`signed31`, before it calls `clamp_integer`. -/
private theorem signed31_private :
    libsignal_core.curve.PrivateKey.deserialize (fillVec 31#usize 0#u8).deref =
      .ok (.Err (.BadKeyLength .Djb 31#usize)) := by
  unfold libsignal_core.curve.PrivateKey.deserialize
  have htf : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8
      (fillVec 31#usize 0#u8).deref = .ok (.Err ()) := by
    unfold core.array.TryFromArrayCopySlice.try_from
    split
    · rename_i h
      exfalso
      simp [fillVec, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.length, Array.repeat,
        Array.to_slice] at h
    · rfl
  open libsignal_core.curve.PrivateKey.deserialize.closure in
  simp [htf, core.result.Result.map_err,
    Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorCurveError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    signed31_private_length]

/-- The extracted `key_pair` of the signed prekey record `signed31` returns the error
`BadKeyLength` of curve25519 with the length `31`. -/
private theorem signed31_key_pair :
    state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst signed31 =
      .ok (.Err (.BadKeyLength .Djb 31#usize)) := by
  have hget : ∀ r, signedRecordInst.get_storage r = .ok r.signed_pre_key := fun _ => rfl
  dsimp only at hget
  open _root_.libsignal_core.curve in
  open _root_.libsignal_protocol.libsignal_core.curve in
  open _root_.libsignal_protocol.libsignal_core.curve.KeyPair.Insts in
  simp [signed_prekey.GenericSignedPreKey.key_pair.default, hget, signed31,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdePublicKeyPrivateKey.from_public_and_private,
    KeyPair.from_public_and_private,
    PublicKey.Insts.CoreConvertTryFromShared0SliceU8CurveError.try_from,
    PrivateKey.Insts.CoreConvertTryFromShared0SliceU8CurveError.try_from,
    signed31_public, signed31_private, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    error.SignalProtocolError.Insts.CoreConvertFromCurveError.from]

/-- The extracted decoder of a Kyber1024 public key returns `BadKEMKeyType 0` on the single byte
`0`. -/
private theorem kyberBadTag_public :
    kem.Key.deserialize kem.Public.Insts.Libsignal_protocolKemKeyKind (fillVec 1#usize 0#u8).deref =
      .ok (.Err (.BadKEMKeyType 0#u8)) := by
  have hv : (fillVec 1#usize 0#u8).deref.val = [0#u8] := by
    simp [fillVec, alloc.vec.Vec.deref, alloc.vec.Vec.val, Array.repeat, Array.to_slice]
  have hidx : Slice.index_usize (fillVec 1#usize 0#u8).deref 0#usize = .ok 0#u8 := by
    simp [Slice.index_usize, hv]
  have htry : kem.KeyType.Insts.CoreConvertTryFromU8SignalProtocolError.try_from 0#u8 =
      .ok (.Err (.BadKEMKeyType 0#u8)) := rfl
  unfold kem.Key.deserialize
  simp [hv, hidx, htry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The extracted `key_pair` of the Kyber prekey record `kyberBadTag` returns the error
`BadKEMKeyType 0`, before it reads the secret key. -/
private theorem kyberBadTag_key_pair :
    state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kyberBadTag =
      .ok (.Err (.BadKEMKeyType 0#u8)) := by
  have hget : ∀ r, kyberRecordInst.get_storage r = .ok r.signed_pre_key := fun _ => rfl
  dsimp only at hget
  open kem.KeyPair.Insts in
  simp [signed_prekey.GenericSignedPreKey.key_pair.default, hget, kyberBadTag,
    Libsignal_protocolStateSigned_prekeyKeyPairSerdeKeyPublicKeySecret.from_public_and_private,
    kem.KeyPair.from_public_and_private,
    kem.KeyPublic.Insts.CoreConvertTryFromShared0SliceU8SignalProtocolError.try_from,
    kem.KeySecret.Insts.CoreConvertTryFromShared0SliceU8SignalProtocolError.try_from,
    core.result.Result.Insts.CoreOpsTry.branch, kyberBadTag_public,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A lifted error ends the run of a step: it returns the error and leaves the state. -/
private theorem run_liftExcept_error_bind {σ α β : Type} (e : error.SignalProtocolError)
    (f : α → CallerM σ β) (s : σ) :
    ExceptT.run ((liftExcept (Except.error e : Except error.SignalProtocolError α) :
      CallerM σ α) >>= f) s = .ok (.error e, s) := by
  rw [ExceptT.run_bind]
  change StateT.run (ExceptT.run (liftExcept (Except.error e)) >>= _) s = _
  simp [liftExcept, ExceptT.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
    StateT.run_pure, pure_tc_eq]

/-- On every store whose signed prekey store returns `signed31`, Bob's step on the trust answer
`true`, a message that is not of the pre-Kyber version and a record with no matching session
returns the error `BadKeyLength` of curve25519 with the length `31`, and the same record. -/
theorem bobStep_signed31 (E : EntryPoints Rand)
    (a b : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (r : state.session.SessionRecord)
    (hr : session_core.reuse_matching_session m r = .ok (.Ok false, r))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) :
    bobStep E a b (.Ok true) { S with signedPreKey := fun _ => .Ok signed31 } m r =
      .ok (.error (.BadKeyLength .Djb 31#usize), r) := by
  have h1 : session_core.require_trusted_identity true a = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  have hrej := session_core.reject_pre_kyber_version_ok m hv
  unfold bobStep
  dsimp only
  simp only [answerExcept]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hr)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hrej _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ signed31_key_pair _)]
  exact run_liftExcept_error_bind _ _ _

/-- On every store whose signed prekey record under the message's ID decodes to a key pair and
whose Kyber prekey store returns `kyberBadTag`, Bob's step on the trust answer `true`, a message
with a Kyber payload that is not of the pre-Kyber version, and a record with no matching session
returns the error `BadKEMKeyType 0`, and the same record. -/
theorem bobStep_kyberBadTag (E : EntryPoints Rand)
    (a b : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (r : state.session.SessionRecord)
    (p : protocol.KyberPayload) (hp : m.kyber_payload = some p)
    (spr : state.signed_prekey.SignedPreKeyRecord) (sp : ECKeyPair)
    (hs : S.signedPreKey m.signed_pre_key_id = .Ok spr)
    (hd : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok sp))
    (hr : session_core.reuse_matching_session m r = .ok (.Ok false, r))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) :
    bobStep E a b (.Ok true) { S with kyberPreKey := fun _ => .Ok kyberBadTag } m r =
      .ok (.error (.BadKEMKeyType 0#u8), r) := by
  have h1 : session_core.require_trusted_identity true a = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  have hrej := session_core.reject_pre_kyber_version_ok m hv
  have hkid := session_core.required_kyber_pre_key_id_some m p hp
  unfold bobStep
  dsimp only
  simp only [answerExcept]
  rw [hs]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hr)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hrej _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hd _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hkid _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ kyberBadTag_key_pair _)]
  exact run_liftExcept_error_bind _ _ _

/-- Under `ClampIntegerContract` and `X25519SecretContract`, some curve25519 key pair is valid and
clamped. -/
theorem exists_valid_clamped (hClamp : ClampIntegerContract) (hX : X25519SecretContract) :
    ∃ kp : ECKeyPair, ECKeyPairValid kp ∧ ECKeyPairClamped kp := by
  obtain ⟨c, hc, hcc⟩ := hClamp (Array.repeat 32#usize 0#u8)
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, a, hpk, ha⟩ := hX.2 sec
  have hpub : _root_.curve.PrivateKey.public_key { key := .DjbPrivateKey c } =
      .ok (.Ok { key := .DjbPublicKey a }) := by
    have h := libsignal_core.curve.PrivateKey.public_key_djb_eq c
    simp only [hcc, hsec, hpk, ha, bind_ok] at h
    exact h
  exact ⟨⟨{ key := .DjbPublicKey a }, { key := .DjbPrivateKey c }⟩, hpub, c, rfl, hcc⟩

end Protocols.PQXDH.StagedRecords

/-! ## Axioms of the fixtures

The two fixtures on Bob's step reach the extracted decoders of the prekey records, so their axioms
are those of `recordBobStepAxioms`. `exists_valid_clamped` uses only the contracts' leaves of
`clamp_integer` and of `x25519-dalek`, those of `generateClampedAxioms`. -/

open Protocols.AxiomSets

guard_axioms Protocols.PQXDH.StagedRecords.bobStep_signed31 = recordBobStepAxioms
guard_axioms Protocols.PQXDH.StagedRecords.bobStep_kyberBadTag = recordBobStepAxioms
guard_axioms Protocols.PQXDH.StagedRecords.exists_valid_clamped = generateClampedAxioms
