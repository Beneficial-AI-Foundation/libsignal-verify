/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.BranchHelpers
import Protocols.PQXDH.Contracts

/-!
# The Kyber1024 wrappers from the contracts on libcrux

`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters`
(`rust/protocol/src/kem/kyber1024.rs`) have extracted Lean bodies. They convert the key and
ciphertext bytes with `try_from`, draw 32 bytes of randomness with `next_u32`, call
`libcrux-ml-kem` 0.0.10 and export the ciphertext with `as_ref`. This file proves the three
wrapper statements of `Protocols/PQXDH/Contracts.lean` from the six contracts on `libcrux-ml-kem`
in the same file:

* `kyberEncapsBadLength_of_libcrux` proves `KyberEncapsBadLength` from the error direction of
  `LibcruxPublicKeyTryFrom`;
* `kyberEncapsBackend_of_libcrux` proves `KyberEncapsBackend` from `LibcruxPublicKeyTryFrom`,
  `LibcruxKyberEncapsTotal` and `LibcruxCiphertextAsRef`;
* `kyberDecaps_of_libcrux` proves `KyberDecaps` from `LibcruxPrivateKeyTryFrom`,
  `LibcruxCiphertextTryFrom` and `LibcruxKyberDecapsTotal`.

`encapsulate_loop_inv` states the invariant rule for the randomness loop in `encapsulate`. With the
round trip `LibcruxCiphertextRoundTrip`, `decapsulate_of_exported` shows that decapsulation passes
to libcrux the ciphertext whose bytes it receives. The fixtures for these wrappers are in
`ProtocolsTest/PQXDH/PremiseFixtures.lean`.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol
open kem.kyber1024.ParametersParameters.encapsulate
open kem.kyber1024.ParametersParameters.decapsulate

namespace Protocols.PQXDH

/-- `to_vec` on a byte slice `s` returns a vector whose underlying slice is `s`. -/
private theorem to_vec_u8 (s : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok { slice := s } := by
  have h := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
  cases hr : alloc.slice.Slice.to_vec core.clone.CloneU8 s with
  | ret v =>
    rw [hr] at h
    have h' : s = v.slice := (Aeneas.Std.WP.spec_ok v).mp h
    rw [h']
  | vis e k => rw [hr] at h; exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim
  | div => rw [hr] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

/-- Encapsulation on a key whose length is not 1568 bytes returns `BadKEMKeyLength` and the
unchanged generator state, for every generator. This proves `KyberEncapsBadLength` from the error
direction of `LibcruxPublicKeyTryFrom` alone. -/
theorem kyberEncapsBadLength_of_libcrux (hPkFrom : LibcruxPublicKeyTryFrom) :
    KyberEncapsBadLength := by
  intro R crng key r hlen
  have h := (hPkFrom key.data).2 hlen
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, h,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorBadKEMKeyLength.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]


/-- The randomness loop of encapsulation preserves an invariant `I` indexed by the number of bytes
written. Suppose that for every `i < e`, whenever `I i r a` holds, `next_u32 r` returns a draw `x`
and state `r'` such that `I (i + 1) r' (a.set i (UScalar.cast .U8 x))` holds. Then for `s ≤ e` with
`I s r a`, the loop over `[s, e)` returns a state and array that satisfy `I e`. -/
theorem encapsulate_loop_inv {R : Type} (crng : rand_core_1.CryptoRng R) (e : Usize)
    (he : e.val ≤ 32) (I : Nat → R → Array U8 32#usize → Prop)
    (hstep : ∀ (i : Usize) (r : R) (a : Array U8 32#usize), i.val < e.val → I i.val r a →
      crng.RngCoreInst.next_u32 r ⦃ x r' => I (i.val + 1) r' (a.set i (UScalar.cast .U8 x)) ⦄)
    (s : Usize) (r : R) (a : Array U8 32#usize) (hs : s.val ≤ e.val) (hI : I s.val r a) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop crng
      { start := s, «end» := e } r a ⦃ r' a' => I e.val r' a' ⦄ := by
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop
  apply loop.spec_decr_nat (measure := fun x => x.1.end.val - x.1.start.val)
    (inv := fun x => x.1.end = e ∧ x.1.start.val ≤ e.val ∧ I x.1.start.val x.2.1 x.2.2)
  · rintro ⟨it, r, a⟩ ⟨hend, hle, hI⟩
    subst hend
    dsimp only at hI hle he hs hstep ⊢
    unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop.body
    by_cases hlt : it.start.val < it.end.val
    · obtain ⟨⟨o, it'⟩, hnext, ho, hs', he'⟩ := exists_ok_of_spec
        (core.iter.range.IteratorRange.next_UScalar_some_spec (ty := .Usize)
          (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
          (fun _ => rfl) (fun _ _ => rfl) it hlt)
      subst ho
      obtain ⟨⟨x, r'⟩, hdraw, hpost⟩ := exists_ok_of_spec (hstep it.start r a hlt hI)
      have hupd : a.update it.start (UScalar.cast .U8 x) =
          ok (a.set it.start (UScalar.cast .U8 x)) := by
        have := Array.update_spec a it.start (UScalar.cast .U8 x) (by scalar_tac)
        obtain ⟨v, hv, rfl⟩ := exists_ok_of_spec this
        exact hv
      simp only [WP.uncurry'] at hpost
      simp [hnext, hdraw, lift, hupd, he', hs', hpost]
      omega
    · obtain ⟨⟨o, it'⟩, hnext, ho, hit⟩ := exists_ok_of_spec
        (core.iter.range.IteratorRange.next_UScalar_none_spec (ty := .Usize)
          (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
          (fun _ _ => rfl) it (by omega))
      have hse : it.start.val = it.end.val := by omega
      subst ho hit
      simpa [hnext, hse] using hI
  · exact ⟨rfl, hs, hI⟩

/-- On a 1568-byte key with a generator total on `Dom` and an initial state in `Dom`, encapsulation
returns a 32-byte shared secret, a 1568-byte ciphertext (in that order), and a new state in `Dom`.
This proves `KyberEncapsBackend` from the success direction of `LibcruxPublicKeyTryFrom`,
`LibcruxKyberEncapsTotal` and `LibcruxCiphertextAsRef`. The draws use the `next_u32` clause of
`RngTotal`. -/
theorem kyberEncapsBackend_of_libcrux (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEnc : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef) : KyberEncapsBackend := by
  intro R crng Dom hRng key r hlen hr
  obtain ⟨pk, hpk⟩ := (hPkFrom key.data).1 hlen
  have hloop := encapsulate_loop_inv crng
    (Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8))) (by simp)
    (fun _ r _ => Dom r) (fun _ r _ _ hr => (hRng r hr).1) 0#usize r (Array.repeat 32#usize 0#u8)
    (by simp) hr
  obtain ⟨⟨r1, rnd⟩, hl, hd⟩ := exists_ok_of_spec hloop
  simp only [WP.uncurry'_pair] at hd
  obtain ⟨ct, ss, he⟩ := hEnc pk rnd
  obtain ⟨s, hs, hslen⟩ := hCtRef ct
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hpk,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, lift, hl, he,
    Array.Insts.CoreConvertAsRefSlice.as_ref, to_vec_u8, alloc.vec.FromBoxSliceVec.from, hs,
    hslen, hd]

/-- Decapsulation matches the three branches of `KyberDecaps`. This proves `KyberDecaps` from
`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom` and `LibcruxKyberDecapsTotal`. -/
theorem kyberDecaps_of_libcrux (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hDec : LibcruxKyberDecapsTotal) : KyberDecaps := by
  intro sk ct
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
  by_cases hs : sk.data.length = 3168
  · obtain ⟨skv, hskv⟩ := (hSkFrom sk.data).1 hs
    by_cases hc : ct.length = 1568
    · obtain ⟨ctv, hctv⟩ := (hCtFrom ct).1 hc
      obtain ⟨ss, hss⟩ := hDec skv ctv
      simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv, hctv, hss,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        Array.Insts.CoreConvertAsRefSlice.as_ref, to_vec_u8,
        alloc.vec.FromBoxSliceVec.from, hs, hc]
    · have hctv := (hCtFrom ct).2 hc
      simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv, hctv,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorDecapsulateError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hs, hc]
  · have hskv := (hSkFrom sk.data).2 hs
    simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorDecapsulateError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hs]

open libcrux_ml_kem.types in
/-- Suppose `as_ref` exports the bytes `s` from a libcrux ciphertext `ctv`, and `try_from` accepts
the bytes of a secret key `sk` as `skv`. Then decapsulation on `sk` and `s` returns the 32 bytes
that libcrux's `kyber1024::decapsulate` returns on `skv` and `ctv`. Thus the extracted wrapper
(`rust/protocol/src/kem/kyber1024.rs:42-54` in the committed tree) passes the ciphertext to libcrux
unchanged. The proof uses the direction from `as_ref` to `try_from` of
`LibcruxCiphertextRoundTrip`. -/
theorem decapsulate_of_exported (hRT : LibcruxCiphertextRoundTrip)
    (sk : kem.KeyMaterial kem.Secret) (skv : MlKemPrivateKey 3168#usize)
    (hsk : MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
      3168#usize sk.data = .ok (.Ok skv))
    (ctv : MlKemCiphertext 1568#usize) (s : Slice U8)
    (hs : MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref ctv = .ok s)
    (ss : Array U8 32#usize)
    (hdec : libcrux_ml_kem.mlkem1024.kyber.decapsulate skv ctv = .ok ss) :
    ∃ out : Slice U8,
      kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate sk s =
        .ok (.Ok out) ∧ out.val = ss.val := by
  have hct := (hRT s ctv).mpr hs
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hsk, hct, hdec,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    Array.Insts.CoreConvertAsRefSlice.as_ref, to_vec_u8,
    alloc.vec.FromBoxSliceVec.from]


end Protocols.PQXDH
