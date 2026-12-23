/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Core.Curve.PrivateKey
import Proofs.Edwards.IsTorsionFree
import Proofs.Montgomery.ToEdwards
import Protocols.PQXDH.BranchHelpers
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.EdwardsMap

/-!
# The torsion check and canonical keys from upstream `curve25519-dalek`

Core's `PublicKey::is_torsion_free` (`rust/core/src/curve.rs:165-174`) converts the bytes of a
public key to an Edwards point with `MontgomeryPoint::to_edwards` (sign 0) and returns `false`
on `None` and the result of `EdwardsPoint::is_torsion_free` otherwise. `PublicKey::is_canonical`
(`:188-190`) also requires `scalar_is_in_range` (`:176-186`), which rejects the bytes with bit 255
set and the encodings of `p` to `2^255 - 1`.

* `scalar_is_in_range_of_lt`: bytes whose little-endian value is below `p` pass the range check.
  This is a property of the extracted code alone.
* `torsionFreeTotal` proves `TorsionFreeTotal` directly from upstream's `to_edwards_spec` and
  `is_torsion_free_spec` (`«64bit-tables»` serial configuration).
* `derivedCanonical_of_contracts` proves `DerivedCanonical` from `X25519SecretContract` and
  upstream's `to_edwards_spec` and `is_torsion_free_spec`: a derived public key has the bytes
  `X25519(c, 9)`, which `montgomeryToEdwards` maps into the subgroup of order `L`
  (`montgomeryToEdwards_X25519_basepoint`), and whose value is a canonical encoding, below `p`.
-/

open Aeneas Aeneas.Std Result

namespace Protocols.PQXDH

/-- The bytes that `scalar_is_in_range` rejects, other than those with bit 255 set: low byte at
least `237`, bytes `1` to `30` equal to `255`, byte `31` equal to `127`. Their value is at
least `2^255 - 19 = p`. -/
private theorem p_le_of_rejected (k : Array U8 32#usize) (h0 : 237 ≤ (k.val[0]'(by simp)).val)
    (hmid : ∀ j (hj : 1 ≤ j ∧ j ≤ 30), (k.val[j]'(by simp; omega)).val = 255)
    (h31 : (k.val[31]'(by simp)).val = 127) :
    curve25519.p ≤ ∑ i : Fin 32, (k.val[i.val]'(by simp)).val * 256 ^ i.val := by
  let g : Fin 32 → ℕ := fun i => if i.val = 0 then 237 else if i.val = 31 then 127 else 255
  have hg : ∀ i : Fin 32, g i ≤ (k.val[i.val]'(by simp)).val := by
    intro i
    have hi := i.isLt
    simp only [g]
    split_ifs with hi0 hi31
    · simpa only [hi0] using h0
    · simp only [hi31]
      omega
    · rw [hmid i.val ⟨by omega, by omega⟩]
  have hsum : ∑ i : Fin 32, g i * 256 ^ i.val = curve25519.p := by
    rw [curve25519.p_eq_numeral]
    simp only [g, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hg i)

/-- A public key whose bytes encode a value below `p` passes the range check `scalar_is_in_range`
(`rust/core/src/curve.rs:176-186`): bit 255 is clear, and the bytes are not one of the encodings of
`p` to `2^255 - 1` that the check rejects. -/
theorem scalar_is_in_range_of_lt (k : Array U8 32#usize)
    (hk : curve25519.decodeLittleEndian k.toVector < curve25519.p) :
    libsignal_core.curve.PublicKey.scalar_is_in_range { key := .DjbPublicKey k } = ok true := by
  have hsum_eq : curve25519.decodeLittleEndian k.toVector =
      ∑ i : Fin 32, (k.val[i.val]'(by simp)).val * 256 ^ i.val := by
    rw [Array.decodeLittleEndian_toVector, Array.asNat_eq_sum]
    change ∑ i ∈ Finset.range 32, 2 ^ (8 * i) * k[i]!.val = _
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < k.val.length := by simp
    have hk_i : k[i.val]! = k.val[i.val]'hi := by
      rw [Array.getElem!_Nat_eq, getElem!_pos k.val i.val hi]
    rw [hk_i, show 2 ^ (8 * i.val) = 256 ^ i.val by rw [pow_mul]; rfl, mul_comm]
  rw [hsum_eq] at hk
  have h31 : (k.val[31]'(by simp)).val < 128 := by
    have hp : curve25519.p < 128 * 256 ^ 31 := curve25519.p_lt_two_pow_255.trans_eq (by norm_num)
    have hle := Finset.single_le_sum
      (f := fun i : Fin 32 => (k.val[i.val]'(by simp)).val * 256 ^ i.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (31 : Fin 32))
    exact Nat.lt_of_mul_lt_mul_right (hle.trans_lt (hk.trans hp))
  have hand : (k.val[31]'(by simp) &&& 128#u8) = 0#u8 := by
    have hlt : ∀ n < 128, n &&& 128 = 0 := by decide
    rw [UScalar.eq_equiv, UScalar.val_and]
    exact hlt _ h31
  have hi : ∀ (i : Usize) (h : i.val < 32), k[i]? = some (k.val[i.val]'(by simpa using h)) := by
    intro i h
    simp [Array.getElem?_Usize_eq, h]
  obtain ⟨s, hs, hsv, -⟩ := exists_ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step k
    { start := 1#usize, «end» := 31#usize } (by decide) (by decide))
  have hne : ∀ x y : U8, core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ ¬ x = y ⦄ := by
    intro x y
    simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
  obtain ⟨b1, hb1, hb1s⟩ := exists_ok_of_spec (core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 s (Array.repeat 30#usize 255#u8).to_slice hne)
  have hrep : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.repeat 30#usize 255#u8) () = ok (Array.repeat 30#usize 255#u8).to_slice := rfl
  have hsub : core.num.U8.wrapping_sub 0#u8 19#u8 = 237#u8 := by decide
  unfold libsignal_core.curve.PublicKey.scalar_is_in_range
  simp only [Array.index_usize, hi 31#usize (by decide), hi 0#usize (by decide), lift, bind_ok, hs,
    hrep, hb1, hsub]
  change (do
      let b ← if ((k.val[31]'(by simp) &&& 128#u8) != 0#u8) = true then ok true
        else if k.val[0]'(by simp) ≥ 237#u8 then
          if b1 = true then ok (decide (k.val[31]'(by simp) = 127#u8)) else ok false
        else ok false
      ok (decide ¬b = true)) = ok true
  rw [hand]
  by_cases h0 : k.val[0]'(by simp) ≥ 237#u8
  · by_cases hb : b1 = true
    · by_cases h127 : k.val[31]'(by simp) = 127#u8
      · exfalso
        have hsl : s.val = List.replicate 30 255#u8 := by
          rw [hb1s.mp hb, Array.val_to_slice, Array.repeat_val]
          rfl
        refine absurd hk (not_lt.mpr (p_le_of_rejected k ?_ ?_ ?_))
        · simpa [UScalar.le_equiv] using h0
        · intro j hj
          have hj' := congrArg (fun l => l[j - 1]?) (hsv.symm.trans hsl)
          have e1 : (1#usize).val = 1 := rfl
          have e31 : (31#usize).val = 31 := rfl
          simp only [List.slice, List.getElem?_take, List.getElem?_drop, e1, e31,
            show j - 1 < 31 - 1 by omega, ↓reduceIte, show 1 + (j - 1) = j by omega,
            List.getElem?_replicate,
            List.getElem?_eq_getElem (show j < k.val.length by simp; omega),
            Option.some.injEq] at hj'
          rw [hj']
          rfl
        · rw [h127]
          rfl
      · simp [h0, hb, h127]
    · simp [h0, hb]
  · simp [h0]

/-- Under `X25519SecretContract`, a public key that `public_key` derives from the private bytes
`b` has the bytes `X25519(c, 9)`, where `c` is what `clamp_integer` returns on `b`. -/
private theorem public_key_djb_bytes (hX : X25519SecretContract) {b : Array U8 32#usize}
    {pk : ECPub}
    (h : libsignal_core.curve.PrivateKey.public_key { key := .DjbPrivateKey b } = .ok (.Ok pk)) :
    ∃ c : Array U8 32#usize,
      pk = ⟨.DjbPublicKey
        (Array.ofVector (curve25519.X25519 c.toVector (curve25519.encodeUCoordinate 9)))⟩ := by
  rw [libsignal_core.curve.PrivateKey.public_key_djb_eq] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨c, -, sec, hsec, pk', hpk', a, ha, h⟩ := h
  obtain ⟨sec', hsec', hbytes⟩ := hX.1 c
  obtain rfl := Result.ok_injective (hsec.symm.trans hsec')
  obtain ⟨x, pk'', hx, hpk'', ha'⟩ := hX.2 sec
  obtain rfl := Result.ok_injective (hbytes.symm.trans hx)
  obtain rfl := Result.ok_injective (hpk'.symm.trans hpk'')
  obtain rfl := Result.ok_injective (ha.symm.trans ha')
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
  exact ⟨c, h.symm⟩

/-- The torsion check returns on every public key: upstream's `to_edwards_spec` returns either
`none` (giving `false`) or `some q` with `q.OnCurve ∧ q.LimbsLt 52`, which feeds directly into
upstream's `is_torsion_free_spec`. -/
theorem torsionFreeTotal : TorsionFreeTotal := by
  rintro ⟨⟨k⟩⟩
  obtain ⟨o, ho, -, hinv⟩ := exists_ok_of_spec
    (Curve25519Dalek.montgomery.MontgomeryPoint.«64bit-tables».to_edwards_spec k 0#u8)
  simp only [_root_.curve.PublicKey.is_torsion_free,
    libsignal_core.curve.PublicKey.is_torsion_free,
    curve25519_dalek.montgomery.MontgomeryPoint.to_edwards, ho, bind_ok]
  cases o with
  | none => exact ⟨false, core.option.Option.is_some_and_none _ _⟩
  | some q =>
    obtain ⟨hon, hlim⟩ := hinv q rfl
    obtain ⟨b, hb, -⟩ := exists_ok_of_spec
      (Curve25519Dalek.edwards.«EdwardsPoint64bit-tables».is_torsion_free_spec q hlim hon)
    refine ⟨b, ?_⟩
    open libsignal_core.curve.PublicKey.is_torsion_free.closure.Insts in
    simp only [core.option.Option.is_some_and_some, CoreOpsFunctionFnOnceTupleEdwardsPointBool,
      CoreOpsFunctionFnOnceTupleEdwardsPointBool.call_once,
      curve25519_dalek.edwards.EdwardsPoint.is_torsion_free, hb]

/-- Under `X25519SecretContract`, a derived public key passes `is_canonical`: `DerivedCanonical`.
Its bytes are `X25519(c, 9)`; upstream's `to_edwards_spec` maps them to a bounded, on-curve point
in the subgroup of order `L` (`montgomeryToEdwards_X25519_basepoint`), so upstream's
`is_torsion_free_spec` returns `true`, and their value is the canonical encoding of a field
element, below `p` (`scalar_is_in_range_of_lt`). -/
theorem derivedCanonical_of_contracts (hX : X25519SecretContract) : DerivedCanonical := by
  rintro ⟨⟨b⟩⟩ pk h
  obtain ⟨c, rfl⟩ := public_key_djb_bytes hX h
  obtain ⟨P, hP, hLP⟩ := montgomeryToEdwards_X25519_basepoint c.toVector
  set X := curve25519.X25519 c.toVector (curve25519.encodeUCoordinate 9) with hXdef
  obtain ⟨o, ho, hmap, hinv⟩ := exists_ok_of_spec
    (Curve25519Dalek.montgomery.MontgomeryPoint.«64bit-tables».to_edwards_spec
      (Array.ofVector (n := 32#usize) X) 0#u8)
  rw [Array.toVector_ofVector, show (0#u8 : U8).val = 0 from rfl,
    montgomeryToEdwards_zero_eq_decodeLenient, hP] at hmap
  obtain ⟨E, rfl, hE⟩ := Option.map_eq_some_iff.mp hmap
  obtain ⟨hon, hlim⟩ := hinv E rfl
  obtain ⟨t, ht, htiff⟩ := exists_ok_of_spec
    (Curve25519Dalek.edwards.«EdwardsPoint64bit-tables».is_torsion_free_spec E hlim hon)
  have htt : t = true := htiff.mpr (hE ▸ hLP)
  have hlt : curve25519.decodeLittleEndian (Array.ofVector (n := 32#usize) X).toVector <
      curve25519.p := by
    rw [Array.toVector_ofVector, hXdef, curve25519.X25519,
      curve25519.decodeLittleEndian_encodeUCoordinate]
    exact curve25519.encodeU_lt _
  open libsignal_core.curve.PublicKey.is_torsion_free.closure.Insts in
  simp only [libsignal_core.curve.PublicKey.is_canonical,
    libsignal_core.curve.PublicKey.is_torsion_free,
    curve25519_dalek.montgomery.MontgomeryPoint.to_edwards, ho, bind_ok,
    core.option.Option.is_some_and_some, CoreOpsFunctionFnOnceTupleEdwardsPointBool,
    CoreOpsFunctionFnOnceTupleEdwardsPointBool.call_once,
    curve25519_dalek.edwards.EdwardsPoint.is_torsion_free, ht, htt, ↓reduceIte]
  exact scalar_is_in_range_of_lt _ hlt

end Protocols.PQXDH
