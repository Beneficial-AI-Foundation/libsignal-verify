/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Proofs.Curve25519.Montgomery
import Proofs.Curve25519.Edwards.Encoding
import Proofs.Curve25519.ToEllipticCurve.TwistedEdwards.Lemmas
import Protocols.PQXDH.X25519

/-!
# The Montgomery-to-Edwards map of curve25519-dalek

libsignal's torsion check `PublicKey::is_torsion_free` (`rust/core/src/curve.rs:165-174`) turns
the 32 bytes of an X25519 public key into an Edwards point with curve25519-dalek's
`MontgomeryPoint::to_edwards` and asks whether that point is torsion-free. `montgomeryToEdwards`
states what `to_edwards` computes, in the mathematics of upstream
`dalek-cryptography/curve25519-dalek`: the birational map of RFC 7748 §4.1 from the u-coordinate to
the y-coordinate, then the lenient point decoding of curve25519-dalek's
`CompressedEdwardsY::decompress`. `montgomeryToEdwards_zero_eq_decodeLenient` connects its sign-0
case to the byte-level expression in upstream's `to_edwards_spec`.

`montgomeryToEdwards_X25519_basepoint` states that on an X25519 public key `X25519(k, 9)` the map
returns a point in the subgroup of order `L`, through `u_ne_neg_one_of_ne_zero`. Four checks pin
the function against published values: `u = 9` gives the base point of RFC 8032 (RFC 7748 §4.1,
`montgomeryToEdwards_nine`) and, with sign 1, its negative (`montgomeryToEdwards_nine_sign_one`);
`u = 0` gives `(0, -1)`, of order 2 (`montgomeryToEdwards_zero`), with either sign
(`montgomeryToEdwards_zero_sign_one`: dalek's lenient decoding accepts `x = 0` with sign 1).

This module uses only upstream's curve mathematics and `Protocols.PQXDH.X25519`; it does not
import the extracted code.
-/

namespace Protocols.PQXDH

/-- What curve25519-dalek's `MontgomeryPoint::to_edwards` computes, in upstream's curve
mathematics: reject `u = -1`; map `u` to `y = (u - 1)/(u + 1)` (RFC 7748 §4.1); set bit 255 of the
encoding of `y` to the low bit of `sign`; decode leniently, as dalek's `decompress` does (RFC 8032
§5.1.3 without its rejection of `x = 0` with sign bit 1). -/
noncomputable def montgomeryToEdwards (u : Vector UInt8 32) (sign : ℕ) :
    Option curve25519.edwards.Point :=
  let x := curve25519.decodeUCoordinate u
  if x = -1 then none
  else curve25519.decodeLenientNat (curve25519.encodeU ((x - 1) / (x + 1)) + 2 ^ 255 * (sign % 2))

section Facts

open curve25519

/-- With sign 0, the byte-level expression in upstream's `to_edwards_spec` equals
`montgomeryToEdwards u 0`. -/
theorem montgomeryToEdwards_zero_eq_decodeLenient (u : Vector UInt8 32) :
    (let x := curve25519.decodeUCoordinate u
     if x = -1 then none
     else curve25519.decodeLenient
       ((curve25519.encodeUCoordinate ((x - 1) / (x + 1))).set 31
         ((curve25519.encodeUCoordinate ((x - 1) / (x + 1)))[31] ^^^ (UInt8.ofNat 0 <<< 7)))) =
      montgomeryToEdwards u 0 := by
  dsimp only [montgomeryToEdwards]
  split_ifs with hx
  · rfl
  · have h0 : (UInt8.ofNat 0 <<< 7 : UInt8) = 0 := by decide
    have hset (v : Vector UInt8 32) : v.set 31 (v[31] ^^^ 0) = v := by
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_set]
      split_ifs with h
      · subst h; simp
      · rfl
    rw [h0, hset, curve25519.decodeLenient, curve25519.decodeLittleEndian_encodeUCoordinate]
    simp

/-- `u = -1` is not the u-coordinate of a nonzero point of the Montgomery curve: there the
inverse map would give `y = 0` (Lean's `a / 0 = 0`), whose image has `u = 1 ≠ -1`. Upstream's
`u` of the point at infinity is `0`; `hQ` is needed by `edwardsToMontgomery_symm_y`. -/
theorem u_ne_neg_one_of_ne_zero (Q : curve25519.montgomery.Point) (hQ : Q ≠ 0) : Q.u ≠ -1 := by
  intro hu
  have hy : (edwardsToMontgomery.symm Q).y = 0 := by
    rw [edwardsToMontgomery_symm_y Q hQ, hu, neg_add_cancel, div_zero]
  have h1 := u_edwardsToMontgomery (edwardsToMontgomery.symm Q)
  rw [AddEquiv.apply_symm_apply, hy, add_zero, sub_zero, div_one, hu] at h1
  exact NeZero.ne (2 : ZMod p) (by linear_combination -h1)

/-- The value of the encoding of `y` with the sign `s` in bit 255: its low 255 bits are `y.val`
and bit 255 is `s`. -/
private theorem decodeLenientNat_encodeU_eq_some_iff {y : ZMod p} {s : ℕ} {P : edwards.Point} :
    decodeLenientNat (encodeU y + 2 ^ 255 * s) = some P ↔
      P.y = y ∧ (P.x = 0 ∨ (P.x.IsNeg ↔ s = 1)) := by
  have hlt : encodeU y < 2 ^ 255 := (encodeU_lt y).trans p_lt_two_pow_255
  rw [decodeLenientNat_eq_some_iff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  simp only [encodeU, ZMod.natCast_zmod_val]

/-- Where `u` does not decode to `-1`, `montgomeryToEdwards u sign` is the point with
`y = (u - 1)/(u + 1)` whose `x` is `0` or has the sign of the low bit of `sign`. -/
private theorem montgomeryToEdwards_eq_some_iff {u : Vector UInt8 32} (sign : ℕ)
    (hu : decodeUCoordinate u ≠ -1) {P : edwards.Point} :
    montgomeryToEdwards u sign = some P ↔
      P.y = (decodeUCoordinate u - 1) / (decodeUCoordinate u + 1) ∧
        (P.x = 0 ∨ (P.x.IsNeg ↔ sign % 2 = 1)) := by
  simp only [montgomeryToEdwards, hu, ↓reduceIte]
  exact decodeLenientNat_encodeU_eq_some_iff

/-- The Edwards point that `to_edwards` returns, with sign 0, on the public key `X25519(k, 9)`
exists and is in the subgroup of order `L`. -/
theorem montgomeryToEdwards_X25519_basepoint (k : Vector UInt8 32) :
    ∃ P, montgomeryToEdwards (curve25519.X25519 k (curve25519.encodeUCoordinate 9)) 0 = some P ∧
      curve25519.L • P = 0 := by
  set Q := decodeScalar25519 k • montgomeryBasepoint with hQdef
  have hQ : Q ≠ 0 := by
    intro h
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [addOrderOf_montgomeryBasepoint] at hdvd
    exact L_not_dvd_clamp _ hdvd
  have hu := u_ne_neg_one_of_ne_zero Q hQ
  set E := edwardsToMontgomery.symm Q with hEdef
  have hE : L • E = 0 := (L_nsmul_eq_zero_iff E).mpr ⟨decodeScalar25519 k, by
    rw [hEdef, hQdef, map_nsmul, montgomeryBasepoint_def, AddEquiv.symm_apply_apply]⟩
  have hEy := edwardsToMontgomery_symm_y Q hQ
  rw [← hEdef] at hEy
  have hdec : decodeUCoordinate (X25519 k (encodeUCoordinate 9)) = Q.u := by
    rw [X25519_basepoint, decodeUCoordinate_encodeUCoordinate]
  have hdu : decodeUCoordinate (X25519 k (encodeUCoordinate 9)) ≠ -1 := hdec ▸ hu
  by_cases hs : E.x.IsNeg
  · refine ⟨-E, (montgomeryToEdwards_eq_some_iff 0 hdu).mpr ⟨?_, Or.inr ?_⟩, ?_⟩
    · rw [TwistedEdwardsModel.neg_y, hEy, hdec]
    · rw [TwistedEdwardsModel.neg_x]
      exact iff_of_false (ZMod.not_isNeg_neg_of_isNeg hs) (by norm_num)
    · rw [smul_neg, hE, neg_zero]
  · refine ⟨E, (montgomeryToEdwards_eq_some_iff 0 hdu).mpr ⟨?_, Or.inr ?_⟩, hE⟩
    · rw [hEy, hdec]
    · exact iff_of_false hs (by norm_num)

private theorem decodeUCoordinate_nine : decodeUCoordinate (encodeUCoordinate 9) = 9 :=
  decodeUCoordinate_encodeUCoordinate 9

private theorem nine_ne_neg_one : (9 : ZMod p) ≠ -1 := by
  intro h
  have h10 : (10 : ZMod p) = 2 * 5 := by norm_num
  exact mul_ne_zero (NeZero.ne (2 : ZMod p)) (NeZero.ne (5 : ZMod p))
    (by linear_combination h - h10)

private theorem nine_y : ((9 : ZMod p) - 1) / (9 + 1) = basepoint.y := by
  rw [basepoint_y, div_eq_div_iff _ (NeZero.ne (5 : ZMod p))]
  · ring
  · intro h
    exact nine_ne_neg_one (by linear_combination h)

/-- The base point has order `L > 2`, so it is not of order 2 and its `x` is not `0`. -/
private theorem basepoint_x_ne_zero : basepoint.x ≠ 0 := by
  intro h
  have h2 : 2 • montgomeryBasepoint = 0 := by
    rw [montgomeryBasepoint_def, ← map_nsmul,
      (TwistedEdwardsModel.two_nsmul_eq_zero_iff basepoint).mpr h, map_zero]
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [addOrderOf_montgomeryBasepoint] at hdvd
  have hL : ¬ L ≤ 2 := by
    rw [L_eq_numeral]
    norm_num
  exact hL (Nat.le_of_dvd two_pos hdvd)

/-- RFC 7748 §4.1: the u-coordinate `9` maps, with sign 0, to the Edwards base point
(`y = 4/5`, `x` not negative). -/
theorem montgomeryToEdwards_nine :
    montgomeryToEdwards (curve25519.encodeUCoordinate 9) 0 = some curve25519.basepoint := by
  have hu : decodeUCoordinate (encodeUCoordinate 9) ≠ -1 :=
    decodeUCoordinate_nine ▸ nine_ne_neg_one
  refine (montgomeryToEdwards_eq_some_iff 0 hu).mpr ⟨?_, Or.inr ?_⟩
  · rw [decodeUCoordinate_nine, nine_y]
  · exact iff_of_false not_isNeg_basepoint_x (by norm_num)

/-- With sign 1, the u-coordinate `9` maps to the negative of the base point: the sign bit selects
the negative root `x`. -/
theorem montgomeryToEdwards_nine_sign_one :
    montgomeryToEdwards (curve25519.encodeUCoordinate 9) 1 = some (-curve25519.basepoint) := by
  have hu : decodeUCoordinate (encodeUCoordinate 9) ≠ -1 :=
    decodeUCoordinate_nine ▸ nine_ne_neg_one
  refine (montgomeryToEdwards_eq_some_iff 1 hu).mpr ⟨?_, Or.inr ?_⟩
  · rw [TwistedEdwardsModel.neg_y, decodeUCoordinate_nine, nine_y]
  · rw [TwistedEdwardsModel.neg_x]
    exact iff_of_true (ZMod.isNeg_neg_of_not_isNeg basepoint_x_ne_zero not_isNeg_basepoint_x)
      (by norm_num)

/-- The point `(0, -1)` of edwards25519. -/
private theorem equation_zero_neg_one : edwards.Equation 0 (-1) := by
  rw [TwistedEdwardsModel.equation_iff_sq_eq_xSq, edwards_xSq]
  ring

/-- The u-coordinate `0` maps, with any sign, to `(0, -1)`. -/
private theorem montgomeryToEdwards_zero_eq (sign : ℕ) :
    montgomeryToEdwards (curve25519.encodeUCoordinate 0) sign =
      some ⟨0, -1, equation_zero_neg_one⟩ := by
  have h0 : decodeUCoordinate (encodeUCoordinate 0) = 0 := decodeUCoordinate_encodeUCoordinate 0
  have hu : decodeUCoordinate (encodeUCoordinate 0) ≠ -1 := by
    rw [h0]
    exact (neg_ne_zero.mpr one_ne_zero).symm
  refine (montgomeryToEdwards_eq_some_iff sign hu).mpr ⟨?_, Or.inl rfl⟩
  rw [h0]
  ring

/-- The u-coordinate `0` maps, with sign 0, to `(0, -1)`, a point of order 2 and so outside the
subgroup of odd order `L`. -/
theorem montgomeryToEdwards_zero :
    ∃ P, montgomeryToEdwards (curve25519.encodeUCoordinate 0) 0 = some P ∧ P.x = 0 ∧ P.y = -1 ∧
      curve25519.L • P ≠ 0 := by
  refine ⟨_, montgomeryToEdwards_zero_eq 0, rfl, rfl, ?_⟩
  set P : edwards.Point := ⟨0, -1, equation_zero_neg_one⟩
  have h2 : 2 • P = 0 := (TwistedEdwardsModel.two_nsmul_eq_zero_iff P).mpr rfl
  have hP : P ≠ 0 := by
    intro h
    have hy := congrArg TwistedEdwardsModel.Point.y h
    rw [TwistedEdwardsModel.zero_y] at hy
    exact NeZero.ne (2 : ZMod p) (by linear_combination -hy)
  rw [← Nat.div_add_mod L 2, L_mod_two, add_nsmul, mul_nsmul', smul_comm, h2, nsmul_zero,
    zero_add, one_nsmul]
  exact hP

/-- With `x = 0`, dalek's lenient decoding ignores the sign bit: the u-coordinate `0` maps to the
same point with sign 1 as with sign 0, where RFC 8032 §5.1.3 would reject sign 1. -/
theorem montgomeryToEdwards_zero_sign_one :
    montgomeryToEdwards (curve25519.encodeUCoordinate 0) 1 =
      montgomeryToEdwards (curve25519.encodeUCoordinate 0) 0 := by
  rw [montgomeryToEdwards_zero_eq, montgomeryToEdwards_zero_eq]

end Facts

end Protocols.PQXDH
