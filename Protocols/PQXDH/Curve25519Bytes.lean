/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Aeneas
import Curve25519.X25519

/-!
# 32-byte arrays as byte strings

The extracted code passes curve25519 keys and shared secrets as Aeneas arrays
`Array U8 32#usize`. The RFC 7748 functions of the fork's `Curve25519` library
(`curve25519.X25519` and its codecs) take byte strings `Vector UInt8 32`. `bytes32` and
`ofBytes32` convert between the two, byte `i` to byte `i` (`bytes32_get`, `ofBytes32_get`), and
each undoes the other (`bytes32_ofBytes32`, `ofBytes32_bytes32`). The contracts of
`Protocols/PQXDH/Contracts.lean` state with them what the calls into x25519-dalek and
curve25519-dalek compute. A byte string is read and written as a number with the fork's
little-endian codecs `decodeLittleEndian` and `encodeLittleEndian` (RFC 7748 §5);
`decodeLittleEndian_bytes32` gives the value of the bytes of an array as a sum.
-/

namespace Protocols.PQXDH

open Aeneas Aeneas.Std

/-- The 32 bytes of an array as a byte string, byte `i` to byte `i`. -/
def bytes32 (a : Array U8 32#usize) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofNat (a.val[i.val]'(by simp)).val

/-- The array of a byte string, byte `i` to byte `i`. -/
def ofBytes32 (v : Vector UInt8 32) : Array U8 32#usize :=
  Array.from (List.ofFn fun i : Fin 32 => (⟨BitVec.ofNat 8 (v[i]).toNat⟩ : U8)) (by simp)

/-- Byte `i` of `bytes32 a` is byte `i` of `a`. -/
theorem bytes32_get (a : Array U8 32#usize) (i : Fin 32) :
    ((bytes32 a)[i]).toNat = (a.val[i.val]'(by simp)).val := by
  have h := (a.val[i.val]'(by simp)).hBounds
  simp only [bytes32, Fin.getElem_fin, Vector.getElem_ofFn, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by simpa using h)

/-- Byte `i` of `ofBytes32 v` is byte `i` of `v`. -/
theorem ofBytes32_get (v : Vector UInt8 32) (i : Fin 32) :
    ((ofBytes32 v).val[i.val]'(by simp)).val = (v[i]).toNat := by
  simp only [ofBytes32, Array.from_val, List.getElem_ofFn, UScalar.val]
  exact Nat.mod_eq_of_lt (v[i]).toNat_lt

theorem bytes32_ofBytes32 (v : Vector UInt8 32) : bytes32 (ofBytes32 v) = v := by
  apply Vector.ext
  intro i hi
  have h := bytes32_get (ofBytes32 v) ⟨i, hi⟩
  rw [ofBytes32_get] at h
  simp only [Fin.getElem_fin] at h
  exact UInt8.toNat_inj.mp h

theorem ofBytes32_bytes32 (a : Array U8 32#usize) : ofBytes32 (bytes32 a) = a := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have h₁' : i < 32 := by simpa using h₁
  apply UScalar.val_eq_imp
  have h := ofBytes32_get (bytes32 a) ⟨i, h₁'⟩
  rw [bytes32_get] at h
  exact h

theorem ofBytes32_injective : Function.Injective ofBytes32 := fun v w h => by
  rw [← bytes32_ofBytes32 v, ← bytes32_ofBytes32 w, h]

/-- The array of the encoding of the coordinate `0` is the all-zero array. -/
theorem ofBytes32_encodeUCoordinate_zero :
    ofBytes32 (curve25519.encodeUCoordinate 0) = Array.repeat 32#usize 0#u8 := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have h₁' : i < 32 := by simpa using h₁
  apply UScalar.val_eq_imp
  have h := ofBytes32_get (curve25519.encodeUCoordinate 0) ⟨i, h₁'⟩
  rw [h]
  simp only [Array.repeat_val, List.getElem_replicate, curve25519.encodeUCoordinate,
    curve25519.encodeU_zero, curve25519.encodeLittleEndian, Fin.getElem_fin, Vector.getElem_ofFn,
    Nat.zero_div]
  rfl

/-- The little-endian value of a list of digits given by a function on `Fin n`. -/
private theorem ofDigits_ofFn {n : ℕ} (b : ℕ) (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin n, f i * b ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The little-endian value of the bytes of an array (RFC 7748 §5): byte `i` has weight
`256 ^ i`. -/
theorem decodeLittleEndian_bytes32 (k : Array U8 32#usize) :
    curve25519.decodeLittleEndian (bytes32 k) =
      ∑ i : Fin 32, (k.val[i.val]'(by simp)).val * 256 ^ i.val := by
  have hl : (bytes32 k).toList.map UInt8.toNat =
      List.ofFn fun i : Fin 32 => ((bytes32 k)[i]).toNat := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn]
    rfl
  rw [curve25519.decodeLittleEndian, hl, ofDigits_ofFn]
  simp only [bytes32_get]

end Protocols.PQXDH
