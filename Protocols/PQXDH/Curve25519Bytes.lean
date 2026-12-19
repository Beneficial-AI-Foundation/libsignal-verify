/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Aeneas
import Proofs.Curve25519.X25519
import Proofs.ToAeneas.Array

/-!
# Additional array-to-byte-string lemmas

Upstream `dalek-cryptography/curve25519-dalek` (`Proofs.ToAeneas.Array`) provides the conversion
between Aeneas byte arrays `Array U8 n` and byte strings `Vector UInt8 n.val` (`Array.toVector`,
`Array.ofVector`, `Array.toVector_ofVector`, `Array.ofVector_toVector`, `Array.toVector_injective`,
`Array.toNat_getElem_toVector`), and `Proofs.Helpers.ByteValues` provides
`Array.decodeLittleEndian_toVector`.

This module keeps only the two helpers that upstream lacks:
* `ofVector_injective`: `Array.ofVector` is injective.
* `ofVector_encodeUCoordinate_zero`: `Array.ofVector (encodeUCoordinate 0)` is the 32-byte
  all-zero array.

`x25519_conversion_eq` shows that the index-by-index conversions `bytes32` and `ofBytes32`,
written out locally, equal `Array.toVector` and `Array.ofVector`, so the X25519 results of the two
contracts on x25519-dalek mean the same with either pair of conversions.
-/

namespace Protocols.PQXDH

open Aeneas Aeneas.Std

/-- `Array.ofVector` is injective: distinct byte strings produce distinct Aeneas arrays. -/
theorem ofVector_injective {n : Usize} :
    Function.Injective (Array.ofVector : Vector UInt8 n.val → Array U8 n) := fun v w h => by
  rw [← Array.toVector_ofVector v, ← Array.toVector_ofVector w, h]

/-- The array of the encoding of the coordinate `0` is the all-zero array. -/
theorem ofVector_encodeUCoordinate_zero :
    Array.ofVector (n := 32#usize) (curve25519.encodeUCoordinate 0) =
      Array.repeat 32#usize 0#u8 := by
  apply Array.toVector_injective
  rw [Array.toVector_ofVector]
  apply Vector.ext
  intro i hi
  apply UInt8.toNat_inj.mp
  rw [Array.toNat_getElem_toVector (Array.repeat 32#usize 0#u8) i hi]
  have hi' : i < (Array.repeat 32#usize 0#u8).val.length := by simpa using hi
  rw [Array.getElem!_Nat_eq, getElem!_pos _ i hi']
  simp only [Array.repeat_val, List.getElem_replicate, curve25519.encodeUCoordinate,
    curve25519.encodeU_zero, curve25519.encodeLittleEndian, Vector.getElem_ofFn, Nat.zero_div]
  rfl

/-- The byte conversions written index by index agree with upstream's `Array.toVector` and
`Array.ofVector`. `bytes32` reads byte `i` of an array as byte `i` of a byte string through
`UInt8.ofNat`, and `ofBytes32` writes byte `i` back through `BitVec.ofNat 8`. Each equals the
upstream map on every input, so the two X25519 results stated with them, on the base point
`u = 9` (`X25519SecretContract`) and on arbitrary peer bytes (`X25519AgreementContract`), are the
results stated with `Array.toVector` and `Array.ofVector`. In particular, neither direction
reverses or permutes the bytes. -/
theorem x25519_conversion_eq :
    let bytes32 := fun (a : Array U8 32#usize) =>
      Vector.ofFn fun i : Fin 32 => UInt8.ofNat (a.val[i.val]'(by simp)).val
    let ofBytes32 := fun (v : Vector UInt8 32) =>
      (Array.from (List.ofFn fun i : Fin 32 =>
        (⟨BitVec.ofNat 8 (v[i]).toNat⟩ : U8)) (by simp) : Array U8 32#usize)
    (∀ a, bytes32 a = a.toVector) ∧
    (∀ v, ofBytes32 v = Array.ofVector (n := 32#usize) v) ∧
    (∀ x, ofBytes32 (curve25519.X25519 (bytes32 x) (curve25519.encodeUCoordinate 9)) =
      Array.ofVector (n := 32#usize)
        (curve25519.X25519 x.toVector (curve25519.encodeUCoordinate 9))) ∧
    (∀ x b, ofBytes32 (curve25519.X25519 (bytes32 x) (bytes32 b)) =
      Array.ofVector (n := 32#usize) (curve25519.X25519 x.toVector b.toVector)) := by
  intro bytes32 ofBytes32
  have h1 : ∀ a, bytes32 a = a.toVector := by
    intro a
    apply Vector.ext
    intro i hi
    apply UInt8.toNat_inj.mp
    rw [Array.toNat_getElem_toVector a i hi]
    have hi' : i < a.val.length := by simpa using hi
    have h := (a.val[i]'hi').hBounds
    simp only [bytes32, Vector.getElem_ofFn, UInt8.toNat_ofNat']
    rw [Array.getElem!_Nat_eq, getElem!_pos a.val i hi']
    exact Nat.mod_eq_of_lt (by simpa using h)
  have h2 : ∀ v, ofBytes32 v = Array.ofVector (n := 32#usize) v := by
    intro v
    apply Array.toVector_injective
    rw [Array.toVector_ofVector]
    apply Vector.ext
    intro i hi
    apply UInt8.toNat_inj.mp
    rw [Array.toNat_getElem_toVector _ i hi]
    have hi' : i < (ofBytes32 v).val.length := by simpa using hi
    rw [Array.getElem!_Nat_eq, getElem!_pos _ i hi']
    simp only [ofBytes32, Array.from_val, List.getElem_ofFn, UScalar.val]
    exact Nat.mod_eq_of_lt (v[i]).toNat_lt
  refine ⟨h1, h2, fun x => ?_, fun x b => ?_⟩
  · rw [h1, h2]
  · rw [h1, h1, h2]

end Protocols.PQXDH
