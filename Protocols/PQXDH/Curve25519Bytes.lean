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

end Protocols.PQXDH
