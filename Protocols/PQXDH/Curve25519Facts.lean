/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.X25519
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Curve25519 algebraic facts for the code-side PQXDH security bounds

This file states two closed mathematical properties of RFC 7748's `curve25519.X25519` over
32-byte scalars and encoded u-coordinates:

* `x25519_clamped_zero_iff`: whether `X25519 a u` equals the all-zero encoding depends only on `u`
  and not on the clamped scalar `a` (reflecting the fact that every clamped scalar is divisible by
  `8` and coprime to both prime subgroup orders `ℓ` of Curve25519 and `ℓ'` of its quadratic twist).
* `x25519_clamped_fibre_le_64`: for any fixed public key `X25519 b 9` and target 32-byte output
  `d`, at most 64 byte strings `a` satisfy `X25519 a (X25519 b 9) = d` (32 byte strings per
  clamped scalar, and at most two clamped scalars per u-coordinate in the prime-order subgroup).
-/

namespace Protocols.PQXDH

open curve25519

/-- Whether `X25519 a u` equals the all-zero encoding is independent of the scalar `a`: for every
`a`, `b`, and `u`, `X25519 a u = encodeUCoordinate 0` iff `X25519 b u = encodeUCoordinate 0`. -/
theorem x25519_clamped_zero_iff (a b u : Vector UInt8 32) :
    curve25519.X25519 a u = curve25519.encodeUCoordinate 0 ↔
      curve25519.X25519 b u = curve25519.encodeUCoordinate 0 := by
  sorry

/-- For every fixed `b` and target `d`, at most 64 32-byte scalars `a` map the derived public key
`X25519 b 9` to `d`. -/
theorem x25519_clamped_fibre_le_64 (b d : Vector UInt8 32) :
    (Finset.univ.filter fun a : Vector UInt8 32 =>
      curve25519.X25519 a
        (curve25519.X25519 b (curve25519.encodeUCoordinate 9)) = d).card ≤ 64 := by
  sorry

end Protocols.PQXDH
