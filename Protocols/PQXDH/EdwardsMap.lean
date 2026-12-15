/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Curve25519.Montgomery
import Curve25519.Edwards.Encoding
import Curve25519.ToEllipticCurve.TwistedEdwards.Lemmas
import Protocols.PQXDH.X25519

/-!
# The Montgomery-to-Edwards map of curve25519-dalek

libsignal's torsion check `PublicKey::is_torsion_free` (`rust/core/src/curve.rs:165-174`) turns
the 32 bytes of an X25519 public key into an Edwards point with curve25519-dalek's
`MontgomeryPoint::to_edwards` and asks whether that point is torsion-free. `montgomeryToEdwards`
states what `to_edwards` computes, in the mathematics of the fork's `Curve25519` library: the
birational map of RFC 7748 §4.1 from the u-coordinate to the y-coordinate, then the lenient point
decoding of curve25519-dalek's `CompressedEdwardsY::decompress`. The contract
`EdwardsTorsionContract` of `Protocols/PQXDH/Contracts.lean` relates `to_edwards` to this function.

This module uses only the fork's mathematics and `Protocols.PQXDH.X25519`; it does not import the
extracted code.
-/

namespace Protocols.PQXDH

/-- What curve25519-dalek's `MontgomeryPoint::to_edwards` computes, in the fork's mathematics:
reject `u = -1`; map `u` to `y = (u - 1)/(u + 1)` (RFC 7748 §4.1); set bit 255 of the encoding
of `y` to the low bit of `sign`; decode leniently, as dalek's `decompress` does (RFC 8032 §5.1.3
without its rejection of `x = 0` with sign bit 1). -/
noncomputable def montgomeryToEdwards (u : Vector UInt8 32) (sign : ℕ) :
    Option curve25519.edwards.Point :=
  let x := curve25519.decodeUCoordinate u
  if x = -1 then none
  else curve25519.decodeLenientNat (curve25519.encodeU ((x - 1) / (x + 1)) + 2 ^ 255 * (sign % 2))

end Protocols.PQXDH
