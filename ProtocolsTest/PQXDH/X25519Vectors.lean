/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Proofs.Curve25519.TestVectors.X25519
import Protocols.PQXDH.Agreement
import Protocols.PQXDH.Torsion

/-!
# RFC 7748 test vectors on the extracted curve25519 code

The RFC 7748 test vectors of X25519 (§5.2, §6.1), checked on the arrays that the extracted code
passes. Each vector is written twice: as an Aeneas array and as a byte string in the RFC's byte
order. The scalars, u-coordinates, keys and shared secret are transcribed from the RFC's hexadecimal
strings. `nine` is the base point as §6.1 describes it in words (the byte 9, then 31 zero bytes);
§5.2 prints the same string as the start of its iterated test. The RFC gives each clamped scalar
only as a decimal integer, the input scalar "as a number (base 10)" of §5.2 (the value of
`decodeScalar25519`, which clamps). So `clamped₁` and `clamped₂` are derived: they are the 32
little-endian bytes of these two integers, which are transcribed, and `clamp_vector₁` and
`clamp_vector₂` check this encoding.

* `toVector_literals`: `Array.toVector` reads each array as its byte string (byte order).
* `clamp_vector₁`, `clamp_vector₂`: the RFC 7748 §5.2 clamped scalars; `clamp_integer_vectors`:
  what upstream `curve25519-dalek`'s `clamp_integer` returns on them, with no contract premise.
* `X25519_vectors`: upstream's kernel checks of `X25519` (`curve25519.Proofs.X25519_vector₁` and
  the others) carried to the arrays.
* `alice_rfc7748`: under the two x25519-dalek contracts (and upstream's `clamp_integer_spec`),
  `public_key` returns Alice's public key and `calculate_agreement` with Bob's public key returns
  the shared secret.
* `calculate_agreement_zero`: under the same contracts, agreement of every private key with the
  all-zero public key returns `InvalidKeyAgreement`.
* `is_torsion_free_vectors`: with no contract premise (from upstream's `to_edwards_spec` and
  `is_torsion_free_spec`), the torsion check accepts the key `9` and rejects the all-zero key.

The iterated test of RFC 7748 §5.2 after 1,000 and 1,000,000 iterations is not run. Each iteration
is a 255-step ladder; the kernel evaluates one (`decide +kernel`), but 1,000 are too slow for kernel
evaluation, and this library admits no evaluation outside the kernel.
-/

open Aeneas Aeneas.Std Result

namespace Protocols.PQXDH.X25519Vectors

open Protocols.PQXDH

/-! ## The vectors

Each array `x` is followed by `xBytes`, the same 32 bytes as a byte string. -/

/-- RFC 7748 §5.2, first vector: the input scalar `a546e36b…`. -/
def scalar₁ : Array U8 32#usize := Array.make 32#usize
  [0xa5#u8, 0x46#u8, 0xe3#u8, 0x6b#u8, 0xf0#u8, 0x52#u8, 0x7c#u8, 0x9d#u8,
    0x3b#u8, 0x16#u8, 0x15#u8, 0x4b#u8, 0x82#u8, 0x46#u8, 0x5e#u8, 0xdd#u8,
    0x62#u8, 0x14#u8, 0x4c#u8, 0x0a#u8, 0xc1#u8, 0xfc#u8, 0x5a#u8, 0x18#u8,
    0x50#u8, 0x6a#u8, 0x22#u8, 0x44#u8, 0xba#u8, 0x44#u8, 0x9a#u8, 0xc4#u8]
def scalar₁Bytes : Vector UInt8 32 :=
  #v[0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d, 0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
    0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18, 0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4]

/-- RFC 7748 §5.2, first vector: the input u-coordinate `e6db6867…`. -/
def u₁ : Array U8 32#usize := Array.make 32#usize
  [0xe6#u8, 0xdb#u8, 0x68#u8, 0x67#u8, 0x58#u8, 0x30#u8, 0x30#u8, 0xdb#u8,
    0x35#u8, 0x94#u8, 0xc1#u8, 0xa4#u8, 0x24#u8, 0xb1#u8, 0x5f#u8, 0x7c#u8,
    0x72#u8, 0x66#u8, 0x24#u8, 0xec#u8, 0x26#u8, 0xb3#u8, 0x35#u8, 0x3b#u8,
    0x10#u8, 0xa9#u8, 0x03#u8, 0xa6#u8, 0xd0#u8, 0xab#u8, 0x1c#u8, 0x4c#u8]
def u₁Bytes : Vector UInt8 32 :=
  #v[0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb, 0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
    0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b, 0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c]

/-- RFC 7748 §5.2, first vector: the output u-coordinate `c3da5537…`. -/
def out₁ : Array U8 32#usize := Array.make 32#usize
  [0xc3#u8, 0xda#u8, 0x55#u8, 0x37#u8, 0x9d#u8, 0xe9#u8, 0xc6#u8, 0x90#u8,
    0x8e#u8, 0x94#u8, 0xea#u8, 0x4d#u8, 0xf2#u8, 0x8d#u8, 0x08#u8, 0x4f#u8,
    0x32#u8, 0xec#u8, 0xcf#u8, 0x03#u8, 0x49#u8, 0x1c#u8, 0x71#u8, 0xf7#u8,
    0x54#u8, 0xb4#u8, 0x07#u8, 0x55#u8, 0x77#u8, 0xa2#u8, 0x85#u8, 0x52#u8]
def out₁Bytes : Vector UInt8 32 :=
  #v[0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90, 0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7, 0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52]

/-- The first scalar `a546e36b…` clamped: byte 0 `a5 → a0`, byte 31 `c4 → 44`. -/
def clamped₁ : Array U8 32#usize := Array.make 32#usize
  [0xa0#u8, 0x46#u8, 0xe3#u8, 0x6b#u8, 0xf0#u8, 0x52#u8, 0x7c#u8, 0x9d#u8,
    0x3b#u8, 0x16#u8, 0x15#u8, 0x4b#u8, 0x82#u8, 0x46#u8, 0x5e#u8, 0xdd#u8,
    0x62#u8, 0x14#u8, 0x4c#u8, 0x0a#u8, 0xc1#u8, 0xfc#u8, 0x5a#u8, 0x18#u8,
    0x50#u8, 0x6a#u8, 0x22#u8, 0x44#u8, 0xba#u8, 0x44#u8, 0x9a#u8, 0x44#u8]
def clamped₁Bytes : Vector UInt8 32 :=
  #v[0xa0, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d, 0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
    0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18, 0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0x44]

/-- RFC 7748 §5.2, second vector: the input scalar `4b66e9d4…`. -/
def scalar₂ : Array U8 32#usize := Array.make 32#usize
  [0x4b#u8, 0x66#u8, 0xe9#u8, 0xd4#u8, 0xd1#u8, 0xb4#u8, 0x67#u8, 0x3c#u8,
    0x5a#u8, 0xd2#u8, 0x26#u8, 0x91#u8, 0x95#u8, 0x7d#u8, 0x6a#u8, 0xf5#u8,
    0xc1#u8, 0x1b#u8, 0x64#u8, 0x21#u8, 0xe0#u8, 0xea#u8, 0x01#u8, 0xd4#u8,
    0x2c#u8, 0xa4#u8, 0x16#u8, 0x9e#u8, 0x79#u8, 0x18#u8, 0xba#u8, 0x0d#u8]
def scalar₂Bytes : Vector UInt8 32 :=
  #v[0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c, 0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a, 0xf5,
    0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4, 0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x0d]

/-- RFC 7748 §5.2, second vector: the input u-coordinate `e5210f12…`. -/
def u₂ : Array U8 32#usize := Array.make 32#usize
  [0xe5#u8, 0x21#u8, 0x0f#u8, 0x12#u8, 0x78#u8, 0x68#u8, 0x11#u8, 0xd3#u8,
    0xf4#u8, 0xb7#u8, 0x95#u8, 0x9d#u8, 0x05#u8, 0x38#u8, 0xae#u8, 0x2c#u8,
    0x31#u8, 0xdb#u8, 0xe7#u8, 0x10#u8, 0x6f#u8, 0xc0#u8, 0x3c#u8, 0x3e#u8,
    0xfc#u8, 0x4c#u8, 0xd5#u8, 0x49#u8, 0xc7#u8, 0x15#u8, 0xa4#u8, 0x93#u8]
def u₂Bytes : Vector UInt8 32 :=
  #v[0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3, 0xf4, 0xb7, 0x95, 0x9d, 0x05, 0x38, 0xae, 0x2c,
    0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e, 0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15, 0xa4, 0x93]

/-- RFC 7748 §5.2, second vector: the output u-coordinate `95cbde94…`. -/
def out₂ : Array U8 32#usize := Array.make 32#usize
  [0x95#u8, 0xcb#u8, 0xde#u8, 0x94#u8, 0x76#u8, 0xe8#u8, 0x90#u8, 0x7d#u8,
    0x7a#u8, 0xad#u8, 0xe4#u8, 0x5c#u8, 0xb4#u8, 0xb8#u8, 0x73#u8, 0xf8#u8,
    0x8b#u8, 0x59#u8, 0x5a#u8, 0x68#u8, 0x79#u8, 0x9f#u8, 0xa1#u8, 0x52#u8,
    0xe6#u8, 0xf8#u8, 0xf7#u8, 0x64#u8, 0x7a#u8, 0xac#u8, 0x79#u8, 0x57#u8]
def out₂Bytes : Vector UInt8 32 :=
  #v[0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d, 0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73, 0xf8,
    0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52, 0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57]

/-- The second scalar `4b66e9d4…` clamped: byte 0 `4b → 48`, byte 31 `0d → 4d`. -/
def clamped₂ : Array U8 32#usize := Array.make 32#usize
  [0x48#u8, 0x66#u8, 0xe9#u8, 0xd4#u8, 0xd1#u8, 0xb4#u8, 0x67#u8, 0x3c#u8,
    0x5a#u8, 0xd2#u8, 0x26#u8, 0x91#u8, 0x95#u8, 0x7d#u8, 0x6a#u8, 0xf5#u8,
    0xc1#u8, 0x1b#u8, 0x64#u8, 0x21#u8, 0xe0#u8, 0xea#u8, 0x01#u8, 0xd4#u8,
    0x2c#u8, 0xa4#u8, 0x16#u8, 0x9e#u8, 0x79#u8, 0x18#u8, 0xba#u8, 0x4d#u8]
def clamped₂Bytes : Vector UInt8 32 :=
  #v[0x48, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c, 0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a, 0xf5,
    0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4, 0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x4d]

/-- RFC 7748 §6.1: Alice's private key `a`, `77076d0a…`. -/
def alicePrivate : Array U8 32#usize := Array.make 32#usize
  [0x77#u8, 0x07#u8, 0x6d#u8, 0x0a#u8, 0x73#u8, 0x18#u8, 0xa5#u8, 0x7d#u8,
    0x3c#u8, 0x16#u8, 0xc1#u8, 0x72#u8, 0x51#u8, 0xb2#u8, 0x66#u8, 0x45#u8,
    0xdf#u8, 0x4c#u8, 0x2f#u8, 0x87#u8, 0xeb#u8, 0xc0#u8, 0x99#u8, 0x2a#u8,
    0xb1#u8, 0x77#u8, 0xfb#u8, 0xa5#u8, 0x1d#u8, 0xb9#u8, 0x2c#u8, 0x2a#u8]
def alicePrivateBytes : Vector UInt8 32 :=
  #v[0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66, 0x45,
    0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9, 0x2c, 0x2a]

/-- RFC 7748 §6.1: Alice's public key `X25519(a, 9)`, `8520f009…`. -/
def alicePublic : Array U8 32#usize := Array.make 32#usize
  [0x85#u8, 0x20#u8, 0xf0#u8, 0x09#u8, 0x89#u8, 0x30#u8, 0xa7#u8, 0x54#u8,
    0x74#u8, 0x8b#u8, 0x7d#u8, 0xdc#u8, 0xb4#u8, 0x3e#u8, 0xf7#u8, 0x5a#u8,
    0x0d#u8, 0xbf#u8, 0x3a#u8, 0x0d#u8, 0x26#u8, 0x38#u8, 0x1a#u8, 0xf4#u8,
    0xeb#u8, 0xa4#u8, 0xa9#u8, 0x8e#u8, 0xaa#u8, 0x9b#u8, 0x4e#u8, 0x6a#u8]
def alicePublicBytes : Vector UInt8 32 :=
  #v[0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54, 0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7, 0x5a,
    0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4, 0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b, 0x4e, 0x6a]

/-- RFC 7748 §6.1: Bob's private key `b`, `5dab087e…`. -/
def bobPrivate : Array U8 32#usize := Array.make 32#usize
  [0x5d#u8, 0xab#u8, 0x08#u8, 0x7e#u8, 0x62#u8, 0x4a#u8, 0x8a#u8, 0x4b#u8,
    0x79#u8, 0xe1#u8, 0x7f#u8, 0x8b#u8, 0x83#u8, 0x80#u8, 0x0e#u8, 0xe6#u8,
    0x6f#u8, 0x3b#u8, 0xb1#u8, 0x29#u8, 0x26#u8, 0x18#u8, 0xb6#u8, 0xfd#u8,
    0x1c#u8, 0x2f#u8, 0x8b#u8, 0x27#u8, 0xff#u8, 0x88#u8, 0xe0#u8, 0xeb#u8]
def bobPrivateBytes : Vector UInt8 32 :=
  #v[0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e, 0xe6,
    0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd, 0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88, 0xe0, 0xeb]

/-- RFC 7748 §6.1: Bob's public key `X25519(b, 9)`, `de9edb7d…`. -/
def bobPublic : Array U8 32#usize := Array.make 32#usize
  [0xde#u8, 0x9e#u8, 0xdb#u8, 0x7d#u8, 0x7b#u8, 0x7d#u8, 0xc1#u8, 0xb4#u8,
    0xd3#u8, 0x5b#u8, 0x61#u8, 0xc2#u8, 0xec#u8, 0xe4#u8, 0x35#u8, 0x37#u8,
    0x3f#u8, 0x83#u8, 0x43#u8, 0xc8#u8, 0x5b#u8, 0x78#u8, 0x67#u8, 0x4d#u8,
    0xad#u8, 0xfc#u8, 0x7e#u8, 0x14#u8, 0x6f#u8, 0x88#u8, 0x2b#u8, 0x4f#u8]
def bobPublicBytes : Vector UInt8 32 :=
  #v[0xde, 0x9e, 0xdb, 0x7d, 0x7b, 0x7d, 0xc1, 0xb4, 0xd3, 0x5b, 0x61, 0xc2, 0xec, 0xe4, 0x35, 0x37,
    0x3f, 0x83, 0x43, 0xc8, 0x5b, 0x78, 0x67, 0x4d, 0xad, 0xfc, 0x7e, 0x14, 0x6f, 0x88, 0x2b, 0x4f]

/-- RFC 7748 §6.1: the shared secret `K`, `4a5d9d5b…`. -/
def shared : Array U8 32#usize := Array.make 32#usize
  [0x4a#u8, 0x5d#u8, 0x9d#u8, 0x5b#u8, 0xa4#u8, 0xce#u8, 0x2d#u8, 0xe1#u8,
    0x72#u8, 0x8e#u8, 0x3b#u8, 0xf4#u8, 0x80#u8, 0x35#u8, 0x0f#u8, 0x25#u8,
    0xe0#u8, 0x7e#u8, 0x21#u8, 0xc9#u8, 0x47#u8, 0xd1#u8, 0x9e#u8, 0x33#u8,
    0x76#u8, 0xf0#u8, 0x9b#u8, 0x3c#u8, 0x1e#u8, 0x16#u8, 0x17#u8, 0x42#u8]
def sharedBytes : Vector UInt8 32 :=
  #v[0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
    0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42]

/-- The u-coordinate `9` of the base point: the byte `9`, then 31 zero bytes (RFC 7748 §6.1). -/
def nine : Array U8 32#usize := Array.make 32#usize
  [0x09#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8]
def nineBytes : Vector UInt8 32 :=
  #v[0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]


/-! ## Byte order -/

/-- `Array.toVector` of an array literal is `v` when the bytes agree, index by index. -/
private theorem toVector_make {l : List U8} {hl : l.length = (32#usize).val} {v : Vector UInt8 32}
    (h : ∀ i : Fin 32, (l[i.val]'(by simp [hl])).val = (v[i]).toNat) :
    (Array.make 32#usize l hl).toVector = v := by
  apply Vector.ext
  intro i hi
  rw [← UInt8.toNat_inj]
  have hg := Array.toNat_getElem_toVector (Array.make 32#usize l hl) i hi
  have hi' : i < l.length := hl.symm ▸ hi
  have hget : (Array.make 32#usize l hl)[i]! = l[i]'hi' := by
    rw [Array.getElem!_Nat_eq, Array.make_val, getElem!_pos l i hi']
  rw [hget] at hg
  simpa using hg.trans (h ⟨i, hi⟩)

private theorem ofVector_eq_of_toVector {a : Array U8 32#usize} {v : Vector UInt8 32}
    (h : a.toVector = v) : Array.ofVector (n := 32#usize) v = a := by
  rw [← h, Array.ofVector_toVector]

/-- Each array above reads, through `Array.toVector`, as the byte string that follows it, in the
RFC's byte order. -/
theorem toVector_literals :
    scalar₁.toVector = scalar₁Bytes ∧ u₁.toVector = u₁Bytes ∧ out₁.toVector = out₁Bytes ∧
      clamped₁.toVector = clamped₁Bytes ∧ scalar₂.toVector = scalar₂Bytes ∧
      u₂.toVector = u₂Bytes ∧ out₂.toVector = out₂Bytes ∧ clamped₂.toVector = clamped₂Bytes ∧
      alicePrivate.toVector = alicePrivateBytes ∧ alicePublic.toVector = alicePublicBytes ∧
      bobPrivate.toVector = bobPrivateBytes ∧ bobPublic.toVector = bobPublicBytes ∧
      shared.toVector = sharedBytes ∧ nine.toVector = nineBytes := by
  and_intros <;> exact toVector_make fun i => by fin_cases i <;> decide

/--
info: 'Protocols.PQXDH.X25519Vectors.toVector_literals' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toVector_literals

/-! ## Clamping (RFC 7748 §5)

Steps: (a) the array is the RFC's byte string; (b) `decodeScalar25519` of it is the integer the RFC
prints; (c) the 32 little-endian bytes of that integer are the clamped string; (d) its array is the
clamped array. Hence the right side of `ClampIntegerContract` on the scalar is the clamped array. -/

private theorem clamp_steps {K C : Array U8 32#usize} {k c : Vector UInt8 32} {N : ℕ}
    (ha : K.toVector = k) (hb : curve25519.decodeScalar25519 k = N)
    (hc : curve25519.encodeLittleEndian 32 N = c) (hd : Array.ofVector (n := 32#usize) c = C) :
    K.toVector = k ∧ curve25519.decodeScalar25519 k = N ∧ curve25519.encodeLittleEndian 32 N = c ∧
      Array.ofVector (n := 32#usize) c = C ∧
      Array.ofVector (n := 32#usize) (curve25519.encodeLittleEndian 32
        (curve25519.decodeScalar25519 K.toVector)) = C :=
  ⟨ha, hb, hc, hd, by rw [ha, hb, hc, hd]⟩

/-- RFC 7748 §5.2, clamping of the first scalar in four steps, with no premise. -/
theorem clamp_vector₁ :
    scalar₁.toVector = scalar₁Bytes ∧
      curve25519.decodeScalar25519 scalar₁Bytes =
        31029842492115040904895560451863089656472772604678260265531221036453811406496 ∧
      curve25519.encodeLittleEndian 32
          31029842492115040904895560451863089656472772604678260265531221036453811406496 =
        clamped₁Bytes ∧
      Array.ofVector (n := 32#usize) clamped₁Bytes = clamped₁ ∧
      Array.ofVector (n := 32#usize) (curve25519.encodeLittleEndian 32
        (curve25519.decodeScalar25519 scalar₁.toVector)) = clamped₁ := by
  obtain ⟨hs, -, -, hc, -, -, -, -, -, -, -, -, -, -⟩ := toVector_literals
  exact clamp_steps hs (by decide +kernel) (by decide +kernel) (ofVector_eq_of_toVector hc)

/--
info: 'Protocols.PQXDH.X25519Vectors.clamp_vector₁' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clamp_vector₁

/-- RFC 7748 §5.2, clamping of the second scalar in four steps, with no premise. -/
theorem clamp_vector₂ :
    scalar₂.toVector = scalar₂Bytes ∧
      curve25519.decodeScalar25519 scalar₂Bytes =
        35156891815674817266734212754503633747128614016119564763269015315466259359304 ∧
      curve25519.encodeLittleEndian 32
          35156891815674817266734212754503633747128614016119564763269015315466259359304 =
        clamped₂Bytes ∧
      Array.ofVector (n := 32#usize) clamped₂Bytes = clamped₂ ∧
      Array.ofVector (n := 32#usize) (curve25519.encodeLittleEndian 32
        (curve25519.decodeScalar25519 scalar₂.toVector)) = clamped₂ := by
  obtain ⟨-, -, -, -, hs, -, -, hc, -, -, -, -, -, -⟩ := toVector_literals
  exact clamp_steps hs (by decide +kernel) (by decide +kernel) (ofVector_eq_of_toVector hc)

/--
info: 'Protocols.PQXDH.X25519Vectors.clamp_vector₂' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clamp_vector₂


/-- Upstream `curve25519-dalek`'s `clamp_integer` returns the clamped RFC 7748 §5.2 scalars, with
no contract premise. -/
theorem clamp_integer_vectors :
    curve25519_dalek.scalar.clamp_integer scalar₁ = .ok clamped₁ ∧
      curve25519_dalek.scalar.clamp_integer scalar₂ = .ok clamped₂ :=
  ⟨(clampIntegerContract scalar₁).trans (congrArg _ clamp_vector₁.2.2.2.2),
    (clampIntegerContract scalar₂).trans (congrArg _ clamp_vector₂.2.2.2.2)⟩

/--
info: 'Protocols.PQXDH.X25519Vectors.clamp_integer_vectors' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clamp_integer_vectors

/-! ## X25519 on the arrays (RFC 7748 §5.2, §6.1) -/

/-- Upstream's checks of `X25519` on the RFC 7748 vectors, carried to the arrays: both §5.2
vectors, Alice's and Bob's public keys and the shared secret `K` of §6.1. -/
theorem X25519_vectors :
    Array.ofVector (n := 32#usize) (curve25519.X25519 scalar₁.toVector u₁.toVector) = out₁ ∧
      Array.ofVector (n := 32#usize) (curve25519.X25519 scalar₂.toVector u₂.toVector) = out₂ ∧
      Array.ofVector (n := 32#usize) (curve25519.X25519 alicePrivate.toVector nine.toVector) =
        alicePublic ∧
      Array.ofVector (n := 32#usize) (curve25519.X25519 bobPrivate.toVector nine.toVector) =
        bobPublic ∧
      Array.ofVector (n := 32#usize) (curve25519.X25519 alicePrivate.toVector bobPublic.toVector) =
        shared := by
  obtain ⟨hs₁, hu₁, ho₁, -, hs₂, hu₂, ho₂, -, hap, haP, hbp, hbP, hK, h9⟩ :=
    toVector_literals
  simp only [hs₁, hu₁, hs₂, hu₂, hap, hbp, h9, hbP]
  exact ⟨(congrArg (Array.ofVector (n := 32#usize)) curve25519.Proofs.X25519_vector₁).trans
      (ofVector_eq_of_toVector ho₁),
    (congrArg (Array.ofVector (n := 32#usize)) curve25519.Proofs.X25519_vector₂).trans
      (ofVector_eq_of_toVector ho₂),
    (congrArg (Array.ofVector (n := 32#usize)) curve25519.Proofs.X25519_alice_public).trans
      (ofVector_eq_of_toVector haP),
    (congrArg (Array.ofVector (n := 32#usize)) curve25519.Proofs.X25519_bob_public).trans
      (ofVector_eq_of_toVector hbP),
    (congrArg (Array.ofVector (n := 32#usize)) curve25519.Proofs.X25519_shared_secret).trans
      (ofVector_eq_of_toVector hK)⟩

/--
info: 'Protocols.PQXDH.X25519Vectors.X25519_vectors' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms X25519_vectors

/-! ## The extracted code on the vectors -/

private theorem encodeUCoordinate_nine : curve25519.encodeUCoordinate 9 = nine.toVector := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h9⟩ :=
    toVector_literals
  rw [h9, curve25519.encodeUCoordinate, curve25519.encodeU_nine]
  decide +kernel

private theorem toVector_zero :
    (Array.repeat 32#usize 0#u8).toVector = curve25519.encodeUCoordinate 0 := by
  rw [← ofVector_encodeUCoordinate_zero, Array.toVector_ofVector]

/-- Clamping the scalar first does not change `X25519`: `decodeScalar25519` of a clamped string is
the clamped value itself. -/
private theorem X25519_clamped (k u : Vector UInt8 32) :
    curve25519.X25519 (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 k)) u =
      curve25519.X25519 k u := by
  have hfix : curve25519.decodeScalar25519
      (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 k)) =
      curve25519.decodeScalar25519 k := by
    simp only [curve25519.decodeScalar25519]
    rw [curve25519.decodeLittleEndian_encodeLittleEndian,
      Nat.mod_eq_of_lt ((curve25519.clamp_lt _).trans (by norm_num)), clamp_clamp]
  rw [curve25519.X25519, curve25519.X25519, hfix]

/-- Under `X25519SecretContract` and `X25519AgreementContract`, `calculate_agreement` of a private
key whose bytes `clamp_integer` maps to `c` and a public key with bytes `a` returns
`InvalidKeyAgreement` when `X25519(c, a)` is zero and those bytes otherwise. -/
private theorem calculate_agreement_djb (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) {b c : Array U8 32#usize}
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) (a : Array U8 32#usize) :
    libsignal_core.curve.PrivateKey.calculate_agreement { key := .DjbPrivateKey b }
        { key := .DjbPublicKey a } =
      .ok (if Array.ofVector (n := 32#usize) (curve25519.X25519 c.toVector a.toVector) =
          Array.repeat 32#usize 0#u8
        then .Err .InvalidKeyAgreement
        else .Ok (Array.ofVector (n := 32#usize)
          (curve25519.X25519 c.toVector a.toVector)).to_slice) := by
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, hpk, hpkb⟩ := hXA.1 a
  obtain ⟨ss, hss, hssb⟩ := hXA.2 sec pk c a hbytes hpkb
  have hslice (v w : Array U8 32#usize) : v.to_slice = w.to_slice ↔ v = w := by
    rw [Slice.eq_iff, Array.val_to_slice, Array.val_to_slice, Array.eq_iff]
  have hfrom (ch : subtle.Choice) (hch : ch.IsValid) :
      Bool.Insts.CoreConvertFromChoice.from ch = ok (ch != 0#u8) := by
    obtain ⟨r, hr, hreq⟩ := exists_ok_of_spec (Bool.Insts.CoreConvertFromChoice.from_spec ch hch)
    exact hr.trans (congrArg ok hreq)
  simp only [libsignal_core.curve.PrivateKey.calculate_agreement,
    libsignal_core.curve.curve25519.PrivateKey.Insts.CoreConvertFromArrayU832.from,
    libsignal_core.curve.curve25519.PrivateKey.calculate_agreement, hc, hsec, hpk, hss, hssb,
    bind_ok, lift]
  rw [Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice _ _ (by simp)]
  by_cases hz : Array.ofVector (n := 32#usize) (curve25519.X25519 c.toVector a.toVector) =
      Array.repeat 32#usize 0#u8
  · simp [hz, hfrom 1#u8 (Or.inr rfl)]
  · simp [hz, hslice, hfrom 0#u8 (Or.inl rfl)]

/-- RFC 7748 §6.1 under the x25519-dalek contracts and upstream's `clamp_integer_spec`: libsignal's
`public_key` on Alice's private key returns Alice's public key, and `calculate_agreement` of
Alice's private key and Bob's public key returns the 32 bytes of the shared secret `K`. -/
theorem alice_rfc7748 (hX : X25519SecretContract) (hXA : X25519AgreementContract) :
    curve.PrivateKey.public_key { key := .DjbPrivateKey alicePrivate } =
        .ok (.Ok { key := .DjbPublicKey alicePublic }) ∧
      curve.PrivateKey.calculate_agreement { key := .DjbPrivateKey alicePrivate }
          { key := .DjbPublicKey bobPublic } = .ok (.Ok shared.to_slice) := by
  have hc := clampIntegerContract alicePrivate
  have hcb := Array.toVector_ofVector (n := 32#usize)
    (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 alicePrivate.toVector))
  have hne : shared ≠ Array.repeat 32#usize 0#u8 := by
    intro h
    have h' := congrArg Aeneas.Std.Array.toVector h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hK, -⟩ :=
      toVector_literals
    rw [hK, ← ofVector_encodeUCoordinate_zero, Array.toVector_ofVector,
      curve25519.encodeUCoordinate, curve25519.encodeU_zero] at h'
    exact absurd h' (by decide +kernel)
  refine ⟨?_, ?_⟩
  · obtain ⟨sec, hsec, hbytes⟩ := hX.1 (Array.ofVector (n := 32#usize)
      (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 alicePrivate.toVector)))
    obtain ⟨x, pk, hx, hpk, ha⟩ := hX.2 sec
    obtain rfl := Result.ok_injective (hbytes.symm.trans hx)
    simp only [_root_.curve.PrivateKey.public_key,
      libsignal_core.curve.PrivateKey.public_key_djb_eq, hc, hsec, hpk, ha, bind_ok, hcb,
      X25519_clamped, encodeUCoordinate_nine, X25519_vectors.2.2.1]
  · simp only [_root_.curve.PrivateKey.calculate_agreement, calculate_agreement_djb hX hXA hc,
      hcb, X25519_clamped, X25519_vectors.2.2.2.2, hne, ↓reduceIte]

/--
info: 'Protocols.PQXDH.X25519Vectors.alice_rfc7748' depends on axioms:
 [propext, Classical.choice, Quot.sound, RustAx.subtle,
 x25519_dalek.x25519.PublicKey, x25519_dalek.x25519.SharedSecret, x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes, x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman, x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms alice_rfc7748

/-- RFC 7748 §6.1 rejection, under the x25519-dalek contracts and upstream's `clamp_integer_spec`:
on every private key, agreement with the all-zero public key returns `InvalidKeyAgreement`, since
`X25519` of any scalar and the u-coordinate `0` is `0`. -/
theorem calculate_agreement_zero (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) (sk : ECPriv) :
    curve.PrivateKey.calculate_agreement sk { key := .DjbPublicKey (Array.repeat 32#usize 0#u8) } =
      .ok (.Err .InvalidKeyAgreement) := by
  obtain ⟨⟨b⟩⟩ := sk
  have hx (k : Vector UInt8 32) :
      curve25519.X25519 k (curve25519.encodeUCoordinate 0) = curve25519.encodeUCoordinate 0 := by
    rw [curve25519.X25519_eq_u_nsmul k _ 0 (by
      rw [MontgomeryModel.u_zero, curve25519.decodeUCoordinate_encodeUCoordinate]),
      smul_zero, MontgomeryModel.u_zero]
  simp only [_root_.curve.PrivateKey.calculate_agreement,
    calculate_agreement_djb hX hXA (clampIntegerContract b),
    toVector_zero, hx, ofVector_encodeUCoordinate_zero, ↓reduceIte]

/--
info: 'Protocols.PQXDH.X25519Vectors.calculate_agreement_zero' depends on axioms:
 [propext, Classical.choice, Quot.sound, RustAx.subtle,
 x25519_dalek.x25519.PublicKey, x25519_dalek.x25519.SharedSecret, x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes, x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman, x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms calculate_agreement_zero

/-- The torsion check, with no contract premise (from upstream `curve25519-dalek`'s
`to_edwards_spec` and `is_torsion_free_spec`): the key with the bytes `9`, then 31 zero bytes (the
base point) is torsion-free, and the all-zero key (a point of order 2) is not. -/
theorem is_torsion_free_vectors :
    curve.PublicKey.is_torsion_free { key := .DjbPublicKey nine } = .ok true ∧
      curve.PublicKey.is_torsion_free { key := .DjbPublicKey (Array.repeat 32#usize 0#u8) } =
        .ok false := by
  have hcheck (k : Array U8 32#usize) (P : curve25519.edwards.Point)
      (hP : montgomeryToEdwards k.toVector 0 = some P) : ∃ t,
        curve.PublicKey.is_torsion_free { key := .DjbPublicKey k } = .ok t ∧
          (t = true ↔ curve25519.L • P = 0) := by
    obtain ⟨o, ho, hmap, hinv⟩ := exists_ok_of_spec
      (Curve25519Dalek.montgomery.MontgomeryPoint.«64bit-tables».to_edwards_spec k 0#u8)
    rw [show ((0#u8 : U8).val) = 0 from rfl, montgomeryToEdwards_zero_eq_decodeLenient, hP] at hmap
    obtain ⟨E, rfl, hE⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨hon, hlim⟩ := hinv E rfl
    obtain ⟨t, ht, htiff⟩ := exists_ok_of_spec
      (Curve25519Dalek.edwards.«EdwardsPoint64bit-tables».is_torsion_free_spec E hlim hon)
    refine ⟨t, ?_, hE ▸ htiff⟩
    open libsignal_core.curve.PublicKey.is_torsion_free.closure.Insts in
    simp only [_root_.curve.PublicKey.is_torsion_free,
      libsignal_core.curve.PublicKey.is_torsion_free,
      curve25519_dalek.montgomery.MontgomeryPoint.to_edwards, ho, bind_ok,
      core.option.Option.is_some_and_some, CoreOpsFunctionFnOnceTupleEdwardsPointBool,
      CoreOpsFunctionFnOnceTupleEdwardsPointBool.call_once,
      curve25519_dalek.edwards.EdwardsPoint.is_torsion_free, ht]
  obtain ⟨t, ht, htiff⟩ := hcheck nine _ (encodeUCoordinate_nine ▸ montgomeryToEdwards_nine)
  obtain ⟨P, hP, -, -, hLP⟩ := montgomeryToEdwards_zero
  obtain ⟨t', ht', htiff'⟩ := hcheck _ P (toVector_zero ▸ hP)
  refine ⟨ht.trans (congrArg _ (htiff.mpr curve25519.L_nsmul_basepoint)), ht'.trans ?_⟩
  exact congrArg _ (Bool.eq_false_iff.mpr fun h => hLP (htiff'.mp h))

/--
info: 'Protocols.PQXDH.X25519Vectors.is_torsion_free_vectors' depends on axioms:
 [propext, Classical.choice, Quot.sound, RustAx.subtle]
-/
#guard_msgs (whitespace := lax) in
#print axioms is_torsion_free_vectors

end Protocols.PQXDH.X25519Vectors
