/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256
import Libsignal.Proofs.Protocol.Protocol.SignalMessage
import Libsignal.Translated.Crypto.FunsExternal

/-!
# Extraction-boundary cryptographic contracts for the message cipher

This file collects the three extraction-boundary cryptographic contracts used by
`Protocols/PQXDH/MessageCipher.lean`, together with their operation-parameterized specifications
used for simultaneous consistency witnesses:

1. `Aes256CbcContract` (parameterized form `Aes256CbcSpec`): round-trip correctness and PKCS#7
   length bounds for libsignal's own opaque `signal_crypto::aes_cbc` wrappers
   (`aes_256_cbc_encrypt` and `aes_256_cbc_decrypt`, `rust/crypto/src/aes_cbc.rs:26-53`, which
   choose CBC mode, PKCS#7 padding, non-empty/multiple-of-16 length checks, and error mapping
   over `aes` and `cbc`). These wrappers stay opaque in
   `rust/Libsignal/Translated/Crypto/FunsExternal.lean` because Aeneas cannot translate
   `cbc::Decryptor`, so the wrapper logic itself is trusted through this contract. Plaintext
   lengths are bounded by `(ptext.length : ℤ) + 16 ≤ Isize.max` matching Rust's `Vec` allocation
   limit.
2. `HmacSha256PartsContract H` (re-exported from `libsignal_protocol.protocol.SignalMessage`,
   parameterized form `HmacSha256PartsSpec H`): totality and byte-level agreement with `H.mac` for
   the opaque in-crate translation-patch adapter `crypto::hmac_sha256_parts` (an `update` loop and
   `finalize` over `hmac` 0.13.0 and `sha2` 0.11.0, left opaque due to Charon
   generic-associated-type limits) on keys below `2^61` bytes and slice lists whose combined length
   plus 64 stays below `2^61` bytes.
3. `libsignal_protocol.crypto.HkdfSha256RfcContract H` (already defined in
   `Libsignal.Proofs.Protocol.Crypto.HkdfSha256`, parameterized form `HkdfSha256RfcSpec H`):
   RFC 5869 output agreement for the opaque in-crate translation-patch adapter
   `crypto::hkdf_sha256` (wrapping `hkdf` 0.13.0 over `Hmac<Sha256>`, left opaque due to Charon
   generic-associated-type limits) for buffers up to `255 * 32 = 8160` bytes on `HkdfSha256Domain`.

No contract is stated here on `MessageKeys::derive_keys` or `prost-build` protobuf encoding
(`proto::wire::SignalMessage::encoded_len`); the three contracts above sit at the opaque wrapper
and translation-patch adapter boundary of the extraction.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH.MessageCipher

/-- Operation-parameterized AES-256-CBC with PKCS#7 padding round-trip specification.

On any 32-byte key, 16-byte IV, and plaintext with `(ptext.length : ℤ) + 16 ≤ Isize.max`,
encryption succeeds with a non-empty ciphertext whose length is a multiple of 16 and at most
`ptext.length + 16`, and decryption of that ciphertext with the same key and IV succeeds and
recovers `ptext.val`. -/
def Aes256CbcSpec
    (encFn : Slice U8 → Slice U8 → Slice U8 →
      Result (core.result.Result (alloc.vec.Vec U8) signal_crypto.aes_cbc.EncryptionError))
    (decFn : Slice U8 → Slice U8 → Slice U8 →
      Result (core.result.Result (alloc.vec.Vec U8) signal_crypto.aes_cbc.DecryptionError)) :
    Prop :=
  ∀ (key iv ptext : Slice U8),
    key.length = 32 → iv.length = 16 → (ptext.length : ℤ) + 16 ≤ Isize.max →
    ∃ ctext : alloc.vec.Vec U8,
      encFn ptext key iv = .ok (.Ok ctext) ∧
      0 < ctext.length ∧ ctext.length % 16 = 0 ∧ ctext.length ≤ ptext.length + 16 ∧
      ∃ ptext' : alloc.vec.Vec U8,
        decFn (alloc.vec.Vec.deref ctext) key iv = .ok (.Ok ptext') ∧
        ptext'.val = ptext.val

/-- Extraction-boundary contract for libsignal's opaque `signal_crypto::aes_cbc` wrappers
(`aes_256_cbc_encrypt` and `aes_256_cbc_decrypt`, `rust/crypto/src/aes_cbc.rs:26-53`, which select
CBC mode, PKCS#7 padding, non-empty/multiple-of-16 length checks, and error mapping over `aes` and
`cbc`).

These `signal-crypto` wrappers stay opaque in `rust/Libsignal/Translated/Crypto/FunsExternal.lean`
because Aeneas cannot translate `cbc::Decryptor`, so the wrapper behavior is trusted through this
contract. The contract states round-trip correctness and PKCS#7 ciphertext length bounds only; it
asserts no confidentiality or indistinguishability. -/
def Aes256CbcContract : Prop :=
  Aes256CbcSpec _root_.aes_cbc.aes_256_cbc_encrypt _root_.aes_cbc.aes_256_cbc_decrypt

/-- `Aes256CbcContract` is definitionally `Aes256CbcSpec` specialized to the extracted
`aes_256_cbc_encrypt` and `aes_256_cbc_decrypt` constants. -/
theorem aes256CbcContract_iff_spec :
    Aes256CbcContract ↔
      Aes256CbcSpec _root_.aes_cbc.aes_256_cbc_encrypt _root_.aes_cbc.aes_256_cbc_decrypt :=
  Iff.rfl

/-- Operation-parameterized multipart HMAC-SHA256 specification over MAC interface `H`. -/
def HmacSha256PartsSpec (H : crypto.HmacSha256)
    (hmacFn : Slice U8 → Slice (Slice U8) → Result (Array U8 32#usize)) : Prop :=
  ∀ (key : Slice U8) (parts : Slice (Slice U8)),
    key.length < 2 ^ 61 → (parts.val.map (·.length)).sum + 64 < 2 ^ 61 →
    ∃ tag : Array U8 32#usize,
      hmacFn key parts = .ok tag ∧
      tag.val = H.mac key.val (parts.val.flatMap (·.val))

/-- Re-export of the extraction-boundary contract on the opaque translation-patch adapter
`crypto::hmac_sha256_parts` from `Libsignal.Proofs.Protocol.Protocol.SignalMessage`. -/
abbrev HmacSha256PartsContract (H : crypto.HmacSha256) : Prop :=
  libsignal_protocol.protocol.SignalMessage.HmacSha256PartsContract H

/-- `HmacSha256PartsContract H` is definitionally `HmacSha256PartsSpec H` specialized to
`_root_.crypto.hmac_sha256_parts`. -/
theorem hmacSha256PartsContract_iff_spec (H : crypto.HmacSha256) :
    HmacSha256PartsContract H ↔ HmacSha256PartsSpec H _root_.crypto.hmac_sha256_parts :=
  Iff.rfl

/-- Operation-parameterized RFC 5869 HKDF-SHA256 specification over MAC interface `H`. -/
def HkdfSha256RfcSpec (H : crypto.HmacSha256)
    (hkdfFn : Option (Slice U8) → Slice U8 → Slice U8 → Slice U8 →
      Result (core.result.Result Unit hkdf.errors.InvalidLength × Slice U8)) : Prop :=
  ∀ (salt : Option (Slice U8)) (ikm info out : Slice U8),
    out.length ≤ 255 * crypto.hashLen →
    crypto.HkdfSha256Domain (salt.map (·.val)) ikm.val info.val →
    hkdfFn salt ikm info out ⦃ r out' =>
      r = .Ok () ∧ out'.length = out.length ∧
        out'.val = crypto.hkdfSha256Okm H (salt.map (·.val)) ikm.val info.val out.length ⦄

/-- `crypto.HkdfSha256RfcContract H` is definitionally `HkdfSha256RfcSpec H` specialized to
`_root_.crypto.hkdf_sha256`. -/
theorem hkdfSha256RfcContract_iff_spec (H : crypto.HmacSha256) :
    crypto.HkdfSha256RfcContract H ↔ HkdfSha256RfcSpec H _root_.crypto.hkdf_sha256 :=
  Iff.rfl

end Protocols.PQXDH.MessageCipher
