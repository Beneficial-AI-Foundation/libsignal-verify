/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Contracts

/-!
# XEdDSA signing and verification theorems about extracted libsignal code

Core's XEdDSA signer and verifier (`curve::PrivateKey::calculate_signature`,
`curve::PrivateKey::calculate_signature_for_multipart_message`,
`curve::PublicKey::verify_signature`, `curve::PublicKey::verify_signature_for_multipart_message`,
and their inner `curve25519::PrivateKey` helpers) have extracted Lean bodies in
`rust/Libsignal/Translated/Core/Funs.lean`. Their `curve25519-dalek` operations are bound to
upstream `dalek-cryptography/curve25519-dalek` (`«64bit-tables»` serial configuration), leaving
only `x25519-dalek` (`X25519SecretContract`) and the opaque in-crate multipart SHA-512
translation-patch adapter (`Sha512PartsTotal`, running an `update` loop and `finalize` over `sha2`,
left opaque due to Charon generic-associated-type limits) at the extraction boundary.

This file states the own-code signature theorems discharging `SignatureContracts`:

* `curve25519_signVerify_clamped`: inner completeness for `curve25519::PrivateKey`, which
  requires clamped stored bytes (`clamp_integer raw = .ok raw`). On an arbitrary Lean
  `StaticSecret` with unclamped bytes `x`, inner signing computes `a = x mod ℓ` while
  `derive_public_key_bytes` computes `X25519(x, 9)` using `clamp(x)`, so inner verification fails
  whenever `x ≢ ±clamp(x) (mod ℓ)` or `x ≡ 0 (mod ℓ)`.
* `signTotal_of_contracts`: proves `SignTotal` for outer `curve::PrivateKey::calculate_signature`
  from `X25519SecretContract` and `Sha512PartsTotal`.
* `verifyTotal_of_contracts`: proves `VerifyTotal` for outer
  `curve::PublicKey::verify_signature_for_multipart_message` from `Sha512PartsTotal`.
* `signVerify_of_contracts`: proves `SignVerify` unconditionally for every `sk : ECPriv` from
  `X25519SecretContract` alone (no extra SHA-512 totality premise is needed because the verifier's
  hash call matches the signer's second call, which already succeeded under the signing hypothesis).
  Outer `curve::PrivateKey::{public_key, calculate_signature_for_multipart_message}` both clamp
  unconditionally via `curve25519::PrivateKey::from`, so no reachable-key restriction is needed
  on callers.
* `signatureContracts_of_contracts`: assembles `SignatureContracts` from `X25519SecretContract`
  and `Sha512PartsTotal`.

## Limits

* The opaque translation-patch adapter `sha512_parts` (an `update` loop and `finalize` over `sha2`,
  left opaque due to Charon generic-associated-type limits) and `x25519-dalek` (`StaticSecret`,
  `PublicKey`) remain extraction-boundary contracts.
* The newly bound upstream `curve25519-dalek` items have not yet been audited line-by-line against
  crates.io 5.0.0; that source-match gap is tracked in `Protocols/LEDGER.md`.
* Proofs of `curve25519_signVerify_clamped`, `signTotal_of_contracts`, `verifyTotal_of_contracts`,
  and `signVerify_of_contracts` are currently deferred.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH

/-- Inner XEdDSA completeness on `curve25519::PrivateKey`: when `sk.secret` stores clamped bytes
`raw` (`clamp_integer raw = .ok raw`), a signature produced by `calculate_signature` verifies under
the public key bytes returned by `derive_public_key_bytes`.

The clamped-bytes precondition is necessary at the inner `curve25519::PrivateKey` layer because
`StaticSecret` bytes in Lean are unconstrained, and inner verification fails iff
`x ≢ ±clamp(x) (mod ℓ)` or `x ≡ 0 (mod ℓ)`. No separate `Sha512PartsTotal` hypothesis
is needed because the verifier invokes `sha512_parts` on the exact same inputs as the signer's
second call, which already returned under `hsig`. -/
theorem curve25519_signVerify_clamped
    (hX : X25519SecretContract)
    {R : Type} (crng : rand_core_1.CryptoRng R) (rng : rand.rng.Rng R)
    (sk : libsignal_core.curve.curve25519.PrivateKey) (raw : Array U8 32#usize)
    (hraw : _root_.x25519_dalek.x25519.StaticSecret.to_bytes sk.secret = .ok raw)
    (hclamped : _root_.curve25519_dalek.scalar.clamp_integer raw = .ok raw)
    (pk : Array U8 32#usize) (msg : Slice (Slice U8)) (σ : Array U8 64#usize) (r r' : R)
    (hpk : libsignal_core.curve.curve25519.PrivateKey.derive_public_key_bytes sk = .ok pk)
    (hsig : libsignal_core.curve.curve25519.PrivateKey.calculate_signature crng rng sk r msg =
      .ok (σ, r')) :
    libsignal_core.curve.curve25519.PrivateKey.verify_signature pk msg σ = .ok true := by
  sorry

/-- Extracted `curve::PrivateKey::calculate_signature` satisfies `SignTotal` under the
extraction-boundary contracts `X25519SecretContract` and `Sha512PartsTotal`, together with
upstream `curve25519-dalek` totality. -/
theorem signTotal_of_contracts (hX : X25519SecretContract) (hSha : Sha512PartsTotal) :
    SignTotal := by
  sorry

/-- Extracted `curve::PublicKey::verify_signature_for_multipart_message` satisfies `VerifyTotal`
under the extraction-boundary contract `Sha512PartsTotal` (on the opaque `sha512_parts`
translation-patch adapter), together with upstream `curve25519-dalek` totality. -/
theorem verifyTotal_of_contracts (hSha : Sha512PartsTotal) :
    VerifyTotal := by
  sorry

/-- Extracted `curve::PrivateKey::calculate_signature` and `curve::PublicKey::verify_signature`
satisfy `SignVerify` unconditionally for every `sk : ECPriv` under `X25519SecretContract`. Both
outer operations route through `curve25519::PrivateKey::from`, which clamps `sk`'s bytes
unconditionally via `clamp_integer`, discharging the clamped-bytes precondition of
`curve25519_signVerify_clamped` without restricting callers to reachable keys. -/
theorem signVerify_of_contracts (hX : X25519SecretContract) :
    SignVerify := by
  sorry

/-- `SignatureContracts` holds as an own-code theorem from the extraction-boundary contracts
`X25519SecretContract` and `Sha512PartsTotal`. -/
theorem signatureContracts_of_contracts (hX : X25519SecretContract) (hSha : Sha512PartsTotal) :
    SignatureContracts :=
  ⟨signTotal_of_contracts hX hSha, signVerify_of_contracts hX, verifyTotal_of_contracts hSha⟩

end Protocols.PQXDH
