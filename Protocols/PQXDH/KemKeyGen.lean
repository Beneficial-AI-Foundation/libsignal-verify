/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Contracts

/-!
# Extracted `kem::KeyPair::generate`: assumption-free packaging theorems

`kem::KeyPair::generate` (`rust/protocol/src/kem.rs:476-491`) has an extracted Lean body in
`rust/Libsignal/Translated/Protocol/Funs.lean`. On `KeyType.Kyber1024`, it delegates to
`kem::kyber1024::Parameters::generate` and wraps the returned `(pk, sk)` key material with
`key_type := .Kyber1024`.

This file proves two assumption-free, `sorry`-free packaging theorems directly from the extracted
body of `kem.KeyPair.generate`:

* `kemKeyPairGenerate_eq_of_params`: unfolds `kem.KeyPair.generate` verbatim in terms of
  `kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate`.
* `kemKeyPairGenerate_shape_of_params`: whenever the inner call returns `.ok ((pk, sk), r')` with
  `pk.data.length = 1568` and `sk.data.length = 3168`, `kem.KeyPair.generate` on `.Kyber1024`
  returns a `PQKeyPair` satisfying `PQKeyPairShape`.

## Limits

* `kem::kyber1024::Parameters::generate` (`rust/protocol/src/kem/kyber1024.rs:23-29`, declared
  opaque in `rust/Libsignal/Translated/Protocol/FunsExternal.lean`) is an unextracted libsignal
  own-code wrapper that draws randomness, invokes `libcrux_ml_kem::kyber1024::generate_key_pair`,
  and wraps the result via `into_parts` and `KeyMaterial::from`. No contract hypothesis is placed
  on that unextracted own-code wrapper here; discharging `ExtractedContracts.pqKeyShape` from
  extracted Kyber key generation is parked until `Parameters::generate` is extracted, and
  `ExtractedKEMContracts` stays unchanged.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH

/-- Extracted `kem.KeyPair.generate` delegates to
`kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate` and wraps the returned
key material with `kt`. Assumption-free equation directly from the extracted body. -/
theorem kemKeyPairGenerate_eq_of_params {R : Type}
    (rng : rand_1.rng.Rng R) (crng : rand_core_1.CryptoRng R)
    (kt : kem.KeyType) (r : R) :
    kem.KeyPair.generate rng crng kt r = (do
      let ((pk, sk), r') ←
        kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate crng r
      .ok ({ public_key := { key_type := kt, key_data := pk },
             secret_key := { key_type := kt, key_data := sk } }, r')) := by
  rfl

/-- Whenever `kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate` returns
`.ok ((pk, sk), r')` with Kyber-1024 key lengths (`1568` and `3168`), extracted
`kem.KeyPair.generate` on `.Kyber1024` returns a `PQKeyPair` satisfying `PQKeyPairShape` and state
`r'`. Assumption-free packaging theorem with zero `sorry`. -/
theorem kemKeyPairGenerate_shape_of_params {R : Type}
    (rng : rand_1.rng.Rng R) (crng : rand_core_1.CryptoRng R) (r r' : R)
    (pk : kem.KeyMaterial kem.Public) (sk : kem.KeyMaterial kem.Secret)
    (hgen : kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate crng r =
      .ok ((pk, sk), r'))
    (hpk : pk.data.length = 1568) (hsk : sk.data.length = 3168) :
    ∃ kp : PQKeyPair,
      kem.KeyPair.generate rng crng .Kyber1024 r = .ok (kp, r') ∧ PQKeyPairShape kp := by
  refine ⟨{ public_key := { key_type := .Kyber1024, key_data := pk },
            secret_key := { key_type := .Kyber1024, key_data := sk } }, ?_, ?_⟩
  · simp [kem.KeyPair.generate, hgen]
  · exact ⟨rfl, rfl, hpk, hsk⟩

end Protocols.PQXDH
