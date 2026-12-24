/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.RustOracleComp
import Protocols.PQXDH.Params
import Protocols.PQXDH.Contracts

/-!
# Outside-crate contracts for the code-side PQXDH security bounds

This file states two narrow contracts on crates outside libsignal that the code-side security
bounds require:

* `CoinsDrawsUniform`: an idealization of the caller's random-number generator
  (`rand_core::RngCore`), stating that drawing a state from `P.coins`, reading 32 bytes through
  `fill_bytes` into a zeroed buffer, and reading the low bytes of 32 consecutive `next_u32` calls
  produce a pair of jointly uniform 32-byte arrays. Exact uniformity is an idealization of the OS
  entropy source.
* `LibcruxKyberDeltaCorrect`: bounds the decryption-failure probability of `libcrux-ml-kem`
  Kyber-1024 on key pairs drawn from `P.pqKeygen` and uniform 32-byte encapsulation randomness,
  counting failed key conversions, panics, non-termination, and mismatched secrets as failures.

Neither contract mentions any libsignal function or any adversary.
-/

open OracleSpec OracleComp NNReal ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- Draw `k` 32-bit words through `core.next_u32` and keep the low byte (`UScalar.cast .U8`) of
each draw, returning the `k` bytes in draw order and the updated generator state. Uses only
`rand_core::RngCore` methods. -/
def drawLowBytesAux {R : Type} (core : rand_core_1.RngCore R) :
    (k : ℕ) → R → Result (List.Vector U8 k × R)
  | 0, r => .ok (List.Vector.nil, r)
  | k + 1, r => do
      let (x, r₁) ← core.next_u32 r
      let (rest, r₂) ← drawLowBytesAux core k r₁
      pure (List.Vector.cons (UScalar.cast .U8 x) rest, r₂)

/-- Run `core.next_u32` 32 times and keep the low byte of each draw, returning the 32-byte array
and the updated generator state. Uses only `rand_core::RngCore` methods. -/
def drawLowBytes32 {R : Type} (core : rand_core_1.RngCore R) (r : R) :
    Result (Array U8 32#usize × R) := do
  let (v, r') ← drawLowBytesAux core 32 r
  pure (Array.from v.1 v.2, r')

/-- OS generator contract (idealization): on a state drawn from `P.coins`, the 32 bytes that
`fill_bytes` writes into a zeroed 32-byte buffer, followed by the low bytes of 32 consecutive
`next_u32` calls on the resulting state through `P.cryptoRngInst.RngCoreInst`, are jointly
uniform. Exact uniformity idealizes the caller's operating-system entropy source. -/
def CoinsDrawsUniform (P : Params Rand Msg C IdC IdK) : Prop :=
  letI : MeasurableSpace (Key × Key) := ⊤
  rustRuntime.evalDist (do
      let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
      let buf := Array.repeat 32#usize 0#u8
      let (r₁, s) ← liftResult (P.cryptoRngInst.RngCoreInst.fill_bytes r buf.to_slice)
      let (b₂, _) ← liftResult (drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁)
      pure (Array.from_slice buf s, b₂))
    = evalDist ($ᵗ (Key × Key))

open libcrux_ml_kem.types in
/-- The `libcrux-ml-kem` Kyber-1024 correctness experiment on `P.pqKeygen` and uniform 32-byte
encapsulation randomness. Failed `try_from` conversions return `false`, and panics or
non-termination count as missing mass. Uses only `P.pqKeygen` and `libcrux_ml_kem` functions. -/
noncomputable def libcruxKyberOK (P : Params Rand Msg C IdC IdK) :
    RustOracleComp unifSpec Bool := do
  let kp ← (liftM P.pqKeygen : RustOracleComp unifSpec PQKeyPair)
  let rnd ← (liftM ($ᵗ Array U8 32#usize) : RustOracleComp unifSpec (Array U8 32#usize))
  let pkRes ← liftResult
    (MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
      1568#usize kp.public_key.key_data.data)
  let skRes ← liftResult
    (MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
      3168#usize kp.secret_key.key_data.data)
  match pkRes, skRes with
  | .Ok pk, .Ok sk =>
      let (ct, ss) ← liftResult (libcrux_ml_kem.mlkem1024.kyber.encapsulate pk rnd)
      let ss' ← liftResult (libcrux_ml_kem.mlkem1024.kyber.decapsulate sk ct)
      pure (decide (ss' = ss))
  | _, _ => pure false

/-- `δ`-correctness contract on `libcrux-ml-kem` Kyber-1024: on a key pair from `P.pqKeygen` and
uniform 32-byte encapsulation randomness, `libcruxKyberOK P` returns `true` with probability at
least `1 - δ`. -/
def LibcruxKyberDeltaCorrect (P : Params Rand Msg C IdC IdK) (δ : ℝ≥0) : Prop :=
  1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist (libcruxKyberOK P) {true}

end Protocols.PQXDH
