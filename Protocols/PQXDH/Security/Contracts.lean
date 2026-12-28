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

This file states narrow contracts on crates outside libsignal that the code-side security bounds
require:

* `CoinsDrawsFresh P q`: an idealization of the caller's random-number generator
  (`rand_core::RngCore`) for `q` draws on one threaded state. Each draw reads 32 bytes through
  `fill_bytes` into a zeroed buffer and, if the schedule asks for it, the low bytes of 32
  consecutive `next_u32` calls (`drawStep`, `drawSchedule`). For every schedule of at most `q`
  draws, the draws on a state from `P.coins` have the joint distribution of independent uniform
  32-byte arrays (`idealSchedule`). Exact uniformity is an idealization of the OS entropy source.
* `CoinsDrawsUniform`: the one-draw case, stating that drawing a state from `P.coins`, reading 32
  bytes through `fill_bytes` into a zeroed buffer, and reading the low bytes of 32 consecutive
  `next_u32` calls produce a pair of jointly uniform 32-byte arrays. `coinsDrawsUniform_of_fresh`
  derives it from `CoinsDrawsFresh P q` for every `q ≥ 1`.
* `LibcruxKyberDeltaCorrect`: bounds the decryption-failure probability of `libcrux-ml-kem`
  Kyber-1024 on key pairs drawn from `P.pqKeygen` and uniform 32-byte encapsulation randomness,
  counting failed key conversions, panics, non-termination, and mismatched secrets as failures.

None of these contracts mentions any libsignal function or any adversary.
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

/-- OS generator contract for one draw (idealization): on a state drawn from `P.coins`, the 32
bytes that `fill_bytes` writes into a zeroed 32-byte buffer, followed by the low bytes of 32
consecutive `next_u32` calls on the resulting state through `P.cryptoRngInst.RngCoreInst`, are
jointly uniform. Exact uniformity idealizes the caller's operating-system entropy source. The
code-side security bounds take the multi-draw contract `CoinsDrawsFresh` to cover retries on
Alice's threaded generator; `coinsDrawsUniform_of_fresh` derives `CoinsDrawsUniform` from it for
every `q ≥ 1`. -/
def CoinsDrawsUniform (P : Params Rand Msg C IdC IdK) : Prop :=
  letI : MeasurableSpace (Key × Key) := ⊤
  rustRuntime.evalDist (do
      let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
      let buf := Array.repeat 32#usize 0#u8
      let (r₁, s) ← liftResult (P.cryptoRngInst.RngCoreInst.fill_bytes r buf.to_slice)
      let (b₂, _) ← liftResult (drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁)
      pure (Array.from_slice buf s, b₂))
    = evalDist ($ᵗ (Key × Key))

/-- One draw of Alice's generator on the state `r`, through `core` only: read 32 bytes through
`fill_bytes` into a zeroed buffer, giving `k₁`. If `withEncaps` holds, then also read the low bytes
of 32 `next_u32` calls on the state that `fill_bytes` returned, giving `k₂`. The result is
`(k₁, k₂?)` and the last state reached. Uses only `rand_core::RngCore` methods. -/
def drawStep {R : Type} (core : rand_core_1.RngCore R) (withEncaps : Bool) (r : R) :
    Result ((Key × Option Key) × R) := do
  let buf := Array.repeat 32#usize 0#u8
  let (r₁, s) ← core.fill_bytes r buf.to_slice
  let k₁ := Array.from_slice buf s
  if withEncaps then
    let (k₂, r₂) ← drawLowBytes32 core r₁
    pure ((k₁, some k₂), r₂)
  else
    pure ((k₁, none), r₁)

/-- The draws of the schedule `sched` on one threaded generator state, in order. Entry `true` of
the schedule is a draw with the encapsulation bytes and entry `false` a draw without them
(`drawStep`). Each draw starts from the last state that the previous draw reached. Uses only
`rand_core::RngCore` methods. -/
def drawSchedule {R : Type} (core : rand_core_1.RngCore R) :
    List Bool → R → Result (List (Key × Option Key))
  | [], _ => .ok []
  | b :: bs, r => do
      let (y, r') ← drawStep core b r
      let ys ← drawSchedule core bs r'
      pure (y :: ys)

/-- Independent uniform draws for the schedule `sched`: each entry draws a uniform 32-byte array
`k₁`, and an entry `true` also draws an independent uniform 32-byte array `k₂`. -/
noncomputable def idealSchedule : List Bool → ProbComp (List (Key × Option Key))
  | [] => pure []
  | b :: bs => do
      let k₁ ← ($ᵗ Key : ProbComp Key)
      let k₂ ← if b then some <$> ($ᵗ Key : ProbComp Key) else pure none
      let ys ← idealSchedule bs
      pure ((k₁, k₂) :: ys)

/-- OS generator contract for `q` draws (idealization): on a state drawn from `P.coins`, for every
schedule `sched` of at most `q` draws, the draws of `drawSchedule` through
`P.cryptoRngInst.RngCoreInst` on one threaded state have the joint distribution of independent
uniform draws (`idealSchedule sched`). A draw within the schedule never panics or diverges, because
the right side has total mass one. The contract uses only `P.coins` and `rand_core::RngCore`
methods. -/
def CoinsDrawsFresh (P : Params Rand Msg C IdC IdK) (q : ℕ) : Prop :=
  letI : MeasurableSpace (List (Key × Option Key)) := ⊤
  ∀ sched : List Bool, sched.length ≤ q →
    rustRuntime.evalDist (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (drawSchedule P.cryptoRngInst.RngCoreInst sched r))
      = evalDist (idealSchedule sched)

/-- `CoinsDrawsFresh` is monotone in the number of draws. -/
theorem CoinsDrawsFresh.mono {P : Params Rand Msg C IdC IdK} {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂)
    (h : CoinsDrawsFresh P q₂) : CoinsDrawsFresh P q₁ :=
  fun sched hs => h sched (hs.trans hle)

/-- The pair of a one-entry list of draws with encapsulation bytes, and a fixed pair otherwise. -/
private def pairOfDraws : List (Key × Option Key) → Key × Key
  | [(k₁, some k₂)] => (k₁, k₂)
  | _ => (Array.repeat 32#usize 0#u8, Array.repeat 32#usize 0#u8)

/-- For at least one draw, `CoinsDrawsFresh` implies the one-draw contract `CoinsDrawsUniform`:
apply it to the schedule `[true]`. -/
theorem coinsDrawsUniform_of_fresh {P : Params Rand Msg C IdC IdK} {q : ℕ}
    (hq : 1 ≤ q) (h : CoinsDrawsFresh P q) : CoinsDrawsUniform P := by
  let _ : MeasurableSpace (Key × Key) := ⊤
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  have h1 := h [true] hq
  unfold CoinsDrawsUniform
  have hcomp : (do
      let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
      let buf := Array.repeat 32#usize 0#u8
      let (r₁, s) ← liftResult (P.cryptoRngInst.RngCoreInst.fill_bytes r buf.to_slice)
      let (b₂, _) ← liftResult (drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁)
      pure (Array.from_slice buf s, b₂)) =
    pairOfDraws <$> (do
      let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
      liftResult (drawSchedule P.cryptoRngInst.RngCoreInst [true] r)) := by
    rw [map_bind]
    congr 1
    funext r
    have hvis : ∀ {α : Type} (e : Error) (k : RustEffect.Output (.fail e) → Result α),
        Result.vis (.fail e) k = Result.fail e := by
      intro α e k
      rw [Result.fail_eq_vis]
      congr
      funext x
      exact x.elim
    cases hx : P.cryptoRngInst.RngCoreInst.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice
        using Result.cases with
    | ret v =>
      rcases v with ⟨r₁, s⟩
      cases hy : drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁ using Result.cases with
      | ret w =>
        rcases w with ⟨k₂, r₂⟩
        simp [drawSchedule, drawStep, hx, hy, pairOfDraws, Aeneas.Std.pure_tc_eq]
      | vis i k =>
        cases i with
        | fail e =>
          rw [hvis] at hy
          simp [drawSchedule, drawStep, hx, hy, liftResult_fail]
      | div => simp [drawSchedule, drawStep, hx, hy, RustOracleComp.div]
    | vis i k =>
      cases i with
      | fail e =>
        rw [hvis] at hx
        simp [drawSchedule, drawStep, hx, liftResult_fail]
    | div => simp [drawSchedule, drawStep, hx, RustOracleComp.div]
  have h1' : 𝒟[(do
      let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
      liftResult (drawSchedule P.cryptoRngInst.RngCoreInst [true] r))] =
      𝒟[idealSchedule [true]] := h1
  rw [hcomp]
  change 𝒟[(pairOfDraws <$> (do
      let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
      liftResult (drawSchedule P.cryptoRngInst.RngCoreInst [true] r)) :
        RustOracleComp unifSpec (Key × Key))] = _
  rw [_root_.evalDist_map _ Measurable.of_discrete, h1',
    ← _root_.evalDist_map _ Measurable.of_discrete]
  have hid : pairOfDraws <$> idealSchedule [true] =
      (do let k₁ ← ($ᵗ Key : ProbComp Key); let k₂ ← ($ᵗ Key : ProbComp Key); pure (k₁, k₂)) := by
    simp [idealSchedule, pairOfDraws, map_bind]
  rw [hid]
  change _ = 𝒟[((·, ·) <$> ($ᵗ Key) <*> ($ᵗ Key) : ProbComp (Key × Key))]
  simp [seq_eq_bind_map, map_eq_bind_pure_comp]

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
