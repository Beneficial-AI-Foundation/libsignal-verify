/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.ChoiceProbComp
import Protocols.PQXDH.Security.Contracts

/-!
# Choice-mode randomness schedules for `rand_core::OsRng`

This file defines the choice-mode counterpart of `drawStep`, `drawSchedule`, and `CoinsDrawsFresh`
(`Protocols/PQXDH/Security/Contracts.lean`) for Aeneas's choice-effect `rand_core.RngCore` trait
(`Aeneas/Std/Random.lean`), interpreted under the fault-preserving probability semantics of
`Protocols/Realization/ChoiceProbComp.lean`.

* `osRngTryCore` and `osRngUnwrapCore`: the `rand_core.TryRngCore` and `rand_core.RngCore`
  instances for `OsRng.unwrap_err()`.
* `choiceDrawLowBytes32`, `choiceDrawStep`, `choiceDrawSchedule`: choice-tree counterparts of
  `drawLowBytes32`, `drawStep`, and `drawSchedule`.
* `ChoiceDrawsFresh`: fuel-free schedule-uniformity property stating that every schedule of at most
  `q` draws has the exact joint distribution of `idealSchedule sched`.
* `osRng_choiceDrawsFresh`: choice-mode counterpart of `CoinsDrawsFresh` under
  `IsIdealOsRngHandler`.
* `osRng_choiceDrawSchedule_prFail` and `osRng_choiceDrawSchedule_prFail_le`: zero fault mass under
  an ideal handler, and exact call-count union bound
  `(sched.length + 32 * sched.count true) * p` under `IsFallibleOsRngHandler h p`.

## Scope and limits

* The main extracted codebase currently keeps `-no-choice-models` (`Result`-returning
  `rand_core_1.RngCore`), so `CoinsDrawsFresh` and `ExtractedContracts.drawsFresh` remain
  untouched on `main`. Accordingly, `osRng_choiceDrawsFresh` is the choice-mode counterpart of
  `CoinsDrawsFresh` over `rand_core.RngCore`; it does not directly imply `CoinsDrawsFresh P q` for
  the non-choice extraction.
* `IsIdealOsRngHandler` idealizes exact uniformity and infallibility of the operating-system
  CSPRNG; Aeneas's choice model assumes each OS request eventually returns.
* `IsFallibleOsRngHandler` tracks `OsRng.unwrap_err()` panics and handler faults in `choicePrFail`.
* Randomness revelation (`RevealRand`), clock behavior, and memory zeroization are out of scope.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std Aeneas.Data.Coinductive
open Protocols.Realization

namespace Protocols.PQXDH

/-- Aeneas's `rand_core.TryRngCore` instance for `rand_core.os.OsRng`. -/
def osRngTryCore : rand_core.TryRngCore rand_core.os.OsRng rand_core.os.OsError where
  corefmtDebugInst := ⟨rand_core.os.OsError.Insts.CoreFmtDebug.fmt⟩
  corefmtDisplayInst := ⟨rand_core.os.OsError.Insts.CoreFmtDisplay.fmt⟩
  try_next_u32 := rand_core.os.OsRng.try_next_u32
  try_next_u64 := rand_core.os.OsRng.try_next_u64
  try_fill_bytes := rand_core.os.OsRng.try_fill_bytes
  unwrap_err := fun self => .ok self

/-- Aeneas's `rand_core.RngCore` instance for `OsRng.unwrap_err()`. -/
def osRngUnwrapCore :
    rand_core.RngCore (rand_core.UnwrapErr rand_core.os.OsRng rand_core.os.OsError) where
  next_u32 := rand_core.UnwrapErr.next_u32 osRngTryCore
  next_u64 := rand_core.UnwrapErr.next_u64 osRngTryCore
  fill_bytes := rand_core.UnwrapErr.fill_bytes osRngTryCore

/-- Draw `k` 32-bit words through `core.next_u32` in the choice monad and keep the low byte
(`UScalar.cast .U8`) of each draw, returning the `k` bytes in draw order and the updated state. -/
def choiceDrawLowBytesAux {R : Type} (core : rand_core.RngCore R) :
    (k : ℕ) → R → ITree (RustEffect ⊕ₑ ChoiceEffect) (List.Vector U8 k × R)
  | 0, r => pure (List.Vector.nil, r)
  | k + 1, r =>
    ITree.bind (core.next_u32 r) fun (x, r₁) =>
    ITree.bind (choiceDrawLowBytesAux core k r₁) fun (rest, r₂) =>
    pure (List.Vector.cons (UScalar.cast .U8 x) rest, r₂)

/-- Run `core.next_u32` 32 times in the choice monad and keep the low byte of each draw. -/
def choiceDrawLowBytes32 {R : Type} (core : rand_core.RngCore R) (r : R) :
    ITree (RustEffect ⊕ₑ ChoiceEffect) (Key × R) :=
  ITree.bind (choiceDrawLowBytesAux core 32 r) fun (v, r') =>
  pure (Aeneas.Std.Array.from v.1 v.2, r')

/-- Choice-mode counterpart of `drawStep`: fill 32 bytes through `core.fill_bytes` into a zeroed
buffer and, when `withEncaps` is `true`, also draw the low bytes of 32 `core.next_u32` calls. -/
def choiceDrawStep {R : Type} (core : rand_core.RngCore R) (withEncaps : Bool) (r : R) :
    ITree (RustEffect ⊕ₑ ChoiceEffect) ((Key × Option Key) × R) :=
  let buf := Aeneas.Std.Array.repeat 32#usize 0#u8
  ITree.bind (core.fill_bytes r buf.to_slice) fun (r₁, s) =>
  let k₁ := Aeneas.Std.Array.from_slice buf s
  if withEncaps then
    ITree.bind (choiceDrawLowBytes32 core r₁) fun (k₂, r₂) =>
    pure ((k₁, some k₂), r₂)
  else
    pure ((k₁, none), r₁)

/-- Choice-mode counterpart of `drawSchedule`: run the draws of `sched` in order, threading the
generator state from step to step. -/
def choiceDrawSchedule {R : Type} (core : rand_core.RngCore R) :
    List Bool → R → ITree (RustEffect ⊕ₑ ChoiceEffect) (List (Key × Option Key))
  | [], _ => pure []
  | b :: bs, r =>
    ITree.bind (choiceDrawStep core b r) fun (y, r') =>
    ITree.bind (choiceDrawSchedule core bs r') fun ys =>
    pure (y :: ys)

/-- Fuel-free choice-mode counterpart of `CoinsDrawsFresh`: for every schedule `sched` of length at
most `q`, running `choiceDrawSchedule core sched r` under handler `h` produces each output list
with the exact probability assigned by `idealSchedule sched`. -/
def ChoiceDrawsFresh (h : ChoiceHandler) {R : Type} (core : rand_core.RngCore R) (r : R)
    (q : ℕ) : Prop :=
  letI : MeasurableSpace (List (Key × Option Key)) := ⊤
  ∀ sched : List Bool, sched.length ≤ q → ∀ ys,
    choiceProbOutput h (choiceDrawSchedule core sched r) ys = evalDist (idealSchedule sched) {ys}

/-- `ChoiceDrawsFresh` is monotone in the schedule-length bound `q`. -/
theorem ChoiceDrawsFresh.mono {h : ChoiceHandler} {R : Type} {core : rand_core.RngCore R}
    {r : R} {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) (hf : ChoiceDrawsFresh h core r q₂) :
    ChoiceDrawsFresh h core r q₁ :=
  fun sched hs => hf sched (hs.trans hle)

/-- Choice-mode counterpart of `CoinsDrawsFresh` for `OsRng.unwrap_err()`: under an ideal `OsRng`
handler, `choiceDrawSchedule osRngUnwrapCore sched ()` has the exact joint distribution of
independent uniform draws for every schedule of length at most `q`. This states the choice-mode
property over `rand_core.RngCore` and does not directly discharge `CoinsDrawsFresh` for the
non-choice `rand_core_1.RngCore` extraction. -/
theorem osRng_choiceDrawsFresh (h : ChoiceHandler) (hh : IsIdealOsRngHandler h) (q : ℕ) :
    ChoiceDrawsFresh h osRngUnwrapCore () q := by
  sorry

/-- Under an ideal `OsRng` handler, `choiceDrawSchedule osRngUnwrapCore sched ()` loses zero
probability mass (`choicePrFail = 0`). -/
theorem osRng_choiceDrawSchedule_prFail (h : ChoiceHandler) (hh : IsIdealOsRngHandler h)
    (sched : List Bool) :
    choicePrFail h (choiceDrawSchedule osRngUnwrapCore sched ()) = 0 := by
  sorry

/-- Fallible OS RNG fault bound: under `IsFallibleOsRngHandler h p`, the total fault mass
(including `OsRng.unwrap_err()` panics and handler faults) of `choiceDrawSchedule` on `sched` is
bounded by `(sched.length + 32 * sched.count true) * p`, the exact number of `fill_bytes` and
`next_u32` calls executed on `sched`. -/
theorem osRng_choiceDrawSchedule_prFail_le (h : ChoiceHandler) (p : ℝ≥0∞)
    (hh : IsFallibleOsRngHandler h p) (sched : List Bool) :
    choicePrFail h (choiceDrawSchedule osRngUnwrapCore sched ()) ≤
      ((sched.length + 32 * sched.count true : ℕ) : ℝ≥0∞) * p := by
  sorry

end Protocols.PQXDH
