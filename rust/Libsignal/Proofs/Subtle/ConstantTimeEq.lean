/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs
import Proofs.External.Subtle.Instances

/-! # Spec theorems for `ConstantTimeEq` of `subtle` on `i32` and on byte slices

`I32.Insts.SubtleConstantTimeEq.ct_eq` is the Lean model of `<i32 as ConstantTimeEq>::ct_eq` of
`subtle` 2.6.1 in `Core/FunsExternal.lean`. Rust casts both sides to `u32` and computes, without a
branch, a `Choice` that holds 1 when they are equal and 0 otherwise. The model gives that value;
the timing is not modelled. The model is a modelling choice that is trusted, not verified: no Lean
proof connects it to the Rust source.

`ConstantTimeEq for PublicKey` (`rust/core/src/curve.rs`) calls it as `0.ct_eq(&1)` when the key
types of the two keys differ. `ct_eq_zero_one` gives the result of that call.

`Slice.Insts.SubtleConstantTimeEq.ct_eq` is upstream `curve25519-dalek`'s opaque declaration of
`<[T] as ConstantTimeEq>::ct_eq` (`ForHumans.Specs.External.Subtle.Contract`), governed by
`RustAx.subtle`. Core's `PrivateKey::calculate_agreement` (`rust/core/src/curve.rs`) calls it on
bytes to compare the shared secret with 32 zero bytes. `ct_eq_u8_slice` specialises upstream's
contract (`Curve25519Dalek.Slice.Insts.SubtleConstantTimeEq.ct_eq_U8_spec`) to two byte slices of
the same length: 1 when they are equal, 0 otherwise.

**Source**: `subtle` 2.6.1, `src/lib.rs`, the macro `generate_integer_equal!` at lines 344-366,
used for `u32` and `i32` at line 372, and `ConstantTimeEq for [T]` at lines 313-331.
-/

open Aeneas Aeneas.Std Result

namespace I32.Insts.SubtleConstantTimeEq

/-
natural language description:

• Compares two `i32` values and returns a `Choice`: 1 when they are equal, 0 otherwise.

natural language specs:

• The call always returns a `Choice` whose value is 1 or 0.
• The value is 1 exactly when the two integers are equal.
• `0.ct_eq(&1)` returns the `Choice` 0.
-/

/-- **Spec theorem for `<i32 as ConstantTimeEq>::ct_eq`**: the call returns a `Choice` whose value
is 1 when the two integers are equal and 0 otherwise. -/
theorem ct_eq_spec (a b : Std.I32) :
    ∃ c, ct_eq a b = ok c ∧ (c = 1#u8 ↔ a = b) ∧ (c = 0#u8 ↔ a ≠ b) := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : a = b <;> simp [h]

/-- `0.ct_eq(&1)`, the call that `ConstantTimeEq for PublicKey` makes when the key types differ,
returns the `Choice` 0. -/
theorem ct_eq_zero_one : ct_eq 0#i32 1#i32 = ok 0#u8 := by
  simp [ct_eq]

/-- Weakest-precondition specification for `<i32 as ConstantTimeEq>::ct_eq`: succeeds with `1`
when `a = b` and `0` otherwise. -/
@[step]
theorem ct_eq_step_spec (a b : Std.I32) :
    ct_eq a b ⦃ c => (c = 1#u8 ↔ a = b) ∧ (c = 0#u8 ↔ a ≠ b) ⦄ := by
  obtain ⟨c, hc, h1, h0⟩ := ct_eq_spec a b
  rw [hc, WP.spec_ok]
  exact ⟨h1, h0⟩

end I32.Insts.SubtleConstantTimeEq

namespace Slice.Insts.SubtleConstantTimeEq

open libsignal_core

/-
natural language description:

• Compares two byte slices in constant time and returns a `Choice`: 0 when the lengths differ,
  otherwise the bitwise AND, starting from 1, of the byte comparisons.

natural language specs:

• On two slices of the same length, the call returns the `Choice` 1 when the slices are equal and
  0 otherwise.
-/

/-- `subtle`'s `ConstantTimeEq` for slices of bytes, on two slices of the same length, returns the
`Choice` 1 when the slices are equal and 0 otherwise. -/
theorem ct_eq_u8_slice (s t : Slice U8) (_h : s.length = t.length) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s t =
      ok (if s = t then 1#u8 else 0#u8) := by
  have hspec := Curve25519Dalek.Slice.Insts.SubtleConstantTimeEq.ct_eq_U8_spec s t
  cases hres : Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s t with
  | ret c =>
    rw [hres] at hspec
    change Aeneas.Std.WP.spec (ok c) _ at hspec
    rw [Aeneas.Std.WP.spec_ok] at hspec
    rcases hspec with ⟨_, heq, hne⟩
    by_cases hst : s = t
    · simp [hst, heq hst]
    · simp [hst, hne hst]
  | vis e k => rw [hres] at hspec; simp at hspec
  | div => rw [hres] at hspec; simp at hspec

end Slice.Insts.SubtleConstantTimeEq
