/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorems for `ConstantTimeEq for i32` of `subtle`

`I32.Insts.SubtleConstantTimeEq.ct_eq` is the Lean model of `<i32 as ConstantTimeEq>::ct_eq` of
`subtle` 2.6.1 in `Core/FunsExternal.lean`. Rust casts both sides to `u32` and computes, without a
branch, a `Choice` that holds 1 when they are equal and 0 otherwise. The model gives that value;
the timing is not modelled. The model is a modelling choice that is trusted, not verified: no Lean
proof connects it to the Rust source.

`ConstantTimeEq for PublicKey` (`rust/core/src/curve.rs`) calls it as `0.ct_eq(&1)` when the key
types of the two keys differ. `ct_eq_zero_one` gives the result of that call.

**Source**: `subtle` 2.6.1, `src/lib.rs`, the macro `generate_integer_equal!` at lines 344-366,
used for `u32` and `i32` at line 372.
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
    ∃ c, ct_eq a b = ok c ∧ (c.val = 1#u8 ↔ a = b) ∧ (c.val = 0#u8 ↔ a ≠ b) := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : a = b <;> simp [h]

/-- `0.ct_eq(&1)`, the call that `ConstantTimeEq for PublicKey` makes when the key types differ,
returns the `Choice` 0. -/
theorem ct_eq_zero_one : ct_eq 0#i32 1#i32 = ok ⟨0#u8⟩ := by
  simp [ct_eq]

end I32.Insts.SubtleConstantTimeEq
