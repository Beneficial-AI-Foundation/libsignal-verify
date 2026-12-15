/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorems for `ConstantTimeEq` of `subtle` on `i32` and on byte slices

`I32.Insts.SubtleConstantTimeEq.ct_eq` is the Lean model of `<i32 as ConstantTimeEq>::ct_eq` of
`subtle` 2.6.1 in `Core/FunsExternal.lean`. Rust casts both sides to `u32` and computes, without a
branch, a `Choice` that holds 1 when they are equal and 0 otherwise. The model gives that value;
the timing is not modelled. The model is a modelling choice that is trusted, not verified: no Lean
proof connects it to the Rust source.

`ConstantTimeEq for PublicKey` (`rust/core/src/curve.rs`) calls it as `0.ct_eq(&1)` when the key
types of the two keys differ. `ct_eq_zero_one` gives the result of that call.

`Slice.Insts.SubtleConstantTimeEq.ct_eq` is the Lean model of `<[T] as ConstantTimeEq>::ct_eq`
(`Crypto/FunsExternal.lean`): 0 when the lengths differ, otherwise the bitwise AND, starting from
1, of the elementwise results. Core's `PrivateKey::calculate_agreement` (`rust/core/src/curve.rs`)
calls it on bytes to compare the shared secret with 32 zero bytes. `ct_eq_u8_slice` gives its
result on two byte slices of the same length: 1 when they are equal, 0 otherwise.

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
    ∃ c, ct_eq a b = ok c ∧ (c.val = 1#u8 ↔ a = b) ∧ (c.val = 0#u8 ↔ a ≠ b) := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : a = b <;> simp [h]

/-- `0.ct_eq(&1)`, the call that `ConstantTimeEq for PublicKey` makes when the key types differ,
returns the `Choice` 0. -/
theorem ct_eq_zero_one : ct_eq 0#i32 1#i32 = ok ⟨0#u8⟩ := by
  simp [ct_eq]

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

/-- A monadic left fold whose function always returns a value returns the pure fold. -/
private theorem foldlM_ok {α β : Type} (g : β → α → β) (l : List α) (init : β) :
    List.foldlM (fun x p => (ok (g x p) : Result β)) init l = ok (l.foldl g init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih]

private theorem and_one_one : (1#u8 &&& 1#u8) = 1#u8 := by decide

private theorem and_one_zero : (1#u8 &&& 0#u8) = 0#u8 := by decide

private theorem zero_and (c : U8) : (0#u8 &&& c) = 0#u8 := by
  rw [UScalar.eq_equiv_bv_eq]
  simp

/-- The fold of the byte comparisons from the accumulator 0 stays 0. -/
private theorem foldl_zero (l : List (U8 × U8)) :
    l.foldl (fun x p => x &&& (if p.1 = p.2 then 1#u8 else 0#u8)) 0#u8 = 0#u8 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, zero_and]; exact ih

/-- The fold of the byte comparisons from the accumulator 1 over two lists of the same length is
1 when the lists are equal and 0 otherwise. -/
private theorem foldl_one (l₁ l₂ : List U8) (hl : l₁.length = l₂.length) :
    (List.zip l₁ l₂).foldl (fun x p => x &&& (if p.1 = p.2 then 1#u8 else 0#u8)) 1#u8 =
      if l₁ = l₂ then 1#u8 else 0#u8 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b l₂ =>
      rw [List.zip_cons_cons, List.foldl_cons]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, and_one_one, List.cons.injEq, true_and]
        exact ih l₂ (by simpa using hl)
      · simp only [hab, ite_false, and_one_zero, List.cons.injEq, false_and]
        exact foldl_zero _

/-- `subtle`'s `ConstantTimeEq` for slices of bytes, on two slices of the same length, returns the
`Choice` 1 when the slices are equal and 0 otherwise. -/
theorem ct_eq_u8_slice (s t : Slice U8) (h : s.length = t.length) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s t =
      ok ⟨if s = t then 1#u8 else 0#u8⟩ := by
  have hl : s.val.length = t.val.length := by simpa [Slice.length] using h
  have hf := foldl_one s.val t.val hl
  simp only [Slice.Insts.SubtleConstantTimeEq.ct_eq, _root_.U8.Insts.SubtleConstantTimeEq.ct_eq,
    bind_ok, foldlM_ok, h, ne_eq, not_true_eq_false, ite_false, hf, Slice.eq_iff]

end Slice.Insts.SubtleConstantTimeEq
