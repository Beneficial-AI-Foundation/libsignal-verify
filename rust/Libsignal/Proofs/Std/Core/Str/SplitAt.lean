/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorems for `str::split_at`

`core.str.Str.split_at` is the Lean model of `str::split_at` in `Core/FunsExternal.lean`. Rust
splits the string at byte `mid` when `mid` is a character boundary and panics otherwise.
`core.str.Str.isCharBoundary` transcribes the test `str::is_char_boundary`. The model is a
modelling choice that is trusted, not verified: no Lean proof connects it to the Rust source.

In Aeneas, `Str` is `Slice U8` with no UTF-8 invariant, so the model tests the bytes it is given.
`isCharBoundary_iff` states the test without the bit trick of the Rust code: `mid` is `0`, the
length, or the index of a byte below `0x80` or at least `0xC0`, that is, not a UTF-8 continuation
byte. `isCharBoundary_of_isUTF8FirstByte` gives the case used on valid UTF-8, where Lean's
predicate `UInt8.IsUTF8FirstByte` marks the bytes that start a character. `split_at_spec` and
`split_at_not_boundary` give the result of the call in each case. The fixtures show that the call
panics in the middle of a two-byte character and past the end.

**Source**: `library/core/src/str/mod.rs`, lines 860-865 (`split_at`), 941-949
(`split_at_checked`), 999-1009 (`split_at_unchecked`) and 375-398 (`is_char_boundary`), and
`library/core/src/num/mod.rs`, lines 1229-1232 (`u8::is_utf8_char_boundary`), rustc
1.100.0-nightly (923c95cdf 2026-09-16), the `rust_channel` of the pinned Aeneas release in
`rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std Result

namespace core.str.Str

/-
natural language description:

• Tests whether byte index `mid` is a character boundary of the string. If it is, returns the
  first `mid` bytes and the remaining bytes; otherwise panics.

natural language specs:

• `mid` is a boundary exactly when it is `0`, the length, or the index of a byte that is not a
  UTF-8 continuation byte (below `0x80` or at least `0xC0`).
• At a boundary, the call returns the first `mid` bytes and the rest.
• At any other index, including every index past the end, the call panics.
-/

/-- The byte test `(b as i8) >= -0x40` of `u8::is_utf8_char_boundary` holds exactly when `b` is
below `0x80` or at least `0xC0`. -/
theorem toInt_ge_iff (b : Std.U8) :
    b.bv.toInt ≥ -0x40 ↔ (b.val < 0x80 ∨ 0xC0 ≤ b.val) := by
  obtain ⟨bv⟩ := b
  revert bv
  decide

/-- **Spec theorem for `str::is_char_boundary`**: `mid` is a boundary exactly when it is `0`, the
length of the string, or the index of a byte below `0x80` or at least `0xC0`. -/
theorem isCharBoundary_iff (s : Str) (mid : Std.Usize) :
    isCharBoundary s mid = true ↔
      mid.val = 0 ∨ mid.val = s.length ∨
        ∃ h : mid.val < s.length,
          (s.val[mid.val]'h).val < 0x80 ∨ 0xC0 ≤ (s.val[mid.val]'h).val := by
  unfold isCharBoundary
  split
  · simp_all
  · rename_i h0
    split
    · rename_i hle
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact Or.inr (Or.inl h)
      · rintro (h | h | ⟨h, _⟩)
        · exact absurd h h0
        · exact h
        · omega
    · rename_i hlt
      simp only [decide_eq_true_eq, toInt_ge_iff]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨by omega, h⟩)
      · rintro (h | h | ⟨_, h⟩)
        · exact absurd h h0
        · omega
        · exact h

/-- A byte that starts a UTF-8 character marks a character boundary. -/
theorem isCharBoundary_of_isUTF8FirstByte (s : Str) (mid : Std.Usize) (h : mid.val < s.length)
    (hb : (UInt8.ofNat (s.val[mid.val]'h).val).IsUTF8FirstByte) :
    isCharBoundary s mid = true := by
  rw [isCharBoundary_iff]
  refine Or.inr (Or.inr ⟨h, ?_⟩)
  generalize s.val[mid.val]'h = b at hb ⊢
  obtain ⟨bv⟩ := b
  have key : ∀ bv : BitVec 8,
      (UInt8.ofNat bv.toNat).IsUTF8FirstByte → bv.toNat < 0x80 ∨ 0xC0 ≤ bv.toNat := by
    decide
  exact key bv hb

/-- **Spec theorem for `str::split_at`** at a character boundary: the call returns the first
`mid` bytes and the remaining bytes. -/
theorem split_at_spec (s : Str) (mid : Std.Usize) (h : isCharBoundary s mid = true) :
    ∃ a b, split_at s mid = ok (a, b) ∧
      a.val = s.val.take mid.val ∧ b.val = s.val.drop mid.val := by
  unfold split_at
  simp only [h, ↓reduceIte]
  exact ⟨_, _, rfl, Slice.from_val _ _, Slice.from_val _ _⟩

/-- **Spec theorem for `str::split_at`** away from a character boundary: the call panics. -/
theorem split_at_not_boundary (s : Str) (mid : Std.Usize) (h : isCharBoundary s mid = false) :
    split_at s mid = fail .panic := by
  unfold split_at
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- Every index past the end is not a boundary, so the call panics there. -/
theorem split_at_past_end (s : Str) (mid : Std.Usize) (h : s.length < mid.val) :
    split_at s mid = fail .panic := by
  apply split_at_not_boundary
  rw [Bool.eq_false_iff]
  intro hb
  rw [isCharBoundary_iff] at hb
  rcases hb with hb | hb | ⟨hb, _⟩ <;> omega

/-! ## Fixtures

`"é"` is the two bytes `0xC3 0xA9`; index 1 falls inside the character. -/

example : isCharBoundary (toStr "é") 1#usize = false := by decide +kernel
example : split_at (toStr "é") 1#usize = fail .panic :=
  split_at_not_boundary _ _ (by decide +kernel)
example : isCharBoundary (toStr "é") 0#usize = true := by decide +kernel
example : isCharBoundary (toStr "é") 2#usize = true := by decide +kernel
example : split_at (toStr "é") 3#usize = fail .panic :=
  split_at_past_end _ _ (by decide +kernel)
example : isCharBoundary (toStr "PNI:é") 4#usize = true := by decide +kernel
example : isCharBoundary (toStr "PNI:é") 5#usize = false := by decide +kernel

/-- Weakest-precondition specification for `str::split_at` at a character boundary: succeeds and
returns the prefix of length `mid` together with the remaining suffix. -/
@[step]
theorem split_at_step_spec (s : Str) (mid : Std.Usize) (h : isCharBoundary s mid = true) :
    split_at s mid ⦃ a b =>
      a.val = s.val.take mid.val ∧ b.val = s.val.drop mid.val ⦄ := by
  obtain ⟨a, b, hsp, ha, hb⟩ := split_at_spec s mid h
  rw [hsp, WP.spec_ok]
  exact ⟨ha, hb⟩

end core.str.Str
