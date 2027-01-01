/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorems for `str::len` and `str::as_bytes`

`core.str.Str.len` and `core.str.Str.as_bytes` are the Lean models of `str::len` and
`str::as_bytes` in `Core/FunsExternal.lean`. In Aeneas, `Str` is `Slice U8`, the bytes of the
string. `as_bytes` returns them and `len` returns their number; both always return, because a
slice holds at most `Usize.max` elements. The models are modelling choices that are trusted, not
verified: no Lean proof connects them to the Rust source.

**Source**: `library/core/src/str/mod.rs`, lines 155-157 (`len`) and 514-517 (`as_bytes`),
rustc 1.100.0-nightly (923c95cdf 2026-09-16), the `rust_channel` of the pinned Aeneas release in
`rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std Result

namespace core.str.Str

/-
natural language description:

• `as_bytes` returns the bytes of the string; `len` returns their number.

natural language specs:

• `as_bytes s` returns `s`.
• `len s` returns the number of bytes of `s`, as a `usize`.
-/

/-- **Spec theorem for `str::as_bytes`**: the call returns the bytes of the string. -/
theorem as_bytes_eq (s : Str) : as_bytes s = ok s :=
  rfl

/-- **Spec theorem for `str::len`**: the call returns the number of bytes of the string. -/
theorem len_spec (s : Str) : ∃ n, len s = ok n ∧ n.val = s.length :=
  ⟨_, rfl, Slice.len_val s⟩

/-- Weakest-precondition specification for `str::as_bytes`: succeeds and returns `s`. -/
@[step]
theorem as_bytes_step_spec (s : Str) :
    as_bytes s ⦃ r => r = s ⦄ := by
  have h := as_bytes_eq s
  exact h.symm ▸ (WP.spec_ok (x := (s : Slice U8)) (p := fun r => r = s)).mpr rfl

/-- Weakest-precondition specification for `str::len`: succeeds with the byte length of `s`. -/
@[step]
theorem len_step_spec (s : Str) :
    len s ⦃ n => n.val = s.length ⦄ := by
  obtain ⟨n, hn, hval⟩ := len_spec s
  rw [hn, WP.spec_ok]
  exact hval

end core.str.Str
