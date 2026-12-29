/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorems for `Result::ok`

`core.result.Result.ok` is the Lean model of `Result::ok` in `Core/FunsExternal.lean`. Rust returns
`Some(x)` on `Ok(x)` and `None` on `Err(_)`. The model is trusted, not verified, because no Lean
proof connects it to the Rust source. The theorems below give its result on each variant. The Lean
call always returns.

**Scope of `ok_Err`.** The Rust call takes `self` by value and drops the error on `Err`
(`E: [const] Destruct`). The model has no step for that drop. A destructor is arbitrary code: it can
have side effects or fail to terminate, and the documentation of `Drop::drop` allows it to panic. So
`ok_Err` describes the Rust call only when dropping the error terminates and has no observable
effect. That holds for `uuid::Error`, the error of `Uuid::try_parse(input).ok()` at
`rust/core/src/address.rs:270`, which is the only call of `ok` that the account check reaches. In
`uuid` 1.23.4, `uuid::Error` is a struct around an enum of scalars, unit variants and, with the
`std` feature, a `&'static str` (`src/error.rs`, lines 5-38), and `uuid` defines no `Drop`
implementation. A proof that uses `ok` at another error type must establish the same property for
that type before reading `ok_Err` as a statement about Rust. `ok_Ok` drops no error and has no such
condition.

**Source**: `library/core/src/result.rs`, lines 709-718 (the bound `E: [const] Destruct` is at
line 712) and `library/core/src/ops/drop.rs`, lines 223-231, rustc 1.100.0-nightly
(923c95cdf 2026-09-16), the `rust_channel` of the pinned Aeneas release in
`rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std

namespace core.result.Result

/-
natural language description:

• Takes a `Result<T, E>` and returns `Option<T>`, dropping the error.

natural language specs:

• On `Ok v`, the call returns `some v`.
• On `Err e`, the call returns `none`.
-/

/-- **Spec theorem for `Result::ok`** on `Ok v`: the call returns `some v`. -/
theorem ok_Ok {T E : Type} (v : T) :
    core.result.Result.ok (core.result.Result.Ok v : core.result.Result T E) =
      Aeneas.Std.Result.ok (some v) :=
  rfl

/-- **Spec theorem for `Result::ok`** on `Err e`: the call returns `none`. The statement is about
the Lean model, which has no destructor step and discards the error for every `E`. It describes
the Rust call when dropping `e` terminates and has no observable effect, as for `uuid::Error` at
the account check. Any other error type requires a separate check of that condition. -/
theorem ok_Err {T E : Type} (e : E) :
    core.result.Result.ok (core.result.Result.Err e : core.result.Result T E) =
      Aeneas.Std.Result.ok none :=
  rfl

/-- Weakest-precondition specification for `Result::ok`: succeeds with `some v` on `Ok v` and
`none` on `Err e`. -/
@[step]
theorem ok_spec {T E : Type} (r : core.result.Result T E) :
    core.result.Result.ok r ⦃ o =>
      (∀ v, r = .Ok v → o = some v) ∧
      (∀ e, r = .Err e → o = none) ⦄ := by
  cases r with
  | Ok v =>
    rw [ok_Ok, WP.spec_ok]
    constructor
    · intro _ h; cases h; rfl
    · intro _ h; cases h
  | Err e =>
    rw [ok_Err, WP.spec_ok]
    constructor
    · intro _ h; cases h
    · intro _ _; rfl

end core.result.Result
