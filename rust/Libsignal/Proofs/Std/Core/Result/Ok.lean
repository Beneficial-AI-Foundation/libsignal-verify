/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorems for `Result::ok`

`core.result.Result.ok` is the Lean model of `Result::ok` in `Core/FunsExternal.lean`. Rust returns
`Some(x)` on `Ok(x)` and `None` on `Err(_)`. The model is a modelling choice that is trusted, not
verified: no Lean proof connects it to the Rust source. The theorems below give its result on each
variant; the call always returns.

**Source**: `library/core/src/result.rs`, lines 709-718, rustc 1.100.0-nightly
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

/-- **Spec theorem for `Result::ok`** on `Err e`: the call returns `none`. -/
theorem ok_Err {T E : Type} (e : E) :
    core.result.Result.ok (core.result.Result.Err e : core.result.Result T E) =
      Aeneas.Std.Result.ok none :=
  rfl

end core.result.Result
