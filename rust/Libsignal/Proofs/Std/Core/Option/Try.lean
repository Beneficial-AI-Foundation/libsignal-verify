/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Shared.Core

/-! # Spec theorems for the `?` operator on `Option`

The `?` operator on an `Option<T>` calls `Try::branch` and, on a `Break`, returns
`FromResidual::from_residual` of the residual. `core.option.Option.Insts.CoreOpsTry_traitTry.branch`
and `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual` are their Lean
models in `Shared/Core.lean`. The models are modelling choices that are trusted, not verified: no
Lean proof connects them to the Rust source. The theorems below give their results; both calls
always return.

**Source**: `library/core/src/option.rs`, lines 2875-2880 (`branch`) and 2889-2893
(`from_residual`), rustc 1.100.0-nightly (923c95cdf 2026-09-16), the `rust_channel` of the pinned
Aeneas release in `rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std

namespace core.option.Option

/-
natural language description:

• `branch` continues with the value of a `Some` and breaks with `None` on a `None`.
• `from_residual` maps the residual `None : Option<!>` to `None : Option<T>`.

natural language specs:

• `branch (some v)` returns `Continue v`.
• `branch none` returns `Break none`.
• `from_residual none` returns `none`; no other residual exists.
-/

/-- **Spec theorem for `Try::branch` on `Option`** on `some v`: the call continues with `v`. -/
theorem branch_some {T : Type} (v : T) :
    Insts.CoreOpsTry_traitTry.branch (some v) = Result.ok (.Continue v) :=
  rfl

/-- **Spec theorem for `Try::branch` on `Option`** on `none`: the call breaks with `none`. -/
theorem branch_none {T : Type} :
    Insts.CoreOpsTry_traitTry.branch (none : Option T) = Result.ok (.Break none) :=
  rfl

/-- **Spec theorem for `FromResidual::from_residual` on `Option`**: every residual is `none`, and
the call returns `none`. -/
theorem from_residual_eq (T : Type) (r : Option Never) :
    Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r = Result.ok none := by
  cases r with
  | none => rfl
  | some n => exact nomatch n

/-- Weakest-precondition specification for `Try::branch` on `Option`: continues with `v` on
`some v` and breaks with `none` on `none`. -/
@[step]
theorem branch_spec {T : Type} (o : Option T) :
    Insts.CoreOpsTry_traitTry.branch o ⦃ r =>
      (∀ v, o = some v → r = .Continue v) ∧
      (o = none → r = .Break none) ⦄ := by
  cases o with
  | none =>
    rw [branch_none, WP.spec_ok]
    constructor
    · intro _ h; cases h
    · intro _; rfl
  | some v =>
    rw [branch_some, WP.spec_ok]
    constructor
    · intro _ h; cases h; rfl
    · intro h; cases h

/-- Weakest-precondition specification for `FromResidual::from_residual` on `Option`: always
succeeds and returns `none`. -/
@[step]
theorem from_residual_spec (T : Type) (r : Option Never) :
    Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r ⦃ o => o = none ⦄ := by
  rw [from_residual_eq, WP.spec_ok]

end core.option.Option
