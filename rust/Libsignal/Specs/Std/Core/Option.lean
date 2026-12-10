/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Core.Option.Try

/-!
# Spec summary: `library/core/src/option.rs`

This file freezes the specifications of `Try::branch` and `FromResidual::from_residual` for
`Option`, the two calls of the `?` operator on an `Option`. Each theorem is restated with `recall`
and has a `#guard_msgs` check on the axioms it depends on. The two models, definitions in
`Shared/Core.lean`, also have axiom checks: they depend on no external axiom.
-/

/--
info: 'core.option.Option.Insts.CoreOpsTry_traitTry.branch' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.option.Option.Insts.CoreOpsTry_traitTry.branch

/--
info: 'core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual

open Aeneas Aeneas.Std Result in
recall core.option.Option.branch_some {T : Type} (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) = ok (.Continue v)

/--
info: 'core.option.Option.branch_some' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.option.Option.branch_some

open Aeneas Aeneas.Std Result in
recall core.option.Option.branch_none {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) = ok (.Break none)

/--
info: 'core.option.Option.branch_none' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.option.Option.branch_none

open Aeneas Aeneas.Std Result in
recall core.option.Option.from_residual_eq (T : Type) (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r = ok none

/--
info: 'core.option.Option.from_residual_eq' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.option.Option.from_residual_eq
