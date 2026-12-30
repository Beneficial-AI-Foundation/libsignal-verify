/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Core.Result.Ok

/-!
# Spec summary: `library/core/src/result.rs`

This file freezes the specifications of `Result::ok` from the Rust core library. Each theorem is
restated with `recall` and has a `#guard_msgs` check on the axioms it depends on. The model itself,
a definition in `Core/FunsExternal.lean`, also has an axiom check: it depends on no external axiom.
-/

/--
info: 'core.result.Result.ok' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.result.Result.ok

open Aeneas Aeneas.Std in
recall core.result.Result.ok_Ok {T E : Type} (v : T) :
    core.result.Result.ok (core.result.Result.Ok v : core.result.Result T E) =
      Aeneas.Std.Result.ok (some v)

/--
info: 'core.result.Result.ok_Ok' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.result.Result.ok_Ok

open Aeneas Aeneas.Std in
recall core.result.Result.ok_Err {T E : Type} (e : E) :
    core.result.Result.ok (core.result.Result.Err e : core.result.Result T E) =
      Aeneas.Std.Result.ok none

/--
info: 'core.result.Result.ok_Err' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.result.Result.ok_Err

open Aeneas Aeneas.Std in
recall core.result.Result.ok_spec {T E : Type} (r : core.result.Result T E) :
    core.result.Result.ok r ⦃ o =>
      (∀ v, r = .Ok v → o = some v) ∧
      (∀ e, r = .Err e → o = none) ⦄

/--
info: 'core.result.Result.ok_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.result.Result.ok_spec
