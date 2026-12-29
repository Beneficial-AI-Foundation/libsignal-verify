/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Alloc.Str.ToOwned

/-!
# Spec summary: `library/alloc/src/str.rs`

This file freezes the specifications of `<str as ToOwned>::to_owned` from the Rust standard
library. Each theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it
depends on. The model itself, a definition in `Protocol/FunsExternal.lean`, also has an axiom
check: it depends only on Lean's three standard axioms.
-/

/--
info: 'Str.Insts.AllocBorrowToOwnedString.to_owned' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Str.Insts.AllocBorrowToOwnedString.to_owned

open Aeneas Aeneas.Std Result in
recall Str.Insts.AllocBorrowToOwnedString.to_owned_eq_ok_iff (s : Str) (t : String) :
    Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t ↔
      s.val.map (fun b => UInt8.ofNat b.val) = t.toByteArray.toList

/--
info: 'Str.Insts.AllocBorrowToOwnedString.to_owned_eq_ok_iff' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Str.Insts.AllocBorrowToOwnedString.to_owned_eq_ok_iff

open Aeneas Aeneas.Std Result in
recall Str.Insts.AllocBorrowToOwnedString.to_owned_toStr (t : String)
    (h : t.toByteArray.size ≤ U32.max) :
    Str.Insts.AllocBorrowToOwnedString.to_owned (toStr t h) = ok t

/--
info: 'Str.Insts.AllocBorrowToOwnedString.to_owned_toStr' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Str.Insts.AllocBorrowToOwnedString.to_owned_toStr

open Aeneas Aeneas.Std Result in
recall Str.Insts.AllocBorrowToOwnedString.to_owned_invalid :
    Str.Insts.AllocBorrowToOwnedString.to_owned (Slice.from [0xFF#u8] (by scalar_tac)) =
      fail .panic

/--
info: 'Str.Insts.AllocBorrowToOwnedString.to_owned_invalid' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Str.Insts.AllocBorrowToOwnedString.to_owned_invalid

open Aeneas Aeneas.Std Result in
recall Str.Insts.AllocBorrowToOwnedString.not_to_owned_total :
    ¬ ∀ s : Str, ∃ t, Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t

/--
info: 'Str.Insts.AllocBorrowToOwnedString.not_to_owned_total' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Str.Insts.AllocBorrowToOwnedString.not_to_owned_total

open Aeneas Aeneas.Std Result in
recall Str.Insts.AllocBorrowToOwnedString.to_owned_toStr_spec (t : String)
    (h : t.toByteArray.size ≤ U32.max) :
    Str.Insts.AllocBorrowToOwnedString.to_owned (toStr t h) ⦃ s => s = t ⦄

/--
info: 'Str.Insts.AllocBorrowToOwnedString.to_owned_toStr_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Str.Insts.AllocBorrowToOwnedString.to_owned_toStr_spec
