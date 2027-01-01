/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Alloc.String.Deref

/-!
# Spec summary: `library/alloc/src/string.rs`

This file freezes the specifications of `<String as Deref>::deref` from the Rust standard library.
Each theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
The model itself, a definition in `Core/FunsExternal.lean`, also has an axiom check: it depends
only on Lean's three standard axioms.
-/

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec
    (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    ∃ x, deref s = ok x ∧ x.length = s.utf8ByteSize ∧
      x.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_overflow
    (s : String) (h : Usize.max < s.utf8ByteSize) :
    deref s = fail .panic

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_overflow' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_overflow

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_toStr
    (s : String) (h : s.toByteArray.size ≤ U32.max) :
    deref s = ok (toStr s h)

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_toStr' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_toStr

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.to_owned_deref
    (s : String) (x : Str)
    (hx : deref s = ok x) :
    Str.Insts.AllocBorrowToOwnedString.to_owned x = ok s

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.to_owned_deref' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.to_owned_deref

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_isValidUTF8
    (s : String) (x : Str)
    (hx : deref s = ok x) :
    (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_isValidUTF8' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_isValidUTF8

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_len
    (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    ∃ x n, deref s = ok x ∧ core.str.Str.len x = ok n ∧
      n.val = s.utf8ByteSize

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_len' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_len

open Aeneas Aeneas.Std Result alloc.string.String.Insts.CoreOpsDerefDerefStr in
recall alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_step_spec
    (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    deref s ⦃ x =>
      x.length = s.utf8ByteSize ∧
      x.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList ⦄

/--
info: 'alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_step_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_step_spec
