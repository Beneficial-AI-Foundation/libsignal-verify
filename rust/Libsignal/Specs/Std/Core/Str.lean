/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Core.Str.Len
import Libsignal.Proofs.Std.Core.Str.SplitAt

/-!
# Spec summary: `library/core/src/str/mod.rs`

This file freezes the specifications of `str::len`, `str::as_bytes`, `str::is_char_boundary` and
`str::split_at` from the Rust core library. Each theorem is restated with `recall` and has a
`#guard_msgs` check on the axioms it depends on. The models, definitions in
`Core/FunsExternal.lean`, also have axiom checks: they depend on no external axiom.
-/

/--
info: 'core.str.Str.len' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.len

/--
info: 'core.str.Str.as_bytes' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.as_bytes

/--
info: 'core.str.Str.isCharBoundary' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.isCharBoundary

/--
info: 'core.str.Str.split_at' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.split_at

open Aeneas Aeneas.Std Result in
recall core.str.Str.as_bytes_eq (s : Str) : core.str.Str.as_bytes s = ok s

/--
info: 'core.str.Str.as_bytes_eq' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.as_bytes_eq

open Aeneas Aeneas.Std Result in
recall core.str.Str.len_spec (s : Str) : ∃ n, core.str.Str.len s = ok n ∧ n.val = s.length

/--
info: 'core.str.Str.len_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.len_spec

open Aeneas Aeneas.Std Result in
recall core.str.Str.toInt_ge_iff (b : Std.U8) :
    b.bv.toInt ≥ -0x40 ↔ (b.val < 0x80 ∨ 0xC0 ≤ b.val)

/--
info: 'core.str.Str.toInt_ge_iff' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.toInt_ge_iff

open Aeneas Aeneas.Std Result in
recall core.str.Str.isCharBoundary_iff (s : Str) (mid : Std.Usize) :
    core.str.Str.isCharBoundary s mid = true ↔
      mid.val = 0 ∨ mid.val = s.length ∨
        ∃ h : mid.val < s.length,
          (s.val[mid.val]'h).val < 0x80 ∨ 0xC0 ≤ (s.val[mid.val]'h).val

/--
info: 'core.str.Str.isCharBoundary_iff' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.isCharBoundary_iff

open Aeneas Aeneas.Std Result in
recall core.str.Str.isCharBoundary_of_isUTF8FirstByte (s : Str) (mid : Std.Usize)
    (h : mid.val < s.length) (hb : (UInt8.ofNat (s.val[mid.val]'h).val).IsUTF8FirstByte) :
    core.str.Str.isCharBoundary s mid = true

/--
info: 'core.str.Str.isCharBoundary_of_isUTF8FirstByte' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.isCharBoundary_of_isUTF8FirstByte

open Aeneas Aeneas.Std Result in
recall core.str.Str.split_at_spec (s : Str) (mid : Std.Usize)
    (h : core.str.Str.isCharBoundary s mid = true) :
    ∃ a b, core.str.Str.split_at s mid = ok (a, b) ∧
      a.val = s.val.take mid.val ∧ b.val = s.val.drop mid.val

/--
info: 'core.str.Str.split_at_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.split_at_spec

open Aeneas Aeneas.Std Result in
recall core.str.Str.split_at_not_boundary (s : Str) (mid : Std.Usize)
    (h : core.str.Str.isCharBoundary s mid = false) :
    core.str.Str.split_at s mid = fail .panic

/--
info: 'core.str.Str.split_at_not_boundary' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.split_at_not_boundary

open Aeneas Aeneas.Std Result in
recall core.str.Str.split_at_past_end (s : Str) (mid : Std.Usize)
    (h : s.length < mid.val) :
    core.str.Str.split_at s mid = fail .panic

/--
info: 'core.str.Str.split_at_past_end' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.split_at_past_end

open Aeneas Aeneas.Std Result in
recall core.str.Str.as_bytes_step_spec (s : Str) :
    core.str.Str.as_bytes s ⦃ r => r = s ⦄

/--
info: 'core.str.Str.as_bytes_step_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.as_bytes_step_spec

open Aeneas Aeneas.Std Result in
recall core.str.Str.len_step_spec (s : Str) :
    core.str.Str.len s ⦃ n => n.val = s.length ⦄

/--
info: 'core.str.Str.len_step_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.len_step_spec

open Aeneas Aeneas.Std Result in
recall core.str.Str.split_at_step_spec (s : Str) (mid : Std.Usize)
    (h : core.str.Str.isCharBoundary s mid = true) :
    core.str.Str.split_at s mid ⦃ a b =>
      a.val = s.val.take mid.val ∧ b.val = s.val.drop mid.val ⦄

/--
info: 'core.str.Str.split_at_step_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core.str.Str.split_at_step_spec
