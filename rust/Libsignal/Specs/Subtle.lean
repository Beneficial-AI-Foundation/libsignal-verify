/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Subtle.ConstantTimeEq

/-!
# Spec summary: `subtle` 2.6.1, `src/lib.rs`

This file freezes the specifications of `ConstantTimeEq` for `i32` and for byte slices from the
`subtle` crate, which libsignal's `ConstantTimeEq for PublicKey` and
`PrivateKey::calculate_agreement` call. Each theorem is restated with `recall` and has a
`#guard_msgs` check on the axioms it depends on. The `i32` model, a definition in
`Core/FunsExternal.lean`, also has an axiom check: it depends only on Lean's three standard axioms.
-/

/--
info: 'I32.Insts.SubtleConstantTimeEq.ct_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms I32.Insts.SubtleConstantTimeEq.ct_eq

open Aeneas Aeneas.Std Result in
recall I32.Insts.SubtleConstantTimeEq.ct_eq_spec (a b : Std.I32) :
    ∃ c, I32.Insts.SubtleConstantTimeEq.ct_eq a b = ok c ∧
      (c = 1#u8 ↔ a = b) ∧ (c = 0#u8 ↔ a ≠ b)

/--
info: 'I32.Insts.SubtleConstantTimeEq.ct_eq_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms I32.Insts.SubtleConstantTimeEq.ct_eq_spec

open Aeneas Aeneas.Std Result in
recall I32.Insts.SubtleConstantTimeEq.ct_eq_zero_one :
    I32.Insts.SubtleConstantTimeEq.ct_eq 0#i32 1#i32 = ok 0#u8

/--
info: 'I32.Insts.SubtleConstantTimeEq.ct_eq_zero_one' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms I32.Insts.SubtleConstantTimeEq.ct_eq_zero_one

open Aeneas Aeneas.Std Result libsignal_core in
recall Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice (s t : Slice U8) (h : s.length = t.length) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s t =
      ok (if s = t then 1#u8 else 0#u8)

/--
info: 'Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle]
-/
#guard_msgs (whitespace := lax) in
#print axioms Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice

open Aeneas Aeneas.Std Result in
recall I32.Insts.SubtleConstantTimeEq.ct_eq_step_spec (a b : Std.I32) :
    I32.Insts.SubtleConstantTimeEq.ct_eq a b ⦃ c => (c = 1#u8 ↔ a = b) ∧ (c = 0#u8 ↔ a ≠ b) ⦄

/--
info: 'I32.Insts.SubtleConstantTimeEq.ct_eq_step_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms I32.Insts.SubtleConstantTimeEq.ct_eq_step_spec
