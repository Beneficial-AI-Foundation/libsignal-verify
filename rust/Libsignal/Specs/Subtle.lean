/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Subtle.ConstantTimeEq

/-!
# Spec summary: `subtle` 2.6.1, `src/lib.rs`

This file freezes the specifications of `ConstantTimeEq for i32` from the `subtle` crate, which
libsignal's `ConstantTimeEq for PublicKey` calls. Each theorem is restated with `recall` and has a
`#guard_msgs` check on the axioms it depends on. The model itself, a definition in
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
      (c.val = 1#u8 ↔ a = b) ∧ (c.val = 0#u8 ↔ a ≠ b)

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
    I32.Insts.SubtleConstantTimeEq.ct_eq 0#i32 1#i32 = ok ⟨0#u8⟩

/--
info: 'I32.Insts.SubtleConstantTimeEq.ct_eq_zero_one' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms I32.Insts.SubtleConstantTimeEq.ct_eq_zero_one
