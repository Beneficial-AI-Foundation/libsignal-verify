/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorem for `PartialEq for PublicKey`

`libsignal_core.curve.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq` converts the `Choice` of
`ConstantTimeEq for PublicKey` to a Boolean. That comparison returns 0 when the key types differ,
by `0.ct_eq(&1)` on `i32`, and otherwise compares the key bytes with `ConstantTimeEq` for slices.
The only key type is Djb, so the first branch is not reached. `eq_ok` states that the comparison
returns.

**Source**: rust/core/src/curve.rs, lines 206:4-211:5 (`ConstantTimeEq for PublicKey`) and
215:4-217:5 (`PartialEq for PublicKey`) of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_core.curve.PublicKey

/-
natural language description:

• Compares the key types; when they differ (which no Djb key reaches), returns `false`. Otherwise
  compares the key bytes in constant time and returns whether they are equal.

natural language specs:

• The comparison returns a Boolean for every pair of public keys.
-/

/-- A monadic left fold whose function always returns a value returns the pure fold. -/
private theorem foldlM_ok {α β : Type} (g : β → α → β) (l : List α) (init : β) :
    List.foldlM (fun x p => (ok (g x p) : Result β)) init l = ok (l.foldl g init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih]


/-- **Spec theorem for `PartialEq for PublicKey`**: the comparison returns. The only key type is
Djb, so the call compares the 32 key bytes with `subtle`'s `ConstantTimeEq` for slices and converts
the resulting `Choice` to a Boolean. -/
theorem eq_ok (a b : curve.PublicKey) :
    ∃ r, Insts.CoreCmpPartialEqPublicKey.eq a b = ok r := by
  unfold Insts.CoreCmpPartialEqPublicKey.eq Insts.SubtleConstantTimeEq.ct_eq
  simp only [key_type, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    curve.KeyType.Insts.CoreCmpPartialEqKeyType.eq,
    key_data, Array.Insts.CoreConvertAsRefSlice.as_ref, Slice.Insts.SubtleConstantTimeEq.ct_eq,
    U8.Insts.SubtleConstantTimeEq.ct_eq, Bool.Insts.CoreConvertFromChoice.from, bind_ok,
    bind_tc_ok, foldlM_ok]
  split <;> simp_all

end libsignal_core.curve.PublicKey
