/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs
import Proofs.External.Subtle.Instances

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

/-- **Spec theorem for `PartialEq for PublicKey`**: the comparison returns. The only key type is
Djb, so the call compares the 32 key bytes with `subtle`'s `ConstantTimeEq` for slices and converts
the resulting `Choice` to a Boolean. -/
theorem eq_ok (a b : curve.PublicKey) :
    ∃ r, Insts.CoreCmpPartialEqPublicKey.eq a b = ok r := by
  unfold Insts.CoreCmpPartialEqPublicKey.eq Insts.SubtleConstantTimeEq.ct_eq
  simp only [key_type, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    curve.KeyType.Insts.CoreCmpPartialEqKeyType.eq,
    key_data, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok, bind_tc_ok]
  split
  · rename_i hne
    simp at hne
  · have hct := Curve25519Dalek.Slice.Insts.SubtleConstantTimeEq.ct_eq_U8_spec
      (Array.to_slice a.key.1) (Array.to_slice b.key.1)
    cases hres : Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq
        (Array.to_slice a.key.1) (Array.to_slice b.key.1) with
    | ret c =>
      rw [hres] at hct
      change Aeneas.Std.WP.spec (ok c) _ at hct
      rw [Aeneas.Std.WP.spec_ok] at hct
      have hfrom := Bool.Insts.CoreConvertFromChoice.from_spec c hct.1
      cases hb : Bool.Insts.CoreConvertFromChoice.from c with
      | ret r =>
        refine ⟨r, ?_⟩
        change (Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq
          (Array.to_slice a.key.1) (Array.to_slice b.key.1) >>=
            Bool.Insts.CoreConvertFromChoice.from) = ok r
        rw [hres, bind_tc_ok, hb]
      | vis e k => rw [hb] at hfrom; simp at hfrom
      | div => rw [hb] at hfrom; simp at hfrom
    | vis e k => rw [hres] at hct; simp at hct
    | div => rw [hres] at hct; simp at hct

/-- Weakest-precondition specification for `PartialEq` on `PublicKey`: the comparison succeeds
for every pair of public keys. -/
@[step]
theorem eq_spec (a b : curve.PublicKey) :
    Insts.CoreCmpPartialEqPublicKey.eq a b ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := eq_ok a b
  rw [hr, WP.spec_ok]
  trivial

end libsignal_core.curve.PublicKey
