/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs

/-! # Spec theorems for `<str as ToOwned>::to_owned`

`Str.Insts.AllocBorrowToOwnedString.to_owned` is the Lean model of `<str as ToOwned>::to_owned` in
`Protocol/FunsExternal.lean`. Rust copies the bytes of a `&str`, which are valid UTF-8, into a new
`String`. In Aeneas, `Str` is `Slice U8` with no UTF-8 invariant, so the model returns the Lean
string with the same bytes when they are valid UTF-8 and panics otherwise.

The model is a modelling choice that is trusted, not verified: no Lean proof connects it to the
Rust source or to the Charon/Aeneas translation. The theorems below are properties of the model.
`to_owned_eq_ok_iff` states when the call returns a string and which one. `to_owned_toStr` gives
the result on `toStr t`, the form of every string literal in the extracted code. `to_owned_invalid`
and `not_to_owned_total` show that the call panics on the byte `0xFF`, so it does not return on
every `Str`.

**Source**: `library/alloc/src/str.rs`, lines 252:4-255:5, rustc 1.100.0-nightly
(923c95cdf 2026-09-16), the `rust_channel` of the pinned Aeneas release in
`rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std Result

namespace Str.Insts.AllocBorrowToOwnedString

/-
natural language description:

• Reads the bytes of the slice. If they are valid UTF-8, returns the string made of these bytes;
  otherwise panics.

natural language specs:

• The call returns the string `t` exactly when the bytes of the slice are the UTF-8 bytes of `t`.
• On `toStr t`, the call returns `t`.
• On the single byte `0xFF`, which is not valid UTF-8, the call panics.
-/

/-- `ByteArray.toList` lists the bytes of the underlying array. -/
private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have loop : ∀ (i : Nat) (r : List UInt8), i ≤ bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r hi
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r h ih =>
      rw [ih (by omega)]
      have hi' : i < bs.data.toList.length := h
      rw [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.drop_eq_getElem_cons hi']
      congr 2
      obtain ⟨d⟩ := bs
      have hd : i < d.size := h
      change d[i]! = d.toList[i]
      rw [getElem!_pos d i hd, Array.getElem_toList]
    | case2 i r h =>
      have h' : bs.data.toList.length ≤ i := Nat.le_of_not_lt h
      rw [List.drop_eq_nil_of_le h', List.append_nil]
  unfold ByteArray.toList
  rw [loop 0 [] (Nat.zero_le _)]
  rfl

/-- **Spec theorem for `<str as ToOwned>::to_owned`**: the call returns the string `t` exactly when
the bytes of the slice are the UTF-8 bytes of `t`. -/
theorem to_owned_eq_ok_iff (s : Str) (t : String) :
    to_owned s = ok t ↔ s.val.map (fun b => UInt8.ofNat b.val) = t.toByteArray.toList := by
  rw [byteArray_toList_eq]
  obtain ⟨⟨⟨l⟩⟩, ht⟩ := t
  unfold to_owned
  simp only
  split
  · rw [Result.ok.injEq]
    constructor
    · intro h
      cases h
      rfl
    · intro h
      subst h
      rfl
  · rename_i hv
    simp only [fail_not_ok, false_iff]
    intro heq
    exact hv (heq ▸ ht)

/-- On `toStr t`, the slice of the UTF-8 bytes of a string `t`, the call returns `t`. Every string
literal of the extracted code has this form. -/
theorem to_owned_toStr (t : String) (h : t.toByteArray.size ≤ U32.max) :
    to_owned (toStr t h) = ok t := by
  rw [to_owned_eq_ok_iff]
  unfold toStr
  rw [Slice.from_val, List.map_map]
  conv_rhs => rw [← List.map_id t.toByteArray.toList]
  apply List.map_congr_left
  intro x _
  change UInt8.ofNat x.toNat = x
  simp

/-- On the single byte `0xFF`, which is not valid UTF-8, the call panics. -/
theorem to_owned_invalid :
    to_owned (Slice.from [0xFF#u8] (by scalar_tac)) = fail .panic := by
  unfold to_owned
  have h : ¬ (⟨⟨[0xFF#u8].map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8 := by
    rw [← ByteArray.validateUTF8_eq_false_iff]
    decide
  rw [Slice.from_val]
  exact dite_eq_right_iff.mpr fun h' => absurd h' h

/-- The call does not return on every `Str`: it panics on the byte `0xFF`. -/
theorem not_to_owned_total : ¬ ∀ s : Str, ∃ t, to_owned s = ok t := by
  intro hall
  obtain ⟨t, ht⟩ := hall (Slice.from [0xFF#u8] (by scalar_tac))
  rw [to_owned_invalid] at ht
  simp at ht

example : to_owned (toStr "missing pq ciphertext") = ok "missing pq ciphertext" :=
  to_owned_toStr _ _

/-- Weakest-precondition specification for `<str as ToOwned>::to_owned` on `toStr t`: the call
succeeds and returns `t`. -/
@[step]
theorem to_owned_toStr_spec (t : String) (h : t.toByteArray.size ≤ U32.max) :
    to_owned (toStr t h) ⦃ s => s = t ⦄ := by
  rw [to_owned_toStr, WP.spec_ok]

end Str.Insts.AllocBorrowToOwnedString
