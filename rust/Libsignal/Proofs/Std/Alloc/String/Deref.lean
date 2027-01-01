/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Alloc.Str.ToOwned
import Libsignal.Proofs.Std.Core.Str.Len

/-! # Spec theorems for `<String as Deref>::deref`

`alloc.string.String.Insts.CoreOpsDerefDerefStr.deref` is the Lean model of
`<String as Deref<Target = str>>::deref` in `Core/FunsExternal.lean`. Rust views the bytes of the
string as a `&str`. In Aeneas, `Str` is `Slice U8`, which holds at most `Usize.max` bytes, while a
Lean `String` has no bound on its length. The model returns the slice of the UTF-8 bytes of the
string when they fit and panics otherwise; no Rust `String` reaches the panic.

The model is a modelling choice that is trusted, not verified: no Lean proof connects it to the
Rust source. The theorems below are properties of the model. `deref_spec` gives the result when
the bytes fit, and `deref_overflow` the panic when they do not. `deref_toStr` states that on a
string with at most `U32.max` bytes, the call returns the slice that `toStr` builds for a string
literal. `to_owned_deref` closes the round trip with `<str as ToOwned>::to_owned`: the slice
converts back to the same string. `deref_isValidUTF8` records that the bytes of the slice are
valid UTF-8, and `deref_len` that `str::len` of the slice is the number of UTF-8 bytes of the
string.

**Source**: `library/alloc/src/string.rs`, lines 2892-2898 (`Deref for String`) and 1073-1077
(`String::as_str`), rustc 1.100.0-nightly (923c95cdf 2026-09-16), the `rust_channel` of the
pinned Aeneas release in `rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std Result

namespace alloc.string.String.Insts.CoreOpsDerefDerefStr

/-
natural language description:

• Returns the slice of the UTF-8 bytes of the string when there are at most `Usize.max` of them;
  otherwise panics.

natural language specs:

• When the string has at most `Usize.max` UTF-8 bytes, the call returns a slice of these bytes.
• When it has more, the call panics.
• On a string with at most `U32.max` bytes, the call returns `toStr` of the string.
• `to_owned` of the returned slice is the string again.
• The bytes of the returned slice are valid UTF-8.
• `str::len` of the returned slice is the number of UTF-8 bytes of the string.
-/

/-- Converting each byte to its natural number and back gives the byte. -/
private theorem map_bytes (l : List UInt8) :
    (l.map (fun x : UInt8 => (⟨x.toNat, by
        cases x; simp only [UInt8.toNat_ofBitVec, UScalarTy.U8_numBits_eq, Nat.reducePow];
        omega⟩ : Std.U8))).map (fun b => UInt8.ofNat b.val) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x _
  change UInt8.ofNat x.toNat = x
  simp

/-- **Spec theorem for `<String as Deref>::deref`**: when the string has at most `Usize.max`
UTF-8 bytes, the call returns a slice of these bytes. -/
theorem deref_spec (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    ∃ x, deref s = ok x ∧ x.length = s.utf8ByteSize ∧
      x.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList := by
  simp only [deref, h, _root_.dite_true]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [Slice.length, Slice.from_val, List.length_map]
    rw [ByteArray.length_toList]
    rfl
  · rw [Slice.from_val]
    exact map_bytes _

/-- **Spec theorem for `<String as Deref>::deref`**: when the string has more than `Usize.max`
UTF-8 bytes, no slice holds them, and the call panics. -/
theorem deref_overflow (s : String) (h : Usize.max < s.utf8ByteSize) :
    deref s = fail .panic := by
  simp only [deref, show ¬ s.utf8ByteSize ≤ Usize.max by omega, _root_.dite_false]

/-- On a string with at most `U32.max` bytes, such as a string literal, the call returns the
slice that `toStr` builds. -/
theorem deref_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    deref s = ok (toStr s h) := by
  have h' : s.utf8ByteSize ≤ Usize.max := h.trans (by scalar_tac)
  simp only [deref, h', _root_.dite_true]
  rfl

/-- `<str as ToOwned>::to_owned` of the slice that the call returns is the string again. -/
theorem to_owned_deref (s : String) (x : Str) (hx : deref s = ok x) :
    Str.Insts.AllocBorrowToOwnedString.to_owned x = ok s := by
  by_cases h : s.utf8ByteSize ≤ Usize.max
  · obtain ⟨y, hy, _, hbytes⟩ := deref_spec s h
    rw [hx, Result.ok.injEq] at hy
    subst hy
    exact (Str.Insts.AllocBorrowToOwnedString.to_owned_eq_ok_iff _ _).2 hbytes
  · rw [deref_overflow s (by omega)] at hx
    exact absurd hx fail_not_ok

/-- The bytes of the slice that the call returns are valid UTF-8. -/
theorem deref_isValidUTF8 (s : String) (x : Str) (hx : deref s = ok x) :
    (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8 := by
  have h := to_owned_deref s x hx
  unfold Str.Insts.AllocBorrowToOwnedString.to_owned at h
  simp only at h
  split at h
  · assumption
  · exact absurd h fail_not_ok

/-- `str::len` of the slice that the call returns is the number of UTF-8 bytes of the string. -/
theorem deref_len (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    ∃ x n, deref s = ok x ∧ core.str.Str.len x = ok n ∧ n.val = s.utf8ByteSize := by
  obtain ⟨x, hx, hlen, _⟩ := deref_spec s h
  obtain ⟨n, hn, hnv⟩ := core.str.Str.len_spec x
  exact ⟨x, n, hx, hn, hnv.trans hlen⟩

example : deref "PNI:" = ok (toStr "PNI:") := deref_toStr _ _

/-- Weakest-precondition specification for `<String as Deref>::deref`: when `s` has at most
`Usize.max` UTF-8 bytes, the call succeeds and returns a slice of those bytes. -/
@[step]
theorem deref_step_spec (s : String) (h : s.utf8ByteSize ≤ Usize.max) :
    deref s ⦃ x =>
      x.length = s.utf8ByteSize ∧
      x.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList ⦄ := by
  obtain ⟨x, hx, hlen, hbytes⟩ := deref_spec s h
  rw [hx, WP.spec_ok]
  exact ⟨hlen, hbytes⟩

end alloc.string.String.Insts.CoreOpsDerefDerefStr
