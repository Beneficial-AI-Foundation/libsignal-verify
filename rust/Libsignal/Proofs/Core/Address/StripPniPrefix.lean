/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Core.Str.SplitAt

/-! # Spec theorem for `strip_pni_prefix`

`libsignal_core.address.strip_pni_prefix` tests whether the bytes of a `&str` start with `PNI:`.
If they do, it returns the second half of `input.split_at(4)`, and otherwise `None`. The function is
the work-copy form of `input.strip_prefix("PNI:")` in `ServiceId::parse_from_service_id_string`
(the translation patch `core-address-ServiceId-parse_from_service_id_string`).

`str::split_at` panics when its index is not a character boundary. In Aeneas, `Str` is `Slice U8`
with no UTF-8 invariant, so the call can panic on bytes that are not valid UTF-8, such as
`PNI:` followed by a continuation byte. A Rust `&str` holds valid UTF-8, and there the four ASCII
bytes `PNI:` end on a character boundary. `strip_pni_prefix_ok` states that the call returns on
every slice whose bytes are valid UTF-8, the form of the predicate that
`<str as ToOwned>::to_owned` decides. `pni_isUTF8FirstByte` is the fact about UTF-8 behind it.

**Source**: rust/core/src/address.rs, lines 831:0-840:1 of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_core.address

/-
natural language description:

• Reads the bytes of the string. If there are at least four and the first four are `PNI:`, splits
  the string at index 4 and returns the second part; otherwise returns `None`.

natural language specs:

• On a string whose bytes are valid UTF-8, the call returns a value: it does not panic.
-/

/-- In valid UTF-8 whose first four bytes are `PNI:`, the byte at index 4 starts a character. The
four bytes are ASCII, so they are four whole characters, and the next character starts at index 4.
The proof uses Lean's characterisation of valid positions in a string
(`String.Pos.Raw.isValid_iff_isUTF8FirstByte`). -/
theorem pni_isUTF8FirstByte (b : ByteArray) (hv : b.IsValidUTF8) (h4 : 4 < b.size)
    (h0 : b[0] = 80) (h1 : b[1] = 78) (h2 : b[2] = 73) (h3 : b[3] = 58) :
    (b[4]'h4).IsUTF8FirstByte := by
  let s : String := String.ofByteArray b hv
  have hvalid : String.Pos.Raw.IsValid s ⟨4⟩ := by
    rw [String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero]
    refine ⟨?_, ?_⟩
    · simp [String.Pos.Raw.le_iff, s]; omega
    · change (b.extract 0 (0 + 4)).IsValidUTF8
      rw [ByteArray.extract_add_four (by omega)]
      simp only [Nat.zero_add]
      rw [h0, h1, h2, h3, ← ByteArray.validateUTF8_eq_true_iff]
      decide
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte] at hvalid
  rcases hvalid with h | ⟨_, hb⟩
  · exfalso
    have := congrArg String.Pos.Raw.byteIdx h
    simp [s] at this
    omega
  · exact hb

/-- A computation that satisfies a postcondition returns a value. -/
private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = ok v ∧ p v := by
  cases m <;> simp_all

/-- `bind_ok` for a `Str` returned as a byte slice: in Aeneas, `Str` is `Slice U8`. -/
private theorem bind_ok_str {β : Type} (x : Str) (f : Slice Std.U8 → Result β) :
    Std.bind (@ok (Slice Std.U8) x) f = f x :=
  bind_ok x f

/-- **Spec theorem for `strip_pni_prefix`**: on a string whose bytes are valid UTF-8, the call
returns. When the bytes start with `PNI:`, index 4 is a character boundary, so `split_at(4)` does
not panic. -/
theorem strip_pni_prefix_ok (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ∃ o, strip_pni_prefix x = ok o := by
  unfold strip_pni_prefix
  simp only [core.str.Str.as_bytes]
  rw [bind_ok_str]
  simp only [bind_ok, lift, Array.to_slice]
  generalize hp : Slice.from _ _ = p
  have hpval : p.val = [80#u8, 78#u8, 73#u8, 58#u8] := by rw [← hp]; rfl
  have hplen : p.len.val = 4 := by rw [Slice.len_val]; simp [Slice.length, hpval]
  by_cases hge : x.len ≥ p.len
  · have hle : p.len.val ≤ x.length := by
      have := Slice.len_val x; scalar_tac
    simp only [hge, ite_true]
    have hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        x { «end» := p.len } = ok (Slice.from (x.val.take 4)
          (by have := x.property; simp only [List.length_take]; omega)) := by
      have key : ∀ y : Slice Std.U8, p.len.val ≤ y.length →
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
            y { «end» := p.len } = ok (Slice.from (y.val.take 4)
              (by have := y.property; simp only [List.length_take]; omega)) := by
        intro y hy
        rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
        rw [ite_eq_left hy]
        simp [List.slice, hplen]
      exact key x hle
    rw [hidx, bind_ok]
    generalize hs : Slice.from (List.take 4 x.val) _ = s
    have hne : ∀ a b : Std.U8, core.cmp.PartialEqU8.ne a b ⦃ r => r ↔ ¬ a = b ⦄ := by
      intro a b
      simp [liftFun2, core.cmp.impls.PartialEqU8.ne, WP.spec_ok]
    obtain ⟨b, hb, hbiff⟩ :=
      exists_ok_of_spec (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s p hne)
    rw [hb, bind_ok]
    by_cases hbt : b = true
    · have hsp : s = p := hbiff.mp hbt
      have hsval : x.val.take 4 = [80#u8, 78#u8, 73#u8, 58#u8] := by
        rw [← hpval, ← hsp, ← hs, Slice.from_val]
      have hcb : core.str.Str.isCharBoundary x p.len = true := by
        by_cases hx4 : x.length = 4
        · rw [core.str.Str.isCharBoundary_iff]; omega
        · have hlt : p.len.val < x.length := by omega
          apply core.str.Str.isCharBoundary_of_isUTF8FirstByte x p.len hlt
          have hxlen : 4 < x.val.length := by simp only [Slice.length] at hlt; omega
          have hget : ∀ (i : Nat) (hi : i < x.length),
              (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray)[i]'(by
                simp [ByteArray.size, Slice.length] at hi ⊢; omega) =
                UInt8.ofNat (x.val[i]'hi).val := by
            intro i hi
            simp [ByteArray.getElem_eq_getElem_data]
          have h4 : 4 < (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).size := by
            simp [ByteArray.size, Slice.length] at hlt ⊢; omega
          have htake : ∀ (i : Nat) (hi : i < 4), (x.val[i]'(by omega)) =
              [80#u8, 78#u8, 73#u8, 58#u8][i] := by
            intro i hi
            simp only [← hsval, List.getElem_take]
          have := pni_isUTF8FirstByte _ hv h4
            (by rw [hget 0 (by omega), htake 0 (by omega)]; rfl)
            (by rw [hget 1 (by omega), htake 1 (by omega)]; rfl)
            (by rw [hget 2 (by omega), htake 2 (by omega)]; rfl)
            (by rw [hget 3 (by omega), htake 3 (by omega)]; rfl)
          rw [hget 4 (by omega)] at this
          simpa only [hplen] using this
      obtain ⟨a, r, hsplit, -⟩ := core.str.Str.split_at_spec x p.len hcb
      rw [ite_eq_left hbt, hsplit, bind_ok]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right hbt]
      exact ⟨_, rfl⟩
  · rw [ite_eq_right hge]
    exact ⟨_, rfl⟩

/-- Weakest-precondition specification for `strip_pni_prefix`: succeeds on every slice whose
bytes are valid UTF-8. -/
@[step]
theorem strip_pni_prefix_spec (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    strip_pni_prefix x ⦃ _ => True ⦄ := by
  obtain ⟨o, ho⟩ := strip_pni_prefix_ok x hv
  rw [ho, WP.spec_ok]
  trivial

end libsignal_core.address
