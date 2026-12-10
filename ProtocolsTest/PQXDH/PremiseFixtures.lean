/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Std.Alloc.Str.ToOwned
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.Specs.AxiomSets

/-!
# Fixtures for the premises of the correctness theorems on the extracted code

The correctness theorems `pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted` and
`sessionSetup_returnsSessions` of `Protocols/PQXDH/Correctness.lean` take the six contracts on
`libcrux-ml-kem`, the contract `UuidTryParseTotal` and the premise `AddressFitsInMemory` for each of
the two addresses. They take no premise on `str::to_owned`. These fixtures exercise the definitions
behind those premises and the extracted Kyber wrappers:

* `str::to_owned` returns the corresponding string on every string literal and panics on a byte
  slice that is not valid UTF-8.
* The premise `AddressFitsInMemory` accepts names of 36, 40 and 2 bytes and rejects names of more
  than `Usize.max` bytes, including one name with at most `Usize.max` characters. Because
  `DeviceId` wraps an opaque `NonZero`, this file constructs no address. Each address fixture is
  therefore stated for every supplied `d : DeviceId`.
* For the Kyber wrappers, the fixtures establish the order of the checks, the branches of
  decapsulation, and the method, count, order and truncation of the 32 randomness draws. The
  wrapper statements themselves are proved in `Protocols/PQXDH/Correctness/KyberWrappers.lean`.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH

open kem.kyber1024.ParametersParameters.encapsulate
open kem.kyber1024.ParametersParameters.decapsulate

/-! ### `str::to_owned` on string literals -/

/-! The honest run evaluates `to_owned` once, on `"missing pq ciphertext"` in
`session_core::required_kyber_ciphertext` (`rust/protocol/src/session_core.rs:194-205` in the
patched copy), because `ok_or` evaluates its argument eagerly. The call on
`"incoming base key is invalid"` in `pqxdh_accept` (`rust/protocol/src/pqxdh.rs:331` in the
committed tree, `:342` in the patched copy) lies in the rejection branch, which honest runs do not
take. -/

example : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") =
    .ok "missing pq ciphertext" :=
  Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _

example : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "incoming base key is invalid") =
    .ok "incoming base key is invalid" :=
  Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _

example : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "héllo ∀") = .ok "héllo ∀" :=
  Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _

example : Str.Insts.AllocBorrowToOwnedString.to_owned (Slice.from [0xFF#u8] (by scalar_tac)) =
    .fail .panic :=
  Str.Insts.AllocBorrowToOwnedString.to_owned_invalid

/-! ### Address names that fit in memory -/

/-! The device-identifier type `DeviceId` wraps an opaque `NonZero`, so this file constructs no
address. Each fixture below is stated for every supplied `d : DeviceId` and shows which names
`AddressFitsInMemory` accepts or rejects regardless of `d`. -/

/-- A string of `n` copies of `'a'` has `n` UTF-8 bytes. -/
private theorem utf8ByteSize_replicate_a (n : Nat) :
    (String.ofList (List.replicate n 'a')).utf8ByteSize = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', String.ofList_append, String.utf8ByteSize_append, ih]
    have h : (String.ofList ['a']).utf8ByteSize = 1 := by decide
    rw [h]

/-- A string of `n` copies of `'é'` has `n` characters. -/
private theorem length_replicate_e (n : Nat) :
    (String.ofList (List.replicate n 'é')).length = n := by
  simp

/-- A string of `n` copies of `'é'` has `2 * n` UTF-8 bytes. -/
private theorem utf8ByteSize_replicate_e (n : Nat) :
    (String.ofList (List.replicate n 'é')).utf8ByteSize = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', String.ofList_append, String.utf8ByteSize_append, ih]
    have h : (String.ofList ['é']).utf8ByteSize = 2 := by decide
    rw [h]
    omega

/-- An address whose name is a 36-byte hyphenated UUID fits in memory. -/
example (d : libsignal_core.address.DeviceId) :
    AddressFitsInMemory ⟨"9d0652a3-dcc3-4d11-975f-74d61598733f", d⟩ := by
  unfold AddressFitsInMemory
  have h : ("9d0652a3-dcc3-4d11-975f-74d61598733f" : String).utf8ByteSize = 36 := by decide
  rw [h]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac

/-- An address whose name is a 40-byte hyphenated UUID with the prefix `PNI:` fits in memory. -/
example (d : libsignal_core.address.DeviceId) :
    AddressFitsInMemory ⟨"PNI:9d0652a3-dcc3-4d11-975f-74d61598733f", d⟩ := by
  unfold AddressFitsInMemory
  have h : ("PNI:9d0652a3-dcc3-4d11-975f-74d61598733f" : String).utf8ByteSize = 40 := by decide
  rw [h]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac

/-- Byte count and character count can differ: `"é"` has one character and two UTF-8 bytes. The
next fixtures use this to show that `AddressFitsInMemory` counts bytes. -/
example : ("é" : String).utf8ByteSize = 2 ∧ ("é" : String).length = 1 := by decide

example (d : libsignal_core.address.DeviceId) : AddressFitsInMemory ⟨"é", d⟩ := by
  unfold AddressFitsInMemory
  have h : ("é" : String).utf8ByteSize = 2 := by decide
  rw [h]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac

/-- A name of at most `U32.max` bytes fits in memory on every target. -/
theorem addressFitsInMemory_of_le_u32 (a : libsignal_core.address.ProtocolAddress)
    (h : a.name.utf8ByteSize ≤ U32.max) : AddressFitsInMemory a := by
  unfold AddressFitsInMemory
  rcases Usize.bounds_eq with h' | h'
  · rw [h']; exact h
  · rw [h']; exact h.trans (by simp only [U32.max, U64.max]; scalar_tac)

/-- Some Lean strings are too long to fit in memory as an address name, so `AddressFitsInMemory` is
not `True`. -/
theorem exists_not_addressFitsInMemory (d : libsignal_core.address.DeviceId) :
    ∃ n : String, ¬ AddressFitsInMemory ⟨n, d⟩ :=
  ⟨String.ofList (List.replicate (Usize.max + 1) 'a'), by
    unfold AddressFitsInMemory
    simp only [utf8ByteSize_replicate_a]
    omega⟩

/-- `AddressFitsInMemory` counts bytes, not characters. The string of `Usize.max / 2 + 1` copies of
`'é'` has at most `Usize.max` characters and `2 * (Usize.max / 2 + 1)` bytes, which exceeds
`Usize.max`. A bound of `Usize.max` on character count would accept this name, whereas
`AddressFitsInMemory` rejects it for every device identifier `d`. -/
theorem exists_name_within_char_bound_not_addressFitsInMemory :
    ∃ s : String, s.length = Usize.max / 2 + 1 ∧ s.length ≤ Usize.max ∧
      s.utf8ByteSize = 2 * (Usize.max / 2 + 1) ∧ Usize.max < s.utf8ByteSize ∧
      ∀ d : libsignal_core.address.DeviceId, ¬ AddressFitsInMemory ⟨s, d⟩ := by
  have hpos : 1 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac
  refine ⟨String.ofList (List.replicate (Usize.max / 2 + 1) 'é'), length_replicate_e _, ?_,
    utf8ByteSize_replicate_e _, ?_, ?_⟩
  · rw [length_replicate_e]; omega
  · rw [utf8ByteSize_replicate_e]; omega
  · intro d
    unfold AddressFitsInMemory
    simp only [utf8ByteSize_replicate_e]
    omega


/-! ### The extracted Kyber1024 wrappers -/

/-- A generator on `Unit` whose three methods diverge. -/
def divergingRng : rand_core_1.CryptoRng Unit where
  RngCoreInst :=
    { next_u32 := fun _ => .div, next_u64 := fun _ => .div, fill_bytes := fun _ _ => .div }

/-- Encapsulation on the empty key returns the error even with a generator that diverges on every
call: it checks the key length before it draws any randomness. -/
example (hPkFrom : LibcruxPublicKeyTryFrom) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate divergingRng
      { data := Slice.from [] (by scalar_tac), kind := () } () = .ok (.Err (), ()) :=
  kyberEncapsBadLength_of_libcrux hPkFrom divergingRng _ () (by simp)

/-- A deterministic generator on `Nat`: in state `n`, `next_u32` returns `256 + n` and advances the
state to `n + 1`. Both `next_u64` and `fill_bytes` diverge, so any run that calls either has no
result. -/
def counterRng : rand_core_1.CryptoRng Nat where
  RngCoreInst :=
    { next_u32 := fun n => .ok (⟨BitVec.ofNat 32 (256 + n)⟩, n + 1)
      next_u64 := fun _ => .div
      fill_bytes := fun _ _ => .div }

/-- Writing `k` at index `k` of `[0, …, k - 1, f, …, f]` yields `[0, …, k, f, …, f]`. -/
private theorem trace_list (f k : Nat) (hk : k < 32) :
    (List.range k ++ List.replicate (32 - k) f).set k k =
      List.range (k + 1) ++ List.replicate (32 - (k + 1)) f := by
  obtain ⟨m, hm⟩ : ∃ m, 32 - k = m + 1 := ⟨31 - k, by omega⟩
  rw [hm, List.replicate_succ, List.set_append_right _ _ (by simp), List.length_range,
    Nat.sub_self, List.set_cons_zero, List.range_succ, List.append_assoc,
    show 32 - (k + 1) = m by omega]
  rfl

/-- The randomness loop of encapsulation, when run with `counterRng` from state `0` on an array of
`0xFF` bytes, ends in state `32` with the bytes `0, 1, …, 31` (the low bytes of the draws
`256, …, 287`). The write order comes from the range traversal `0..32` and the invariant
`encapsulate_loop_inv`. This fixture checks four further properties of the extracted loop:

* it draws via `next_u32`, because any call to `next_u64` or `fill_bytes` diverges;
* it makes exactly 32 draws, because the final state is `32`;
* it overwrites every slot, including index `0`, because `0xFF` is not among `0, …, 31`;
* it keeps the low byte of each draw, so the draw `256 + i` gives the byte `i`.

In `rand` 0.9.4, `random::<[u8; 32]>()` fills the array in ascending index order with
`next_u32() as u8`. -/
theorem encapsulate_loop_trace_fixture :
    ∃ rnd, kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop
        counterRng { start := 0#usize, «end» := 32#usize } 0 (Array.repeat 32#usize 0xFF#u8) =
      .ok (32, rnd) ∧ rnd.val.map (·.val) = List.range 32 := by
  have h := encapsulate_loop_inv counterRng 32#usize (by simp)
    (fun k r a => r = k ∧ a.val.map (·.val) = List.range k ++ List.replicate (32 - k) 255)
    (by
      rintro i r a hi ⟨rfl, ha⟩
      simp only [counterRng, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨trivial, ?_⟩
      have hi' : i.val < 32 := by simpa using hi
      rw [Array.set_val_eq, List.map_set, ha, UScalar.cast_val_eq]
      have hb : (⟨BitVec.ofNat 32 (256 + i.val)⟩ : U32).val % 2 ^ UScalarTy.U8.numBits =
          i.val := by
        change (BitVec.ofNat 32 (256 + i.val)).toNat % 2 ^ 8 = i.val
        rw [BitVec.toNat_ofNat]
        omega
      rw [hb, trace_list _ _ hi'])
    0#usize 0 (Array.repeat 32#usize 0xFF#u8) (by simp) (by simp)
  obtain ⟨⟨r, rnd⟩, heq, hr, hrnd⟩ := exists_ok_of_spec h
  refine ⟨rnd, ?_, ?_⟩
  · have hr' : r = 32 := by simpa using hr
    rw [heq, hr']
  · simpa using hrnd

/-- On the empty secret key and the empty ciphertext, decapsulation returns `BadKeyLength`, because
it checks the key before the ciphertext. The proof uses `LibcruxPrivateKeyTryFrom` alone. -/
theorem decapsulate_badKeyLength_before_badCiphertext (hSkFrom : LibcruxPrivateKeyTryFrom) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
      { data := Slice.from [] (by scalar_tac), kind := () } (Slice.from [] (by scalar_tac)) =
      .ok (.Err .BadKeyLength) := by
  have h := (hSkFrom (Slice.from [] (by scalar_tac))).2 (by simp)
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, h,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorDecapsulateError.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- On a 3168-byte secret key and a ciphertext whose length is not 1568 bytes, decapsulation
returns `BadCiphertext`. -/
private theorem decapsulate_badCiphertext (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (sk : kem.KeyMaterial kem.Secret) (ct : Slice U8)
    (hs : sk.data.length = 3168) (hc : ct.length ≠ 1568) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate sk ct =
      .ok (.Err .BadCiphertext) := by
  obtain ⟨skv, hskv⟩ := (hSkFrom sk.data).1 hs
  have hctv := (hCtFrom ct).2 hc
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv, hctv,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorDecapsulateError.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- On a 3168-byte secret key of zeros and the empty ciphertext, decapsulation returns
`BadCiphertext`. The proof uses the two `try_from` contracts without `LibcruxKyberDecapsTotal`,
because the backend is not called. -/
theorem decapsulate_badCiphertext_fixture (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
      { data := Slice.from (List.replicate 3168 0#u8) (by scalar_tac), kind := () }
      (Slice.from [] (by scalar_tac)) = .ok (.Err .BadCiphertext) :=
  decapsulate_badCiphertext hSkFrom hCtFrom _ _ (by simp) (by simp)

end Protocols.PQXDH

/-! ## Axioms of the fixtures

The fixtures on address names reach the two opaque types behind `NonZero<u8>` through `DeviceId`.
The randomness-loop fixture and the two generators use no leaf of the extraction. The two
decapsulation fixtures reach the libcrux leaves of the extracted `decapsulate`. -/

open Protocols.AxiomSets

/--
info: 'Protocols.PQXDH.addressFitsInMemory_of_le_u32' depends on axioms:
 [propext,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.addressFitsInMemory_of_le_u32

/--
info: 'Protocols.PQXDH.exists_not_addressFitsInMemory' depends on axioms:
 [propext,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.exists_not_addressFitsInMemory

guard_axioms Protocols.PQXDH.exists_name_within_char_bound_not_addressFitsInMemory =
  standardNonZeroAxioms
guard_axioms Protocols.PQXDH.divergingRng = propextQuotSound
guard_axioms Protocols.PQXDH.counterRng = propextQuotSound
guard_axioms Protocols.PQXDH.encapsulate_loop_trace_fixture = standardAxioms

/--
info: 'Protocols.PQXDH.decapsulate_badKeyLength_before_badCiphertext' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.decapsulate_badKeyLength_before_badCiphertext

/--
info: 'Protocols.PQXDH.decapsulate_badCiphertext_fixture' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.decapsulate_badCiphertext_fixture
