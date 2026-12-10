/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness

/-!
# Correctness of PQXDH with fewer premises on libsignal's own code

This file states the three correctness theorems of `Protocols/PQXDH/Correctness.lean`,
`pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted` and
`sessionSetup_returnsSessions`, with the same conclusions and fewer premises on libsignal's own
code. Their proofs are stubs.

Against the theorems of the same names in `Protocols.PQXDH`, the premises change as follows:

* `CoreContracts` is removed. Of its fields, the theorems keep `AgreementDerived` and
  `DerivedCanonical` as two separate premises. The proofs in `Protocols.PQXDH` do not use
  `AgreementTotal`, `TorsionFreeTotal` or `KyberEncapsBadLength`. Because `encapsulate` and
  `decapsulate` of `kem::kyber1024::Parameters` now have extracted Lean bodies, the theorems
  replace `KyberEncapsBackend` and `KyberDecaps` with the six contracts on `libcrux-ml-kem` 0.0.10
  in `Protocols/PQXDH/Contracts.lean`. Below, `kyberEncapsBackend_of_libcrux` and
  `kyberDecaps_of_libcrux` prove the two wrapper statements from those six contracts.
  `ToOwnedTotal` is removed with no replacement premise. Below, `strToOwnedUtf8` models
  `str::to_owned` by decoding UTF-8.
* The two premises asserting that the account check returns are removed. In their place, the
  theorems take `UuidTryParseTotal`, a contract on `uuid` 1.23.4, and `AddressFitsInMemory` for
  each of the two addresses.
* Every other premise remains, the HKDF contract `hH` included.

The UTF-8 model `strToOwnedUtf8` is stated here but not installed: the extraction still declares
`Str.Insts.AllocBorrowToOwnedString.to_owned` without a body. If `strToOwnedUtf8` were installed in
its place, `ToOwnedTotal` would be false (`not_strToOwnedUtf8_total`), and so would
`CoreContracts`, a premise of the theorems in `Protocols/PQXDH/Correctness.lean` and
`Protocols/PQXDH/Security.lean`.

The section `Fixtures` proves properties of the new definitions and the extracted Kyber wrappers:

* The UTF-8 model returns the corresponding string on every string literal and panics on a byte
  slice that is not valid UTF-8.
* The premise `AddressFitsInMemory` accepts names of 36, 40 and 2 bytes and rejects names of more
  than `Usize.max` bytes, including one name with at most `Usize.max` characters. Because
  `DeviceId` wraps an opaque `NonZero`, this file constructs no address. Each address fixture is
  therefore stated for every supplied `d : DeviceId`.
* For the Kyber wrappers, the fixtures establish the order of the checks, the branches of
  decapsulation, and the method, count, order and truncation of the 32 randomness draws. The
  wrapper statements `KyberEncapsBackend` and `KyberDecaps` follow from the six libcrux contracts.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std Result
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH.Reduced

variable {Rand Msg C IdC IdK : Type}

/-- A model of `<str as ToOwned>::to_owned` that decodes the input bytes as UTF-8. It returns the
Lean string with those bytes when they are valid UTF-8, and panics otherwise.

Rust's `to_owned` on a `&str` copies the bytes into a new `String` and fails only on allocation
failure (`alloc/src/str.rs:251-254` of the `nightly-2026-09-17` library source:
`String::from_utf8_unchecked(self.as_bytes().to_owned())`). A Rust `&str` is valid UTF-8. In the
Aeneas library, `Str` is `Slice U8` with no UTF-8 invariant (`Aeneas/Std/StringDef.lean:8`). By
contrast, a Lean `String` pairs a byte array with a proof that its bytes are valid UTF-8
(`Init/Prelude.lean:3681-3687` of Lean 4.35.0). On every input that a Rust `&str` can hold, the
model therefore returns the string with the same bytes. A byte slice that is not valid UTF-8 has no
successful string result, so the model panics on it (`strToOwnedUtf8_invalid`).

The honest run evaluates `to_owned` once, on `"missing pq ciphertext"` in
`session_core::required_kyber_ciphertext` (`rust/protocol/src/session_core.rs:194-205` in the
patched copy), because `ok_or` evaluates its argument eagerly. The call on
`"incoming base key is invalid"` in `pqxdh_accept` (`rust/protocol/src/pqxdh.rs:331` in the
committed tree, `:342` in the patched copy) lies in the rejection branch. Honest runs do not take
that branch, because derived keys pass `is_canonical`. The lemma `strToOwnedUtf8_toStr` gives the
result on every literal. -/
def strToOwnedUtf8 (s : Str) : Result String :=
  match String.fromUTF8? (ByteArray.mk (s.val.map (·.val.toUInt8)).toArray) with
  | some t => .ok t
  | none => .fail .panic

open libsignal_protocol.state in
/-- **Key agreement of PQXDH on the extracted callers' steps, with fewer premises on libsignal's
own code.** The conclusion matches `Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted`: for all
timestamps `tsS` and `tsK`, both callers return keys with probability `1` in one honest run on the
extracted entry points, and with probability at least `1 - δ` their joint key records agree and the
chain index is `0`. The code premises are the two curve25519 contracts `AgreementDerived` and
`DerivedCanonical`, the signature and key-generation contracts, the HKDF contract for some MAC
interface `H`, the six contracts on `libcrux-ml-kem` and `UuidTryParseTotal`. The remaining
premises are the honest-input premises from `Protocols.PQXDH`, `AddressFitsInMemory` for both
addresses and the bound `δ` on the Kyber correctness error after key generation. The proof is a
stub. -/
theorem pqxdh_keyAgreement_correct_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := by
  sorry

open libsignal_protocol.state in
/-- **Correctness of the first message of PQXDH on the extracted callers' steps, with fewer
premises on libsignal's own code.** The conclusion matches
`Protocols.PQXDH.pqxdh_correct_extracted`: for all timestamps `tsS` and `tsK` and every plaintext
`m`, in one honest run on the extracted entry points followed by the first message, Bob decrypts
`m`, the two joint key records agree and the chain index is `0`, with probability at least
`1 - δ`. The premises are those of `pqxdh_keyAgreement_correct_extracted` in this namespace,
together with perfect correctness of `P.aead`. The proof is a stub. -/
theorem pqxdh_correct_extracted [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} := by
  sorry

open libsignal_protocol.state in
/-- **Both session set-ups return sessions, with fewer premises on libsignal's own code.** The
conclusion matches `Protocols.PQXDH.sessionSetup_returnsSessions`: `sessionSetupExp` returns `true`
with probability `1`. Relative to `pqxdh_keyAgreement_correct_extracted` in this namespace, the
premises replace the 96-byte HKDF contract with the RFC 5869 contract `HkdfSha256RfcContract H`,
drop the Kyber bound `δ`, and add the assumption `InitialStateContract` on `spqr::initial_state`.
The proof is a stub. -/
theorem sessionSetup_returnsSessions (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hInit : InitialStateContract) :
    rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c tsS tsK) {true} = 1 := by
  sorry

section Fixtures

open kem.kyber1024.ParametersParameters.encapsulate
open kem.kyber1024.ParametersParameters.decapsulate

/-! ### The UTF-8 model of `str::to_owned` -/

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

/-- The bytes of `toStr t` are the UTF-8 bytes of `t`. -/
private theorem bytes_toStr (t : String) (h : t.toByteArray.size ≤ U32.max) :
    ByteArray.mk ((toStr t h).val.map (·.val.toUInt8)).toArray = t.toByteArray := by
  have hv : (toStr t h).val.map (·.val.toUInt8) = t.toByteArray.toList := by
    unfold toStr
    rw [Slice.from_val, List.map_map]
    conv_rhs => rw [← List.map_id t.toByteArray.toList]
    apply List.map_congr_left
    intro x _
    change (x.toNat).toUInt8 = x
    simp [Nat.toUInt8]
  rw [hv, byteArray_toList_eq]

/-- On `toStr t` for any string `t` within the `U32.max` byte limit, `strToOwnedUtf8` returns
`t`. -/
theorem strToOwnedUtf8_toStr (t : String) (h : t.toByteArray.size ≤ U32.max) :
    strToOwnedUtf8 (toStr t h) = .ok t := by
  unfold strToOwnedUtf8
  rw [bytes_toStr, String.fromUTF8?, dite_eq_left_of_eq_true (eq_true t.isValidUTF8)]
  rfl

example : strToOwnedUtf8 (toStr "missing pq ciphertext") = .ok "missing pq ciphertext" :=
  strToOwnedUtf8_toStr _ _

example : strToOwnedUtf8 (toStr "incoming base key is invalid") =
    .ok "incoming base key is invalid" :=
  strToOwnedUtf8_toStr _ _

example : strToOwnedUtf8 (toStr "héllo ∀") = .ok "héllo ∀" :=
  strToOwnedUtf8_toStr _ _

/-- On the single byte `0xFF`, which is not valid UTF-8, `strToOwnedUtf8` panics. -/
theorem strToOwnedUtf8_invalid :
    strToOwnedUtf8 (Slice.from [0xFF#u8] (by scalar_tac)) = .fail .panic := by
  unfold strToOwnedUtf8
  have h : ¬ (ByteArray.mk ([0xFF#u8].map (·.val.toUInt8)).toArray).IsValidUTF8 := by
    rw [← ByteArray.validateUTF8_eq_false_iff]
    decide
  rw [Slice.from_val, String.fromUTF8?, dite_eq_right_of_eq_false (eq_false h)]

/-- `strToOwnedUtf8` does not return on every `Str`. If it were installed as the body of
`to_owned`, `ToOwnedTotal` would be false. -/
theorem not_strToOwnedUtf8_total : ¬ ∀ s : Str, ∃ t, strToOwnedUtf8 s = .ok t := by
  intro hall
  obtain ⟨t, ht⟩ := hall (Slice.from [0xFF#u8] (by scalar_tac))
  rw [strToOwnedUtf8_invalid] at ht
  simp at ht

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

/-- `to_vec` on a byte slice `s` returns a vector whose underlying slice is `s`. -/
private theorem to_vec_u8 (s : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok { slice := s } := by
  have h := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
  cases hr : alloc.slice.Slice.to_vec core.clone.CloneU8 s with
  | ret v =>
    rw [hr] at h
    have h' : s = v.slice := (Aeneas.Std.WP.spec_ok v).mp h
    rw [h']
  | vis e k => rw [hr] at h; exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim
  | div => rw [hr] at h; exact (Aeneas.Std.WP.spec_div.mp h).elim

/-- Encapsulation on a key whose length is not 1568 bytes returns `BadKEMKeyLength` and the
unchanged generator state, for every generator. This proves `KyberEncapsBadLength` from the error
direction of `LibcruxPublicKeyTryFrom` alone. -/
theorem kyberEncapsBadLength_of_libcrux (hPkFrom : LibcruxPublicKeyTryFrom) :
    KyberEncapsBadLength := by
  intro R crng key r hlen
  have h := (hPkFrom key.data).2 hlen
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, h,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorBadKEMKeyLength.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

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

/-- The randomness loop of encapsulation preserves an invariant `I` indexed by the number of bytes
written. Suppose that for every `i < e`, whenever `I i r a` holds, `next_u32 r` returns a draw `x`
and state `r'` such that `I (i + 1) r' (a.set i (UScalar.cast .U8 x))` holds. Then from `s ≤ e`
with `I s r a`, the loop over `[s, e)` returns a state and array that satisfy `I e`. -/
theorem encapsulate_loop_inv {R : Type} (crng : rand_core_1.CryptoRng R) (e : Usize)
    (he : e.val ≤ 32) (I : Nat → R → Array U8 32#usize → Prop)
    (hstep : ∀ (i : Usize) (r : R) (a : Array U8 32#usize), i.val < e.val → I i.val r a →
      crng.RngCoreInst.next_u32 r ⦃ x r' => I (i.val + 1) r' (a.set i (UScalar.cast .U8 x)) ⦄)
    (s : Usize) (r : R) (a : Array U8 32#usize) (hs : s.val ≤ e.val) (hI : I s.val r a) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop crng
      { start := s, «end» := e } r a ⦃ r' a' => I e.val r' a' ⦄ := by
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop
  apply loop.spec_decr_nat (measure := fun x => x.1.end.val - x.1.start.val)
    (inv := fun x => x.1.end = e ∧ x.1.start.val ≤ e.val ∧ I x.1.start.val x.2.1 x.2.2)
  · rintro ⟨it, r, a⟩ ⟨hend, hle, hI⟩
    subst hend
    dsimp only at hI hle he hs hstep ⊢
    unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop.body
    by_cases hlt : it.start.val < it.end.val
    · obtain ⟨⟨o, it'⟩, hnext, ho, hs', he'⟩ := exists_ok_of_spec
        (core.iter.range.IteratorRange.next_UScalar_some_spec (ty := .Usize)
          (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
          (fun _ => rfl) (fun _ _ => rfl) it hlt)
      subst ho
      obtain ⟨⟨x, r'⟩, hdraw, hpost⟩ := exists_ok_of_spec (hstep it.start r a hlt hI)
      have hupd : a.update it.start (UScalar.cast .U8 x) =
          ok (a.set it.start (UScalar.cast .U8 x)) := by
        have := Array.update_spec a it.start (UScalar.cast .U8 x) (by scalar_tac)
        obtain ⟨v, hv, rfl⟩ := exists_ok_of_spec this
        exact hv
      simp only [WP.uncurry'] at hpost
      simp [hnext, hdraw, lift, hupd, he', hs', hpost]
      omega
    · obtain ⟨⟨o, it'⟩, hnext, ho, hit⟩ := exists_ok_of_spec
        (core.iter.range.IteratorRange.next_UScalar_none_spec (ty := .Usize)
          (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
          (fun _ _ => rfl) it (by omega))
      have hse : it.start.val = it.end.val := by omega
      subst ho hit
      simpa [hnext, hse] using hI
  · exact ⟨rfl, hs, hI⟩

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

/-- On a 1568-byte key with a generator total on `Dom` and an initial state in `Dom`, encapsulation
returns a 32-byte shared secret, a 1568-byte ciphertext (in that order), and a new state in `Dom`.
This proves `KyberEncapsBackend` from the success direction of `LibcruxPublicKeyTryFrom`,
`LibcruxKyberEncapsTotal` and `LibcruxCiphertextAsRef`. The draws use the `next_u32` clause of
`RngTotal`. -/
theorem kyberEncapsBackend_of_libcrux (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEnc : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef) : KyberEncapsBackend := by
  intro R crng Dom hRng key r hlen hr
  obtain ⟨pk, hpk⟩ := (hPkFrom key.data).1 hlen
  have hloop := encapsulate_loop_inv crng
    (Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8))) (by simp)
    (fun _ r _ => Dom r) (fun _ r _ _ hr => (hRng r hr).1) 0#usize r (Array.repeat 32#usize 0#u8)
    (by simp) hr
  obtain ⟨⟨r1, rnd⟩, hl, hd⟩ := exists_ok_of_spec hloop
  simp only [WP.uncurry'_pair] at hd
  obtain ⟨ct, ss, he⟩ := hEnc pk rnd
  obtain ⟨s, hs, hslen⟩ := hCtRef ct
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
  simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hpk,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, lift, hl, he,
    Array.Insts.CoreConvertAsRefSlice.as_ref, to_vec_u8, alloc.vec.FromBoxSliceVec.from, hs,
    hslen, hd]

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

/-- Decapsulation matches the three branches of `KyberDecaps`. This proves `KyberDecaps` from
`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom` and `LibcruxKyberDecapsTotal`. -/
theorem kyberDecaps_of_libcrux (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hDec : LibcruxKyberDecapsTotal) : KyberDecaps := by
  intro sk ct
  unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate
  by_cases hs : sk.data.length = 3168
  · obtain ⟨skv, hskv⟩ := (hSkFrom sk.data).1 hs
    by_cases hc : ct.length = 1568
    · obtain ⟨ctv, hctv⟩ := (hCtFrom ct).1 hc
      obtain ⟨ss, hss⟩ := hDec skv ctv
      simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv, hctv, hss,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        Array.Insts.CoreConvertAsRefSlice.as_ref, to_vec_u8,
        alloc.vec.FromBoxSliceVec.from, hs, hc]
    · have hctv := (hCtFrom ct).2 hc
      simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv, hctv,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorDecapsulateError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hs, hc]
  · have hskv := (hSkFrom sk.data).2 hs
    simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hskv,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorDecapsulateError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hs]

end Fixtures

end Protocols.PQXDH.Reduced
