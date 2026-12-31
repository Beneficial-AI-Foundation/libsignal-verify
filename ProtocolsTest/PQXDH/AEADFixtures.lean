/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness
import ProtocolsTest.PQXDH.FaithfulnessCorrectness
import Protocols.PQXDH.MessageCipher
import Protocols.PQXDH.MessageCipher.Contracts
import ProtocolsTest.PQXDH.CodeSecurityFixtures

/-!
# Fixtures for the scoped libsignal message cipher and `pqxdh_correct_extracted`

Every theorem and check in this file has zero `sorry` and zero `sorryAx` (every named fixture
theorem is individually checked below via `#guard_msgs in #print axioms`, and live type
compatibility with `pqxdh_correct_extracted` is checked via `#check` rather than an `example`
inheriting deferred `sorryAx`):

1. **Simultaneous primitive consistency model:** proves that the three operation-parameterized
   primitive specifications (`Aes256CbcSpec`, `HmacSha256PartsSpec H`, `HkdfSha256RfcSpec H`)
   agree definitionally with the extracted-code contracts and are simultaneously satisfiable over
   concrete pure Lean toy operations sharing a single MAC interface `H` (`toyHmacSha256`,
   `toyAesEnc`/`toyAesDec` with exact PKCS#7 padding, `toyHmacParts`, and `toyHkdf`).
2. **Concrete toy Encrypt-then-MAC round-trip and negative MAC/padding controls:** proves
   `AEAD.PerfectlyCorrect` for the concrete toy Encrypt-then-MAC cipher built from those toy
   operations, proves `toyAesDec` rejects empty, unaligned, and malformed PKCS#7 ciphertexts as
   well as invalid key/IV lengths, and proves bit-flips in the MAC tag or ciphertext cause
   decryption to fail closed to `none`.
3. **Domain, arithmetic, and inhabited parameters:** witnesses `CipherDomain` at versions 3 and 4,
   explicit `CipherMsg 1024` messages of lengths `0, 1, 15, 16, 17, 1024`, exact
   `"WhisperMessageKeys"` ASCII bytes, all `2^30` slice/allocation/SHA-256 arithmetic
   inequalities, and `Params` backed by `bufParams` carrying `libsignalMessageCipher`.
4. **Positive completion on `callerFirstMessageExp` (`δ ≤ 1 / 8 < 1`):** over an abstract shaped
   KEM key-generation distribution `pqDist` (kept separate from the all-zero shape witness
   `fixturePQ`), connects `libsignalMessageCipher` to `callerFirstMessageExp` through the
   `sorry`-free `pqxdh_correct_extracted_of_aead` and `kyberDeltaAfterGenerate_of_libcrux` under
   abstract `hC : AEAD.PerfectlyCorrect ...` and `LibcruxKyberDeltaCorrect`, proving strictly
   positive delivery probability (`0 < 1 - δ ≤ Pr[true]`).
5. **Associated-data scope and negative controls on `libsignalMessageCipher`:** witnesses that
   `ad.2.2` (`PQPK_B`) is ignored (`rfl`), that an all-`none` cipher fails `AEAD.PerfectlyCorrect`,
   and that MAC rejection, MAC faults, AES errors, prefix capacity overflow, and plaintext length
   overflow (`> maxLen`) all fail closed to `none`.
6. **Replace-list compatibility:** restates the original generic `pqxdh_correct_extracted` type
   verbatim and proves it from `pqxdh_correct_extracted_of_aead`, proves conditional specialization
   from abstract hypotheses (`0 sorryAx`), defines `SpecializedCorrectnessType` and proves its
   application at `bufParams 160` with zero `sorryAx`, and verifies live type unification against
   `pqxdh_correct_extracted` via `#check`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std Result
open libsignal_protocol
open Protocols.Realization
open Protocols.PQXDH
open Protocols.PQXDH.MessageCipher

namespace Protocols.PQXDH.AEADFixtures

/-! ## 1. Concrete toy operations & simultaneous primitive consistency model -/

/-- Exact specification-to-contract specialization identities (`Iff.rfl`). -/
theorem aead_specs_match_contracts :
    (Aes256CbcContract ↔
      Aes256CbcSpec _root_.aes_cbc.aes_256_cbc_encrypt _root_.aes_cbc.aes_256_cbc_decrypt) ∧
    (∀ H : crypto.HmacSha256,
      HmacSha256PartsContract H ↔ HmacSha256PartsSpec H _root_.crypto.hmac_sha256_parts) ∧
    (∀ H : crypto.HmacSha256,
      crypto.HkdfSha256RfcContract H ↔ HkdfSha256RfcSpec H _root_.crypto.hkdf_sha256) :=
  ⟨aes256CbcContract_iff_spec, hmacSha256PartsContract_iff_spec, hkdfSha256RfcContract_iff_spec⟩

/-- `Isize.max ≥ 2^31 - 1` holds on both 32-bit and 64-bit platforms. -/
private theorem isize_max_ge_i32 : (2 ^ 31 - 1 : ℤ) ≤ Isize.max := by
  rcases Isize.bounds_eq with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
    rw [hi] <;> simp only [I32.max_eq, I64.max_eq] <;> omega

/-- `Isize.max ≤ (Usize.max : ℤ)` holds on both 32-bit and 64-bit platforms. -/
private theorem isize_max_le_usize_max : Isize.max ≤ (Usize.max : ℤ) := by
  simp only [Isize.max, Usize.max, Isize.numBits, Usize.numBits]
  cases System.Platform.numBits_eq <;> rename_i h <;> simp [h]

/-- Concrete non-constant MAC interface: XOR-folds `key` and `msg` into a single summary byte and
replicates it to 32 bytes. Sufficient to witness `HmacSha256` and detect single-byte tampering. -/
def toyHmacSha256 : crypto.HmacSha256 where
  mac key msg :=
    let acc := (key ++ msg).foldl (fun a b => a ^^^ b) 0x5A#u8
    List.replicate 32 acc
  mac_length _ _ := List.length_replicate

/-- Concrete pure AES-256-CBC model: identity block cipher with exact PKCS#7 padding (`1..16`
trailing bytes, each equal to the pad length). Rejects wrong key/IV lengths with `.BadKeyOrIv`. -/
def toyAesEnc (ptext key iv : Slice U8) :
    Result (core.result.Result (alloc.vec.Vec U8) signal_crypto.aes_cbc.EncryptionError) :=
  if key.length = 32 ∧ iv.length = 16 then
    let padLen : ℕ := 16 - (ptext.val.length % 16)
    let padByte : U8 := ⟨BitVec.ofNat 8 padLen⟩
    let padded : List U8 := ptext.val ++ List.replicate padLen padByte
    if h : padded.length ≤ Usize.max then
      .ok (.Ok { slice := Slice.from padded h })
    else
      .fail .panic
  else
    .ok (.Err .BadKeyOrIv)

/-- Concrete pure AES-256-CBC decryption model: validates key/IV length, non-empty multiple-of-16
ciphertext length, and exact PKCS#7 trailing pad bytes before unpadding. -/
def toyAesDec (ctext key iv : Slice U8) :
    Result (core.result.Result (alloc.vec.Vec U8) signal_crypto.aes_cbc.DecryptionError) :=
  if key.length = 32 ∧ iv.length = 16 then
    if hNonEmpty : 0 < ctext.val.length ∧ ctext.val.length % 16 = 0 then
      let b : U8 := ctext.val.getLast (List.ne_nil_of_length_pos hNonEmpty.1)
      let p : ℕ := b.val
      if 1 ≤ p ∧ p ≤ 16 ∧ p ≤ ctext.val.length ∧
          ctext.val.drop (ctext.val.length - p) = List.replicate p b then
        let plain : List U8 := ctext.val.take (ctext.val.length - p)
        have hPlain : plain.length ≤ Usize.max := by
          have hle : plain.length ≤ ctext.val.length := by
            simp only [plain, List.length_take]
            omega
          exact hle.trans ctext.property
        .ok (.Ok { slice := Slice.from plain hPlain })
      else
        .ok (.Err (.BadCiphertext (toStr "bad padding")))
    else
      .ok (.Err (.BadCiphertext (toStr "bad length")))
  else
    .ok (.Err .BadKeyOrIv)

/-- Concrete pure multipart HMAC-SHA256 implementation over `H`. -/
def toyHmacParts (H : crypto.HmacSha256) (key : Slice U8) (parts : Slice (Slice U8)) :
    Result (Array U8 32#usize) :=
  .ok (Array.from (n := 32#usize) (H.mac key.val (parts.val.flatMap (·.val))) (H.mac_length _ _))

/-- Concrete pure RFC 5869 HKDF-SHA256 implementation over `H`. -/
def toyHkdf (H : crypto.HmacSha256) (salt : Option (Slice U8)) (ikm info out : Slice U8) :
    Result (core.result.Result Unit hkdf.errors.InvalidLength × Slice U8) :=
  if out.length ≤ 255 * crypto.hashLen then
    let bytes := crypto.hkdfSha256Okm H (salt.map (·.val)) ikm.val info.val out.length
    have hLen : bytes.length ≤ Usize.max := by
      have hEq : bytes.length = out.length := by
        simp only [bytes, crypto.hkdfSha256Okm, crypto.hkdfExpand_length]
      rw [hEq]
      exact out.property
    .ok (.Ok (), Slice.from bytes hLen)
  else
    .ok (.Err (), out)

/-- `toyAesEnc` and `toyAesDec` satisfy `Aes256CbcSpec` (`0 sorryAx`). -/
theorem toyAes_satisfies_spec : Aes256CbcSpec toyAesEnc toyAesDec := by
  intro key iv ptext hkey hiv hbound
  have hUsize : Isize.max ≤ (Usize.max : ℤ) := isize_max_le_usize_max
  let padLen : ℕ := 16 - (ptext.val.length % 16)
  have hpadPos : 1 ≤ padLen := by omega
  have hpadLe : padLen ≤ 16 := by omega
  let padByte : U8 := ⟨BitVec.ofNat 8 padLen⟩
  have hpadVal : padByte.val = padLen := by
    change (BitVec.ofNat 8 padLen).toNat = padLen
    rw [BitVec.toNat_ofNat]
    omega
  let padded : List U8 := ptext.val ++ List.replicate padLen padByte
  have hpadListLen : padded.length = ptext.val.length + padLen := by
    simp [padded]
  have hfit : padded.length ≤ Usize.max := by
    have hptLen : ptext.length = ptext.val.length := rfl
    omega
  let ctext : alloc.vec.Vec U8 := { slice := Slice.from padded hfit }
  refine ⟨ctext, ?_, ?_, ?_, ?_, ?_⟩
  · have hfit' : (ptext.val ++ List.replicate padLen padByte).length ≤ Usize.max := hfit
    unfold toyAesEnc
    simp only [hkey, hiv, and_self, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd hfit' h
  · simp only [ctext, alloc.vec.Vec.length, alloc.vec.Vec.val, Slice.from_val]
    omega
  · simp only [ctext, alloc.vec.Vec.length, alloc.vec.Vec.val, Slice.from_val]
    omega
  · simp only [ctext, alloc.vec.Vec.length, alloc.vec.Vec.val, Slice.from_val, Slice.length]
    omega
  · refine ⟨{ slice := ptext }, ?_, rfl⟩
    have hderef : (alloc.vec.Vec.deref ctext).val = padded := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val, ctext]
    have hne : 0 < padded.length ∧ padded.length % 16 = 0 := ⟨by omega, by omega⟩
    have hlast : padded.getLast (List.ne_nil_of_length_pos hne.1) = padByte := by
      have hrepNe : List.replicate padLen padByte ≠ [] :=
        List.ne_nil_of_length_pos (by simp; omega)
      simp [padded, List.getLast_append_of_ne_nil _ hrepNe]
    have hsub : padded.length - padLen = ptext.val.length := by omega
    have hdrop : padded.drop (padded.length - padLen) = List.replicate padLen padByte := by
      rw [hsub]
      simp [padded]
    have htake : padded.take (padded.length - padLen) = ptext.val := by
      rw [hsub]
      simp [padded]
    unfold toyAesDec
    simp only [hkey, hiv, and_self, ↓reduceIte]
    have hNonEmpty : 0 < (alloc.vec.Vec.deref ctext).val.length ∧
        (alloc.vec.Vec.deref ctext).val.length % 16 = 0 := by
      rw [hderef]; exact hne
    simp only [hNonEmpty, and_self, ↓reduceDIte]
    have hlast' : (alloc.vec.Vec.deref ctext).val.getLast
        (List.ne_nil_of_length_pos hNonEmpty.1) = padByte := by
      simpa [hderef] using hlast
    have hcond :
        1 ≤ ((alloc.vec.Vec.deref ctext).val.getLast
          (List.ne_nil_of_length_pos hNonEmpty.1)).val ∧
        ((alloc.vec.Vec.deref ctext).val.getLast
          (List.ne_nil_of_length_pos hNonEmpty.1)).val ≤ 16 ∧
        ((alloc.vec.Vec.deref ctext).val.getLast
          (List.ne_nil_of_length_pos hNonEmpty.1)).val ≤
          (alloc.vec.Vec.deref ctext).val.length ∧
        (alloc.vec.Vec.deref ctext).val.drop
          ((alloc.vec.Vec.deref ctext).val.length -
            ((alloc.vec.Vec.deref ctext).val.getLast
              (List.ne_nil_of_length_pos hNonEmpty.1)).val) =
          List.replicate ((alloc.vec.Vec.deref ctext).val.getLast
            (List.ne_nil_of_length_pos hNonEmpty.1)).val
            ((alloc.vec.Vec.deref ctext).val.getLast
              (List.ne_nil_of_length_pos hNonEmpty.1)) := by
      rw [hlast', hpadVal, hderef]
      exact ⟨hpadPos, hpadLe, by omega, hdrop⟩
    simp only [hcond, and_self, ↓reduceIte]
    congr 2
    apply congrArg alloc.vec.Vec.mk
    apply Slice.ext
    simp only [Slice.from_val, hderef, hlast, hpadVal, htake]

/-- `toyHmacParts H` satisfies `HmacSha256PartsSpec H` (`0 sorryAx`). -/
theorem toyHmacParts_satisfies_spec (H : crypto.HmacSha256) :
    HmacSha256PartsSpec H (toyHmacParts H) := by
  intro key parts _ _
  refine ⟨Array.from (n := 32#usize) (H.mac key.val (parts.val.flatMap (·.val)))
      (H.mac_length _ _), rfl, ?_⟩
  simp [Array.from_val]

/-- `toyHkdf H` satisfies `HkdfSha256RfcSpec H` (`0 sorryAx`). -/
theorem toyHkdf_satisfies_spec (H : crypto.HmacSha256) :
    HkdfSha256RfcSpec H (toyHkdf H) := by
  intro salt ikm info out hLen _
  unfold toyHkdf
  simp only [hLen, ↓reduceIte, WP.spec_ok, WP.uncurry', Slice.length, Slice.from_val,
    crypto.hkdfSha256Okm, crypto.hkdfExpand_length, and_self]

/-- **Simultaneous existential primitive consistency witness (`0 sorryAx`).**
The three operation-parameterized specifications (`Aes256CbcSpec`, `HmacSha256PartsSpec H`,
`HkdfSha256RfcSpec H`) are jointly satisfiable over concrete pure Lean operations sharing a
single MAC interface `H`. -/
theorem aead_contracts_consistent_model :
    ∃ (H : crypto.HmacSha256), ∃ encFn decFn hmacFn hkdfFn,
      Aes256CbcSpec encFn decFn ∧
      HmacSha256PartsSpec H hmacFn ∧
      HkdfSha256RfcSpec H hkdfFn :=
  ⟨toyHmacSha256, toyAesEnc, toyAesDec, toyHmacParts toyHmacSha256, toyHkdf toyHmacSha256,
    toyAes_satisfies_spec, toyHmacParts_satisfies_spec toyHmacSha256,
    toyHkdf_satisfies_spec toyHmacSha256⟩

/-! ## 2. Concrete toy Encrypt-then-MAC round-trip & negative MAC/padding controls -/

/-- Helper to convert an `ECPub` into its raw 32-byte key payload for the pure toy EtM cipher. -/
def ecPubBytes (pk : ECPub) : List U8 :=
  match pk.key with
  | .DjbPublicKey arr => arr.val

/-- Pure toy key derivation mirroring `deriveMessageKeys` over `toyHkdf toyHmacSha256`. -/
def toyDeriveKeys (k : Key) : Option (Slice U8 × Slice U8 × Slice U8) := do
  let (res, out80) ← resultToOption
    (toyHkdf toyHmacSha256 none (Array.to_slice k) whisperMessageKeysInfo hkdfOutBuf80)
  match res with
  | .Err _ => none
  | .Ok () =>
    if h80 : out80.val.length = 80 then
      let ckList := out80.val.take 32
      let mkList := (out80.val.drop 32).take 32
      let ivList := out80.val.drop 64
      have hck : ckList.length ≤ Usize.max :=
        le_usize_max_of_le_u32 (by
          have hlen : ckList.length = 32 := by simp [ckList, h80]
          rw [hlen, U32.max_eq]; decide)
      have hmk : mkList.length ≤ Usize.max :=
        le_usize_max_of_le_u32 (by
          have hlen : mkList.length = 32 := by simp [mkList, h80]
          rw [hlen, U32.max_eq]; decide)
      have hiv : ivList.length ≤ Usize.max :=
        le_usize_max_of_le_u32 (by
          have hlen : ivList.length = 16 := by simp [ivList, h80]
          rw [hlen, U32.max_eq]; decide)
      some (Slice.from ckList hck, Slice.from mkList hmk, Slice.from ivList hiv)
    else
      none

/-- Pure toy Encrypt-then-MAC ciphertext `(raw_ciphertext, 8-byte MAC tag)`. -/
abbrev ToyEtmCtxt : Type := Option (Slice U8 × List U8)

/-- Pure toy Encrypt-then-MAC encryption mirroring `libsignalMessageCipher` over `toyHkdf`,
`toyAesEnc`, and `toyHmacSha256`. -/
def toyEtmEncrypt (maxLen : ℕ) (k : Key) (ad : ECPub × ECPub × PQPub)
    (m : CipherMsg maxLen) : ToyEtmCtxt := do
  let (ck, mk, iv) ← toyDeriveKeys k
  let encRes ← resultToOption (toyAesEnc m.val ck iv)
  let ctext ← match encRes with | .Ok v => some v | .Err _ => none
  let macInput : List U8 := ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ (0x44#u8 :: ctext.val)
  let tag8 : List U8 := (toyHmacSha256.mac mk.val macInput).take 8
  some (ctext.slice, tag8)

/-- Pure toy Encrypt-then-MAC decryption: checks the 8-byte MAC before running `toyAesDec`. -/
def toyEtmDecrypt (maxLen : ℕ) (k : Key) (ad : ECPub × ECPub × PQPub)
    (c : ToyEtmCtxt) : Option (CipherMsg maxLen) := do
  let (ctSlice, tag8) ← c
  let (ck, mk, iv) ← toyDeriveKeys k
  let macInput : List U8 := ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ (0x44#u8 :: ctSlice.val)
  let expected : List U8 := (toyHmacSha256.mac mk.val macInput).take 8
  if tag8 = expected then
    let decRes ← resultToOption (toyAesDec ctSlice ck iv)
    match decRes with
    | .Ok ptext =>
      if hLe : ptext.slice.length ≤ maxLen then
        some ⟨ptext.slice, hLe⟩
      else
        none
    | .Err _ => none
  else
    none

/-- Pure toy Encrypt-then-MAC `AEAD.Scheme` built from the consistent toy primitives. -/
def toyEtmCipher (maxLen : ℕ) :
    AEAD.Scheme ProbComp (CipherMsg maxLen) Key (ECPub × ECPub × PQPub) ToyEtmCtxt where
  encrypt k ad m := pure (toyEtmEncrypt maxLen k ad m)
  decrypt k ad c := toyEtmDecrypt maxLen k ad c

/-- `toyDeriveKeys` always succeeds with `(32, 32, 16)`-byte slices (`0 sorryAx`). -/
private theorem toyDeriveKeys_spec (k : Key) :
    ∃ ck mk iv, toyDeriveKeys k = some (ck, mk, iv) ∧
      ck.length = 32 ∧ mk.length = 32 ∧ iv.length = 16 := by
  have h80 : hkdfOutBuf80.length ≤ 255 * crypto.hashLen := by
    simp [hkdfOutBuf80, Slice.length, crypto.hashLen]
  have hhkdf := toyHkdf_satisfies_spec toyHmacSha256 none (Array.to_slice k)
    whisperMessageKeysInfo hkdfOutBuf80 h80 (by
      refine ⟨by simp, ?_, ?_⟩
      · simp
      · simp [whisperMessageKeysInfo, whisperMessageKeysInfoBytes])
  obtain ⟨⟨res, out80⟩, hEq, hres, houtLen, -⟩ := exists_ok_of_spec hhkdf
  subst hres
  have hout80 : out80.val.length = 80 := by simpa [hkdfOutBuf80, Slice.length] using houtLen
  let ckList := out80.val.take 32
  let mkList := (out80.val.drop 32).take 32
  let ivList := out80.val.drop 64
  have hck : ckList.length ≤ Usize.max :=
    le_usize_max_of_le_u32 (by
      have hlen : ckList.length = 32 := by simp [ckList, hout80]
      rw [hlen, U32.max_eq]; decide)
  have hmk : mkList.length ≤ Usize.max :=
    le_usize_max_of_le_u32 (by
      have hlen : mkList.length = 32 := by simp [mkList, hout80]
      rw [hlen, U32.max_eq]; decide)
  have hiv : ivList.length ≤ Usize.max :=
    le_usize_max_of_le_u32 (by
      have hlen : ivList.length = 16 := by simp [ivList, hout80]
      rw [hlen, U32.max_eq]; decide)
  refine ⟨Slice.from ckList hck, Slice.from mkList hmk, Slice.from ivList hiv, ?_, ?_, ?_, ?_⟩
  · unfold toyDeriveKeys
    simp only [hEq, resultToOption_ok, Option.bind_eq_bind, Option.bind_some, hout80, ↓reduceDIte]
    rfl
  · simp [Slice.length, ckList, hout80]
  · simp [Slice.length, mkList, hout80]
  · simp [Slice.length, ivList, hout80]

/-- **Positive round-trip witness (`0 sorryAx`):** `toyEtmCipher 1024` satisfies
`AEAD.PerfectlyCorrect` across HKDF split, PKCS#7 AES-CBC, and 8-byte EtM MAC. -/
theorem aead_toy_etm_perfectlyCorrect : AEAD.PerfectlyCorrect (toyEtmCipher 1024) := by
  refine AEAD.perfectlyCorrect_iff.mpr fun k ad m c hc => ?_
  simp only [toyEtmCipher, MonadAttach.support_pure, Set.mem_singleton_iff] at hc
  subst hc
  obtain ⟨ck, mk, iv, hderEq, hckLen, _, hivLen⟩ := toyDeriveKeys_spec k
  have hbound : (m.val.length : ℤ) + 16 ≤ Isize.max := by
    have hm : m.val.length ≤ 1024 := m.property
    have hI := isize_max_ge_i32
    omega
  obtain ⟨ctext, henc, -, -, -, ptext', hdec, hptVal⟩ :=
    toyAes_satisfies_spec ck iv m.val hckLen hivLen hbound
  have hptSlice : ptext'.slice = m.val := Slice.ext _ _ hptVal
  have hptLe : ptext'.slice.length ≤ 1024 := by rw [hptSlice]; exact m.property
  have hderef : alloc.vec.Vec.deref ctext = ctext.slice :=
    Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])
  have hctVal : ctext.val = ctext.slice.val := rfl
  simp only [toyEtmCipher, toyEtmEncrypt, toyEtmDecrypt, hderEq, henc, resultToOption_ok,
    Option.bind_eq_bind, Option.bind_some, hctVal, ↓reduceIte]
  rw [← hderef, hdec]
  simp only [resultToOption_ok, Option.bind_some, hptLe, ↓reduceDIte]
  congr 1
  exact CipherMsg.ext hptSlice

/-- Helper building a byte slice of at most `U32.max` bytes. -/
private def mkSlice (l : List U8) (h : l.length ≤ U32.max) : Slice U8 :=
  Slice.from l (le_usize_max_of_le_u32 h)

/-- **Negative padding and key/IV length controls (`0 sorryAx`):** `toyAesDec` rejects empty
ciphertext, non-multiple-of-16 length (15 bytes), zero trailing pad byte, out-of-range pad byte
(`17`), inconsistent multi-byte PKCS#7 padding (`[0, ..., 0, 2]`), wrong key length (16 bytes),
and wrong IV length (8 bytes). -/
theorem aead_toy_bad_padding_rejected :
    let key32 := mkSlice (List.replicate 32 1#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let key16 := mkSlice (List.replicate 16 1#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let iv16 := mkSlice (List.replicate 16 2#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let iv8 := mkSlice (List.replicate 8 2#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let emptyCt := mkSlice [] (by rw [List.length_nil, U32.max_eq]; decide)
    let len15Ct := mkSlice (List.replicate 15 1#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let zeroPadCt := mkSlice (List.replicate 16 0#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let bigPadCt := mkSlice (List.replicate 16 17#u8)
      (by rw [List.length_replicate, U32.max_eq]; decide)
    let badPadCt := mkSlice (List.replicate 15 0#u8 ++ [2#u8]) (by
      have h : (List.replicate 15 0#u8 ++ [2#u8]).length = 16 := by decide
      rw [h, U32.max_eq]; decide)
    (∃ s, toyAesDec emptyCt key32 iv16 = .ok (.Err (.BadCiphertext s))) ∧
    (∃ s, toyAesDec len15Ct key32 iv16 = .ok (.Err (.BadCiphertext s))) ∧
    (∃ s, toyAesDec zeroPadCt key32 iv16 = .ok (.Err (.BadCiphertext s))) ∧
    (∃ s, toyAesDec bigPadCt key32 iv16 = .ok (.Err (.BadCiphertext s))) ∧
    (∃ s, toyAesDec badPadCt key32 iv16 = .ok (.Err (.BadCiphertext s))) ∧
    toyAesDec zeroPadCt key16 iv16 = .ok (.Err .BadKeyOrIv) ∧
    toyAesDec zeroPadCt key32 iv8 = .ok (.Err .BadKeyOrIv) := by
  dsimp only
  refine ⟨⟨toStr "bad length", ?_⟩, ⟨toStr "bad length", ?_⟩, ⟨toStr "bad padding", ?_⟩,
    ⟨toStr "bad padding", ?_⟩, ⟨toStr "bad padding", ?_⟩, ?_, ?_⟩ <;>
    simp [toyAesDec, mkSlice, Slice.length]

private theorem u8_xor_assoc (a b c : U8) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  cases a; cases b; cases c; apply congrArg UScalar.mk; exact BitVec.xor_assoc _ _ _

private theorem u8_xor_zero (a : U8) : a ^^^ 0#u8 = a := by
  cases a; apply congrArg UScalar.mk; exact BitVec.xor_zero

private theorem u8_zero_xor (a : U8) : 0#u8 ^^^ a = a := by
  cases a; apply congrArg UScalar.mk; exact BitVec.zero_xor

private theorem u8_xor_self (a : U8) : a ^^^ a = 0#u8 := by
  cases a; apply congrArg UScalar.mk; exact BitVec.xor_self

/-- **Negative MAC tampering control (`0 sorryAx`):** encrypting a concrete plaintext under
`toyEtmCipher 1024` and flipping a bit in either the 8-byte MAC tag or the ciphertext causes
decryption to fail closed to `none`. -/
theorem aead_toy_mac_tamper_rejected :
    let k : Key := Array.repeat 32#usize 0x11#u8
    let pkA : ECPub := ⟨.DjbPublicKey (Array.repeat 32#usize 0x22#u8)⟩
    let pkB : ECPub := ⟨.DjbPublicKey (Array.repeat 32#usize 0x33#u8)⟩
    let pqB : PQPub := fixturePQ.public_key
    let ad : ECPub × ECPub × PQPub := (pkA, pkB, pqB)
    let msg : CipherMsg 1024 := ⟨mkSlice [0x68#u8, 0x69#u8] (by
      have h : ([0x68#u8, 0x69#u8] : List U8).length = 2 := rfl
      rw [h, U32.max_eq]; decide), by simp [mkSlice, Slice.length]⟩
    ∃ ctSlice tag8,
      toyEtmEncrypt 1024 k ad msg = some (ctSlice, tag8) ∧
      toyEtmDecrypt 1024 k ad (some (ctSlice, tag8.map (fun b => b ^^^ 1#u8))) = none ∧
      (∀ (ctBad : Slice U8), ctBad.val = (ctSlice.val.set 0 (ctSlice.val.headD 0#u8 ^^^ 1#u8)) →
        toyEtmDecrypt 1024 k ad (some (ctBad, tag8)) = none) := by
  dsimp only
  set k : Key := Array.repeat 32#usize 0x11#u8
  set pkA : ECPub := ⟨.DjbPublicKey (Array.repeat 32#usize 0x22#u8)⟩
  set pkB : ECPub := ⟨.DjbPublicKey (Array.repeat 32#usize 0x33#u8)⟩
  set pqB : PQPub := fixturePQ.public_key
  set ad : ECPub × ECPub × PQPub := (pkA, pkB, pqB)
  set msg : CipherMsg 1024 := ⟨mkSlice [0x68#u8, 0x69#u8] (by
    have h : ([0x68#u8, 0x69#u8] : List U8).length = 2 := rfl
    rw [h, U32.max_eq]; decide), by simp [mkSlice, Slice.length]⟩
  obtain ⟨ck, mk, iv, hderEq, hckLen, _, hivLen⟩ := toyDeriveKeys_spec k
  have hbound : (msg.val.length : ℤ) + 16 ≤ Isize.max := by
    have hm : msg.val.length ≤ 1024 := msg.property
    have hI := isize_max_ge_i32
    omega
  obtain ⟨ctext, henc, hctPos, -, -, -, -, -⟩ :=
    toyAes_satisfies_spec ck iv msg.val hckLen hivLen hbound
  let macInput := ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ (0x44#u8 :: ctext.val)
  let tag8 := (toyHmacSha256.mac mk.val macInput).take 8
  have hctVal : ctext.slice.val = ctext.val := rfl
  refine ⟨ctext.slice, tag8, ?_, ?_, ?_⟩
  · simp [toyEtmEncrypt, hderEq, henc, macInput, tag8]
  · have htagNe : tag8.map (fun b => b ^^^ 1#u8) ≠ tag8 := by
      intro h
      have hlen : tag8.length = 8 := by simp [tag8, toyHmacSha256]
      have h0 := congrArg (fun l => l.headD 0#u8) h
      have hnonEmpty : tag8 ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases List.exists_cons_of_ne_nil hnonEmpty with ⟨b0, bs, hbs⟩
      rw [hbs] at h0
      simp only [List.map_cons, List.headD_cons] at h0
      have h1 : (1#u8 : U8) = 0#u8 := by
        have := congrArg (fun x => b0 ^^^ x) h0
        simp only [← u8_xor_assoc, u8_xor_self, u8_zero_xor] at this
        exact this
      exact absurd h1 (by decide)
    simp only [toyEtmDecrypt, hderEq, Option.bind_eq_bind, Option.bind_some, hctVal]
    change (if tag8.map (fun b => b ^^^ 1#u8) = tag8 then _ else none) = none
    simp [htagNe]
  · intro ctBad hBad
    have hctNeNil : ctext.val ≠ [] := List.ne_nil_of_length_pos hctPos
    rcases List.exists_cons_of_ne_nil hctNeNil with ⟨c0, cs, hcs⟩
    have hfoldNe : ∀ (pref : List U8) (b : U8),
        (pref ++ ((b ^^^ 1#u8) :: cs)).foldl (fun a x => a ^^^ x) 0x5A#u8 ≠
        (pref ++ (b :: cs)).foldl (fun a x => a ^^^ x) 0x5A#u8 := by
      intro pref b heq
      have hstep : ∀ (xs : List U8) (acc : U8),
          xs.foldl (fun a x => a ^^^ x) acc = acc ^^^ xs.foldl (fun a x => a ^^^ x) 0#u8 := by
        intro xs
        induction xs with
        | nil =>
          intro acc
          simp [u8_xor_zero]
        | cons y ys ih =>
          intro acc
          simp only [List.foldl_cons]
          rw [ih (acc ^^^ y), ih (0#u8 ^^^ y), u8_zero_xor, u8_xor_assoc]
      simp only [List.foldl_append, List.foldl_cons] at heq
      set base := pref.foldl (fun a x => a ^^^ x) 0x5A#u8
      rw [hstep cs (base ^^^ (b ^^^ 1#u8)), hstep cs (base ^^^ b)] at heq
      set tail := cs.foldl (fun a x => a ^^^ x) 0#u8
      have h' := congrArg (fun x => x ^^^ tail) heq
      simp only [u8_xor_assoc, u8_xor_self, u8_xor_zero] at h'
      have h'' := congrArg (fun x => (base ^^^ b) ^^^ x) h'
      have h1 : (1#u8 : U8) = 0#u8 := by
        simp only [← u8_xor_assoc, u8_xor_self, u8_zero_xor] at h''
        exact h''
      exact absurd h1 (by decide)
    have htagNe : tag8 ≠ (toyHmacSha256.mac mk.val
        (ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ (0x44#u8 :: ctBad.val))).take 8 := by
      intro heq
      have h0 := congrArg (fun l => l.headD 0#u8) heq
      have hmin : min 8 32 = 8 := rfl
      have hhead : ∀ (x : U8), (List.replicate 8 x).headD 0#u8 = x := fun _ => rfl
      have hctSliceVal : ctext.slice.val = c0 :: cs := hcs
      simp only [tag8, macInput, toyHmacSha256, List.take_replicate, hmin, hhead,
        hBad, hctSliceVal, List.headD_cons, List.set_cons_zero, hcs] at h0
      have hrew : ∀ (xs : List U8),
          mk.val ++ (ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ (0x44#u8 :: xs)) =
          (mk.val ++ ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ [0x44#u8]) ++ xs := by
        intro xs; simp [List.append_assoc]
      rw [hrew, hrew] at h0
      exact hfoldNe (mk.val ++ ecPubBytes ad.1 ++ ecPubBytes ad.2.1 ++ [0x44#u8]) c0 h0.symm
    simp only [toyEtmDecrypt, hderEq, Option.bind_eq_bind, Option.bind_some, htagNe, ↓reduceIte]

/-! ## 3. Domain, arithmetic bounds, and inhabited parameters -/

/-- The 18-byte `whisperMessageKeysInfoBytes` literal matches ASCII `"WhisperMessageKeys"`. -/
theorem aead_whisperMessageKeysInfo_bytes :
    whisperMessageKeysInfoBytes.length = 18 ∧
    whisperMessageKeysInfoBytes =
      "WhisperMessageKeys".toList.map (fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : U8)) := by
  decide

/-- Concrete arithmetic check for `CipherDomain`: `maxLen ≤ 2 ^ 30` satisfies every allocation,
slice-capacity, and SHA-256 bit-length bound required by `libsignalMessageCipher`. -/
theorem aead_domain_arithmetic_bounds {maxLen : ℕ} (hLen : maxLen ≤ 2 ^ 30) :
    ((maxLen : ℤ) + 16 ≤ Isize.max) ∧
    (1 + (maxLen + 16) ≤ Usize.max) ∧
    ((1 + (maxLen + 16)) + 66 + 64 < 2 ^ 61) ∧
    (1 + (maxLen + 16) + 8 ≤ Usize.max) := by
  have hI := isize_max_ge_i32
  refine ⟨by omega, ?_, by omega, ?_⟩
  · exact le_usize_max_of_le_u32 (by simp only [U32.max_eq]; omega)
  · exact le_usize_max_of_le_u32 (by simp only [U32.max_eq]; omega)

/-- Concrete `CipherMeta` at wire version 4 for any supplied `DeviceId`. -/
def toyCipherMeta (d : libsignal_core.address.DeviceId) : CipherMeta where
  messageVersion := 4#u8
  senderRatchetKey := ⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩
  counter := 0#u32
  previousCounter := 0#u32
  senderAddr := ⟨"alice", d⟩
  recipientAddr := ⟨"bob", d⟩

/-- Concrete `CipherMeta` at wire version 3 for any supplied `DeviceId`. -/
def toyCipherMetaV3 (d : libsignal_core.address.DeviceId) : CipherMeta :=
  { toyCipherMeta d with messageVersion := 3#u8 }

/-- Helper constructing a zero-filled `CipherMsg maxLen` of length `n ≤ maxLen ≤ 2 ^ 30`. -/
def zeroMsg (n maxLen : ℕ) (hn : n ≤ maxLen) (hmax : maxLen ≤ 2 ^ 30) : CipherMsg maxLen :=
  ⟨Slice.from (List.replicate n 0#u8)
      (le_usize_max_of_le_u32 (by simp only [List.length_replicate, U32.max_eq]; omega)),
    by simp [Slice.length, hn]⟩

/-- **Non-empty domain witness (`0 sorryAx`):** `CipherDomain` holds for versions 3 and 4 at
`maxLen = 1024`, and `CipherMsg 1024` is inhabited at exact lengths `0, 1, 15, 16, 17, 1024`. -/
theorem aead_nonempty_domain (d : libsignal_core.address.DeviceId) :
    CipherDomain (toyCipherMeta d) 1024 ∧
    CipherDomain (toyCipherMetaV3 d) 1024 ∧
    (∃ m : CipherMsg 1024, m.val.length = 0) ∧
    (∃ m : CipherMsg 1024, m.val.length = 1) ∧
    (∃ m : CipherMsg 1024, m.val.length = 15) ∧
    (∃ m : CipherMsg 1024, m.val.length = 16) ∧
    (∃ m : CipherMsg 1024, m.val.length = 17) ∧
    (∃ m : CipherMsg 1024, m.val.length = 1024) := by
  refine ⟨⟨Or.inr rfl, by decide⟩, ⟨Or.inl rfl, by decide⟩,
    ⟨zeroMsg 0 1024 (by decide) (by decide), by simp [zeroMsg, Slice.length]⟩,
    ⟨zeroMsg 1 1024 (by decide) (by decide), by simp [zeroMsg, Slice.length]⟩,
    ⟨zeroMsg 15 1024 (by decide) (by decide), by simp [zeroMsg, Slice.length]⟩,
    ⟨zeroMsg 16 1024 (by decide) (by decide), by simp [zeroMsg, Slice.length]⟩,
    ⟨zeroMsg 17 1024 (by decide) (by decide), by simp [zeroMsg, Slice.length]⟩,
    ⟨zeroMsg 1024 1024 (by decide) (by decide), by simp [zeroMsg, Slice.length]⟩⟩

/-- **Inhabited `Params` witness (`0 sorryAx`, shape-only):** `bufParams` constructs a `Params`
record whose `aead` field is `libsignalMessageCipher (toyCipherMeta d) 1024`. Uses all-zero
`pure fixturePQ` solely for type inhabitance (not for KEM correctness). -/
theorem aead_params_inhabited (d : libsignal_core.address.DeviceId) :
    ∃ P : Params (List U8) (CipherMsg 1024) (Option protocol.SignalMessage) Unit Unit,
      P.aead = libsignalMessageCipher (toyCipherMeta d) 1024 :=
  ⟨Fixtures.bufParams 160 (libsignalMessageCipher (toyCipherMeta d) 1024) (pure fixturePQ), rfl⟩

/-! ## 4. Positive completion on `callerFirstMessageExp` (`δ ≤ 1 / 8 < 1`, `0 sorryAx`) -/

open libsignal_protocol.state in
/-- **Positive first-message delivery with `δ ≤ 1 / 8 < 1` (`0 sorryAx`):** parameterized by an
abstract shaped KEM key-generation distribution `pqDist` (separate from the shape-only all-zero
`fixturePQ`), abstract `hC : AEAD.PerfectlyCorrect (libsignalMessageCipher md 1024)`, and
extraction-boundary contracts including `LibcruxKyberDeltaCorrect` at `δ ≤ 1 / 8`. Invokes
`sorry`-free `kyberDeltaAfterGenerate_of_libcrux` and `pqxdh_correct_extracted_of_aead` directly
on `bufParams` to prove strictly positive delivery probability in `callerFirstMessageExp`. -/
theorem aead_pqxdh_correct_pos
    (md : CipherMeta) (pqDist : ProbComp PQKeyPair)
    (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : CipherMsg 1024)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hC : AEAD.PerfectlyCorrect (libsignalMessageCipher md 1024))
    (δ : NNReal) (hδle : (δ : ℝ) ≤ 1 / 8)
    (hδ : LibcruxKyberDeltaCorrect
      (Fixtures.bufParams 160 (libsignalMessageCipher md 1024) pqDist) δ) :
    let P := Fixtures.bufParams 160 (libsignalMessageCipher md 1024) pqDist
    0 < rustRuntime.evalDist
      (callerFirstMessageExp { P with aead := libsignalMessageCipher md 1024 }
        EntryPoints.extracted c tsS tsK m) {true} := by
  intro P
  have hDraws : CoinsDrawsUniform P :=
    coinsDrawsUniform_of_fresh (le_refl 1)
      (Fixtures.coinsDrawsFresh_buf 1 160 (by decide) (libsignalMessageCipher md 1024) pqDist)
  have hδGen : KyberDeltaCorrectAfterGenerate
      { P with aead := libsignalMessageCipher md 1024 } (δ : ℝ≥0∞) :=
    kyberDeltaAfterGenerate_with_aead P _ (δ : ℝ≥0∞)
      (kyberDeltaAfterGenerate_of_libcrux P hX hEnc hCtRef hCtRT
        (fun _ => True) Fixtures.rngTotal_buf (fun _ _ => trivial) hDraws δ hδ)
  have hBound := pqxdh_correct_extracted_of_aead
    { Rand := _, Msg := CipherMsg 1024, C := Option protocol.SignalMessage, IdC := _, IdK := _,
      params := { P with aead := libsignalMessageCipher md 1024 }, inputs := c, tsS := tsS,
      tsK := tsK }
    ⟨hX, hXA, hST, hSV, ⟨H, crypto.hkdfSha256Contract_of_rfc hH⟩,
      hPkFrom, hSkFrom, hCtFrom, hCtRef, hEnc, hDec, hUuid, hPQ,
      ⟨fun _ => True, Fixtures.rngTotal_buf, Fixtures.rngTotal_buf, fun _ _ => trivial⟩,
      ⟨hikA, hikB, hspkB, hopkB, hspkC, hopkC, hv, hAddrA, hAddrB⟩, hδGen⟩ hC m
  have hδlt : (δ : ℝ≥0∞) < 1 := by
    exact_mod_cast (lt_of_le_of_lt hδle (by norm_num : (1 / 8 : ℝ) < 1))
  have hPos : (0 : ℝ≥0∞) < 1 - (δ : ℝ≥0∞) := tsub_pos_iff_lt.mpr hδlt
  exact lt_of_lt_of_le hPos hBound

/-! ## 5. Associated-data scope & negative controls on `libsignalMessageCipher` (`0 sorryAx`) -/

/-- **Associated-data scope witness (`0 sorryAx`):** `libsignalMessageCipher` ignores the third
component `ad.2.2` (`PQPK_B`) in both `encrypt` and `decrypt`, reflecting
`SignalMessage.compute_mac`. -/
theorem aead_pqpk_ad_ignored (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ikA ikB : ECPub) (pq1 pq2 : PQPub) (m : CipherMsg maxLen)
    (c : Option protocol.SignalMessage) :
    (libsignalMessageCipher md maxLen).encrypt k (ikA, ikB, pq1) m =
      (libsignalMessageCipher md maxLen).encrypt k (ikA, ikB, pq2) m ∧
    (libsignalMessageCipher md maxLen).decrypt k (ikA, ikB, pq1) c =
      (libsignalMessageCipher md maxLen).decrypt k (ikA, ikB, pq2) c :=
  ⟨rfl, rfl⟩

/-- All-`none` fault cipher: encryption always returns `none` and decryption always returns
`none`. -/
def allNoneCipher (maxLen : ℕ) :
    AEAD.Scheme ProbComp (CipherMsg maxLen) Key (ECPub × ECPub × PQPub)
      (Option protocol.SignalMessage) where
  encrypt _ _ _ := pure none
  decrypt _ _ _ := none

/-- **All-fault control (`0 sorryAx`):** `allNoneCipher 1024` does not satisfy
`AEAD.PerfectlyCorrect`. -/
theorem aead_allFault_not_perfectlyCorrect : ¬ AEAD.PerfectlyCorrect (allNoneCipher 1024) := by
  intro h
  let m0 : CipherMsg 1024 := zeroMsg 0 1024 (by decide) (by decide)
  let ad0 : ECPub × ECPub × PQPub :=
    (⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
     ⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
     fixturePQ.public_key)
  have hdec := (AEAD.perfectlyCorrect_iff.mp h) (Array.repeat 32#usize 0#u8) ad0 m0 none
    (by simp [allNoneCipher])
  simp [allNoneCipher] at hdec

/-- Decrypting `none` returns `none` (`0 sorryAx`). -/
theorem aead_decrypt_none_returns_none (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) :
    (libsignalMessageCipher md maxLen).decrypt k ad none = none :=
  rfl

/-- **Negative MAC rejection control on `libsignalMessageCipher` (`0 sorryAx`):** when
`verify_mac_with_addresses` returns `.ok (.Ok false)`, `decrypt` immediately returns `none`
without running `aes_256_cbc_decrypt`. -/
theorem aead_decrypt_mac_reject_returns_none (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (sm : protocol.SignalMessage)
    (ck mk iv : Slice U8) (hder : deriveMessageKeys k = some (ck, mk, iv))
    (hmac : protocol.SignalMessage.verify_mac_with_addresses sm md.senderAddr md.recipientAddr
      { public_key := ad.1 } { public_key := ad.2.1 } mk = .ok (.Ok false)) :
    (libsignalMessageCipher md maxLen).decrypt k ad (some sm) = none := by
  simp [libsignalMessageCipher, decryptCore, hder, hmac]

/-- **Negative MAC fault control on `libsignalMessageCipher` (`0 sorryAx`):** when
`verify_mac_with_addresses` panics or diverges, `decrypt` fails closed to `none`. -/
theorem aead_decrypt_mac_fault_returns_none (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (sm : protocol.SignalMessage)
    (ck mk iv : Slice U8) (hder : deriveMessageKeys k = some (ck, mk, iv))
    (hfault : (∃ e, protocol.SignalMessage.verify_mac_with_addresses sm md.senderAddr
        md.recipientAddr { public_key := ad.1 } { public_key := ad.2.1 } mk = .fail e) ∨
      protocol.SignalMessage.verify_mac_with_addresses sm md.senderAddr md.recipientAddr
        { public_key := ad.1 } { public_key := ad.2.1 } mk = .div) :
    (libsignalMessageCipher md maxLen).decrypt k ad (some sm) = none := by
  rcases hfault with ⟨e, h⟩ | h <;> simp [libsignalMessageCipher, decryptCore, hder, h]

/-- **Negative plaintext length-cap overflow control on `libsignalMessageCipher` (`0 sorryAx`):**
if AES-CBC decryption returns a plaintext strictly longer than `maxLen`, `decrypt` fails closed
to `none`. -/
theorem aead_decrypt_overflow_maxLen_returns_none (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (sm : protocol.SignalMessage)
    (ck mk iv : Slice U8) (ptext : alloc.vec.Vec U8)
    (hder : deriveMessageKeys k = some (ck, mk, iv))
    (hmac : protocol.SignalMessage.verify_mac_with_addresses sm md.senderAddr md.recipientAddr
      { public_key := ad.1 } { public_key := ad.2.1 } mk = .ok (.Ok true))
    (hdec : _root_.aes_cbc.aes_256_cbc_decrypt sm.ciphertext ck iv = .ok (.Ok ptext))
    (hgt : maxLen < ptext.slice.length) :
    (libsignalMessageCipher md maxLen).decrypt k ad (some sm) = none := by
  have hbody : protocol.SignalMessage.body sm = .ok sm.ciphertext := rfl
  have hnotle : ¬ ptext.slice.length ≤ maxLen := Nat.not_le.mpr hgt
  simp [libsignalMessageCipher, decryptCore, hder, hmac, hbody, hdec, hnotle]

/-- **Negative AES encryption error/fault control (`0 sorryAx`):** when `aes_256_cbc_encrypt`
returns an error, panics, or diverges, `encryptCore` fails closed to `none`. -/
theorem aead_encrypt_aes_error_returns_none (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (m : CipherMsg maxLen)
    (ck mk iv : Slice U8) (hder : deriveMessageKeys k = some (ck, mk, iv))
    (herr : (∃ e, _root_.aes_cbc.aes_256_cbc_encrypt m.val ck iv = .ok (.Err e)) ∨
      (∃ e, _root_.aes_cbc.aes_256_cbc_encrypt m.val ck iv = .fail e) ∨
      _root_.aes_cbc.aes_256_cbc_encrypt m.val ck iv = .div) :
    encryptCore md maxLen k ad m = none := by
  rcases herr with ⟨e, h⟩ | ⟨e, h⟩ | h <;> simp [encryptCore, hder, h]

/-- **Negative prefix-overflow control (`0 sorryAx`):** if `aes_256_cbc_encrypt` returns a vector
of maximum slice length (`ctext.val.length = Usize.max`), prepending the version byte exceeds
`Usize.max` and `encryptCore` fails closed to `none`. -/
theorem aead_encrypt_overflow_prefix_returns_none (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (m : CipherMsg maxLen)
    (ck mk iv : Slice U8) (ctext : alloc.vec.Vec U8) (verHi : U8)
    (hder : deriveMessageKeys k = some (ck, mk, iv))
    (henc : _root_.aes_cbc.aes_256_cbc_encrypt m.val ck iv = .ok (.Ok ctext))
    (hshift : (md.messageVersion &&& 15#u8) <<< 4#i32 = .ok verHi)
    (hover : Usize.max < ctext.val.length + 1) :
    encryptCore md maxLen k ad m = none := by
  simp only [encryptCore, hder, henc, hshift, resultToOption_ok, Option.bind_eq_bind,
    Option.bind_some]
  split_ifs with h
  · exfalso
    simp only [List.length_cons] at h
    omega
  · rfl

/-! ## 6. Replace-list compatibility fixtures (`0 sorryAx`) -/

open libsignal_protocol.state in
/-- **Preserved generic statement witness (`0 sorryAx`):** reconstructs the earlier unbundled
generic `pqxdh_correct_extracted` signature (also recorded verbatim in
`ProtocolsTest/PQXDH/FaithfulnessCorrectness.lean`) from the restated
`pqxdh_correct_extracted_of_aead`. -/
theorem aead_old_generic_preserved {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} :=
  pqxdh_correct_extracted_of_aead
    { Rand := Rand, Msg := Msg, C := C, IdC := IdC, IdK := IdK, params := P, inputs := c,
      tsS := tsS, tsK := tsK }
    ⟨hX, hXA, hST, hSV, ⟨H, hH⟩, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEnc, hDec, hUuid, hPQ,
      ⟨Dom, hRng, hSigRng, hCoins⟩,
      ⟨hikA, hikB, hspkB, hopkB, hspkC, hopkC, hv, hAddrA, hAddrB⟩, hδ⟩ hAead m

open libsignal_protocol.state in
/-- **Conditional forward specialization (`0 sorryAx`):** derives the specialized
`libsignalMessageCipher` bound from `pqxdh_correct_extracted_of_aead` given abstract `hST`, `hSV`,
`hAead`, and `hδGen`. -/
theorem aead_specialized_of_abstract_cipher {Rand IdC IdK : Type}
    (md : CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : CipherMsg maxLen)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P₀.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P₀.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P₀.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P₀.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hAead : AEAD.PerfectlyCorrect (libsignalMessageCipher md maxLen))
    (δ : NNReal) (hδGen : KyberDeltaCorrectAfterGenerate P₀ (δ : ℝ≥0∞)) :
    1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist
      (callerFirstMessageExp { P₀ with aead := libsignalMessageCipher md maxLen }
        EntryPoints.extracted c tsS tsK m) {true} :=
  pqxdh_correct_extracted_of_aead
    { Rand := Rand, Msg := CipherMsg maxLen, C := Option protocol.SignalMessage, IdC := IdC,
      IdK := IdK, params := { P₀ with aead := libsignalMessageCipher md maxLen }, inputs := c,
      tsS := tsS, tsK := tsK }
    ⟨hX, hXA, hST, hSV, ⟨H, crypto.hkdfSha256Contract_of_rfc hH⟩,
      hPkFrom, hSkFrom, hCtFrom, hCtRef, hEnc, hDec, hUuid, hPQ,
      ⟨Dom, hRng, hSigRng, hCoins⟩,
      ⟨hikA, hikB, hspkB, hopkB, hspkC, hopkC, hv, hAddrA, hAddrB⟩,
      kyberDeltaAfterGenerate_with_aead P₀ _ (δ : ℝ≥0∞) hδGen⟩ hAead m

open libsignal_protocol.state in
/-- Verbatim statement type of the restated `pqxdh_correct_extracted` at extraction-boundary
contracts (including `signal_crypto::aes_cbc` wrappers and translation-patch adapters
`sha512_parts`, `hmac_sha256_parts`, and `hkdf_sha256`). -/
abbrev SpecializedCorrectnessType {Rand IdC IdK : Type}
    (md : CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : CipherMsg maxLen) : Prop :=
  X25519SecretContract → X25519AgreementContract → Sha512PartsTotal →
    ∀ (H : crypto.HmacSha256), crypto.HkdfSha256RfcContract H →
    Aes256CbcContract → HmacSha256PartsContract H → CipherDomain md maxLen →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef → LibcruxCiphertextRoundTrip →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal → UuidTryParseTotal →
    (∀ kp ∈ support P₀.pqKeygen, PQKeyPairShape kp) →
    ∀ (Dom : Rand → Prop), RngTotal P₀.cryptoRngInst.RngCoreInst Dom →
    RngTotal P₀.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P₀.coins, Dom r) → CoinsDrawsUniform P₀ →
    ECKeyPairValid c.ikA → ECKeyPairValid c.ikB →
    ECKeyPairValid c.spkB → (∀ kp ∈ c.opkB, ECKeyPairValid kp) →
    ECKeyPairClamped c.spkB → (∀ kp ∈ c.opkB, ECKeyPairClamped kp) →
    c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION →
    AddressFitsInMemory c.addrA → AddressFitsInMemory c.addrB →
    ∀ (δ : NNReal), LibcruxKyberDeltaCorrect P₀ δ →
    1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist
      (callerFirstMessageExp { P₀ with aead := libsignalMessageCipher md maxLen }
        EntryPoints.extracted c tsS tsK m) {true}

open libsignal_protocol.state in
/-- **Parameterized specialization witness (`0 sorryAx`):** given any witness of
`SpecializedCorrectnessType` and the extraction-boundary contracts (covering upstream crates,
opaque `signal_crypto` CBC wrappers, and translation-patch hash/HMAC/HKDF adapters), applies
cleanly at `bufParams 160`, `toyCipherMeta d`, and an abstract shaped KEM distribution `pqDist`
with `CoinsDrawsUniform` discharged automatically from `coinsDrawsFresh_buf`. -/
theorem aead_specialized_applies_at_bufParams (d : libsignal_core.address.DeviceId)
    (pqDist : ProbComp PQKeyPair) (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : CipherMsg 1024)
    (hCorr : SpecializedCorrectnessType (toyCipherMeta d) 1024
      (Fixtures.bufParams 160 (libsignalMessageCipher (toyCipherMeta d) 1024) pqDist)
      c tsS tsK m)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hSha : Sha512PartsTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hAes : Aes256CbcContract) (hHmac : HmacSha256PartsContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (δ : NNReal)
    (hδ : LibcruxKyberDeltaCorrect
      (Fixtures.bufParams 160 (libsignalMessageCipher (toyCipherMeta d) 1024) pqDist) δ) :
    let P₀ := Fixtures.bufParams 160 (libsignalMessageCipher (toyCipherMeta d) 1024) pqDist
    1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist
      (callerFirstMessageExp { P₀ with aead := libsignalMessageCipher (toyCipherMeta d) 1024 }
        EntryPoints.extracted c tsS tsK m) {true} := by
  intro P₀
  have hDraws : CoinsDrawsUniform P₀ :=
    coinsDrawsUniform_of_fresh (le_refl 1)
      (Fixtures.coinsDrawsFresh_buf 1 160 (by decide)
        (libsignalMessageCipher (toyCipherMeta d) 1024) pqDist)
  exact hCorr hX hXA hSha H hH hAes hHmac ⟨Or.inr rfl, by decide⟩
    hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEnc hDec hUuid hPQ
    (fun _ => True) Fixtures.rngTotal_buf Fixtures.rngTotal_buf (fun _ _ => trivial) hDraws
    hikA hikB hspkB hopkB hspkC hopkC hv hAddrA hAddrB δ hδ

-- Live type-ascription check: shows `pqxdh_correct_extracted` composed with
-- `Faithfulness.pqxdh_correct_extracted_toLegacy` matches the earlier `SpecializedCorrectnessType`
-- interface without introducing any `example` proof inheriting `sorryAx`.
open libsignal_protocol.state in
#guard_msgs (drop info) in
#check (fun {Rand IdC IdK : Type} (md : CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : CipherMsg maxLen) =>
    (Faithfulness.pqxdh_correct_extracted_toLegacy @pqxdh_correct_extracted md maxLen P₀ c tsS tsK
      m :
      SpecializedCorrectnessType md maxLen P₀ c tsS tsK m))

/-! ## 7. Per-fixture axiom guards confirming `0 sorryAx` on every named fixture -/

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_specs_match_contracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_specs_match_contracts

/--
info: 'Protocols.PQXDH.AEADFixtures.toyAes_satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.toyAes_satisfies_spec

/--
info: 'Protocols.PQXDH.AEADFixtures.toyHmacParts_satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.toyHmacParts_satisfies_spec

/--
info: 'Protocols.PQXDH.AEADFixtures.toyHkdf_satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.toyHkdf_satisfies_spec

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_contracts_consistent_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_contracts_consistent_model

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_toy_etm_perfectlyCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_toy_etm_perfectlyCorrect

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_toy_bad_padding_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_toy_bad_padding_rejected

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_toy_mac_tamper_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_toy_mac_tamper_rejected

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_whisperMessageKeysInfo_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_whisperMessageKeysInfo_bytes

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_domain_arithmetic_bounds' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_domain_arithmetic_bounds

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_nonempty_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_nonempty_domain

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_params_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_params_inhabited

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_pqxdh_correct_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_pqxdh_correct_pos

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_pqpk_ad_ignored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_pqpk_ad_ignored

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_allFault_not_perfectlyCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_allFault_not_perfectlyCorrect

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_none_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_none_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_reject_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_reject_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_fault_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_mac_fault_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_decrypt_overflow_maxLen_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_decrypt_overflow_maxLen_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_encrypt_aes_error_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_encrypt_aes_error_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_encrypt_overflow_prefix_returns_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_encrypt_overflow_prefix_returns_none

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_old_generic_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_old_generic_preserved

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_specialized_of_abstract_cipher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_specialized_of_abstract_cipher

/--
info: 'Protocols.PQXDH.AEADFixtures.aead_specialized_applies_at_bufParams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AEADFixtures.aead_specialized_applies_at_bufParams

end Protocols.PQXDH.AEADFixtures
