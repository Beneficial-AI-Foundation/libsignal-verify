/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Kem.Ciphertext
import Libsignal.Proofs.Protocol.Protocol.SignalMessage
import Libsignal.Translated.Protocol.Funs
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.PQXDH.Defs
import Protocols.PQXDH.Kem
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.MessageCipher.Contracts
import Protocols.PQXDH.Params
import Protocols.PQXDH.Security.Contracts
import Protocols.ToVCVio.CryptoFoundations.AEAD

/-!
# Scoped libsignal message cipher (`AEAD.Scheme`) and round-trip correctness

**Prominent Scope Disclosure:**
1. `libsignalMessageCipher` does **not** invoke `protocol.SignalMessage.new` or protobuf encoding;
   `SignalMessage.new` protobuf wire framing is currently parked because it calls
   `prost-build`-generated `proto.wire.SignalMessage.Insts.ProstMessageMessage.encoded_len`, which
   remains opaque in `rust/Libsignal/Translated/Protocol/FunsExternal.lean`.
2. In `encrypt`, the authenticated byte prefix passed to `SignalMessage.compute_mac` is
   `version_byte || raw_ciphertext` (excluding the serialized protobuf wrapper, ratchet key,
   counters, `pq_ratchet`, and `addresses`). Consequently this definition does **not** establish
   wire-format correspondence to production protobuf `SignalMessage` byte layouts.
3. Message key expansion (`32/32/16` split into `(cipher_key, mac_key, iv)` from 80 bytes of HKDF
   output under `"WhisperMessageKeys"`) is transcribed in Lean directly over the opaque
   translation-patch adapter `crypto.hkdf_sha256` (left opaque due to Charon
   generic-associated-type limits; avoiding any contract on unextracted `MessageKeys::derive_keys`).
4. `libsignalMessageCipher_perfectlyCorrect` establishes **round-trip correctness only**
   (`AEAD.PerfectlyCorrect`). Do **not** instantiate `P.aead` with `libsignalMessageCipher` in
   `INT-CTXT`, `IND-CPA`, UAKE, or key-indistinguishability bounds or fixtures.

## What is exercised

Despite parking protobuf wire framing, `libsignalMessageCipher` executes the extracted
cryptographic and authentication pipeline directly:
- HKDF-SHA256 key derivation via `_root_.crypto.hkdf_sha256` (`HkdfSha256RfcContract H`);
- AES-256-CBC with PKCS#7 padding via `_root_.aes_cbc.aes_256_cbc_encrypt` and
  `_root_.aes_cbc.aes_256_cbc_decrypt` (`Aes256CbcContract`);
- Encrypt-then-MAC authentication via extracted `protocol.SignalMessage.compute_mac`,
  `protocol.SignalMessage.verify_mac_with_addresses` (passing both `ProtocolAddress`es on
  `addresses = none`; production accepts `addresses = None` without comparing addresses, for
  backward compatibility, `rust/protocol/src/protocol.rs:187-191`), and
  `protocol.SignalMessage.body` (`HmacSha256PartsContract H`).

## Additional Limits

- **Associated data scope:** `SignalMessage.compute_mac` binds `(IK_A, IK_B, serialized_body)`
  only; the third component `ad.2.2` (`PQPK_B`) and outer `PreKeySignalMessage` headers are not
  authenticated by `SignalMessage`.
- **Deterministic IV and MAC truncation:** the IV is deterministically derived from `k` by HKDF,
  so this scheme cannot satisfy multi-query `IND-CPA`. HMAC-SHA256 tags are truncated to 8 bytes
  (`MAC_LENGTH = 8`), which is preserved verbatim and bounds correctness only.
- **Message-key schedule differs from production:** `deriveMessageKeys` calls HKDF with no salt
  on the 32-byte key `k` handed to the cipher. Production derives message keys from the chain
  key of the first Double Ratchet step: it runs `RootKey::create_chain` (`"WhisperRatchet"`) on
  the handshake root key, takes `HMAC-SHA256(chain_key, 0x01)` as input key material, and uses
  the SPQR message key as the HKDF salt (`rust/protocol/src/ratchet/keys.rs:32-35, 100-118,
  148, 172-174, 199-207`). Only the `32 / 32 / 16` split, the cipher calls, and the MAC calls
  follow production. The key separation of production's message keys from the handshake output
  is not modelled.
- **Not covered by the round-trip statement:** reuse of a `(cipher_key, iv)` pair after a sender
  state rollback or a copied session state repeats ciphertext blocks; the block padding hides
  plaintext length only up to a multiple of 16 bytes; and no AES-256-CBC block-collision term
  appears. A ciphertext-integrity statement for this cipher would need a forgery term of at
  least `q_dec / 2^64` for its 8-byte tag.
- **No wire parser or ratchet state:** typed `protocol.SignalMessage` records are exchanged
  (`SignalMessage::try_from` parsing, `addresses = some _`, Double Ratchet stepping, and SPQR
  payload processing remain outside scope). On receipt, production runs
  `ensure_receiver_chain`, `consume_message_key`, and `spqr::recv` on the untrusted `pq_ratchet`
  bytes before `verify_mac_with_addresses`, because the SPQR output is the HKDF salt of the MAC
  key (`rust/protocol/src/triple_ratchet.rs:226-269`). It discards the state changes on failure,
  and collapses every non-duplicate decryption error of a `PreKey` message into one
  `InvalidMessage` error (`rust/protocol/src/session_management.rs:432-455`). SPQR is treated as
  an external component, and its parsing of unauthenticated input before the MAC check is
  outside these statements.
- **Deferred proof:** `libsignalMessageCipher_perfectlyCorrect` is stated here with its proof
  deferred.
-/

open OracleSpec OracleComp
open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH.MessageCipher

/-- Convert an extracted `Result α` into `Option α`, mapping both panic and divergence to `none`.
All runtime faults in `encryptCore` and `decryptCore` fail closed to `none`. -/
def resultToOption {α : Type} (x : Result α) : Option α :=
  match x.match with
  | .ok a => some a
  | .vis (.fail _) _ => none
  | .div => none

@[simp] theorem resultToOption_ok {α : Type} (a : α) :
    resultToOption (Result.ok a) = some a := by
  simp [resultToOption]

@[simp] theorem resultToOption_fail {α : Type} (e : Error) :
    resultToOption (Result.fail e : Result α) = none := by
  simp [resultToOption]

@[simp] theorem resultToOption_div {α : Type} :
    resultToOption (Result.div : Result α) = none := by
  simp [resultToOption]

/-- Plaintexts of length at most `maxLen` bytes, bundled with a canonical computable
`DecidableEq` instance independent of any scoped classical `DecidableEq (Slice U8)` instance. -/
structure CipherMsg (maxLen : ℕ) where
  /-- Underlying plaintext byte slice. -/
  val : Slice U8
  /-- Proof that the plaintext fits within the `maxLen`-byte cap. -/
  property : val.length ≤ maxLen
  deriving DecidableEq

@[ext] theorem CipherMsg.ext {maxLen : ℕ} {a b : CipherMsg maxLen} (h : a.val = b.val) :
    a = b := by
  cases a; cases b; cases h; rfl

/-- Public metadata carried alongside the ciphertext in `protocol.SignalMessage` and passed to
`verify_mac_with_addresses`. None of the ratchet/counter metadata enters the scoped
`version || raw_ciphertext` MAC input while `SignalMessage.new` protobuf encoding is parked. -/
structure CipherMeta where
  /-- Wire message version byte (3 or 4 on `CipherDomain`). -/
  messageVersion : U8
  /-- Sender ratchet public key recorded in `SignalMessage`. -/
  senderRatchetKey : ECPub
  /-- Message counter recorded in `SignalMessage`. -/
  counter : U32
  /-- Previous chain counter recorded in `SignalMessage`. -/
  previousCounter : U32
  /-- Sender protocol address passed to `SignalMessage.verify_mac_with_addresses`. -/
  senderAddr : libsignal_core.address.ProtocolAddress
  /-- Recipient protocol address passed to `SignalMessage.verify_mac_with_addresses`. -/
  recipientAddr : libsignal_core.address.ProtocolAddress

/-- Concrete domain predicate for `libsignalMessageCipher`: version 3 or 4 and plaintext length
capped at `2^30` bytes.

At `maxLen ≤ 2^30`:
- `(maxLen : ℤ) + 16 ≤ Isize.max` holds on both 32-bit and 64-bit targets;
- `1 + (maxLen + 16) ≤ Usize.max` and `1 + (maxLen + 16) + 8 ≤ Usize.max` hold;
- `(1 + (maxLen + 16)) + 66 + 64 < 2^61` holds for `HmacSha256PartsContract`. -/
def CipherDomain (md : CipherMeta) (maxLen : ℕ) : Prop :=
  (md.messageVersion = 3#u8 ∨ md.messageVersion = 4#u8) ∧ maxLen ≤ 2 ^ 30

/-- Any natural number bounded by `U32.max` fits within `Usize.max` on both 32-bit and 64-bit
targets. -/
theorem le_usize_max_of_le_u32 {n : ℕ} (h : n ≤ U32.max) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with hb | hb
  · rw [hb]; exact h
  · rw [hb]; exact h.trans (by simp only [U32.max, U64.max]; scalar_tac)

/-- Explicit 18-byte ASCII literal for `"WhisperMessageKeys"`
(`rust/protocol/src/ratchet/keys.rs:107`). -/
def whisperMessageKeysInfoBytes : List U8 :=
  [ 0x57#u8, 0x68#u8, 0x69#u8, 0x73#u8, 0x70#u8, 0x65#u8, 0x72#u8,
    0x4D#u8, 0x65#u8, 0x73#u8, 0x73#u8, 0x61#u8, 0x67#u8, 0x65#u8,
    0x4B#u8, 0x65#u8, 0x79#u8, 0x73#u8 ]

/-- Slice form of `"WhisperMessageKeys"` passed as the HKDF `info` argument. -/
def whisperMessageKeysInfo : Slice U8 :=
  Slice.from whisperMessageKeysInfoBytes
    (le_usize_max_of_le_u32 (by
      have hlen : whisperMessageKeysInfoBytes.length = 18 := rfl
      rw [hlen, U32.max_eq]; decide))

/-- Zeroed 80-byte output buffer for deriving `(cipher_key, mac_key, iv)` (`32 + 32 + 16 = 80`). -/
def hkdfOutBuf80 : Slice U8 :=
  Slice.from (List.replicate 80 0#u8)
    (le_usize_max_of_le_u32 (by
      rw [List.length_replicate, U32.max_eq]; decide))

/-- Derive `(cipher_key, mac_key, iv)` of lengths `(32, 32, 16)` from a 32-byte key `k` by calling
extracted `_root_.crypto.hkdf_sha256` with no salt, `"WhisperMessageKeys"`, and an 80-byte output
buffer, then splitting the resulting 80 bytes in Lean (`32 / 32 / 16`).

Any fault, HKDF error, or unexpected buffer length maps to `none`. This transcribes the
`32 / 32 / 16` array split of `MessageKeys::derive_keys`
(`rust/protocol/src/ratchet/keys.rs:100-118`) over the opaque translation-patch adapter
`crypto.hkdf_sha256` (left opaque due to Charon generic-associated-type limits) without assuming
any contract on unextracted `MessageKeys::derive_keys`. Unlike production, it takes `k` directly
as input key material with no salt; production passes `HMAC-SHA256(chain_key, 0x01)` and the
SPQR message key as salt. -/
noncomputable def deriveMessageKeys (k : Key) : Option (Slice U8 × Slice U8 × Slice U8) := do
  let (res, out80) ← resultToOption
    (_root_.crypto.hkdf_sha256 none (Array.to_slice k) whisperMessageKeysInfo hkdfOutBuf80)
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

/-- Deterministic Encrypt-then-MAC encryption core for `libsignalMessageCipher`.

Runs `deriveMessageKeys k`, `aes_256_cbc_encrypt`, binds the version-byte left shift
`(md.messageVersion &&& 15#u8) <<< 4#i32`, builds the capacity-checked `version || raw_ciphertext`
prefix slice, computes the 8-byte MAC with extracted `SignalMessage.compute_mac` under
`({ public_key := ad.1 }, { public_key := ad.2.1 })`, and assembles a `protocol.SignalMessage`
with `addresses := none` and capacity-checked `serialized := prefix || mac8`. Any error, fault,
or slice-capacity overflow returns `none`.

**Scope note:** This does not run `SignalMessage.new` protobuf encoding; the MAC input is
`version || raw_ciphertext` only (round-trip correctness only, no production wire framing). -/
noncomputable def encryptCore (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (m : CipherMsg maxLen) : Option protocol.SignalMessage := do
  let (cipherKey, macKey, iv) ← deriveMessageKeys k
  let encRes ← resultToOption (_root_.aes_cbc.aes_256_cbc_encrypt m.val cipherKey iv)
  let ctext ← match encRes with
    | .Ok v => some v
    | .Err _ => none
  let verLo : U8 := md.messageVersion &&& 15#u8
  let verHi ← resultToOption (verLo <<< 4#i32)
  let verByte : U8 := verHi ||| protocol.CIPHERTEXT_MESSAGE_CURRENT_VERSION
  let prefixList : List U8 := verByte :: ctext.val
  if hPref : prefixList.length ≤ Usize.max then
    let prefixSlice : Slice U8 := Slice.from prefixList hPref
    let macRes ← resultToOption
      (protocol.SignalMessage.compute_mac { public_key := ad.1 } { public_key := ad.2.1 }
        macKey prefixSlice)
    match macRes with
    | .Err _ => none
    | .Ok mac8 =>
      let serList : List U8 := prefixSlice.val ++ mac8.val
      if hSer : serList.length ≤ Usize.max then
        some {
          message_version := md.messageVersion
          sender_ratchet_key := md.senderRatchetKey
          counter := md.counter
          previous_counter := md.previousCounter
          ciphertext := ctext.slice
          pq_ratchet := alloc.vec.Vec.new U8
          addresses := none
          serialized := Slice.from serList hSer
        }
      else
        none
  else
    none

/-- Encrypt-then-MAC decryption core for `libsignalMessageCipher`.

Returns `none` on `none`. On `some sm`, derives `(cipherKey, macKey, iv)`, checks the MAC first
using extracted `SignalMessage.verify_mac_with_addresses` with `md.senderAddr`, `md.recipientAddr`,
and `({ public_key := ad.1 }, { public_key := ad.2.1 })`, reads the ciphertext via extracted
`SignalMessage.body`, decrypts via `_root_.aes_cbc.aes_256_cbc_decrypt`, and checks that the
recovered plaintext length is at most `maxLen`. Any MAC rejection, error, fault, or length
overflow fails closed to `none`. -/
noncomputable def decryptCore (md : CipherMeta) (maxLen : ℕ) (k : Key)
    (ad : ECPub × ECPub × PQPub) (c : Option protocol.SignalMessage) :
    Option (CipherMsg maxLen) := do
  let sm ← c
  let (cipherKey, macKey, iv) ← deriveMessageKeys k
  let macOkRes ← resultToOption
    (protocol.SignalMessage.verify_mac_with_addresses sm md.senderAddr md.recipientAddr
      { public_key := ad.1 } { public_key := ad.2.1 } macKey)
  match macOkRes with
  | .Ok true =>
    let bodySlice ← resultToOption (protocol.SignalMessage.body sm)
    let decRes ← resultToOption (_root_.aes_cbc.aes_256_cbc_decrypt bodySlice cipherKey iv)
    match decRes with
    | .Ok ptext =>
      if hLe : ptext.slice.length ≤ maxLen then
        some ⟨ptext.slice, hLe⟩
      else
        none
    | .Err _ => none
  | _ => none

/-- Scoped libsignal message cipher packaged as an `AEAD.Scheme` for round-trip correctness.

**Scope disclosure:**
- `encrypt` does **not** run `SignalMessage.new`; it authenticates `version || raw_ciphertext`
  (excluding ratchet key, counters, `pq_ratchet`, and addresses), so there is no protobuf wire
  correspondence to production `SignalMessage` encodings.
- Key expansion is transcribed in Lean over extracted `crypto.hkdf_sha256`.
- `ad.2.2` (`PQPK_B`) is ignored, matching `SignalMessage.compute_mac`.
- Correctness-only: never use this scheme to instantiate `P.aead` in `INT-CTXT`, `IND-CPA`, UAKE,
  or key-indistinguishability bounds or fixtures. -/
noncomputable def libsignalMessageCipher (md : CipherMeta) (maxLen : ℕ) :
    AEAD.Scheme ProbComp (CipherMsg maxLen) Key (ECPub × ECPub × PQPub)
      (Option protocol.SignalMessage) where
  encrypt k ad m := pure (encryptCore md maxLen k ad m)
  decrypt k ad c := decryptCore md maxLen k ad c

/-- **Round-trip correctness of the scoped libsignal message cipher.**

Assume `CipherDomain md maxLen` (`md.messageVersion ∈ {3, 4}` and `maxLen ≤ 2^30`) and the three
extraction-boundary contracts: `HkdfSha256RfcContract H` on the opaque translation-patch adapter
`crypto::hkdf_sha256`, `Aes256CbcContract` on libsignal's opaque `signal_crypto::aes_cbc`
wrappers (left opaque because Aeneas cannot translate `cbc::Decryptor`), and
`HmacSha256PartsContract H` on the opaque translation-patch adapter `crypto::hmac_sha256_parts`
(HMAC and HKDF remain opaque due to Charon generic-associated-type limits). Then
`libsignalMessageCipher md maxLen` satisfies `AEAD.PerfectlyCorrect`, with no contract on
`MessageKeys::derive_keys` or `SignalMessage::new`.

**Scope disclosure:**
- Establishes round-trip correctness only (no confidentiality, `IND-CPA`, or `INT-CTXT` claim).
- `encrypt` authenticates `version || raw_ciphertext` rather than `SignalMessage.new`'s protobuf
  serialization, which remains parked behind opaque build-generated `encoded_len`.
- Key splitting (`32 / 32 / 16`) is transcribed in Lean over `crypto.hkdf_sha256`.
- `decrypt` exercises `SignalMessage.verify_mac_with_addresses` on `sm.addresses = none` and
  `SignalMessage.body` before `aes_256_cbc_decrypt`. -/
theorem libsignalMessageCipher_perfectlyCorrect
    (md : CipherMeta) (maxLen : ℕ) (hDom : CipherDomain md maxLen)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hAes : Aes256CbcContract) (hHmac : HmacSha256PartsContract H) :
    AEAD.PerfectlyCorrect (libsignalMessageCipher md maxLen) := by
  sorry

/-! ## Discharging `KyberDeltaCorrectAfterGenerate` from outside-crate contracts -/

section KyberDelta

open Protocols.Realization ENNReal

/-- `drawLowBytesAux` terminates on every state in `Dom` under `RngTotal`. -/
private theorem drawLowBytesAux_total {R : Type} (core : rand_core_1.RngCore R) (Dom : R → Prop)
    (hRng : RngTotal core Dom) :
    ∀ (k : ℕ) (r : R), Dom r →
      ∃ (v : List.Vector U8 k) (r' : R), drawLowBytesAux core k r = .ok (v, r') ∧ Dom r'
  | 0, r, hr => ⟨List.Vector.nil, r, rfl, hr⟩
  | k + 1, r, hr => by
    obtain ⟨⟨x, r₁⟩, hnext, hr₁⟩ := exists_ok_of_spec (hRng r hr).1
    obtain ⟨v, r₂, hrest, hr₂⟩ := drawLowBytesAux_total core Dom hRng k r₁ hr₁
    refine ⟨List.Vector.cons (UScalar.cast .U8 x) v, r₂, ?_, hr₂⟩
    unfold drawLowBytesAux
    rw [hnext, bind_ok]
    change drawLowBytesAux core k r₁ >>= _ = _
    rw [hrest]
    simp only [bind_tc_eq, bind_ok]
    rfl

/-- `encapsulate_loop` over `[0, 32)` produces the same 32-byte randomness and final RNG state as
`drawLowBytes32`. -/
private theorem encapsulate_loop_eq_drawLowBytes32 {R : Type}
    (crng : rand_core_1.CryptoRng R) (Dom : R → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (r₀ : R) (hr₀ : Dom r₀) :
    ∃ (rEnd : R) (rnd : Array U8 32#usize),
      kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop crng
        { start := 0#usize, «end» := Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8)) }
        r₀ (Array.repeat 32#usize 0#u8) = .ok (rEnd, rnd) ∧
      drawLowBytes32 crng.RngCoreInst r₀ = .ok (rnd, rEnd) ∧
      Dom rEnd := by
  obtain ⟨v0, rEnd, hv0, hrEnd⟩ := drawLowBytesAux_total crng.RngCoreInst Dom hRng 32 r₀ hr₀
  have hlen32 : (Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8))).val = 32 := by
    simp [Slice.len, Array.to_slice]
  let I : ℕ → R → Array U8 32#usize → Prop := fun k r a =>
    Dom r ∧
    (∃ (v : List.Vector U8 (32 - k)),
      drawLowBytesAux crng.RngCoreInst (32 - k) r = .ok (v, rEnd) ∧
      v.1 = v0.1.drop k) ∧
    a.val.take k = v0.1.take k
  have hstep : ∀ (i : Usize) (r : R) (a : Array U8 32#usize),
      i.val < (Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8))).val → I i.val r a →
      crng.RngCoreInst.next_u32 r ⦃ x r' =>
        I (i.val + 1) r' (a.set i (UScalar.cast .U8 x)) ⦄ := by
    intro i r a hi ⟨hr, ⟨v, hv, hvDrop⟩, htake⟩
    have hi32 : i.val < 32 := hlen32 ▸ hi
    have hsub : 32 - i.val = (32 - (i.val + 1)) + 1 := by omega
    obtain ⟨⟨x, r₁⟩, hnext, hr₁⟩ := exists_ok_of_spec (hRng r hr).1
    obtain ⟨vRest, r₂, hrest, -⟩ :=
      drawLowBytesAux_total crng.RngCoreInst Dom hRng (32 - (i.val + 1)) r₁ hr₁
    have hvList : v.1 = UScalar.cast .U8 x :: vRest.1 ∧ r₂ = rEnd := by
      revert v hv hvDrop
      rw [hsub]
      intro v hv _
      have hvEq : drawLowBytesAux crng.RngCoreInst ((32 - (i.val + 1)) + 1) r =
          .ok (List.Vector.cons (UScalar.cast .U8 x) vRest, r₂) := by
        unfold drawLowBytesAux
        rw [hnext, bind_ok]
        change drawLowBytesAux crng.RngCoreInst (32 - (i.val + 1)) r₁ >>= _ = _
        rw [hrest]
        simp only [bind_tc_eq, bind_ok]
        rfl
      rw [hvEq, Result.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨hv1, hv2⟩ := hv
      exact ⟨by rw [← hv1]; rfl, hv2⟩
    obtain ⟨hvL, hr₂⟩ := hvList
    subst hr₂
    have hv0Len : v0.1.length = 32 := v0.2
    have hdropEq : v0.1.drop i.val = v0.1[i.val] :: v0.1.drop (i.val + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hvL, hdropEq, List.cons.injEq] at hvDrop
    obtain ⟨hxEq, hrestDrop⟩ := hvDrop
    rw [hnext, WP.spec_ok]
    refine ⟨hr₁, ⟨vRest, hrest, hrestDrop⟩, ?_⟩
    have haLen : a.val.length = 32 := a.property
    have hset : (a.set i (UScalar.cast .U8 x)).val = a.val.set i.val (UScalar.cast .U8 x) := by
      simp
    have hsetLen : (a.val.set i.val (UScalar.cast .U8 x)).length = 32 := by
      rw [List.length_set, haLen]
    rw [hset, List.take_succ_eq_append_getElem (by omega),
      List.take_succ_eq_append_getElem (by omega), List.getElem_set_self (by omega),
      List.take_set_of_le (le_refl _), htake, hxEq]
  have hloop := encapsulate_loop_inv crng
    (Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8))) (by omega) I hstep
    0#usize r₀ (Array.repeat 32#usize 0#u8) (by simp) ⟨hr₀, ⟨v0, hv0, by simp⟩, by simp⟩
  obtain ⟨⟨r', rnd⟩, hloopEq, hpost⟩ := exists_ok_of_spec hloop
  simp only [WP.uncurry'_pair] at hpost
  rw [hlen32] at hpost
  obtain ⟨hr', ⟨vEnd, hvEnd, -⟩, htake32⟩ := hpost
  have hrEq : r' = rEnd := by
    change ok (List.Vector.nil, r') = ok (vEnd, rEnd) at hvEnd
    rw [Result.ok.injEq, Prod.mk.injEq] at hvEnd
    exact hvEnd.2
  subst hrEq
  have hrndEq : rnd = Array.from (n := 32#usize) v0.1 v0.2 := by
    apply Aeneas.Std.Array.ext
    have h1 : rnd.val.take 32 = rnd.val := List.take_of_length_le (by simp [rnd.property])
    have h2 : v0.1.take 32 = v0.1 := List.take_of_length_le (by simp [v0.2])
    rw [← h1, htake32, h2, Array.from_val]
  refine ⟨r', rnd, hloopEq, ?_, hr'⟩
  unfold drawLowBytes32
  rw [hv0, bind_ok]
  change pure (Array.from (n := 32#usize) v0.1 v0.2, r') = ok (rnd, r')
  rw [hrndEq]
  rfl

/-- `to_vec` on a byte slice `s` returns `{ slice := s }`. -/
private theorem to_vec_u8_eq (s : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok { slice := s } := by
  obtain ⟨v, hv, hpost⟩ :=
    exists_ok_of_spec (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
  rw [hv, show v = { slice := s } by cases v; congr; exact hpost.symm]

/-- A failing `liftResult` followed by any continuation has probability `0` of returning `true`. -/
private theorem prEvent_liftResult_fail_bind {α : Type} (e : Error)
    (f : α → RustOracleComp unifSpec Bool) :
    Pr{let b ← ((liftResult (Result.fail e) : RustOracleComp unifSpec α) >>= f)}[b = true] =
      0 := by
  rw [← rustRuntime_evalDist_true, probOutput_rustRuntime_eq_zero_iff, liftResult_fail]
  intro h
  rw [ExceptT.mem_support_iff, ExceptT.run_bind, ExceptT.run_throw, pure_bind,
    MonadAttach.support_pure, Set.mem_singleton_iff] at h
  cases h

/-- A diverging `liftResult` followed by any continuation has probability `0` of returning
`true`. -/
private theorem prEvent_liftResult_div_bind {α : Type}
    (f : α → RustOracleComp unifSpec Bool) :
    Pr{let b ← ((liftResult Result.div : RustOracleComp unifSpec α) >>= f)}[b = true] = 0 := by
  rw [← rustRuntime_evalDist_true, probOutput_rustRuntime_eq_zero_iff, liftResult_div,
    RustOracleComp.div]
  intro h
  rw [ExceptT.mem_support_iff, ExceptT.run_bind, ExceptT.run_throw, pure_bind,
    MonadAttach.support_pure, Set.mem_singleton_iff] at h
  cases h

open libcrux_ml_kem.types in
/-- Extracting `KyberDeltaCorrectAfterGenerate` directly from the outside-crate `libcrux-ml-kem`
and RNG contracts (`0 sorry`, no `StateRefinement` import). -/
theorem kyberDeltaAfterGenerate_of_libcrux {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hDraws : CoinsDrawsUniform P) (δ : NNReal) (hδ : LibcruxKyberDeltaCorrect P δ) :
    KyberDeltaCorrectAfterGenerate P (δ : ℝ≥0∞) := by
  rw [KyberDeltaCorrectAfterGenerate, KEMScheme.deltaCorrect, KEMScheme.correctnessError,
    tsub_le_iff_tsub_le]
  refine hδ.trans ?_
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace Rand := ⊤
  let _ : MeasurableSpace PQKeyPair := ⊤
  let _ : MeasurableSpace Key := ⊤
  let _ : MeasurableSpace (Key × Key) := ⊤
  let drawRnd : RustOracleComp unifSpec Key := do
    let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
    let buf := Array.repeat 32#usize 0#u8
    let (r₁, _) ← liftResult (P.cryptoRngInst.RngCoreInst.fill_bytes r buf.to_slice)
    let (b₂, _) ← liftResult (drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁)
    pure b₂
  have hSnd : rustRuntime.evalDist drawRnd = evalDist ($ᵗ Key) := by
    have hMap := congrArg (MeasureTheory.Measure.map Prod.snd) hDraws
    have hLhs : MeasureTheory.Measure.map Prod.snd (rustRuntime.evalDist (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        let buf := Array.repeat 32#usize 0#u8
        let (r₁, s) ← liftResult (P.cryptoRngInst.RngCoreInst.fill_bytes r buf.to_slice)
        let (b₂, _) ← liftResult (drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁)
        pure (Array.from_slice buf s, b₂))) =
      rustRuntime.evalDist drawRnd := by
      refine (rustRuntime.evalDist_map_eq Prod.snd Measurable.of_discrete _).symm.trans ?_
      congr 1
      simp only [drawRnd, map_bind, map_pure]
    have hRhs : MeasureTheory.Measure.map Prod.snd (evalDist ($ᵗ (Key × Key))) =
        evalDist ($ᵗ Key) := by
      rw [← _root_.evalDist_map _ Measurable.of_discrete]
      change evalDist (Prod.snd <$> ((·, ·) <$> ($ᵗ Key : ProbComp Key) <*> ($ᵗ Key))) = _
      have hEq : (Prod.snd <$> ((·, ·) <$> ($ᵗ Key : ProbComp Key) <*> ($ᵗ Key))) =
          (($ᵗ Key : ProbComp Key) >>= fun _ => ($ᵗ Key : ProbComp Key)) := by
        simp [seq_eq_bind_map, map_eq_bind_pure_comp]
      rw [hEq, evalDist_bind]
      · ext s hs
        rw [MeasureTheory.Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
        have huniv : evalDist ($ᵗ Key : ProbComp Key) Set.univ = 1 := by
          rw [← prEvent_true_eq_evalDist_apply_univ, prEvent_true_eq_one]
        simp [MeasureTheory.lintegral_const, huniv]
      · exact measurable_const
    rw [← hLhs, hMap, hRhs]
  -- Both sides start with `liftM P.pqKeygen >>= ...`; compare pointwise for each `kp`.
  rw [rustRuntime_evalDist_true, rustRuntime_evalDist_true]
  unfold libcruxKyberOK KEMScheme.correctnessExperiment kyberKemAfterGenerate kyberKem
  simp only [bind_assoc, pure_bind]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun kp => ?_)
  cases hpk :
      MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
      1568#usize kp.public_key.key_data.data using Result.cases with
  | vis i k =>
    cases i with
    | fail e =>
      have hk : Result.vis (.fail e) k = Result.fail e := by
        rw [Result.fail_eq_vis]; congr; funext x; exact x.elim
      rw [hk, prEvent_bind_eq_lintegral_of_discrete]
      simp only [prEvent_liftResult_fail_bind, MeasureTheory.lintegral_zero, zero_le]
  | div =>
    rw [prEvent_bind_eq_lintegral_of_discrete]
    simp only [prEvent_liftResult_div_bind, MeasureTheory.lintegral_zero, zero_le]
  | ret pkRes =>
    cases hsk :
        MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        3168#usize kp.secret_key.key_data.data using Result.cases with
    | vis i k =>
      cases i with
      | fail e =>
        have hk : Result.vis (.fail e) k = Result.fail e := by
          rw [Result.fail_eq_vis]; congr; funext x; exact x.elim
        rw [hk, prEvent_bind_eq_lintegral_of_discrete]
        simp only [liftResult_ok, pure_bind, prEvent_liftResult_fail_bind,
          MeasureTheory.lintegral_zero, zero_le]
    | div =>
      rw [prEvent_bind_eq_lintegral_of_discrete]
      simp only [liftResult_ok, pure_bind, prEvent_liftResult_div_bind,
        MeasureTheory.lintegral_zero, zero_le]
    | ret skRes =>
      rcases pkRes with pk | _
      · rcases skRes with sk | _
        · -- Both `try_from` succeed: rewrite `$ᵗ Key` via `hSnd` and compare pointwise.
          let f : Key → RustOracleComp unifSpec Bool := fun rnd => do
            let (ct, ss) ← liftResult (libcrux_ml_kem.mlkem1024.kyber.encapsulate pk rnd)
            let ss' ← liftResult (libcrux_ml_kem.mlkem1024.kyber.decapsulate sk ct)
            pure (decide (ss' = ss))
          let lhsKp : RustOracleComp unifSpec Bool :=
            (liftM ($ᵗ Key) : RustOracleComp unifSpec Key) >>= fun rnd =>
              liftResult (.ok (core.result.Result.Ok pk :
                core.result.Result _ core.array.TryFromSliceError)) >>= fun pkRes =>
              liftResult (.ok (core.result.Result.Ok sk :
                core.result.Result _ core.array.TryFromSliceError)) >>= fun skRes =>
              match pkRes, skRes with
              | .Ok pk', .Ok sk' => do
                let (ct, ss) ← liftResult (libcrux_ml_kem.mlkem1024.kyber.encapsulate pk' rnd)
                let ss' ← liftResult (libcrux_ml_kem.mlkem1024.kyber.decapsulate sk' ct)
                pure (decide (ss' = ss))
              | _, _ => pure false
          have hLhsEq : Pr{let b ← lhsKp}[b = true] = Pr{let b ← (drawRnd >>= f)}[b = true] := by
            simp only [lhsKp, liftResult_ok, pure_bind]
            rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
              ExceptT.evalDist_liftM]
            exact congrArg (fun μ => ∫⁻ a, Pr{let b ← f a}[b = true] ∂μ) hSnd.symm
          change Pr{let b ← lhsKp}[b = true] ≤ _
          rw [hLhsEq]
          dsimp only [drawRnd]
          simp only [bind_assoc, pure_bind]
          rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
          refine MeasureTheory.lintegral_mono_ae
            (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => ?_)
          rw [ExceptT.support_liftM] at hr
          have hrDom : Dom r := hCoins r hr
          obtain ⟨⟨r₁, s⟩, hfill, -, hr₁Dom⟩ :=
            exists_ok_of_spec ((hRng r hrDom).2.2 (Array.to_slice (Array.repeat 32#usize 0#u8)))
          obtain ⟨c, hc, -⟩ :=
            clampIntegerContract.idem (Array.from_slice (Array.repeat 32#usize 0#u8) s)
          obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
          obtain ⟨pkEc, aEc, hpkEc, haEc⟩ := hX.derive_total sec
          have hgen : curve.KeyPair.generate P.rngInst P.cryptoRngInst r =
              .ok ({ public_key := { key := .DjbPublicKey aEc },
                     private_key := { key := .DjbPrivateKey c } }, r₁) := by
            refine (libsignal_core.curve.KeyPair.generate_eq_readClampDerive _ _ _).trans ?_
            simp only [libsignal_core.curve.KeyPair.readClampDerive, hfill, bind_ok,
              uncurry_apply_pair, hc, hsec, hpkEc, haEc, hbytes]
          obtain ⟨r₂, rnd, hloop, hdraw, -⟩ :=
            encapsulate_loop_eq_drawLowBytes32 P.cryptoRngInst Dom hRng r₁ hr₁Dom
          obtain ⟨ct, ss, hencLib⟩ := hEncL pk rnd
          obtain ⟨ctRaw, hctRef, hctLen⟩ := hCtRef ct
          have hctLt : ctRaw.length < Usize.max :=
            lt_of_lt_of_le (b := 1569) (by omega)
              (le_usize_max_of_le_u32 (by rw [U32.max_eq]; decide))
          obtain ⟨ctSer, hser, hserVal⟩ := exists_ok_of_spec
            (kem.Ciphertext.serialize_spec { key_type := kp.public_key.key_type, data := ctRaw }
              hctLt)
          have hEncParam :
              kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
                P.cryptoRngInst kp.public_key.key_data r₁ =
                .ok (.Ok (Array.to_slice ss, ctRaw), r₂) := by
            have hSlice : ∀ h, Slice.from ss.val h = Array.to_slice ss :=
              fun _ => Slice.ext _ _ (by simp)
            unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
            simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hpk,
              core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, lift, hloop,
              hencLib, Array.Insts.CoreConvertAsRefSlice.as_ref, to_vec_u8_eq,
              alloc.vec.FromBoxSliceVec.from, hctRef, hSlice]
          have hEncPub : kem.KeyPublic.encapsulate P.cryptoRngInst kp.public_key r₁ =
              .ok (.Ok (Array.to_slice ss, ctSer), r₂) := by
            unfold kem.KeyPublic.encapsulate
            simp [hEncParam, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
              hser]
          simp only [hfill, liftResult_ok, pure_bind, hdraw, f, hencLib, hgen, kyberEncapsOn,
            hEncPub]
          cases hdecLib : libcrux_ml_kem.mlkem1024.kyber.decapsulate sk ct using Result.cases with
          | vis i k =>
            cases i with
            | fail e =>
              have hk : Result.vis (.fail e) k = Result.fail e := by
                rw [Result.fail_eq_vis]; congr; funext x; exact x.elim
              rw [hk, prEvent_liftResult_fail_bind]
              exact zero_le
          | div =>
            rw [prEvent_liftResult_div_bind]
            exact zero_le
          | ret ss' =>
            obtain ⟨out, hout, houtVal⟩ :=
              decapsulate_of_exported hCtRT kp.secret_key.key_data sk hsk ct ctRaw hctRef ss'
                hdecLib
            obtain ⟨desRes, hdes, hdesEq⟩ :=
              exists_ok_of_spec (kem.Ciphertext.deserialize_spec ctSer ctRaw hserVal hctLen)
            have hKeyTypeEq : kp.secret_key.key_type = .Kyber1024 := by
              cases kp.secret_key.key_type; rfl
            have hne : core.cmp.PartialEq.ne.default kem.KeyType.Insts.CoreCmpPartialEqKeyType.eq
                kem.KeyType.Kyber1024 kem.KeyType.Kyber1024 = ok false := by
              unfold core.cmp.PartialEq.ne.default kem.KeyType.Insts.CoreCmpPartialEqKeyType.eq
              simp
            have hDecSec : kem.KeySecret.decapsulate kp.secret_key ctSer = .ok (.Ok out) := by
              unfold kem.KeySecret.decapsulate
              simp [hdes, hdesEq, core.result.Result.Insts.CoreOpsTry.branch, hKeyTypeEq,
                core.cmp.PartialEq.ne.trait_default, hne, hout, core.result.Result.map_err]
            simp only [liftResult_ok, pure_bind, hDecSec]
            have hDecideEq : decide (some (core.result.Result.Ok out : KemSecret) =
                some (core.result.Result.Ok (Array.to_slice ss) : KemSecret)) =
                decide (ss' = ss) := by
              refine decide_eq_decide.mpr ?_
              simp only [Option.some.injEq, core.result.Result.Ok.injEq]
              constructor
              · intro h
                apply Aeneas.Std.Array.ext
                have hval : out.val = (Array.to_slice ss).val := congrArg Slice.val h
                simpa [houtVal] using hval
              · intro h
                subst h
                apply Slice.ext
                simpa using houtVal
            rw [hDecideEq]
        · -- `skRes = .Err _`
          simp only [liftResult_ok, pure_bind]
          rw [prEvent_bind_eq_lintegral_of_discrete]
          simp
      · -- `pkRes = .Err _`
        simp only [liftResult_ok, pure_bind]
        rw [prEvent_bind_eq_lintegral_of_discrete]
        simp

/-- `kyberKemAfterGenerate` ignores the `aead` field of `Params`. -/
theorem kyberKemAfterGenerate_with_aead {Rand Msg C IdC IdK : Type}
    (P₀ : Params Rand Msg C IdC IdK)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C) :
    kyberKemAfterGenerate { P₀ with aead := ae } = kyberKemAfterGenerate P₀ :=
  rfl

/-- `KyberDeltaCorrectAfterGenerate` is invariant under replacing `P₀.aead`. -/
theorem kyberDeltaAfterGenerate_with_aead {Rand Msg C IdC IdK : Type}
    (P₀ : Params Rand Msg C IdC IdK)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C) (δ : ℝ≥0∞)
    (h : KyberDeltaCorrectAfterGenerate P₀ δ) :
    KyberDeltaCorrectAfterGenerate { P₀ with aead := ae } δ := by
  unfold KyberDeltaCorrectAfterGenerate
  rw [kyberKemAfterGenerate_with_aead]
  exact h

end KyberDelta

end Protocols.PQXDH.MessageCipher
