/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256

/-! # Spec theorem for `RootKey::create_chain`

`create_chain` computes the agreement of our ratchet private key with their ratchet public key and
derives 64 bytes from it with HKDF-SHA256, with the root key as salt and the label `WhisperRatchet`
as info. The first 32 bytes are the new root key and the last 32 the new chain key, at index `0`.

`create_chain_ok` says that the call returns when the agreement returns 32 bytes, under the
RFC 5869 contract `HkdfSha256RfcContract` for the opaque `crypto::hkdf_sha256`. The salt, the
agreement and the label are in the domain of the contract, and the buffer has 64 bytes, so the
helper returns `Ok` and the two copies of 32 bytes do not panic.

**Source**: rust/protocol/src/ratchet/keys.rs, lines 203:4-226:5 (`RootKey::create_chain`) of the
work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.ratchet.keys.RootKey

/-
natural language description:

• Computes the agreement of the two ratchet keys, derives 64 bytes with HKDF-SHA256 (salt: the
  root key; info: `WhisperRatchet`), and splits them into a new root key and a new chain key.

natural language specs:

• If the agreement returns 32 bytes, then under the RFC 5869 contract the call returns `Ok` of a
  root key and a chain key.
-/

/-- A call that satisfies a postcondition returns a value that satisfies it. -/
private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = .ok v ∧ p v := by
  cases m <;> simp_all

/-- **Spec theorem for `RootKey.create_chain`**: under the RFC 5869 contract for the MAC interface
`H`, if the agreement of `our` with `their` returns 32 bytes, the call returns a root key and a
chain key. -/
theorem create_chain_ok (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (root : RootKey) (their : libsignal_core.curve.PublicKey)
    (our : libsignal_core.curve.PrivateKey) (s : Slice Std.U8) (hs : s.length = 32)
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement our their = .ok (.Ok s)) :
    ∃ rk ck, create_chain root their our = .ok (.Ok (rk, ck)) := by
  have hspec := hH (some (Array.to_slice root.key)) s
    (Array.to_slice (Array.make 14#usize [87#u8, 104#u8, 105#u8, 115#u8, 112#u8, 101#u8, 114#u8,
      82#u8, 97#u8, 116#u8, 99#u8, 104#u8, 101#u8, 116#u8]))
    (Array.to_slice (Array.repeat 64#usize 0#u8)) (by simp [crypto.hashLen]) (by
      refine ⟨?_, ?_, ?_⟩ <;> simp [hs])
  obtain ⟨⟨r, out⟩, hcall, hr, hlen, -⟩ := exists_ok_of_spec hspec
  subst hr
  unfold create_chain
  rw [hag]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, lift]
  simp [Array.to_slice_mut, core.result.Result.expect, hcall, core.array.Array.index,
    core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.Slice.copy_from_slice]
  have h64 : out.val.length = 64 := by simpa using hlen
  have hv : ((Array.repeat 64#usize 0#u8).from_slice out).val = out.val :=
    Array.from_slice_val _ _ (by simpa using h64)
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, Slice.len, hv, h64,
    Array.to_slice, Slice.drop]

/-- Weakest-precondition specification for `RootKey.create_chain`: under the RFC 5869 contract
and a 32-byte key agreement, the call succeeds with an `Ok` root-key/chain-key pair. -/
@[step]
theorem create_chain_spec (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (root : RootKey) (their : libsignal_core.curve.PublicKey)
    (our : libsignal_core.curve.PrivateKey) (s : Slice Std.U8) (hs : s.length = 32)
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement our their = .ok (.Ok s)) :
    create_chain root their our ⦃ r => ∃ rk ck, r = .Ok (rk, ck) ⦄ := by
  obtain ⟨rk, ck, h⟩ := create_chain_ok H hH root their our s hs hag
  rw [h, WP.spec_ok]
  exact ⟨rk, ck, rfl⟩

end libsignal_protocol.ratchet.keys.RootKey
