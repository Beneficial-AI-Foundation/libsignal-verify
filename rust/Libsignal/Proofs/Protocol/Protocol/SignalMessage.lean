/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256
import Libsignal.Translated.Protocol.Funs

/-!
# Functional specifications for `protocol::SignalMessage` MAC operations

This file states the extraction-boundary contract `HmacSha256PartsContract` on the opaque
in-crate translation-patch adapter `crypto::hmac_sha256_parts` (an `update` loop and `finalize`
over `hmac` 0.13.0 and `sha2` 0.11.0, left opaque due to Charon generic-associated-type limits)
together with own-code specifications for libsignal's extracted MAC computation and checking
functions in `rust/protocol/src/protocol.rs`:

* `HmacSha256PartsContract H`: on keys shorter than `2^61` bytes and slice lists whose combined
  byte length plus the 64-byte inner HMAC block stays below `2^61` bytes, `crypto.hmac_sha256_parts`
  terminates without panicking and returns the 32-byte tag `H.mac key (parts.flatMap)`.
* `compute_mac_spec`: `SignalMessage::compute_mac` (`rust/protocol/src/protocol.rs:225-243`)
  serializes both identity public keys (33 bytes each) and returns the first 8 bytes of
  `H.mac mac_key (sender_ik_bytes ++ receiver_ik_bytes ++ message)`.
* `verify_mac_of_compute_mac`: `SignalMessage::verify_mac` (`rust/protocol/src/protocol.rs:179-192`)
  returns `Ok true` when `sm.serialized` is `msgPrefix ++ mac8` and `compute_mac` produces `mac8`
  on `msgPrefix`.
* `verify_mac_with_addresses_of_compute_mac`: `SignalMessage::verify_mac_with_addresses`
  (`rust/protocol/src/protocol.rs:194-223`) returns `Ok true` when `sm.addresses = none` (the
  backward-compatible no-address branch) and `verify_mac` succeeds; proved directly from
  `verify_mac_of_compute_mac`.

## Scope and Limits

* `SignalMessage::new` protobuf serialization (`rust/protocol/src/protocol.rs:98-147`) is not
  specified here because it calls `prost-build`-generated `proto::wire::SignalMessage::encoded_len`,
  which remains opaque in `rust/Libsignal/Translated/Protocol/FunsExternal.lean`.
* `SignalMessage::compute_mac` authenticates `(sender_identity_key, receiver_identity_key, message)`
  only; it does not bind post-quantum prekeys or outer `PreKeySignalMessage` headers, and it
  truncates HMAC-SHA256 to 8 bytes (`MAC_LENGTH = 8`).
* `verify_mac_with_addresses_of_compute_mac` covers only the `sm.addresses = none` branch;
  embedded address serialization (`addresses = some _`) is outside scope here.
* Proofs of `compute_mac_spec` and `verify_mac_of_compute_mac` are deferred;
  `verify_mac_with_addresses_of_compute_mac` is proved from `verify_mac_of_compute_mac`.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace libsignal_protocol.protocol.SignalMessage

/-- Extraction-boundary contract on the opaque in-crate translation-patch adapter
`crypto::hmac_sha256_parts` (`rust/protocol/src/crypto.rs:69-76` in the patched copy, running an
`update` loop and `finalize` over `hmac` 0.13.0 and `sha2` 0.11.0; left opaque in
`rust/Libsignal/Translated/Protocol/FunsExternal.lean` due to Charon generic-associated-type
limits).

For every key shorter than `2^61` bytes and every slice list whose total length plus the 64-byte
HMAC inner pad block is below `2^61` bytes (the SHA-256 bit-counter limit of `sha2`), the call
terminates without panicking and returns a 32-byte array equal to `H.mac key (parts.flatMap)`.
This contract does not establish that `H` computes FIPS 198-1 HMAC-SHA256; that identification is
shared external trust with `HkdfSha256RfcContract H`. -/
def HmacSha256PartsContract (H : crypto.HmacSha256) : Prop :=
  ∀ (key : Slice U8) (parts : Slice (Slice U8)),
    key.length < 2 ^ 61 → (parts.val.map (·.length)).sum + 64 < 2 ^ 61 →
    ∃ tag : Array U8 32#usize,
      _root_.crypto.hmac_sha256_parts key parts = .ok tag ∧
      tag.val = H.mac key.val (parts.val.flatMap (·.val))

/-- Specification of extracted `SignalMessage::compute_mac`
(`rust/protocol/src/protocol.rs:225-243`).

When `mac_key` has 32 bytes and `message.length + 66 + 64 < 2^61` (accounting for the two 33-byte
serialized Curve25519 identity public keys and the 64-byte HMAC inner pad), `compute_mac`
serializes both identity keys, calls `crypto::hmac_sha256_parts`, and returns the 8-byte truncated
tag `(H.mac mac_key (s1 ++ s2 ++ message)).take 8`. -/
theorem compute_mac_spec (senderIK receiverIK : identity_key.IdentityKey)
    (mac_key message : Slice U8) (H : crypto.HmacSha256) (hHmac : HmacSha256PartsContract H)
    (hkey : mac_key.length = 32) (hlen : message.length + 66 + 64 < 2 ^ 61) :
    ∃ (tag : Array U8 8#usize) (s1 s2 : Slice U8),
      libsignal_core.curve.PublicKey.serialize senderIK.public_key = .ok s1 ∧
      libsignal_core.curve.PublicKey.serialize receiverIK.public_key = .ok s2 ∧
      protocol.SignalMessage.compute_mac senderIK receiverIK mac_key message = .ok (.Ok tag) ∧
      tag.val = (H.mac mac_key.val (s1.val ++ s2.val ++ message.val)).take 8 := by
  sorry

/-- Round-trip MAC checking for extracted `SignalMessage::verify_mac`
(`rust/protocol/src/protocol.rs:179-192`).

If `sm.serialized` consists of `msgPrefix` followed by an 8-byte tag `mac8` returned by
`compute_mac senderIK receiverIK mac_key msgPrefix`, then `verify_mac` splits off the trailing
8 bytes, recomputes the tag, compares in constant time, and returns `.ok (.Ok true)`. -/
theorem verify_mac_of_compute_mac (sm : protocol.SignalMessage)
    (senderIK receiverIK : identity_key.IdentityKey)
    (mac_key msgPrefix : Slice U8) (mac8 : Array U8 8#usize)
    (H : crypto.HmacSha256) (hHmac : HmacSha256PartsContract H)
    (hkey : mac_key.length = 32) (hlen : msgPrefix.length + 66 + 64 < 2 ^ 61)
    (hser : sm.serialized.val = msgPrefix.val ++ mac8.val)
    (hmac : protocol.SignalMessage.compute_mac senderIK receiverIK mac_key msgPrefix =
      .ok (.Ok mac8)) :
    protocol.SignalMessage.verify_mac sm senderIK receiverIK mac_key = .ok (.Ok true) := by
  sorry

/-- Address-aware MAC checking for extracted `SignalMessage::verify_mac_with_addresses`
(`rust/protocol/src/protocol.rs:194-223`) on messages with `sm.addresses = none`.

When `verify_mac` accepts `sm` and the message carries no embedded addresses
(`sm.addresses = none`), `verify_mac_with_addresses` returns `.ok (.Ok true)` for any supplied
sender and recipient `ProtocolAddress`es without invoking `serialize_addresses`. -/
theorem verify_mac_with_addresses_of_compute_mac (sm : protocol.SignalMessage)
    (senderAddr recipientAddr : libsignal_core.address.ProtocolAddress)
    (senderIK receiverIK : identity_key.IdentityKey)
    (mac_key msgPrefix : Slice U8) (mac8 : Array U8 8#usize)
    (H : crypto.HmacSha256) (hHmac : HmacSha256PartsContract H)
    (hkey : mac_key.length = 32) (hlen : msgPrefix.length + 66 + 64 < 2 ^ 61)
    (haddr : sm.addresses = none)
    (hser : sm.serialized.val = msgPrefix.val ++ mac8.val)
    (hmac : protocol.SignalMessage.compute_mac senderIK receiverIK mac_key msgPrefix =
      .ok (.Ok mac8)) :
    protocol.SignalMessage.verify_mac_with_addresses
      sm senderAddr recipientAddr senderIK receiverIK mac_key = .ok (.Ok true) := by
  have hvm := verify_mac_of_compute_mac sm senderIK receiverIK mac_key msgPrefix mac8
    H hHmac hkey hlen hser hmac
  unfold protocol.SignalMessage.verify_mac_with_addresses
  simp [hvm, haddr, core.result.Result.Insts.CoreOpsTry.branch]

end libsignal_protocol.protocol.SignalMessage
