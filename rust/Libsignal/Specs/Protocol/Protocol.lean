/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Protocol.SignalMessage

/-!
# Spec summary: `rust/protocol/src/protocol.rs` (`SignalMessage`)

This file freezes the specifications of `SignalMessage::compute_mac`,
`SignalMessage::verify_mac`, and `SignalMessage::verify_mac_with_addresses` together with the
extraction-boundary contract `HmacSha256PartsContract` on the opaque translation-patch adapter
`crypto::hmac_sha256_parts` (over `hmac` and `sha2`, left opaque due to Charon
generic-associated-type limits). Each theorem is restated with `recall` and has a `#guard_msgs`
check on the axioms it depends on.
-/

/-! ## Extraction-boundary HMAC adapter contract -/

/--
info: 'libsignal_protocol.protocol.SignalMessage.HmacSha256PartsContract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hmac_sha256_parts]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.protocol.SignalMessage.HmacSha256PartsContract

/-! ## `SignalMessage::compute_mac` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.protocol.SignalMessage in
recall libsignal_protocol.protocol.SignalMessage.compute_mac_spec
    (senderIK receiverIK : identity_key.IdentityKey)
    (mac_key message : Slice U8) (H : crypto.HmacSha256) (hHmac : HmacSha256PartsContract H)
    (hkey : mac_key.length = 32) (hlen : message.length + 66 + 64 < 2 ^ 61) :
    ∃ (tag : Array U8 8#usize) (s1 s2 : Slice U8),
      libsignal_core.curve.PublicKey.serialize senderIK.public_key = .ok s1 ∧
      libsignal_core.curve.PublicKey.serialize receiverIK.public_key = .ok s2 ∧
      protocol.SignalMessage.compute_mac senderIK receiverIK mac_key message = .ok (.Ok tag) ∧
      tag.val = (H.mac mac_key.val (s1.val ++ s2.val ++ message.val)).take 8

/--
info: 'libsignal_protocol.protocol.SignalMessage.compute_mac_spec' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.protocol.SignalMessage.compute_mac_spec

/-! ## `SignalMessage::verify_mac` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.protocol.SignalMessage in
recall libsignal_protocol.protocol.SignalMessage.verify_mac_of_compute_mac
    (sm : protocol.SignalMessage)
    (senderIK receiverIK : identity_key.IdentityKey)
    (mac_key msgPrefix : Slice U8) (mac8 : Array U8 8#usize)
    (H : crypto.HmacSha256) (hHmac : HmacSha256PartsContract H)
    (hkey : mac_key.length = 32) (hlen : msgPrefix.length + 66 + 64 < 2 ^ 61)
    (hser : sm.serialized.val = msgPrefix.val ++ mac8.val)
    (hmac : protocol.SignalMessage.compute_mac senderIK receiverIK mac_key msgPrefix =
      .ok (.Ok mac8)) :
    protocol.SignalMessage.verify_mac sm senderIK receiverIK mac_key = .ok (.Ok true)

/--
info: 'libsignal_protocol.protocol.SignalMessage.verify_mac_of_compute_mac' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hmac_sha256_parts,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.protocol.SignalMessage.verify_mac_of_compute_mac

/-! ## `SignalMessage::verify_mac_with_addresses` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.protocol.SignalMessage in
recall libsignal_protocol.protocol.SignalMessage.verify_mac_with_addresses_of_compute_mac
    (sm : protocol.SignalMessage)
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
      sm senderAddr recipientAddr senderIK receiverIK mac_key = .ok (.Ok true)

/--
info: 'libsignal_protocol.protocol.SignalMessage.verify_mac_with_addresses_of_compute_mac' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hmac_sha256_parts,
 uuid.error.Error,
 U8.Insts.CoreConvertFromDeviceId.from,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.protocol.SignalMessage.verify_mac_with_addresses_of_compute_mac
