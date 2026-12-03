/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Ratchet.Keys.RootKey.CreateChain

/-!
# Spec summary: `rust/protocol/src/ratchet/keys.rs`

This file freezes the specifications of the items of `rust/protocol/src/ratchet/keys.rs`. Each
theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
-/

/-! ## `RootKey::create_chain` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet.keys
  libsignal_protocol.ratchet.keys.RootKey in
recall libsignal_protocol.ratchet.keys.RootKey.create_chain_ok
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (root : RootKey) (their : libsignal_core.curve.PublicKey)
    (our : libsignal_core.curve.PrivateKey) (s : Slice Std.U8) (hs : s.length = 32)
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement our their = .ok (.Ok s)) :
    ∃ rk ck, create_chain root their our = .ok (.Ok (rk, ck))

/--
info: 'libsignal_protocol.ratchet.keys.RootKey.create_chain_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.keys.RootKey.create_chain_ok
