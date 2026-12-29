/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.IdentityKey.IsSameAccount

/-!
# Spec summary: `rust/protocol/src/identity_key.rs`

This file freezes the specifications of the items of `rust/protocol/src/identity_key.rs`. Each
theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
`is_same_account_returns` depends on `uuid::Uuid::try_parse` and the error type of `uuid`, which
have no Lean body, on the two opaque types behind `NonZero<u8>` in the type of an address, and on
upstream `curve25519-dalek`'s `RustAx.subtle`, which states the results of `ConstantTimeEq for u8`,
`ConstantTimeEq for [T]` and `From<Choice> for bool`.
-/

open Aeneas Aeneas.Std Result libsignal_protocol.identity_key in
recall libsignal_protocol.identity_key.IdentityKey.is_same_account_returns
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (self : IdentityKey) (self_protocol_address : libsignal_core.address.ProtocolAddress)
    (other_key : IdentityKey) (other_protocol_address : libsignal_core.address.ProtocolAddress)
    (hSelf : self_protocol_address.name.utf8ByteSize ≤ Usize.max)
    (hOther : other_protocol_address.name.utf8ByteSize ≤ Usize.max) :
    ∃ b, IdentityKey.is_same_account self self_protocol_address other_key
      other_protocol_address = ok b

/--
info: 'libsignal_protocol.identity_key.IdentityKey.is_same_account_returns' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 uuid.error.Error,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.identity_key.IdentityKey.is_same_account_returns

open Aeneas Aeneas.Std Result libsignal_protocol.identity_key in
recall libsignal_protocol.identity_key.IdentityKey.is_same_account_spec
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (self : IdentityKey) (self_protocol_address : libsignal_core.address.ProtocolAddress)
    (other_key : IdentityKey) (other_protocol_address : libsignal_core.address.ProtocolAddress)
    (hSelf : self_protocol_address.name.utf8ByteSize ≤ Usize.max)
    (hOther : other_protocol_address.name.utf8ByteSize ≤ Usize.max) :
    IdentityKey.is_same_account self self_protocol_address other_key
      other_protocol_address ⦃ _ => True ⦄

/--
info: 'libsignal_protocol.identity_key.IdentityKey.is_same_account_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 uuid.error.Error,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.identity_key.IdentityKey.is_same_account_spec
