/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Core.Address.ParseFromServiceIdString
import Libsignal.Proofs.Core.Address.ServiceIdEq
import Libsignal.Proofs.Core.Curve.PublicKeyEq
import Libsignal.Proofs.Std.Alloc.String.Deref

/-! # Spec theorem for `IdentityKey::is_same_account`

`libsignal_protocol.identity_key.IdentityKey.is_same_account` returns `false` when the two public
keys differ. Otherwise it reads the name of each protocol address as a `&str` (`String::deref`),
parses each name as a service id (`ServiceId::parse_from_service_id_string`), returns `false` when
either name does not parse, and compares the two service ids.

`is_same_account_returns` states that the call returns. It takes two hypotheses. The first is that
`Uuid::try_parse` of `uuid` 1.23.4, which has no Lean body, returns on every string. The second is
that each name has at most `Usize.max` UTF-8 bytes, so that `String::deref` returns a slice. Every
Rust `String` satisfies this byte bound. The bytes of that slice are valid UTF-8, so stripping the
prefix `PNI:` does not panic.

**Source**: rust/protocol/src/identity_key.rs, lines 76:4-96:5.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.identity_key.IdentityKey

/-
natural language description:

• Compares the two public keys; if they differ, returns `false`. Otherwise parses the name of each
  address as a service id, returns `false` if either does not parse, and returns whether the two
  service ids are equal.

natural language specs:

• When `Uuid::try_parse` returns on every string, and the names of both addresses have at most
  `Usize.max` UTF-8 bytes, the call returns a Boolean.
-/

/-- **Spec theorem for `IdentityKey::is_same_account`**: when `Uuid::try_parse` returns on every
string, the account check returns on all identity keys and on all addresses whose names have at
most `Usize.max` UTF-8 bytes. The bound holds for every Rust `String`. A Lean `String` above this
bound has no slice of its bytes. -/
theorem is_same_account_returns
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (self : IdentityKey) (self_protocol_address : libsignal_core.address.ProtocolAddress)
    (other_key : IdentityKey) (other_protocol_address : libsignal_core.address.ProtocolAddress)
    (hSelf : self_protocol_address.name.utf8ByteSize ≤ Usize.max)
    (hOther : other_protocol_address.name.utf8ByteSize ≤ Usize.max) :
    ∃ b, is_same_account self self_protocol_address other_key other_protocol_address = ok b := by
  unfold is_same_account
  simp only [impl.public_key, bind_ok, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default]
  obtain ⟨e, he⟩ := libsignal_core.curve.PublicKey.eq_ok self.public_key other_key.public_key
  rw [he, bind_tc_ok, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨x, hx, -, -⟩ :=
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec _ hSelf
    have hxv := alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_isValidUTF8 _ _ hx
    obtain ⟨o, ho⟩ := libsignal_core.address.parse_from_service_id_string_ok hUuid x hxv
    rw [hx, bind_ok, ho, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some sid =>
      obtain ⟨y, hy, -, -⟩ :=
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_spec _ hOther
      have hyv := alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_isValidUTF8 _ _ hy
      obtain ⟨o1, ho1⟩ := libsignal_core.address.parse_from_service_id_string_ok hUuid y hyv
      simp only [hy, bind_ok, ho1]
      cases o1 with
      | none => exact ⟨_, rfl⟩
      | some sid1 => exact libsignal_core.address.ServiceId.eq_ok sid sid1


/-- Weakest-precondition specification for `IdentityKey::is_same_account`: succeeds when
`Uuid::try_parse` returns on every string and both address names fit in `Usize.max` UTF-8 bytes. -/
@[step]
theorem is_same_account_spec
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r)
    (self : IdentityKey) (self_protocol_address : libsignal_core.address.ProtocolAddress)
    (other_key : IdentityKey) (other_protocol_address : libsignal_core.address.ProtocolAddress)
    (hSelf : self_protocol_address.name.utf8ByteSize ≤ Usize.max)
    (hOther : other_protocol_address.name.utf8ByteSize ≤ Usize.max) :
    is_same_account self self_protocol_address other_key other_protocol_address ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := is_same_account_returns hUuid self self_protocol_address other_key
    other_protocol_address hSelf hOther
  rw [hb, WP.spec_ok]
  trivial

end libsignal_protocol.identity_key.IdentityKey
