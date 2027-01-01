/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Core.Address.StripPniPrefix
import Libsignal.Proofs.Std.Core.Option.Try

/-! # Spec theorem for `ServiceId::parse_from_service_id_string`

`libsignal_core.address.ServiceId.parse_from_service_id_string` strips the prefix `PNI:` with
`strip_pni_prefix`, parses the rest as a hyphenated UUID with the closure `try_parse_hyphenated`,
and returns a `Pni` or an `Aci` service id, or `None`. `try_parse_hyphenated` returns `None` unless
the string has 36 bytes and otherwise calls `Uuid::try_parse` of `uuid` 1.23.4, which has no Lean
body.

`parse_from_service_id_string_ok` states that the call returns on every string whose bytes are
valid UTF-8, under the hypothesis that `Uuid::try_parse` returns on every string. The theorem says
nothing about which service id it returns.

**Source**: rust/core/src/address.rs, lines 267:4-284:5 (`parse_from_service_id_string`) and
268:8-275:9 (`try_parse_hyphenated`) of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_core.address

/-
natural language description:

• Strips the prefix `PNI:` if present. Parses the rest (or the whole string) as a hyphenated UUID:
  `None` unless it has 36 bytes, else the result of `Uuid::try_parse` with the error dropped.
  Returns `Pni` of the UUID after a prefix, `Aci` of it without one, or `None`.

natural language specs:

• When `Uuid::try_parse` returns on every string, the call returns on every string whose bytes are
  valid UTF-8.
-/

/-- **Spec theorem for `try_parse_hyphenated`**, the closure of
`ServiceId::parse_from_service_id_string`: when `Uuid::try_parse` returns on every string, the call
returns. It parses only strings of 36 bytes, the length of a hyphenated UUID. -/
theorem try_parse_hyphenated_ok
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str) :
    ∃ o, ServiceId.parse_from_service_id_string.try_parse_hyphenated x = ok o := by
  unfold ServiceId.parse_from_service_id_string.try_parse_hyphenated
  simp only [core.str.Str.len, uuid.fmt.Hyphenated.LENGTH, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨r, hr⟩ := hUuid x
    rw [hr, bind_ok]
    cases r <;> exact ⟨_, rfl⟩

/-- **Spec theorem for `ServiceId::parse_from_service_id_string`**: when `Uuid::try_parse` returns
on every string, the call returns on every string whose bytes are valid UTF-8. -/
theorem parse_from_service_id_string_ok
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ∃ o, ServiceId.parse_from_service_id_string x = ok o := by
  unfold ServiceId.parse_from_service_id_string
  obtain ⟨o, ho⟩ := strip_pni_prefix_ok x hv
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨o1, ho1⟩ := try_parse_hyphenated_ok hUuid x
    simp only [ho1, bind_ok]
    cases o1 <;> simp [core.option.Option.branch_some, core.option.Option.branch_none,
      core.option.Option.from_residual_eq, SpecificServiceId.Insts.CoreConvertFromUuid.from,
      SpecificServiceId.from_uuid]
  | some u =>
    obtain ⟨o1, ho1⟩ := try_parse_hyphenated_ok hUuid u
    simp only [ho1, bind_ok]
    cases o1 <;> simp [core.option.Option.branch_some, core.option.Option.branch_none,
      core.option.Option.from_residual_eq, SpecificServiceId.Insts.CoreConvertFromUuid.from,
      SpecificServiceId.from_uuid]

/-- Weakest-precondition specification for `try_parse_hyphenated`: succeeds on every string
when `Uuid::try_parse` returns on every string. -/
@[step]
theorem try_parse_hyphenated_spec
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str) :
    ServiceId.parse_from_service_id_string.try_parse_hyphenated x ⦃ _ => True ⦄ := by
  obtain ⟨o, ho⟩ := try_parse_hyphenated_ok hUuid x
  rw [ho, WP.spec_ok]
  trivial

/-- Weakest-precondition specification for `ServiceId::parse_from_service_id_string`: succeeds
on every valid UTF-8 slice when `Uuid::try_parse` returns on every string. -/
@[step]
theorem parse_from_service_id_string_spec
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ServiceId.parse_from_service_id_string x ⦃ _ => True ⦄ := by
  obtain ⟨o, ho⟩ := parse_from_service_id_string_ok hUuid x hv
  rw [ho, WP.spec_ok]
  trivial

end libsignal_core.address
