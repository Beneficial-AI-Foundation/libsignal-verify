/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Core.Funs

/-! # Spec theorem for `PartialEq for ServiceId`

`libsignal_core.address.ServiceId.Insts.CoreCmpPartialEqServiceId.eq` is the derived equality of
`ServiceId`. It compares the discriminants and, when they are equal, the UUIDs of the two values.
The extracted body has a `panic` branch for each pair of different variants, which the
discriminant test excludes. `ServiceId.eq_ok` states that the comparison returns.

**Source**: rust/core/src/address.rs, lines 184:28-184:37 of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_core.address

/-
natural language description:

• Compares the variants of the two service ids; if they are the same, compares their UUIDs byte
  by byte; otherwise returns `false`.

natural language specs:

• The comparison returns a Boolean for every pair of service ids.
-/

/-- **Spec theorem for the derived `PartialEq` of `ServiceId`**: the comparison returns. It
compares the variants first and the UUIDs of equal variants, so its two `panic` branches, for two
different variants, are not reached. -/
theorem ServiceId.eq_ok (a b : ServiceId) :
    ∃ r, ServiceId.Insts.CoreCmpPartialEqServiceId.eq a b = ok r := by
  unfold ServiceId.Insts.CoreCmpPartialEqServiceId.eq
  cases a <;> cases b <;>
    simp [read_discriminant, SpecificServiceId.Insts.CoreCmpPartialEqSpecificServiceId.eq,
      uuid.Uuid.Insts.CoreCmpPartialEqUuid.eq]

/-- Weakest-precondition specification for `PartialEq` on `ServiceId`: the comparison succeeds
for every pair of service ids. -/
@[step]
theorem ServiceId.eq_spec (a b : ServiceId) :
    ServiceId.Insts.CoreCmpPartialEqServiceId.eq a b ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := ServiceId.eq_ok a b
  rw [hr, WP.spec_ok]
  trivial

end libsignal_core.address
