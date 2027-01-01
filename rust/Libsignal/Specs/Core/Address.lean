/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Core.Address.ServiceIdBinary
import Libsignal.Proofs.Core.Address.ParseFromServiceIdString
import Libsignal.Proofs.Core.Address.ServiceIdEq

/-!
# Spec summary: `rust/core/src/address.rs`

This file freezes the specifications of the items of `rust/core/src/address.rs`. Each theorem is
restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
-/

/-! ## `impl From<ServiceIdKind> for u8` -/

open Aeneas Aeneas.Std Result libsignal_core in
recall libsignal_core.U8.Insts.CoreConvertFromServiceIdKind.from_spec
    (value : address.ServiceIdKind) :
    U8.Insts.CoreConvertFromServiceIdKind.«from» value ⦃ result =>
      (value = .Aci → result = 0#u8) ∧
      (value = .Pni → result = 1#u8) ⦄

/--
info: 'libsignal_core.U8.Insts.CoreConvertFromServiceIdKind.from_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.U8.Insts.CoreConvertFromServiceIdKind.from_spec

/-! ## `ServiceId::kind` -/

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.ServiceId.kind_spec (self : ServiceId) :
    ServiceId.kind self ⦃ (result : ServiceIdKind) =>
      (∀ aci, self = .Aci aci → result = .Aci) ∧
      (∀ pni, self = .Pni pni → result = .Pni) ⦄

/--
info: 'libsignal_core.address.ServiceId.kind_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.ServiceId.kind_spec

/-! ## `ServiceId::raw_uuid` -/

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.ServiceId.raw_uuid_spec (self : ServiceId) :
    ServiceId.raw_uuid self ⦃ (result : uuid.Uuid) =>
      (∀ aci, self = .Aci aci → result = aci.uuid) ∧
      (∀ pni, self = .Pni pni → result = pni.uuid) ⦄

/--
info: 'libsignal_core.address.ServiceId.raw_uuid_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.ServiceId.raw_uuid_spec

/-! ## `ServiceId::service_id_fixed_width_binary` -/

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.ServiceId.service_id_fixed_width_binary_spec (self : ServiceId) :
    ServiceId.service_id_fixed_width_binary self ⦃ result =>
      (∀ aci, self = .Aci aci → Array.index_usize result 0#usize = ok 0#u8) ∧
      (∀ pni, self = .Pni pni → Array.index_usize result 0#usize = ok 1#u8) ⦄

/--
info: 'libsignal_core.address.ServiceId.service_id_fixed_width_binary_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.ServiceId.service_id_fixed_width_binary_spec

/-! ## `ServiceId::service_id_binary` -/

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.ServiceId.service_id_binary_spec (self : ServiceId) :
    ServiceId.service_id_binary self ⦃ result =>
      (∀ aci, self = .Aci aci → result.val = aci.uuid.bytes.val) ∧
      (∀ pni, self = .Pni pni → alloc.vec.Vec.index_usize result 0#usize = ok 1#u8) ⦄

/--
info: 'libsignal_core.address.ServiceId.service_id_binary_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.ServiceId.service_id_binary_spec

/-! ## `strip_pni_prefix` -/

open Aeneas Aeneas.Std Result in
recall libsignal_core.address.pni_isUTF8FirstByte (b : ByteArray) (hv : b.IsValidUTF8)
    (h4 : 4 < b.size) (h0 : b[0] = 80) (h1 : b[1] = 78) (h2 : b[2] = 73) (h3 : b[3] = 58) :
    (b[4]'h4).IsUTF8FirstByte

/--
info: 'libsignal_core.address.pni_isUTF8FirstByte' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.pni_isUTF8FirstByte

open Aeneas Aeneas.Std Result in
recall libsignal_core.address.strip_pni_prefix_ok (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ∃ o, libsignal_core.address.strip_pni_prefix x = ok o

/--
info: 'libsignal_core.address.strip_pni_prefix_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.strip_pni_prefix_ok

/-! ## `ServiceId::parse_from_service_id_string` -/

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.try_parse_hyphenated_ok
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str) :
    ∃ o, ServiceId.parse_from_service_id_string.try_parse_hyphenated x = ok o

/--
info: 'libsignal_core.address.try_parse_hyphenated_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 uuid.error.Error,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.try_parse_hyphenated_ok

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.parse_from_service_id_string_ok
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ∃ o, ServiceId.parse_from_service_id_string x = ok o

/--
info: 'libsignal_core.address.parse_from_service_id_string_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 uuid.error.Error,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.parse_from_service_id_string_ok

/-! ## `PartialEq for ServiceId` -/

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.ServiceId.eq_ok (a b : ServiceId) :
    ∃ r, ServiceId.Insts.CoreCmpPartialEqServiceId.eq a b = ok r

/--
info: 'libsignal_core.address.ServiceId.eq_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.ServiceId.eq_ok

open Aeneas Aeneas.Std Result in
recall libsignal_core.address.strip_pni_prefix_spec (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    libsignal_core.address.strip_pni_prefix x ⦃ _ => True ⦄

/--
info: 'libsignal_core.address.strip_pni_prefix_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.strip_pni_prefix_spec

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.try_parse_hyphenated_spec
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str) :
    ServiceId.parse_from_service_id_string.try_parse_hyphenated x ⦃ _ => True ⦄

/--
info: 'libsignal_core.address.try_parse_hyphenated_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 uuid.error.Error,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.try_parse_hyphenated_spec

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.parse_from_service_id_string_spec
    (hUuid : ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = ok r) (x : Str)
    (hv : (⟨⟨x.val.map (fun b => UInt8.ofNat b.val)⟩⟩ : ByteArray).IsValidUTF8) :
    ServiceId.parse_from_service_id_string x ⦃ _ => True ⦄

/--
info: 'libsignal_core.address.parse_from_service_id_string_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 uuid.error.Error,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.parse_from_service_id_string_spec

open Aeneas Aeneas.Std Result libsignal_core.address in
recall libsignal_core.address.ServiceId.eq_spec (a b : ServiceId) :
    ServiceId.Insts.CoreCmpPartialEqServiceId.eq a b ⦃ _ => True ⦄

/--
info: 'libsignal_core.address.ServiceId.eq_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_core.address.ServiceId.eq_spec
