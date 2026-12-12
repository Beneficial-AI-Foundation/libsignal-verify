/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Kem.Ciphertext
import Libsignal.Proofs.Protocol.Kem.Key

/-!
# Spec summary: `rust/protocol/src/kem.rs`

This file freezes the specifications of the items of `rust/protocol/src/kem.rs`. Each theorem is
restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.

The three theorems about `Ciphertext` cover the serialization and the deserialization of a
Kyber1024 ciphertext, and their round trip. The closures of `deserialize_spec` and
`deserialize_serialize` have two axioms of the extraction besides the logical axioms of Lean,
`core.num.niche_types.NonZeroU8Inner` and `core.num.nonzero.NonZero`. Both are also in the closures
of the two entry points. The theorems about `Key` cover serialization and show
that cloning a key returns the same key.
-/

/-! ## `Ciphertext::serialize` and `Ciphertext::deserialize` -/

open Aeneas Aeneas.Std Result libsignal_protocol in
recall libsignal_protocol.kem.Ciphertext.serialize_spec (ct : kem.Ciphertext)
    (h : ct.data.length < Usize.max) :
    kem.Ciphertext.serialize ct ⦃ s => s.val = 8#u8 :: ct.data.val ⦄

/--
info: 'libsignal_protocol.kem.Ciphertext.serialize_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.kem.Ciphertext.serialize_spec

open Aeneas Aeneas.Std Result libsignal_protocol in
recall libsignal_protocol.kem.Ciphertext.deserialize_spec (value data : Slice Std.U8)
    (hs : value.val = 8#u8 :: data.val) (hlen : data.length = 1568) :
    kem.Ciphertext.deserialize value ⦃ r =>
      r = .Ok { key_type := .Kyber1024, data := data } ⦄

/--
info: 'libsignal_protocol.kem.Ciphertext.deserialize_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.kem.Ciphertext.deserialize_spec

open Aeneas Aeneas.Std Result libsignal_protocol in
recall libsignal_protocol.kem.Ciphertext.deserialize_serialize (ct : kem.Ciphertext)
    (hlen : ct.data.length = 1568) :
    (do
      let s ← kem.Ciphertext.serialize ct
      kem.Ciphertext.deserialize s) = ok (.Ok ct)

/--
info: 'libsignal_protocol.kem.Ciphertext.deserialize_serialize' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.kem.Ciphertext.deserialize_serialize

/-! ## `Key::serialize` -/

open Aeneas Aeneas.Std Result libsignal_protocol in
recall libsignal_protocol.kem.Key.serialize_spec {T : Type} (inst : kem.KeyKind T) (k : kem.Key T)
    (h : (k.key_data.data).length < Usize.max) :
    kem.Key.serialize inst k ⦃ s => s.val = 8#u8 :: (k.key_data.data).val ⦄

/--
info: 'libsignal_protocol.kem.Key.serialize_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.kem.Key.serialize_spec

/-! ## `Key::clone` -/

open Aeneas Aeneas.Std Result libsignal_protocol in
recall libsignal_protocol.kem.Key.clone_eq {T : Type} (inst : kem.KeyKind T) (k : kem.Key T) :
    kem.Key.Insts.CoreCloneClone.clone inst k = ok k

/--
info: 'libsignal_protocol.kem.Key.clone_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.kem.Key.clone_eq
