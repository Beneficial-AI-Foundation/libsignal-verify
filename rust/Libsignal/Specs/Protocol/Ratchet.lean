/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Ratchet.InitializeInitiatorSession
import Libsignal.Proofs.Protocol.Ratchet.InitializeRecipientSession
import Libsignal.Proofs.Protocol.Ratchet.SpqrChainParams

/-!
# Spec summary: `rust/protocol/src/ratchet.rs`

This file freezes the specifications of the items of `rust/protocol/src/ratchet.rs`. Each
theorem is restated with `recall` and has a `#guard_msgs` check on the axioms it depends on.
-/

/-! ## `spqr_chain_params` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet in
recall libsignal_protocol.ratchet.spqr_chain_params_ok (self_connection : Bool) :
    ∃ cp, spqr_chain_params self_connection = .ok cp

/--
info: 'libsignal_protocol.ratchet.spqr_chain_params_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.spqr_chain_params_ok

/-! ## `initialize_initiator_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet in
recall libsignal_protocol.ratchet.initialize_initiator_session_ok
    {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.InitiatorParameters) (rk : keys.RootKey) (ck : keys.ChainKey)
    (pqr : Array Std.U8 32#usize) (ct : Slice Std.U8) (r r₁ : R)
    (kp : libsignal_core.curve.KeyPair) (s : Slice Std.U8)
    (hgen : libsignal_core.curve.KeyPair.generate rng crng r = .ok (kp, r₁))
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement kp.private_key
      parameters.their_ratchet_key = .ok (.Ok s)) (hs : s.length = 32) :
    ∃ st, initialize_initiator_session rng crng parameters rk ck pqr ct r = .ok (.Ok st, r₁)

/--
info: 'libsignal_protocol.ratchet.initialize_initiator_session_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 alloc.vec.Vec.remove,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.initialize_initiator_session_ok

/-! ## `initialize_recipient_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet in
recall libsignal_protocol.ratchet.initialize_recipient_session_ok
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.RecipientParameters) (kp : libsignal_core.curve.KeyPair)
    (rk : keys.RootKey) (ck : keys.ChainKey) (pqr : Array Std.U8 32#usize) :
    ∃ st, initialize_recipient_session parameters kp rk ck pqr = .ok (.Ok st)

/--
info: 'libsignal_protocol.ratchet.initialize_recipient_session_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.initialize_recipient_session_ok

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet in
recall libsignal_protocol.ratchet.spqr_chain_params_spec (self_connection : Bool) :
    spqr_chain_params self_connection ⦃ _ => True ⦄

/--
info: 'libsignal_protocol.ratchet.spqr_chain_params_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.spqr_chain_params_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet in
recall libsignal_protocol.ratchet.initialize_initiator_session_spec
    {R : Type _} (rng : rand_1.rng.Rng R)
    (crng : rand_core_1.CryptoRng R) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.InitiatorParameters) (rk : keys.RootKey) (ck : keys.ChainKey)
    (pqr : Array Std.U8 32#usize) (ct : Slice Std.U8) (r r₁ : R)
    (kp : libsignal_core.curve.KeyPair) (s : Slice Std.U8)
    (hgen : libsignal_core.curve.KeyPair.generate rng crng r = .ok (kp, r₁))
    (hag : libsignal_core.curve.PrivateKey.calculate_agreement kp.private_key
      parameters.their_ratchet_key = .ok (.Ok s)) (hs : s.length = 32) :
    initialize_initiator_session rng crng parameters rk ck pqr ct r ⦃ res r' =>
      (∃ st, res = .Ok st) ∧ r' = r₁ ⦄

/--
info: 'libsignal_protocol.ratchet.initialize_initiator_session_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 alloc.vec.Vec.remove,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.initialize_initiator_session_spec

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.ratchet in
recall libsignal_protocol.ratchet.initialize_recipient_session_spec
    (hinit : ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
      ∃ v : alloc.vec.Vec Std.U8, spqr.initial_state p = .ok (.Ok v))
    (parameters : pqxdh.RecipientParameters) (kp : libsignal_core.curve.KeyPair)
    (rk : keys.RootKey) (ck : keys.ChainKey) (pqr : Array Std.U8 32#usize) :
    initialize_recipient_session parameters kp rk ck pqr ⦃ res => ∃ st, res = .Ok st ⦄

/--
info: 'libsignal_protocol.ratchet.initialize_recipient_session_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.ratchet.initialize_recipient_session_spec
