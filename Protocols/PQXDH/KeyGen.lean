/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Core.Curve.KeyPair
import Libsignal.Proofs.Core.Curve.PrivateKey
import Libsignal.Proofs.Protocol.State.PreKeyRecords
import Protocols.PQXDH.BranchHelpers
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.Params
import Protocols.Realization.RustOracleComp
import VCVio.EvalDist.EvalDistEq

/-!
# Core's `KeyPair::generate`: its distribution on `P.coins`, and `GenerateTotal`

Alice draws her generator state from `P.coins` and passes it to Core's `KeyPair::generate`. For
every distribution `P.coins`, `generate` and `readClampDerive` give the same distribution on the
returned key pair and generator state, and a fault counts only as missing mass.

The result says nothing about the bytes that `fill_bytes` returns on a state drawn from `P.coins`,
nor about the state it leaves. It does not relate Alice's key to `P.ecKeygen`, nor her
encapsulation state to `P.coins`; each of these needs a separate result.

`generateTotal_of_contracts` proves the contract `GenerateTotal` from `ClampIntegerContract` and
`X25519SecretContract`, the contracts on curve25519-dalek's `clamp_integer` and on x25519-dalek's
`StaticSecret` and public-key derivation. It uses the totality of the generator's `CryptoRng` view,
which `GenerateTotal` assumes, and not the totality of its `rand::Rng` view.

`generate_clamped` and `deserialize_clamped` state that the private key of a key pair that
`generate` returns, and a private key that `PrivateKey::deserialize` returns, is clamped
(`ECKeyPairClamped`, from `rust/Libsignal/Proofs/Protocol/State/PreKeyRecords.lean`).
-/

open Protocols.Realization

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The distribution of Core's `generate` on a state drawn from `P.coins` is the distribution of
`readClampDerive` on that state. Every event has the same probability under both, and a fault counts
only as missing mass. The statement holds for every distribution `P.coins`. It says nothing about
what `fill_bytes` returns on a state from `P.coins`, nor about the state it leaves. The two
computations are also equal as terms, by `generate_eq_readClampDerive` at each state. Use that
equation where the kind of a fault matters: the distribution does not tell a panic from a
divergence. -/
theorem generate_coins_evalDistEq (P : Params Rand Msg C IdC IdK) :
    ((do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (curve.KeyPair.generate P.rngInst P.cryptoRngInst r)) :
      RustOracleComp unifSpec (ECKeyPair × Rand)) =ᵈ
    ((do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (libsignal_core.curve.KeyPair.readClampDerive P.cryptoRngInst r)) :
      RustOracleComp unifSpec (ECKeyPair × Rand))
    := by
  have h : ∀ r : Rand, curve.KeyPair.generate P.rngInst P.cryptoRngInst r =
      libsignal_core.curve.KeyPair.readClampDerive P.cryptoRngInst r := fun r =>
    libsignal_core.curve.KeyPair.generate_eq_readClampDerive P.rngInst P.cryptoRngInst r
  simp only [h]
  exact EvalDistEq.rfl

section Total

open Aeneas Aeneas.Std Result

/-- Core's `KeyPair::generate` satisfies `GenerateTotal` when curve25519-dalek's `clamp_integer`
satisfies `ClampIntegerContract` and x25519-dalek's `StaticSecret` and public-key derivation
satisfy `X25519SecretContract`. The proof reads the generator through its `CryptoRng` view only:
the premise of `GenerateTotal` that the `rand::Rng` view is total is not used. -/
theorem generateTotal_of_contracts (hClamp : ClampIntegerContract)
    (hX : X25519SecretContract) : GenerateTotal := by
  intro R rng crng Dom hRng _ r hr
  have hgen : curve.KeyPair.generate rng crng r =
      libsignal_core.curve.KeyPair.readClampDerive crng r :=
    libsignal_core.curve.KeyPair.generate_eq_readClampDerive rng crng r
  obtain ⟨⟨r₁, s⟩, hfill, hpost⟩ := exists_ok_of_spec
    ((hRng r hr).2.2 (Array.to_slice (Array.repeat 32#usize 0#u8)))
  obtain ⟨-, hr₁⟩ := hpost
  obtain ⟨c, hc, hcc⟩ := hClamp.idem (Array.from_slice (Array.repeat 32#usize 0#u8) s)
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, a, hpk, ha⟩ := hX.derive_total sec
  have hpub : curve.PrivateKey.public_key { key := .DjbPrivateKey c } =
      .ok (.Ok { key := .DjbPublicKey a }) := by
    have h := libsignal_core.curve.PrivateKey.public_key_djb_eq c
    simp only [hcc, hsec, hpk, ha, bind_ok] at h
    exact h
  rw [hgen]
  simp only [libsignal_core.curve.KeyPair.readClampDerive, hfill, bind_ok, uncurry_apply_pair, hc,
    hsec, hpk, ha, hbytes, WP.spec_ok]
  exact ⟨hpub, hr₁⟩

end Total

section Clamped

open Aeneas Aeneas.Std Result
open libsignal_protocol.state

/-- A key pair that Core's `KeyPair::generate` returns has a clamped private key
(`ECKeyPairClamped`): its private key is curve25519 bytes on which `clamp_integer` returns the same
bytes. The premises are the contracts `ClampIntegerContract` and `X25519SecretContract` on
curve25519-dalek's `clamp_integer` and on x25519-dalek's `StaticSecret`. -/
theorem generate_clamped (hClamp : ClampIntegerContract) (hX : X25519SecretContract)
    {R : Type} (rng : rand.rng.Rng R) (crng : rand_core_1.CryptoRng R)
    (r r' : R) (kp : ECKeyPair)
    (h : curve.KeyPair.generate rng crng r = .ok (kp, r')) :
    ECKeyPairClamped kp := by
  have hgen : curve.KeyPair.generate rng crng r =
      libsignal_core.curve.KeyPair.readClampDerive crng r :=
    libsignal_core.curve.KeyPair.generate_eq_readClampDerive rng crng r
  rw [hgen] at h
  unfold libsignal_core.curve.KeyPair.readClampDerive at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨⟨r₁, s⟩, hfill, h⟩ := h
  obtain ⟨c, hc, hcc⟩ := hClamp.idem (Array.from_slice (Array.repeat 32#usize 0#u8) s)
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, a, hpk, ha⟩ := hX.derive_total sec
  simp only [uncurry_apply_pair, bind_ok, hc, hsec, hpk, ha, hbytes, Result.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨c, rfl, hcc⟩

/-- A private key that Core's `PrivateKey::deserialize` returns is clamped: it is curve25519 bytes
on which `clamp_integer` returns the same bytes. The premise is the contract
`ClampIntegerContract` on curve25519-dalek's `clamp_integer`. -/
theorem deserialize_clamped (hClamp : ClampIntegerContract)
    (s : Slice U8) (k : ECPriv)
    (h : libsignal_core.curve.PrivateKey.deserialize s = .ok (.Ok k)) :
    ∃ b, k.key = .DjbPrivateKey b ∧ curve25519_dalek.scalar.clamp_integer b = .ok b := by
  unfold libsignal_core.curve.PrivateKey.deserialize at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨r, hr, r1, hr1, cf, hcf, h⟩ := h
  rcases r with b | e
  · simp only [core.result.Result.map_err, Result.ok.injEq] at hr1
    subst hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
    subst hcf
    simp only [bind_eq_ok_iff] at h
    obtain ⟨c, hc, h⟩ := h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    obtain ⟨c', hc', hcc'⟩ := hClamp.idem b
    rw [hc] at hc'
    simp only [Result.ok.injEq] at hc'
    subst hc'
    exact ⟨c, rfl, hcc'⟩
  · open libsignal_core.curve.PrivateKey.deserialize.closure in
    simp only [core.result.Result.map_err,
      Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorCurveError.call_once, bind_tc_ok,
      Result.ok.injEq] at hr1
    subst hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq] at hcf
    subst hcf
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, Result.ok.injEq, reduceCtorEq] at h

end Clamped

end Protocols.PQXDH
