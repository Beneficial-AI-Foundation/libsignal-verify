/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Premises
import Protocols.PQXDH.FG.Premises
import Protocols.PQXDH.Security.Requirements
import Protocols.PQXDH.Torsion
import Protocols.PQXDH.XEdDSA

/-!
# FG model requirements at `codeOps P.toParams.withCodeKeygen`

This file establishes `FGModelReqs`, `FGThm52Reqs`, and `FGThm51Reqs` at
`codeOps P.toParams.withCodeKeygen` with explicit key space `κ := Key`, encoding
`enc := keyToSlice`, agreement-equivalence normalisation `codeDHNorm`, and Curve25519
unpredictability constants `ε_ecpk = 1 / 2 ^ 250` and `ε_dh = 1 / 2 ^ 250`:

* `keyToSlice_injective`: proved with zero `sorry` (`Function.Injective keyToSlice`).
* `code_pubCanonical`: proved with zero `sorry` via `derivedCanonical_of_contracts`.
* `code_aliceDrawSuccess`: proved with zero `sorry` for arbitrary submitted KEM keys by
  splitting on `pk.key_data.data.length = 1568` (`kyberEncapsBadLength_of_libcrux` vs
  `kyberEncapsBackend_of_libcrux` + `generateTotal_of_contracts`).
* `x25519_clamped_agree_equiv_iff`, `code_dhNorm_spec`, and `code_ecPubUnpredictable`: the
  three deferred Curve25519 algebraic facts supporting `DHNormSpec` and `EcPubUnpredictable`.
* `code_fgModelReqs`, `code_fgThm52Reqs`, and `code_fgThm51Reqs`: assemble the FG requirement
  bundles from `FGFaultContracts` (discharging `SignTotal` via `signTotal_of_contracts` from
  `X25519SecretContract` and `Sha512PartsTotal`) and `FGExtractedKEMContracts`.
-/

open OracleSpec OracleComp NNReal ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans PubCanonical)
open Protocols.Models.PQXDHGen.FG (DHNormSpec EcPubUnpredictable FGModelReqs FGThm52Reqs
  FGThm51Reqs)

namespace Protocols.PQXDH.FG

noncomputable section

open scoped Protocols.PQXDH

/-- Encoding 32-byte `Key` values as `Slice U8` via `keyToSlice` is injective. -/
theorem keyToSlice_injective : Function.Injective keyToSlice := by
  intro x y h
  have hval : x.val = y.val := by
    simpa [keyToSlice, Aeneas.Std.Array.val_to_slice] using congrArg Slice.val h
  exact Aeneas.Std.Array.ext x y hval

/-- Under `X25519SecretContract`, every valid EC key pair has a canonical public key. -/
theorem code_pubCanonical {Rand : Type} (P : FGParams Rand) (hX : X25519SecretContract) :
    PubCanonical (codeOps P.toParams.withCodeKeygen) codeValid := by
  intro x hx
  exact Copy.returnedOr_of_eq_ok (derivedCanonical_of_contracts hX x.2 x.1 hx)

/-- Under `X25519SecretContract` and the libcrux encapsulation contracts, any successful
`aliceDraw pk` (even on an adversary-chosen `pk`) returns a valid EC key pair and a 32-byte
shared secret. -/
theorem code_aliceDrawSuccess {Rand : Type} (P : FGParams Rand)
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    ∀ (pk : PQPub), ∀ z ∈ support ((codeOps P.toParams.withCodeKeygen).aliceDraw pk),
      ∀ a ss ct, z = (.ok a, .ok (ss, ct)) → codeValid a ∧ codeGood ss := by
  intro pk z hz a ss ct hzeq
  change z ∈ support (codeAliceDraw P.toParams.withCodeKeygen pk <$> P.coins) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hG : GenerateTotal := generateTotal_of_contracts hX
  obtain ⟨⟨kp, s⟩, hgen, hpost⟩ :=
    exists_ok_of_spec (hG P.rngInst P.cryptoRngInst Dom hRng hSigRng r (hCoins r hr))
  simp only [WP.uncurry'] at hpost
  obtain ⟨hkp, hs⟩ := hpost
  have hg : codeGenerate P.rngInst P.cryptoRngInst r = (.ok (ecRep kp), s) :=
    Copy.returnedOr_of_eq_ok (by simp [hgen]; rfl)
  have hcad : codeAliceDraw P.toParams.withCodeKeygen pk r =
      (.ok (ecRep kp), (codeEncaps P.cryptoRngInst pk s).1) := by
    dsimp only [codeAliceDraw, Params.withCodeKeygen, FGParams.toParams]
    rw [hg]
  rw [hcad] at hzeq
  injection hzeq with ha henc_eq
  injection ha with ha_eq
  subst ha_eq
  refine ⟨hkp, ?_⟩
  by_cases hlen : pk.key_data.data.length = 1568
  · obtain ⟨ss', _, ct', r', henc, hss', -, -⟩ :=
      encapsulate_ok (kyberEncapsBackend_of_libcrux hPkFrom hEncL hCtRef)
        P.cryptoRngInst Dom hRng pk s hlen hs
    have hce : codeEncaps P.cryptoRngInst pk s = (.ok (ss', ct'), r') :=
      Copy.returnedOr_of_eq_ok (by simp [henc, answerExcept]; rfl)
    rw [hce] at henc_eq
    injection henc_eq with hpair
    injection hpair with hss_eq _
    subst hss_eq
    exact hss'
  · exfalso
    have hbad := kyberEncapsBadLength_of_libcrux hPkFrom P.cryptoRngInst pk.key_data s hlen
    have henc_err :
        kem.KeyPublic.encapsulate P.cryptoRngInst pk s =
          .ok (.Err (error.SignalProtocolError.BadKEMKeyLength pk.key_type
            (Slice.len pk.key_data.data)), s) := by
      open kem.KeyPublic.encapsulate.closure.Insts in
      unfold kem.KeyPublic.encapsulate
      simp [hbad, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        CoreOpsFunctionFnOnceTupleBadKEMKeyLengthSignalProtocolError.call_once,
        kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref]
    have hce : codeEncaps P.cryptoRngInst pk s =
        (.error (error.SignalProtocolError.BadKEMKeyLength pk.key_type
          (Slice.len pk.key_data.data)), s) :=
      Copy.returnedOr_of_eq_ok (by simp [henc_err, answerExcept]; rfl)
    rw [hce] at henc_eq
    cases henc_eq

/-- Agreement-equivalence of encoded u-coordinates under RFC 7748 clamped Curve25519 scalars is
independent of the scalar: `X25519 a u = X25519 a v ↔ X25519 b u = X25519 b v`. -/
theorem x25519_clamped_agree_equiv_iff (a b u v : Vector UInt8 32) :
    curve25519.X25519 a u = curve25519.X25519 a v ↔
      curve25519.X25519 b u = curve25519.X25519 b v := by
  sorry

/-- `codeDHNorm` satisfies `DHNormSpec` at `codeOps P.toParams.withCodeKeygen` under
`X25519SecretContract` and `X25519AgreementContract`. -/
theorem code_dhNorm_spec {Rand : Type} (P : FGParams Rand)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract) :
    DHNormSpec (codeOps P.toParams.withCodeKeygen) codeValid codeDHNorm := by
  sorry

/-- Normalised Curve25519 public keys drawn by `ecKeys` and `aliceDraw` hit any fixed class with
probability at most `1 / 2 ^ 250`. -/
theorem code_ecPubUnpredictable {Rand : Type} (P : FGParams Rand)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hDraws : CoinsDrawsUniform P.toParams)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    EcPubUnpredictable (codeOps P.toParams.withCodeKeygen) codeDHNorm (1 / 2 ^ 250) := by
  sorry

/-- Assemble `FGModelReqs` at `codeOps P.toParams.withCodeKeygen` from `FGFaultContracts` (for
any `q ≥ 1`). -/
theorem code_fgModelReqs {Rand : Type} (P : FGParams Rand) {q : ℕ} (hq : 1 ≤ q)
    (hC : FGFaultContracts P q) :
    FGModelReqs (codeOps P.toParams.withCodeKeygen) codeValid codeShape codeGood codeCipher
      codeDHNorm (1 / 2 ^ 250) := by
  obtain ⟨H, hH⟩ := hC.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  have hST : SignTotal := signTotal_of_contracts hC.x25519Secret hC.sha512
  have hUniform := coinsDrawsUniform_of_fresh hq hC.drawsFresh
  exact
    { code_modelReqs P.toParams hC.x25519Secret hC.x25519Agreement hC.pkFrom hC.ctRef
        hC.encapsTotal hST H hH Dom hRng hSigRng hCoins hC.pqKeyShape with
      pubCanonical := code_pubCanonical P hC.x25519Secret
      dhNormSpec := code_dhNorm_spec P hC.x25519Secret hC.x25519Agreement
      decapsGood := code_decapsGood P.toParams hC.skFrom hC.ctFrom hC.decapsTotal hC.pqKeyShape
      ecPubUnpredictable := code_ecPubUnpredictable P hC.x25519Secret hC.x25519Agreement
        hUniform Dom hRng hSigRng hCoins
      aliceDrawSuccess := code_aliceDrawSuccess P hC.x25519Secret hC.pkFrom hC.encapsTotal
        hC.ctRef Dom hRng hSigRng hCoins }

/-- Assemble `FGThm52Reqs` at `codeOps P.toParams.withCodeKeygen` with `κ := Key`,
`enc := keyToSlice`, `ε_ecpk = 1 / 2 ^ 250`, and `δ`. -/
theorem code_fgThm52Reqs {Rand : Type} (P : FGParams Rand) {q : ℕ} (hq : 1 ≤ q)
    (hC : FGFaultContracts P q) {ε_pk : ℝ} {δ : ℝ≥0}
    (hK : FGExtractedKEMContracts P ε_pk δ) :
    FGThm52Reqs (codeOps P.toParams.withCodeKeygen) keyToSlice codeValid codeShape codeGood
      codeCipher codeDHNorm (1 / 2 ^ 250) ε_pk (δ : ℝ≥0∞) := by
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  have hUniform := coinsDrawsUniform_of_fresh hq hC.drawsFresh
  exact
    { code_fgModelReqs P hq hC with
      pkUnpredictable := code_pkUnpredictable P.toParams ε_pk hK.pkMaxProb
      kemDeltaCorrect := code_same_delta P.toParams.withCodeKeygen (δ : ℝ≥0∞)
        (kyberDeltaAfterGenerate_of_contracts P.toParams hC.x25519Secret hC.pkFrom
          hC.encapsTotal hC.ctRef hK.ctRoundTrip Dom hRng hSigRng hCoins hUniform δ hK.deltaCorrect)
      deltaNeTop := ENNReal.coe_ne_top
      encGood := fun k => by simp [codeGood, keyToSlice]
      encInj := keyToSlice_injective }

/-- Assemble `FGThm51Reqs` at `codeOps P.toParams.withCodeKeygen` with `ε_ecpk = 1 / 2 ^ 250`
and `ε_dh = 1 / 2 ^ 250`. -/
theorem code_fgThm51Reqs {Rand : Type} (P : FGParams Rand) {q : ℕ} (hq : 1 ≤ q)
    (hC : FGFaultContracts P q) {ε_pk : ℝ} {δ : ℝ≥0}
    (hK : FGExtractedKEMContracts P ε_pk δ) :
    FGThm51Reqs (codeOps P.toParams.withCodeKeygen) keyToSlice codeValid codeShape codeGood
      codeCipher codeDHNorm (1 / 2 ^ 250) ε_pk (1 / 2 ^ 250) (δ : ℝ≥0∞) := by
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  have hUniform := coinsDrawsUniform_of_fresh hq hC.drawsFresh
  exact
    { code_fgThm52Reqs P hq hC hK with
      agreeUnpredictable := code_aliceAgreeUnpredictable P.toParams hC.x25519Secret
        hC.x25519Agreement hUniform Dom hRng hSigRng hCoins }

end

end Protocols.PQXDH.FG
