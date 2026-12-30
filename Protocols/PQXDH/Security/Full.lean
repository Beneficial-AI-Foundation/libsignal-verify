/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Defs
import Protocols.PQXDH.Security.Bridge
import Protocols.PQXDH.Security.GenFreshZero
import Protocols.PQXDH.XEdDSA
import Protocols.Models.PQXDHGen.Security

/-!
# Code-side UAKE security bounds: fault forms, no-lost-mass, and total corollaries

This file defines `fullExp` and `fullAdvantage` as abbreviations for the code-side experiment
`codeExp` and its advantage `codeAdvantage` over `uakeCode`. It states the five security theorems
that back the two headline theorems of `Protocols/PQXDH/Security.lean`:

* `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem` assemble the Diffie-Hellman and
  KEM-based advantage bounds for classical adversaries from the frozen model theorems
  `Protocols.Models.PQXDHGen.pqxdh_secure_dh` and `Protocols.Models.PQXDHGen.pqxdh_secure_pq` at
  `codeOps P.withCodeKeygen`. They add the fault probability
  `Pr[⊥] = rustRuntime.prFail (fullExp …)`. Alice's threaded generator adds no term: under the
  generator contract
  `CoinsDrawsFresh P (max 1 β.ch.challenges)`, the generator game of the reduction `genRed` has
  advantage `0` (`genFreshAdvantage_genRed_eq_zero`).
* `fullExp_noLostMass` states that `Pr[⊥] = 0` when the fault form's contracts hold together with
  `SignatureContracts` (supplying `VerifyTotal`), all six `libcrux` contracts,
  `UuidTryParseTotal`, the address-length premise `AddressFitsInMemory`, and the input-size
  premise `A.SendsFittingCodeMessages`. Its proof is deferred.
* `uakeInitiator_secure_dh_total` and `uakeInitiator_secure_kem_total` combine the fault forms with
  `fullExp_noLostMass` (discharging `SignatureContracts` from `X25519SecretContract` and
  `Sha512PartsTotal` via `signatureContracts_of_contracts`) to drop the `Pr[⊥]` term.
  `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted` in `Protocols/PQXDH/Security.lean`
  restate them with their premises bundled in `ExtractedContracts` and `ExtractedKEMContracts`.

Here `Pr[⊥]` is the probability that the experiment, run against the adversary, panics or does not
terminate, from any cause. Both fault forms cover `PrekeyKind.oneTime` and `PrekeyKind.lastResort`
for classical adversaries only. The module docstring of `Protocols/PQXDH/Security.lean` records all
scope limits and input-domain premises.

**Premise summary of the restated bounds.** Unlike an earlier formulation that used
`PartialContracts` (with partial HKDF and no generator totality on the fault bounds) and
`Adversary.SendsFittingMessages`, the restated bounds `uakeInitiator_secure_dh`,
`uakeInitiator_secure_kem`, `fullExp_noLostMass`, and the two `_total` corollaries take narrow
extraction-boundary contracts (on crates outside libsignal — `x25519-dalek`, `libcrux-ml-kem`,
and on `_total`/`_extracted` `uuid` — and on the opaque libsignal adapters
`curve25519::sha512_parts` over `sha2` and `crypto::hkdf_sha256` over `hkdf`):

* Both fault forms take total HKDF (`HkdfSha256Contract`), both generator totality views
  (`RngTotal` on `P.cryptoRngInst.RngCoreInst` and on `P.rngInst.rand_core_1RngCoreInst`),
  `X25519SecretContract`, `X25519AgreementContract`, `SignTotal`, `hPQ`, and the generator contract
  `CoinsDrawsFresh P (max 1 β.ch.challenges)`.
  The Diffie-Hellman form also takes all six `libcrux` contracts (`LibcruxPublicKeyTryFrom`,
  `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`,
  `LibcruxKyberEncapsTotal`, and `LibcruxKyberDecapsTotal`), because the decapsulation step needs
  `LibcruxKyberDecapsTotal`. The KEM-based form omits the three decapsulation contracts
  (`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, and `LibcruxKyberDecapsTotal`). Instead,
  it takes `LibcruxCiphertextRoundTrip` and `LibcruxKyberDeltaCorrect`, together with `hpk` (a
  bound `εpk` on the probability of any single public key from `P.pqKeygen`) and the budget bound
  `hβF`.
* `fullExp_noLostMass` also takes `SignatureContracts` (supplying `SignTotal` and `VerifyTotal`),
  `UuidTryParseTotal`, `AddressFitsInMemory` for both addresses, and `A.SendsFittingCodeMessages`.
  The `_total` corollaries and `_extracted` headlines replace `SignatureContracts` with the
  extraction-boundary contract `Sha512PartsTotal` on the opaque libsignal-core adapter
  `curve25519::sha512_parts` (over `sha2`), discharging `SignatureContracts` via the own-code
  theorems of `Protocols/PQXDH/XEdDSA.lean`. The KEM-based headline adds the three decapsulation
  contracts omitted by its fault form.
* The restated fault forms do not use `PartialContracts`. The frozen model theorems require total
  HKDF and total key-generation operations, so the restated forms cannot weaken those premises to
  fault-or-value forms.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT Hooks uakeSim
  AliceState BobState genPartnering DHReqs PQReqs ModelReqs mult collTerm GIn goodIn
  sigRed odhRed₅ odhRed₆ ccaRed₅ ccaRed₆ prfRed₅ prfRed₆ prfHitRed aeRed₅ aeRed₆
  genODHAdvantage genCCAAdvantage genPRFAdvantage)

namespace Protocols.PQXDH

noncomputable section

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The code-side partnered UAKE experiment `codeExp` over `uakeCode`, running the extracted
caller steps `Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`
with Bob's sessions using Kyber prekeys of kind `kind`. -/
abbrev fullExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    RustOracleComp unifSpec Bool :=
  codeExp P prm msg hasOPK kind cc A

/-- The advantage of `A` against the code-side experiment `fullExp`: the distance of its winning
probability from `1 / 2`. -/
abbrev fullAdvantage [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) : ℝ :=
  codeAdvantage P prm msg hasOPK kind cc A

/-- **Code-side UAKE security bound with fault term: Diffie-Hellman route, classical adversaries
only.**

  `Adv(A) ≤ ε_sig + q_B / 2^250 + ε_odh,5 + ε_odh,6 + ε_ae,5 + ε_ae,6 + Pr[⊥]`.

For every adversary `A` within budget `β`, the advantage of `A` in `fullExp` (covering either
`PrekeyKind.oneTime` or `PrekeyKind.lastResort`) is bounded by the frozen model's Diffie-Hellman
bound at `codeOps P.withCodeKeygen` on `dropReplays kind A` (with `(β.ch.steps : ℝ) / 2 ^ 250`
and the two `GenODH` terms grouped before the two `INT_CTXT_D` terms), plus the probability
`Pr[⊥]` that `fullExp` panics or does not terminate from any cause. The generator contract
`CoinsDrawsFresh P (max 1 β.ch.challenges)` covers Alice's threaded generator, so it adds no term.
Computational advantages are not bounded by the theorem, and there is no running-time claim.

The proof combines `codeExp_refines_threaded`, `refines_abs_sub_half`,
`threadedStoreExp_eq_dropReplays`, `genRed_eq_threaded`, `genRed_eq_fresh`,
`genFreshAdvantage_genRed_eq_zero`, `code_dhReqs` (through `coinsDrawsUniform_of_fresh`),
`dropReplays_within`, and `Protocols.Models.PQXDHGen.pqxdh_secure_dh`. See the module docstring of
`Protocols/PQXDH/Security.lean` for all scope limits. -/
theorem uakeInitiator_secure_dh [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := by
  intro o A'
  have h₀ := refines_abs_sub_half _ _ (codeExp_refines_threaded P prm msg hasOPK kind cc hX hPQ A)
  rw [threadedStoreExp_eq_dropReplays P prm msg hasOPK kind cc A] at h₀
  have h_thr := genRed_eq_threaded P prm msg hasOPK kind A'
  have h_fr := genRed_eq_fresh P prm msg hasOPK kind A'
  let pe := AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift
    (genPartnering o P.aead prm msg hasOPK kind) A'
  have h₁ : |(Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true]).toReal - 1 / 2| ≤
      |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| +
        genFreshAdvantage P (genRed P prm msg hasOPK kind A') := by
    rw [h_thr, h_fr, genFreshAdvantage]
    let g := genRed P prm msg hasOPK kind A'
    have htri := abs_sub_abs_le_abs_sub
      ((Pr{let b ← GenFreshExp P g true}[b = true]).toReal - 1 / 2)
      ((Pr{let b ← GenFreshExp P g false}[b = true]).toReal - 1 / 2)
    have heq :
        ((Pr{let b ← GenFreshExp P g true}[b = true]).toReal - 1 / 2) -
        ((Pr{let b ← GenFreshExp P g false}[b = true]).toReal - 1 / 2) =
        (Pr{let b ← GenFreshExp P g true}[b = true]).toReal -
        (Pr{let b ← GenFreshExp P g false}[b = true]).toReal := by
      ring
    rw [heq] at htri
    linarith
  have hg0 := genFreshAdvantage_genRed_eq_zero P prm msg hasOPK kind hX hPkFrom hEncL hCtRef A' β
    (dropReplays_within P prm msg hasOPK kind cc A β hβ) hFresh
  rw [hg0, add_zero] at h₁
  have h₂ := Protocols.Models.PQXDHGen.pqxdh_secure_dh o P.aead prm msg hasOPK kind
    codeValid codeShape codeGood codeCipher (1 / 2 ^ 250)
    (code_dhReqs P hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hST H hH
      Dom hRng hSigRng hCoins (coinsDrawsUniform_of_fresh (le_max_left 1 _) hFresh) hPQ)
    A' β (dropReplays_within P prm msg hasOPK kind cc A β hβ)
  unfold AKE.UAKE.partneredAdvantage at h₂
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton] at h₂
  have h₀' : fullAdvantage P prm msg hasOPK kind cc A ≤
      |(Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true]).toReal - 1 / 2| +
        (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := h₀
  have h₂' : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| ≤
      (sigRed .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage codeGood (odhRed₅ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A')
      + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') := h₂
  rw [mul_one_div] at h₂'
  linarith

/-- **Code-side UAKE security bound with fault term: KEM route, classical adversaries only.**

  `Adv(A) ≤ ε_sig + coll`
          `+ N · (δ + ε_cca,5 + ε_cca,6 + ε_prf,5 + ε_prf,6 + ε_hit + s / 2^768)`
          `+ ε_ae,5 + ε_ae,6 + Pr[⊥]`.

For every adversary `A` within budget `β` that satisfies `β.ch.steps + β.po.steps + 1 < 2 ^ 768`,
the advantage of `A` in `fullExp` (covering either `PrekeyKind.oneTime` or `PrekeyKind.lastResort`)
is bounded by the frozen model's KEM-route bound at `codeOps P.withCodeKeygen` on
`dropReplays kind A` (grouped under one factor `(mult kind β : ℝ)` with `(δ : ℝ)` and
`(β.ch.steps + β.po.steps : ℝ) / 2 ^ 768`, followed by the two `INT_CTXT_D` terms), plus the
probability `Pr[⊥]` that `fullExp` panics or does not terminate from any cause. The generator
contract `CoinsDrawsFresh P (max 1 β.ch.challenges)` covers Alice's threaded generator, so it adds
no term. There is no quantum adversary, no quantum oracle, no post-quantum signature (classical
XEdDSA `sigRed` remains), and no running-time claim. Computational advantages are not bounded by
the theorem.

The proof combines `codeExp_refines_threaded`, `refines_abs_sub_half`,
`threadedStoreExp_eq_dropReplays`, `genRed_eq_threaded`, `genRed_eq_fresh`,
`genFreshAdvantage_genRed_eq_zero`, `code_pqReqs` (through `coinsDrawsUniform_of_fresh`),
`dropReplays_within`, and `Protocols.Models.PQXDHGen.pqxdh_secure_pq`. See the module docstring of
`Protocols/PQXDH/Security.lean` for all scope limits. -/
theorem uakeInitiator_secure_kem [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := by
  intro o A'
  have h₀ := refines_abs_sub_half _ _ (codeExp_refines_threaded P prm msg hasOPK kind cc hX hPQ A)
  rw [threadedStoreExp_eq_dropReplays P prm msg hasOPK kind cc A] at h₀
  have h_thr := genRed_eq_threaded P prm msg hasOPK kind A'
  have h_fr := genRed_eq_fresh P prm msg hasOPK kind A'
  let pe := AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift
    (genPartnering o P.aead prm msg hasOPK kind) A'
  have h₁ : |(Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true]).toReal - 1 / 2| ≤
      |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| +
        genFreshAdvantage P (genRed P prm msg hasOPK kind A') := by
    rw [h_thr, h_fr, genFreshAdvantage]
    let g := genRed P prm msg hasOPK kind A'
    have htri := abs_sub_abs_le_abs_sub
      ((Pr{let b ← GenFreshExp P g true}[b = true]).toReal - 1 / 2)
      ((Pr{let b ← GenFreshExp P g false}[b = true]).toReal - 1 / 2)
    have heq :
        ((Pr{let b ← GenFreshExp P g true}[b = true]).toReal - 1 / 2) -
        ((Pr{let b ← GenFreshExp P g false}[b = true]).toReal - 1 / 2) =
        (Pr{let b ← GenFreshExp P g true}[b = true]).toReal -
        (Pr{let b ← GenFreshExp P g false}[b = true]).toReal := by
      ring
    rw [heq] at htri
    linarith
  have hg0 := genFreshAdvantage_genRed_eq_zero P prm msg hasOPK kind hX hPkFrom hEncL hCtRef A' β
    (dropReplays_within P prm msg hasOPK kind cc A β hβ) hFresh
  rw [hg0, add_zero] at h₁
  have h₂ := Protocols.Models.PQXDHGen.pqxdh_secure_pq o P.aead prm msg hasOPK kind
    codeValid codeShape codeGood codeCipher Key keyToSlice εpk (δ : ℝ≥0∞)
    A' β (dropReplays_within P prm msg hasOPK kind cc A β hβ) codeFreshIn
    (code_pqReqs P hX hXA hPkFrom hCtRef hCtRT hEncL hST H hH
      Dom hRng hSigRng hCoins (coinsDrawsUniform_of_fresh (le_max_left 1 _) hFresh) hPQ εpk hpk δ
      hδ β hβF)
  unfold AKE.UAKE.partneredAdvantage at h₂
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton] at h₂
  have h₀' : fullAdvantage P prm msg hasOPK kind cc A ≤
      |(Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true]).toReal - 1 / 2| +
        (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := h₀
  have h₂' : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage keyToSlice (ccaRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice
              (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') := h₂
  have hcard : (Fintype.card Key : ℝ) ^ 3 = 2 ^ 768 := by
    rw [card_key, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [ENNReal.coe_toReal] at h₂'
  rw [← hcard]
  linarith

/-- The code-side experiment loses no probability mass (`Pr[⊥] = 0`).

Under the curve, `libcrux`, signature (`SignatureContracts`), HKDF, and UUID totality contracts,
`fullExp` panics or diverges with probability `0` when `P.pqKeygen` produces Kyber1024-shaped
pairs, both generator views are total on a domain `Dom` containing `support P.coins`, both
addresses `prm.a` and `prm.b` fit in memory (`AddressFitsInMemory`), and `A` sends only fitting
messages (`A.SendsFittingCodeMessages`). The proof is deferred. -/
theorem fullExp_noLostMass [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages) :
    rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A) = 0 := by
  sorry

/-- **Code-side UAKE security bound without the fault term: Diffie-Hellman route, classical
adversaries only.**

  `Adv(A) ≤ ε_sig + q_B / 2^250 + ε_odh,5 + ε_odh,6 + ε_ae,5 + ε_ae,6`.

Combines `uakeInitiator_secure_dh` with `fullExp_noLostMass` (discharging `SignatureContracts`
from `hX` and `hSha` via `signatureContracts_of_contracts`) to drop the `Pr[⊥]` term.
`pqxdh_secure_dh_extracted` in `Protocols/PQXDH/Security.lean` restates this corollary with its
premises bundled in `ExtractedContracts`. -/
theorem uakeInitiator_secure_dh_total [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') := by
  let hS := signatureContracts_of_contracts hX hSha
  have h := uakeInitiator_secure_dh P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS.signTotal H hH
    Dom hRng hSigRng hCoins hPQ A β hβ hFresh
  have hfail := fullExp_noLostMass P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

/-- **Code-side UAKE security bound without the fault term: KEM route, classical adversaries
only.**

  `Adv(A) ≤ ε_sig + coll`
          `+ N · (δ + ε_cca,5 + ε_cca,6 + ε_prf,5 + ε_prf,6 + ε_hit + s / 2^768)`
          `+ ε_ae,5 + ε_ae,6`.

Combines `uakeInitiator_secure_kem` with `fullExp_noLostMass` (discharging `SignatureContracts`
from `hX` and `hSha` via `signatureContracts_of_contracts`, and taking the three `libcrux`
decapsulation totality contracts alongside `LibcruxCiphertextRoundTrip`) to drop the `Pr[⊥]` term.
`pqxdh_secure_kem_extracted` in `Protocols/PQXDH/Security.lean` restates this corollary with its
premises bundled in `ExtractedContracts` and `ExtractedKEMContracts`. -/
theorem uakeInitiator_secure_kem_total [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') := by
  let hS := signatureContracts_of_contracts hX hSha
  have h := uakeInitiator_secure_kem P prm msg hasOPK kind cc
    hX hXA hPkFrom hCtRef hCtRT hEncL hS.signTotal H hH
    Dom hRng hSigRng hCoins hPQ εpk hpk δ hδ A β hβ hβF hFresh
  have hfail := fullExp_noLostMass P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

end

end Protocols.PQXDH
