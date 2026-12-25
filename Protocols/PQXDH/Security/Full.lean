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
import Protocols.PQXDH.Security.GenFresh
import Protocols.Models.PQXDHGen.Security

/-!
# Code-side UAKE security bounds: fault forms, no-lost-mass, and total corollaries

This file defines `fullExp` and `fullAdvantage` as abbreviations for the code-side experiment
`codeExp` and its advantage `codeAdvantage` over `uakeCode`, and states the five security theorems
backing the two headline theorems of `Protocols/PQXDH/Security.lean`:

* `uakeInitiator_secure_dh` and `uakeInitiator_secure_pq` assemble the concrete Diffie-Hellman and
  post-quantum advantage bounds for classical adversaries from the frozen model theorems
  `Protocols.Models.PQXDHGen.pqxdh_secure_dh` and `Protocols.Models.PQXDHGen.pqxdh_secure_pq` at
  `codeOps P.withCodeKeygen`, adding the generator distinguishing term `genFreshAdvantage` and the
  fault probability `Pr[⊥] = rustRuntime.prFail (fullExp …)`.
* `fullExp_noLostMass` states that `Pr[⊥] = 0` when, in addition to the fault form's contracts,
  `SignatureContracts` (supplying `VerifyTotal`), all six `libcrux` contracts,
  `UuidTryParseTotal`, the address-length premise `AddressFitsInMemory`, and the adversary
  input-size premise `A.SendsFittingCodeMessages` hold. Its proof is deferred.
* `uakeInitiator_secure_dh_total` and `uakeInitiator_secure_pq_total` combine the fault forms with
  `fullExp_noLostMass` to drop the `Pr[⊥]` term. `pqxdh_secure_dh_extracted` and
  `pqxdh_secure_pq_extracted` in `Protocols/PQXDH/Security.lean` restate them.

Here `Pr[⊥]` is the probability that the experiment, run against the adversary, panics or does not
terminate, from any cause. Both fault forms cover `PrekeyKind.oneTime` and `PrekeyKind.lastResort`
for classical adversaries only; the module docstring of `Protocols/PQXDH/Security.lean` records all
scope limits and input-domain premises.

**Supersession of earlier contract-usage notes.** The restated bounds `uakeInitiator_secure_dh`,
`uakeInitiator_secure_pq`, `fullExp_noLostMass` and the two `_total` corollaries supersede the
older contract-usage notes in `Protocols/CONTRACTS.md` (the earlier sections that describe partial
HKDF and omit generator totality on the fault bounds) and in `Protocols/PQXDH/Security/Defs.lean`
(the older single-step game and message-premise notes). The premises of the restated statements
are as follows.

* Both fault forms take total HKDF (`HkdfSha256Contract`), both generator totality views
  (`RngTotal` on `P.cryptoRngInst.RngCoreInst` and on `P.rngInst.rand_core_1RngCoreInst`),
  `X25519SecretContract`, `X25519AgreementContract`, `SignTotal`, `CoinsDrawsUniform` and `hPQ`.
  The Diffie-Hellman form additionally takes all six `libcrux` contracts
  (`LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
  `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal`), because the
  code-side decapsulation step needs `LibcruxKyberDecapsTotal`. The post-quantum form omits the
  three decapsulation contracts (`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
  `LibcruxKyberDecapsTotal`) and instead takes `LibcruxCiphertextRoundTrip` and
  `LibcruxKyberDeltaCorrect`, together with the premise `hpk` (a bound `εpk` on the probability of
  any single public key from `P.pqKeygen`) and the budget bound `hβF`.
* `fullExp_noLostMass` and the `_total` and `_extracted` headlines additionally take
  `SignatureContracts` (supplying `SignTotal` and `VerifyTotal`), `UuidTryParseTotal`,
  `AddressFitsInMemory` for both addresses and `A.SendsFittingCodeMessages`. The post-quantum
  headline also takes the three decapsulation contracts that its fault form omits.
* `PartialContracts` is not used by the restated fault forms. This is a limit of the frozen model
  theorems, which require total HKDF and total key-generation operations, so the restated forms
  do not weaken those premises to fault-or-value forms.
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

/-- **Code-side UAKE security, Diffie-Hellman bound with fault term (classical adversaries only).**

For every adversary `A` within budget `β`, the advantage of `A` in `fullExp` (covering either
`PrekeyKind.oneTime` or `PrekeyKind.lastResort`) is bounded by the frozen model's concrete
Diffie-Hellman bound at `codeOps P.withCodeKeygen` on `dropReplays kind A`, plus
`genFreshAdvantage` for Alice's threaded generator, plus the probability `Pr[⊥]` that `fullExp`
panics or does not terminate from any cause.

Assembled directly from `codeExp_refines_threaded`, `refines_abs_sub_half`,
`threadedStoreExp_eq_dropReplays`, `genRed_eq_threaded`, `genRed_eq_fresh`, `code_dhReqs`,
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
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed o P.aead prm msg hasOPK kind .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage o codeGood (odhRed₅ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .dh A')
      + genODHAdvantage o codeGood (odhRed₆ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .dh A')
      + genFreshAdvantage P (genRed P prm msg hasOPK kind A')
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
  have h₂ := Protocols.Models.PQXDHGen.pqxdh_secure_dh o P.aead prm msg hasOPK kind
    codeValid codeShape codeGood codeCipher (1 / 2 ^ 250)
    (code_dhReqs P hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hST H hH
      Dom hRng hSigRng hCoins hDraws hPQ)
    A' β (dropReplays_within P prm msg hasOPK kind cc A β hβ)
  unfold AKE.UAKE.partneredAdvantage at h₂
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton] at h₂
  have h₀' : fullAdvantage P prm msg hasOPK kind cc A ≤
      |(Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true]).toReal - 1 / 2| +
        (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := h₀
  have h₂' : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| ≤
      (sigRed o P.aead prm msg hasOPK kind .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage o codeGood (odhRed₅ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .dh A')
      + genODHAdvantage o codeGood (odhRed₆ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .dh A') := h₂
  linarith

/-- **Code-side UAKE security, post-quantum KEM-based bound with fault term (classical
adversaries only).**

For every adversary `A` within budget `β` satisfying `β.ch.steps + β.po.steps + 1 < 2 ^ 768`,
the advantage of `A` in `fullExp` (covering either `PrekeyKind.oneTime` or `PrekeyKind.lastResort`)
is bounded by the frozen model's concrete KEM-based bound at `codeOps P.withCodeKeygen` on
`dropReplays kind A`, plus `genFreshAdvantage` for Alice's threaded generator, plus the probability
`Pr[⊥]` that `fullExp` panics or does not terminate from any cause.

Assembled directly from `codeExp_refines_threaded`, `refines_abs_sub_half`,
`threadedStoreExp_eq_dropReplays`, `genRed_eq_threaded`, `genRed_eq_fresh`, `code_pqReqs`,
`dropReplays_within`, and `Protocols.Models.PQXDHGen.pqxdh_secure_pq`. See the module docstring of
`Protocols/PQXDH/Security.lean` for all scope limits. -/
theorem uakeInitiator_secure_pq [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed o P.aead prm msg hasOPK kind .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₅ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₅ o P.aead prm msg hasOPK kind A' β))
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice
              (prfHitRed o P.aead prm msg hasOPK kind codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .pq A')
      + genFreshAdvantage P (genRed P prm msg hasOPK kind A')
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
  have h₂ := Protocols.Models.PQXDHGen.pqxdh_secure_pq o P.aead prm msg hasOPK kind
    codeValid codeShape codeGood codeCipher Key keyToSlice εpk (δ : ℝ≥0∞)
    A' β (dropReplays_within P prm msg hasOPK kind cc A β hβ) codeFreshIn
    (code_pqReqs P hX hXA hPkFrom hCtRef hCtRT hEncL hST H hH
      Dom hRng hSigRng hCoins hDraws hPQ εpk hpk δ hδ β hβF)
  unfold AKE.UAKE.partneredAdvantage at h₂
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton] at h₂
  have h₀' : fullAdvantage P prm msg hasOPK kind cc A ≤
      |(Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true]).toReal - 1 / 2| +
        (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := h₀
  have h₂' : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| ≤
      (sigRed o P.aead prm msg hasOPK kind .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₅ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₅ o P.aead prm msg hasOPK kind A' β))
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice
              (prfHitRed o P.aead prm msg hasOPK kind codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .pq A') := h₂
  linarith

/-- The code-side experiment loses no probability mass (`Pr[⊥] = 0`).

Under the curve, `libcrux`, signature (`SignatureContracts`), HKDF, and UUID totality contracts,
with Kyber1024-shaped pairs from `P.pqKeygen`, both generator views total on a domain `Dom`
containing `support P.coins`, addresses `prm.a` and `prm.b` fitting in memory
(`AddressFitsInMemory`), and an adversary sending only fitting messages
(`A.SendsFittingCodeMessages`), `fullExp` panics or diverges with probability `0`. The proof is
deferred. -/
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

/-- **Code-side UAKE security, Diffie-Hellman bound without the fault term (classical adversaries
only).**

Combines `uakeInitiator_secure_dh` with `fullExp_noLostMass` (using `hS.signTotal` for `SignTotal`)
to drop the `Pr[⊥]` term. `pqxdh_secure_dh_extracted` in `Protocols/PQXDH/Security.lean` restates
this corollary. -/
theorem uakeInitiator_secure_dh_total [DecidableEq Msg] [DecidableEq C]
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
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed o P.aead prm msg hasOPK kind .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage o codeGood (odhRed₅ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .dh A')
      + genODHAdvantage o codeGood (odhRed₆ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .dh A')
      + genFreshAdvantage P (genRed P prm msg hasOPK kind A') := by
  have h := uakeInitiator_secure_dh P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS.signTotal H hH
    Dom hRng hSigRng hCoins hDraws hPQ A β hβ
  have hfail := fullExp_noLostMass P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

/-- **Code-side UAKE security, post-quantum KEM-based bound without the fault term (classical
adversaries only).**

Combines `uakeInitiator_secure_pq` with `fullExp_noLostMass` (using `hS.signTotal` for `SignTotal`
and taking the three `libcrux` decapsulation totality contracts alongside
`LibcruxCiphertextRoundTrip`) to drop the `Pr[⊥]` term. `pqxdh_secure_pq_extracted` in
`Protocols/PQXDH/Security.lean` restates this corollary. -/
theorem uakeInitiator_secure_pq_total [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed o P.aead prm msg hasOPK kind .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₅ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₅ o P.aead prm msg hasOPK kind A' β))
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice
              (prfHitRed o P.aead prm msg hasOPK kind codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .pq A')
      + genFreshAdvantage P (genRed P prm msg hasOPK kind A') := by
  have h := uakeInitiator_secure_pq P prm msg hasOPK kind cc
    hX hXA hPkFrom hCtRef hCtRT hEncL hS.signTotal H hH
    Dom hRng hSigRng hCoins hDraws hPQ εpk hpk δ hδ A β hβ hβF
  have hfail := fullExp_noLostMass P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

end

end Protocols.PQXDH
