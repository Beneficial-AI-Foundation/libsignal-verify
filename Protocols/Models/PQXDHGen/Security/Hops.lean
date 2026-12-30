/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Reductions
import Protocols.Models.PQXDHGen.Security.Proofs.Eligible
import Protocols.Models.PQXDHGen.Security.Proofs.Union
import Protocols.Models.PQXDHGen.Security.Proofs.Erasure
import Protocols.Models.PQXDHGen.Security.Proofs.Split
import Protocols.Models.PQXDHGen.Security.Proofs.SigBad
import Protocols.Models.PQXDHGen.Security.Proofs.Coll
import Protocols.Models.PQXDHGen.Security.Proofs.PreHit
import Protocols.Models.PQXDHGen.Security.Proofs.DecapsErr
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Indist
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Indist

/-!
# The steps of the two UAKE bounds

This file states the intermediate steps from which the two security bounds in `Bounds.lean`
follow, together with the helper lemma `aliceStep_ok_iff_eligible` on Alice's party step. Each
intermediate step relates the experiments of `Games.lean` to the reductions of `Reductions.lean`.

1. `partneredAdvantage_le_bad_add_good`: the advantage in the partnered experiment over
   original-key partnering is at most the probability of the bad events of the notion plus the
   advantage in the good experiment. For the Diffie-Hellman notion, the logged scheme with
   `ideal = false` runs the scheme of the model with extra records. For the post-quantum notion,
   the logged scheme with `ideal = true` differs from the scheme of the model only on runs where
   `decapsErr` holds.
2. `goodAdvantage_le_forge_add_indist`: the advantage in the good experiment is at most the
   forgery probability plus the advantage in the indistinguishability experiment.
3. `badProb_dh_le` and `badProb_kem_le`: union bounds over the bad events.
4. `sigBadProb_le`, `collProb_le`, `preHitProb_le`, and `decapsErrProb_le`: a bound on each bad
   event.
5. `forgeGood_le_dh` and `forgeGood_le_kem`: the forgery probability, bounded by the advantages of
   named reductions.
6. `indistGood_le_dh` and `indistGood_le_kem`: the indistinguishability advantage, bounded by the
   advantages of named reductions.
7. `aliceStep_ok_iff_eligible`: when Alice's identity key pair is valid and the Kyber key of the
   bundle is the public half of a Kyber key pair of the right shape, her step returns a view on a
   draw of `o.aliceDraw` exactly when the bundle passes the public checks `aliceEligible`.

A step that needs all the shared requirements takes them as `ModelReqs`, together with its own
premises. The other steps take only the requirements that they use.

The splitting of the bounds into these steps follows the hop-splitting pattern of the UAKE model of
PQXDH by Galois Inc. (Ben Hamlin) in `Protocols/Models/PQXDH/UAKE/SecurityLemmas/`.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

section StepLemmas

variable {t : Types} {Msg C : Type}

/-- Let Alice's identity key pair be valid, and let the Kyber key of the bundle `B` be the public
half of a Kyber key pair `k` of shape `shape`. Then on every draw `z` of `o.aliceDraw B.kyber`,
Alice's step on `B` returns a view exactly when `aliceEligible o prm uk B` holds. -/
theorem aliceStep_ok_iff_eligible [DecidableEq t.Pub] (o : Ops t) (prm : UParams t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hDraw : AliceDrawValid o valid shape good cipher) (hGood : AgreeGood o valid good)
    (hPub : AgreeErrorPublic o valid) (hDerive : DeriveReturns o good)
    (uk : AliceLT t Msg) (huk : valid uk.ik) (B : Bundle t) (k : PQ t) (hk : shape k)
    (hB : B.kyber = k.1) (z : Ans t (EC t) × Ans t (t.Bytes × t.CT))
    (hz : z ∈ support (o.aliceDraw B.kyber)) :
    (aliceTry o prm uk B z.1 z.2).isOk = aliceEligible o prm uk B := by
  exact Eligible.aliceStep_ok_iff_eligible_aux o prm valid shape good cipher hDraw hGood hPub
    hDerive uk huk B k hk hB z hz

end StepLemmas

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- The advantage in the partnered experiment is at most the probability of the bad events of
the notion plus the advantage in the good experiment. -/
theorem partneredAdvantage_le_bad_add_good (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      badProb o ae prm msg hasOPK kind notion A +
        goodAdvantage o ae prm msg hasOPK kind notion A := by
  exact Erasure.partneredAdvantage_le_bad_add_good_aux o ae prm msg hasOPK kind notion A

/-- The advantage in the good experiment is at most the forgery probability plus the
advantage in the indistinguishability experiment. -/
theorem goodAdvantage_le_forge_add_indist (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    goodAdvantage o ae prm msg hasOPK kind notion A ≤
      forgeGoodProb o ae prm msg hasOPK kind notion A +
        indistGoodAdvantage o ae prm msg hasOPK kind notion A := by
  exact Split.goodAdvantage_le_forge_add_indist_aux o ae prm msg hasOPK kind notion A

/-- Union bound on the bad events of the Diffie-Hellman notion: `sigBad`, and `preHit` without
`sigBad`. -/
theorem badProb_dh_le (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    badProb o ae prm msg hasOPK kind .dh A ≤
      sigBadProb o ae prm msg hasOPK kind .dh A + preHitProb o ae prm msg hasOPK kind A := by
  exact Union.badProb_dh_le_aux o ae prm msg hasOPK kind A

/-- Union bound on the bad events of the KEM notion: `sigBad`, `coll`, and `decapsErr`
without either. -/
theorem badProb_kem_le (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    badProb o ae prm msg hasOPK kind .kem A ≤
      sigBadProb o ae prm msg hasOPK kind .kem A + collProb o ae prm msg hasOPK kind A +
        decapsErrProb o ae prm msg hasOPK kind A := by
  exact Union.badProb_pq_le_aux o ae prm msg hasOPK kind A

/-- An accepted bundle that is not honest gives a forgery of the signature reduction. -/
theorem sigBadProb_le (valid : EC t → Prop) (hEC : EcKeysValid o valid)
    (hSign : SignReturns o valid) (hEnc : EncodeSeparated o) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    sigBadProb o ae prm msg hasOPK kind notion A ≤
      (sigRed notion A).advantage.toReal := by
  exact SigBad.sigBadProb_le_aux o ae prm msg hasOPK kind valid hEC hSign hEnc notion A

/-- Bounds the probability of the collision event by `collTerm`. -/
theorem collProb_le (εpk : ℝ)
    (hpk : ∀ pk, (Pr{let y ← (Prod.fst <$> o.pqKeys)}[y = pk]).toReal ≤ εpk)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    collProb o ae prm msg hasOPK kind A ≤ collTerm kind β εpk := by
  exact Coll.collProb_le_aux o ae prm msg hasOPK kind εpk hpk A β hβ

/-- A session of Bob evaluates Alice's key material before she computes it, on an honest
bundle, with probability at most `β.ch.steps * εdh`. -/
theorem preHitProb_le (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (εdh : ℝ) (hdh : AliceAgreeUnpredictable o valid εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    preHitProb o ae prm msg hasOPK kind A ≤ (β.ch.steps : ℝ) * εdh := by
  exact PreHit.preHitProb_le_aux o ae prm msg hasOPK kind valid shape good cipher h εdh hdh A β
    hβ

/-- On an honest bundle without collision, a decapsulation error of Alice's encapsulation has
probability at most `mult kind β * δ`. -/
theorem decapsErrProb_le (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) (hδtop : δ ≠ ⊤)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    decapsErrProb o ae prm msg hasOPK kind A ≤ (mult kind β : ℝ) * δ.toReal := by
  exact DecapsErr.decapsErrProb_le_aux o ae prm msg hasOPK kind valid shape good cipher h δ hδ
    hδtop A β hβ

/-- Bounds the forgery probability of the Diffie-Hellman notion. -/
theorem forgeGood_le_dh (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDecGood : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    forgeGoodProb o ae prm msg hasOPK kind .dh A ≤
      genODHAdvantage good (odhRed₅ A) +
        AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A) := by
  exact DH.Forge.forgeGood_le_dh_aux o ae prm msg hasOPK kind valid shape good cipher h hDecGood
    A

/-- Bounds the indistinguishability advantage of the Diffie-Hellman notion. -/
theorem indistGood_le_dh (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDecGood : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    indistGoodAdvantage o ae prm msg hasOPK kind .dh A ≤
      genODHAdvantage good (odhRed₆ A) +
        AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) := by
  exact DH.Indist.indistGood_le_dh_aux o ae prm msg hasOPK kind valid good shape cipher h hDecGood
    A

/-- Bounds the forgery probability of the KEM notion (classical adversaries only). -/
theorem forgeGood_le_kem (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    forgeGoodProb o ae prm msg hasOPK kind .kem A ≤
      (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β) +
          genPRFAdvantage good enc (prfRed₅ A β)) +
        AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A) := by
  exact PQ.Indist.forgeGood_le_pq_aux o ae prm msg hasOPK kind valid shape good cipher h κ enc
    hEncGood A β hβ

/-- Bounds the indistinguishability advantage of the KEM notion (classical adversaries only). -/
theorem indistGood_le_kem [Fintype t.Key] (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    indistGoodAdvantage o ae prm msg hasOPK kind .kem A ≤
      (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β) +
          genPRFAdvantage good enc (prfRed₆ A β) +
          genPRFAdvantage good enc (prfHitRed freshIn A β) +
          (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3) +
        AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) := by
  exact PQ.Indist.indistGood_le_pq_aux o ae prm msg hasOPK kind valid shape good cipher h κ enc
    hEncGood A β hβ freshIn hFreshIn

@[deprecated badProb_kem_le (since := "2026-12-29")]
alias badProb_pq_le := badProb_kem_le

@[deprecated forgeGood_le_kem (since := "2026-12-29")]
alias forgeGood_le_pq := forgeGood_le_kem

@[deprecated indistGood_le_kem (since := "2026-12-29")]
alias indistGood_le_pq := indistGood_le_kem

end

end Protocols.Models.PQXDHGen.UAKE
