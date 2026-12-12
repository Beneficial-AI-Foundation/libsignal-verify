/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.UAKE.Reductions
import Protocols.Models.PQXDHGen.UAKE.Proofs.QueryBoundsSteps

/-!
# Query bounds of the named reductions

Each statement in this file bounds the number of queries that a reduction of `Reductions.lean`
makes to the oracles of its game, for every UAKE adversary within a budget `β`. Write `s` for
`β.ch.steps + β.po.steps`.

| Reduction | Bounds |
|---|---|
| `sigRed` | signing `1 + mult kind β`; agreement `β.ch.steps` |
| `odhRed₅` | derivation `β.ch.steps`; challenge `β.ch.challenges` |
| `odhRed₆` | derivation `s`; challenge `β.ch.challenges` |
| `ccaRed₅` | decapsulation `β.ch.steps`; challenge `β.ch.challenges` |
| `ccaRed₆` | decapsulation `s`; challenge `β.ch.challenges` |
| `prfRed₅` | derivation `β.ch.steps + β.ch.challenges` |
| `prfRed₆` | derivation `s + β.ch.challenges` |
| `prfHitRed` | derivation `s + β.ch.challenges + 1` |
| `aeRed₅` | encryption `β.ch.steps`; decryption `β.ch.challenges` |
| `aeRed₆` | encryption `1`; decryption `s` |

Each bound counts oracle calls, including calls that the game answers with an error, a refusal,
or `none`. No statement assumes a requirement on the primitives `o`. None of these statements
bounds uniform-sampling queries.

Lean proves no statement about the running time of a reduction. None of the statements in this
file has a proof yet.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- The reduction `sigRed` makes at most `1 + mult kind β` queries to the signing oracle and at
most `β.ch.steps` queries to the agreement oracle of the joint unforgeability game, for every
adversary within `β`. The proof is not yet written. -/
theorem sigRed_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (pk : t.Pub) :
    ((sigRed o ae prm msg hasOPK kind notion A).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + mult kind β) ∧
    ((sigRed o ae prm msg hasOPK kind notion A).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.steps := by
  exact QueryBoundsSteps.sigRed_within_aux o ae prm msg hasOPK kind notion A β hβ pk

/-- The reduction `odhRed₅` makes at most `β.ch.steps` queries to the derivation oracle and at
most `β.ch.challenges` queries to the challenge oracle of `GenODH`, for every adversary within
`β`. The proof is not yet written. -/
theorem odhRed₅_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₅ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps ∧
    ((odhRed₅ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  exact QueryBoundsSteps.odhRed₅_within_aux o ae prm msg hasOPK kind A β hβ bpub

/-- The reduction `odhRed₆` makes at most `β.ch.steps + β.po.steps` queries to the derivation
oracle and at most `β.ch.challenges` queries to the challenge oracle of `GenODH`, for every
adversary within `β`. The proof is not yet written. -/
theorem odhRed₆_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₆ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.ch.steps + β.po.steps) ∧
    ((odhRed₆ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  exact QueryBoundsSteps.odhRed₆_within_aux o ae prm msg hasOPK kind A β hβ bpub

/-- The reduction `ccaRed₅` makes at most `β.ch.steps` queries to the decapsulation oracle and at
most `β.ch.challenges` queries to the challenge oracle of `GenINDCCA`, for every adversary within
`β`. The proof is not yet written. -/
theorem ccaRed₅_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps ∧
    ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  exact QueryBoundsSteps.ccaRed₅_within_aux o ae prm msg hasOPK kind A β hβ pk

/-- The reduction `ccaRed₆` makes at most `β.ch.steps + β.po.steps` queries to the decapsulation
oracle and at most `β.ch.challenges` queries to the challenge oracle of `GenINDCCA`, for every
adversary within `β`. The proof is not yet written. -/
theorem ccaRed₆_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.ch.steps + β.po.steps) ∧
    ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  exact QueryBoundsSteps.ccaRed₆_within_aux o ae prm msg hasOPK kind A β hβ pk

/-- The reduction `prfRed₅` makes at most `β.ch.steps + β.ch.challenges` queries to the
derivation oracle of `GenPRF`, for every adversary within `β`. The proof is not yet written. -/
theorem prfRed₅_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (prfRed₅ o ae prm msg hasOPK kind A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.ch.challenges) := by
  exact QueryBoundsSteps.prfRed₅_within_aux o ae prm msg hasOPK kind A β hβ

/-- The reduction `prfRed₆` makes at most `β.ch.steps + β.po.steps + β.ch.challenges` queries to
the derivation oracle of `GenPRF`, for every adversary within `β`. The proof is not yet
written. -/
theorem prfRed₆_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (prfRed₆ o ae prm msg hasOPK kind A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.po.steps + β.ch.challenges) := by
  exact QueryBoundsSteps.prfRed₆_within_aux o ae prm msg hasOPK kind A β hβ

/-- The reduction `prfHitRed` makes at most `β.ch.steps + β.po.steps + β.ch.challenges + 1`
queries to the derivation oracle of `GenPRF`, for every adversary within `β`. The proof is not
yet written. -/
theorem prfHitRed_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (prfHitRed o ae prm msg hasOPK kind freshIn A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.po.steps + β.ch.challenges + 1) := by
  exact QueryBoundsSteps.prfHitRed_within_aux o ae prm msg hasOPK kind freshIn A β hβ

/-- The reduction `aeRed₅` makes at most `β.ch.steps` queries to the encryption oracle and at
most `β.ch.challenges` queries to the decryption oracle of the INT-CTXT game with a decryption
oracle, for every adversary within `β`. The proof is not yet written. -/
theorem aeRed₅_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (aeRed₅ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps ∧
    (aeRed₅ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  exact QueryBoundsSteps.aeRed₅_within_aux o ae prm msg hasOPK kind notion A β hβ

/-- The reduction `aeRed₆` makes at most `1` query to the encryption oracle and at most
`β.ch.steps + β.po.steps` queries to the decryption oracle of the INT-CTXT game with a
decryption oracle, for every adversary within `β`. The proof is not yet written. -/
theorem aeRed₆_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (aeRed₆ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) 1 ∧
    (aeRed₆ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) (β.ch.steps + β.po.steps) := by
  exact QueryBoundsSteps.aeRed₆_within_aux o ae prm msg hasOPK kind notion A β hβ

end

end Protocols.Models.PQXDHGen.UAKE
