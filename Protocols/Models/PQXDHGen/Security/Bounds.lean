/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Hops
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Indist
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Indist

/-!
# The two UAKE bounds of the PQXDH model with fallible primitives

This file proves the two bounds of the UAKE experiment of `uakeInitiator`, from the hops of
`Hops.lean` and the proofs in `Proofs/`. `Protocols/Models/PQXDHGen/Security.lean` restates them
as `pqxdh_secure_dh` and `pqxdh_secure_pq`, and its module docstring states their limits.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

/-- The Diffie-Hellman bound of `pqxdh_secure_dh`; `Protocols/Models/PQXDHGen/Security.lean`
restates it under that name. -/
theorem uakeInitiator_secure_dh {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed o ae prm msg hasOPK kind .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage o good (odhRed₅ o ae prm msg hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .dh A)
      + genODHAdvantage o good (odhRed₆ o ae prm msg hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .dh A) := by
  exact DH.Indist.uakeInitiator_secure_dh_aux o ae prm msg hasOPK kind valid good shape cipher εdh h
    A β hβ

/-- The post-quantum bound of `pqxdh_secure_pq`; `Protocols/Models/PQXDHGen/Security.lean`
restates it under that name. -/
theorem uakeInitiator_secure_pq {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : PQReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed o ae prm msg hasOPK kind .pq A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage o enc (ccaRed₅ o ae prm msg hasOPK kind A β)
          + genPRFAdvantage o good enc (prfRed₅ o ae prm msg hasOPK kind A β))
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .pq A)
      + (mult kind β : ℝ) * (genCCAAdvantage o enc (ccaRed₆ o ae prm msg hasOPK kind A β)
          + genPRFAdvantage o good enc (prfRed₆ o ae prm msg hasOPK kind A β)
          + genPRFAdvantage o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .pq A) := by
  exact PQ.Indist.uakeInitiator_secure_pq_aux o ae prm msg hasOPK kind valid shape good cipher κ
    enc εpk δ A β hβ freshIn h

end

end Protocols.Models.PQXDHGen.UAKE
