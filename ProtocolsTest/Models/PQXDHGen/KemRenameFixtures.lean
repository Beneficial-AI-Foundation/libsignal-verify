/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security
import Protocols.Models.PQXDHGen.Security.Fixtures

/-!
# Derivation, compatibility, and nontriviality fixtures for the `pq` → `kem` rename

Zero-`sorry`, zero-`sorryAx` fixtures checking the `pq` → `kem` rename in
`Protocols/Models/PQXDHGen/Security*`:

1. **Exact verbatim type-restatement derivations** for all six renamed theorems (`pqxdh_secure_pq`,
   `uakeInitiator_secure_pq`, `badProb_pq_le`, `forgeGood_le_pq`, `indistGood_le_pq`, and
   `toy_pqReqs`), proved directly from the corresponding `kem` theorems rather than `rfl` on an
   alias.
2. **`KEMReqs` / `PQReqs` interface compatibility:** record literal construction, inherited
   `ModelReqs` field access, and propositional equivalence `Iff.rfl`.
3. **`Notion.kem` / `Notion.pq` interface compatibility:** definitional equality (`rfl`), `match`
   expressions using both spellings, and `cases n with | dh => ... | pq => ...` confirming the
   original constructor elimination interface is preserved.
4. **Accepting nontriviality witness for `pqxdh_secure_kem`:** at the accepting toy instance
   `toyOps true` with `toyAE`, `.oneTime`, `idleA`, and `Budget.zero`, all premises of
   `pqxdh_secure_kem` hold jointly (`toy_kemReqs true Budget.zero`, `idleA_within`) and the entire
   right-hand side equals `0 < 1/2`. This numerical witness is separate from the accepting-relay
   completion witness in `HonestRelayFixtures.lean`, because `εpk = 1` makes the one-time
   collision term at least `1` whenever `β.ch.opens ≥ 1`.
-/

open OracleSpec OracleComp ENNReal
open Protocols.Models.PQXDHGen Protocols.Models.PQXDHGen.UAKE

namespace ProtocolsTest.Models.PQXDHGen.KemRenameFixtures

/-! ## Verbatim type-restatement derivations for all six renamed theorems -/

/-- Derives the exact earlier `pqxdh_secure_pq` statement directly from `pqxdh_secure_kem`. -/
theorem derive_old_pqxdh_secure_pq {t : Types} {Msg C : Type}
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
      (sigRed .pq A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A) :=
  pqxdh_secure_kem
    { t := t, Msg := Msg, C := C, ops := o, aead := ae, params := prm, msg := msg,
      hasOPK := hasOPK, kind := kind, validEC := valid, validPQ := shape, goodBytes := good,
      validCT := cipher }
    { KeySpace := κ, encodeSS := enc, freshIn := freshIn } β h A hβ

/-- Derives the exact earlier `uakeInitiator_secure_pq` statement directly from
`uakeInitiator_secure_kem`. -/
theorem derive_old_uakeInitiator_secure_pq {t : Types} {Msg C : Type}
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
      (sigRed .pq A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A) :=
  uakeInitiator_secure_kem
    { t := t, Msg := Msg, C := C, ops := o, aead := ae, params := prm, msg := msg,
      hasOPK := hasOPK, kind := kind, validEC := valid, validPQ := shape, goodBytes := good,
      validCT := cipher }
    { KeySpace := κ, encodeSS := enc, freshIn := freshIn } β h A hβ

/-- Derives the exact earlier `badProb_pq_le` statement directly from `badProb_kem_le`. -/
theorem derive_old_badProb_pq_le {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    badProb o ae prm msg hasOPK kind .pq A ≤
      sigBadProb o ae prm msg hasOPK kind .pq A + collProb o ae prm msg hasOPK kind A +
        decapsErrProb o ae prm msg hasOPK kind A :=
  badProb_kem_le o ae prm msg hasOPK kind A

/-- Derives the exact earlier `forgeGood_le_pq` statement directly from `forgeGood_le_kem`. -/
theorem derive_old_forgeGood_le_pq {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    forgeGoodProb o ae prm msg hasOPK kind .pq A ≤
      (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β) +
          genPRFAdvantage good enc (prfRed₅ A β)) +
        AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A) :=
  forgeGood_le_kem o ae prm msg hasOPK kind valid shape good cipher h κ enc hEncGood A β hβ

/-- Derives the exact earlier `indistGood_le_pq` statement directly from `indistGood_le_kem`. -/
theorem derive_old_indistGood_le_pq {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    indistGoodAdvantage o ae prm msg hasOPK kind .pq A ≤
      (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β) +
          genPRFAdvantage good enc (prfRed₆ A β) +
          genPRFAdvantage good enc (prfHitRed freshIn A β) +
          (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3) +
        AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A) :=
  indistGood_le_kem o ae prm msg hasOPK kind valid shape good cipher h κ enc hEncGood A β hβ
    freshIn hFreshIn

/-- Derives the exact earlier `toy_pqReqs` statement directly from `toy_kemReqs`. -/
theorem derive_old_toy_pqReqs (v : Bool) (β : AKE.UAKE.Budget) :
    PQReqs (toyOps v) toyEnc toyValid (fun _ => True) toyGood (fun _ => True) 1 0 β toyFreshIn :=
  toy_kemReqs v β

/-! ## `KEMReqs` / `PQReqs` and `Notion.kem` / `Notion.pq` compatibility -/

/-- `PQReqs` and `KEMReqs` are definitionally identical and preserve record literals and fields. -/
theorem kemReqs_pqReqs_compat {t : Types} (o : Ops t) {κ : Type} (enc : κ → t.Bytes)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εpk : ℝ) (δ : ℝ≥0∞) (β : AKE.UAKE.Budget) (freshIn : List (GIn t) → GIn t) :
    (PQReqs o enc valid shape good cipher εpk δ β freshIn ↔
      KEMReqs o enc valid shape good cipher εpk δ β freshIn) ∧
    (∀ h : KEMReqs o enc valid shape good cipher εpk δ β freshIn,
      h.toModelReqs = (h : PQReqs o enc valid shape good cipher εpk δ β freshIn).toModelReqs) :=
  ⟨Iff.rfl, fun _ => rfl⟩

/-- Record literal compatibility for `KEMReqs` and `PQReqs`. -/
theorem kemReqs_record_literal (β : AKE.UAKE.Budget) :
    KEMReqs (toyOps true) toyEnc toyValid (fun _ => True) toyGood (fun _ => True) 1 0 β
      toyFreshIn :=
  { toModelReqs := (toy_kemReqs true β).toModelReqs
    pkUnpredictable := (toy_kemReqs true β).pkUnpredictable
    kemDeltaCorrect := (toy_kemReqs true β).kemDeltaCorrect
    deltaNeTop := (toy_kemReqs true β).deltaNeTop
    encGood := (toy_kemReqs true β).encGood
    freshInGood := (toy_kemReqs true β).freshInGood }

/-- `Notion.kem` and `Notion.pq` agree definitionally, in `match` patterns, and in named `cases`
elimination preserving constructor `Notion.pq`. -/
theorem notion_kem_pq_compat (n : Notion) :
    Notion.kem = Notion.pq ∧
    (match n with | .dh => true | .kem => false) = (match n with | .dh => true | .pq => false) ∧
    (by cases n with | dh => exact true | pq => exact false : Bool) =
      (match n with | .dh => true | .kem => false) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases n with
    | dh => rfl
    | pq => rfl
  · cases n with
    | dh => rfl
    | pq => rfl

/-! ## Accepting nontriviality witness for `pqxdh_secure_kem` (`RHS = 0 < 1/2`) -/

private theorem toy_sigRed_idleA_zero :
    (sigRed (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
      (kind := .oneTime) .kem idleA).advantage = 0 := by
  have hmain :
      (sigRed (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
        (kind := .oneTime) .kem idleA).main 0 =
      (query (m := OracleComp (SigSpec toyTypes)) (spec := SigSpec toyTypes)
          (Sum.inr (Sum.inl 0)) >>= fun σ => pure (0, σ)) := by
    simp only [sigRed, toyOps, sigHooks, simChallenge, AKE.UAKE.challengeSession, uakeSim,
      initiator, idleA, AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      AKE.UAKE.recordOpt, forgery, transcriptBundle,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, liftM_pure]
    rfl
  have hexp :
      SignatureAlg.jointUnforgeableExp (sigOf (toyOps true)) (toyOps true).agree
        (sigRed (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
          (kind := .oneTime) .kem idleA) = pure false := by
    change (do
      let (pk, sk) ← (pure (0, 0) : ProbComp (toyTypes.Pub × toyTypes.Priv))
      let ((m, σ), signed) ←
        (simulateQ ((sigOf (toyOps true)).jointImpl (toyOps true).agree pk sk)
          ((sigRed (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
            (kind := .oneTime) .kem idleA).main pk)).run []
      let ok ← (sigOf (toyOps true)).verify pk m σ
      pure (ok && decide (m ∉ signed))) = pure false
    rw [pure_bind]
    dsimp only
    rw [hmain]
    rfl
  rw [SignatureAlg.JointAdversary.advantage, hexp, prEvent_pure]
  simp

private theorem toy_aeRed5_idleA_zero :
    AEAD.INT_CTXT_D_Advantage
      (aeRed₅ (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
        (kind := .oneTime) .kem idleA) = 0 := by
  have hrun :
      (aeRed₅ (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
        (kind := .oneTime) .kem idleA).run = pure () := by
    simp only [aeRed₅, toyOps, lastResortDraw, aeHooks, simChallenge, AKE.UAKE.challengeSession,
      uakeSim, initiator, idleA, show ($ᵗ ToyKey : ProbComp ToyKey) = pure ⟨⟩ from rfl,
      AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state, AKE.UAKE.recordOpt,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, liftM_pure]
    rfl
  rw [AEAD.INT_CTXT_D_Advantage, AEAD.INT_CTXT_D_Game, ENNReal.toReal_eq_zero_iff]
  left
  rw [prEvent_eq_zero_iff]
  intro b hb
  rw [hrun] at hb
  simp only [simulateQ_pure, StateT.run_pure, mem_support_bind_iff, MonadAttach.support_pure,
    Set.mem_singleton_iff] at hb
  obtain ⟨_, -, _, rfl, rfl⟩ := hb
  simp

private theorem toy_aeRed6_idleA_zero :
    AEAD.INT_CTXT_D_Advantage
      (aeRed₆ (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
        (kind := .oneTime) .kem idleA) = 0 := by
  have hrun :
      (aeRed₆ (o := toyOps true) (ae := toyAE) (prm := toyPrm) (msg := ()) (hasOPK := false)
        (kind := .oneTime) .kem idleA).run =
      (liftM ($ᵗ Bool : ProbComp Bool) >>= fun _ => pure ()) := by
    simp only [aeRed₆, toyOps, lastResortDraw, aeHooks, simRun, AKE.UAKE.challengeSession,
      uakeSim, initiator, idleA, show ($ᵗ ToyKey : ProbComp ToyKey) = pure ⟨⟩ from rfl,
      ProbCompLift.ofMonadLift, MonadHom.ofLift_apply,
      AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state, AKE.UAKE.recordOpt,
      StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind, bind_map_left, liftM_pure]
    refine bind_congr (m := OracleComp (AESpec toyTypes Unit Unit)) fun b => rfl
  rw [AEAD.INT_CTXT_D_Advantage, AEAD.INT_CTXT_D_Game, ENNReal.toReal_eq_zero_iff]
  left
  rw [prEvent_eq_zero_iff]
  intro b hb
  rw [hrun] at hb
  simp only [AEAD.withUnif, QueryImpl.simulateQ_add_liftM_left, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, MonadAttach.support_pure,
    Set.mem_singleton_iff] at hb
  obtain ⟨k, -, z, hz, rfl⟩ := hb
  obtain ⟨⟨u, s1⟩, hu, hz⟩ := hz
  have hs1 : s1 = ([], false) := by
    have hlift : (simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)).liftTarget
        (StateT (List ((Fin 3 × Fin 3 × Unit) × Unit) × Bool) ProbComp))
        ($ᵗ Bool : ProbComp Bool)).run ([], false) =
        (fun x => (x, ([], false))) <$> ($ᵗ Bool : ProbComp Bool) := by
      have h : (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)).liftTarget
          (StateT (List ((Fin 3 × Fin 3 × Unit) × Unit) × Bool) ProbComp) =
          (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (List ((Fin 3 × Fin 3 × Unit) × Unit) × Bool) ProbComp) := rfl
      rw [h, simulateQ_liftTarget, simulateQ_ofLift_eq_self, StateT.run_monadLift]
      simp
    rw [hlift, MonadAttach.support_map] at hu
    obtain ⟨x, -, hx⟩ := hu
    exact (Prod.mk.inj hx).2.symm
  subst hs1
  subst hz
  simp

/-- Joint satisfiability and nontriviality witness for `pqxdh_secure_kem` at the accepting toy
instance (`toyOps true`, `toyAE`, `.oneTime`, `idleA`, `Budget.zero`): all premises hold jointly
and the entire right-hand side equals `0 < 1/2`. -/
theorem toy_kem_rhs_eq_zero_lt_half :
    KEMReqs (toyOps true) toyEnc toyValid (fun _ => True) toyGood (fun _ => True) 1 0
      AKE.UAKE.Budget.zero toyFreshIn ∧
    (idleA : AKE.UAKE.Adversary toyScheme).Within AKE.UAKE.Budget.zero ∧
    ((sigRed .kem (idleA : AKE.UAKE.Adversary toyScheme)).advantage.toReal
      + collTerm .oneTime AKE.UAKE.Budget.zero 1
      + (mult .oneTime AKE.UAKE.Budget.zero : ℝ) * (0 : ℝ≥0∞).toReal
      + (mult .oneTime AKE.UAKE.Budget.zero : ℝ) *
          (genCCAAdvantage toyEnc (ccaRed₅ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero)
            + genPRFAdvantage toyGood toyEnc (prfRed₅ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem (idleA : AKE.UAKE.Adversary toyScheme))
      + (mult .oneTime AKE.UAKE.Budget.zero : ℝ) *
          (genCCAAdvantage toyEnc (ccaRed₆ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero)
            + genPRFAdvantage toyGood toyEnc (prfRed₆ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero)
            + genPRFAdvantage toyGood toyEnc (prfHitRed toyFreshIn
              (idleA : AKE.UAKE.Adversary toyScheme) AKE.UAKE.Budget.zero)
            + (AKE.UAKE.Budget.zero.ch.steps + AKE.UAKE.Budget.zero.po.steps : ℝ) /
                (Fintype.card ToyKey : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem (idleA : AKE.UAKE.Adversary toyScheme))) = 0 := by
  refine ⟨toy_kemReqs true AKE.UAKE.Budget.zero, idleA_within, ?_⟩
  rw [toy_sigRed_idleA_zero, toy_aeRed5_idleA_zero, toy_aeRed6_idleA_zero]
  simp [collTerm, mult, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]

/-- Corollary: the right-hand side of `pqxdh_secure_kem` on `toyScheme` / `idleA` / `Budget.zero`
is strictly less than `1 / 2`. -/
theorem toy_kem_rhs_lt_half :
    ((sigRed .kem (idleA : AKE.UAKE.Adversary toyScheme)).advantage.toReal
      + collTerm .oneTime AKE.UAKE.Budget.zero 1
      + (mult .oneTime AKE.UAKE.Budget.zero : ℝ) * (0 : ℝ≥0∞).toReal
      + (mult .oneTime AKE.UAKE.Budget.zero : ℝ) *
          (genCCAAdvantage toyEnc (ccaRed₅ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero)
            + genPRFAdvantage toyGood toyEnc (prfRed₅ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem (idleA : AKE.UAKE.Adversary toyScheme))
      + (mult .oneTime AKE.UAKE.Budget.zero : ℝ) *
          (genCCAAdvantage toyEnc (ccaRed₆ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero)
            + genPRFAdvantage toyGood toyEnc (prfRed₆ (idleA : AKE.UAKE.Adversary toyScheme)
              AKE.UAKE.Budget.zero)
            + genPRFAdvantage toyGood toyEnc (prfHitRed toyFreshIn
              (idleA : AKE.UAKE.Adversary toyScheme) AKE.UAKE.Budget.zero)
            + (AKE.UAKE.Budget.zero.ch.steps + AKE.UAKE.Budget.zero.po.steps : ℝ) /
                (Fintype.card ToyKey : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage
          (aeRed₆ .kem (idleA : AKE.UAKE.Adversary toyScheme))) < 1 / 2 := by
  rw [toy_kem_rhs_eq_zero_lt_half.2.2]
  norm_num

end ProtocolsTest.Models.PQXDHGen.KemRenameFixtures
