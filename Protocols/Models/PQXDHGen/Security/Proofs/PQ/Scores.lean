/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Slot

/-!
# Exact scores of the post-quantum reductions

The hybrid worlds tag Alice's and Bob's sessions with pairs: the key material and the
Diffie-Hellman input of the target path. The CCA reductions partner on the first component
(`kmP`), the PRF reductions on the second (`tgP`). The scores of the hops are written on runs of
the hybrid worlds with the partner relation of their reduction (`F5`, `F6`), with every mask kept.
They are kept by the casts between the hybrid worlds and by forgetting the ghost handles, and they
are the scores of the reductions through their projections.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Scores

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot

noncomputable section

section Partner

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {η : Type}
  {n : Type → Type} [Monad n]

/-- Partners on the key material: both done, with equal first tag components and associated
data. -/
def kmP (H : Hooks t Msg C η (Tag t) n) : AKE.UAKE.Partnering (uakeSim prm H) where
  partner sa sb := ∃ uk av enc g tk s h bv g',
    (sa : AliceState t Msg (Tag t)) = .done uk av enc g ∧
    (sb : BobState t η (Tag t)) = .done tk s h bv g' ∧ g.1 = g'.1 ∧ aliceAD av = bobAD bv

/-- Partners on the Diffie-Hellman tag: both done, with equal second tag components and
associated data. -/
def tgP (H : Hooks t Msg C η (Tag t) n) : AKE.UAKE.Partnering (uakeSim prm H) where
  partner sa sb := ∃ uk av enc g tk s h bv g',
    (sa : AliceState t Msg (Tag t)) = .done uk av enc g ∧
    (sb : BobState t η (Tag t)) = .done tk s h bv g' ∧ g.2 = g'.2 ∧ aliceAD av = bobAD bv

variable {η₂ : Type} {n₂ : Type → Type} [Monad n₂]

theorem kmP_mapB {H₁ : Hooks t Msg C η (Tag t) n} {H₂ : Hooks t Msg C η₂ (Tag t) n₂}
    (fh : η → η₂) (sa : AliceState t Msg (Tag t)) (sb : BobState t η (Tag t)) :
    (kmP (prm := prm) H₂).partner (mapA id sa) (mapB fh id sb) ↔
      (kmP (prm := prm) H₁).partner sa sb := by
  simp only [kmP, mapA_id]
  constructor
  · rintro ⟨uk, av, enc, g, tk, s, h, bv, g', rfl, hb, hg, had⟩
    rcases sb with _ | ⟨tk', s', h'⟩ | ⟨tk', s', h', bv', g''⟩ <;> simp [mapB] at hb
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hb
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, hg, had⟩
  · rintro ⟨uk, av, enc, g, tk, s, h, bv, g', rfl, rfl, hg, had⟩
    exact ⟨uk, av, enc, g, tk, s, fh h, bv, g', rfl, rfl, hg, had⟩

theorem tgP_mapB {H₁ : Hooks t Msg C η (Tag t) n} {H₂ : Hooks t Msg C η₂ (Tag t) n₂}
    (fh : η → η₂) (sa : AliceState t Msg (Tag t)) (sb : BobState t η (Tag t)) :
    (tgP (prm := prm) H₂).partner (mapA id sa) (mapB fh id sb) ↔
      (tgP (prm := prm) H₁).partner sa sb := by
  simp only [tgP, mapA_id]
  constructor
  · rintro ⟨uk, av, enc, g, tk, s, h, bv, g', rfl, hb, hg, had⟩
    rcases sb with _ | ⟨tk', s', h'⟩ | ⟨tk', s', h', bv', g''⟩ <;> simp [mapB] at hb
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hb
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, hg, had⟩
  · rintro ⟨uk, av, enc, g, tk, s, h, bv, g', rfl, rfl, hg, had⟩
    exact ⟨uk, av, enc, g, tk, s, fh h, bv, g', rfl, rfl, hg, had⟩

end Partner

section Score

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq Msg]
  {prm : UParams t} {η τ : Type} {n : Type → Type} [Monad n]

/-- The run of `SimRun` of a run of the two stages, with Bob's long-term input `tk`. -/
def srOf {H : Hooks t Msg C η τ n} {σ St : Type} (tk : BobLT t)
    (r : Run2 (AKE.UAKE.Env (uakeSim prm H) × σ) St) : SimRun (uakeSim prm H) :=
  ⟨crOf r.sCh.1, r.sCh.1, tk, r.sPo.1, r.b, r.guess⟩

/-- The forgery score of the challenge stage: Alice accepted without a partner that accepted no
later, and neither `sigBad` nor `collCh` holds. -/
def F5 {H : Hooks t Msg C η τ n} (π : AKE.UAKE.Partnering (uakeSim prm H))
    (kind : PrekeyKind) (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H)) : Bool :=
  simForge π (crOf e) e && !(sigBad kind tk e || collCh kind e)

/-- The indistinguishability score: the coin on `sigBad` or `coll`, else the outcome of the run
with the coin on a win without a partner. -/
def F6 {H : Hooks t Msg C η τ n} (π : AKE.UAKE.Partnering (uakeSim prm H))
    (kind : PrekeyKind) (tk : BobLT t) {σ St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm H) × σ) St) (c : Bool) : Bool :=
  if sigBad kind tk r.sCh.1 || coll kind r.sCh.1 r.sPo.1 then c
  else simOutcome π (srOf tk r) true c

end Score

section Gen

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq Msg]
  {prm : UParams t} {η₁ τ₁ η₂ τ₂ : Type} {n₁ n₂ : Type → Type} [Monad n₁] [Monad n₂]
  {H₁ : Hooks t Msg C η₁ τ₁ n₁} {H₂ : Hooks t Msg C η₂ τ₂ n₂}
  (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)

/-- The conditions on the maps of the party states that keep every event of the scores: Alice's
view and output, and the public halves of Bob's Kyber pairs. -/
structure Keeps : Prop where
  view : ∀ st, aliceView (fA st) = aliceView st
  out : ∀ st, aliceOut (fA st) = aliceOut st
  pair : ∀ st, (bobPair (fB st)).map Prod.fst = (bobPair st).map Prod.fst

variable {fA fB}

omit [DecidableEq t.Pub] [DecidableEq t.PK] in
theorem sessionKybers_keeps (hk : Keeps fA fB) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    sessionKybers (envMap (H₂ := H₂) fA fB e) = sessionKybers e := by
  simp only [sessionKybers, envMap, List.filterMap_map]
  induction e.tSessions with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, Function.comp_apply, tsMap]
    have h := hk.pair x.state
    rcases h₁ : bobPair (fB x.state) with _ | p₁ <;>
      rcases h₂ : bobPair (x.state : BobState t η₁ τ₁) with _ | p₂ <;> rw [h₁, h₂] at h
    · exact ih
    · cases h
    · cases h
    · simp only [Option.map_some, Option.some.injEq] at h
      simp only [Option.map_some, h, ih]

omit [DecidableEq t.Pub] in
theorem predicted_keeps (hk : Keeps fA fB) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    predicted (envMap (H₂ := H₂) fA fB e) = predicted e := by
  simp only [predicted, envMap_challenge_transcript]
  erw [envMap_challenge_state, hk.view]
  rcases aliceView (e.challenge.state : AliceState t Msg τ₁) with _ | av
  · rfl
  · rcases startTime e.challenge.transcript with _ | ta
    · rfl
    · simp only [envMap, List.any_map]
      congr 1
      funext ts
      simp only [Function.comp_apply, tsMap]
      congr 1
      have h := hk.pair ts.state
      rcases h₁ : bobPair (fB ts.state) with _ | p₁ <;>
        rcases h₂ : bobPair (ts.state : BobState t η₁ τ₁) with _ | p₂ <;> rw [h₁, h₂] at h <;>
        simp_all

theorem sigBad_keeps (hk : Keeps fA fB) (kind : PrekeyKind) (tk₁ tk₂ : BobLT t)
    (hspk : tk₂.spk = tk₁.spk) (hlr : tk₂.lr.map (fun x => x.1.1) = tk₁.lr.map (fun x => x.1.1))
    (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    sigBad kind tk₂ (envMap (H₂ := H₂) fA fB e) = sigBad kind tk₁ e := by
  simp only [sigBad, sessionKybers_keeps hk, hspk]
  erw [envMap_challenge_state, hk.view]
  rcases aliceView (e.challenge.state : AliceState t Msg τ₁) with _ | av
  · rfl
  · cases kind
    · rfl
    · simp only [kyberPublished]
      rcases h1 : tk₁.lr with _ | x <;> rcases h2 : tk₂.lr with _ | y <;>
        rw [h1, h2] at hlr <;> simp at hlr ⊢
      rw [hlr]

omit [DecidableEq t.Pub] in
theorem collCh_keeps (hk : Keeps fA fB) (kind : PrekeyKind) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    collCh kind (envMap (H₂ := H₂) fA fB e) = collCh kind e := by
  simp only [collCh, sessionKybers_keeps hk, predicted_keeps hk]

omit [DecidableEq t.Pub] in
theorem coll_keeps (hk : Keeps fA fB) (kind : PrekeyKind)
    (e e' : AKE.UAKE.Env (uakeSim prm H₁)) :
    coll kind (envMap (H₂ := H₂) fA fB e) (envMap (H₂ := H₂) fA fB e') = coll kind e e' := by
  simp only [coll, sessionKybers_keeps hk, predicted_keeps hk]

omit [DecidableEq t.Pub] [DecidableEq t.PK] in
theorem crOf_keeps (hk : Keeps fA fB) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    crOf (envMap (H₂ := H₂) fA fB e) = crMap (crOf e) := by
  simp only [crOf, crMap, keyOf]
  erw [envMap_challenge_state, hk.out]
  simp [envMap, tsMap, Function.comp_def]

omit [DecidableEq t.Pub] [DecidableEq t.PK] in
theorem simOutcome_keeps (hk : Keeps fA fB) (π₁ : AKE.UAKE.Partnering (uakeSim prm H₁))
    (π₂ : AKE.UAKE.Partnering (uakeSim prm H₂))
    (hπ : ∀ sa sb, π₂.partner (fA sa) (fB sb) ↔ π₁.partner sa sb) {σ₁ σ₂ St : Type}
    (g : σ₁ → σ₂) (tk₁ tk₂ : BobLT t) (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × σ₁) St)
    (fc c : Bool) :
    simOutcome π₂ (srOf tk₂ (Run2.map (Prod.map (envMap (H₂ := H₂) fA fB) g) r)) fc c =
      simOutcome π₁ (srOf tk₁ r) fc c := by
  have h := simOutcome_runMap (fA := fA) (fB := fB) π₁ π₂ (srOf tk₁ r)
    (fun ts _ => hπ _ _) (fun ts _ => hπ _ _) fc c
  rw [← h]
  simp only [srOf, runMap, Run2.map, Prod.map, crOf_keeps hk]
  rfl

theorem F6_keeps (hk : Keeps fA fB) (π₁ : AKE.UAKE.Partnering (uakeSim prm H₁))
    (π₂ : AKE.UAKE.Partnering (uakeSim prm H₂))
    (hπ : ∀ sa sb, π₂.partner (fA sa) (fB sb) ↔ π₁.partner sa sb) (kind : PrekeyKind)
    (tk₁ tk₂ : BobLT t) (hspk : tk₂.spk = tk₁.spk)
    (hlr : tk₂.lr.map (fun x => x.1.1) = tk₁.lr.map (fun x => x.1.1)) {σ₁ σ₂ St : Type}
    (g : σ₁ → σ₂) (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × σ₁) St) (c : Bool) :
    F6 π₂ kind tk₂ (Run2.map (Prod.map (envMap (H₂ := H₂) fA fB) g) r) c = F6 π₁ kind tk₁ r c := by
  unfold F6
  rw [simOutcome_keeps hk π₁ π₂ hπ g tk₁ tk₂ r]
  simp only [Run2.map, Prod.map, sigBad_keeps hk kind tk₁ tk₂ hspk hlr, coll_keeps hk]

theorem F5_keeps (hk : Keeps fA fB) (π₁ : AKE.UAKE.Partnering (uakeSim prm H₁))
    (π₂ : AKE.UAKE.Partnering (uakeSim prm H₂))
    (hπ : ∀ sa sb, π₂.partner (fA sa) (fB sb) ↔ π₁.partner sa sb) (kind : PrekeyKind)
    (tk₁ tk₂ : BobLT t) (hspk : tk₂.spk = tk₁.spk)
    (hlr : tk₂.lr.map (fun x => x.1.1) = tk₁.lr.map (fun x => x.1.1))
    (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    F5 π₂ kind tk₂ (envMap (H₂ := H₂) fA fB e) = F5 π₁ kind tk₁ e := by
  unfold F5 simForge
  rw [sigBad_keeps hk kind tk₁ tk₂ hspk hlr, collCh_keeps hk, crOf_keeps hk,
    authPartnered_envMap π₁ π₂ e (fun ts _ => hπ _ _)]
  rfl

end Gen

section Inst

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ) (rt : Bool)
  (uk : AliceLT t Msg) (tk : BobLT t)

/-- The map from the per-slot world to the slot-free world, on states. -/
theorem π1_eq (p : PQ t) :
    π1 o ae prm hasOPK kind keysMode ed i rt uk tk p =
      Prod.map (envMap (H₂ := HM o ae prm hasOPK kind keysMode ed uk tk) (mapA id)
        (mapB (fun _ => false) id)) forgetS := by
  funext x
  simp only [π1, π2, forgetX, Prod.map, envMap_envMap]
  rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem keeps_forget {η₁ η₂ : Type} (fh : η₁ → η₂) :
    Keeps (t := t) (Msg := Msg) (mapA (id : Tag t → Tag t)) (mapB fh (id : Tag t → Tag t)) where
  view st := by rw [mapA_id]
  out st := by rw [mapA_id]
  pair st := by rw [bobPair_mapB]

/-- The gated scores of the per-slot world are those of the slot-free world. -/
theorem F6_π1 (p : PQ t) (kind' : PrekeyKind) {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt (some
        p) uk tk)) ×
      PQState t) St) (c : Bool) :
    F6 (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind' tk
        (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r) c =
      F6 (kmP (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)) kind' tk r c := by
  rw [π1_eq]
  exact F6_keeps (keeps_forget (fun _ => false)) _ _ (fun sa sb => kmP_mapB _ sa sb) kind' tk tk
    rfl rfl forgetS r c

theorem F6tg_π1 (p : PQ t) (kind' : PrekeyKind) {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt (some
        p) uk tk)) ×
      PQState t) St) (c : Bool) :
    F6 (tgP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind' tk
        (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r) c =
      F6 (tgP (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)) kind' tk r c := by
  rw [π1_eq]
  exact F6_keeps (keeps_forget (fun _ => false)) _ _ (fun sa sb => tgP_mapB _ sa sb) kind' tk tk
    rfl rfl forgetS r c

theorem F5_π1 (p : PQ t) (kind' : PrekeyKind) {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt (some
        p) uk tk)) ×
      PQState t) St) :
    F5 (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind' tk
        (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r).sCh.1 =
      F5 (kmP (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)) kind' tk r.sCh.1 := by
  rw [π1_eq]
  exact F5_keeps (keeps_forget (fun _ => false)) _ _ (fun sa sb => kmP_mapB _ sa sb) kind' tk tk
    rfl rfl r.sCh.1

theorem F5tg_π1 (p : PQ t) (kind' : PrekeyKind) {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt (some
        p) uk tk)) ×
      PQState t) St) :
    F5 (tgP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind' tk
        (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r).sCh.1 =
      F5 (tgP (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)) kind' tk r.sCh.1 := by
  rw [π1_eq]
  exact F5_keeps (keeps_forget (fun _ => false)) _ _ (fun sa sb => tgP_mapB _ sa sb) kind' tk tk
    rfl rfl r.sCh.1

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem keeps_cca (d : t.SK) : Keeps (t := t) (Msg := Msg) aC (bC d) where
  view st := by cases st <;> rfl
  out st := by cases st <;> rfl
  pair st := by
    unfold bC
    rw [bobPair_scrubSel, bobPair_mapB]

theorem partner_cca (pk : t.PK) (sk d : t.SK) (sa : AliceState t Msg (Tag t))
    (sb : BobState t Bool (Tag t)) :
    (tagPartnering prm (ccaR o ae prm msg hasOPK kind pk d i uk tk)).partner (aC sa) (bC d sb) ↔
      (kmP (prm := prm) (hybC o ae prm hasOPK kind ed pk sk i uk tk)).partner sa sb := by
  simp only [tagPartnering, kmP]
  constructor
  · rintro ⟨uk', av, enc, tk', s', h', bv', g, ha, hb, had⟩
    rcases sa with uk₁ | ⟨uk₁, av₁, enc₁, g₁⟩ | ⟨uk₁, av₁, enc₁, g₁⟩ <;> simp [aC] at ha
    rcases sb with _ | ⟨tk₂, s₂, h₂⟩ | ⟨tk₂, s₂, h₂, bv₂, g₂⟩ <;>
      simp [bC, scrubSel, mapB] at hb
    injection ha with h1 h2 h3 h4
    injection hb with h5 h6 h7 h8 h9
    refine ⟨uk₁, av₁, enc₁, g₁, tk₂, s₂, h₂, bv₂, g₂, rfl, rfl, h4.trans h9.symm, ?_⟩
    rw [h2, had, ← h8]
    cases h₂ <;> rfl
  · rintro ⟨uk', av, enc, g, tk', s', h', bv', g', rfl, rfl, hg, had⟩
    refine ⟨uk', av, encC g enc, scrubLr d tk', if h' then scrubSk d s' else s', h',
      if h' then scrubViewSk d bv' else bv', g.1, rfl, ?_, ?_⟩
    · rw [hg]; rfl
    · rw [had]
      cases h' <;> rfl

end Inst

theorem pe_bind_eqd {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) (f : α → ProbComp Prop) :
    prEvent (mx >>= f) = prEvent (my >>= f) := by
  have := EvalDistEq.prEvent_eq (EvalDistEq.bind h (g := f) fun _ => EvalDistEq.rfl)
    (fun x => x)
  simpa using this

theorem pe_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → Prop) :
    prEvent (mx >>= fun a => (f a) <$> my) = prEvent (my >>= fun b => (fun a => f a b) <$> mx) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact prEvent_bind_bind_swap _ _ _

theorem pe_bind_sum {α : Type} (mx : ProbComp α) (N : ℕ) (F : ℕ → α → ProbComp Prop)
    (G : α → ProbComp Prop)
    (h : ∀ x ∈ support mx, ∑ i ∈ Finset.range N, prEvent (F i x) = prEvent (G x)) :
    ∑ i ∈ Finset.range N, prEvent (mx >>= F i) = prEvent (mx >>= G) := by
  let _ : MeasurableSpace α := ⊤
  simp only [prEvent_bind_of_discrete]
  rw [← MeasureTheory.lintegral_finset_sum _ fun i _ => Measurable.of_discrete]
  exact MeasureTheory.lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx h)

/-- An event of the challenge stage of a run of the two stages is an event of the challenge
stage alone. -/
theorem run2_ch {ι : Type} {spec : OracleSpec.{0, 0} ι} {S St K : Type} [SampleableType K]
    (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S) (key : S → Option K)
    (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool) (P : St × S → Prop) :
    Pr{let r ← run2 impl s₀ done key ch po}[P (r.st, r.sCh)] =
      Pr{let z ← (simulateQ impl ch).run s₀}[P z] := by
  unfold run2
  simp only [map_bind, map_pure]
  refine pe_const' _ _ _ fun b => ?_
  rw [map_eq_bind_pure_comp]
  refine pe_congr _ _ _ fun z => ?_
  refine pe_const' _ _ _ fun K1 => ?_
  rw [pe_const]
  rfl

theorem pe_drop_coin {α : Type} (mx : ProbComp α) (Q : α → Prop) :
    Pr{let r ← mx; let _c ← ($ᵗ Bool)}[Q r] = Pr{let r ← mx}[Q r] := by
  show prEvent (mx >>= fun r => (fun _ => Q r) <$> ($ᵗ Bool)) = prEvent (Q <$> mx)
  rw [map_eq_bind_pure_comp (f := Q) (x := mx)]
  refine pe_congr _ _ _ fun r => ?_
  rw [map_eq_bind_pure_comp]
  exact pe_const _ _

section CCARun

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- The last-resort draw of the reductions with the slot key `pk` and the placeholder `d`. -/
def lrRed (pk : t.PK) (d : t.SK) (ikB : EC t) : ProbComp (Option (PQ t × Ans t t.Sig)) :=
  match kind with
  | .lastResort => do
      let σ ← o.sign ikB.2 (o.encodePQ pk)
      pure (some ((pk, d), σ))
  | .oneTime => lastResortDraw o .oneTime ikB

/-- The score of `ccaRed₆` on a run of the composed handler. -/
def scoreC₆ (prm : UParams t) (kind : PrekeyKind)
    (H : Hooks t Msg C Bool (KM t) (StateT (RedState t) (OracleComp (GCCASpec t)))) (tk : BobLT t)
    {St : Type} (w : Run2 ((AKE.UAKE.Env (uakeSim prm H) × RedState t) × GCCAState t) St)
    (c : Bool) : Bool :=
  if !w.sPo.1.2.chalSS.isSome then false
  else F6 (tagPartnering prm H) kind tk (Run2.map (fun x => (x.1.1, (x.1.2, x.2))) w) c

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- The last-resort draw with the placeholder is the scrub of the draw with the private half. -/
theorem lrRed_scrub (pk : t.PK) (sk d : t.SK) (ikB : EC t) :
    lrRed o kind pk d ikB =
      (fun lr => lr.map fun x => ((x.1.1, d), x.2)) <$> lrRed o kind pk sk ikB := by
  unfold lrRed
  cases kind
  · simp [lastResortDraw]
  · simp

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem lrRed_mem (pk : t.PK) (sk : t.SK) (ikB : EC t) (lr)
    (hlr : lr ∈ support (lrRed o kind pk sk ikB)) :
    (kind = .lastResort → ∃ σ, lr = some ((pk, sk), σ)) ∧ (kind = .oneTime → lr = none) := by
  unfold lrRed at hlr
  cases kind
  · simp [lastResortDraw] at hlr
    exact ⟨(fun h => by cases h), fun _ => hlr⟩
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hlr
    obtain ⟨σ, -, rfl⟩ := hlr
    exact ⟨fun _ => ⟨σ, rfl⟩, (fun h => by cases h)⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
/-- The outputs of the setup draws. -/
theorem setup_mem (s) (hs : s ∈ support (uakeSetup o msg kind)) :
    s.1.ik ∈ support o.ecKeys ∧ (∀ pq σ, s.2.lr = some (pq, σ) → pq ∈ support o.pqKeys) ∧
      (kind = .oneTime → s.2.lr = none) := by
  unfold uakeSetup at hs
  obtain ⟨ikA, hikA, hs⟩ := support_bind_exists hs
  obtain ⟨ikB, -, hs⟩ := support_bind_exists hs
  obtain ⟨spk, -, hs⟩ := support_bind_exists hs
  obtain ⟨σ, -, hs⟩ := support_bind_exists hs
  obtain ⟨lr, hlr, hs⟩ := support_bind_exists hs
  rw [(mem_support_pure_iff _ _).1 hs]
  refine ⟨hikA, fun pq σ' h' => ?_, fun hk => ?_⟩
  · unfold lastResortDraw at hlr
    cases kind
    · simp at hlr; rw [hlr] at h'; cases h'
    · obtain ⟨q, hq, hlr⟩ := support_bind_exists hlr
      obtain ⟨σ'', -, hlr⟩ := support_bind_exists hlr
      rw [(mem_support_pure_iff _ _).1 hlr] at h'
      cases h'
      exact hq
  · subst hk
    simpa [lastResortDraw] using hlr

/-- The run of `ccaRed₆` with the slot `i`, the game's public key `pk` and the placeholder `d`,
under the game `Jg`, from the setup draws of the reduction. -/
def ccaRun₆ (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (Jg : QueryImpl ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))
      (StateT (GCCAState t) ProbComp)) (pk : t.PK) (d : t.SK) (i : ℕ) : ProbComp Bool := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  let lr ← lrRed o kind pk d ikB
  let w ← run2 (compI (prm := prm) Jg (ccaHooks o ae prm msg hasOPK kind pk d i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩)
      ((initE ⟨ikA, ikB.1, msg⟩, RedState.initFor kind), ⟨none, false⟩)
      (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1)
      (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
  let c ← ($ᵗ Bool)
  pure (scoreC₆ prm kind (ccaHooks o ae prm msg hasOPK kind pk d i ⟨ikA, ikB.1, msg⟩
    ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩ w c)

/-- `ccaRed₆` under a game: the guessed opening, the placeholder, then `ccaRun₆`. -/
theorem ccaRed₆_run (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget)
    (Jg : QueryImpl ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))
      (StateT (GCCAState t) ProbComp)) (pk : t.PK) :
    Prod.fst <$> (simulateQ (AEAD.withUnif Jg)
      ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk)).run ⟨none, false⟩ =
      (if mult kind β = 0 then pure false else do
        let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
        let q ← o.pqKeys
        ccaRun₆ o ae prm msg hasOPK kind A Jg pk q.2 i) := by
  unfold ccaRed₆
  have hl : ∀ {α : Type} (x : ProbComp α) (g : GCCAState t),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GCCASpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  by_cases hN : mult kind β = 0
  · simp [hN]
  simp only [hN, ↓reduceIte, simulateQ_bind, StateT.run_bind, hl, bind_map_left, map_bind]
  refine bind_congr fun i => bind_congr fun q => ?_
  simp only [ccaRun₆]
  refine bind_congr fun ikA => bind_congr fun ikB => bind_congr fun spk =>
    bind_congr fun σspk => ?_
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  all_goals
    simp only [lrRed]
    refine bind_congr fun lr => ?_
    rw [simRun_comp (H := ccaHooks o ae prm msg hasOPK _ pk q.2 i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σspk, lr⟩) (hsetup := rfl)]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, hl, map_bind, bind_assoc,
      map_pure]
    try rfl

/-- The effective secret of the CCA world `real`. -/
abbrev edC (real : Bool) : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes :=
  edOf enc (if real then .real else .ssIdeal)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem edC_none (real : Bool) (ss : t.Bytes) :
    edC enc real none ss = if real then pure ss else ssDist enc := by
  cases real <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem edC_good (good : t.Bytes → Prop) (hEnc : ∀ k, good (enc k)) (real : Bool) (ss : t.Bytes)
    (hss : good ss) (e : t.Bytes) (he : e ∈ support (edC enc real none ss)) : good e := by
  rw [edC_none] at he
  cases real
  · simp only [Bool.false_eq_true, ↓reduceIte, ssDist, support_map, Set.mem_image] at he
    obtain ⟨k, -, rfl⟩ := he
    exact hEnc k
  · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at he
    rw [he]; exact hss

/-- **The per-slot projection of `ccaRed₆`.** For a fixed game pair `(pk, sk)` and placeholder
`d`, the score of the reduction's run under the game is the gated score of the per-slot world,
written on the slot-free world, with the partners on the key material. -/
theorem ccaProj₆ (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (real : Bool) (i : ℕ) (hi : kind = .lastResort → i = 0) (pk : t.PK) (sk d : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let w ← run2 (compI (prm := prm) (gccaImpl o enc pk sk real)
          (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk))
          ((initE uk, RedState.initFor kind), ⟨none, false⟩)
          (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po
       let c ← ($ᵗ Bool)}[
        scoreC₆ prm kind (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk)
          w c = true] =
      Pr{let r ← runH (prm := prm) (H1 o ae prm hasOPK kind false (edC enc real) i true
             (some (pk, sk))
            uk tk) uk tk ch po
         let c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc real) uk tk)) kind tk
          (Run2.map (π1 o ae prm hasOPK kind false (edC enc real) i true uk tk (pk, sk)) r) c =
              true] := by
  have hlr' : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
    · rw [hlr1 hk] at hl; cases hl
    · obtain ⟨σ', hσ⟩ := hlr hk
      rw [hσ] at hl
      cases hl
      exact hpk
  have hgr : (true = true → true = true) := fun _ => rfl
  have hD := run2_dist (flatImpl (prm := prm) (hybC o ae prm hasOPK kind (edC enc real) pk sk i uk
      tk) tk)
    (compI (prm := prm) (gccaImpl o enc pk sk real)
      (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk))
    (HInv o ae prm hasOPK kind false (edC enc real) (some i) true true (some (pk, sk)) uk tk true)
    (projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk)
    (fun q x hx z hz => hinv_step valid shape good cipher h huk hlr' (fun hk => hlr1 hk) hgr
      (fun p' hp' => by cases hp'; exact hpk) (edC_good enc good hEnc real) q x hx z hz)
    (fun q x hx => projCCA_step o ae prm msg hasOPK kind enc real (edC enc real) pk sk d i uk tk
      valid shape good cipher h huk hEnc hpk (edC_none enc real) hlr q x hx)
    (fun x => (doneE x.1, x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun x => keyOf x.1) (fun x => keyOf x.1.1)
    (fun x hx => ⟨hx.done, rfl⟩)
    (fun x => by
      rcases x with ⟨⟨c, ⟨st, tr⟩, dn, ts⟩, s'⟩
      cases st <;> rfl) ch po (initE uk, PQState.init t) hinv_init
  have h0 : projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk
      (initE uk, PQState.init t) = ((initE uk, RedState.initFor kind), ⟨none, false⟩) := by
    simp [projCCA, redC, RedState.initFor, RedState.init, PQState.init, firstPub, initE, envMap,
      aC]
  rw [h0] at hD
  rw [← pe_bind_eqd hD, bind_map_left]
  unfold runH
  refine prEvent_bind_congr_of_support _ _ _ fun r hr => ?_
  obtain ⟨hTG, hTt, -⟩ := h1_gate o ae prm hasOPK kind false (edC enc real) i true uk tk valid shape
    good cipher h huk hlr' (fun hk => hlr1 hk) (edC_good enc good hEnc real) hi ch po (pk,
        sk) hpk r hr
  refine pe_iff _ _ _ fun c => ?_
  rw [F6_π1]
  have hF := F6_keeps (keeps_cca d) (kmP (prm := prm) (hybC o ae prm hasOPK kind (edC enc
      real) pk sk
      i uk tk)) (tagPartnering prm (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)))
    (fun sa sb => partner_cca o ae prm msg hasOPK kind (edC enc real) i uk tk pk sk d sa sb) kind tk
    (scrubLr d tk) rfl (scrubLr_lr_fst d tk) (fun s => (redC kind pk i s)) r c
  have hG : ((Run2.map (projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk) r).sPo.1.2
      ).chalSS.isSome = r.sPo.2.dhA.isSome := by
    simp only [Run2.map, projCCA, redC]
    by_cases hT : r.sPo.2.dhA.isSome = true
    · simp only [hT, ↓reduceIte, Option.isSome_map]
      exact hTt hT
    · simp [hT]
  unfold scoreC₆
  rw [hG]
  have hmap : Run2.map (fun x => (x.1.1, (x.1.2, x.2)))
      (Run2.map (projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk) r) =
      Run2.map (Prod.map (envMap (H₂ := ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk))
        aC (bC d)) fun s => redC kind pk i s) r := rfl
  rw [hmap, hF]
  by_cases hT : r.sPo.2.dhA.isSome = true
  · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hs => ⟨hTG.1 hT, hs⟩, fun hs => hs.2⟩
  · have hT' : r.sPo.2.dhA.isSome = false := Bool.eq_false_iff.2 hT
    simp only [hT', Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    exact fun hg => absurd hg.1 hT

/-- **One run of `ccaRed₆` with a fixed slot, game pair and placeholder** has the distribution of
the gated score of the per-slot world with the game pair, after the setup draws. -/
theorem ccaPre₆ (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (real : Bool) (i : ℕ)
    (hi : kind = .lastResort → i = 0) (p : PQ t) (hp : p ∈ support o.pqKeys) (d : t.SK) :
    Pr{let b ← ccaRun₆ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 d i}[b = true] =
      Pr{let ikA ← o.ecKeys
         let ikB ← o.ecKeys
         let spk ← o.ecKeys
         let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
         let lr ← lrRed o kind p.1 p.2 ikB
         let r ← runH (prm := prm) (H1 o ae prm hasOPK kind false (edC enc real) i true (some p)
           ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
           (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
         let c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc real) ⟨ikA, ikB.1, msg⟩
          ⟨ikB, spk, σspk, lr⟩)) kind ⟨ikB, spk, σspk, lr⟩
          (Run2.map (π1 o ae prm hasOPK kind false (edC enc real) i true ⟨ikA, ikB.1, msg⟩
            ⟨ikB, spk, σspk, lr⟩ p) r) c = true] := by
  unfold ccaRun₆
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun ikA hikA => ?_
  refine pe_congr _ _ _ fun ikB => pe_congr _ _ _ fun spk => pe_congr _ _ _ fun σspk => ?_
  rw [lrRed_scrub o kind p.1 p.2 d ikB, bind_map_left]
  refine prEvent_bind_congr_of_support _ _ _ fun lr hlr => ?_
  obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind p.1 p.2 ikB lr hlr
  have := ccaProj₆ o ae prm msg hasOPK kind enc valid shape good cipher h hEnc real i hi p.1 p.2 d
    hp ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ (h.ecValid ikA hikA)
    (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
  exact this

/-- **Assembly of a per-slot identity.** The gated events of the per-slot worlds with the slot
pair drawn first, after the setup draws of a reduction, have the probabilities of the gated events
of the slot-free world after the setup of the scheme. -/
theorem slot_assemble (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (keysMode : Bool)
    (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) (rt : Bool)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (i : ℕ)
    (Φ : (uk : AliceLT t Msg) → (tk : BobLT t) →
      Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
        A.State → Bool → Prop) :
    Pr{let p ← o.pqKeys
       let ikA ← o.ecKeys
       let ikB ← o.ecKeys
       let spk ← o.ecKeys
       let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
       let lr ← lrRed o kind p.1 p.2 ikB
       let r ← runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p)
         ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
         (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
       let c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧ Φ ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
        (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt ⟨ikA, ikB.1, msg⟩
          ⟨ikB, spk, σspk, lr⟩ p) r) c] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧ Φ s.1 s.2 r c] := by
  simp only [uakeSetup, map_bind, bind_assoc, pure_bind]
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_congr_of_support _ _ _ fun ikA hikA => ?_
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun ikB => ?_
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun spk => ?_
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun σspk => ?_
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  · simp only [lrRed, lastResortDraw, pure_bind]
    refine Eq.trans (pe_congr _ _ _ fun a => pe_swap _ _ _) ?_
    rw [prEvent_bind_bind_swap]
    refine pe_congr _ _ _ fun c => ?_
    exact slot_chain o ae prm hasOPK .oneTime keysMode ed i rt ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, none⟩ valid shape good cipher h (h.ecValid ikA hikA)
      (fun pq σ h' => by cases h') (fun _ => rfl) hed (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
      (fun r => Φ ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, none⟩ r c)
  · simp only [lrRed, lastResortDraw, bind_assoc, pure_bind]
    refine prEvent_bind_congr_of_support _ _ _ fun a ha => ?_
    refine pe_congr _ _ _ fun σ' => ?_
    refine Eq.trans (pe_swap _ _ _) ?_
    refine pe_congr _ _ _ fun c => ?_
    exact slot_chain_lr o ae prm hasOPK .lastResort keysMode ed i rt ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, some ((a.1, a.2), σ')⟩ valid shape good cipher rfl h (h.ecValid ikA hikA)
      (fun pq σ h' => by cases h'; exact ha) hed (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
      (fun r => Φ ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, some ((a.1, a.2), σ')⟩ r c) a ha

/-- **The per-slot identity of `ccaRed₆`**: the reduction with the slot `i` in the world `real`
has the probability of the gated score of the slot-free world of that world, with the partners on
the key material. -/
theorem ccaSlot₆ (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (real : Bool) (i : ℕ)
    (hi : kind = .lastResort → i = 0) :
    Pr{let p ← o.pqKeys; let q ← o.pqKeys
       let b ← ccaRun₆ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i}[
        b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2)) kind s.2 r c = true] := by
  rw [← slot_assemble o ae prm msg hasOPK kind valid shape good cipher h false (edC enc real)
    (edC_good enc good hEnc real) true A i
    (fun uk tk r c => F6 (kmP (HM o ae prm hasOPK kind false (edC enc real) uk tk)) kind tk r c =
      true)]
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  refine pe_const' _ _ _ fun q => ?_
  exact ccaPre₆ o ae prm msg hasOPK kind enc valid shape good cipher h hEnc A real i hi p hp q.2

/-- The score of `ccaRed₅` on a run of the challenge stage of the composed handler. -/
def scoreC₅ (prm : UParams t) (kind : PrekeyKind)
    (H : Hooks t Msg C Bool (KM t) (StateT (RedState t) (OracleComp (GCCASpec t)))) (tk : BobLT t)
    {St : Type} (z : St × ((AKE.UAKE.Env (uakeSim prm H) × RedState t) × GCCAState t)) : Bool :=
  z.2.1.2.chalSS.isSome && F5 (tagPartnering prm H) kind tk z.2.1.1

/-- The run of `ccaRed₅` with the slot `i`, the game's public key `pk` and the placeholder `d`,
under the game `Jg`, from the setup draws of the reduction. -/
def ccaRun₅ (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (Jg : QueryImpl ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))
      (StateT (GCCAState t) ProbComp)) (pk : t.PK) (d : t.SK) (i : ℕ) : ProbComp Bool := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  let lr ← lrRed o kind pk d ikB
  let z ← (simulateQ (compI (prm := prm) Jg (ccaHooks o ae prm msg hasOPK kind pk d i
      ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩)
      (A.challenge ⟨ikA, ikB.1, msg⟩ none)).run
      ((initE ⟨ikA, ikB.1, msg⟩, RedState.initFor kind), ⟨none, false⟩)
  pure (scoreC₅ prm kind (ccaHooks o ae prm msg hasOPK kind pk d i ⟨ikA, ikB.1, msg⟩
    ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩ z)

/-- `ccaRed₅` under a game: the guessed opening, the placeholder, then `ccaRun₅`. -/
theorem ccaRed₅_run (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget)
    (Jg : QueryImpl ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))
      (StateT (GCCAState t) ProbComp)) (pk : t.PK) :
    Prod.fst <$> (simulateQ (AEAD.withUnif Jg)
      ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk)).run ⟨none, false⟩ =
      (if mult kind β = 0 then pure false else do
        let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
        let q ← o.pqKeys
        ccaRun₅ o ae prm msg hasOPK kind A Jg pk q.2 i) := by
  unfold ccaRed₅
  have hl : ∀ {α : Type} (x : ProbComp α) (g : GCCAState t),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GCCASpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  by_cases hN : mult kind β = 0
  · simp [hN]
  simp only [hN, ↓reduceIte, simulateQ_bind, StateT.run_bind, hl, bind_map_left, map_bind]
  refine bind_congr fun i => bind_congr fun q => ?_
  simp only [ccaRun₅]
  refine bind_congr fun ikA => bind_congr fun ikB => bind_congr fun spk =>
    bind_congr fun σspk => ?_
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  all_goals
    simp only [lrRed]
    refine bind_congr fun lr => ?_
    rw [SigBad.simChallenge_joint (H := ccaHooks o ae prm msg hasOPK _ pk q.2 i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σspk, lr⟩) (hsetup := rfl)]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, hl, map_bind, bind_assoc,
      map_pure]
    try (refine bind_congr fun z => ?_; simp only [scoreC₅, F5, Bool.and_assoc])

/-- **The per-slot projection of `ccaRed₅`.** -/
theorem ccaProj₅ (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (real : Bool) (i : ℕ) (hi : kind = .lastResort → i = 0) (pk : t.PK) (sk d : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let z ← (simulateQ (compI (prm := prm) (gccaImpl o enc pk sk real)
          (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk)) ch).run
          ((initE uk, RedState.initFor kind), ⟨none, false⟩)}[
        scoreC₅ prm kind (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk)
          z = true] =
      Pr{let r ← runH (prm := prm) (H1 o ae prm hasOPK kind false (edC enc real) i true
             (some (pk, sk))
            uk tk) uk tk ch po
         let _c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F5 (kmP (HM o ae prm hasOPK kind false (edC enc real) uk tk)) kind tk
          (Run2.map (π1 o ae prm hasOPK kind false (edC enc real) i true uk tk (pk, sk)) r).sCh.1 =
          true] := by
  have hlr' : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
    · rw [hlr1 hk] at hl; cases hl
    · obtain ⟨σ', hσ⟩ := hlr hk
      rw [hσ] at hl
      cases hl
      exact hpk
  have hgr : (true = true → true = true) := fun _ => rfl
  have hinv := fun q x hx z hz => hinv_step (kd := keysDist t) (o := o) (ae := ae) (prm := prm)
      (hasOPK := hasOPK)
    (kind := kind) (keysMode := false) (ed := edC enc real) (gs := some i) (gi := true)
    (rawTrue := true) (pin := some (pk, sk)) (uk := uk) (tk := tk) (gr := true) valid shape good
    cipher h huk hlr' (fun hk => hlr1 hk) hgr (fun p' hp' => by cases hp'; exact hpk)
    (edC_good enc good hEnc real) q x hx z hz
  have hD := run2_dist (flatImpl (prm := prm) (hybC o ae prm hasOPK kind (edC enc real) pk sk i uk
      tk) tk)
    (compI (prm := prm) (gccaImpl o enc pk sk real)
      (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk))
    (HInv o ae prm hasOPK kind false (edC enc real) (some i) true true (some (pk, sk)) uk tk true)
    (projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk) hinv
    (fun q x hx => projCCA_step o ae prm msg hasOPK kind enc real (edC enc real) pk sk d i uk tk
      valid shape good cipher h huk hEnc hpk (edC_none enc real) hlr q x hx)
    (fun x => (doneE x.1, x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun x => keyOf x.1) (fun x => keyOf x.1.1)
    (fun x hx => ⟨hx.done, rfl⟩)
    (fun x => by
      rcases x with ⟨⟨c, ⟨st, tr⟩, dn, ts⟩, s'⟩
      cases st <;> rfl) ch po (initE uk, PQState.init t) hinv_init
  have h0 : projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk
      (initE uk, PQState.init t) = ((initE uk, RedState.initFor kind), ⟨none, false⟩) := by
    simp [projCCA, redC, RedState.initFor, RedState.init, PQState.init, firstPub, initE, envMap,
      aC]
  rw [h0] at hD
  rw [← run2_ch _ _ (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po
    (fun z => scoreC₅ prm kind (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk))
      (scrubLr d tk) z = true), pe_drop_coin, ← EvalDistEq.prEvent_eq hD, prEvent_map]
  unfold runH
  refine prEvent_congr_of_support _ _ _ fun r hr => ?_
  obtain ⟨hTG, -, -⟩ := h1_gate o ae prm hasOPK kind false (edC enc real) i true uk tk valid shape
    good cipher h huk hlr' (fun hk => hlr1 hk) (edC_good enc good hEnc real) hi ch po (pk, sk) hpk r
    hr
  obtain ⟨hIch, -⟩ := run2_inv _ _ hinv _ hinv_init _ (fun x hx => hx.done) _ ch po r hr
  obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind false (edC enc real) uk tk _ _ rfl w hw
  have hdA' : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
  have hG : (redC kind pk i r.sCh.2).1.chalSS.isSome = r.sPo.2.dhA.isSome := by
    rw [hdA']
    simp only [redC]
    by_cases hT : r.sCh.2.dhA.isSome = true
    · simp only [hT, ↓reduceIte, Option.isSome_map]
      obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hT
      obtain ⟨rec, g, -, hg, -⟩ := hIch.target dA hd
      rw [hg]; rfl
    · simp [hT]
  rw [F5_π1]
  have hF := F5_keeps (keeps_cca d) (kmP (prm := prm) (hybC o ae prm hasOPK kind (edC enc
      real) pk sk
      i uk tk)) (tagPartnering prm (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)))
    (fun sa sb => partner_cca o ae prm msg hasOPK kind (edC enc real) i uk tk pk sk d sa sb) kind tk
    (scrubLr d tk) rfl (scrubLr_lr_fst d tk) r.sCh.1
  show (scoreC₅ prm kind _ (scrubLr d tk) (r.st, ((envMap aC (bC d) r.sCh.1,
    (redC kind pk i r.sCh.2).1), (redC kind pk i r.sCh.2).2))) = true ↔ _
  unfold scoreC₅
  simp only
  rw [hG, hF]
  by_cases hT : r.sPo.2.dhA.isSome = true
  · simp only [hT, Bool.true_and]
    exact ⟨fun hs => ⟨hTG.1 hT, hs⟩, fun hs => hs.2⟩
  · have hT' : r.sPo.2.dhA.isSome = false := Bool.eq_false_iff.2 hT
    simp only [hT', Bool.false_and, Bool.false_eq_true, false_iff, not_and]
    exact fun hg => absurd hg.1 hT

/-- **`GenINDCCA` for `ccaRed₆`, averaged over the guessed opening.** -/
theorem ccaExp₆_avg (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (real : Bool) (hN : mult kind β ≠ 0) :
    Pr{let b ← GenINDCCAExp o enc (ccaRed₆ o ae prm msg hasOPK kind A β) real}[b = true] =
      ((mult kind β : ℝ≥0∞))⁻¹ * ∑ i ∈ Finset.range (mult kind β),
        Pr{let p ← o.pqKeys; let q ← o.pqKeys
           let b ← ccaRun₆ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i}[
          b = true] := by
  have h1 : GenINDCCAExp o enc (ccaRed₆ o ae prm msg hasOPK kind A β) real = (do
      let p ← o.pqKeys
      let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
      let q ← o.pqKeys
      ccaRun₆ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i) := by
    unfold GenINDCCAExp
    refine bind_congr fun p => ?_
    have := ccaRed₆_run o ae prm msg hasOPK kind A β (gccaImpl o enc p.1 p.2 real) p.1
    rw [if_neg hN] at this
    rw [← this]
    rfl
  rw [h1]
  simp only [map_bind]
  rw [prEvent_bind_bind_swap]
  have := prEvent_uniformSlot_eq_avg (mult kind β) (Nat.pos_of_ne_zero hN)
    (fun i => do
      let p ← o.pqKeys
      let q ← o.pqKeys
      ccaRun₆ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i)
    (fun b => b = true)
  simp only [map_bind] at this
  rw [← this]


/-- **The gate identity of the experiment**: over the slots below `mult kind β`, the gated events
of the slot-free world add up to the event on a successful target attempt. -/
theorem gate_full (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (keysMode : Bool)
    (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β)
    (Φ : (uk : AliceLT t Msg) → (tk : BobLT t) →
      Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
        A.State → Bool → Prop) :
    ∑ i ∈ Finset.range (mult kind β),
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧ Φ s.1 s.2 r c] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧ Φ s.1 s.2 r c] := by
  refine pe_bind_sum _ _ _ _ fun s hs => ?_
  obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
  refine pe_bind_sum _ _ _ _ fun c _ => ?_
  exact gate_sum o ae prm hasOPK kind keysMode ed s.1 s.2 valid shape good cipher h
    (h.ecValid _ hik) hlr hlr1 hed (A.challenge s.1 none) A.post β.ch.opens (hβ.1 s.1 none).1
    (mult kind β) (fun j h1 h2 => by
      cases kind
      · exact h1 rfl
      · simp [mult, h2 rfl]) (fun r => Φ s.1 s.2 r c)

/-- **`GenINDCCA` for `ccaRed₆`**: `N` times the probability that the reduction wins in the
world `real` is the probability of the score on a successful target attempt in the slot-free
world of that world. -/
theorem ccaExp₆_eq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (real : Bool) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenINDCCAExp o enc (ccaRed₆ o ae prm msg hasOPK kind A β) real}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2)) kind s.2 r c = true] := by
  have hg := gate_full o ae prm msg hasOPK kind valid shape good cipher h false (edC enc real)
    (edC_good enc good hEnc real) A β hβ
    (fun uk tk r c => F6 (kmP (HM o ae prm hasOPK kind false (edC enc real) uk tk)) kind tk r c =
      true)
  beta_reduce at hg
  rw [← hg]
  by_cases hN : mult kind β = 0
  · rw [hN]; simp
  rw [ccaExp₆_avg o ae prm msg hasOPK kind enc A β real hN, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _), one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine ccaSlot₆ o ae prm msg hasOPK kind enc valid shape good cipher h hEnc A real i fun hk => ?_
  rw [Finset.mem_range] at hi
  subst hk
  simpa [mult] using hi

/-- **One run of `ccaRed₅` with a fixed slot, game pair and placeholder** has the distribution of
the gated score of the per-slot world with the game pair, after the setup draws. -/
theorem ccaPre₅ (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (real : Bool) (i : ℕ)
    (hi : kind = .lastResort → i = 0) (p : PQ t) (hp : p ∈ support o.pqKeys) (d : t.SK) :
    Pr{let b ← ccaRun₅ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 d i}[b = true] =
      Pr{let ikA ← o.ecKeys
         let ikB ← o.ecKeys
         let spk ← o.ecKeys
         let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
         let lr ← lrRed o kind p.1 p.2 ikB
         let r ← runH (prm := prm) (H1 o ae prm hasOPK kind false (edC enc real) i true (some p)
           ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
           (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
         let _c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F5 (kmP (HM o ae prm hasOPK kind false (edC enc real) ⟨ikA, ikB.1, msg⟩
          ⟨ikB, spk, σspk, lr⟩)) kind ⟨ikB, spk, σspk, lr⟩
          (Run2.map (π1 o ae prm hasOPK kind false (edC enc real) i true ⟨ikA, ikB.1, msg⟩
            ⟨ikB, spk, σspk, lr⟩ p) r).sCh.1 = true] := by
  unfold ccaRun₅
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun ikA hikA => ?_
  refine pe_congr _ _ _ fun ikB => pe_congr _ _ _ fun spk => pe_congr _ _ _ fun σspk => ?_
  rw [lrRed_scrub o kind p.1 p.2 d ikB, bind_map_left]
  refine prEvent_bind_congr_of_support _ _ _ fun lr hlr => ?_
  obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind p.1 p.2 ikB lr hlr
  have := ccaProj₅ o ae prm msg hasOPK kind enc valid shape good cipher h hEnc real i hi p.1 p.2 d
    hp ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ (h.ecValid ikA hikA)
    (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
  simp only [map_pure, bind_pure_comp]
  exact this

/-- **The per-slot identity of `ccaRed₅`**: the reduction with the slot `i` in the world `real`
has the probability of the gated score of the slot-free world of that world, with the partners on
the key material. -/
theorem ccaSlot₅ (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (real : Bool) (i : ℕ)
    (hi : kind = .lastResort → i = 0) :
    Pr{let p ← o.pqKeys; let q ← o.pqKeys
       let b ← ccaRun₅ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i}[
        b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧
        F5 (kmP (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  rw [← slot_assemble o ae prm msg hasOPK kind valid shape good cipher h false (edC enc real)
    (edC_good enc good hEnc real) true A i
    (fun uk tk r _ => F5 (kmP (HM o ae prm hasOPK kind false (edC enc real) uk tk)) kind
        tk r.sCh.1 =
      true)]
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  refine pe_const' _ _ _ fun q => ?_
  exact ccaPre₅ o ae prm msg hasOPK kind enc valid shape good cipher h hEnc A real i hi p hp q.2

/-- **`GenINDCCA` for `ccaRed₅`, averaged over the guessed opening.** -/
theorem ccaExp₅_avg (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (real : Bool) (hN : mult kind β ≠ 0) :
    Pr{let b ← GenINDCCAExp o enc (ccaRed₅ o ae prm msg hasOPK kind A β) real}[b = true] =
      ((mult kind β : ℝ≥0∞))⁻¹ * ∑ i ∈ Finset.range (mult kind β),
        Pr{let p ← o.pqKeys; let q ← o.pqKeys
           let b ← ccaRun₅ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i}[
          b = true] := by
  have h1 : GenINDCCAExp o enc (ccaRed₅ o ae prm msg hasOPK kind A β) real = (do
      let p ← o.pqKeys
      let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
      let q ← o.pqKeys
      ccaRun₅ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i) := by
    unfold GenINDCCAExp
    refine bind_congr fun p => ?_
    have := ccaRed₅_run o ae prm msg hasOPK kind A β (gccaImpl o enc p.1 p.2 real) p.1
    rw [if_neg hN] at this
    rw [← this]
    rfl
  rw [h1]
  simp only [map_bind]
  rw [prEvent_bind_bind_swap]
  have := prEvent_uniformSlot_eq_avg (mult kind β) (Nat.pos_of_ne_zero hN)
    (fun i => do
      let p ← o.pqKeys
      let q ← o.pqKeys
      ccaRun₅ o ae prm msg hasOPK kind A (gccaImpl o enc p.1 p.2 real) p.1 q.2 i)
    (fun b => b = true)
  simp only [map_bind] at this
  rw [← this]


/-- **`GenINDCCA` for `ccaRed₅`**: `N` times the probability that the reduction wins in the
world `real` is the probability of the score on a successful target attempt in the slot-free
world of that world. -/
theorem ccaExp₅_eq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (real : Bool) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenINDCCAExp o enc (ccaRed₅ o ae prm msg hasOPK kind A β) real}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (kmP (HM o ae prm hasOPK kind false (edC enc real) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  have hg := gate_full o ae prm msg hasOPK kind valid shape good cipher h false (edC enc real)
    (edC_good enc good hEnc real) A β hβ
    (fun uk tk r _ => F5 (kmP (HM o ae prm hasOPK kind false (edC enc real) uk tk)) kind
        tk r.sCh.1 =
      true)
  beta_reduce at hg
  rw [← hg]
  by_cases hN : mult kind β = 0
  · rw [hN]; simp
  rw [ccaExp₅_avg o ae prm msg hasOPK kind enc A β real hN, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _), one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine ccaSlot₅ o ae prm msg hasOPK kind enc valid shape good cipher h hEnc A real i fun hk => ?_
  rw [Finset.mem_range] at hi
  subst hk
  simpa [mult] using hi

end CCARun

section PRFRun

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (good : t.Bytes → Prop)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- The score of `prfRed₆` on a run of the composed handler. -/
def scoreP₆ (prm : UParams t) (kind : PrekeyKind)
    (H : Hooks t Msg C Unit (GIn t × Bool) (StateT (RedState t) (OracleComp (GPRFSpec t))))
    (tk : BobLT t) {St : Type}
    (w : Run2 ((AKE.UAKE.Env (uakeSim prm H) × RedState t) × List (GIn t × Keys t)) St)
    (c : Bool) : Bool :=
  if !w.sPo.1.2.dhA.isSome then false
  else F6 (tagPartnering prm H) kind tk (Run2.map (fun x => (x.1.1, (x.1.2, x.2))) w) c

/-- The run of `prfRed₆` with the slot `i` and the slot pair `(pk, sk)` under the game `Jg`, from
the setup draws of the reduction. -/
def prfRun₆ (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (pk : t.PK) (sk : t.SK) (i : ℕ) : ProbComp Bool := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  let lr ← lrRed o kind pk sk ikB
  let w ← run2 (compI (prm := prm) Jg (prfHooks o ae prm msg hasOPK kind pk sk i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩)
      ((initE ⟨ikA, ikB.1, msg⟩, RedState.initFor kind), [])
      (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1)
      (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
  let c ← ($ᵗ Bool)
  pure (scoreP₆ prm kind (prfHooks o ae prm msg hasOPK kind pk sk i ⟨ikA, ikB.1, msg⟩
    ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩ w c)

/-- `prfRed₆` under a game: the guessed opening, the slot pair, then `prfRun₆`. -/
theorem prfRed₆_run (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget)
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp)) :
    Prod.fst <$> (simulateQ (AEAD.withUnif Jg) (prfRed₆ o ae prm msg hasOPK kind A β).run).run [] =
      (if mult kind β = 0 then pure false else do
        let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
        let p ← o.pqKeys
        prfRun₆ o ae prm msg hasOPK kind A Jg p.1 p.2 i) := by
  unfold prfRed₆
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List (GIn t × Keys t)),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GPRFSpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  by_cases hN : mult kind β = 0
  · simp [hN]
  simp only [hN, ↓reduceIte, simulateQ_bind, StateT.run_bind, hl, bind_map_left, map_bind]
  refine bind_congr fun i => bind_congr fun p => ?_
  simp only [prfRun₆]
  refine bind_congr fun ikA => bind_congr fun ikB => bind_congr fun spk =>
    bind_congr fun σspk => ?_
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  all_goals
    simp only [lrRed]
    refine bind_congr fun lr => ?_
    rw [simRun_comp (H := prfHooks o ae prm msg hasOPK _ p.1 p.2 i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σspk, lr⟩) (hsetup := rfl)]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, hl, map_bind, bind_assoc,
      map_pure]
    try rfl

/-- The effective secret of the PRF world `real` with the key `k`: its encoding in the real world,
the drawn secret in the ideal world. -/
def edP (k : κ) : Bool → Option (TgtSec t) → t.Bytes → ProbComp t.Bytes
  | true => edS (pure (enc k))
  | false => edOf enc .keysIdeal

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem edP_none (k : κ) (real : Bool) (ss : t.Bytes) :
    edP enc k real none ss = pure (if real then enc k else ss) := by
  cases real <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem edP_good (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool) (ss : t.Bytes)
    (hss : good ss) (e : t.Bytes) (he : e ∈ support (edP enc k real none ss)) : good e := by
  rw [edP_none] at he
  simp only [support_pure, Set.mem_singleton_iff] at he
  rw [he]
  cases real
  · exact hss
  · exact hEnc k

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem keeps_prf : Keeps (t := t) (Msg := Msg) aP bP where
  view st := by cases st <;> rfl
  out st := by cases st <;> rfl
  pair st := by cases st <;> rfl

theorem partner_prf (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (pk : t.PK) (sk : t.SK) (i : ℕ) (uk : AliceLT t Msg) (tk : BobLT t)
    (sa : AliceState t Msg (Tag t)) (sb : BobState t Bool (Tag t)) :
    (tagPartnering prm (prfHooks o ae prm msg hasOPK kind pk sk i uk tk)).partner (aP sa) (bP sb) ↔
      (tgP (prm := prm) (hybP o ae prm hasOPK kind keysMode ed pk sk i uk tk)).partner sa sb := by
  simp only [tagPartnering, tgP]
  constructor
  · rintro ⟨uk', av, enc', tk', s', h', bv', g, ha, hb, had⟩
    rcases sa with uk₁ | ⟨uk₁, av₁, enc₁, g₁⟩ | ⟨uk₁, av₁, enc₁, g₁⟩ <;> simp [mapAE] at ha
    rcases sb with _ | ⟨tk₂, s₂, h₂⟩ | ⟨tk₂, s₂, h₂, bv₂, g₂⟩ <;> simp [mapBE] at hb
    injection ha with h1 h2 h3 h4
    injection hb with h5 h6 h7 h8 h9
    refine ⟨uk₁, av₁, enc₁, g₁, tk₂, s₂, h₂, bv₂, g₂, rfl, rfl, h4.trans h9.symm, ?_⟩
    rw [h2, had, ← h8]
  · rintro ⟨uk', av, enc', g, tk', s', h', bv', g', rfl, rfl, hg, had⟩
    exact ⟨uk', av, enc', tk', s', (), bv', g.2, rfl, by rw [hg]; rfl, had⟩

/-- **The per-slot projection of `prfRed₆`.** -/
theorem prfProj₆ (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) (pk : t.PK) (sk : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let w ← run2 (compI (prm := prm) (gprfImpl o good enc k real)
          (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
          ((initE uk, RedState.initFor kind), [])
          (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po
       let c ← ($ᵗ Bool)}[
        scoreP₆ prm kind (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk w c = true] =
      Pr{let r ← runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
            (some (pk, sk)) uk tk) uk tk ch po
         let c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) uk tk)) kind tk
          (Run2.map (π1 o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk (pk, sk)) r) c =
          true] := by
  have hlr' : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
    · rw [hlr1 hk] at hl; cases hl
    · obtain ⟨σ', hσ⟩ := hlr hk
      rw [hσ] at hl
      cases hl
      exact hpk
  have hgr : (true = true → true = true) := fun _ => rfl
  have hD := run2_dist (flatImpl (prm := prm) (hybP o ae prm hasOPK kind (!real) (edP enc k real) pk
      sk i uk tk) tk)
    (compI (prm := prm) (gprfImpl o good enc k real)
      (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
    (HInv o ae prm hasOPK kind (!real) (edP enc k real) (some i) true false (some (pk, sk)) uk tk
      true)
    (projPRF o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk)
    (fun q x hx z hz => hinv_step valid shape good cipher h huk hlr' (fun hk => hlr1 hk) hgr
      (fun p' hp' => by cases hp'; exact hpk) (edP_good good enc hEnc k real) q x hx z hz)
    (fun q x hx => projPRF_step o ae prm msg hasOPK kind good enc k real (!real) (edP enc k real) pk
      sk i uk tk valid shape cipher h huk hik hspk hpk (edP_none enc k real) rfl hlr q x hx)
    (fun x => (doneE x.1, x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun x => keyOf x.1) (fun x => keyOf x.1.1)
    (fun x hx => ⟨hx.done, rfl⟩)
    (fun x => by
      rcases x with ⟨⟨c, ⟨st, tr⟩, dn, ts⟩, s'⟩
      cases st <;> rfl) ch po (initE uk, PQState.init t) hinv_init
  have h0 : projPRF o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk
      (initE uk, PQState.init t) = ((initE uk, RedState.initFor kind), []) := by
    simp [projPRF, redP, aliceP, RedState.initFor, RedState.init, PQState.init, firstPub, initE,
      envMap, mapAE]
  rw [h0] at hD
  rw [← pe_bind_eqd hD, bind_map_left]
  unfold runH
  refine prEvent_bind_congr_of_support _ _ _ fun r hr => ?_
  obtain ⟨hTG, -, -⟩ := h1_gate o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk
      valid shape
    good cipher h huk hlr' (fun hk => hlr1 hk) (edP_good good enc hEnc k real) hi ch po (pk, sk) hpk
    r hr
  refine pe_iff _ _ _ fun c => ?_
  rw [F6tg_π1]
  have hF := F6_keeps keeps_prf (tgP (prm := prm) (hybP o ae prm hasOPK kind (!real) (edP
      enc k real)
      pk sk i uk tk)) (tagPartnering prm (prfHooks o ae prm msg hasOPK kind pk sk i uk tk))
    (fun sa sb => partner_prf o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk sa sb)
    kind tk tk rfl rfl (fun s => (redP kind pk i s)) r c
  have hmap : Run2.map (fun x => (x.1.1, (x.1.2, x.2)))
      (Run2.map (projPRF o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk) r) =
      Run2.map (Prod.map (envMap (H₂ := prfHooks o ae prm msg hasOPK kind pk sk i uk tk)
        aP bP) fun s => redP kind pk i s) r := rfl
  unfold scoreP₆
  rw [hmap, hF]
  show (if !r.sPo.2.dhA.isSome then false else _) = true ↔ _
  by_cases hT : r.sPo.2.dhA.isSome = true
  · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hs => ⟨hTG.1 hT, hs⟩, fun hs => hs.2⟩
  · have hT' : r.sPo.2.dhA.isSome = false := Bool.eq_false_iff.2 hT
    simp only [hT', Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    exact fun hg => absurd hg.1 hT

/-- **One run of `prfRed₆` with a fixed key, slot and slot pair** has the distribution of the gated
score of the per-slot world with that key and pair, after the setup draws. -/
theorem prfPre₆ (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) (p : PQ t) (hp : p ∈ support o.pqKeys) :
    Pr{let b ← prfRun₆ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i}[
        b = true] =
      Pr{let ikA ← o.ecKeys
         let ikB ← o.ecKeys
         let spk ← o.ecKeys
         let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
         let lr ← lrRed o kind p.1 p.2 ikB
         let r ← runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
           (some p) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
           (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
         let c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) ⟨ikA, ikB.1, msg⟩
          ⟨ikB, spk, σspk, lr⟩)) kind ⟨ikB, spk, σspk, lr⟩
          (Run2.map (π1 o ae prm hasOPK kind (!real) (edP enc k real) i false ⟨ikA, ikB.1, msg⟩
            ⟨ikB, spk, σspk, lr⟩ p) r) c = true] := by
  unfold prfRun₆
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun ikA hikA => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun ikB hikB => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun spk hspk => ?_
  refine pe_congr _ _ _ fun σspk => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun lr hlr => ?_
  obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind p.1 p.2 ikB lr hlr
  exact prfProj₆ o ae prm msg hasOPK kind good enc valid shape cipher h hEnc k real i hi p.1 p.2 hp
    ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ (h.ecValid ikA hikA) (h.ecValid ikB hikB)
    (h.ecValid spk hspk) (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post

/-- **The per-slot identity of `prfRed₆`** for a fixed key. -/
theorem prfSlot₆ (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) :
    Pr{let p ← o.pqKeys
       let b ← prfRun₆ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2
           i}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r c =
            true] := by
  rw [← slot_assemble o ae prm msg hasOPK kind valid shape good cipher h (!real) (edP enc k real)
    (edP_good good enc hEnc k real) false A i
    (fun uk tk r c => F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) uk tk))
        kind tk r c =
      true)]
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  exact prfPre₆ o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A k real i hi p hp

/-- **`GenPRF` for `prfRed₆`, averaged over the guessed opening.** -/
theorem prfExp₆_avg (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (real : Bool) (hN : mult kind β ≠ 0) :
    Pr{let b ← GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) real}[b = true] =
      ((mult kind β : ℝ≥0∞))⁻¹ * ∑ i ∈ Finset.range (mult kind β),
        Pr{let k ← ($ᵗ κ); let p ← o.pqKeys
           let b ← prfRun₆ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i}[
          b = true] := by
  have h1 : GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) real = (do
      let k ← ($ᵗ κ)
      let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
      let p ← o.pqKeys
      prfRun₆ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i) := by
    unfold GenPRFExp
    refine bind_congr fun k => ?_
    have := prfRed₆_run o ae prm msg hasOPK kind A β (gprfImpl o good enc k real)
    rw [if_neg hN] at this
    rw [← this]
    rfl
  rw [h1]
  simp only [map_bind]
  rw [prEvent_bind_bind_swap]
  have := prEvent_uniformSlot_eq_avg (mult kind β) (Nat.pos_of_ne_zero hN)
    (fun i => do
      let k ← ($ᵗ κ)
      let p ← o.pqKeys
      prfRun₆ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i)
    (fun b => b = true)
  simp only [map_bind] at this
  rw [← this]

/-- **`GenPRF` for `prfRed₆`, with the key drawn first**: `N` times the probability that the
reduction wins in the world `real` is the probability of the score on a successful target attempt
in the slot-free world with that key. -/
theorem prfExp₆_k (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (real : Bool) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) real}[b = true] =
      Pr{let k ← ($ᵗ κ)
         let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r c =
            true] := by
  have hg : ∀ k : κ, ∑ i ∈ Finset.range (mult kind β),
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r c = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r c =
            true] := by
    intro k
    have := gate_full o ae prm msg hasOPK kind valid shape good cipher h (!real) (edP enc k real)
      (edP_good good enc hEnc k real) A β hβ
      (fun uk tk r c => F6 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) uk tk)) kind tk r
        c = true)
    beta_reduce at this
    exact this
  rw [← pe_bind_sum _ _ _ _ fun k _ => hg k]
  by_cases hN : mult kind β = 0
  · rw [hN]; simp
  rw [prfExp₆_avg o ae prm msg hasOPK kind good enc A β real hN, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _), one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine pe_congr _ _ _ fun k => ?_
  exact prfSlot₆ o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A k real i fun hk => by
    rw [Finset.mem_range] at hi
    subst hk
    simpa [mult] using hi

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem keeps_id : Keeps (t := t) (Msg := Msg) (id : AliceState t Msg (Tag t) → _)
    (id : BobState t Bool (Tag t) → _) where
  view _ := rfl
  out _ := rfl
  pair _ := rfl

/-- **Deferral of the PRF key**, for an event kept by the cast between the worlds: drawing the key
first and running the slot-free world whose effective secret is its encoding has the distribution of
the slot-free world whose effective secret is drawn at the target step. -/
theorem defer_key_gen (uk : AliceLT t Msg) (tk : BobLT t) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (E : (v : t.Bytes) → Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind false
      (edS (pure v)) uk tk)) × PQState t) St → Prop)
    (E' : Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind false (edS (ssDist
        enc)) uk tk)) ×
      PQState t) St → Prop)
    (hE : ∀ v r, E v r ↔ E' (Run2.map (Prod.map (envMap id id) id) r)) :
    Pr{let k ← ($ᵗ κ)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (pure (enc k))) uk tk) uk tk
         ch po}[E (enc k) r] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk) uk tk
            ch po}[E' r] := by
  have hD := defer_eff o ae prm hasOPK kind false none false false none uk tk (ssDist enc)
    (fun x => keyOf x.1) ch po (initE uk, PQState.init t) rfl
  unfold runH
  rw [← EvalDistEq.prEvent_eq hD]
  simp only [map_bind]
  let G : t.Bytes → ProbComp Prop := fun v =>
    (fun r => E v r) <$> run2 (flatImpl (prm := prm) (HM o ae prm hasOPK kind false (edS
        (pure v)) uk
      tk) tk) (initE uk, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po
  change prEvent (($ᵗ κ) >>= fun k => G (enc k)) = _
  rw [← bind_map_left enc ($ᵗ κ) G]
  change prEvent (ssDist enc >>= G) = _
  refine pe_congr _ _ _ fun v => ?_
  have hX' : Run2.map (Prod.map (envMap (H₂ := HE o ae prm hasOPK kind false none false false none
      uk tk (ssDist enc)) id id) id) <$> run2 (flatImpl (prm := prm) (HE o ae prm hasOPK kind false
      none false false none uk tk (pure v)) tk) (initE uk, PQState.init t)
      (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po =ᵈ
      run2 (conjI (HE o ae prm hasOPK kind false none false false none uk tk (ssDist enc))
        (HE o ae prm hasOPK kind false none false false none uk tk (pure v)) tk)
        (initE uk, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po :=
    run2_conjI (prm := prm)
      (HE o ae prm hasOPK kind false none false false none uk tk (ssDist enc))
      (HE o ae prm hasOPK kind false none false false none uk tk (pure v)) tk
      (fun x => keyOf x.1) ch po (initE uk, PQState.init t)
  rw [← EvalDistEq.prEvent_eq hX', prEvent_map]
  exact pe_iff _ _ _ fun r => hE v r

theorem defer_key (uk : AliceLT t Msg) (tk : BobLT t) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (c : Bool) :
    Pr{let k ← ($ᵗ κ)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (pure (enc k))) uk tk) uk tk
         ch po}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind false (edS (pure (enc k))) uk tk)) kind tk r c = true] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk) uk tk
            ch po}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk)) kind tk r c = true] :=
  defer_key_gen o ae prm hasOPK kind enc uk tk ch po
    (fun v r => TFired r.sPo.2 ∧
      F6 (tgP (HM o ae prm hasOPK kind false (edS (pure v)) uk tk)) kind tk r c = true)
    (fun r => TFired r.sPo.2 ∧
      F6 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk)) kind tk r c = true)
    fun v r => by
      rw [F6_keeps keeps_id (tgP (prm := prm) (HM o ae prm hasOPK kind false (edS (pure v)) uk tk))
        (tgP (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk))
        (fun _ _ => Iff.rfl) kind tk tk rfl rfl id r c]
      rfl

theorem defer_key₅ (uk : AliceLT t Msg) (tk : BobLT t) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let k ← ($ᵗ κ)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (pure (enc k))) uk tk) uk tk
         ch po}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind false (edS (pure (enc k))) uk tk)) kind tk
            r.sCh.1 = true] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk) uk tk
            ch po}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk)) kind tk r.sCh.1 = true] :=
  defer_key_gen o ae prm hasOPK kind enc uk tk ch po
    (fun v r => TFired r.sPo.2 ∧
      F5 (tgP (HM o ae prm hasOPK kind false (edS (pure v)) uk tk)) kind tk r.sCh.1 = true)
    (fun r => TFired r.sPo.2 ∧
      F5 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk)) kind tk r.sCh.1 = true)
    fun v r => by
      rw [show (Run2.map (Prod.map (envMap (H₂ := HM o ae prm hasOPK kind false (edS (ssDist enc))
        uk tk) id id) id) r).sCh.1 = envMap id id r.sCh.1 from rfl,
        F5_keeps keeps_id (tgP (prm := prm) (HM o ae prm hasOPK kind false (edS (pure v)) uk tk))
        (tgP (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) uk tk))
        (fun _ _ => Iff.rfl) kind tk tk rfl rfl r.sCh.1]
      rfl

/-- **`GenPRF` for `prfRed₆`, real world**: the slot-free world whose effective secret is drawn
at the target step. -/
theorem prfExp₆_real (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) true}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2)) kind s.2 r c =
            true] := by
  rw [prfExp₆_k o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A β hβ true]
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun s => ?_
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun c => ?_
  exact defer_key o ae prm hasOPK kind enc s.1 s.2 (A.challenge s.1 none) A.post c

/-- **`GenPRF` for `prfRed₆`, ideal world**: the slot-free world with ideal keys. -/
theorem prfExp₆_ideal (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) false}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1
           s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r c =
            true] := by
  rw [prfExp₆_k o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A β hβ false]
  exact pe_const' _ _ _ fun k => rfl

/-- The score of `prfRed₅` on a run of the challenge stage of the composed handler. -/
def scoreP₅ (prm : UParams t) (kind : PrekeyKind)
    (H : Hooks t Msg C Unit (GIn t × Bool) (StateT (RedState t) (OracleComp (GPRFSpec t))))
    (tk : BobLT t) {St : Type}
    (z : St × ((AKE.UAKE.Env (uakeSim prm H) × RedState t) × List (GIn t × Keys t))) : Bool :=
  z.2.1.2.dhA.isSome && F5 (tagPartnering prm H) kind tk z.2.1.1

/-- The run of `prfRed₅` with the slot `i` and the slot pair `(pk, sk)` under the game `Jg`. -/
def prfRun₅ (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (pk : t.PK) (sk : t.SK) (i : ℕ) : ProbComp Bool := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  let lr ← lrRed o kind pk sk ikB
  let z ← (simulateQ (compI (prm := prm) Jg (prfHooks o ae prm msg hasOPK kind pk sk i
      ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩)
      (A.challenge ⟨ikA, ikB.1, msg⟩ none)).run ((initE ⟨ikA, ikB.1, msg⟩, RedState.initFor
          kind), [])
  pure (scoreP₅ prm kind (prfHooks o ae prm msg hasOPK kind pk sk i ⟨ikA, ikB.1, msg⟩
    ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩ z)

theorem prfRed₅_run (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget)
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp)) :
    Prod.fst <$> (simulateQ (AEAD.withUnif Jg) (prfRed₅ o ae prm msg hasOPK kind A β).run).run [] =
      (if mult kind β = 0 then pure false else do
        let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
        let p ← o.pqKeys
        prfRun₅ o ae prm msg hasOPK kind A Jg p.1 p.2 i) := by
  unfold prfRed₅
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List (GIn t × Keys t)),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GPRFSpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  by_cases hN : mult kind β = 0
  · simp [hN]
  simp only [hN, ↓reduceIte, simulateQ_bind, StateT.run_bind, hl, bind_map_left, map_bind]
  refine bind_congr fun i => bind_congr fun p => ?_
  simp only [prfRun₅]
  refine bind_congr fun ikA => bind_congr fun ikB => bind_congr fun spk =>
    bind_congr fun σspk => ?_
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  all_goals
    simp only [lrRed]
    refine bind_congr fun lr => ?_
    rw [SigBad.simChallenge_joint (H := prfHooks o ae prm msg hasOPK _ p.1 p.2 i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σspk, lr⟩) (hsetup := rfl)]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, hl, map_bind, bind_assoc,
      map_pure]
    try (refine bind_congr fun z => ?_; simp only [scoreP₅, F5, Bool.and_assoc])

/-- **The per-slot projection of `prfRed₅`.** -/
theorem prfProj₅ (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) (pk : t.PK) (sk : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let z ← (simulateQ (compI (prm := prm) (gprfImpl o good enc k real)
          (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk) ch).run
          ((initE uk, RedState.initFor kind), [])}[
        scoreP₅ prm kind (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk z = true] =
      Pr{let r ← runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
            (some (pk, sk)) uk tk) uk tk ch po
         let _c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) uk tk)) kind tk
          (Run2.map (π1 o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk (pk,
              sk)) r).sCh.1
          = true] := by
  have hlr' : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
    · rw [hlr1 hk] at hl; cases hl
    · obtain ⟨σ', hσ⟩ := hlr hk
      rw [hσ] at hl
      cases hl
      exact hpk
  have hgr : (true = true → true = true) := fun _ => rfl
  have hinv := fun q x hx z hz => hinv_step (kd := keysDist t) (o := o) (ae := ae) (prm := prm)
      (hasOPK := hasOPK)
    (kind := kind) (keysMode := !real) (ed := edP enc k real) (gs := some i) (gi := true)
    (rawTrue := false) (pin := some (pk, sk)) (uk := uk) (tk := tk) (gr := true) valid shape good
    cipher h huk hlr' (fun hk => hlr1 hk) hgr (fun p' hp' => by cases hp'; exact hpk)
    (edP_good good enc hEnc k real) q x hx z hz
  have hD := run2_dist (flatImpl (prm := prm) (hybP o ae prm hasOPK kind (!real) (edP enc k real) pk
      sk i uk tk) tk)
    (compI (prm := prm) (gprfImpl o good enc k real)
      (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
    (HInv o ae prm hasOPK kind (!real) (edP enc k real) (some i) true false (some (pk, sk)) uk tk
      true)
    (projPRF o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk) hinv
    (fun q x hx => projPRF_step o ae prm msg hasOPK kind good enc k real (!real) (edP enc k real) pk
      sk i uk tk valid shape cipher h huk hik hspk hpk (edP_none enc k real) rfl hlr q x hx)
    (fun x => (doneE x.1, x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2))
    (fun x => keyOf x.1) (fun x => keyOf x.1.1)
    (fun x hx => ⟨hx.done, rfl⟩)
    (fun x => by
      rcases x with ⟨⟨c, ⟨st, tr⟩, dn, ts⟩, s'⟩
      cases st <;> rfl) ch po (initE uk, PQState.init t) hinv_init
  have h0 : projPRF o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk
      (initE uk, PQState.init t) = ((initE uk, RedState.initFor kind), []) := by
    simp [projPRF, redP, aliceP, RedState.initFor, RedState.init, PQState.init, firstPub, initE,
      envMap, mapAE]
  rw [h0] at hD
  rw [← run2_ch _ _ (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po
    (fun z => scoreP₅ prm kind (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk z = true),
    pe_drop_coin, ← EvalDistEq.prEvent_eq hD, prEvent_map]
  unfold runH
  refine prEvent_congr_of_support _ _ _ fun r hr => ?_
  obtain ⟨hTG, -, -⟩ := h1_gate o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk valid
    shape good cipher h huk hlr' (fun hk => hlr1 hk) (edP_good good enc hEnc k real) hi ch
        po (pk, sk)
    hpk r hr
  obtain ⟨z, hz, k', w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind (!real) (edP enc k real) uk tk _ _ rfl w hw
  have hdA' : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
  rw [F5tg_π1]
  have hF := F5_keeps keeps_prf (tgP (prm := prm) (hybP o ae prm hasOPK kind (!real) (edP
      enc k real)
      pk sk i uk tk)) (tagPartnering prm (prfHooks o ae prm msg hasOPK kind pk sk i uk tk))
    (fun sa sb => partner_prf o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk sa sb)
    kind tk tk rfl rfl r.sCh.1
  show (scoreP₅ prm kind _ tk (r.st, ((envMap aP bP r.sCh.1,
    (redP kind pk i r.sCh.2).1), (redP kind pk i r.sCh.2).2))) = true ↔ _
  unfold scoreP₅
  simp only
  rw [hF]
  show (r.sCh.2.dhA.isSome && _) = true ↔ _
  rw [← hdA']
  by_cases hT : r.sPo.2.dhA.isSome = true
  · simp only [hT, Bool.true_and]
    exact ⟨fun hs => ⟨hTG.1 hT, hs⟩, fun hs => hs.2⟩
  · have hT' : r.sPo.2.dhA.isSome = false := Bool.eq_false_iff.2 hT
    simp only [hT', Bool.false_and, Bool.false_eq_true, false_iff, not_and]
    exact fun hg => absurd hg.1 hT

/-- **One run of `prfRed₅` with a fixed key, slot and slot pair** has the distribution of the gated
score of the per-slot world with that key and pair, after the setup draws. -/
theorem prfPre₅ (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) (p : PQ t) (hp : p ∈ support o.pqKeys) :
    Pr{let b ← prfRun₅ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i}[
        b = true] =
      Pr{let ikA ← o.ecKeys
         let ikB ← o.ecKeys
         let spk ← o.ecKeys
         let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
         let lr ← lrRed o kind p.1 p.2 ikB
         let r ← runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
           (some p) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
           (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
         let _c ← ($ᵗ Bool)}[GFired kind i r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) ⟨ikA, ikB.1, msg⟩
          ⟨ikB, spk, σspk, lr⟩)) kind ⟨ikB, spk, σspk, lr⟩
          (Run2.map (π1 o ae prm hasOPK kind (!real) (edP enc k real) i false ⟨ikA, ikB.1, msg⟩
            ⟨ikB, spk, σspk, lr⟩ p) r).sCh.1 = true] := by
  unfold prfRun₅
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun ikA hikA => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun ikB hikB => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun spk hspk => ?_
  refine pe_congr _ _ _ fun σspk => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun lr hlr => ?_
  obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind p.1 p.2 ikB lr hlr
  have := prfProj₅ o ae prm msg hasOPK kind good enc valid shape cipher h hEnc k real i hi
      p.1 p.2 hp
    ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ (h.ecValid ikA hikA) (h.ecValid ikB hikB)
    (h.ecValid spk hspk) (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
  simp only [map_pure, bind_pure_comp]
  exact this

/-- **The per-slot identity of `prfRed₅`** for a fixed key. -/
theorem prfSlot₅ (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) :
    Pr{let p ← o.pqKeys
       let b ← prfRun₅ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2
           i}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  rw [← slot_assemble o ae prm msg hasOPK kind valid shape good cipher h (!real) (edP enc k real)
    (edP_good good enc hEnc k real) false A i
    (fun uk tk r _ => F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) uk tk)) kind tk
      r.sCh.1 = true)]
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  exact prfPre₅ o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A k real i hi p hp

/-- **`GenPRF` for `prfRed₅`, averaged over the guessed opening.** -/
theorem prfExp₅_avg (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (real : Bool) (hN : mult kind β ≠ 0) :
    Pr{let b ← GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) real}[b = true] =
      ((mult kind β : ℝ≥0∞))⁻¹ * ∑ i ∈ Finset.range (mult kind β),
        Pr{let k ← ($ᵗ κ); let p ← o.pqKeys
           let b ← prfRun₅ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i}[
          b = true] := by
  have h1 : GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) real = (do
      let k ← ($ᵗ κ)
      let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
      let p ← o.pqKeys
      prfRun₅ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i) := by
    unfold GenPRFExp
    refine bind_congr fun k => ?_
    have := prfRed₅_run o ae prm msg hasOPK kind A β (gprfImpl o good enc k real)
    rw [if_neg hN] at this
    rw [← this]
    rfl
  rw [h1]
  simp only [map_bind]
  rw [prEvent_bind_bind_swap]
  have := prEvent_uniformSlot_eq_avg (mult kind β) (Nat.pos_of_ne_zero hN)
    (fun i => do
      let k ← ($ᵗ κ)
      let p ← o.pqKeys
      prfRun₅ o ae prm msg hasOPK kind A (gprfImpl o good enc k real) p.1 p.2 i)
    (fun b => b = true)
  simp only [map_bind] at this
  rw [← this]

/-- **`GenPRF` for `prfRed₅`, with the key drawn first**: `N` times the probability that the
reduction wins in the world `real` is the probability of the score on a successful target attempt
in the slot-free world with that key. -/
theorem prfExp₅_k (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (real : Bool) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) real}[b = true] =
      Pr{let k ← ($ᵗ κ)
         let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  have hg : ∀ k : κ, ∑ i ∈ Finset.range (mult kind β),
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2
            r.sCh.1 = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
    intro k
    have := gate_full o ae prm msg hasOPK kind valid shape good cipher h (!real) (edP enc k real)
      (edP_good good enc hEnc k real) A β hβ
      (fun uk tk r _ => F5 (tgP (HM o ae prm hasOPK kind (!real) (edP enc k real) uk tk)) kind tk
        r.sCh.1 = true)
    beta_reduce at this
    exact this
  rw [← pe_bind_sum _ _ _ _ fun k _ => hg k]
  by_cases hN : mult kind β = 0
  · rw [hN]; simp
  rw [prfExp₅_avg o ae prm msg hasOPK kind good enc A β real hN, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _), one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine pe_congr _ _ _ fun k => ?_
  exact prfSlot₅ o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A k real i fun hk => by
    rw [Finset.mem_range] at hi
    subst hk
    simpa [mult] using hi
/-- **`GenPRF` for `prfRed₅`, real world**: the slot-free world whose effective secret is drawn
at the target step. -/
theorem prfExp₅_real (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) true}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1
             s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  rw [prfExp₅_k o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A β hβ true]
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun s => ?_
  rw [prEvent_bind_bind_swap]
  refine pe_congr _ _ _ fun c => ?_
  exact defer_key₅ o ae prm hasOPK kind enc s.1 s.2 (A.challenge s.1 none) A.post

/-- **`GenPRF` for `prfRed₅`, ideal world**: the slot-free world with ideal keys. -/
theorem prfExp₅_ideal (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) false}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1
           s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  rw [prfExp₅_k o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A β hβ false]
  exact pe_const' _ _ _ fun k => rfl

end PRFRun

end

end PQ.Scores

end Protocols.Models.PQXDHGen.UAKE
