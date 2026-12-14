/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.UAKE.Proofs.PQ.Terminal

/-!
# The forgery and indistinguishability bounds of the post-quantum notion

* `forgeGood_le_pq_aux`: the forgery bound. The real experiment is the slot-free world with the
  real secret (`forge_real`); `ccaRed₅` moves it to the world with an independent effective secret,
  where a forgery on the key material is a forgery on the tag (`forge_switch`); `prfRed₅` moves it
  to the world with ideal keys, where the forgery is an INT-CTXT win of `aeRed₅`.
* `indistGood_le_pq_aux`: the indistinguishability bound. The centred score of the real
  experiment is read in the slot-free world (`indist_real`); `ccaRed₆` moves it to the world with
  an independent effective secret, where the partner switch costs `HIT` (`switch_le`), bounded by
  `prfHitRed` (`hit_real`, `hit_ideal`); `prfRed₆` moves it to the world with ideal keys, where the
  symbolic-root terminal (`indist_terminal`) charges the INT-CTXT win of `aeRed₆`.
* `uakeInitiator_secure_pq_aux`: the sum of the bounds of the hops.

Two facts about the projections of the shared world with an independent effective secret are
stated generally: on the target path the CCA image stores Alice's encapsulation with the
effective secret and the PRF image with the secret of her draw (`aC_target`, `aP_target`), and
`HIT` reads the effective secret (`hit_eff`). A fired gate excludes `SBad` and inside `SBad` no
gate fires (`gfired_not_sbad`, `sbad_not_gfired`); without a fired gate `prfHitRed` outputs `false`
before it reads its hits (`finH_no_gate`). For a fixed placeholder `d`, the run of `ccaRed` with
Bob's last-resort pair `(pk, d)` is the run of the per-slot world with the game pair, mapped by
`projCCA`, which writes `d` into the selected private halves (`ccaRun_fixed`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Indist

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot PQ.Scores
  PQ.Forge PQ.Hit

noncomputable section

section Assembly

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- In the world with an independent effective secret, the masked forgery on the key material
implies the masked forgery on the tag. -/
theorem forge_switch (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let s ← uakeSetup o msg kind
       let _c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc false) s.1 s.2) s.1 s.2
         (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
      F5 (kmP (HM o ae prm hasOPK kind false (edC enc false) s.1 s.2)) kind s.2 r.sCh.1 = true] ≤
      Pr{let s ← uakeSetup o msg kind
         let _c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2) s.1
           s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2)) kind s.2 r.sCh.1 =
          true] := by
  have he : edC enc false = edS (t := t) (ssDist enc) := edOf_ssIdeal enc
  rw [he]
  refine prEvent_bind_mono_of_support _ _ _ fun s hs => ?_
  obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
  refine prEvent_bind_mono_of_support _ _ _ fun c _ => ?_
  refine prEvent_mono_of_support _ _ _ fun r hr ⟨hT, hF⟩ => ⟨hT, ?_⟩
  refine forge_partner o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2 valid shape good cipher
    h (h.ecValid _ hik) hlr hlr1 ?_ _ _ r hr hF
  intro ss _ e he'
  rw [← edOf_ssIdeal enc] at he'
  exact edC_good enc good hEnc false ss (by assumption) e he'

/-- **The forgery bound of the post-quantum notion** (the statement of `forgeGood_le_pq`). -/
theorem forgeGood_le_pq_aux (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    forgeGoodProb o ae prm msg hasOPK kind .pq A ≤
      (mult kind β : ℝ) * (genCCAAdvantage o enc (ccaRed₅ o ae prm msg hasOPK kind A β) +
          genPRFAdvantage o good enc (prfRed₅ o ae prm msg hasOPK kind A β)) +
        AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .pq A) := by
  have h1 := forge_real o ae prm msg hasOPK kind enc valid shape good cipher h A
  have h2 := ccaExp₅_eq o ae prm msg hasOPK kind enc valid shape good cipher h hEncGood A β hβ true
  have h3 := ccaExp₅_eq o ae prm msg hasOPK kind enc valid shape good cipher h hEncGood A β hβ false
  have h4 := forge_switch o ae prm msg hasOPK kind enc valid shape good cipher h hEncGood A
  have h6 := prfExp₅_real o ae prm msg hasOPK kind good enc valid shape cipher h hEncGood A β hβ
  have h7 := prfExp₅_ideal o ae prm msg hasOPK kind good enc valid shape cipher h hEncGood A β hβ
  have h8 := PQ.Terminal.forge_terminal o ae prm msg hasOPK kind enc valid shape good cipher h A
  have hF : Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenINDCCAExp o enc (ccaRed₅ o ae prm msg hasOPK kind A β) true}[b = true] :=
    h1.trans h2.symm
  have hA := (h3.trans_le h4).trans_eq h6.symm
  have hB := h7.trans_le h8
  unfold forgeGoodProb genCCAAdvantage genPRFAdvantage AEAD.INT_CTXT_D_Advantage
  rw [hF]
  set c1 := Pr{let b ← GenINDCCAExp o enc (ccaRed₅ o ae prm msg hasOPK kind A β) true}[b = true]
  set c2 := Pr{let b ← GenINDCCAExp o enc (ccaRed₅ o ae prm msg hasOPK kind A β) false}[b = true]
  set p1 := Pr{let b ← GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) true}[b = true]
  set p2 := Pr{let b ← GenPRFExp o good enc (prfRed₅ o ae prm msg hasOPK kind A β) false}[b = true]
  set E := Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₅ o ae prm msg hasOPK kind .pq A)}[b = true]
  have hN : (mult kind β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have rA := ENNReal.toReal_mono (ENNReal.mul_ne_top hN (prEvent_ne_top _)) hA
  have rB := ENNReal.toReal_mono (prEvent_ne_top _) hB
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at rA rB ⊢
  have hN0 : (0 : ℝ) ≤ mult kind β := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (c1.toReal - c2.toReal)) hN0
  have a2 := mul_le_mul_of_nonneg_left (le_abs_self (p1.toReal - p2.toReal)) hN0
  nlinarith [a1, a2, rA, rB]

end Assembly

section IndistAsm

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- **The indistinguishability bound of the post-quantum notion** (the statement of
`indistGood_le_pq`). -/
theorem indistGood_le_pq_aux [Fintype t.Key] (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    indistGoodAdvantage o ae prm msg hasOPK kind .pq A ≤
      (mult kind β : ℝ) * (genCCAAdvantage o enc (ccaRed₆ o ae prm msg hasOPK kind A β) +
          genPRFAdvantage o good enc (prfRed₆ o ae prm msg hasOPK kind A β) +
          genPRFAdvantage o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) +
          (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3) +
        AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .pq A) := by
  have e1 := PQ.Hit.indist_real (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (enc := enc) valid shape good cipher h A
  have e2 := ccaExp₆_eq o ae prm msg hasOPK kind enc valid shape good cipher h hEncGood A β hβ true
  have e3 := ccaExp₆_eq o ae prm msg hasOPK kind enc valid shape good cipher h hEncGood A β hβ false
  have e4 := tmass_setup (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (valid := valid) (shape := shape) (good := good) (cipher := cipher) h A false
    false (edC enc true) (edC enc false) (hed_real enc good)
    (fun ss hss e he => edC_good enc good hEncGood false ss hss e he)
  have he : edC enc false = edS (t := t) (ssDist enc) := edOf_ssIdeal enc
  rw [he] at e3 e4
  have s1 := PQ.Hit.switch_le (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (enc := enc) (valid := valid) (shape := shape) (good := good) (cipher := cipher)
    h hEncGood A true
  have s2 := PQ.Hit.switch_le (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (enc := enc) (valid := valid) (shape := shape) (good := good) (cipher := cipher)
    h hEncGood A false
  simp only [ite_true, Bool.false_eq_true, ite_false] at s1 s2
  have hr := PQ.Hit.hit_real (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (good := good) (enc := enc) valid shape cipher h hEncGood A β hβ freshIn
    hFreshIn
  have hi := PQ.Hit.hit_ideal (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (good := good) (enc := enc) valid shape cipher h hEncGood A β hβ freshIn
    hFreshIn
  have e5 := prfExp₆_real o ae prm msg hasOPK kind good enc valid shape cipher h hEncGood A β hβ
  have e6 := prfExp₆_ideal o ae prm msg hasOPK kind good enc valid shape cipher h hEncGood A β hβ
  have e7 := tmass_setup (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
    (kind := kind) (valid := valid) (shape := shape) (good := good) (cipher := cipher) h A false
    true (edS (ssDist enc)) (edOf enc .keysIdeal) (hed_ss enc good hEncGood) (hed_keys enc good)
  obtain ⟨t1, t2⟩ := PQ.Terminal.indist_terminal o ae prm msg hasOPK kind enc valid shape good
    cipher h A
  unfold indistGoodAdvantage genCCAAdvantage genPRFAdvantage AEAD.INT_CTXT_D_Advantage
  rw [e1]
  have hN : (mult kind β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have tr := fun {a b : ℝ≥0∞} (hb : b ≠ ⊤) (hab : a ≤ b) => ENNReal.toReal_mono hb hab
  have r1 := congrArg ENNReal.toReal e2
  have r2 := congrArg ENNReal.toReal e3
  have r3 := congrArg ENNReal.toReal e4
  have r4 := tr (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) s1
  have r5 := tr (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) s2
  have r6 := tr (ENNReal.mul_ne_top hN (prEvent_ne_top _)) hr
  have r7 := congrArg ENNReal.toReal e5
  have r8 := congrArg ENNReal.toReal e6
  have r9 := congrArg ENNReal.toReal e7
  have r10 := tr (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩) t1
  have r11 := tr (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (prEvent_ne_top _),
      prEvent_ne_top _⟩) t2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add (prEvent_ne_top _)
      (prEvent_ne_top _),
    ENNReal.toReal_ofNat] at r1 r2 r4 r5 r6 r7 r8 r10
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (prEvent_ne_top _)) (prEvent_ne_top _),
      ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at r11
  have hN0 : (0 : ℝ) ≤ mult kind β := Nat.cast_nonneg _
  set N : ℝ := (mult kind β : ℝ)
  set c1 := (Pr{let b ← GenINDCCAExp o enc (ccaRed₆ o ae prm msg hasOPK kind A β) true}[
    b = true]).toReal
  set c2 := (Pr{let b ← GenINDCCAExp o enc (ccaRed₆ o ae prm msg hasOPK kind A β) false}[
    b = true]).toReal
  set p1 := (Pr{let b ← GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) true}[
    b = true]).toReal
  set p2 := (Pr{let b ← GenPRFExp o good enc (prfRed₆ o ae prm msg hasOPK kind A β) false}[
    b = true]).toReal
  set HR := prfHitRed o ae prm msg hasOPK kind freshIn A β
  set h1 := (Pr{let b ← GenPRFExp o good enc HR true}[b = true]).toReal
  set h2 := (Pr{let b ← GenPRFExp o good enc HR false}[b = true]).toReal
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (c1 - c2)) hN0
  have a1' := mul_le_mul_of_nonneg_left (neg_abs_le (c1 - c2)) hN0
  have a2 := mul_le_mul_of_nonneg_left (le_abs_self (p1 - p2)) hN0
  have a2' := mul_le_mul_of_nonneg_left (neg_abs_le (p1 - p2)) hN0
  have a3 := mul_le_mul_of_nonneg_left (le_abs_self (h1 - h2)) hN0
  have a4 := mul_le_mul_of_nonneg_left hi hN0
  have hE : 0 ≤ (Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₆ o ae prm msg hasOPK kind .pq A)}[
    b = true]).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

end IndistAsm

section Traces

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- A target attempt on the key first published by the opening `i` is not in `SBad kind i`: the
gated identities read only runs outside `SBad`. -/
theorem gfired_not_sbad (i : ℕ) (st : PQState t) (h : GFired kind i st) : ¬SBad kind i st :=
  fun hs => hs.2 h

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- Inside `SBad kind i` the gate of the opening `i` has not fired, so every score gated on it is
`0` there, whatever the per-slot world and the slot-free world do. -/
theorem sbad_not_gfired (i : ℕ) (st : PQState t) (h : SBad kind i st) : ¬GFired kind i st := h.2

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- Without a fired gate, the final step of `prfHitRed` outputs `false` before it reads its
hits. -/
theorem finH_no_gate (freshIn : List (GIn t) → GIn t)
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (st : RedState t) (g : List (GIn t × Keys t)) (hd : st.dhA = none) :
    finH o freshIn Jg st g = pure false := by
  simp [finH, hd]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- On the target path, the CCA projection stores Alice's encapsulation with the effective secret,
the last component of her key material. -/
theorem aC_target (uk : AliceLT t Msg) (av : AView t) (ss e : t.Bytes) (ct : t.CT) (d : GIn t) :
    aC (AliceState.sent uk av (.ok (ss, ct)) (mkKM d e, (d, true))) =
      AliceState.sent uk av (.ok (e, ct)) (mkKM d e) := rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- On the target path, the PRF projection keeps Alice's stored encapsulation, with the secret of
her draw, and her Diffie-Hellman tag. -/
theorem aP_target (uk : AliceLT t Msg) (av : AView t) (ss e : t.Bytes) (ct : t.CT) (d : GIn t) :
    aP (AliceState.sent uk av (.ok (ss, ct)) (mkKM d e, (d, true))) =
      AliceState.sent uk av (.ok (ss, ct)) (d, true) := rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
/-- `HIT` reads the effective secret: with Alice's record and both secrets of her target attempt,
it holds exactly when an off-tag decapsulation under her Kyber key returned the effective
secret. -/
theorem hit_eff (st : PQState t) (rec : AliceRec t) (g : TgtSec t) (hrec : st.log.alice = some rec)
    (hg : st.tgt = some g) : HIT st ↔ (rec.pk, g.eff) ∈ st.keyed := by
  simp [HIT, hrec, hg]

/-- **A fixed placeholder is a scrub of the per-slot run.** For a game pair `(pk, sk)` and every
placeholder `d`, the run of `ccaRed` with Bob's last-resort pair `(pk, d)` under the `GenINDCCA`
game is the run of the per-slot CCA world with the game pair, mapped by `projCCA`, which writes
`d` into the selected private halves. -/
theorem ccaRun_fixed (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (real : Bool) (i : ℕ) (pk : t.PK) (sk d : t.SK) (hpk : (pk, sk) ∈ support o.pqKeys)
    (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Run2.map (projCCA o ae prm msg hasOPK kind (edC enc real) pk sk d i uk tk) <$>
        run2 (flatImpl (prm := prm) (hybC o ae prm hasOPK kind (edC enc real) pk sk i uk tk) tk)
          (initE uk, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po =ᵈ
      run2 (compI (prm := prm) (gccaImpl o enc pk sk real)
          (ccaHooks o ae prm msg hasOPK kind pk d i uk (scrubLr d tk)) (scrubLr d tk))
        ((initE uk, RedState.initFor kind), ⟨none, false⟩)
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po := by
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
  exact hD

end Traces

section Final

/-- **UAKE security, post-quantum bound** (the statement of `uakeInitiator_secure_pq`): the sum of
the bounds of the hops. -/
theorem uakeInitiator_secure_pq_aux {t : Types} {Msg C : Type}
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
  have h1 := Erasure.partneredAdvantage_le_bad_add_good_aux o ae prm msg hasOPK kind .pq A
  have h2 := Union.badProb_pq_le_aux o ae prm msg hasOPK kind A
  have h3 := SigBad.sigBadProb_le_aux o ae prm msg hasOPK kind valid h.ecValid h.signReturns
    h.encodeSeparated .pq A
  have h4 := Coll.collProb_le_aux o ae prm msg hasOPK kind εpk h.pkUnpredictable A β hβ
  have h5 := DecapsErr.decapsErrProb_le_aux o ae prm msg hasOPK kind valid shape good cipher
    h.toModelReqs δ h.kemDeltaCorrect h.deltaNeTop A β hβ
  have h6 := Split.goodAdvantage_le_forge_add_indist_aux o ae prm msg hasOPK kind .pq A
  have h7 := forgeGood_le_pq_aux o ae prm msg hasOPK kind valid shape good cipher h.toModelReqs κ
    enc h.encGood A β hβ
  have h8 := indistGood_le_pq_aux o ae prm msg hasOPK kind valid shape good cipher h.toModelReqs κ
    enc h.encGood A β hβ freshIn h.freshInGood
  linarith

end Final

end

end PQ.Indist

end Protocols.Models.PQXDHGen.UAKE
