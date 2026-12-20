/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Terminal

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

Two traces are stated generally. In the first, Alice accepts off the gate and the opening `i` then
publishes her key. A session of Bob on her key and ciphertext is stepped by the per-slot CCA world
with its raw decapsulation and by the slot-free world with ghost handles with her recorded secret.
The gate stays closed and `SBad` is kept, the per-slot PRF world takes the step of the slot-free
world, and the two `keyed` lists differ exactly when the raw secret is not the recorded one
(`late_pub`, `late_split`). In the second, the run stops before the opening `i`. The gated
observations of the PRF reduction (`obsRed`) and of the per-slot world (`obsHyb`) are absent,
although the eager hits of the reduction depend on its slot key (`unopened_state`,
`unopened_two`). On runs in which the gate never fires, both observations have the distribution of
`pure none`, and the final step of `prfHitRed` outputs `false` (`unopened_run`, `unopened_opens`);
with no gate for any outcome of its setup draws, its run outputs `false` (`unopened_hit`).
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

section LateTrace

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- Inside `SBad kind i`, once the opening `i` first published the key of Alice's record, her
target attempt has not fired, so no session of Bob is on the target path. -/
theorem late_tagOf (i : ℕ) (st : PQState t) (p : BParams t) (hb : SBad kind i st)
    (hslot : slotOf kind st = some i) : st.dhA = none ∧ tagOf st p = none := by
  have hd : st.dhA = none := by
    rcases hd : st.dhA with _ | dA
    · rfl
    · exact absurd ⟨by simp [TFired, hd], hslot⟩ hb.2
  exact ⟨hd, by simp [tagOf, hd]⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
/-- Bob's step off the target path, with Alice's record present, changes only `keyed`: it gains
the session's Kyber key with the secret when the decapsulation result succeeds. -/
theorem offPath_after (p : BParams t) (ss? : Ans t t.Bytes) (st : PQState t) (z)
    (hz : z ∈ support ((offPath o p ss? false).run st)) :
    z.2 = { st with keyed := st.keyed ++ (ss?.toOption.map fun v => (p.kyber.1, v)).toList } := by
  unfold offPath at hz
  rcases ss? with e | v
  · rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩
    · simp only [hb, StateT.run_pure, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [toOpt_err, Option.map_none, Option.toList_none, List.append_nil]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      simp only [toOpt_err, Option.map_none, Option.toList_none, List.append_nil]
  · rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
    · simp only [hb, bind_pure_comp, StateT.run_map, StateT.run_modify, map_pure,
        MonadAttach.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, StateT.run_map,
        StateT.run_modify, map_pure, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl

omit [DecidableEq Msg] [DecidableEq C] in
/-- **The selected CCA session after a late publication.** Off the target path, with Alice's
record present, the per-slot CCA world steps a session with handle `true` with its raw
decapsulation: the challenge is not used. -/
theorem late_cca (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ)
    (pr : PQ t) (uk : AliceLT t Msg) (tk : BobLT t) (st : PQState t) (rec : AliceRec t)
    (hrec : st.log.alice = some rec) (tk' : BobLT t) (sess : BobSession t) (w : Wire t)
    (p : BParams t) (hp : bobPrefix o prm tk' sess w = .ok (some p)) (htg : tagOf st p = none) :
    ((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk' sess true w).run st =
      (offPath o p (o.decaps sess.pq.2 p.ct) false).run st := by
  have hk := Erasure.bobPrefix_kyber o prm tk' sess w p hp
  simp only [pqCore, hp, StateT.run_bind, StateT.run_get, pure_bind, htg, hrec, hk,
    Option.isNone_some, decide_true, Bool.and_self, ↓reduceIte]

omit [DecidableEq Msg] [DecidableEq C] in
/-- **The ghost session after a late publication.** Off the target path, a session of the
slot-free world with ghost handles on Alice's Kyber key and ciphertext is stepped with Alice's
recorded secret, whatever its handle. -/
theorem late_ghost (mode : PQMode) (i : ℕ) (uk : AliceLT t Msg) (tk : BobLT t) (st : PQState t)
    (rec : AliceRec t) (hrec : st.log.alice = some rec) (tk' : BobLT t) (sess : BobSession t)
    (h : Bool) (w : Wire t) (p : BParams t) (hp : bobPrefix o prm tk' sess w = .ok (some p))
    (htg : tagOf st p = none) (hpk : sess.pq.1 = rec.pk) (hct : p.ct = rec.ct) :
    ((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess h w).run st =
      (offPath o p (.ok rec.ss) false).run st := by
  have hk := Erasure.bobPrefix_kyber o prm tk' sess w p hp
  simp only [pqCore, hp, StateT.run_bind, StateT.run_get, pure_bind, htg, hrec,
    Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, loggedOps, substDecaps,
    hpk, hct, and_self]

omit [DecidableEq Msg] [DecidableEq C] in
/-- **The PRF session after a late publication.** Off the target path, a session of the per-slot
PRF world on Alice's Kyber key and ciphertext is stepped with Alice's recorded secret, whatever
its handle. -/
theorem late_prf (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ)
    (pr : PQ t) (uk : AliceLT t Msg) (tk : BobLT t) (st : PQState t) (rec : AliceRec t)
    (hrec : st.log.alice = some rec) (tk' : BobLT t) (sess : BobSession t) (h : Bool) (w : Wire t)
    (p : BParams t) (hp : bobPrefix o prm tk' sess w = .ok (some p)) (htg : tagOf st p = none)
    (hpk : sess.pq.1 = rec.pk) (hct : p.ct = rec.ct) :
    ((pqHooksAt o ae prm hasOPK kind .prf keysMode ed i pr uk tk).bobKeys tk' sess h w).run st =
      (offPath o p (.ok rec.ss) false).run st := by
  have hk := Erasure.bobPrefix_kyber o prm tk' sess w p hp
  simp only [pqCore, hp, StateT.run_bind, StateT.run_get, pure_bind, htg, hrec,
    Option.isNone_some, reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, loggedOps, substDecaps, hpk, hct, and_self]

omit [DecidableEq Msg] [DecidableEq C] in
/-- A step of Bob keeps `SBad kind i` and the closed gate, in every hybrid world. -/
theorem bob_sbad {keysMode : Bool} {ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes}
    {gs : Option ℕ} {gi rawTrue : Bool} {pin : Option (PQ t)} {uk : AliceLT t Msg}
    {tk : BobLT t} (i : ℕ) (st : PQState t) (hb : SBad kind i st) (tk' : BobLT t)
    (sess : BobSession t) (h : Bool) (w : Wire t) (z)
    (hz : z ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk
      tk).bobKeys tk' sess h w).run st)) :
    SBad kind i z.2 ∧ ¬GFired kind i z.2 := by
  classical
  obtain ⟨h1, h2, -, h4, -, -⟩ := bobKeys_frame (o := o) (ae := ae) (prm := prm)
    (hasOPK := hasOPK) (kind := kind) (keysMode := keysMode) (ed := ed) (gs := gs) (gi := gi)
    (rawTrue := rawTrue) (pin := pin) (uk := uk) (tk := tk) tk' sess h w st z hz
  have hs : SBad kind i z.2 := by
    refine ⟨by rw [h1]; exact hb.1, fun hg => hb.2 ⟨?_, ?_⟩⟩
    · have := hg.1; simp only [TFired] at this ⊢; rwa [h2] at this
    · have := hg.2; cases kind <;> simpa [slotOf, h1, h4] using this
  exact ⟨hs, hs.2⟩

omit [DecidableEq Msg] [DecidableEq C] in
/-- **A late publication inside `SBad`.** Alice accepted off the gate with the record `rec` on the
key `X`, so `SBad kind i` holds, and the opening `i` then first published `X`. A session holding
`(X, skG)` receives a message whose prefix carries Alice's ciphertext. In both worlds the gate
stays closed and `SBad kind i` is kept. The per-slot CCA world steps the session with handle
`true` on the raw decapsulation `o.decaps skG rec.ct`, the slot-free world with ghost handles
steps it on Alice's recorded secret `rec.ss`, and the per-slot PRF world takes the step of the
slot-free world. -/
theorem late_pub (keysMode keysMode' : Bool)
    (ed ed' : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (mode : PQMode) (i : ℕ)
    (pr pr' : PQ t) (uk : AliceLT t Msg) (tk : BobLT t) (st : PQState t) (rec : AliceRec t)
    (hrec : st.log.alice = some rec) (hb : SBad kind i st) (hslot : slotOf kind st = some i)
    (tk' : BobLT t) (sess : BobSession t) (w : Wire t) (p : BParams t)
    (hp : bobPrefix o prm tk' sess w = .ok (some p)) (X : t.PK) (skG : t.SK)
    (hs : sess.pq = (X, skG)) (hX : rec.pk = X) (hct : p.ct = rec.ct) :
    ¬GFired kind i st ∧
    (∀ z ∈ support (((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk'
      sess true w).run st), SBad kind i z.2 ∧ ¬GFired kind i z.2) ∧
    (∀ z ∈ support (((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess true
      w).run st), SBad kind i z.2 ∧ ¬GFired kind i z.2) ∧
    ((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk' sess true w).run st =
      (offPath o p (o.decaps skG rec.ct) false).run st ∧
    ((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess true w).run st =
      (offPath o p (.ok rec.ss) false).run st ∧
    ((pqHooksAt o ae prm hasOPK kind .prf keysMode' ed' i pr' uk tk).bobKeys tk' sess true
      w).run st =
      ((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess true w).run st := by
  have htg := (late_tagOf kind i st p hb hslot).2
  have hpk : sess.pq.1 = rec.pk := by rw [hs, hX]
  have hg := late_ghost o ae prm hasOPK kind enc mode i uk tk st rec hrec tk' sess true w p hp
    htg hpk hct
  refine ⟨hb.2, fun z hz => bob_sbad o ae prm hasOPK kind i st hb tk' sess true w z hz,
    fun z hz => bob_sbad o ae prm hasOPK kind i st hb tk' sess true w z hz, ?_, hg, ?_⟩
  · rw [late_cca o ae prm hasOPK kind keysMode ed i pr uk tk st rec hrec tk' sess w p hp htg, hs,
      hct]
  · rw [hg, late_prf o ae prm hasOPK kind keysMode' ed' i pr' uk tk st rec hrec tk' sess true w p
      hp htg hpk hct]

omit [DecidableEq Msg] [DecidableEq C] in
/-- **The raw and the recorded secret after a late publication.** In the setting of `late_pub`,
the per-slot CCA world keeps `keyed` on a failed raw decapsulation and appends `(X, v)` on a
raw secret `v`, while the slot-free world with ghost handles appends `(X, rec.ss)`. The two
steps are equal when the raw secret is Alice's recorded secret, and otherwise their `keyed`
lists differ on every outcome. -/
theorem late_split (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (mode : PQMode) (i : ℕ) (pr : PQ t) (uk : AliceLT t Msg) (tk : BobLT t) (st : PQState t)
    (rec : AliceRec t) (hrec : st.log.alice = some rec) (hb : SBad kind i st)
    (hslot : slotOf kind st = some i) (tk' : BobLT t) (sess : BobSession t) (w : Wire t)
    (p : BParams t) (hp : bobPrefix o prm tk' sess w = .ok (some p)) (X : t.PK) (skG : t.SK)
    (hs : sess.pq = (X, skG)) (hX : rec.pk = X) (hct : p.ct = rec.ct) :
    (∀ e, o.decaps skG rec.ct = .error e →
      ∀ z ∈ support (((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk'
        sess true w).run st), z.2.keyed = st.keyed) ∧
    (∀ v, o.decaps skG rec.ct = .ok v →
      ∀ z ∈ support (((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk'
        sess true w).run st), z.2.keyed = st.keyed ++ [(X, v)]) ∧
    (∀ z ∈ support (((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess true
      w).run st), z.2.keyed = st.keyed ++ [(X, rec.ss)]) ∧
    (o.decaps skG rec.ct = .ok rec.ss →
      ((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk' sess true w).run
        st = ((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess true w).run st) ∧
    (o.decaps skG rec.ct ≠ .ok rec.ss →
      ∀ z ∈ support (((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys tk'
        sess true w).run st),
      ∀ z' ∈ support (((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess true
        w).run st), z.2.keyed ≠ z'.2.keyed) := by
  obtain ⟨-, -, -, hC, hG, -⟩ := late_pub o ae prm hasOPK kind enc keysMode keysMode ed ed mode
    i pr pr uk tk st rec hrec hb hslot tk' sess w p hp X skG hs hX hct
  have hk : p.kyber.1 = X := by rw [Erasure.bobPrefix_kyber o prm tk' sess w p hp, hs]
  have hCk : ∀ z ∈ support (((pqHooksAt o ae prm hasOPK kind .cca keysMode ed i pr uk tk).bobKeys
      tk' sess true w).run st),
      z.2.keyed = st.keyed ++ ((o.decaps skG rec.ct).toOption.map fun v => (X, v)).toList := by
    intro z hz
    rw [hC] at hz
    rw [offPath_after o p _ st z hz, hk]
  have hGk : ∀ z ∈ support (((pqHooksI o ae prm hasOPK kind enc mode i uk tk).bobKeys tk' sess
      true w).run st), z.2.keyed = st.keyed ++ [(X, rec.ss)] := by
    intro z hz
    rw [hG] at hz
    rw [offPath_after o p _ st z hz, hk]
    rfl
  refine ⟨fun e he z hz => by simpa [he, Except.toOption] using hCk z hz, fun v hv z hz => by
    simpa [hv, Except.toOption] using hCk z hz, hGk, fun he => by rw [hC, hG, he], ?_⟩
  intro hne z hz z' hz' heq
  rw [hCk z hz, hGk z' hz'] at heq
  rcases hd : o.decaps skG rec.ct with e | v <;> rw [hd] at heq hne
  · simpa [Except.toOption] using congrArg List.length heq
  · simp only [Except.toOption, Option.map_some, Option.toList_some, List.append_cancel_left_eq,
      List.cons.injEq, Prod.mk.injEq, true_and, and_true] at heq
    exact hne (by rw [heq])

end LateTrace

section Unopened

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (good : t.Bytes → Prop)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- The gated observation of the PRF reduction: nothing before a successful target attempt, and
after it the secrets in `hits` with the queried inputs. -/
def obsRed (st : RedState t) : Option (List t.Bytes × List (GIn t)) :=
  if st.dhA.isSome then some (st.hits, st.queried) else none

open Classical in
/-- The gated observation of the per-slot world of the opening `i`: nothing unless the gate of the
opening `i` fired, and then the secrets in `keyed` under the Kyber key of Alice's stored record,
with the queried inputs. It does not read the key pair of the opening. -/
def obsHyb (i : ℕ) (st : PQState t) : Option (List t.Bytes × List (GIn t)) :=
  if GFired kind i st then st.log.alice.map fun rec =>
    ((st.keyed.filter fun x => decide (x.1 = rec.pk)).map Prod.snd, st.queried)
  else none

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- On a fired gate whose record holds the slot key, the observation of the PRF projection is the
observation of the per-slot world. -/
theorem obs_fired (i : ℕ) (pkS : t.PK) (s : PQState t) (rec : AliceRec t)
    (hg : GFired kind i s) (hrec : s.log.alice = some rec) (hpk : rec.pk = pkS) :
    obsRed (redP kind pkS i s).1 = obsHyb kind i s := by
  have hd : s.dhA.isSome = true := hg.1
  simp [obsRed, obsHyb, redP, hd, hg, hrec, hpk]

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- **No observation before the gate.** On a state without a successful target attempt, the
eager filter of the PRF projection keeps the secrets of `keyed` under the slot key `pkS`. With one
successful decapsulation `u` under `X` in `keyed`, it is `[u]` when `pkS = X` and `[]`
otherwise. The gated observations of both sides are absent whatever `pkS` and `keyed` are, and
the final step of `prfHitRed` outputs `false`. -/
theorem unopened_state (freshIn : List (GIn t) → GIn t) (i : ℕ) (pkS X : t.PK) (u : t.Bytes)
    (s : PQState t) (hk : s.keyed = [(X, u)]) (hd : s.dhA = none)
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (g : List (GIn t × Keys t)) :
    (redP kind pkS i s).1.hits = (if X = pkS then [u] else []) ∧
    obsRed (redP kind pkS i s).1 = none ∧ obsHyb kind i s = none ∧
    finH o freshIn Jg (redP kind pkS i s).1 g = pure false := by
  have hng : ¬GFired kind i s := fun hg => by simpa [TFired, hd] using hg.1
  refine ⟨?_, by simp [obsRed, redP, hd], by simp [obsHyb, hng], by simp [finH, redP, hd]⟩
  simp only [redP, hk]
  by_cases hX : X = pkS <;> simp [hX]

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [SampleableType t.Key] in
/-- **Two openings, the second never reached.** The opening `0` published `X`, a decapsulation off
the target path returned `u` under `X`, and the opening `1` never ran. The PRF projection with the
opening `1` has not published its slot key, and its eager hits depend on `pkS`; both gated
observations are absent and the final step of `prfHitRed` outputs `false`. -/
theorem unopened_two (freshIn : List (GIn t) → GIn t) (pkS X : t.PK) (u : t.Bytes)
    (s : PQState t) (hs : s =
      { log := ⟨none, []⟩, opens := 1, published := [(0, X)], dhA := none, table := [],
        queried := [], keyed := [(X, u)], tgt := none, slotPair := none })
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (g : List (GIn t × Keys t)) :
    (redP .oneTime pkS 1 s).1.slotPub = false ∧
    (redP .oneTime pkS 1 s).1.hits = (if X = pkS then [u] else []) ∧
    obsRed (redP .oneTime pkS 1 s).1 = none ∧ obsHyb .oneTime 1 s = none ∧
    finH o freshIn Jg (redP .oneTime pkS 1 s).1 g = pure false := by
  obtain ⟨h1, h2, h3, h4⟩ := unopened_state o .oneTime freshIn 1 pkS X u s (by rw [hs])
    (by rw [hs]) Jg g
  refine ⟨?_, h1, h2, h3, h4⟩
  rw [hs]
  by_cases hX : X = pkS <;> simp [redP, firstPub, hX]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- A computation whose outcomes all map to `b` has, mapped, the distribution of `pure b`. -/
theorem map_eqd_pure {α β : Type} (mx : ProbComp α) (f : α → β) (b : β)
    (h : ∀ a ∈ support mx, f a = b) : f <$> mx =ᵈ (pure b : ProbComp β) := by
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support mx (g := fun _ => pure b)
    fun a ha => ?_) (EvalDistEq.bind_const mx _)
  simp only [Function.comp_apply, h a ha]
  exact EvalDistEq.rfl

omit [DecidableEq C] in
/-- **Deferral of the slot pair, on final states.** A property of the final state holds on every
run of the per-slot world whose pair is drawn at the opening `i` exactly when it holds on every
run of the per-slot world with each fixed pair that the key generation can draw. -/
theorem lazy_pinned (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (i : ℕ) (rt : Bool) (uk : AliceLT t Msg) (tk : BobLT t) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (P : PQState t → Prop) :
    (∀ r ∈ support (runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt none uk tk) uk tk
      ch po), P r.sPo.2) ↔
    ∀ v ∈ support o.pqKeys, ∀ r ∈ support (runH (prm := prm)
      (H1 o ae prm hasOPK kind keysMode ed i rt (some v) uk tk) uk tk ch po), P r.sPo.2 := by
  classical
  have hD : support (o.pqKeys >>= fun v => run2 (conjI
      (H1 o ae prm hasOPK kind keysMode ed i rt none uk tk)
      (H1 o ae prm hasOPK kind keysMode ed i rt (some v) uk tk) tk)
      (Flatten.initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2))
      (fun x => Flatten.keyOf x.1) ch po) =
      support (runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt none uk tk) uk tk
        ch po) :=
    support_eq_of_evalDistEq (defer_pin o ae prm hasOPK kind keysMode ed i true rt uk tk
      (fun x => Flatten.keyOf x.1) ch po (Flatten.initE uk, PQState.init t) rfl)
  have hC : ∀ v, support (Run2.map (Prod.map (envMap
      (H₂ := H1 o ae prm hasOPK kind keysMode ed i rt none uk tk) id id) id) <$>
      runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some v) uk tk) uk tk ch po) =
      support (run2 (conjI (H1 o ae prm hasOPK kind keysMode ed i rt none uk tk)
        (H1 o ae prm hasOPK kind keysMode ed i rt (some v) uk tk) tk)
        (Flatten.initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2))
        (fun x => Flatten.keyOf x.1) ch po) := fun v =>
    support_eq_of_evalDistEq (run2_conjI (prm := prm)
      (H1 o ae prm hasOPK kind keysMode ed i rt none uk tk)
      (H1 o ae prm hasOPK kind keysMode ed i rt (some v) uk tk) tk (fun x => Flatten.keyOf x.1)
      ch po (Flatten.initE uk, PQState.init t))
  constructor
  · intro hL v hv r hr
    refine hL (Run2.map (Prod.map (envMap
      (H₂ := H1 o ae prm hasOPK kind keysMode ed i rt none uk tk) id id) id) r) ?_
    rw [← hD, mem_support_bind_iff]
    refine ⟨v, hv, ?_⟩
    rw [← hC v, support_map]
    exact ⟨r, hr, rfl⟩
  · intro hP r hr
    rw [← hD] at hr
    obtain ⟨v, hv, hr⟩ := support_bind_exists hr
    rw [← hC v, support_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact hP v hv r' hr'

/-- **A fixed slot pair is a projection of the per-slot PRF world.** For a slot pair `(pk, sk)`,
the run of the per-slot PRF world with that pair, mapped by `projPRF`, has the distribution of
the run of the PRF reduction with that pair under the `GenPRF` game. -/
theorem prfRun_fixed (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (i : ℕ) (pk : t.PK) (sk : t.SK) (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg)
    (tk : BobLT t) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Run2.map (projPRF o ae prm msg hasOPK kind (!real) (edP enc k real) pk sk i uk tk) <$>
        runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
          (some (pk, sk)) uk tk) uk tk ch po =ᵈ
      run2 (compI (prm := prm) (gprfImpl o good enc k real)
          (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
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
  exact hD

/-- **Stopping before the opening `i`: eager and lazy observations.** Take a slot pair
`(pk, sk)` and a run in which the gate of the opening `i` never fires in the per-slot PRF world
whose pair is drawn at the opening `i`. Then the gated observation of that world, and the gated
observation of the PRF reduction with the eager slot key `pk`, both have the distribution of
`pure none`, so they are equal in distribution, and the final step of `prfHitRed` after the run
of the reduction has the distribution of `pure false`. -/
theorem unopened_run (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) (pk : t.PK) (sk : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (freshIn : List (GIn t) → GIn t)
    (hng : ∀ r ∈ support (runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i
      false none uk tk) uk tk ch po), ¬GFired kind i r.sPo.2) :
    (fun r => obsHyb kind i r.sPo.2) <$> runH (prm := prm) (H1 o ae prm hasOPK kind (!real)
        (edP enc k real) i false none uk tk) uk tk ch po =ᵈ
      (pure none : ProbComp (Option (List t.Bytes × List (GIn t)))) ∧
    (fun w => obsRed w.sPo.1.2) <$> run2 (compI (prm := prm) (gprfImpl o good enc k real)
        (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po =ᵈ
      (pure none : ProbComp (Option (List t.Bytes × List (GIn t)))) ∧
    (fun w => obsRed w.sPo.1.2) <$> run2 (compI (prm := prm) (gprfImpl o good enc k real)
        (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po =ᵈ
      (fun r => obsHyb kind i r.sPo.2) <$> runH (prm := prm) (H1 o ae prm hasOPK kind (!real)
        (edP enc k real) i false none uk tk) uk tk ch po ∧
    (run2 (compI (prm := prm) (gprfImpl o good enc k real)
        (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po >>= fun w =>
      finH o freshIn (gprfImpl o good enc k real) w.sPo.1.2 w.sPo.2) =ᵈ
      (pure false : ProbComp Bool) := by
  have hlr' : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
    · rw [hlr1 hk] at hl; cases hl
    · obtain ⟨σ', hσ⟩ := hlr hk
      rw [hσ] at hl
      cases hl
      exact hpk
  have hP : ∀ r ∈ support (runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i
      false (some (pk, sk)) uk tk) uk tk ch po), r.sPo.2.dhA = none := by
    intro r hr
    have hg := (lazy_pinned o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk ch po
      (fun s => ¬GFired kind i s)).1 hng (pk, sk) hpk r hr
    have hT := (h1_gate o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk valid shape
      good cipher h huk hlr' hlr1 (edP_good good enc hEnc k real) hi ch po (pk, sk) hpk r hr).1
    have hn : ¬TFired r.sPo.2 := fun ht => hg (hT.1 ht)
    simpa [TFired] using hn
  have hE : ∀ w ∈ support (run2 (compI (prm := prm) (gprfImpl o good enc k real)
      (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
      ((initE uk, RedState.initFor kind), [])
      (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po),
      w.sPo.1.2.dhA = none := by
    intro w hw
    rw [← support_eq_of_evalDistEq (prfRun_fixed o ae prm msg hasOPK kind good enc valid shape
      cipher h hEnc k real i pk sk hpk uk tk huk hik hspk hlr hlr1 ch po), support_map] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact hP r hr
  have h1 : (fun r => obsHyb kind i r.sPo.2) <$> runH (prm := prm) (H1 o ae prm hasOPK kind (!real)
      (edP enc k real) i false none uk tk) uk tk ch po =ᵈ
      (pure none : ProbComp (Option (List t.Bytes × List (GIn t)))) :=
    map_eqd_pure _ _ _ fun r hr => by simp [obsHyb, hng r hr]
  have h2 : (fun w => obsRed w.sPo.1.2) <$> run2 (compI (prm := prm) (gprfImpl o good enc k real)
      (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
      ((initE uk, RedState.initFor kind), [])
      (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po =ᵈ
      (pure none : ProbComp (Option (List t.Bytes × List (GIn t)))) :=
    map_eqd_pure _ _ _ fun w hw => by simp [obsRed, hE w hw]
  refine ⟨h1, h2, h2.trans h1.symm, ?_⟩
  refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ (g := fun _ => pure false)
    fun w hw => ?_) (EvalDistEq.bind_const _ _)
  simp only [finH, hE w hw, Option.isSome_none, Bool.not_false, ↓reduceIte]
  exact EvalDistEq.rfl

/-- **The opening `i` never reached.** For one-time keys, if no run of the per-slot PRF world
whose pair is drawn at the opening `i` makes more than `i` openings, the gate of the opening `i`
never fires there, and the conclusions of `unopened_run` hold. -/
theorem unopened_opens (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (hk : kind = .oneTime) (i : ℕ) (pk : t.PK) (sk : t.SK) (hpk : (pk, sk) ∈ support o.pqKeys)
    (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik) (hik : valid tk.ik)
    (hspk : valid tk.spk) (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (freshIn : List (GIn t) → GIn t)
    (hop : ∀ r ∈ support (runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i
      false none uk tk) uk tk ch po), r.sPo.2.opens ≤ i) :
    (fun r => obsHyb kind i r.sPo.2) <$> runH (prm := prm) (H1 o ae prm hasOPK kind (!real)
        (edP enc k real) i false none uk tk) uk tk ch po =ᵈ
      (pure none : ProbComp (Option (List t.Bytes × List (GIn t)))) ∧
    (fun w => obsRed w.sPo.1.2) <$> run2 (compI (prm := prm) (gprfImpl o good enc k real)
        (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po =ᵈ
      (pure none : ProbComp (Option (List t.Bytes × List (GIn t)))) ∧
    (fun w => obsRed w.sPo.1.2) <$> run2 (compI (prm := prm) (gprfImpl o good enc k real)
        (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po =ᵈ
      (fun r => obsHyb kind i r.sPo.2) <$> runH (prm := prm) (H1 o ae prm hasOPK kind (!real)
        (edP enc k real) i false none uk tk) uk tk ch po ∧
    (run2 (compI (prm := prm) (gprfImpl o good enc k real)
        (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
        ((initE uk, RedState.initFor kind), [])
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po >>= fun w =>
      finH o freshIn (gprfImpl o good enc k real) w.sPo.1.2 w.sPo.2) =ᵈ
      (pure false : ProbComp Bool) := by
  have hi : kind = .lastResort → i = 0 := fun h' => by rw [hk] at h'; cases h'
  have hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ) := fun h' => by
    rw [hk] at h'; cases h'
  have hlr' : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rw [hlr1 hk] at hl
    cases hl
  refine unopened_run o ae prm msg hasOPK kind good enc valid shape cipher h hEnc k real i hi pk sk
    hpk uk tk huk hik hspk hlr hlr1 ch po freshIn ?_
  refine (lazy_pinned o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk ch po
    (fun s => ¬GFired kind i s)).2 fun v hv r hr hg => ?_
  have hle := (lazy_pinned o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk ch po
    (fun s => s.opens ≤ i)).1 hop v hv r hr
  have hI := (h1_gate o ae prm hasOPK kind (!real) (edP enc k real) i false uk tk valid shape good
    cipher h huk hlr' hlr1 (edP_good good enc hEnc k real) hi ch po v hv r hr).2.2
  have hs := hg.2
  rcases ha : r.sPo.2.log.alice with _ | rec
  · simp [slotOf, hk, ha] at hs
  · simp only [slotOf, hk, ha, Option.bind_some] at hs
    have := (hI.pub i rec.pk (firstPub_mem hs)).1
    omega

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- A computation whose continuations all have the distribution of `pure b` has it as well. -/
theorem bind_eqd_pure {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (b : β)
    (h : ∀ a ∈ support mx, f a =ᵈ (pure b : ProbComp β)) : mx >>= f =ᵈ (pure b : ProbComp β) :=
  EvalDistEq.trans (EvalDistEq.bind_congr_of_support mx (g := fun _ => pure b) h)
    (EvalDistEq.bind_const mx _)

/-- **`prfHitRed` with the opening `i` before the gate.** If, for every outcome of the setup draws
of `prfHitRed`, the signed-prekey signature included, the gate of the opening `i` never fires in
the per-slot PRF world whose pair is drawn at the opening `i`, then the run of `prfHitRed` with the
opening `i` and a slot pair `(pk, sk)` of `o.pqKeys` outputs `false` with probability `1`. -/
theorem unopened_hit (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (i : ℕ) (hi : kind = .lastResort → i = 0) (pk : t.PK) (sk : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (hng : ∀ ikA ∈ support o.ecKeys, ∀ ikB ∈ support o.ecKeys, ∀ spk ∈ support o.ecKeys,
      ∀ σspk ∈ support (o.sign ikB.2 (o.encodeEC spk.1)), ∀ lr ∈ support (lrRed o kind pk sk ikB),
      ∀ r ∈ support (runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
        none ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
        (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post), ¬GFired kind i r.sPo.2) :
    prfHitRun o ae prm msg hasOPK kind freshIn A (gprfImpl o good enc k real) pk sk i =ᵈ
      (pure false : ProbComp Bool) := by
  unfold prfHitRun
  refine bind_eqd_pure _ _ _ fun ikA hikA => ?_
  refine bind_eqd_pure _ _ _ fun ikB hikB => ?_
  refine bind_eqd_pure _ _ _ fun spk hspk => ?_
  refine bind_eqd_pure _ _ _ fun σspk hσ => ?_
  refine bind_eqd_pure _ _ _ fun lr hlr => ?_
  obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind pk sk ikB lr hlr
  exact (unopened_run o ae prm msg hasOPK kind good enc valid shape cipher h hEnc k real i hi pk sk
    hpk ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ (h.ecValid ikA hikA) (h.ecValid ikB hikB)
    (h.ecValid spk hspk) (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post freshIn
    (hng ikA hikA ikB hikB spk hspk σspk hσ lr hlr)).2.2.2

end Unopened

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
