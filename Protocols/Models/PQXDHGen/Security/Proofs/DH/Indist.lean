/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Terminal

/-!
# The indistinguishability bound of the Diffie-Hellman notion

`indistGood_le_dh_aux` bounds the indistinguishability advantage of the Diffie-Hellman notion by
the `GenODH` advantage of `odhRed₆` plus the INT-CTXT advantage of `aeRed₆`, and
`uakeInitiator_secure_dh_aux` sums the bounds of the hops.

On a run of the joint real world, off the game's mark the score of the experiment is the score of
`odhRed₆` (`score_eq`: `preHit` is the mark off `sigBad`, and the two partner relations agree), and
on the mark it is the coin. Hence the experiment has the probability that `odhRed₆` wins the real
game, plus half the mass of the mark (`real_eq`). The mark is set at the challenge and never changes
after, so its mass is the same in both games (`hitProb_frozen`, by `prEvent_simulateQ_frozen_eq`).
The ideal game is bounded by the terminal (`ideal_ineq`, from `tok_ineq` and `nq_le_ctxt`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace DH.Indist

open EnvMap OpSteps Flatten Coupling Terminal

noncomputable section


section Outcome

variable {m₁ m₂ : Type → Type} {K UK TK W : Type} {proto₁ : AKE.UAKE.Scheme m₁ K UK TK W}
  {proto₂ : AKE.UAKE.Scheme m₂ K UK TK W}

open Classical in
theorem simForge_congr (π₁ : AKE.UAKE.Partnering proto₁) (π₂ : AKE.UAKE.Partnering proto₂)
    (cr₁ : AKE.UAKE.ChallengeResult proto₁) (cr₂ : AKE.UAKE.ChallengeResult proto₂)
    (e₁ : AKE.UAKE.Env proto₁) (e₂ : AKE.UAKE.Env proto₂) (hK : cr₁.K0 = cr₂.K0)
    (ha : AKE.UAKE.authPartnered π₁ e₁.challenge.state cr₁.challengeTr e₁.tSessions ↔
      AKE.UAKE.authPartnered π₂ e₂.challenge.state cr₂.challengeTr e₂.tSessions) :
    simForge π₁ cr₁ e₁ = simForge π₂ cr₂ e₂ := by
  unfold simForge
  rw [hK]
  by_cases h : AKE.UAKE.authPartnered π₁ e₁.challenge.state cr₁.challengeTr e₁.tSessions
  · simp [h, ha.1 h]
  · have h2 : ¬AKE.UAKE.authPartnered π₂ e₂.challenge.state cr₂.challengeTr e₂.tSessions :=
      fun h' => h (ha.2 h')
    simp [h, h2]

open Classical in
theorem simOutcome_congr (π₁ : AKE.UAKE.Partnering proto₁) (π₂ : AKE.UAKE.Partnering proto₂)
    (r₁ : SimRun proto₁) (r₂ : SimRun proto₂) (fc c : Bool) (hK : r₁.cr.K0 = r₂.cr.K0)
    (hb : r₁.b = r₂.b) (hg : r₁.guess = r₂.guess)
    (hf : simForge π₁ r₁.cr r₁.envCh = simForge π₂ r₂.cr r₂.envCh)
    (hr : AKE.UAKE.revealedPartnered π₁ r₁.envPo.challenge.state r₁.envPo.tSessions ↔
      AKE.UAKE.revealedPartnered π₂ r₂.envPo.challenge.state r₂.envPo.tSessions) :
    simOutcome π₁ r₁ fc c = simOutcome π₂ r₂ fc c := by
  unfold simOutcome
  rw [hK, hb, hg, hf]
  by_cases h : AKE.UAKE.revealedPartnered π₁ r₁.envPo.challenge.state r₁.envPo.tSessions
  · simp [h, hr.1 h]
  · have h2 : ¬AKE.UAKE.revealedPartnered π₂ r₂.envPo.challenge.state r₂.envPo.tSessions :=
      fun h' => h (hr.2 h')
    simp [h, h2]

end Outcome

section QInv

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (valid : EC t → Prop)

/-- Alice in the joint world holds a view with the tag `g`. -/
def AliceAt {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (uk : AliceLT t Msg) (av : AView t) (enc : Ans t (t.Bytes × t.CT))
    (g : KM t × Bool) : Prop :=
  (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .sent uk av enc g ∨
    (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .done uk av enc g

/-- The invariant of the joint world for the partners of the indistinguishability bound: a session
of Bob done without a refusal holds key material in the logged list if it is the challenge input
or Alice has not started; Alice on the challenge path has the game's challenge; Alice off the
challenge path accepted a draw on a bundle off the challenge guard; every Kyber pair of Bob is a
drawn pair. -/
def QInv (spk : t.Pub)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) : Prop :=
  (∀ ts ∈ x.1.tSessions, ∀ tk s h bv km,
    (ts.state : BobState t Unit (KM t × Bool)) = .done tk s h bv (km, false) →
      (x.2.2.1.chal = some km → km ∈ x.2.1.pre) ∧
      ∀ uk, (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .start uk → km ∈ x.2.1.pre) ∧
  (∀ uk av enc km, AliceAt o ae prm msg hasOPK kind x uk av enc (km, true) →
    x.2.2.1.chal = some km) ∧
  (∀ uk av enc km, AliceAt o ae prm msg hasOPK kind x uk av enc (km, false) →
    valid uk.ik ∧ ∃ B y, y ∈ support (o.aliceDraw B.kyber) ∧
      aliceTry o prm uk B y.1 y.2 = .ok av ∧ chalGuard o prm uk B spk = false) ∧
  (∀ ts ∈ x.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Unit (KM t × Bool)) = some pq →
    pq ∈ support o.pqKeys)

theorem pre_updB (s : UAKELog t × Ghost t) (km km' : KM t) (h : km' ∈ s.1.pre) :
    km' ∈ (updB s km).1.pre := by
  unfold updB
  split <;> simp [h]

theorem mem_set_cases {α : Type} {l : List α} {i : ℕ} {a b : α} (h : b ∈ l.set i a) :
    b ∈ l ∨ b = a :=
  List.mem_or_eq_of_mem_set h

/-- **The invariant** is kept by every step, from a state with `JInv` and `PInv`. -/
theorem qinv_step (tk : BobLT t) (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (spk : t.Pub) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t))
    (hx : JInv o ae prm msg hasOPK kind valid tk x ∧ PInv o ae prm msg hasOPK kind x ∧
      QInv o ae prm msg hasOPK kind valid spk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk) q).run
      x)) : QInv o ae prm msg hasOPK kind valid spk z.2 := by
  refine Invariants.flat_rel _ tk
    (fun y => JInv o ae prm msg hasOPK kind valid tk y ∧ PInv o ae prm msg hasOPK kind y ∧
      QInv o ae prm msg hasOPK kind valid spk y)
    (fun _ y => QInv o ae prm msg hasOPK kind valid spk y) (fun _ h => h.2.2) ?_ ?_ ?_ ?_ q x hx z
    hz
  · intro e s w hx _ z hz
    obtain ⟨hJ, hP, q1, q2, q3, q4⟩ := hx
    rcases jr_alice_mem o ae prm msg hasOPK kind spk _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk', B, av, enc, rec, c, hst, ha, hy, h1, h2⟩ | ⟨uk', av, enc, g, hst, h1, h2⟩
    · rw [h1, h2]; exact ⟨q1, q2, q3, q4⟩
    · rw [h1, h2]
      refine ⟨fun ts hts tk' s' h' bv km hb => ⟨fun _ => ?_, fun uk h => by
          simp [chalNext] at h⟩, fun uk av' enc' km hA => ?_, fun uk av' enc' km hA => ?_, q4⟩
      · exact (q1 ts hts tk' s' h' bv km hb).2 uk' hst
      · simp only [AliceAt, chalNext] at hA
        rcases hA with hA | hA
        swap
        · cases hA
        injection hA with e1 e2 e3 e4
        injection e4 with e5 e6
        subst e5
        first | simp [ghostAlice, ← e6] | simp [ghostAlice, e6]
      · simp only [AliceAt, chalNext] at hA
        rcases hA with hA | hA
        swap
        · cases hA
        injection hA with e1 e2 e3 e4
        injection e4 with e5 e6
        subst e1 e2 e5
        refine ⟨(hJ.1 uk' hst).1, B, enc, hy, ?_, by simpa using e6⟩
        have hm := Invariants.aliceAccept_map_fst o prm uk' B enc.1 enc.2
        rw [ha] at hm
        rcases ht : aliceTry o prm uk' B enc.1 enc.2 with e | av'' <;> rw [ht] at hm <;>
          simp [Except.toOption] at hm
        rw [hm]
    · rw [h1, h2]
      refine ⟨fun ts hts tk' s' h' bv km hb => ⟨(q1 ts hts tk' s' h' bv km hb).1,
          fun uk h => by simp [chalNext] at h⟩, fun uk av' enc' km h => ?_,
        fun uk av' enc' km h => ?_, q4⟩
      · simp only [AliceAt, chalNext] at h
        rcases h with h | h
        · cases h
        injection h with e1 e2 e3 e4
        subst e1 e2 e3 e4
        exact q2 uk' av enc km (Or.inl hst)
      · simp only [AliceAt, chalNext] at h
        rcases h with h | h
        · cases h
        injection h with e1 e2 e3 e4
        subst e1 e2 e3 e4
        exact q3 uk' av enc km (Or.inl hst)
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨hJ, hP, q1, q2, q3, q4⟩ := hx
    have hts' : ts ∈ e.tSessions := List.mem_of_getElem? hts
    rcases jr_bob_mem2 o ae prm msg hasOPK kind spk _ w s z hz with
      ⟨h1, h2 | ⟨km, h2⟩⟩ | ⟨tk', sess, h, bv, km, c, hst, h1, h2⟩
    · rw [h1, h2]; simp only [tNext]; exact ⟨q1, q2, q3, q4⟩
    · rw [h1, h2]
      simp only [tNext]
      obtain ⟨u1, u2, -, -, -, -, -⟩ := updB_props s km
      refine ⟨fun ts' hts'' tk'' s' h' bv' km' hb => ?_, fun uk av enc km' hA => by
          rw [u2]; exact q2 uk av enc km' hA, fun uk av enc km' hA => q3 uk av enc km' hA, q4⟩
      obtain ⟨r1, r2⟩ := q1 ts' hts'' tk'' s' h' bv' km' hb
      exact ⟨fun hc => pre_updB s km km' (r1 (by rw [← u2]; exact hc)),
        fun uk hu => pre_updB s km km' (r2 uk hu)⟩
    · rw [h1, h2]
      simp only [tNext]
      obtain ⟨u1, u2, -, -, u5, -, -⟩ := updB_props s km
      refine ⟨fun ts' hts'' tk'' s' h' bv' km' hb => ?_, fun uk av enc km' hA => by
          rw [u2]; exact q2 uk av enc km' hA, fun uk av enc km' hA => q3 uk av enc km' hA,
        fun ts' hts'' pq hpq => ?_⟩
      · rcases mem_set_cases hts'' with hm | rfl
        · obtain ⟨r1, r2⟩ := q1 ts' hm tk'' s' h' bv' km' hb
          exact ⟨fun hc => pre_updB s km km' (r1 (by rw [← u2]; exact hc)),
            fun uk hu => pre_updB s km km' (r2 uk hu)⟩
        · injection hb with _ _ _ _ e5
          injection e5 with e6 e7
          subst e6
          refine ⟨fun hc => ?_, fun uk hu => ?_⟩
          · rw [u2] at hc; simp [hc] at e7
          · rw [u5 (hP.2.2.2.2 uk hu)]; simp
      · rcases mem_set_cases hts'' with hm | rfl
        · exact q4 ts' hm pq hpq
        · simp only [bobPair] at hpq
          exact q4 ts hts' pq (by rw [hst]; exact hpq)
  · intro e s hx z hz
    obtain ⟨hJ, hP, q1, q2, q3, q4⟩ := hx
    obtain ⟨hs, hst⟩ := jr_init_mem o ae prm msg hasOPK kind spk tk s z hz
    rw [hs]
    refine ⟨fun ts hts tk' s' h bv km hb => ?_, q2, q3, fun ts hts pq hpq => ?_⟩
    · simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with hts | rfl
      · exact q1 ts hts tk' s' h bv km hb
      · rcases hst with hst | ⟨sess, hst, -⟩ <;> erw [hst] at hb <;> cases hb
    · simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with hts | rfl
      · exact q4 ts hts pq hpq
      · rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> erw [hst] at hpq
        · cases hpq
        · simp only [bobPair, Option.some.injEq] at hpq
          subst hpq
          rcases SigBad.openDraw_pair o hasOPK kind tk _ hsupp _ rfl with h1 | ⟨σ, h1⟩
          · exact h1
          · exact hlr _ _ h1
  · intro e s sid hx
    obtain ⟨hJ, hP, q1, q2, q3, q4⟩ := hx
    have hc : (revealNext prm (jrHooks o ae prm msg hasOPK kind spk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    have hmem : ∀ ts ∈ (revealNext prm (jrHooks o ae prm msg hasOPK kind spk) e sid).2.tSessions,
        ∃ ts₀ ∈ e.tSessions, ts.state = ts₀.state := by
      intro ts hts
      simp only [revealNext] at hts
      rcases h : e.tSessions[sid]? with _ | ts₁ <;> simp only [h] at hts
      · exact ⟨ts, hts, rfl⟩
      · rcases hk : ts₁.key with _ | k <;> simp only [hk] at hts
        · exact ⟨ts, hts, rfl⟩
        · rcases mem_set_cases hts with hm | rfl
          · exact ⟨ts, hm, rfl⟩
          · exact ⟨ts₁, List.mem_of_getElem? h, rfl⟩
    refine ⟨fun ts hts tk' s' h bv km hb => ?_, fun uk av enc km hA => q2 uk av enc km
        (by simpa only [AliceAt, hc] using hA), fun uk av enc km hA => q3 uk av enc km
        (by simpa only [AliceAt, hc] using hA), fun ts hts pq hpq => ?_⟩
    · obtain ⟨ts₀, h0, he⟩ := hmem ts hts
      obtain ⟨r1, r2⟩ := q1 ts₀ h0 tk' s' h bv km (by rw [← he]; exact hb)
      exact ⟨r1, fun uk hu => r2 uk (by simpa only [hc] using hu)⟩
    · obtain ⟨ts₀, h0, he⟩ := hmem ts hts
      exact q4 ts₀ h0 pq (by rw [← he]; exact hpq)

/-- The fields that the key-distinguishing stage keeps: the stage flag, Alice's session, her
record, and the game's challenge and mark. -/
def Frame {spk : t.Pub}
    (x y : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) : Prop :=
  y.1.challengeDone = x.1.challengeDone ∧ y.1.challenge = x.1.challenge ∧
    y.2.1.alice = x.2.1.alice ∧ y.2.2.1.chal = x.2.2.1.chal ∧ y.2.2.1.hit = x.2.2.1.hit

/-- After the challenge stage, every step keeps the frame. -/
theorem frame_step (tk : BobLT t) (spk : t.Pub) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hx : x.1.challengeDone = true) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk) q).run
      x)) : Frame o ae prm msg hasOPK kind x z.2 := by
  refine Invariants.flat_rel _ tk (fun y => y.1.challengeDone = true)
    (fun y y' => Frame o ae prm msg hasOPK kind y y')
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx hd; rw [hx] at hd; cases hd
  · intro e s sid ts w _ _ _ z hz
    rcases jr_bob_mem2 o ae prm msg hasOPK kind spk _ w s z hz with
      ⟨h1, h2 | ⟨km, h2⟩⟩ | ⟨tk', sess, h, bv, km, c, -, h1, h2⟩
    · rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [h1, h2]
      obtain ⟨u1, u2, u3, -⟩ := updB_props s km
      exact ⟨rfl, rfl, u1, u2, u3⟩
    · rw [h1, h2]
      obtain ⟨u1, u2, u3, -⟩ := updB_props s km
      exact ⟨rfl, rfl, u1, u2, u3⟩
  · intro e s _ z hz
    obtain ⟨hs, -⟩ := jr_init_mem o ae prm msg hasOPK kind spk tk s z hz
    rw [hs]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro e s sid _
    refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> (unfold revealNext; split; · rfl
                                        · split <;> rfl)

/-- A stage from a state after the challenge stage keeps the frame. -/
theorem frame_stage (tk : BobLT t) (spk : t.Pub) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hx : x.1.challengeDone = true) :
    ∀ z ∈ support ((simulateQ (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk)
      oa).run x), Frame o ae prm msg hasOPK kind x z.2 := by
  intro z hz
  have := Invariants.sim_rel _ (fun y => y.1.challengeDone = true)
    (fun y y' => Frame o ae prm msg hasOPK kind y y')
    (fun a b c h₁ h₂ => ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
      h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩)
    (fun q y hy z hz => ⟨(frame_step o ae prm msg hasOPK kind tk spk q y hy z hz).1.trans hy,
      frame_step o ae prm msg hasOPK kind tk spk q y hy z hz⟩) oa x hx
    ⟨rfl, rfl, rfl, rfl, rfl⟩ z hz
  exact this.2

/-- **The fallback path is masked.** When Alice holds a view off the challenge path, `sigBad`
holds. -/
theorem fallback_sigBad_jr (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t)) (hQ : QInv o ae prm msg hasOPK kind valid tk.spk.1 x)
    (uk : AliceLT t Msg) (av : AView t) (enc : Ans t (t.Bytes × t.CT)) (km : KM t)
    (hA : AliceAt o ae prm msg hasOPK kind x uk av enc (km, false)) :
    sigBad kind tk x.1 = true := by
  obtain ⟨huk, B, y, hy, hok, hG⟩ := hQ.2.2.1 uk av enc km hA
  obtain ⟨-, -, -, hsg, hky, -, -⟩ := SigBad.aliceTry_ok_facts o prm uk B y.1 y.2 av hok
  have hview : aliceView (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = some av := by
    rcases hA with hst | hst <;> rw [hst] <;> rfl
  simp only [sigBad, hview, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases hs : av.params.signed = tk.spk.1
  swap
  · left; exact decide_eq_false hs
  right
  have hel : aliceEligible o prm uk B = false := by
    simp only [chalGuard, Bool.and_eq_false_iff] at hG
    rcases hG with hG | hG
    · exact hG
    · rw [hsg] at hs; simp [hs] at hG
  have hpub : ∀ pq, pq ∈ support o.pqKeys → B.kyber = pq.1 → False := by
    intro pq hpq hB
    have := Eligible.aliceStep_ok_iff_eligible_aux o prm valid shape good cipher
      h.aliceDrawValid h.agreeGood h.agreeErrorPublic h.deriveReturns uk huk B pq
      (h.pqShape pq hpq) hB y hy
    rw [hok, hel] at this
    simp [Except.isOk, Except.toBool] at this
  rw [hky]
  cases kind
  · simp only [kyberPublished, decide_eq_false_iff_not]
    intro hmem
    obtain ⟨ts, hts, hts'⟩ := List.mem_filterMap.1 hmem
    rcases hb : bobPair (ts.state : BobState t Unit (KM t × Bool)) with _ | pq <;> rw [hb] at hts'
    · cases hts'
    · simp only [Option.map_some, Option.some.injEq] at hts'
      exact hpub pq (hQ.2.2.2 ts hts pq hb) hts'.symm
  · simp only [kyberPublished]
    rcases hlr' : tk.lr with _ | ⟨pq, σ⟩
    · rfl
    · simp only [Option.any_some, decide_eq_false_iff_not]
      exact fun hB => hpub pq (hlr pq σ hlr') hB.symm

/-- Alice holds no view off the challenge path. -/
def NoFallback {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) : Prop :=
  ∀ uk av enc km, ¬AliceAt o ae prm msg hasOPK kind x uk av enc (km, false)

theorem noFallback_of_sigBad (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t)) (hQ : QInv o ae prm msg hasOPK kind valid tk.spk.1 x)
    (hsb : sigBad kind tk x.1 = false) : NoFallback o ae prm msg hasOPK kind x := by
  intro uk av enc km hA
  rw [fallback_sigBad_jr o ae prm msg hasOPK kind valid shape good cipher h tk hlr x hQ uk av enc
    km hA] at hsb
  cases hsb

theorem noFallback_frame {spk : t.Pub}
    {x y : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)} (hc : y.1.challenge = x.1.challenge)
    (h : NoFallback o ae prm msg hasOPK kind x) : NoFallback o ae prm msg hasOPK kind y := by
  intro uk av enc km hA
  exact h uk av enc km (by simpa only [AliceAt, hc] using hA)

/-- Under the invariants and with no view off the challenge path, `preHit` is the game's mark. -/
theorem preHit_eq_hit {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (hQ : QInv o ae prm msg hasOPK kind valid spk x) (hnf : NoFallback o ae prm msg hasOPK kind x) :
    preHit x.2.1 = x.2.2.1.hit := by
  rcases hst : (x.1.challenge.state : AliceState t Msg (KM t × Bool)) with uk |
    ⟨uk, av, enc, ⟨km, g⟩⟩ | ⟨uk, av, enc, ⟨km, g⟩⟩
  · have ha : x.2.1.alice = none := hP.2.2.2.2 uk hst
    obtain ⟨-, hc⟩ := hP.1 ha
    simp only [preHit, ha, hP.2.1 hc]
  all_goals
    cases g
    · exact absurd (by first | exact Or.inl hst | exact Or.inr hst) (hnf uk av enc km)
    · have hc := hQ.2.1 uk av enc km (by first | exact Or.inl hst | exact Or.inr hst)
      obtain ⟨⟨rec, hrec, hrk⟩, hhit, -⟩ := hP.2.2.1 km hc
      simp only [preHit, hrec, hrk, hhit]

variable {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}

/-- Off the mark and the fallback path, a session that is a key-material partner of Alice in the
logged scheme is a tag partner of Alice in the reduction. -/
theorem partner_logged_odh {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (hQ : QInv o ae prm msg hasOPK kind valid spk x) (hhit : x.2.2.1.hit = false)
    (hnf : NoFallback o ae prm msg hasOPK kind x)
    (ts : AKE.UAKE.TSession (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)))
    (hts : ts ∈ x.1.tSessions)
    (h : (loggedPartnering o ae prm msg hasOPK kind false).partner
      (mapA Prod.fst x.1.challenge.state) (mapB id Prod.fst ts.state)) :
    (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d)).partner
      (aO x.1.challenge.state) (bO d ts.state) := by
  obtain ⟨uk', av, enc, tk', s', h', bv, g, hA, hB, had⟩ := h
  rcases hsa : (x.1.challenge.state : AliceState t Msg (KM t × Bool)) with uk₀ |
    ⟨uk₀, av₀, enc₀, gA⟩ | ⟨uk₀, av₀, enc₀, gA⟩ <;> rw [hsa] at hA <;>
    simp only [mapA, reduceCtorEq] at hA
  rcases hsb : (ts.state : BobState t Unit (KM t × Bool)) with _ | ⟨tk₀, s₀, h₀⟩ |
    ⟨tk₀, s₀, h₀, bv₀, gB⟩ <;> rw [hsb] at hB <;> simp only [mapB, reduceCtorEq] at hB
  injection hA with hA1 hA2 hA3 hA4
  injection hB with hB1 hB2 hB3 hB4 hB5
  obtain ⟨kmA, fA⟩ := gA
  obtain ⟨kmB, fB⟩ := gB
  simp only at hA4 hB5
  subst hA4 hB5
  have hfA : fA = true := by
    cases fA
    · exact absurd (Or.inr hsa) (hnf uk₀ av₀ enc₀ kmB)
    · rfl
  subst hfA
  have hc := hQ.2.1 uk₀ av₀ enc₀ kmB (Or.inr hsa)
  have hfB : fB = true := by
    cases fB
    · have hpre := (hQ.1 ts hts tk₀ s₀ h₀ bv₀ kmB hsb).1 hc
      obtain ⟨-, hh, -⟩ := hP.2.2.1 kmB hc
      rw [hhit] at hh
      simp [hpre] at hh
    · rfl
  subst hfB
  refine ⟨uk₀, scrubBase uk₀.ik.2 av₀, enc₀, scrubSpk d tk₀, s₀, h₀, scrubVS d bv₀, true, ?_, ?_,
    ?_⟩
  · rfl
  · rfl
  · rw [← hA2, ← hB4] at had
    simpa [scrubBase, scrubVS, aliceAD, bobAD, scrubPS] using had

/-- Off the mark and the fallback path, the two partner relations agree. -/
theorem partner_iff {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (hQ : QInv o ae prm msg hasOPK kind valid spk x) (hhit : x.2.2.1.hit = false)
    (hnf : NoFallback o ae prm msg hasOPK kind x)
    (ts : AKE.UAKE.TSession (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)))
    (hts : ts ∈ x.1.tSessions) :
    (loggedPartnering o ae prm msg hasOPK kind false).partner
        (mapA Prod.fst x.1.challenge.state) (mapB id Prod.fst ts.state) ↔
      (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d)).partner
        (aO x.1.challenge.state) (bO d ts.state) :=
  ⟨partner_logged_odh o ae prm msg hasOPK kind valid x hP hQ hhit hnf ts hts,
    partner_odh_logged o ae prm msg hasOPK kind x hP ts hts⟩

/-- The environment of the logged scheme that a state of the joint world maps to. -/
abbrev eL {spk : t.Pub} (e : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))) :
    AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) :=
  envMap (mapA Prod.fst) (mapB id Prod.fst) e

/-- The environment of the reduction that a state of the joint world maps to. -/
abbrev eO (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) {spk : t.Pub}
    (e : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))) :
    AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) :=
  envMap aO (bO d) e

theorem authP_iff {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (hQ : QInv o ae prm msg hasOPK kind valid spk x) (hhit : x.2.2.1.hit = false)
    (hnf : NoFallback o ae prm msg hasOPK kind x) (tr : AKE.UAKE.Transcript (UMsg t C)) :
    AKE.UAKE.authPartnered (loggedPartnering o ae prm msg hasOPK kind false)
        (eL o ae prm msg hasOPK kind x.1).challenge.state tr
        (eL o ae prm msg hasOPK kind x.1).tSessions ↔
      AKE.UAKE.authPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
        (eO o ae prm msg hasOPK kind uk tk d x.1).challenge.state tr
        (eO o ae prm msg hasOPK kind uk tk d x.1).tSessions := by
  simp only [AKE.UAKE.authPartnered, envMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hk, hp, ht⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, hk,
      (partner_iff o ae prm msg hasOPK kind valid x hP hQ hhit hnf ts hts).1 hp, ht⟩
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hk, hp, ht⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, hk,
      (partner_iff o ae prm msg hasOPK kind valid x hP hQ hhit hnf ts hts).2 hp, ht⟩

theorem revP_iff {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (hQ : QInv o ae prm msg hasOPK kind valid spk x) (hhit : x.2.2.1.hit = false)
    (hnf : NoFallback o ae prm msg hasOPK kind x) :
    AKE.UAKE.revealedPartnered (loggedPartnering o ae prm msg hasOPK kind false)
        (eL o ae prm msg hasOPK kind x.1).challenge.state
        (eL o ae prm msg hasOPK kind x.1).tSessions ↔
      AKE.UAKE.revealedPartnered (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
        (eO o ae prm msg hasOPK kind uk tk d x.1).challenge.state
        (eO o ae prm msg hasOPK kind uk tk d x.1).tSessions := by
  simp only [AKE.UAKE.revealedPartnered, envMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hr, hp⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, hr,
      (partner_iff o ae prm msg hasOPK kind valid x hP hQ hhit hnf ts hts).1 hp⟩
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hr, hp⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, hr,
      (partner_iff o ae prm msg hasOPK kind valid x hP hQ hhit hnf ts hts).2 hp⟩

theorem keyOf_eL {spk : t.Pub}
    (e : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))) :
    keyOf (eL o ae prm msg hasOPK kind e) = keyOf e := by
  simp only [keyOf]
  erw [envMap_challenge_state, Erasure.aliceOut_mapA]

/-- The score of the indistinguishability experiment on a run of the joint world. -/
def scoreL (tk : BobLT t) (b g : Bool) {spk : t.Pub}
    (xC xP : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (c : Bool) : Bool :=
  if sigBad kind tk (eL o ae prm msg hasOPK kind xC.1) || preHit xP.2.1 then c
  else simOutcome (loggedPartnering o ae prm msg hasOPK kind false)
    ⟨crOf (eL o ae prm msg hasOPK kind xC.1), eL o ae prm msg hasOPK kind xC.1, tk,
      eL o ae prm msg hasOPK kind xP.1, b, g⟩ true c

/-- The score of `odhRed₆` with the game's mark on a run of the joint world. -/
def scoreO (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (b g : Bool) {spk : t.Pub}
    (xC xP : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (c : Bool) : Bool :=
  (if sigBad kind (scrubSpk d tk) (eO o ae prm msg hasOPK kind uk tk d xC.1) then c
    else simOutcome (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
      ⟨crOf (eO o ae prm msg hasOPK kind uk tk d xC.1), eO o ae prm msg hasOPK kind uk tk d xC.1,
        scrubSpk d tk, eO o ae prm msg hasOPK kind uk tk d xP.1, b, g⟩ true c) &&
    !xP.2.2.1.hit

open Classical in
/-- **The scores on a run.** Off the mark, the score of the experiment is the score of `odhRed₆`;
on the mark, it is the coin. -/
theorem score_eq (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (xC xP : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t))
    (hPC : PInv o ae prm msg hasOPK kind xC) (hQC : QInv o ae prm msg hasOPK kind valid tk.spk.1 xC)
    (hPP : PInv o ae prm msg hasOPK kind xP) (hQP : QInv o ae prm msg hasOPK kind valid tk.spk.1 xP)
    (hc : xP.1.challenge = xC.1.challenge) (hh : xP.2.2.1.hit = xC.2.2.1.hit) (b g c : Bool) :
    (xP.2.2.1.hit = false → scoreL o ae prm msg hasOPK kind tk b g xC xP c =
      scoreO o ae prm msg hasOPK kind uk tk d b g xC xP c) ∧
    (xP.2.2.1.hit = true → scoreL o ae prm msg hasOPK kind tk b g xC xP c = c) := by
  have hs1 : sigBad kind tk (eL o ae prm msg hasOPK kind xC.1) = sigBad kind tk xC.1 :=
    EnvMap.sigBad_envMap (H₂ := loggedHooks o ae prm msg hasOPK kind false) id Prod.fst Prod.fst
      kind tk xC.1
  have hs2 : sigBad kind (scrubSpk d tk) (eO o ae prm msg hasOPK kind uk tk d xC.1) =
      sigBad kind tk xC.1 := sigBad_odh o ae prm msg hasOPK kind xC.1
  rcases hsb : sigBad kind tk xC.1
  · have hnfC := noFallback_of_sigBad o ae prm msg hasOPK kind valid shape good cipher h tk hlr xC
      hQC hsb
    have hnfP := noFallback_frame o ae prm msg hasOPK kind hc hnfC
    have hph := preHit_eq_hit o ae prm msg hasOPK kind valid xP hPP hQP hnfP
    refine ⟨fun hhit => ?_, fun hhit => ?_⟩
    · have hhC : xC.2.2.1.hit = false := hh ▸ hhit
      simp only [scoreL, scoreO, hs1, hs2, hsb, hph, hhit, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.and_true]
      refine simOutcome_congr _ _ _ _ _ _ ?_ rfl rfl ?_ ?_
      · simp only [crOf, keyOf_eL, keyOf_odh]
      · refine simForge_congr _ _ _ _ _ _ (by simp only [crOf, keyOf_eL, keyOf_odh]) ?_
        exact authP_iff (uk := uk) (tk := tk) (d := d) o ae prm msg hasOPK kind valid xC hPC hQC
          hhC hnfC xC.1.challenge.transcript
      · exact revP_iff (uk := uk) (tk := tk) (d := d) o ae prm msg hasOPK kind valid xP hPP hQP
          hhit hnfP
    · simp [scoreL, hph, hhit]
  · exact ⟨fun hhit => by simp [scoreL, scoreO, hs1, hs2, hsb, hhit],
      fun _ => by simp [scoreL, hs1, hsb]⟩

end QInv

section RealRun

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (valid : EC t → Prop)
  (good : t.Bytes → Prop)

/-- Both stages of the joint world from the start state. -/
noncomputable abbrev runJ (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  run2 (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk)
    ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1))),
      ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t)))
    (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) (A.challenge uk none) A.post

/-- Both stages of the logged scheme from the start state. -/
noncomputable abbrev runL (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  run2 (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk)
    ((initE uk : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false)), (⟨none, []⟩ : UAKELog
        t))
    (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) (A.challenge uk none) A.post

/-- Both stages of `odhRed₆` under the game of the world `real`, from the start state. -/
noncomputable abbrev runO (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (real : Bool)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  run2 (compO o ae prm msg hasOPK kind good uk tk d real)
    (((initE uk : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))),
      RedState.init), (⟨[], none, false⟩ : GODHState t))
    (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) (A.challenge uk none) A.post

/-- The score of the indistinguishability experiment on a run of the logged scheme. -/
def XL (tk : BobLT t) {St : Type}
    (w : Run2 (AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t) St)
    (c : Bool) : Bool :=
  if sigBad kind tk w.sCh.1 || preHit w.sPo.2 then c
  else simOutcome (loggedPartnering o ae prm msg hasOPK kind false)
    ⟨crOf w.sCh.1, w.sCh.1, tk, w.sPo.1, w.b, w.guess⟩ true c

/-- The score of `odhRed₆` with the game's mark on its run. -/
def YO (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) {St : Type}
    (w : Run2 ((AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) × RedState t) ×
      GODHState t) St) (c : Bool) : Bool :=
  (if sigBad kind (scrubSpk d tk) w.sCh.1.1 then c
    else simOutcome (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d))
      ⟨crOf w.sCh.1.1, w.sCh.1.1, scrubSpk d tk, w.sPo.1.1, w.b, w.guess⟩ true c) &&
    !w.sPo.2.hit

theorem pe_coin_swap {α : Type} (mx : ProbComp α) (E : α → Bool → Prop) :
    Pr{let w ← mx; let c ← ($ᵗ Bool)}[E w c] =
      2⁻¹ * (Pr{let w ← mx}[E w false] + Pr{let w ← mx}[E w true]) := by
  rw [show Pr{let w ← mx; let c ← ($ᵗ Bool)}[E w c] =
      prEvent (($ᵗ Bool) >>= fun c => mx >>= fun w => pure (E w c)) by
    rw [← prEvent_bind_bind_swap]; simp only [map_eq_bind_pure_comp]; rfl]
  rw [SymbolicRoot.prEvent_uniformBool_bind]
  simp only [bind_pure_comp]

/-- **The real identity on a run.** For fixed long-term inputs, the score of the experiment has
the probability of the score of `odhRed₆` in the real game, plus half the mass of the game's
mark. -/
theorem real_run_eq (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let w ← runL o ae prm msg hasOPK kind uk tk A; let c ← ($ᵗ Bool)}[
        XL o ae prm msg hasOPK kind tk w c = true] =
      Pr{let w ← runO o ae prm msg hasOPK kind good uk tk d true A; let c ← ($ᵗ Bool)}[
        YO o ae prm msg hasOPK kind uk tk d w c = true] +
      2⁻¹ * Pr{let w ← runO o ae prm msg hasOPK kind good uk tk d true A}[w.sPo.2.hit = true] := by
  have hL := run2_dist (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk)
    (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk) (fun _ => True)
    (toLogged o ae prm msg hasOPK kind)
    (fun _ _ _ _ _ => trivial)
    (fun q y _ => by rw [jr_logged_step])
    (fun x => (doneE x.1, x.2)) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1)
    (fun x => keyOf x.1) (fun _ _ => ⟨trivial, rfl⟩)
    (fun x => keyOf_eL o ae prm msg hasOPK kind x.1) (A.challenge uk none) A.post
    ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1))),
      ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t))) trivial
  have hO := run2_dist (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk)
    (compO o ae prm msg hasOPK kind good uk tk d true) (JInv o ae prm msg hasOPK kind valid tk)
    (toOdh o ae prm msg hasOPK kind d (H := odhH o ae prm msg hasOPK kind uk tk d))
    (fun q y hy z hz => jinv_step o ae prm msg hasOPK kind valid h.ecValid tk hlr _ q y hy z hz)
    (fun q y hy => jr_odh_step o ae prm msg hasOPK kind valid good h.agreeGood hDG h.deriveReturns
      uk tk d hik hspk q y hy)
    (fun x => (doneE x.1, x.2)) (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1)
    (fun x => keyOf x.1.1) (fun _ hx => ⟨hx, rfl⟩)
    (fun x => keyOf_odh o ae prm msg hasOPK kind x.1) (A.challenge uk none) A.post
    ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1))),
      ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t)))
    (jinv_init o ae prm msg hasOPK kind valid tk.spk.1 uk tk huk)
  rw [toLogged_init] at hL
  rw [toOdh_init] at hO
  rw [pe_coin_swap, pe_coin_swap, ← EvalDistEq.prEvent_eq hL, ← EvalDistEq.prEvent_eq hL,
    ← EvalDistEq.prEvent_eq hO, ← EvalDistEq.prEvent_eq hO, ← EvalDistEq.prEvent_eq hO,
    prEvent_map, prEvent_map, prEvent_map, prEvent_map, prEvent_map]
  have hinv := run2_mem_inv (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk)
    (fun y => JInv o ae prm msg hasOPK kind valid tk y ∧ PInv o ae prm msg hasOPK kind y ∧
      QInv o ae prm msg hasOPK kind valid tk.spk.1 y)
    (fun q y hy z hz => ⟨jinv_step o ae prm msg hasOPK kind valid h.ecValid tk hlr _ q y hy.1 z hz,
      pinv_step o ae prm msg hasOPK kind tk _ q y hy.2.1 z hz,
      qinv_step o ae prm msg hasOPK kind valid tk hlr _ q y hy z hz⟩)
    (fun x => (doneE x.1, x.2)) (fun _ hy => hy) (fun x => keyOf x.1) (A.challenge uk none) A.post
    _ ⟨jinv_init o ae prm msg hasOPK kind valid tk.spk.1 uk tk huk,
      pinv_init o ae prm msg hasOPK kind tk.spk.1 uk,
      ⟨fun ts hts => by simp [initE] at hts, fun _ _ _ _ h => by simp [AliceAt, initE] at h,
        fun _ _ _ _ h => by simp [AliceAt, initE] at h, fun ts hts => by simp [initE] at hts⟩⟩
  have hfr := run2_mem_post (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk)
    (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) (A.challenge uk none) A.post
    ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1))),
      ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t)))
    (fun s y => Frame o ae prm msg hasOPK kind (doneE s.1, s.2) y)
    (fun s oa z hz => frame_stage o ae prm msg hasOPK kind tk _ oa _ rfl z hz)
  have key : ∀ c : Bool,
      Pr{let w ← runJ o ae prm msg hasOPK kind uk tk A}[
        XL o ae prm msg hasOPK kind tk (Run2.map (toLogged o ae prm msg hasOPK kind) w) c = true] =
      Pr{let w ← runJ o ae prm msg hasOPK kind uk tk A}[YO o ae prm msg hasOPK kind uk tk d
        (Run2.map (toOdh o ae prm msg hasOPK kind d (H := odhH o ae prm msg hasOPK kind uk tk d))
          w) c = true] +
      Pr{let w ← runJ o ae prm msg hasOPK kind uk tk A}[c = true ∧ w.sPo.2.2.1.hit = true] := by
    intro c
    rw [SymbolicRoot.prEvent_split _ _ (fun w => w.sPo.2.2.1.hit = true), add_comm]
    congr 1
    · refine SymbolicRoot.prEvent_congr_supp _ _ _ fun w hw => ?_
      obtain ⟨⟨-, hPC, hQC⟩, ⟨-, hPP, hQP⟩⟩ := hinv w hw
      obtain ⟨-, hc, -, -, hh⟩ := hfr w hw
      have := score_eq (uk := uk) (d := d) o ae prm msg hasOPK kind valid shape good cipher h tk
        hlr w.sCh w.sPo hPC hQC hPP hQP hc hh w.b w.guess c
      rcases hhit : w.sPo.2.2.1.hit
      · have e := this.1 hhit
        change scoreL o ae prm msg hasOPK kind tk w.b w.guess w.sCh w.sPo c = true ∧ ¬false = true ↔
          scoreO o ae prm msg hasOPK kind uk tk d w.b w.guess w.sCh w.sPo c = true
        rw [e]; simp
      · change scoreL o ae prm msg hasOPK kind tk w.b w.guess w.sCh w.sPo c = true ∧
            ¬true = true ↔ scoreO o ae prm msg hasOPK kind uk tk d w.b w.guess w.sCh w.sPo c = true
        simp [scoreO, hhit]
    · refine SymbolicRoot.prEvent_congr_supp _ _ _ fun w hw => ?_
      obtain ⟨⟨-, hPC, hQC⟩, ⟨-, hPP, hQP⟩⟩ := hinv w hw
      obtain ⟨-, hc, -, -, hh⟩ := hfr w hw
      have := score_eq (uk := uk) (d := d) o ae prm msg hasOPK kind valid shape good cipher h tk
        hlr w.sCh w.sPo hPC hQC hPP hQP hc hh w.b w.guess c
      rcases hhit : w.sPo.2.2.1.hit
      · simp
      · change scoreL o ae prm msg hasOPK kind tk w.b w.guess w.sCh w.sPo c = true ∧
          true = true ↔ c = true ∧ true = true
        rw [this.2 hhit]
  rw [key false, key true]
  have h0 : Pr{let w ← runJ o ae prm msg hasOPK kind uk tk A}[false = true ∧
      w.sPo.2.2.1.hit = true] = 0 := by simp
  have h1 : Pr{let w ← runJ o ae prm msg hasOPK kind uk tk A}[true = true ∧
      w.sPo.2.2.1.hit = true] = Pr{let w ← runJ o ae prm msg hasOPK kind uk tk A}[
        (Run2.map (toOdh o ae prm msg hasOPK kind d (H := odhH o ae prm msg hasOPK kind uk tk d))
          w).sPo.2.hit = true] := by
    simp only [true_and]; rfl
  rw [h0, h1]
  ring

/-- The indistinguishability experiment of the Diffie-Hellman notion as the setup draws, both
stages of the logged scheme and the coin. -/
theorem indistExp_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .dh A}[b = true] = prEvent (do
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let spk ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind ikB
      let w ← runL o ae prm msg hasOPK kind (ukOf msg ikA ikB) ⟨ikB, spk, σ, lr⟩ A
      let c ← ($ᵗ Bool)
      pure (XL o ae prm msg hasOPK kind ⟨ikB, spk, σ, lr⟩ w c = true)) := by
  unfold indistGoodExp loggedRun
  rw [simRun_logged, runNF_eq_run2]
  have hs : (loggedHooks o ae prm msg hasOPK kind (decide (Notion.dh = .pq))).setup.run
      (⟨none, []⟩ : UAKELog t) = (fun a => (a, (⟨none, []⟩ : UAKELog t))) <$> uakeSetup o msg kind
          :=
    liftM_run_st _ _
  simp only [hs, uakeSetup, map_bind, bind_map_left, bind_assoc, map_pure, pure_bind]
  rfl

/-- `odhRed₆` under a game: the setup draws, both stages of the composed handler, the coin, and
the output with the final game state. -/
theorem odhRed₆_run (Jg : GameImpl t) (bpub : t.Pub) (g₀ : GODHState t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (simulateQ (AEAD.withUnif Jg) ((odhRed₆ o ae prm msg hasOPK kind A).run bpub)).run g₀ = (do
      let dummy ← o.ecKeys
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC bpub)
      let lr ← lastResortDraw o kind ikB
      let w ← run2 (compI (prm := prm) Jg (odhHooks o ae prm msg hasOPK kind (ukOf msg ikA ikB)
          ⟨ikB, (bpub, dummy.2), σ, lr⟩) ⟨ikB, (bpub, dummy.2), σ, lr⟩)
          ((initE (ukOf msg ikA ikB), RedState.init), g₀)
          (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1)
          (A.challenge (ukOf msg ikA ikB) none) A.post
      let c ← ($ᵗ Bool)
      pure ((if sigBad kind (⟨ikB, (bpub, dummy.2), σ, lr⟩ : BobLT t) w.sCh.1.1 then c
        else simOutcome (tagPartnering prm (odhHooks o ae prm msg hasOPK kind (ukOf msg ikA ikB)
          ⟨ikB, (bpub, dummy.2), σ, lr⟩)) ⟨crOf w.sCh.1.1, w.sCh.1.1, ⟨ikB, (bpub, dummy.2), σ, lr⟩,
            w.sPo.1.1, w.b, w.guess⟩ true c), w.sPo.2)) := by
  unfold odhRed₆
  simp only [simulateQ_bind, StateT.run_bind]
  have hl : ∀ {α : Type} (x : ProbComp α) (g : GODHState t),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GODHSpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left]
  refine bind_congr fun dummy => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun σ => bind_congr fun lr => ?_
  rw [simRun_comp (H := odhHooks o ae prm msg hasOPK kind ⟨ikA, ikB.1, msg⟩
    ⟨ikB, (bpub, dummy.2), σ, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, (bpub, dummy.2), σ, lr⟩)
    (hsetup := rfl)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, hl, map_bind, bind_assoc]
  rfl

/-- `GenODH` for `odhRed₆`: the game's key pair, the reduction's setup draws, both stages of the
composed handler, the coin, and the score with the game's mark. -/
theorem odhExp₆_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (real : Bool) :
    Pr{let b ← GenODHExp o good (odhRed₆ o ae prm msg hasOPK kind A) real}[b = true] =
      prEvent (do
        let b ← o.ecKeys
        let dummy ← o.ecKeys
        let ikA ← o.ecKeys
        let ikB ← o.ecKeys
        let σ ← o.sign ikB.2 (o.encodeEC b.1)
        let lr ← lastResortDraw o kind ikB
        let w ← runO o ae prm msg hasOPK kind good (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 real
          A
        let c ← ($ᵗ Bool)
        pure (YO o ae prm msg hasOPK kind (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 w c = true))
            := by
  unfold GenODHExp
  simp only [odhRed₆_run, map_bind, bind_assoc, pure_bind, map_pure]
  rfl

/-- The mass of the game's mark in the world `real` of `GenODH` for `odhRed₆`. -/
noncomputable def hitProb (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (real : Bool) : ℝ≥0∞ :=
  Pr{let b ← o.ecKeys; let z ← (simulateQ (AEAD.withUnif (godhImpl o good b real))
    ((odhRed₆ o ae prm msg hasOPK kind A).run b.1)).run ⟨[], none, false⟩}[z.2.hit = true]

theorem hitProb_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (real : Bool) :
    hitProb o ae prm msg hasOPK kind good A real = prEvent (do
        let b ← o.ecKeys
        let dummy ← o.ecKeys
        let ikA ← o.ecKeys
        let ikB ← o.ecKeys
        let σ ← o.sign ikB.2 (o.encodeEC b.1)
        let lr ← lastResortDraw o kind ikB
        let w ← runO o ae prm msg hasOPK kind good (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 real
          A
        pure (w.sPo.2.hit = true)) := by
  unfold hitProb
  simp only [odhRed₆_run, map_bind, bind_assoc, pure_bind, map_pure]
  refine Experiments.pe_congr _ _ _ fun b => Experiments.pe_congr _ _ _ fun dummy =>
    Experiments.pe_congr _ _ _ fun ikA => Experiments.pe_congr _ _ _ fun ikB =>
    Experiments.pe_congr _ _ _ fun σ => Experiments.pe_congr _ _ _ fun lr =>
    Experiments.pe_congr _ _ _ fun w => ?_
  exact Experiments.pe_const _ _

/-- A pointwise affine identity of the continuations survives a common draw. -/
theorem pe_lin {α : Type} (mx : ProbComp α) (F G H : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (F a) = prEvent (G a) + 2⁻¹ * prEvent (H a)) :
    prEvent (mx >>= F) = prEvent (mx >>= G) + 2⁻¹ * prEvent (mx >>= H) := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    MeasureTheory.lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx h),
    MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]

/-- **The real identity.** The score of the indistinguishability experiment of the
Diffie-Hellman notion has the probability that `odhRed₆` wins the real `GenODH` game, plus half
the mass of the game's mark. -/
theorem real_eq (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .dh A}[b = true] =
      Pr{let b ← GenODHExp o good (odhRed₆ o ae prm msg hasOPK kind A) true}[b = true] +
        2⁻¹ * hitProb o ae prm msg hasOPK kind good A true := by
  rw [indistExp_eq, odhExp₆_eq, hitProb_eq]
  -- move the signed prekey draw to the front, then add the placeholder draw
  rw [Experiments.pe_congr _ _ _ fun ikA => prEvent_bind_bind_swap _ _ _,
    prEvent_bind_bind_swap]
  rw [← Experiments.pe_congr _ (fun _ => _) _ fun b => Experiments.pe_const o.ecKeys _]
  refine pe_lin _ _ _ _ fun b hb => pe_lin _ _ _ _ fun dummy _ => pe_lin _ _ _ _ fun ikA hA =>
    pe_lin _ _ _ _ fun ikB hB => pe_lin _ _ _ _ fun σ _ => pe_lin _ _ _ _ fun lr hlr => ?_
  have hlr' := (SigBad.lastResortDraw_mem o kind ikB lr hlr).1
  have := real_run_eq o ae prm msg hasOPK kind valid good shape cipher h hDG (ukOf msg ikA ikB)
    ⟨ikB, b, σ, lr⟩ dummy.2 (h.ecValid _ hA) (h.ecValid _ hB) (h.ecValid _ hb)
    (fun pq σ' hl => hlr' pq σ' hl) A
  simp only [bind_pure_comp] at this ⊢
  exact this

end RealRun

section Frozen

variable {t : Types} [DecidableEq t.Bytes] [SampleableType t.Key] (o : Ops t)
  (good : t.Bytes → Prop)

/-- The challenge oracle of `GenODH` whose keys are drawn by `KDf` from the derived keys. -/
def chalF (b : EC t) (KDf : Keys t → ProbComp (Keys t)) (c : GChallenge t) :
    StateT (GODHState t) ProbComp (Option (GChalOut t)) := do
  let st ← get
  if st.chal.isSome then pure none
  else do
    let (g, e) ← (o.aliceDraw c.pk : ProbComp _)
    match g, e with
    | .ok a, .ok (ss, ct) =>
        match Forge.chalInp o good b c a ss with
        | none => pure none
        | some inp =>
            match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
            | .error _ => pure none
            | .ok kr => do
                let keys ← (KDf kr : ProbComp (Keys t))
                set { st with chal := some inp, hit := decide (inp ∈ st.log) }
                pure (some ⟨a.1, ct, ss, keys⟩)
    | _, _ => pure none

/-- The oracles of `GenODH` whose challenge keys are drawn by `KDf`. -/
def godhF (b : EC t) (KDf : Keys t → ProbComp (Keys t)) : GameImpl t := fun q =>
  match q with
  | .inl T => godhImpl o good b true (.inl T)
  | .inr c => chalF o good b KDf c

theorem godhImpl_eq_F (b : EC t) (real : Bool) :
    godhImpl o good b real = godhF o good b (fun kr => if real then pure kr else keysDist t) := by
  funext q
  rcases q with T | c
  · cases real <;> rfl
  · cases real <;> rfl

/-- The game's mark: the value of `hit` once the challenge is set. -/
def gm (g : GODHState t) : Option Bool := g.chal.map fun _ => g.hit

/-- Without a challenge, `hit` is `false`. -/
def HInvG (g : GODHState t) : Prop := g.chal = none → g.hit = false

theorem gm_none {g : GODHState t} : gm g = none ↔ g.chal = none := by
  unfold gm; cases g.chal <;> simp

theorem chalF_run (b : EC t) (KDf : Keys t → ProbComp (Keys t)) (c : GChallenge t)
    (g : GODHState t) (hg : g.chal = none) :
    (chalF o good b KDf c).run g = (o.aliceDraw c.pk >>= fun z =>
      match z.1, z.2 with
      | .ok a, .ok (ss, ct) =>
          match Forge.chalInp o good b c a ss with
          | none => pure (none, g)
          | some inp =>
              match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
              | .error _ => pure (none, g)
              | .ok kr => (fun keys => (some ⟨a.1, ct, ss, keys⟩,
                  { g with chal := some inp, hit := decide (inp ∈ g.log) })) <$> KDf kr
      | _, _ => pure (none, g)) := by
  simp only [chalF, hg, StateT.run_bind, StateT.run_get, pure_bind, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩ <;> try rfl
  simp only
  rcases Forge.chalInp o good b c a ss with _ | inp
  · rfl
  · simp only
    rcases o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with _ | kr
    · rfl
    · simp [StateT.run_bind, StateT.run_set, StateT.run_lift]

/-- A derivation query keeps the challenge and the mark. -/
theorem derive_keeps (b : EC t) (T : GTemplate t) (g : GODHState t) :
    ∀ z ∈ support ((godhImpl o good b true (.inl T)).run g),
      z.2.chal = g.chal ∧ z.2.hit = g.hit := by
  intro z hz
  simp only [godhImpl, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp at hz; rw [hz]; exact ⟨rfl, rfl⟩
  · split at hz
    · simp at hz; rw [hz]; exact ⟨rfl, rfl⟩
    · split at hz
      · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
        split at hz <;> simp at hz <;> rw [hz] <;> exact ⟨rfl, rfl⟩
      · split at hz <;> simp at hz <;> rw [hz] <;> exact ⟨rfl, rfl⟩

/-- Every query keeps `HInvG` and a set mark. -/
theorem gq_keep (b : EC t) (KDf : Keys t → ProbComp (Keys t))
    (q : (GODHSpec t).Domain) (g : GODHState t) (hg : HInvG g) :
    ∀ z ∈ support ((AEAD.withUnif (godhF o good b KDf) q).run g),
      HInvG z.2 ∧ ∀ w, gm g = some w → gm z.2 = some w := by
  intro z hz
  rcases q with u | T | c
  · rw [Forge.withUnif_inl_run, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨hg, fun _ h => h⟩
  · obtain ⟨h1, h2⟩ := derive_keeps o good b T g z hz
    exact ⟨fun hc => by rw [h2]; exact hg (h1 ▸ hc), fun w h => by
      simp only [gm, h1, h2] at h ⊢; exact h⟩
  · change z ∈ support ((chalF o good b KDf c).run g) at hz
    rcases hc : g.chal with _ | km
    · rw [chalF_run o good b KDf c g hc] at hz
      refine ⟨?_, fun w h => by simp [gm, hc] at h⟩
      obtain ⟨y, -, hz⟩ := support_bind_exists hz
      rcases y with ⟨_ | a, _ | ⟨ss, ct⟩⟩
      · rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hg
      · rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hg
      · rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hg
      dsimp only at hz
      split at hz
      · rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hg
      · split at hz
        · rw [support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hg
        · rw [support_map] at hz
          obtain ⟨_, _, rfl⟩ := hz
          intro h; simp at h
    · have : (chalF o good b KDf c).run g = pure (none, g) := by
        simp [chalF, hc, StateT.run_bind]
      rw [this] at hz
      simp at hz; rw [hz]; exact ⟨hg, fun _ h => h⟩

/-- Off the mark, a query of the two games gives the same probability to every event that does
not read the answer once the challenge is set. -/
theorem gq_cmp (b : EC t) (KDf₁ KDf₂ : Keys t → ProbComp (Keys t))
    (q : (GODHSpec t).Domain) (g : GODHState t) (hg : g.chal = none)
    (E : (GODHSpec t).Range q × GODHState t → Prop)
    (hE : ∀ inp : KM t, (∀ y, E (y, { g with chal := some inp, hit := decide (inp ∈ g.log) })) ∨
      ∀ y, ¬E (y, { g with chal := some inp, hit := decide (inp ∈ g.log) })) :
    Pr{let z ← (AEAD.withUnif (godhF o good b KDf₁) q).run g}[E z] =
      Pr{let z ← (AEAD.withUnif (godhF o good b KDf₂) q).run g}[E z] := by
  rcases q with u | T | c
  · rw [Forge.withUnif_inl_run, Forge.withUnif_inl_run]
  · rfl
  · change Pr{let z ← (chalF o good b KDf₁ c).run g}[E z] =
      Pr{let z ← (chalF o good b KDf₂ c).run g}[E z]
    rw [chalF_run o good b KDf₁ c g hg, chalF_run o good b KDf₂ c g hg]
    refine prEvent_bind_congr _ _ _ _ _ fun z => ?_
    rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩ <;> try rfl
    dsimp only
    rcases Forge.chalInp o good b c a ss with _ | inp
    · rfl
    dsimp only
    rcases o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with _ | kr
    · rfl
    dsimp only
    rw [prEvent_map, prEvent_map]
    rcases hE inp with hall | hnone
    · rw [prEvent_congr _ _ (fun _ => True) fun x => iff_true_intro (hall _),
        prEvent_congr _ _ (fun _ => True) fun x => iff_true_intro (hall _),
        prEvent_true_eq_one, prEvent_true_eq_one]
    · rw [prEvent_eq_zero_of_forall_not _ _ fun k hk => hnone _ hk,
        prEvent_eq_zero_of_forall_not _ _ fun k hk => hnone _ hk]

theorem gq_inv (b : EC t) (KDf : Keys t → ProbComp (Keys t)) :
    ∀ (q : (GODHSpec t).Domain) (g : GODHState t), HInvG g →
      ∀ z ∈ support ((AEAD.withUnif (godhF o good b KDf) q).run g), HInvG z.2 :=
  fun q g hg z hz => (gq_keep o good b KDf q g hg z hz).1

theorem gq_frozen (b : EC t) (KDf : Keys t → ProbComp (Keys t)) :
    ∀ (q : (GODHSpec t).Domain) (g : GODHState t) (w : Bool), HInvG g → gm g = some w →
      ∀ z ∈ support ((AEAD.withUnif (godhF o good b KDf) q).run g), gm z.2 = some w :=
  fun q g w hg hw z hz => (gq_keep o good b KDf q g hg z hz).2 w hw

theorem gm_set (g : GODHState t) (inp : KM t) :
    gm { g with chal := some inp, hit := decide (inp ∈ g.log) } = some (decide (inp ∈ g.log)) :=
  rfl

/-- **The two games agree while the mark is unset.** -/
theorem gsim_agree {α : Type} (b : EC t) (KDf₁ KDf₂ : Keys t → ProbComp (Keys t))
    (oa : OracleComp (GODHSpec t) α) (g : GODHState t) (hg : HInvG g)
    (p : α × GODHState t → Prop) :
    Pr{let z ← (simulateQ (AEAD.withUnif (godhF o good b KDf₁)) oa).run g}[
        p z ∧ ¬z.2.chal ≠ none] =
      Pr{let z ← (simulateQ (AEAD.withUnif (godhF o good b KDf₂)) oa).run g}[
        p z ∧ ¬z.2.chal ≠ none] :=
  untilBad_inv _ _ HInvG (fun g => g.chal ≠ none) (gq_inv o good b KDf₁) (gq_inv o good b KDf₂)
    (fun q s _ hs E => gq_cmp o good b KDf₁ KDf₂ q s (not_not.1 hs) _ fun inp =>
      Or.inr fun y h => h.2 (by simp))
    (fun q s hs hb z hz => by
      have := gq_frozen o good b KDf₁ q s s.hit hs (by
        rcases hc : s.chal with _ | km
        · exact absurd hc hb
        · simp [gm, hc]) z hz
      intro hn; simp [gm, hn] at this)
    (fun q s hs hb z hz => by
      have := gq_frozen o good b KDf₂ q s s.hit hs (by
        rcases hc : s.chal with _ | km
        · exact absurd hc hb
        · simp [gm, hc]) z hz
      intro hn; simp [gm, hn] at this)
    oa g hg p

/-- **The two games put the same mass on each final mark.** -/
theorem gsim_mark {α : Type} (b : EC t) (KDf₁ KDf₂ : Keys t → ProbComp (Keys t))
    (oa : OracleComp (GODHSpec t) α) (g : GODHState t) (hg : HInvG g) (v : Bool) :
    Pr{let z ← (simulateQ (AEAD.withUnif (godhF o good b KDf₁)) oa).run g}[gm z.2 = some v] =
      Pr{let z ← (simulateQ (AEAD.withUnif (godhF o good b KDf₂)) oa).run g}[gm z.2 = some v] :=
  prEvent_simulateQ_frozen_eq _ _ HInvG gm (gq_inv o good b KDf₁) (gq_inv o good b KDf₂)
    (fun q s w hs hw => gq_frozen o good b KDf₁ q s w hs hw)
    (fun q s w hs hw => gq_frozen o good b KDf₂ q s w hs hw)
    (fun q s _ hs E => gq_cmp o good b KDf₁ KDf₂ q s (gm_none.1 hs) _ fun inp =>
      Or.inr fun y h => by rw [gm_set] at h; exact absurd h.2 (by simp))
    (fun q s _ hs w => gq_cmp o good b KDf₁ KDf₂ q s (gm_none.1 hs) _ fun inp => by
      by_cases hw : decide (inp ∈ s.log) = w
      · exact Or.inl fun y => by rw [gm_set, hw]
      · exact Or.inr fun y h => hw (by rw [gm_set] at h; exact Option.some_injective _ h))
    oa g hg v

end Frozen

section FrozenComp

variable {t : Types} {Msg C : Type} [DecidableEq Msg] [DecidableEq t.Bytes] [SampleableType t.Key]
  (o : Ops t) (good : t.Bytes → Prop) {prm : UParams t} {R η τ : Type}

theorem cq_keep (b : EC t) (KDf : Keys t → ProbComp (Keys t))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (GODHSpec t)))) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : (AKE.UAKE.Env (uakeSim prm H) × R) × GODHState t)
    (hx : HInvG x.2) :
    ∀ z ∈ support (((compI (prm := prm) (godhF o good b KDf) H tk) q).run x),
      HInvG z.2.2 ∧ ∀ w, gm x.2 = some w → gm z.2.2 = some w := by
  intro z hz
  rcases x with ⟨⟨e, r⟩, g⟩
  rcases q with u | op
  · rw [compI_inl_run, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨hx, fun _ h => h⟩
  · rw [compI_inr_run, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have := simulateQ_run_preserves_inv_of_query _
      (fun g' => HInvG g' ∧ ∀ w, gm g = some w → gm g' = some w)
      (fun q' g' h' z' hz' => ⟨gq_inv o good b KDf q' g' h'.1 z' hz',
        fun w hw => gq_frozen o good b KDf q' g' w h'.1 (h'.2 w hw) z' hz'⟩) _ g
      ⟨hx, fun _ h => h⟩ y hy
    exact this

theorem cq_cmp (b : EC t) (KDf₁ KDf₂ : Keys t → ProbComp (Keys t))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (GODHSpec t)))) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : (AKE.UAKE.Env (uakeSim prm H) × R) × GODHState t)
    (hx : HInvG x.2) (hn : gm x.2 = none) :
    (∀ E : (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)).Range q ×
        ((AKE.UAKE.Env (uakeSim prm H) × R) × GODHState t) → Prop,
      Pr{let z ← ((compI (prm := prm) (godhF o good b KDf₁) H tk) q).run x}[
          E z ∧ gm z.2.2 = none] =
        Pr{let z ← ((compI (prm := prm) (godhF o good b KDf₂) H tk) q).run x}[
          E z ∧ gm z.2.2 = none]) ∧
    ∀ w, Pr{let z ← ((compI (prm := prm) (godhF o good b KDf₁) H tk) q).run x}[gm z.2.2 = some w] =
      Pr{let z ← ((compI (prm := prm) (godhF o good b KDf₂) H tk) q).run x}[gm z.2.2 = some w] := by
  rcases x with ⟨⟨e, r⟩, g⟩
  rcases q with u | op
  · rw [compI_inl_run, compI_inl_run]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · simp only [compI_inr_run, prEvent_map]
    refine ⟨fun E => ?_, fun w => ?_⟩
    · have := gsim_agree o good b KDf₁ KDf₂ ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        ((AKE.UAKE.opImpl (uakeSim prm H) tk op).run e).run r) g hx
        (fun y => E (y.1.1, (y.1.2, y.2)))
      simp only [ne_eq, not_not] at this
      simp only [Function.comp_def, gm_none]
      exact this
    · have := gsim_mark o good b KDf₁ KDf₂ ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        ((AKE.UAKE.opImpl (uakeSim prm H) tk op).run e).run r) g hx w
      simpa only [Function.comp_def] using this

end FrozenComp

section HitFrozen

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (good : t.Bytes → Prop)

/-- On every run of `odhRed₆` under either game, `hit` holds exactly when the mark is `true`. -/
theorem hit_iff_gm (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (real : Bool)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let w ← runO o ae prm msg hasOPK kind good uk tk d real A}[w.sPo.2.hit = true] =
      Pr{let w ← runO o ae prm msg hasOPK kind good uk tk d real A}[gm w.sPo.2 = some true] := by
  refine SymbolicRoot.prEvent_congr_supp _ _ _ fun w hw => ?_
  have hinv := run2_mem_inv (compO o ae prm msg hasOPK kind good uk tk d real)
    (fun x => HInvG x.2) (fun q x hx z hz => by
      simp only [compO, godhImpl_eq_F] at hz
      exact (cq_keep o good _ _ _ _ q x hx z hz).1)
    (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun _ h => h) (fun x => keyOf x.1.1)
    (A.challenge uk none) A.post _ (fun h => rfl) w hw
  have h2 := hinv.2
  unfold HInvG at h2
  unfold gm
  rcases hc : w.sPo.2.chal with _ | km
  · simp [h2 hc]
  · simp

/-- The run of `odhRed₆` under the game of the world `real`, with the game's key distribution. -/
theorem runO_eq_F (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (real : Bool)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    runO o ae prm msg hasOPK kind good uk tk d real A =
      run2 (compI (prm := prm) (godhF o good tk.spk
          (fun kr => if real then pure kr else keysDist t))
          (odhH o ae prm msg hasOPK kind uk tk d) (scrubSpk d tk))
        (((initE uk : AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d))),
          RedState.init), (⟨[], none, false⟩ : GODHState t))
        (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) (A.challenge uk none)
        A.post := by
  simp only [runO, compO, godhImpl_eq_F]

theorem runO_mark (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (v : Bool) :
    Pr{let w ← runO o ae prm msg hasOPK kind good uk tk d true A}[gm w.sPo.2 = some v] =
      Pr{let w ← runO o ae prm msg hasOPK kind good uk tk d false A}[gm w.sPo.2 = some v] := by
  rw [runO_eq_F, runO_eq_F]
  exact run2_mark
    (compI (prm := prm) (godhF o good tk.spk (fun kr => if true then pure kr else keysDist t))
      (odhH o ae prm msg hasOPK kind uk tk d) (scrubSpk d tk))
    (compI (prm := prm) (godhF o good tk.spk (fun kr => if false then pure kr else keysDist t))
      (odhH o ae prm msg hasOPK kind uk tk d) (scrubSpk d tk))
    (fun x => HInvG x.2) (fun x => gm x.2)
    (fun q x hx z hz => (cq_keep o good _ _ _ _ q x hx z hz).1)
    (fun q x hx z hz => (cq_keep o good _ _ _ _ q x hx z hz).1)
    (fun q x w hx hw z hz => (cq_keep o good _ _ _ _ q x hx z hz).2 w hw)
    (fun q x w hx hw z hz => (cq_keep o good _ _ _ _ q x hx z hz).2 w hw)
    (fun q x hx hn E => (cq_cmp o good _ _ _ _ _ q x hx hn).1 E)
    (fun q x hx hn w => (cq_cmp o good _ _ _ _ _ q x hx hn).2 w)
    (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun _ h => h) (fun _ => rfl) (fun x => keyOf x.1.1)
    (A.challenge uk none) A.post _ (fun _ => rfl) v

/-- **The frozen mark.** The game's mark has the same mass in both worlds of `GenODH` for
`odhRed₆`. -/
theorem hitProb_frozen (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    hitProb o ae prm msg hasOPK kind good A true = hitProb o ae prm msg hasOPK kind good A false :=
        by
  rw [hitProb_eq, hitProb_eq]
  refine Experiments.pe_congr _ _ _ fun b => Experiments.pe_congr _ _ _ fun dummy =>
    Experiments.pe_congr _ _ _ fun ikA => Experiments.pe_congr _ _ _ fun ikB =>
    Experiments.pe_congr _ _ _ fun σ => Experiments.pe_congr _ _ _ fun lr => ?_
  simp only [bind_pure_comp]
  rw [hit_iff_gm, hit_iff_gm, runO_mark]

end HitFrozen

section Final

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (valid : EC t → Prop)
  (good : t.Bytes → Prop)

/-- A pointwise linear inequality of the continuations survives a common draw. -/
theorem pe_lin_le {α : Type} (mx : ProbComp α) (F G H : α → ProbComp Prop) (a b c : ℝ≥0∞)
    (h : ∀ x ∈ support mx, a * prEvent (F x) ≤ b * prEvent (G x) + c * prEvent (H x)) :
    a * prEvent (mx >>= F) ≤ b * prEvent (mx >>= G) + c * prEvent (mx >>= H) := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
    ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
    ← MeasureTheory.lintegral_const_mul _ Measurable.of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono_ae (ae_evalDist_of_forall_mem_support mx h)

/-- The mass off the game's mark in the ideal game. -/
noncomputable def offHit (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    ℝ≥0∞ := prEvent (do
  let b ← o.ecKeys
  let dummy ← o.ecKeys
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let σ ← o.sign ikB.2 (o.encodeEC b.1)
  let lr ← lastResortDraw o kind ikB
  let w ← runO o ae prm msg hasOPK kind good (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 false A
  pure (w.sPo.2.hit = false))

/-- The charged mass in the ideal game. -/
noncomputable def chargedM (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    ℝ≥0∞ := prEvent (do
  let b ← o.ecKeys
  let dummy ← o.ecKeys
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let σ ← o.sign ikB.2 (o.encodeEC b.1)
  let lr ← lastResortDraw o kind ikB
  let w ← runG o ae prm msg hasOPK kind (godhImpl o good b false) (ukOf msg ikA ikB)
    ⟨ikB, b, σ, lr⟩ dummy.2 A
  pure (NqE o ae prm msg hasOPK kind w.sPo.1.1))

/-- **The terminal.** In the ideal game, four times the probability that `odhRed₆` wins is within
twice the charged mass of twice the mass off the game's mark. -/
theorem ideal_ineq (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    4 * Pr{let b ← GenODHExp o good (odhRed₆ o ae prm msg hasOPK kind A) false}[b = true] ≤
        2 * offHit o ae prm msg hasOPK kind good A + 2 * chargedM o ae prm msg hasOPK kind good A ∧
      2 * offHit o ae prm msg hasOPK kind good A ≤
        4 * Pr{let b ← GenODHExp o good (odhRed₆ o ae prm msg hasOPK kind A) false}[b = true] +
          2 * chargedM o ae prm msg hasOPK kind good A := by
  rw [odhExp₆_eq]
  unfold offHit chargedM
  constructor
  · refine pe_lin_le _ _ _ _ _ _ _ fun b hb => pe_lin_le _ _ _ _ _ _ _ fun dummy _ =>
      pe_lin_le _ _ _ _ _ _ _ fun ikA hA => pe_lin_le _ _ _ _ _ _ _ fun ikB hB =>
      pe_lin_le _ _ _ _ _ _ _ fun σ _ => pe_lin_le _ _ _ _ _ _ _ fun lr hlr => ?_
    have hlr' := (SigBad.lastResortDraw_mem o kind ikB lr hlr).1
    exact (tok_ineq o ae prm msg hasOPK kind valid good (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2
      (h.ecValid _ hA) (h.ecValid _ hB) (h.ecValid _ hb) (fun pq σ' hl => hlr' pq σ' hl) A shape
      cipher h hDG).1
  · refine pe_lin_le _ _ _ _ _ _ _ fun b hb => pe_lin_le _ _ _ _ _ _ _ fun dummy _ =>
      pe_lin_le _ _ _ _ _ _ _ fun ikA hA => pe_lin_le _ _ _ _ _ _ _ fun ikB hB =>
      pe_lin_le _ _ _ _ _ _ _ fun σ _ => pe_lin_le _ _ _ _ _ _ _ fun lr hlr => ?_
    have hlr' := (SigBad.lastResortDraw_mem o kind ikB lr hlr).1
    exact (tok_ineq o ae prm msg hasOPK kind valid good (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2
      (h.ecValid _ hA) (h.ecValid _ hB) (h.ecValid _ hb) (fun pq σ' hl => hlr' pq σ' hl) A shape
      cipher h hDG).2

/-- Pointwise complementary continuations stay complementary after a common draw. -/
theorem pe_add_one {α : Type} (mx : ProbComp α) (F G : α → ProbComp Prop)
    (h : ∀ x ∈ support mx, prEvent (F x) + prEvent (G x) = 1) :
    prEvent (mx >>= F) + prEvent (mx >>= G) = 1 := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
    MeasureTheory.lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx h),
    MeasureTheory.lintegral_one, ← prEvent_true_eq_evalDist_apply_univ]
  exact prEvent_true_eq_one mx

theorem off_add_hit (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    offHit o ae prm msg hasOPK kind good A + hitProb o ae prm msg hasOPK kind good A false = 1 := by
  rw [hitProb_eq]
  unfold offHit
  refine pe_add_one _ _ _ fun b _ => pe_add_one _ _ _ fun dummy _ => pe_add_one _ _ _ fun ikA _ =>
    pe_add_one _ _ _ fun ikB _ => pe_add_one _ _ _ fun σ _ => pe_add_one _ _ _ fun lr _ =>
    pe_add_one _ _ _ fun w _ => ?_
  rw [prEvent_pure_prop, prEvent_pure_prop]
  cases w.sPo.2.hit <;> simp

theorem toReal_lin {a b c : ℝ≥0∞} (x y z : ℝ≥0∞) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hy : y ≠ ⊤)
    (hz : z ≠ ⊤) (h : a * x ≤ b * y + c * z) :
    a.toReal * x.toReal ≤ b.toReal * y.toReal + c.toReal * z.toReal := by
  have h1 : b * y + c * z ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hb hy, ENNReal.mul_ne_top
      hc hz⟩
  have := ENNReal.toReal_mono h1 h
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hb hy) (ENNReal.mul_ne_top hc hz),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at this

/-- **The indistinguishability bound of the Diffie-Hellman notion** (the statement of
`indistGood_le_dh`). -/
theorem indistGood_le_dh_aux (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDecGood : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    indistGoodAdvantage o ae prm msg hasOPK kind .dh A ≤
      genODHAdvantage o good (odhRed₆ o ae prm msg hasOPK kind A) +
        AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .dh A) := by
  have eR := real_eq o ae prm msg hasOPK kind valid good shape cipher h hDecGood A
  have eH := hitProb_frozen o ae prm msg hasOPK kind good A
  have eV := off_add_hit o ae prm msg hasOPK kind good A
  obtain ⟨i1, i2⟩ := ideal_ineq o ae prm msg hasOPK kind valid good shape cipher h hDecGood A
  have eN := nq_le_ctxt o ae prm msg hasOPK kind valid good shape cipher h hDecGood A
  rw [eH] at eR
  unfold indistGoodAdvantage genODHAdvantage AEAD.INT_CTXT_D_Advantage
  set pR := Pr{let b ← GenODHExp o good (odhRed₆ o ae prm msg hasOPK kind A) true}[b = true]
  set pI := Pr{let b ← GenODHExp o good (odhRed₆ o ae prm msg hasOPK kind A) false}[b = true]
  set H := hitProb o ae prm msg hasOPK kind good A false
  set V := offHit o ae prm msg hasOPK kind good A
  set N := chargedM o ae prm msg hasOPK kind good A
  set E := Pr{let x ← AEAD.INT_CTXT_D_Game ae (aeRed₆ o ae prm msg hasOPK kind .dh A)}[x = true]
  have hH : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← eV]; exact le_add_self)
  have hV : V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← eV]; exact le_self_add)
  have hN : N ≠ ⊤ := ne_top_of_le_ne_top (prEvent_ne_top _) eN
  have hpR : pR ≠ ⊤ := prEvent_ne_top _
  have hpI : pI ≠ ⊤ := prEvent_ne_top _
  have r1 : (Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .dh A}[b = true]).toReal =
      pR.toReal + 2⁻¹ * H.toReal := by
    rw [eR, ENNReal.toReal_add hpR (ENNReal.mul_ne_top (by simp) hH), ENNReal.toReal_mul]
    simp
  have r2 : V.toReal + H.toReal = 1 := by
    rw [← ENNReal.toReal_add hV hH, eV]; simp
  have r3 := toReal_lin _ _ _ (by simp) (by simp) hV hN i1
  have r4 := toReal_lin _ _ _ (by simp) (by simp) hpI hN i2
  have r5 : N.toReal ≤ E.toReal := ENNReal.toReal_mono (prEvent_ne_top _) eN
  have r6 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  simp only [ENNReal.toReal_ofNat] at r3 r4
  rw [r1]
  have hab := le_abs_self (pR.toReal - pI.toReal)
  have hab' := neg_abs_le (pR.toReal - pI.toReal)
  rw [abs_le]
  constructor <;> linarith

/-- **UAKE security, Diffie-Hellman bound** (the statement of `uakeInitiator_secure_dh`): the sum
of the bounds of the hops. -/
theorem uakeInitiator_secure_dh_aux (shape : PQ t → Prop) (cipher : t.CT → Prop) (εdh : ℝ)
    (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed o ae prm msg hasOPK kind .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage o good (odhRed₅ o ae prm msg hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .dh A)
      + genODHAdvantage o good (odhRed₆ o ae prm msg hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .dh A) := by
  have h1 := Erasure.partneredAdvantage_le_bad_add_good_aux o ae prm msg hasOPK kind .dh A
  have h2 := Union.badProb_dh_le_aux o ae prm msg hasOPK kind A
  have h3 := SigBad.sigBadProb_le_aux o ae prm msg hasOPK kind valid h.ecValid h.signReturns
    h.encodeSeparated .dh A
  have h4 := PreHit.preHitProb_le_aux o ae prm msg hasOPK kind valid shape good cipher h.toModelReqs
    εdh h.agreeUnpredictable A β hβ
  have h5 := Split.goodAdvantage_le_forge_add_indist_aux o ae prm msg hasOPK kind .dh A
  have h6 := Forge.forgeGood_le_dh_aux o ae prm msg hasOPK kind valid shape good cipher
    h.toModelReqs h.decapsGood A
  have h7 := indistGood_le_dh_aux o ae prm msg hasOPK kind valid good shape cipher h.toModelReqs
    h.decapsGood A
  linarith

end Final

end

end DH.Indist

end Protocols.Models.PQXDHGen.UAKE
