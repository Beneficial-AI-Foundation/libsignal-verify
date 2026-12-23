/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Scores

/-!
# The forgery bound of the post-quantum notion

A view of Alice off the target path is masked (`fallback_masked`): her Kyber key was not drawn,
or it is not the last-resort key and every session of Bob that holds it opened after her attempt,
so `sigBad` or `collCh` holds. The invariant `TInv` of the slot-free worlds records the
publication of the live sessions, the clocks of the transcripts, and, for a view off the target
path, the reason of the fallback.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Forge

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot PQ.Scores

noncomputable section

section TInv

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

/-- The invariant of the slot-free worlds for the masks of the fallback path. -/
structure TInv (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
    PQState t) : Prop where
  /-- The transcripts of the sessions started before the clock. -/
  clk : ∀ ts ∈ x.1.tSessions, ∀ c, startTime ts.transcript = some c → c < x.1.clock
  /-- A live session has started. -/
  live : ∀ ts ∈ x.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Bool (Tag t)) = some pq →
    (startTime ts.transcript).isSome
  /-- The Kyber pair of a live session is drawn and published. -/
  pub : ∀ ts ∈ x.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Bool (Tag t)) = some pq →
    pq ∈ support o.pqKeys ∧ pq.1 ∈ x.2.published.map Prod.snd
  /-- Alice in `start` holds `uk` and has an empty transcript. -/
  start : ∀ uk', (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk' →
    uk' = uk ∧ x.1.challenge.transcript.entries = []
  /-- A view of Alice has a started transcript. -/
  vstart : ∀ uk' av enc g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc g) →
    (startTime x.1.challenge.transcript).isSome
  /-- Alice's transcript started before the clock. -/
  aclk : ∀ c, startTime x.1.challenge.transcript = some c → c < x.1.clock
  /-- A view on the target path has a target attempt. -/
  tgt : ∀ uk' av enc g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc g) → g.2.2 = true →
    x.2.dhA.isSome
  /-- A view off the target path: an undrawn Kyber key, or a key that is not the last-resort key
  and that every session holding it published after Alice's attempt. -/
  fb : ∀ uk' av enc g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc g) → g.2.2 = false →
    (∀ pq ∈ support o.pqKeys, pq.1 ≠ av.params.kyber) ∨
    ((∀ pq σ, tk.lr = some (pq, σ) → pq.1 ≠ av.params.kyber) ∧
      ∃ c, startTime x.1.challenge.transcript = some c ∧
        ∀ ts ∈ x.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Bool (Tag t)) = some pq →
          pq.1 = av.params.kyber → ∃ c', startTime ts.transcript = some c' ∧ c < c')

theorem tinv_init : TInv o ae prm hasOPK kind keysMode ed uk tk (initE uk, PQState.init t) where
  clk ts hts := by simp [initE] at hts
  live ts hts := by simp [initE] at hts
  pub ts hts := by simp [initE] at hts
  start uk' h := by
    simp only [initE] at h
    cases h
    exact ⟨rfl, rfl⟩
  vstart uk' av enc g h := by rcases h with h | h <;> cases h
  aclk c hc := by simp [initE, startTime] at hc
  tgt uk' av enc g h := by rcases h with h | h <;> cases h
  fb uk' av enc g h := by rcases h with h | h <;> cases h

/-- **An opening keeps the invariant.** -/
theorem tinv_open (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (e : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk))) (s : PQState t)
    (hx : TInv o ae prm hasOPK kind keysMode ed uk tk (e, s)) (a)
    (ha : a ∈ support (((recipient prm (HM o ae prm hasOPK kind keysMode ed uk tk)).init tk).run
      s)) :
    TInv o ae prm hasOPK kind keysMode ed uk tk
      ((openNext prm (HM o ae prm hasOPK kind keysMode ed uk tk) e a.1).2, a.2) := by
  rcases init_mem o ae prm hasOPK kind keysMode ed none false false none uk tk s a ha with
    ⟨h1, h2⟩ | ⟨r, hr, h2, hnone, hsome⟩
  · -- a dead session
    rw [h2]
    rcases a with ⟨a1, a2⟩
    simp only at h1
    subst h1
    simp only [openNext, AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      AKE.UAKE.recordOpt]
    refine ⟨?_, ?_, ?_, hx.start, hx.vstart, hx.aclk, hx.tgt, ?_⟩
    · intro ts hts c hc
      rcases List.mem_append.1 hts with hts | hts
      · exact hx.clk ts hts c hc
      · simp only [List.mem_singleton] at hts; subst hts; simp [startTime] at hc
    · intro ts hts pq hpq
      rcases List.mem_append.1 hts with hts | hts
      · exact hx.live ts hts pq hpq
      · simp only [List.mem_singleton] at hts; subst hts; simp [bobPair] at hpq
    · intro ts hts pq hpq
      rcases List.mem_append.1 hts with hts | hts
      · exact hx.pub ts hts pq hpq
      · simp only [List.mem_singleton] at hts; subst hts; simp [bobPair] at hpq
    · intro uk' av enc g hst hg
      rcases hx.fb uk' av enc g hst hg with h | ⟨hl, c, hc, hts⟩
      · exact Or.inl h
      · refine Or.inr ⟨hl, c, hc, fun ts hts' pq hpq hk => ?_⟩
        rcases List.mem_append.1 hts' with hts' | hts'
        · exact hts ts hts' pq hpq hk
        · simp only [List.mem_singleton] at hts'; subst hts'; simp [bobPair] at hpq
  · have hro := openAt_mem o hasOPK kind none none tk hlr (fun p hp => by cases hp) s.opens r hr
    rw [h2]
    rcases hr1 : r.1 with _ | sess
    · rw [hnone hr1]
      simp only [openNext, AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
        AKE.UAKE.recordOpt]
      have hpub : (afterOpenP s r).published = s.published := by simp [afterOpenP, hr1]
      refine ⟨?_, ?_, ?_, hx.start, hx.vstart, hx.aclk, hx.tgt, ?_⟩
      · intro ts hts c hc
        rcases List.mem_append.1 hts with hts | hts
        · exact hx.clk ts hts c hc
        · simp only [List.mem_singleton] at hts; subst hts; simp [startTime] at hc
      · intro ts hts pq hpq
        rcases List.mem_append.1 hts with hts | hts
        · exact hx.live ts hts pq hpq
        · simp only [List.mem_singleton] at hts; subst hts; simp [bobPair] at hpq
      · intro ts hts pq hpq
        rw [hpub]
        rcases List.mem_append.1 hts with hts | hts
        · exact hx.pub ts hts pq hpq
        · simp only [List.mem_singleton] at hts; subst hts; simp [bobPair] at hpq
      · intro uk' av enc g hst hg
        rcases hx.fb uk' av enc g hst hg with h | ⟨hl, c, hc, hts⟩
        · exact Or.inl h
        · refine Or.inr ⟨hl, c, hc, fun ts hts' pq hpq hk => ?_⟩
          rcases List.mem_append.1 hts' with hts' | hts'
          · exact hts ts hts' pq hpq hk
          · simp only [List.mem_singleton] at hts'; subst hts'; simp [bobPair] at hpq
    · obtain ⟨σ, hz1⟩ := hsome sess hr1
      rw [hz1]
      obtain ⟨hsq, -, -, -⟩ := hro sess hr1
      simp only [openNext, AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
        AKE.UAKE.recordOpt, AKE.UAKE.recordOne]
      have hpub : (afterOpenP s r).published = s.published ++ [(s.opens, sess.pq.1)] := by
        simp [afterOpenP, hr1]
      refine ⟨?_, ?_, ?_, hx.start, hx.vstart, fun c hc => Nat.lt_succ_of_lt (hx.aclk c hc),
        hx.tgt, ?_⟩
      · intro ts hts c hc
        rcases List.mem_append.1 hts with hts | hts
        · exact Nat.lt_succ_of_lt (hx.clk ts hts c hc)
        · simp only [List.mem_singleton] at hts; subst hts
          simp only [startTime, List.nil_append, List.head?_cons, Option.map_some,
            Option.some.injEq] at hc
          subst hc
          exact Nat.lt_succ_self _
      · intro ts hts pq hpq
        rcases List.mem_append.1 hts with hts | hts
        · exact hx.live ts hts pq hpq
        · simp only [List.mem_singleton] at hts; subst hts; simp [startTime]
      · intro ts hts pq hpq
        rw [hpub]
        rcases List.mem_append.1 hts with hts | hts
        · obtain ⟨h1, h2⟩ := hx.pub ts hts pq hpq
          exact ⟨h1, by simp only [List.map_append, List.mem_append]; exact Or.inl h2⟩
        · simp only [List.mem_singleton] at hts; subst hts
          simp only [bobPair, Option.some.injEq] at hpq
          subst hpq
          exact ⟨hsq, by simp⟩
      · intro uk' av enc g hst hg
        rcases hx.fb uk' av enc g hst hg with h | ⟨hl, c, hc, hts⟩
        · exact Or.inl h
        · refine Or.inr ⟨hl, c, hc, fun ts hts' pq hpq hk => ?_⟩
          rcases List.mem_append.1 hts' with hts' | hts'
          · exact hts ts hts' pq hpq hk
          · simp only [List.mem_singleton] at hts'; subst hts'
            refine ⟨e.clock, by simp [startTime], hx.aclk c hc⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
theorem startTime_app {W : Type} (tr : AKE.UAKE.Transcript W) (l : List (W × ℕ))
    (h : (startTime tr).isSome) : startTime (⟨tr.entries ++ l⟩ : AKE.UAKE.Transcript W) =
      startTime tr := by
  rcases htr : tr.entries with _ | ⟨a, as⟩
  · simp [startTime, htr] at h
  · simp [startTime, htr]

/-- **A step of Bob keeps the invariant.** -/
theorem tinv_bob
    (e : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk))) (s : PQState t)
    (hx : TInv o ae prm hasOPK kind keysMode ed uk tk (e, s)) (sid : ℕ)
    (ts : AKE.UAKE.TSession (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)))
    (w : UMsg t C) (hts : e.tSessions[sid]? = some ts) (a)
    (ha : a ∈ support (((recipient prm (HM o ae prm hasOPK kind keysMode ed uk tk)).step ts.state
      w).run s)) :
    TInv o ae prm hasOPK kind keysMode ed uk tk
      ((tNext prm (HM o ae prm hasOPK kind keysMode ed uk tk) e sid ts w a.1).2, a.2) := by
  obtain ⟨hr, f1, f2, -, f4, -, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed none false false
    none uk tk _ w s a ha
  have htsm : ts ∈ e.tSessions := List.mem_of_getElem? hts
  rcases hr with hr | ⟨tk', sess, hh, bv, g, w', hst, hr⟩
  · rcases a with ⟨a1, a2⟩
    simp only at hr
    subst hr
    simp only [tNext]
    refine ⟨hx.clk, hx.live, ?_, hx.start, hx.vstart, hx.aclk, ?_, ?_⟩
    · intro ts' hts' pq hpq
      simp only at f4 ⊢
      rw [f4]; exact hx.pub ts' hts' pq hpq
    · intro uk' av enc g hs hg
      simp only at f2 ⊢
      rw [f2]; exact hx.tgt uk' av enc g hs hg
    · exact hx.fb
  · rcases a with ⟨a1, a2⟩
    simp only at hr
    subst hr
    have hpair : bobPair (ts.state : BobState t Bool (Tag t)) = some sess.pq := by rw [hst]; rfl
    have hstart := hx.live ts htsm sess.pq hpair
    simp only [tNext, AKE.UAKE.recordOne]
    have hstart' : startTime (⟨ts.transcript.entries ++ [(w, e.clock)] ++ [(w', e.clock + 1)]⟩ :
        AKE.UAKE.Transcript (UMsg t C)) = startTime ts.transcript := by
      rw [List.append_assoc]; exact startTime_app _ _ hstart
    have hmem : ∀ ts'' ∈ e.tSessions.set sid ⟨BobState.done tk' sess hh bv g,
        ⟨ts.transcript.entries ++ [(w, e.clock)] ++ [(w', e.clock + 1)]⟩,
        bobOut (BobState.done tk' sess hh bv g : BobState t Bool (Tag t)), ts.revealed⟩,
        ts'' ∈ e.tSessions ∨ (ts''.state = BobState.done tk' sess hh bv g ∧
          startTime ts''.transcript = startTime ts.transcript) := by
      intro ts'' h''
      rcases mem_set_or h'' with h'' | h''
      · exact Or.inl h''
      · subst h''; exact Or.inr ⟨rfl, hstart'⟩
    refine ⟨?_, ?_, ?_, hx.start, hx.vstart, fun c hc => by
      have := hx.aclk c hc; simp only at this ⊢; omega, ?_, ?_⟩
    · intro ts'' h'' c hc
      rcases hmem ts'' h'' with h'' | ⟨-, h2⟩
      · have := hx.clk ts'' h'' c hc; simp only at this ⊢; omega
      · rw [h2] at hc; have := hx.clk ts htsm c hc; simp only at this ⊢; omega
    · intro ts'' h'' pq hpq
      rcases hmem ts'' h'' with h'' | ⟨-, h2⟩
      · exact hx.live ts'' h'' pq hpq
      · rw [h2]; exact hstart
    · intro ts'' h'' pq hpq
      simp only at f4 ⊢
      rw [f4]
      rcases hmem ts'' h'' with h'' | ⟨h1, -⟩
      · exact hx.pub ts'' h'' pq hpq
      · rw [h1] at hpq
        simp only [bobPair, Option.some.injEq] at hpq
        subst hpq
        exact hx.pub ts htsm sess.pq hpair
    · intro uk' av enc g' hs hg
      simp only at f2 ⊢
      rw [f2]; exact hx.tgt uk' av enc g' hs hg
    · intro uk' av enc g' hs hg
      rcases hx.fb uk' av enc g' hs hg with h | ⟨hl, c, hc, hts'⟩
      · exact Or.inl h
      · refine Or.inr ⟨hl, c, hc, fun ts'' h'' pq hpq hk => ?_⟩
        rcases hmem ts'' h'' with h'' | ⟨h1, h2⟩
        · exact hts' ts'' h'' pq hpq hk
        · rw [h1] at hpq
          simp only [bobPair, Option.some.injEq] at hpq
          subst hpq
          rw [h2]
          exact hts' ts htsm sess.pq hpair hk

/-- **A reveal keeps the invariant.** -/
theorem tinv_reveal
    (e : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk))) (s : PQState t)
    (hx : TInv o ae prm hasOPK kind keysMode ed uk tk (e, s)) (sid : ℕ) :
    TInv o ae prm hasOPK kind keysMode ed uk tk
      ((revealNext prm (HM o ae prm hasOPK kind keysMode ed uk tk) e sid).2, s) := by
  unfold revealNext
  split
  · exact hx
  · rename_i ts hts
    split
    · exact hx
    · have htsm : ts ∈ e.tSessions := List.mem_of_getElem? hts
      have hmem : ∀ ts'' ∈ e.tSessions.set sid { ts with revealed := true },
          ts'' ∈ e.tSessions ∨ ts'' = { ts with revealed := true } := fun ts'' h'' =>
        mem_set_or h''
      refine ⟨?_, ?_, ?_, hx.start, hx.vstart, hx.aclk, hx.tgt, ?_⟩
      · intro ts'' h'' c hc
        rcases hmem ts'' h'' with h'' | h''
        · exact hx.clk ts'' h'' c hc
        · subst h''; exact hx.clk ts htsm c hc
      · intro ts'' h'' pq hpq
        rcases hmem ts'' h'' with h'' | h''
        · exact hx.live ts'' h'' pq hpq
        · subst h''; exact hx.live ts htsm pq hpq
      · intro ts'' h'' pq hpq
        rcases hmem ts'' h'' with h'' | h''
        · exact hx.pub ts'' h'' pq hpq
        · subst h''; exact hx.pub ts htsm pq hpq
      · intro uk' av enc g hs hg
        rcases hx.fb uk' av enc g hs hg with h | ⟨hl, c, hc, hts'⟩
        · exact Or.inl h
        · refine Or.inr ⟨hl, c, hc, fun ts'' h'' pq hpq hk => ?_⟩
          rcases hmem ts'' h'' with h'' | h''
          · exact hts' ts'' h'' pq hpq hk
          · subst h''; exact hts' ts htsm pq hpq hk

omit [DecidableEq C] in
/-- The outcomes of Alice's hook in the slot-free world. -/
theorem alice_cases (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) (y)
    (hy : y ∈ support (((HM o ae prm hasOPK kind keysMode ed uk tk).alice uk' B).run s)) :
    y.2.published = s.published ∧ (y.1 = none → y.2.dhA = s.dhA) ∧
      ∀ av enc g, y.1 = some (av, enc, g) → (g.2.2 = true → y.2.dhA.isSome) ∧
        (g.2.2 = false → (aliceEligible o prm uk' B && targetOk tk s B) = false ∧
          ∃ key rec, (key, enc) ∈ support (o.aliceDraw B.kyber) ∧
            aliceAccept o prm uk' B key enc = some (av, rec)) := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true,
    ↓reduceIte] at hy
  by_cases hg : (aliceEligible o prm uk' B && targetOk tk s B) = true
  · rw [if_pos hg] at hy
    obtain ⟨p1, -, -, -, p5, p6⟩ := tPath_mem o prm keysMode ed s.tgt uk' B s y hy
    refine ⟨p1, fun hn => (p5 hn).2, fun av enc g hy1 => ?_⟩
    obtain ⟨a, ss, ct, dA, e', ks, -, -, -, -, hg', -, hdA, -⟩ := p6 av enc g hy1
    subst hg'
    exact ⟨fun _ => by rw [hdA]; rfl, fun h' => by cases h'⟩
  · rw [if_neg hg] at hy
    have hg' : (aliceEligible o prm uk' B && targetOk tk s B) = false := Bool.eq_false_iff.2 hg
    rcases fbPath_mem o prm uk' B s y hy with ⟨hn, h2⟩ | ⟨key, enc, av, rec, hkd, hacc, rfl⟩
    · refine ⟨by rw [h2], fun _ => by rw [h2], fun av enc g hy1 => ?_⟩
      rw [hn] at hy1; cases hy1
    · refine ⟨rfl, (fun h' => by cases h'), fun av' enc' g hy1 => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hy1
      obtain ⟨rfl, rfl, rfl⟩ := hy1
      exact ⟨(fun h' => by cases h'), fun _ => ⟨hg', key, rec, hkd, hacc⟩⟩

/-- **A step of the challenge session keeps the invariant.** -/
theorem tinv_chal (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (e : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk))) (s : PQState t)
    (hx : TInv o ae prm hasOPK kind keysMode ed uk tk (e, s)) (w : UMsg t C) (a)
    (ha : a ∈ support (((initiator prm (HM o ae prm hasOPK kind keysMode ed uk tk)).step
      e.challenge.state w).run s)) :
    TInv o ae prm hasOPK kind keysMode ed uk tk
      ((chalNext prm (HM o ae prm hasOPK kind keysMode ed uk tk) e w a.1).2, a.2) := by
  rcases alice_step_mem o ae prm hasOPK kind keysMode ed none false false none uk tk _ w s a ha with
    ⟨h1, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨uk', av, enc, g, hst, hzz⟩
  · rcases a with ⟨a1, a2⟩
    simp only at h1 h2
    subst h1 h2
    exact hx
  · obtain ⟨hpub, hnone, hsome⟩ := alice_cases o ae prm hasOPK kind keysMode ed uk tk uk' B s y hy
    obtain ⟨huk', hent⟩ := hx.start uk' hst
    have hent' : e.challenge.transcript.entries = [] := hent
    rcases hres with ⟨hn, hz⟩ | ⟨av, enc, g, w', hy1, hz⟩
    · rw [hz]
      simp only [chalNext]
      refine ⟨hx.clk, hx.live, fun ts hts pq hpq => by rw [hpub]; exact hx.pub ts hts pq hpq,
        hx.start, hx.vstart, hx.aclk, ?_, ?_⟩
      · intro uk'' av enc g hs; rw [hst] at hs; rcases hs with hs | hs <;> cases hs
      · intro uk'' av enc g hs; rw [hst] at hs; rcases hs with hs | hs <;> cases hs
    · rw [hz]
      subst hw
      simp only [chalNext, AKE.UAKE.recordOne, hent', List.nil_append]
      obtain ⟨hT, hF⟩ := hsome av enc g hy1
      have hstart : startTime (⟨[(UMsg.bundle B, e.clock), (w', e.clock + 1)]⟩ :
          AKE.UAKE.Transcript (UMsg t C)) = some e.clock := rfl
      refine ⟨?_, hx.live, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ts hts c hc
        have := hx.clk ts hts c hc
        simp only at this ⊢
        omega
      · intro ts hts pq hpq
        rw [hpub]; exact hx.pub ts hts pq hpq
      · intro uk'' h'; cases h'
      · intro _ _ _ _ _; simp [startTime]
      · intro c hc
        simp only [startTime, List.singleton_append, List.head?_cons, Option.map_some,
          Option.some.injEq] at hc
        subst hc
        simp only
        omega
      · intro uk'' av' enc' g' hs hg
        rcases hs with hs | hs <;> cases hs
        exact hT hg
      · intro uk'' av' enc' g' hs hg
        rcases hs with hs | hs <;> cases hs
        obtain ⟨hguard, key, rec, hkd, hacc⟩ := hF hg
        have htry : aliceTry o prm uk' B key enc = .ok av := by
          unfold aliceAccept at hacc
          rcases ht : aliceTry o prm uk' B key enc with e' | av'' <;> rw [ht] at hacc
          · cases hacc
          · rcases enc with e'' | ⟨ss, ct⟩
            · cases hacc
            · simp only at hacc
              split at hacc
              · simp only [Option.some.injEq, Prod.mk.injEq] at hacc
                rw [hacc.1]
              · cases hacc
        obtain ⟨-, -, -, -, hky, -, -⟩ := SigBad.aliceTry_ok_facts o prm uk' B key enc av htry
        by_cases hsh : ∃ pq ∈ support o.pqKeys, pq.1 = av.params.kyber
        · obtain ⟨pq, hpq, hpk⟩ := hsh
          have hel := Eligible.aliceStep_ok_iff_eligible_aux o prm valid shape good cipher
            h.aliceDrawValid h.agreeGood h.agreeErrorPublic h.deriveReturns uk' (huk' ▸ huk) B pq
            (h.pqShape pq hpq) (by rw [← hky, hpk]) (key, enc) hkd
          rw [htry] at hel
          have hel' : aliceEligible o prm uk' B = true := by
            rw [← hel]; rfl
          rw [hel', Bool.true_and] at hguard
          simp only [targetOk, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hguard
          refine Or.inr ⟨fun pq' σ hl hk => ?_, e.clock, hstart, fun ts hts pq' hpq' hk => ?_⟩
          · have := hguard.2
            simp only [kyberPublished, hl, Option.any_some, decide_eq_false_iff_not] at this
            exact this (by rw [hk, hky])
          · exfalso
            apply hguard.1
            rw [← hky, ← hk]
            exact (hx.pub ts hts pq' hpq').2
        · push_neg at hsh
          exact Or.inl hsh
  · rcases a with ⟨a1, a2⟩
    simp only [Prod.mk.injEq] at hzz
    obtain ⟨rfl, rfl⟩ := hzz
    have hvs := hx.vstart uk' av enc g (Or.inl hst)
    simp only [chalNext, AKE.UAKE.recordOne]
    have hst' : startTime (⟨e.challenge.transcript.entries ++ [(w, e.clock)]⟩ :
        AKE.UAKE.Transcript (UMsg t C)) = startTime e.challenge.transcript :=
      startTime_app _ _ hvs
    refine ⟨?_, hx.live, hx.pub, ?_, ?_, ?_, ?_, ?_⟩
    · intro ts hts c hc
      have := hx.clk ts hts c hc
      simp only at this ⊢
      omega
    · intro uk'' h'; cases h'
    · intro _ _ _ _ _
      show (startTime (⟨e.challenge.transcript.entries ++ [(w, e.clock)]⟩ :
        AKE.UAKE.Transcript (UMsg t C))).isSome = true
      rw [hst']; exact hvs
    · intro c hc
      have hc' : startTime e.challenge.transcript = some c := by rw [← hst']; exact hc
      have := hx.aclk c hc'
      simp only at this ⊢
      omega
    · intro uk'' av' enc' g' hs hg
      rcases hs with hs | hs <;> cases hs
      exact hx.tgt uk' av enc g (Or.inl hst) hg
    · intro uk'' av' enc' g' hs hg
      rcases hs with hs | hs <;> cases hs
      rcases hx.fb uk' av enc g (Or.inl hst) hg with h' | ⟨hl, c, hc, hts⟩
      · exact Or.inl h'
      · exact Or.inr ⟨hl, c, by rw [hst']; exact hc, hts⟩

/-- **Every step keeps the invariant.** -/
theorem tinv_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hx : TInv o ae prm hasOPK kind keysMode ed uk tk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) tk)
      q).run x)) : TInv o ae prm hasOPK kind keysMode ed uk tk z.2 := by
  rcases x with ⟨e, s⟩
  rcases q with u | op
  · rw [flatImpl_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hx
  rw [flatImpl_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
    exact tinv_open o ae prm hasOPK kind keysMode ed uk tk hlr e s hx a ha
  · rw [opImpl_stepT_run] at hz
    rcases hts : e.tSessions[sid]? with _ | ts <;> simp only [hts] at hz
    · rw [Invariants.mem_flat_pure _ _ _ hz]; exact hx
    · rcases hk : ts.key with _ | k <;> simp only [hk] at hz
      · obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
        exact tinv_bob o ae prm hasOPK kind keysMode ed uk tk e s hx sid ts w hts a ha
      · rw [Invariants.mem_flat_pure _ _ _ hz]; exact hx
  · rw [opImpl_revealT_run] at hz
    rw [Invariants.mem_flat_pure _ _ _ hz]
    exact tinv_reveal o ae prm hasOPK kind keysMode ed uk tk e s hx sid
  · rw [opImpl_stepChallenge_run] at hz
    by_cases hd : e.challengeDone = true
    · simp only [hd, ↓reduceIte] at hz
      rw [Invariants.mem_flat_pure _ _ _ hz]; exact hx
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hz
      obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
      exact tinv_chal o ae prm hasOPK kind keysMode ed uk tk valid shape good cipher h huk
          e s hx w a
        ha

/-- **The fallback path is masked.** A view of Alice without a successful target attempt has
`sigBad` or the collision of the challenge stage. -/
theorem fallback_masked (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hx : TInv o ae prm hasOPK kind keysMode ed uk tk x)
    (hv : (aliceView (x.1.challenge.state : AliceState t Msg (Tag t))).isSome)
    (hT : x.2.dhA = none) : sigBad kind tk x.1 = true ∨ collCh kind x.1 = true := by
  obtain ⟨av, hav⟩ := Option.isSome_iff_exists.1 hv
  have hst : ∃ uk' enc g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc g ∨
      (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc g) := by
    rcases hs : (x.1.challenge.state : AliceState t Msg (Tag t)) with uk' | ⟨uk', av', enc, g⟩ |
      ⟨uk', av', enc, g⟩ <;> rw [hs] at hav <;> simp [aliceView] at hav
    · subst hav; exact ⟨uk', enc, g, Or.inl rfl⟩
    · subst hav; exact ⟨uk', enc, g, Or.inr rfl⟩
  obtain ⟨uk', enc, g, hs⟩ := hst
  have hg : g.2.2 = false := by
    by_contra hg
    have := hx.tgt uk' av enc g hs (by simpa using hg)
    rw [hT] at this; cases this
  have hsig : ∀ hk : kyberPublished kind tk (sessionKybers x.1) av.params.kyber = false,
      sigBad kind tk x.1 = true := by
    intro hk
    simp only [sigBad, hav, hk, Bool.and_false, Bool.not_false]
  have hmemS : ∀ pk, pk ∈ sessionKybers x.1 → ∃ ts ∈ x.1.tSessions, ∃ pq,
      bobPair (ts.state : BobState t Bool (Tag t)) = some pq ∧ pq.1 = pk := by
    intro pk hpk
    simp only [sessionKybers, List.mem_filterMap, Option.map_eq_some_iff] at hpk
    obtain ⟨ts, hts, pq, hpq, rfl⟩ := hpk
    exact ⟨ts, hts, pq, hpq, rfl⟩
  rcases hx.fb uk' av enc g hs hg with hns | ⟨hl, c, hc, hlate⟩
  · left
    apply hsig
    cases kind
    · simp only [kyberPublished, decide_eq_false_iff_not]
      intro hm
      obtain ⟨ts, hts, pq, hpq, hpk⟩ := hmemS _ hm
      exact hns pq (hx.pub ts hts pq hpq).1 hpk
    · simp only [kyberPublished]
      rcases hlr' : tk.lr with _ | ⟨pq, σ⟩
      · rfl
      · simp only [Option.any_some, decide_eq_false_iff_not]
        exact hns pq (hlr pq σ hlr')
  · cases kind
    · by_cases hm : av.params.kyber ∈ sessionKybers x.1
      · right
        obtain ⟨ts, hts, pq, hpq, hpk⟩ := hmemS _ hm
        obtain ⟨c', hc', hlt⟩ := hlate ts hts pq hpq hpk
        simp only [collCh, decide_true, Bool.true_and, Bool.or_eq_true]
        right
        simp only [predicted, hav, hc, List.any_eq_true]
        refine ⟨ts, hts, ?_⟩
        simp [hpq, hpk, hc', hlt]
      · left
        apply hsig
        simp [kyberPublished, hm]
    · left
      apply hsig
      simp only [kyberPublished]
      rcases hlr' : tk.lr with _ | ⟨pq, σ⟩
      · rfl
      · simp only [Option.any_some, decide_eq_false_iff_not]
        exact hl pq σ hlr'

theorem tinv_done (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
      PQState t) (hx : TInv o ae prm hasOPK kind keysMode ed uk tk x) :
    TInv o ae prm hasOPK kind keysMode ed uk tk (doneE x.1, x.2) :=
  ⟨hx.clk, hx.live, hx.pub, hx.start, hx.vstart, hx.aclk, hx.tgt, hx.fb⟩

/-- **A masked forgery fired the target path**: on a run of the slot-free world, the forgery score
of the challenge stage implies a successful target attempt. -/
theorem forge_T (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (π : AKE.UAKE.Partnering (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk))) (r)
    (hr : r ∈ support (runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po))
    (hF : F5 π kind tk r.sCh.1 = true) : TFired r.sPo.2 := by
  obtain ⟨hI, -⟩ := run2_inv _ (TInv o ae prm hasOPK kind keysMode ed uk tk)
    (fun q x hx z hz => tinv_step o ae prm hasOPK kind keysMode ed uk tk valid shape good
        cipher h huk
      hlr q x hx z hz) _ (tinv_init o ae prm hasOPK kind keysMode ed uk tk) _
    (fun x hx => tinv_done o ae prm hasOPK kind keysMode ed uk tk x hx) _ ch po r hr
  obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  have hdA' : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
  simp only [F5, simForge, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hF
  obtain ⟨⟨hK, -⟩, hsb, hcc⟩ := hF
  have hv : (aliceView (r.sCh.1.challenge.state : AliceState t Msg (Tag t))).isSome := by
    simp only [crOf, keyOf, Option.isSome_join] at hK
    rcases hs : (r.sCh.1.challenge.state : AliceState t Msg (Tag t)) with _ | _ | _ <;>
      simp_all [aliceOut, aliceView]
  unfold TFired
  rw [hdA']
  by_contra hn
  rcases fallback_masked o ae prm hasOPK kind keysMode ed uk tk hlr r.sCh hI hv
    (by simpa using hn) with h1 | h1
  · rw [hsb] at h1; cases h1
  · rw [hcc] at h1; cases h1

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
theorem offPath_keyed (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool) (s : PQState t) (z)
    (hz : z ∈ support ((offPath o p ss? noRec).run s)) : ∃ m, z.2.keyed = s.keyed ++ m := by
  unfold offPath at hz
  rcases ss? with e | v
  · simp only [StateT.run_bind, StateT.run_pure, pure_bind] at hz
    rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩ <;>
      simp only [hb] at hz
    · simp at hz; subst hz; exact ⟨[], by simp⟩
    · cases noRec
      · simp at hz; subst hz; exact ⟨[], by simp⟩
      · simp [StateT.run_bind, StateT.run_modify] at hz; subst hz; exact ⟨[], by simp⟩
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩ <;>
      simp only [hb] at hz
    · simp at hz; subst hz; exact ⟨_, rfl⟩
    · cases noRec
      · simp at hz; subst hz; exact ⟨_, rfl⟩
      · simp [StateT.run_bind, StateT.run_modify] at hz; subst hz; exact ⟨_, rfl⟩

omit [DecidableEq C] in
/-- The tags of Bob's hook: on the target path, the key material of Alice's secret; off it, a
decapsulated secret recorded under his Kyber key. The keyed history only grows. -/
theorem bobKeys_tags {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)} (tk' : BobLT t)
    (sess : BobSession t) (hh : Bool) (wi : Wire t) (s : PQState t) (y)
    (hy : y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk).bobKeys tk'
      sess hh wi).run s)) :
    (∃ m, y.2.keyed = s.keyed ++ m) ∧ ∀ bv g, y.1 = some (bv, g) →
      (g.2.2 = true ∧ ∃ rec, s.log.alice = some rec ∧ g.1 = mkKM g.2.1 rec.ss) ∨
      (g.2.2 = false ∧ (bv.params.kyber.1, g.1.2.2.2.2) ∈ y.2.keyed) := by
  simp only [pqCore] at hy
  rcases hp : bobPrefix o prm tk' sess wi with _ | _ | p <;> simp only [hp] at hy
  · simp at hy; subst hy; exact ⟨⟨[], by simp⟩, fun _ _ h => by cases h⟩
  · simp at hy; subst hy; exact ⟨⟨[], by simp⟩, fun _ _ h => by cases h⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hy
  · have hy0 : y ∈ support ((offPath o p (if (rt' && hh) = true then o.decaps p.kyber.2 p.ct
        else (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct) s.log.alice.isNone).run s) :=
      hy
    obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := offPath_mem o p _ _ s y hy0
    refine ⟨offPath_keyed o p _ _ s y hy0, fun bv g hy1 => Or.inr ?_⟩
    · obtain ⟨keys, v, -, -, hbv, hg2, hk, hv⟩ := h9 bv g hy1
      refine ⟨by rw [hg2], ?_⟩
      rw [hbv, hv]; exact hk
  · obtain ⟨-, -, -, -, -, hk, -, h8⟩ := tagPath_mem o keysMode p rec s y hy
    refine ⟨⟨[], by rw [hk]; simp⟩, fun bv g hy1 => Or.inl ?_⟩
    obtain ⟨dB, -, -, rfl⟩ := h8 bv g hy1
    exact ⟨rfl, rec, (tagOf_some htg).2.1, rfl⟩

omit [DecidableEq C] in
/-- A step of Bob that completes the session completes it with an outcome of his hook. -/
theorem bob_done_hook {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)}
    (st : BobState t Bool (Tag t)) (w : UMsg t C) (s : PQState t) (z)
    (hz : z ∈ support (((recipient prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk
      tk)).step st w).run s)) (tk' : BobLT t) (sess : BobSession t) (hh : Bool) (bv : BView t)
    (g : Tag t) (w' : UMsg t C) (hr : z.1 = .acceptAndSend (.done tk' sess hh bv g) w' true) :
    ∃ wi y, st = .awaiting tk' sess hh ∧ y ∈ support (((pqCore o ae prm hasOPK kind
        keysMode ed gs gi
      rt' pin' uk tk).bobKeys tk' sess hh wi).run s) ∧ y.1 = some (bv, g) ∧ z.2 = y.2 := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     simp at hz; subst hz; cases hr)
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  rcases hy1 : y.1 with _ | ⟨bv', g'⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    cases hr
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m <;> simp only [hd] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    cases hr
  rw [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  change z ∈ support (pure (_, y.2) : ProbComp _) at hz
  obtain rfl := (mem_support_pure_iff _ _).1 hz
  simp only [AKE.UAKE.Party.StepResult.acceptAndSend.injEq, BobState.done.injEq] at hr
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, -, -⟩ := hr
  exact ⟨wi, y, rfl, hy, hy1, rfl⟩

/-- The invariant of the tags of the slot-free worlds: Alice's target tag carries the key material
of her record and her Diffie-Hellman input; Bob's target tag carries the key material of Alice's
recorded secret; Bob's other tags carry a decapsulated secret recorded under his Kyber key. -/
structure PInv (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
    PQState t) : Prop where
  alice : ∀ uk' av enc g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc g) → g.2.2 = true →
    ∃ rec gt, x.2.log.alice = some rec ∧ g.1 = rec.km ∧ x.2.dhA = some g.2.1 ∧
      rec.km = mkKM g.2.1 rec.ss ∧ rec.pk = av.params.kyber ∧ x.2.tgt = some gt ∧ gt.eff = rec.ss
  fbA : ∀ uk' av enc g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc g) → g.2.2 = false →
    x.2.dhA = none
  bobT : ∀ ts ∈ x.1.tSessions, ∀ tk' s h bv g,
    (ts.state : BobState t Bool (Tag t)) = .done tk' s h bv g → g.2.2 = true →
    ∃ rec, x.2.log.alice = some rec ∧ g.1 = mkKM g.2.1 rec.ss
  bobF : ∀ ts ∈ x.1.tSessions, ∀ tk' s h bv g,
    (ts.state : BobState t Bool (Tag t)) = .done tk' s h bv g → g.2.2 = false →
    (bv.params.kyber.1, g.1.2.2.2.2) ∈ x.2.keyed

theorem pinv_init : PInv o ae prm hasOPK kind keysMode ed uk tk (initE uk, PQState.init t) where
  alice uk' av enc g h := by rcases h with h | h <;> cases h
  fbA uk' av enc g h := by rcases h with h | h <;> cases h
  bobT ts hts := by simp [initE] at hts
  bobF ts hts := by simp [initE] at hts

omit [DecidableEq C] in
/-- The tags of Alice's hook. -/
theorem alice_tags {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)} (uk' : AliceLT t Msg)
    (B : Bundle t) (s : PQState t) (y)
    (hy : y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk).alice uk'
      B).run s)) :
    y.2.keyed = s.keyed ∧ (y.1 = none → y.2.log.alice = s.log.alice) ∧
      (∀ av enc g, y.1 = some (av, enc, g) → g.2.2 = false → y.2.dhA = s.dhA) ∧
      ∀ av enc g, y.1 = some (av, enc, g) → g.2.2 = true → ∃ rec gt, y.2.log.alice = some rec ∧
        g.1 = rec.km ∧ y.2.dhA = some g.2.1 ∧ rec.km = mkKM g.2.1 rec.ss ∧
        rec.pk = av.params.kyber ∧ y.2.tgt = some gt ∧ gt.eff = rec.ss := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
  by_cases hg0 : (aliceEligible o prm uk' B &&
      (if gi then gateAt kind tk (gs.getD 0) s B else targetOk tk s B)) = true
  · rw [if_pos hg0] at hy
    obtain ⟨-, -, -, p4, p5, p6⟩ := tPath_mem o prm keysMode ed s.tgt uk' B s y hy
    refine ⟨p4, fun hn => by rw [(p5 hn).1], fun av enc g hy1 hg => ?_,
      fun av enc g hy1 hg => ?_⟩
    · obtain ⟨a, ss, ct, dA, e, ks, -, -, -, -, hgg, -⟩ := p6 av enc g hy1
      subst hgg; cases hg
    obtain ⟨a, ss, ct, dA, e, ks, -, -, -, -, hgg, hlog, hdA, htg, htry, -⟩ := p6 av enc g hy1
    obtain ⟨-, -, -, -, hky, -, -⟩ := SigBad.aliceTry_ok_facts _ prm uk' B _ _ av htry
    subst hgg
    refine ⟨⟨B.kyber, ct, e, aliceAD av, mkKM dA e⟩, ⟨ss, e⟩, by rw [hlog], rfl, hdA, rfl,
      hky.symm, htg, rfl⟩
  · rw [if_neg hg0] at hy
    rcases fbPath_mem o prm uk' B s y hy with ⟨hn, h2⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
    · refine ⟨by rw [h2], fun _ => by rw [h2], fun av enc g hy1 _ => ?_, fun av enc g hy1 _ => ?_⟩
      · rw [hn] at hy1; cases hy1
      · rw [hn] at hy1; cases hy1
    · refine ⟨rfl, (fun h' => by cases h'), fun _ _ _ _ _ => rfl, fun av' enc' g hy1 hg => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hy1
      obtain ⟨rfl, rfl, rfl⟩ := hy1
      cases hg

omit [DecidableEq C] in
theorem bob_keyed {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)}
    (st : BobState t Bool (Tag t)) (w : UMsg t C) (s : PQState t) (z)
    (hz : z ∈ support (((recipient prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk
      tk)).step st w).run s)) : ∃ m, z.2.keyed = s.keyed ++ m := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     simp at hz; subst hz; exact ⟨[], by simp⟩)
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  obtain ⟨m, hm⟩ := (bobKeys_tags o ae prm hasOPK kind keysMode ed uk tk tk₀ sess₀ hh₀ wi s y hy).1
  rcases hy1 : y.1 with _ | ⟨bv', g'⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨m, hm⟩
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m' <;> simp only [hd] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨m, hm⟩
  rw [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  change z ∈ support (pure (_, y.2) : ProbComp _) at hz
  obtain rfl := (mem_support_pure_iff _ _).1 hz
  exact ⟨m, hm⟩

/-- **Every step keeps the invariant of the tags**, on states with the hybrid invariant. -/
theorem pinv_step (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hH : HInv o ae prm hasOPK kind keysMode ed none false false none uk tk false x)
    (hx : PInv o ae prm hasOPK kind keysMode ed uk tk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) tk)
      q).run x)) : PInv o ae prm hasOPK kind keysMode ed uk tk z.2 := by
  rcases x with ⟨e, s⟩
  rcases q with u | op
  · rw [flatImpl_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hx
  rw [flatImpl_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
    have hst : a.2.log.alice = s.log.alice ∧ a.2.dhA = s.dhA ∧ a.2.tgt = s.tgt ∧
        a.2.keyed = s.keyed := by
      rcases init_mem o ae prm hasOPK kind keysMode ed none false false none uk tk s a ha with
        ⟨-, h2⟩ | ⟨r, -, h2, -⟩ <;> rw [h2] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hnew : ∀ tk' s' h bv g, (a.1.state : BobState t Bool (Tag t)) ≠ .done tk' s' h bv g := by
      intro tk' s' h bv g hd
      rcases Invariants.recipient_init_mem _ tk s a ha with h1 | ⟨sess, hh, σ, h1⟩ <;>
        rw [h1] at hd <;> cases hd
    obtain ⟨h1, h2, h3, h4⟩ := hst
    refine ⟨fun uk' av enc g hs hg => ?_, fun uk' av enc g hs hg => ?_,
      fun ts hts tk' s' h bv g hd hg => ?_, fun ts hts tk' s' h bv g hd hg => ?_⟩
    · simp only [h1, h2, h3]; exact hx.alice uk' av enc g hs hg
    · simp only [h2]; exact hx.fbA uk' av enc g hs hg
    · simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with hts | rfl
      · rw [h1]; exact hx.bobT ts hts tk' s' h bv g hd hg
      · exact absurd hd (hnew _ _ _ _ _)
    · simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with hts | rfl
      · rw [h4]; exact hx.bobF ts hts tk' s' h bv g hd hg
      · exact absurd hd (hnew _ _ _ _ _)
  · rw [opImpl_stepT_run] at hz
    rcases hts : e.tSessions[sid]? with _ | ts <;> simp only [hts] at hz
    · rw [Invariants.mem_flat_pure _ _ _ hz]; exact hx
    rcases hk : ts.key with _ | k <;> simp only [hk] at hz
    swap
    · rw [Invariants.mem_flat_pure _ _ _ hz]; exact hx
    obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
    have htsm : ts ∈ e.tSessions := List.mem_of_getElem? hts
    obtain ⟨hr, f1, f2, f3, -, -, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed none
        false false
      none uk tk _ w s a ha
    obtain ⟨m, hm⟩ := bob_keyed o ae prm hasOPK kind keysMode ed uk tk _ w s a ha
    have hkeep : ∀ p, p ∈ s.keyed → p ∈ a.2.keyed := fun p hp => by
      rw [hm]; exact List.mem_append_left _ hp
    rcases hr with hr | ⟨tk₁, sess, hh, bv₁, g₁, w', hst, hr⟩
    · rcases a with ⟨a1, a2⟩
      simp only at hr
      subst hr
      simp only [tNext]
      refine ⟨fun uk' av enc g hs hg => ?_, fun uk' av enc g hs hg => ?_,
        fun ts' hts' tk' s' h bv g hd hg => ?_, fun ts' hts' tk' s' h bv g hd hg => ?_⟩
      · simp only at f1 f2 f3 ⊢; rw [f1, f2, f3]; exact hx.alice uk' av enc g hs hg
      · simp only at f2 ⊢; rw [f2]; exact hx.fbA uk' av enc g hs hg
      · simp only at f1 ⊢; rw [f1]; exact hx.bobT ts' hts' tk' s' h bv g hd hg
      · exact hkeep _ (hx.bobF ts' hts' tk' s' h bv g hd hg)
    · obtain ⟨wi, y, -, hy, hy1, hya⟩ := bob_done_hook o ae prm hasOPK kind keysMode ed uk
        tk _ w s a
        ha tk₁ sess hh bv₁ g₁ w' hr
      have htags := (bobKeys_tags o ae prm hasOPK kind keysMode ed uk tk tk₁ sess hh wi s
          y hy).2 bv₁
        g₁ hy1
      rcases a with ⟨a1, a2⟩
      simp only at hr hya
      subst hr hya
      simp only [tNext, AKE.UAKE.recordOne]
      have hmem : ∀ ts'' ∈ e.tSessions.set sid ⟨BobState.done tk₁ sess hh bv₁ g₁,
          ⟨ts.transcript.entries ++ [(w, e.clock)] ++ [(w', e.clock + 1)]⟩,
          bobOut (BobState.done tk₁ sess hh bv₁ g₁ : BobState t Bool (Tag t)), ts.revealed⟩,
          ts'' ∈ e.tSessions ∨ ts''.state = BobState.done tk₁ sess hh bv₁ g₁ := by
        intro ts'' h''
        rcases mem_set_or h'' with h'' | h''
        · exact Or.inl h''
        · subst h''; exact Or.inr rfl
      refine ⟨fun uk' av enc g hs hg => ?_, fun uk' av enc g hs hg => ?_,
        fun ts' hts' tk' s' h bv g hd hg => ?_, fun ts' hts' tk' s' h bv g hd hg => ?_⟩
      · simp only at f1 f2 f3 ⊢; rw [f1, f2, f3]; exact hx.alice uk' av enc g hs hg
      · simp only at f2 ⊢; rw [f2]; exact hx.fbA uk' av enc g hs hg
      · simp only at f1 ⊢
        rw [f1]
        rcases hmem ts' hts' with h'' | h''
        · exact hx.bobT ts' h'' tk' s' h bv g hd hg
        · rw [h''] at hd
          injection hd with e1 e2 e3 e4 e5
          subst e5
          rcases htags with ⟨-, hT⟩ | ⟨hF, -⟩
          · exact hT
          · rw [hF] at hg; cases hg
      · rcases hmem ts' hts' with h'' | h''
        · exact hkeep _ (hx.bobF ts' h'' tk' s' h bv g hd hg)
        · rw [h''] at hd
          injection hd with e1 e2 e3 e4 e5
          subst e4 e5
          rcases htags with ⟨hT, -⟩ | ⟨-, hF⟩
          · rw [hT] at hg; cases hg
          · exact hF
  · rw [opImpl_revealT_run] at hz
    rw [Invariants.mem_flat_pure _ _ _ hz]
    unfold revealNext
    split
    · exact hx
    rename_i ts hts
    split
    · exact hx
    have htsm : ts ∈ e.tSessions := List.mem_of_getElem? hts
    have hmem : ∀ ts'' ∈ e.tSessions.set sid { ts with revealed := true },
        ts'' ∈ e.tSessions ∨ ts'' = { ts with revealed := true } := fun ts'' h'' => mem_set_or h''
    refine ⟨hx.alice, hx.fbA, fun ts' hts' => ?_, fun ts' hts' => ?_⟩
    · rcases hmem ts' hts' with h'' | rfl
      · exact hx.bobT ts' h''
      · exact hx.bobT ts htsm
    · rcases hmem ts' hts' with h'' | rfl
      · exact hx.bobF ts' h''
      · exact hx.bobF ts htsm
  · rw [opImpl_stepChallenge_run] at hz
    by_cases hd : e.challengeDone = true
    · simp only [hd, ↓reduceIte] at hz
      rw [Invariants.mem_flat_pure _ _ _ hz]; exact hx
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hz
    obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed none false false none uk tk _ w
        s a ha with
      ⟨h1, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨uk', av, enc, g, hst, hzz⟩
    · rcases a with ⟨a1, a2⟩
      simp only at h1 h2
      subst h1 h2
      exact hx
    · obtain ⟨-, hl0, hd0, -⟩ := hH.start uk' hst
      obtain ⟨hk, hnone, hfb, hsome⟩ := alice_tags o ae prm hasOPK kind keysMode ed uk tk
          uk' B s y hy
      have hbT : ∀ ts ∈ e.tSessions, ∀ tk' s' h bv g,
          (ts.state : BobState t Bool (Tag t)) = .done tk' s' h bv g → g.2.2 = true → False := by
        intro ts hts tk' s' h bv g hd hg
        obtain ⟨rec, hrec, -⟩ := hx.bobT ts hts tk' s' h bv g hd hg
        have : s.log.alice = none := hl0
        rw [this] at hrec; cases hrec
      rcases hres with ⟨hn, hz⟩ | ⟨av, enc, g, w', hy1, hz⟩
      · rw [hz]
        simp only [chalNext]
        refine ⟨fun uk'' av enc g hs => ?_, fun uk'' av enc g hs => ?_,
          fun ts hts tk' s' h bv g hd hg =>
          absurd hg (fun hg' => hbT ts hts tk' s' h bv g hd hg'),
          fun ts hts tk' s' h bv g hd hg => by rw [hk]; exact hx.bobF ts hts tk' s' h bv g hd hg⟩
        · rw [hst] at hs; rcases hs with hs | hs <;> cases hs
        · rw [hst] at hs; rcases hs with hs | hs <;> cases hs
      · rw [hz]
        simp only [chalNext]
        refine ⟨fun uk'' av' enc' g' hs hg => ?_, fun uk'' av' enc' g' hs hg => ?_,
          fun ts hts tk' s' h bv g hd hg =>
          absurd hg (fun hg' => hbT ts hts tk' s' h bv g hd hg'),
          fun ts hts tk' s' h bv g hd hg => by rw [hk]; exact hx.bobF ts hts tk' s' h bv g hd hg⟩
        · rcases hs with hs | hs <;> cases hs
          exact hsome av enc g hy1 hg
        · rcases hs with hs | hs <;> cases hs
          rw [hfb av enc g hy1 hg]; exact hd0
    · rcases a with ⟨a1, a2⟩
      simp only [Prod.mk.injEq] at hzz
      obtain ⟨rfl, rfl⟩ := hzz
      simp only [chalNext]
      refine ⟨fun uk'' av' enc' g' hs hg => ?_, fun uk'' av' enc' g' hs hg => ?_, hx.bobT, hx.bobF⟩
      · rcases hs with hs | hs <;> cases hs
        exact hx.alice uk' av enc g (Or.inl hst) hg
      · rcases hs with hs | hs <;> cases hs
        exact hx.fbA uk' av enc g (Or.inl hst) hg

/-- On a state with the invariant of the tags and a fired target path, partners on the tag are
partners on the key material. -/
theorem pinv_partner
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hx : PInv o ae prm hasOPK kind keysMode ed uk tk x) (hT : x.2.dhA.isSome) :
    ∀ ts ∈ x.1.tSessions, (tgP (HM o ae prm hasOPK kind keysMode ed uk tk)).partner
      x.1.challenge.state ts.state → (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)).partner
      x.1.challenge.state ts.state := by
  rintro ts hts ⟨uk', av, enc, g, tk', s', h', bv, g', ha, hb, hg, had⟩
  refine ⟨uk', av, enc, g, tk', s', h', bv, g', ha, hb, ?_, had⟩
  rcases hg2 : g.2.2 with _ | _
  · rw [hx.fbA uk' av enc g (Or.inr ha) hg2] at hT; cases hT
  obtain ⟨rec, gt, hrec, hg1, -, hkm, -⟩ := hx.alice uk' av enc g (Or.inr ha) hg2
  obtain ⟨rec', hrec', hg1'⟩ := hx.bobT ts hts tk' s' h' bv g' hb (by rw [← hg]; exact hg2)
  rw [hrec] at hrec'
  cases hrec'
  rw [hg1, hkm, hg1', ← hg]

/-- **The tag partners within the key-material partners**: on a run of the slot-free world, the
forgery score on the key material implies the forgery score on the tag. -/
theorem forge_partner (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (r) (hr : r ∈ support (runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk
        tk ch po))
    (hF : F5 (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind tk r.sCh.1 = true) :
    F5 (tgP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind tk r.sCh.1 = true := by
  have hTpo := forge_T o ae prm hasOPK kind keysMode ed uk tk valid shape good cipher h huk hlr ch
    po _ r hr hF
  have hinv := fun q x (hx : HInv o ae prm hasOPK kind keysMode ed none false false none uk tk false
      x ∧ PInv o ae prm hasOPK kind keysMode ed uk tk x) z hz =>
    And.intro (hinv_step (kd := keysDist t) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
        (kind := kind)
      (keysMode := keysMode) (ed := ed) (gs := none) (gi := false) (rawTrue := false) (pin := none)
      (uk := uk) (tk := tk) (gr := false) valid shape good cipher h huk hlr hlr1
      (fun h' => by cases h') (fun p' hp' => by cases hp') hed q x hx.1 z hz)
      (pinv_step o ae prm hasOPK kind keysMode ed uk tk q x hx.1 hx.2 z hz)
  obtain ⟨hIch, -⟩ := run2_inv _ _ hinv _ ⟨hinv_init, pinv_init o ae prm hasOPK kind
      keysMode ed uk tk⟩
    _ (fun x hx => ⟨hx.1.done, ⟨hx.2.alice, hx.2.fbA, hx.2.bobT, hx.2.bobF⟩⟩) _ ch po r hr
  obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  have hdA' : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
  have hT : r.sCh.2.dhA.isSome := by rw [← hdA']; exact hTpo
  have hP := pinv_partner o ae prm hasOPK kind keysMode ed uk tk r.sCh hIch.2 hT
  simp only [F5, simForge, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hF ⊢
  obtain ⟨⟨hK, hA⟩, hb⟩ := hF
  refine ⟨⟨hK, fun ⟨ts, hts, hk, hp, hti⟩ => hA ⟨ts, hts, hk, hP ts hts hp, hti⟩⟩, hb⟩

end TInv

section Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem keeps_log : Keeps (t := t) (Msg := Msg) (mapA (Prod.fst : Tag t → KM t))
    (mapB (fun _ : Bool => ()) (Prod.fst : Tag t → KM t)) where
  view st := by cases st <;> rfl
  out st := by cases st <;> rfl
  pair st := by rw [bobPair_mapB]

theorem partner_log (uk : AliceLT t Msg) (tk : BobLT t) (sa : AliceState t Msg (Tag t))
    (sb : BobState t Bool (Tag t)) :
    (tagPartnering prm (loggedHooks o ae prm msg hasOPK kind true)).partner
        (mapA Prod.fst sa) (mapB (fun _ => ()) Prod.fst sb) ↔
      (kmP (prm := prm) (realH o ae prm hasOPK kind uk tk)).partner sa sb := by
  simp only [tagPartnering, kmP]
  constructor
  · rintro ⟨uk', av, enc', tk', s', h', bv', g, ha, hb, had⟩
    rcases sa with uk₁ | ⟨uk₁, av₁, enc₁, g₁⟩ | ⟨uk₁, av₁, enc₁, g₁⟩ <;> simp [mapA] at ha
    rcases sb with _ | ⟨tk₂, s₂, h₂⟩ | ⟨tk₂, s₂, h₂, bv₂, g₂⟩ <;> simp [mapB] at hb
    injection ha with h1 h2 h3 h4
    injection hb with h5 h6 h7 h8 h9
    refine ⟨uk₁, av₁, enc₁, g₁, tk₂, s₂, h₂, bv₂, g₂, rfl, rfl, h4.trans h9.symm, ?_⟩
    rw [h2, had, ← h8]
  · rintro ⟨uk', av, enc', g, tk', s', h', bv', g', rfl, rfl, hg, had⟩
    exact ⟨uk', av, enc', tk', s', (), bv', g.1, rfl, by rw [hg]; rfl, had⟩

/-- The forgery experiment of the post-quantum notion as the setup draws and the logged challenge
stage. -/
theorem forgeExp_pq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) s.2)
           (A.challenge s.1 none)).run (initE s.1, (⟨none, []⟩ : UAKELog t))}[
        F5 (loggedPartnering o ae prm msg hasOPK kind true) kind s.2 z.2.1 = true] := by
  unfold forgeGoodExp
  rw [simChallenge_logged]
  have hs : ∀ b, (loggedHooks o ae prm msg hasOPK kind b).setup.run
      (⟨none, []⟩ : UAKELog t) = (fun a => (a, (⟨none, []⟩ : UAKELog t))) <$>
        uakeSetup o msg kind := fun b => Hybrids.liftM_run_st _ _
  simp only [chNF, hs, map_bind, bind_map_left, bind_assoc, map_pure, pure_bind, bind_pure_comp,
    Functor.map_map]
  rfl

/-- The real hybrid world maps to the logged scheme along a whole run of a stage. -/
theorem logged_real (uk : AliceLT t Msg) (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) :
    (fun z => (z.1, toLog o ae prm msg hasOPK kind uk tk z.2)) <$>
        (simulateQ (flatImpl (prm := prm) (realH o ae prm hasOPK kind uk tk) tk) oa).run
          (initE uk, PQState.init t) =
      (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk) oa).run
        (initE uk, (⟨none, []⟩ : UAKELog t)) :=
  Proj.proj_sim _ _ (fun _ => True) (toLog o ae prm msg hasOPK kind uk tk)
    (fun _ _ _ _ _ => trivial)
    (fun q x _ => logged_step o ae prm msg hasOPK kind uk tk q x) oa _ trivial

/-- **The forgery experiment is the masked forgery of the real hybrid world on a successful
target attempt.** -/
theorem forge_real (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F5 (kmP (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)) kind s.2 r.sCh.1 =
            true] := by
  rw [forgeExp_pq]
  refine prEvent_bind_congr_of_support _ _ _ fun s hs => ?_
  obtain ⟨hik, hlr, -⟩ := setup_mem o msg kind s hs
  refine Eq.symm (pe_const' _ _ _ fun c => ?_)
  rw [← logged_real o ae prm msg hasOPK kind s.1 s.2, prEvent_map]
  have hk := run2_ch (flatImpl (prm := prm) (realH o ae prm hasOPK kind s.1 s.2) s.2)
    (initE s.1, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1)
    (A.challenge s.1 none) A.post
    (fun z => F5 (loggedPartnering o ae prm msg hasOPK kind true) kind s.2
      (toLog o ae prm msg hasOPK kind s.1 s.2 z.2).1 = true)
  rw [← hk]
  unfold runH
  refine prEvent_congr_of_support _ _ _ fun r hr => ?_
  have hF : F5 (loggedPartnering o ae prm msg hasOPK kind true) kind s.2
      (toLog o ae prm msg hasOPK kind s.1 s.2 r.sCh).1 =
      F5 (kmP (prm := prm) (realH o ae prm hasOPK kind s.1 s.2)) kind s.2 r.sCh.1 :=
    F5_keeps keeps_log _ _ (fun sa sb => partner_log o ae prm msg hasOPK kind s.1 s.2 sa
        sb) kind s.2
      s.2 rfl rfl r.sCh.1
  rw [hF]
  exact ⟨fun hf => hf.2, fun hf => ⟨forge_T o ae prm hasOPK kind false (edC enc true) s.1 s.2 valid
    shape good cipher h (h.ecValid _ hik) hlr (A.challenge s.1 none) A.post _ r hr hf, hf⟩⟩

end Logged

end

end PQ.Forge

end Protocols.Models.PQXDHGen.UAKE
