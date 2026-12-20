/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.SigBad
import Protocols.Models.PQXDHGen.Security.Proofs.Union
import Protocols.ToVCVio.OracleComp.QueryTracking.Potential

/-!
# The collision bound

`collProb_le_aux` bounds the probability of `coll` in the post-quantum logged run by
`collTerm kind β εpk`. For a last-resort key the event is empty. For one-time keys:
- in the challenge stage, `bad₁` (two live sessions with the same Kyber key, or a session opened
  after Alice's acceptance holding her key) has quadratic hazard: each opening draws a pair whose
  public key hits one of at most `count + 1` fixed keys with probability at most `(count + 1) εpk`
  (`stage_quad`, through `probEvent_simulateQ_bad_le`); every other step keeps `bad₁`, since every
  live session started before Alice's acceptance (`LiveStarted`);
- in the key-distinguishing stage, Alice does not move, and each opening hits her key with
  probability at most `εpk` (`stage_lin`, through `probEvent_simulateQ_bad_le_linear`);
- the two stages compose by a union bound (`coll_le`).

`trace` records the Kyber pair and the start time of each session; `predicted` and the session
keys depend only on it and on Alice's view and start time.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace Coll

open EnvMap OpSteps Invariants Flatten SigBad

section Wrapper

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
variable {σ η τ : Type} {H : Hooks t Msg C η τ (StateT σ ProbComp)}

variable (H) in
/-- **One step that opens no session.** As `flat_rel`, for a query other than `openT`. -/
theorem flat_rel_noOpen (tk : BobLT t) (P : AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (R : AKE.UAKE.Env (uakeSim prm H) × σ → AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (hrefl : ∀ x, P x → R x x)
    (hU : ∀ e s w, P (e, s) → e.challengeDone = false →
      ∀ z ∈ support (((initiator prm H).step e.challenge.state w).run s),
        R (e, s) ((chalNext prm H e w z.1).2, z.2))
    (hT : ∀ e s sid ts w, P (e, s) → e.tSessions[sid]? = some ts → ts.key = none →
      ∀ z ∈ support (((recipient prm H).step ts.state w).run s),
        R (e, s) ((tNext prm H e sid ts w z.1).2, z.2))
    (hR : ∀ e s sid, P (e, s) → R (e, s) ((revealNext prm H e sid).2, s))
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (hq : ¬AKE.UAKE.IsOpenQuery q)
    (x : AKE.UAKE.Env (uakeSim prm H) × σ) (hx : P x)
    (z) (hz : z ∈ support (((flatImpl (prm := prm) H tk) q).run x)) : R x z.2 := by
  rcases x with ⟨e, s⟩
  rcases q with u | op
  · rw [flatImpl_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hrefl _ hx
  rw [flatImpl_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · exact absurd rfl hq
  · rw [opImpl_stepT_run] at hz
    rcases h : e.tSessions[sid]? with _ | ts <;> simp only [h] at hz
    · rw [mem_flat_pure _ _ _ hz]; exact hrefl _ hx
    · rcases hk : ts.key with _ | k <;> simp only [hk] at hz
      · obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
        exact hT e s sid ts w hx h hk a ha
      · rw [mem_flat_pure _ _ _ hz]; exact hrefl _ hx
  · rw [opImpl_revealT_run] at hz
    rw [mem_flat_pure _ _ _ hz]; exact hR e s sid hx
  · rw [opImpl_stepChallenge_run] at hz
    rcases hd : e.challengeDone <;> simp only [hd] at hz
    · obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
      exact hU e s w hx hd a ha
    · rw [mem_flat_pure _ _ _ hz]; exact hrefl _ hx

end Wrapper

section Trace

variable {t : Types} {Msg C : Type} [DecidableEq t.PK] [DecidableEq Msg] {prm : UParams t}
  {η τ : Type} {n : Type → Type} [Monad n] {H : Hooks t Msg C η τ n}

/-- The Kyber pair and the start time of each session. -/
def trace (e : AKE.UAKE.Env (uakeSim prm H)) : List (Option (PQ t) × Option ℕ) :=
  e.tSessions.map fun ts => (bobPair (ts.state : BobState t η τ), startTime ts.transcript)

/-- Alice's Kyber key, once she has a view. -/
def aliceKyber (e : AKE.UAKE.Env (uakeSim prm H)) : Option t.PK :=
  (aliceView (e.challenge.state : AliceState t Msg τ)).map fun av => av.params.kyber

theorem sessionKybers_trace (e : AKE.UAKE.Env (uakeSim prm H)) :
    sessionKybers e = (trace e).filterMap fun p => p.1.map Prod.fst := by
  simp [sessionKybers, trace, List.filterMap_map, Function.comp_def]

theorem predicted_trace (e : AKE.UAKE.Env (uakeSim prm H)) :
    predicted e = match aliceView (e.challenge.state : AliceState t Msg τ),
        startTime e.challenge.transcript with
      | some av, some ta => (trace e).any fun p =>
          (p.1.any fun pq => decide (pq.1 = av.params.kyber)) && p.2.any fun tb => decide (ta < tb)
      | _, _ => false := by
  unfold predicted
  rcases aliceView (e.challenge.state : AliceState t Msg τ) with _ | av <;>
    rcases startTime e.challenge.transcript with _ | ta <;>
    simp [trace, List.any_map, Function.comp_def]

end Trace

section Prob

/-- An event of a bind implied, on every outcome, by an event of the first draw has at most its
probability. -/
theorem pe_bind_le_of_imp {α β : Type} (mx : ProbComp α) (g : α → ProbComp β) (E : β → Prop)
    (P : α → Prop) (h : ∀ a ∈ support mx, ∀ b ∈ support (g a), E b → P a) :
    Pr{let b ← mx >>= g}[E b] ≤ Pr{let a ← mx}[P a] := by
  rw [show Pr{let a ← mx}[P a] = prEvent (mx >>= fun a => pure (P a)) by rw [bind_pure_comp]]
  rw [show Pr{let b ← mx >>= g}[E b] = prEvent (mx >>= fun a => (fun b => E b) <$> g a) by
    rw [map_bind]]
  refine prEvent_bind_mono_of_support _ _ _ fun a ha => ?_
  by_cases hP : P a
  · have h1 : prEvent (pure (P a) : ProbComp Prop) = 1 := by
      rw [prEvent_def]; simp [hP]
    rw [h1]
    exact prEvent_le_one _
  · have : Pr{let b ← g a}[E b] = 0 :=
      (OracleComp.prEvent_eq_zero_iff _ _).2 fun b hb hE => hP (h a ha b hb hE)
    exact this.le.trans zero_le

/-- A union bound over a list of values. -/
theorem pe_mem_le {α β : Type} (mx : ProbComp α) (f : α → β) (L : List β) (ε : ℝ≥0∞)
    (h : ∀ b, Pr{let a ← mx}[f a = b] ≤ ε) : Pr{let a ← mx}[f a ∈ L] ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons b L ih =>
    calc Pr{let a ← mx}[f a ∈ b :: L] ≤ Pr{let a ← mx}[f a = b] + Pr{let a ← mx}[f a ∈ L] :=
          (prEvent_mono _ _ _ fun a ha => by simpa using ha).trans (prEvent_or_le _ _ _)
      _ ≤ ε + L.length * ε := add_le_add (h b) ih
      _ = (b :: L).length * ε := by simp; ring

end Prob

section Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) {ideal : Bool}

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq C]
  [SampleableType t.Key] in
theorem startTime_append {W : Type} (tr : AKE.UAKE.Transcript W) (l : List (W × ℕ))
    (h : tr.entries ≠ []) : startTime (⟨tr.entries ++ l⟩ : AKE.UAKE.Transcript W) =
      startTime tr := by
  rcases htr : tr.entries with _ | ⟨a, as⟩
  · exact absurd htr h
  · simp [startTime, htr]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem set_self_of_getElem? {α : Type} (l : List α) (i : ℕ) (a : α) (h : l[i]? = some a) :
    l.set i a = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; simp [h]
    | succ i => simp only [List.set_cons_succ, ih i (by simpa using h)]

/-- The relation of a step that opens no session: the sessions keep their pairs and start
times, a done challenge is kept, and Alice's view and start time are kept unless she accepts
from `start`, at the current clock. -/
def NoOpenRel (x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    Prop :=
  trace y.1 = trace x.1 ∧ y.1.tSessions.length = x.1.tSessions.length ∧
    (x.1.challengeDone = true → y.1.challenge = x.1.challenge) ∧
    ((aliceView (y.1.challenge.state : AliceState t Msg (KM t)) =
        aliceView (x.1.challenge.state : AliceState t Msg (KM t)) ∧
      startTime y.1.challenge.transcript = startTime x.1.challenge.transcript) ∨
      (aliceView (x.1.challenge.state : AliceState t Msg (KM t)) = none ∧
        startTime y.1.challenge.transcript = some x.1.clock))

theorem noOpen_rel (uk : AliceLT t Msg) (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (hq : ¬AKE.UAKE.IsOpenQuery q)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal)
      tk) q).run x)) : NoOpenRel o ae prm msg hasOPK kind x z.2 := by
  refine flat_rel_noOpen _ tk
    (fun x => LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x)
    (NoOpenRel o ae prm msg hasOPK kind) (fun _ _ => ⟨rfl, rfl, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩)
    ?_ ?_ ?_ q hq x hx z hz
  · intro e s w hx hd z hz
    rcases aliceStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk', B, key, enc, av, rec, c, hst, rfl, ha, h1, h2⟩ |
        ⟨uk', av, enc, g, hst, h1, h2⟩
    · rw [h1]; exact ⟨rfl, rfl, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [h1]
      have hA := hx.2
      unfold AliceOk at hA
      rw [hst] at hA
      obtain ⟨-, htr, -⟩ := hA
      simp only at htr
      refine ⟨rfl, rfl, fun h => by simp [hd] at h, Or.inr ⟨?_, ?_⟩⟩
      · change aliceView (e.challenge.state : AliceState t Msg (KM t)) = none
        rw [hst]; rfl
      · simp [chalNext, AKE.UAKE.recordOne, startTime, htr]
    · rw [h1]
      have hA := hx.2
      unfold AliceOk at hA
      rw [hst] at hA
      obtain ⟨B, c, es, -, -, htr, -⟩ := hA
      simp only at htr
      refine ⟨rfl, rfl, fun h => by simp [hd] at h, Or.inl ⟨?_, ?_⟩⟩
      · change aliceView (AliceState.done uk' av enc g : AliceState t Msg (KM t)) =
          aliceView (e.challenge.state : AliceState t Msg (KM t))
        rw [hst]; rfl
      · simp only [chalNext, AKE.UAKE.recordOne]
        exact startTime_append _ _ (by simp [htr])
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', hst, -, -, hr⟩
    · rw [hr]; exact ⟨rfl, rfl, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hr]
      have hlive : (bobPair (ts.state : BobState t Unit (KM t))).isSome := by rw [hst]; rfl
      obtain ⟨B, c₀, es, h1, -⟩ := hx.1 ts (List.mem_of_getElem? hts) hlive
      refine ⟨?_, by simp [tNext], fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
      simp only [trace, tNext, List.map_set]
      refine set_self_of_getElem? _ _ _ ?_
      rw [List.getElem?_map, hts]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨by erw [hst]; rfl, ?_⟩
      simp only [AKE.UAKE.recordOne, List.append_assoc]
      exact (startTime_append ts.transcript _ (by simp [h1])).symm
  · intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact ⟨rfl, rfl, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rcases hk : ts.key with _ | k <;> simp only [hk]
      · exact ⟨rfl, rfl, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨?_, by simp, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
        simp only [trace, List.map_set]
        refine set_self_of_getElem? _ _ _ ?_
        rw [List.getElem?_map, hts]
        rfl

/-- The collision event of the challenge stage: two sessions publish the same Kyber key, or a
session that opened after Alice's accepted step holds her Kyber key. -/
noncomputable def bad₁ (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) : Bool :=
  !decide (sessionKybers e).Nodup || predicted e

theorem live_trace (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (h : LiveStarted e) (p) (hp : p ∈ trace e) (hs : p.1.isSome) :
    ∃ c, p.2 = some c ∧ c < e.clock := by
  simp only [trace, List.mem_map] at hp
  obtain ⟨ts, hts, rfl⟩ := hp
  obtain ⟨B, c, es, h1, h2⟩ := h ts hts hs
  exact ⟨c, by simp [startTime, h1], h2⟩

theorem bad₁_noOpen {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (hl : LiveStarted x.1) (h : NoOpenRel o ae prm msg hasOPK kind x y) :
    bad₁ o ae prm msg hasOPK kind y.1 = bad₁ o ae prm msg hasOPK kind x.1 := by
  obtain ⟨htr, -, -, hA⟩ := h
  unfold bad₁
  rw [sessionKybers_trace, sessionKybers_trace, htr, predicted_trace, predicted_trace, htr]
  rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    congr 1
    rcases aliceView (y.1.challenge.state : AliceState t Msg (KM t)) with _ | av
    · rfl
    · simp only [List.any_eq_false, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
        not_and, forall_exists_index, and_imp]
      intro p hp pq hpq _ ⟨tb, htb, hlt⟩
      obtain ⟨c, hc, hc'⟩ := live_trace o ae prm msg hasOPK kind x.1 hl p hp (by simp [hpq])
      rw [hc] at htb; cases htb
      omega

theorem predicted_noOpen {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) ×
    UAKELog t} (hd : x.1.challengeDone = true) (h : NoOpenRel o ae prm msg hasOPK kind x y) :
    predicted y.1 = predicted x.1 := by
  obtain ⟨htr, -, hc, -⟩ := h
  rw [predicted_trace, predicted_trace, htr, hc hd]

theorem openT_run (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t) :
    ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      (Sum.inr .openT)).run (e, s) =
      (fun r => ((openNext prm _ e r.1).1, ((openNext prm _ e r.1).2, r.2))) <$>
        ((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).init tk).run s := by
  rw [flatImpl_inr_run, opImpl_openT_run]
  change (fun z => (z.1.1, (z.1.2, z.2))) <$> (((recipient prm
    (loggedHooks o ae prm msg hasOPK kind ideal)).init tk).run s >>= fun p =>
    (pure (openNext prm _ e p.1) : StateT (UAKELog t) ProbComp _).run p.2) = _
  simp [StateT.run_pure, map_bind, Functor.map_map]

theorem trace_openNext (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (r : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C)) :
    trace (openNext prm _ e r).2 = trace e ++
      [(bobPair r.state, startTime (AKE.UAKE.recordOpt ⟨[]⟩ r.opening e.clock).1)] := by
  simp [trace, openNext]

/-- After an opening from a state without `predicted`, `predicted` holds only if the new
session holds Alice's Kyber key. -/
theorem predicted_openNext (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (r : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C))
    (hp : predicted e = false) (h : predicted (openNext prm _ e r).2 = true) :
    ∃ pq, bobPair r.state = some pq ∧ some pq.1 = aliceKyber e := by
  rw [predicted_trace] at hp h
  have hc : (openNext prm (loggedHooks o ae prm msg hasOPK kind ideal) e r).2.challenge =
      e.challenge := rfl
  rw [hc, trace_openNext] at h
  unfold aliceKyber
  cases ha : aliceView (e.challenge.state : AliceState t Msg (KM t)) with
  | none => simp [ha] at h
  | some av =>
    cases hs : startTime e.challenge.transcript with
    | none => simp [ha, hs] at h
    | some ta =>
      simp only [ha, hs, List.any_append, List.any_cons, List.any_nil, Bool.or_false] at h hp
      rw [hp, Bool.false_or] at h
      simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨pq, hpq, hk⟩, -⟩ := h
      exact ⟨pq, hpq, by simp [hk]⟩

/-- After an opening from a state without `bad₁`, `bad₁` holds only if the new session holds a
key of an earlier session or Alice's Kyber key. -/
theorem bad₁_openNext (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (r : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C))
    (hb : bad₁ o ae prm msg hasOPK kind e = false)
    (h : bad₁ o ae prm msg hasOPK kind (openNext prm _ e r).2 = true) :
    ∃ pq, bobPair r.state = some pq ∧ pq.1 ∈ sessionKybers e ++ (aliceKyber e).toList := by
  unfold bad₁ at hb h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hb
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h with h | h
  · rw [sessionKybers_trace, trace_openNext, List.filterMap_append] at h
    rw [sessionKybers_trace] at hb
    rw [sessionKybers_trace]
    generalize bobPair r.state = b at h ⊢
    rcases b with _ | pq
    · simp [hb.1] at h
    · refine ⟨pq, rfl, List.mem_append_left _ ?_⟩
      simp only [List.filterMap_cons, Option.map_some, List.filterMap_nil] at h
      by_contra hn
      refine h (List.nodup_append.2 ⟨hb.1, List.nodup_singleton _, fun a ha b hb' => ?_⟩)
      simp only [List.mem_singleton] at hb'
      subst hb'
      rintro rfl
      exact hn ha
  · obtain ⟨pq, hpq, hk⟩ := predicted_openNext o ae prm msg hasOPK kind e r hb.2 h
    exact ⟨pq, hpq, List.mem_append_right _ (by rw [← hk]; simp)⟩

/-- **The hazard of an opening.** For one-time keys, the new session of Bob holds a key of a
fixed list `L` with at most the probability that `o.pqKeys` draws one. -/
theorem init_hit (hk : kind = .oneTime) (tk : BobLT t) (s : UAKELog t) (L : List t.PK) :
    Pr{let r ← ((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).init tk).run s}[
        ∃ pq, bobPair (r.1.state : BobState t Unit (KM t)) = some pq ∧ pq.1 ∈ L] ≤
      Pr{let pq ← o.pqKeys}[pq.1 ∈ L] := by
  subst hk
  simp only [recipient]
  rcases hσ : tk.spkSig with e | σ
  · simp only [hσ]
    refine ((OracleComp.prEvent_eq_zero_iff _ _).2 fun r hr h => ?_).le.trans zero_le
    simp at hr; subst hr
    obtain ⟨pq, hpq, -⟩ := h; cases hpq
  simp only [hσ, StateT.run_bind]
  refine (pe_bind_le_of_imp _ _ _
    (fun p => ∃ sess : BobSession t, p.1 = some (sess, ()) ∧ sess.pq.1 ∈ L) ?_).trans ?_
  · intro p _ r hr h
    obtain ⟨pq, hpq, hL⟩ := h
    rcases hp : p.1 with _ | ⟨sess, u⟩ <;> rw [hp] at hr
    · simp at hr; subst hr; cases hpq
    · simp at hr; subst hr
      cases hpq
      exact ⟨sess, rfl, hL⟩
  simp only [loggedHooks, liftM_run_pc]
  rw [Erasure.pe_map1, Erasure.pe_map1]
  have key : ∀ {γ : Type} (A : ProbComp γ) (f : γ → Option (EC t)),
      Pr{let y ← A >>= fun a => o.pqKeys >>= fun pq => o.sign tk.ik.2 (o.encodePQ pq.1) >>=
          fun σ? => match σ? with
            | .ok σ => pure (some (⟨f a, pq, σ⟩ : BobSession t))
            | .error _ => pure none}[
          ∃ sess, (Option.map (fun s => (s, ())) y, s).1 = some (sess, ()) ∧ sess.pq.1 ∈ L] ≤
        Pr{let pq ← o.pqKeys}[pq.1 ∈ L] := by
    intro γ A f
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ => ?_
    refine pe_bind_le_of_imp _ _ _ _ fun pq _ y hy h => ?_
    obtain ⟨sess, hs, hL⟩ := h
    obtain ⟨σ?, -, hy⟩ := support_bind_exists hy
    rcases σ? with _ | σ <;> simp at hy <;> subst hy
    · simp at hs
    · simp at hs; subst hs; exact hL
  cases hasOPK
  · exact key (pure none) id
  · exact key (some <$> o.ecKeys) id

theorem isOpen_eq (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (hq : AKE.UAKE.IsOpenQuery q) :
    q = Sum.inr .openT := by
  rcases q with u | op
  · simp at hq
  · cases op <;> simp at hq ⊢

theorem openT_mem (tk : BobLT t) (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (s : UAKELog t) (z) (hz : z ∈ support (((flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind ideal) tk) (Sum.inr .openT)).run (e, s))) :
    ∃ r ∈ support (((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).init tk).run s),
      z.2 = ((openNext prm _ e
        (r.1 : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C))).2, r.2) := by
  rw [flatImpl_inr_run, opImpl_openT_run] at hz
  obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
  exact ⟨a, ha, rfl⟩

/-- The probability that an opening ends in a state with `E`, bounded through the new session's
key. -/
theorem openT_hit (hk : kind = .oneTime) (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t)
    (E : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) → Prop) (L : List t.PK)
    (hE : ∀ r : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C),
      E (openNext prm _ e r).2 → ∃ pq, bobPair r.state = some pq ∧ pq.1 ∈ L) (ε : ℝ≥0∞)
    (hε : ∀ pk, Pr{let pq ← o.pqKeys}[pq.1 = pk] ≤ ε) :
    Pr{let z ← ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      (Sum.inr .openT)).run (e, s)}[E z.2.1] ≤ L.length * ε := by
  rw [openT_run]
  refine (Erasure.pe_map1 _ _ _).trans_le ?_
  refine (prEvent_mono_of_support _ _
    (fun r => ∃ pq, bobPair (r.1.state : BobState t Unit (KM t)) = some pq ∧ pq.1 ∈ L)
    fun r _ h => hE r.1 h).trans ?_
  exact (init_hit o ae prm msg hasOPK kind hk tk s L).trans (pe_mem_le _ Prod.fst L ε hε)

theorem done_step (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : x.1.challengeDone = true) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal)
      tk) q).run x)) : z.2.1.challengeDone = true := by
  refine flat_rel _ tk (fun x => x.1.challengeDone = true) (fun _ y => y.1.challengeDone = true)
    (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx hd; simp [hd] at hx
  · intro e s sid ts w hx _ _ z _; cases z.1 <;> exact hx
  · intro e s hx z _; exact hx
  · intro e s sid hx
    simp only [revealNext]
    split
    · exact hx
    · split <;> exact hx

variable (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))

/-- **The challenge stage.** For one-time keys, `bad₁` holds at the end of the challenge stage
with probability at most `ε * q ^ 2`, for at most `q` openings. -/
theorem stage_quad (hk : kind = .oneTime) (uk : AliceLT t Msg) (tk : BobLT t) (ε : ℝ≥0∞)
    (hε : ∀ pk, Pr{let pq ← o.pqKeys}[pq.1 = pk] ≤ ε) (q : ℕ)
    (hq : (A.challenge uk none).IsQueryBoundP AKE.UAKE.IsOpenQuery q) :
    Pr{let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      (A.challenge uk none)).run (initE uk, (⟨none, []⟩ : UAKELog t))}[
        bad₁ o ae prm msg hasOPK kind z.2.1 = true] ≤ ε * ((q * (0 + q) : ℕ) : ℝ≥0∞) := by
  have h := probEvent_simulateQ_bad_le
    (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk) AKE.UAKE.IsOpenQuery
    (fun x => bad₁ o ae prm msg hasOPK kind x.1) (fun x => x.1.tSessions.length)
    (fun x => LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x) ε
    (fun q x hx z hz => ⟨(liveStarted_step o ae prm msg hasOPK kind ideal tk q x hx.1 z hz).1,
      (aliceOk_step o ae prm msg hasOPK kind uk tk q x hx.2 z hz).1⟩)
    (fun q x hq hx z hz => by
      have hr := noOpen_rel o ae prm msg hasOPK kind uk tk q hq x hx z hz
      exact ⟨bad₁_noOpen o ae prm msg hasOPK kind hx.1 hr, hr.2.1⟩)
    (fun q x hq _ z hz => by
      obtain rfl := isOpen_eq q hq
      obtain ⟨r, -, hr⟩ := openT_mem o ae prm msg hasOPK kind tk x.1 x.2 z hz
      rw [hr]; simp [openNext])
    (fun q x hq _ hb => by
      rw [isOpen_eq q hq]
      refine (openT_hit o ae prm msg hasOPK kind hk tk x.1 x.2
        (fun e => bad₁ o ae prm msg hasOPK kind e = true)
        (sessionKybers x.1 ++ (aliceKyber x.1).toList)
        (fun r h => bad₁_openNext o ae prm msg hasOPK kind x.1 r hb h) ε hε).trans ?_
      rw [mul_comm]
      gcongr
      have h1 : (sessionKybers x.1).length ≤ x.1.tSessions.length := List.length_filterMap_le _ _
      have h2 : (aliceKyber x.1).toList.length ≤ 1 := by
        cases aliceKyber x.1 <;> simp
      simp only [List.length_append]
      exact_mod_cast (by omega : _ ≤ x.1.tSessions.length + 1))
    (A.challenge uk none) q hq (initE uk, ⟨none, []⟩)
    ⟨fun ts hts => by simp [initE] at hts, rfl, rfl, rfl⟩
  have h0 : bad₁ o ae prm msg hasOPK kind (initE (prm := prm)
      (H := loggedHooks o ae prm msg hasOPK kind ideal) uk) = false := by
    simp [bad₁, initE, sessionKybers, predicted, aliceView]
  refine h.trans (le_of_eq ?_)
  dsimp only
  rw [h0]
  simp [initE]

/-- **The key-distinguishing stage.** For one-time keys, from a state with a done challenge and
without `predicted`, `predicted` holds at the end with probability at most `ε * q'`, for at most
`q'` openings. -/
theorem stage_lin (hk : kind = .oneTime) (uk : AliceLT t Msg) (tk : BobLT t) (ε : ℝ≥0∞)
    (hε : ∀ pk, Pr{let pq ← o.pqKeys}[pq.1 = pk] ≤ ε) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) (q' : ℕ)
    (hq : oa.IsQueryBoundP AKE.UAKE.IsOpenQuery q')
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : (LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x) ∧ x.1.challengeDone = true)
    (hp : predicted x.1 = false) :
    Pr{let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      oa).run x}[predicted z.2.1 = true] ≤ ε * q' := by
  have h := probEvent_simulateQ_bad_le_linear
    (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk) AKE.UAKE.IsOpenQuery
    (fun x => (LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x) ∧
      x.1.challengeDone = true) (fun x => predicted x.1) ε
    (fun q x hx z hz => ⟨⟨(liveStarted_step o ae prm msg hasOPK kind ideal tk q x hx.1.1 z hz).1,
      (aliceOk_step o ae prm msg hasOPK kind uk tk q x hx.1.2 z hz).1⟩,
      done_step o ae prm msg hasOPK kind tk q x hx.2 z hz⟩)
    (fun q (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) hq hx hb z
        hz => by
      exact (predicted_noOpen o ae prm msg hasOPK kind hx.2
        (noOpen_rel o ae prm msg hasOPK kind uk tk q hq x hx.1 z hz)).trans hb)
    (fun q (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) hq _ hb => by
      rw [isOpen_eq q hq]
      have h2 : (aliceKyber x.1).toList.length ≤ 1 := by
        cases aliceKyber x.1 <;> simp
      have h3 : ((aliceKyber x.1).toList.length : ℝ≥0∞) * ε ≤ ε := by
        calc ((aliceKyber x.1).toList.length : ℝ≥0∞) * ε ≤ 1 * ε := by gcongr; exact_mod_cast h2
          _ = ε := one_mul ε
      refine (openT_hit o ae prm msg hasOPK kind hk tk x.1 x.2
        (fun e => predicted e = true) (aliceKyber x.1).toList
        (fun r h => by
          have hh : ∃ pq, bobPair r.state = some pq ∧ some pq.1 = aliceKyber x.1 :=
            predicted_openNext o ae prm msg hasOPK kind x.1 r hb h
          obtain ⟨pq, h1, h4⟩ := hh
          exact ⟨pq, h1, by rw [← h4]; simp⟩) ε hε).trans h3)
    oa q' hq x hx
  simpa [hp] using h

end Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

theorem stage_inv (uk : AliceLT t Msg) (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) (z)
    (hz : z ∈ support ((simulateQ (flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind true) tk) oa).run
        (initE uk, (⟨none, []⟩ : UAKELog t)))) :
    LiveStarted z.2.1 ∧ AliceOk o ae prm msg hasOPK kind uk z.2 := by
  have h0 : LiveStarted (initE (prm := prm) (H := loggedHooks o ae prm msg hasOPK kind true) uk) ∧
      AliceOk o ae prm msg hasOPK kind uk (initE (prm := prm)
        (H := loggedHooks o ae prm msg hasOPK kind true) uk, (⟨none, []⟩ : UAKELog t)) :=
    ⟨fun ts hts => by simp [initE] at hts, rfl, rfl, rfl⟩
  exact simulateQ_run_preserves_inv_of_query _
    (fun x => LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x)
    (fun q x hx y hy => ⟨(liveStarted_step o ae prm msg hasOPK kind true tk q x hx.1 y hy).1,
      (aliceOk_step o ae prm msg hasOPK kind uk tk q x hx.2 y hy).1⟩) _ _ h0 z hz

/-- **The collision bound** in `ENNReal`, for one-time keys. -/
theorem coll_le (hk : kind = .oneTime) (ε : ℝ≥0∞)
    (hε : ∀ pk, Pr{let pq ← o.pqKeys}[pq.1 = pk] ≤ ε)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A}[
        coll kind x.1.envCh x.1.envPo = true] ≤
      ε * ((β.ch.opens * (0 + β.ch.opens) : ℕ) : ℝ≥0∞) + ε * β.po.opens := by
  unfold loggedRun
  rw [simRun_logged, Erasure.pe_map1]
  refine (prEvent_mono _ _ (fun y =>
    bad₁ o ae prm msg hasOPK kind y.envCh = true ∨
      (bad₁ o ae prm msg hasOPK kind y.envCh = false ∧ predicted y.envPo = true)) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · intro y h
    simp only [mkRun, coll, hk, decide_true, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    unfold bad₁
    rcases h with h | h
    · exact Or.inl (by simp only [Bool.or_eq_true, Bool.not_eq_true']; exact Or.inl h)
    · cases hb : (!decide (sessionKybers y.envCh).Nodup || predicted y.envCh)
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl rfl
  · refine (Split.marginal_logged o ae prm msg hasOPK kind true ⟨A.State, A.challenge, A.post⟩
      (fun w => bad₁ o ae prm msg hasOPK kind w.1.1 = true)).le.trans ?_
    unfold Split.chL chNF
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
    have hp2 : p.2 = ⟨none, []⟩ := by
      simp only [loggedHooks, liftM_run_pc, support_map, Set.mem_image] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
    rw [bind_pure_comp, Erasure.pe_map1, hp2]
    exact stage_quad o ae prm msg hasOPK kind A hk p.1.1 p.1.2 ε hε _ (hβ.1 p.1.1 none).1
  · unfold runNF
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun b _ => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
    have hp2 : p.2 = ⟨none, []⟩ := by
      simp only [loggedHooks, liftM_run_pc, support_map, Set.mem_image] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
    rw [hp2] at hz
    obtain ⟨hl, ha⟩ := stage_inv o ae prm msg hasOPK kind p.1.1 p.1.2 _ z hz
    cases hb : bad₁ o ae prm msg hasOPK kind z.2.1
    · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun K1 _ => ?_
      rw [bind_pure_comp, Erasure.pe_map1]
      refine (prEvent_mono _ _ _ fun w h => h.2).trans ?_
      have hpz : predicted z.2.1 = false := by
        unfold bad₁ at hb; simp only [Bool.or_eq_false_iff] at hb; exact hb.2
      exact stage_lin o ae prm msg hasOPK kind hk p.1.1 p.1.2 ε hε _ _ (hβ.2 z.1 _).1
        (doneE z.2.1, z.2.2) ⟨⟨hl, ha⟩, rfl⟩ hpz
    · refine ((OracleComp.prEvent_eq_zero_iff _ _).2 fun y hy h => ?_).le.trans zero_le
      obtain ⟨K1, -, hy⟩ := support_bind_exists hy
      obtain ⟨w, -, hy⟩ := support_bind_exists hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [hb] at h

/-- **The collision bound.** The probability of `coll` in the post-quantum logged run is at most
`collTerm kind β εpk`. -/
theorem collProb_le_aux (εpk : ℝ)
    (hpk : ∀ pk, (Pr{let y ← (Prod.fst <$> o.pqKeys)}[y = pk]).toReal ≤ εpk)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    collProb o ae prm msg hasOPK kind A ≤ collTerm kind β εpk := by
  obtain ⟨pq₀, -⟩ := support_nonempty o.pqKeys
  have hε0 : 0 ≤ εpk := le_trans ENNReal.toReal_nonneg (hpk pq₀.1)
  have hε : ∀ pk, Pr{let pq ← o.pqKeys}[pq.1 = pk] ≤ ENNReal.ofReal εpk := fun pk => by
    have h := hpk pk
    rw [Erasure.pe_map1] at h
    exact (ENNReal.le_ofReal_iff_toReal_le (Union.prEvent_ne_top _ _) hε0).2 h
  unfold collProb collTerm
  cases kind
  · have h := coll_le o ae prm msg hasOPK .oneTime rfl _ hε A β hβ
    have hr : ENNReal.ofReal εpk * ((β.ch.opens * (0 + β.ch.opens) : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal εpk * β.po.opens =
        ENNReal.ofReal (((β.ch.opens : ℝ) ^ 2 + β.po.opens) * εpk) := by
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp only [zero_add, Nat.cast_mul, ENNReal.ofReal_natCast, sq]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      ring
    rw [hr] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  · simp [coll]

end Coll

end Protocols.Models.PQXDHGen.UAKE
