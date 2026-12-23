/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Ops

/-!
# Invariants of the `uakeSim` simulation

`flat_rel` reduces a property of one step of the flattened handler of `uakeSim prm H`, for any
hooks `H` over `StateT σ ProbComp`, to the party steps and the updates of `OpSteps`, and
`flat_inv` and `sim_inv` give invariants of a step and of a whole simulation.

`Grows e e'` states that every session of `e` is still a session of `e'`, at the same index, with
the same Kyber pair and a transcript that extends the old one.

For the logged scheme, `aliceStep_logged_mem`, `bobStep_logged_mem` and `bobInit_logged_mem`
describe every outcome of a party step together with the log. From them:
- `UBInv` (the log has no record of Alice exactly while she is in `start`) is an invariant of the
  logged scheme for both values of `ideal` (`ubInv_step`), and every step from a state with
  `UBInv` satisfies `LStep`: the sessions grow, Alice's record does not change once it is set, the
  list of key material only grows, and a done challenge stays as it is (`lstep_step`,
  `lstep_sim`). Hence `decapsErr` is absorbing (`decapsErr_lstep`), `predicted` and `preHit` only
  become true (`predicted_lstep`, `preHit_lstep`).
- `ErInv` (Alice's stored tag is the key material of `aliceCore` on her view, and the tag of a done
  session of Bob is the key material of `bobCore o` on his view) is an invariant of the logged
  scheme with `ideal = false` (`erInv_step`).

`aliceAccept_km` and `loggedBob_false_km` give the key material of an accepted record.

`LiveStarted` states that every live session (with a Kyber pair) has its published bundle at the
head of its transcript, stamped before the current clock; a dead session is unconstrained. It is
kept by every step of the logged scheme, and the clock does not decrease (`liveStarted_step`,
`liveStarted_sim`); `recipient_init_mem` describes Bob's initialization for any hooks.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Invariants

open EnvMap OpSteps

section Wrapper

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
variable {σ η τ : Type} {H : Hooks t Msg C η τ (StateT σ ProbComp)}

/-- An outcome of `x` followed by a pure update, after flattening. -/
theorem mem_flat_bind_pure {α R E : Type} (x : StateT σ ProbComp α) (g : α → R × E) (s : σ)
    (z : R × (E × σ))
    (hz : z ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$> (x >>= fun a => pure (g a)).run s)) :
    ∃ a ∈ support (x.run s), z = ((g a.1).1, ((g a.1).2, a.2)) := by
  simp only [StateT.run_bind, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨a, ha, hy⟩ := support_bind_exists hy
  refine ⟨a, ha, ?_⟩
  change y ∈ support (pure (g a.1, a.2) : ProbComp _) at hy
  simp at hy
  subst hy
  rfl

/-- An outcome of a pure update, after flattening. -/
theorem mem_flat_pure {R E : Type} (v : R × E) (s : σ) (z : R × (E × σ))
    (hz : z ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (pure v : StateT σ ProbComp (R × E)).run s)) : z = (v.1, (v.2, s)) := by
  change z ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$> (pure (v, s) : ProbComp _)) at hz
  simpa using hz

variable (H) in
/-- **One step.** A relation `R` holds between the state before and after every step from a
state with `P`, when it holds for the party steps, the updates and the steps that change
nothing. -/
theorem flat_rel (tk : BobLT t) (P : AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (R : AKE.UAKE.Env (uakeSim prm H) × σ → AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (hrefl : ∀ x, P x → R x x)
    (hU : ∀ e s w, P (e, s) → e.challengeDone = false →
      ∀ z ∈ support (((initiator prm H).step e.challenge.state w).run s),
        R (e, s) ((chalNext prm H e w z.1).2, z.2))
    (hT : ∀ e s sid ts w, P (e, s) → e.tSessions[sid]? = some ts → ts.key = none →
      ∀ z ∈ support (((recipient prm H).step ts.state w).run s),
        R (e, s) ((tNext prm H e sid ts w z.1).2, z.2))
    (hI : ∀ e s, P (e, s) → ∀ z ∈ support (((recipient prm H).init tk).run s),
        R (e, s) ((openNext prm H e z.1).2, z.2))
    (hR : ∀ e s sid, P (e, s) → R (e, s) ((revealNext prm H e sid).2, s))
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : AKE.UAKE.Env (uakeSim prm H) × σ) (hx : P x)
    (z) (hz : z ∈ support (((flatImpl (prm := prm) H tk) q).run x)) : R x z.2 := by
  rcases x with ⟨e, s⟩
  rcases q with u | op
  · rw [flatImpl_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hrefl _ hx
  rw [flatImpl_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
    exact hI e s hx a ha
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

/-- **A whole simulation.** If every step from a state with `P` keeps `P` and relates the two
states by a reflexive and transitive `R`, then so does every run. -/
theorem sim_rel {α : Type} (impl : QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (AKE.UAKE.Env (uakeSim prm H) × σ) ProbComp))
    (P : AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (R : AKE.UAKE.Env (uakeSim prm H) × σ → AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hstep : ∀ q x, P x → ∀ z ∈ support ((impl q).run x), P z.2 ∧ R x z.2)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm H) × σ) (hx : P x) (hrefl : R x x) :
    ∀ z ∈ support ((simulateQ impl oa).run x), P z.2 ∧ R x z.2 :=
  simulateQ_run_preserves_inv_of_query impl (fun y => P y ∧ R x y)
    (fun q y hy z hz => ⟨(hstep q y hy.1 z hz).1, htrans _ _ _ hy.2 (hstep q y hy.1 z hz).2⟩)
    oa x ⟨hx, hrefl⟩

/-- Every session of `e` is a session of `e'` at the same index, with the same Kyber pair and a
transcript that extends the old one. -/
def Grows (e e' : AKE.UAKE.Env (uakeSim prm H)) : Prop :=
  ∀ (i : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H)), e.tSessions[i]? = some ts →
    ∃ ts' : AKE.UAKE.TSession (uakeSim prm H), e'.tSessions[i]? = some ts' ∧
      bobPair (ts'.state : BobState t η τ) = bobPair (ts.state : BobState t η τ) ∧
      ts.transcript.entries <+: ts'.transcript.entries

theorem Grows.refl (e : AKE.UAKE.Env (uakeSim prm H)) : Grows e e :=
  fun _ ts h => ⟨ts, h, rfl, List.prefix_refl _⟩

theorem Grows.trans {e₁ e₂ e₃ : AKE.UAKE.Env (uakeSim prm H)} (h₁ : Grows e₁ e₂)
    (h₂ : Grows e₂ e₃) : Grows e₁ e₃ := fun i ts h => by
  obtain ⟨ts₂, h₂', hp₂, ht₂⟩ := h₁ i ts h
  obtain ⟨ts₃, h₃', hp₃, ht₃⟩ := h₂ i ts₂ h₂'
  exact ⟨ts₃, h₃', hp₃.trans hp₂, ht₂.trans ht₃⟩

/-- The Kyber pairs of the sessions of `e` are pairs of the sessions of `e'`. -/
theorem Grows.mem_pairs {e e' : AKE.UAKE.Env (uakeSim prm H)} (h : Grows e e') (pq : PQ t)
    (hpq : pq ∈ e.tSessions.filterMap fun ts => bobPair (ts.state : BobState t η τ)) :
    pq ∈ e'.tSessions.filterMap fun ts => bobPair (ts.state : BobState t η τ) := by
  rw [List.mem_filterMap] at hpq ⊢
  obtain ⟨ts, hts, hp⟩ := hpq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hts
  obtain ⟨ts', h', hp', -⟩ := h i _ (List.getElem?_eq_getElem hi)
  exact ⟨ts', List.mem_of_getElem? h', hp'.trans hp⟩

/-- An appended session keeps the others. -/
theorem grows_append (e : AKE.UAKE.Env (uakeSim prm H)) (c : ℕ)
    (ts' : AKE.UAKE.TSession (uakeSim prm H)) :
    Grows e { e with clock := c, tSessions := e.tSessions ++ [ts'] } := fun i ts h =>
  ⟨ts, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], rfl,
    List.prefix_refl _⟩

/-- Replacing the session `sid` by one with the same Kyber pair and an extended transcript keeps
the others. -/
theorem grows_set (e : AKE.UAKE.Env (uakeSim prm H)) (c : ℕ) (sid : ℕ)
    (ts ts' : AKE.UAKE.TSession (uakeSim prm H)) (hts : e.tSessions[sid]? = some ts)
    (hp : bobPair (ts'.state : BobState t η τ) = bobPair (ts.state : BobState t η τ))
    (htr : ts.transcript.entries <+: ts'.transcript.entries) :
    Grows e { e with clock := c, tSessions := e.tSessions.set sid ts' } := fun i ts₀ h => by
  by_cases hi : i = sid
  · subst hi
    rw [hts] at h
    cases h
    refine ⟨ts', ?_, hp, htr⟩
    simp [(List.getElem?_eq_some_iff.1 hts).1]
  · exact ⟨ts₀, by simp [Ne.symm hi, h], rfl, List.prefix_refl _⟩

theorem recordOne_prefix {W : Type} (tr : AKE.UAKE.Transcript W) (w : W) (c : ℕ) :
    tr.entries <+: (AKE.UAKE.recordOne tr w c).1.entries :=
  List.prefix_append _ _

/-- Every live session (Kyber pair present) has its published bundle at the head of its
transcript, stamped strictly before the current clock. -/
def LiveStarted (e : AKE.UAKE.Env (uakeSim prm H)) : Prop :=
  ∀ ts ∈ e.tSessions, (bobPair (ts.state : BobState t η τ)).isSome →
    ∃ B c es, ts.transcript.entries = (UMsg.bundle B, c) :: es ∧ c < e.clock

theorem LiveStarted.mono {e e' : AKE.UAKE.Env (uakeSim prm H)} (h : LiveStarted e)
    (hs : e'.tSessions = e.tSessions) (hc : e.clock ≤ e'.clock) : LiveStarted e' := by
  intro ts hts hp
  rw [hs] at hts
  obtain ⟨B, c, es, h1, h2⟩ := h ts hts hp
  exact ⟨B, c, es, h1, lt_of_lt_of_le h2 hc⟩

omit [DecidableEq Msg] in
variable (H) in
/-- Every outcome of Bob's initialization: a dead session, or a session waiting for Alice's
message that publishes its bundle. -/
theorem recipient_init_mem (tk : BobLT t) (s : σ) (z)
    (hz : z ∈ support (((recipient prm H).init tk).run s)) :
    z.1 = .waitForMsg .dead ∨ ∃ sess h σ',
      z.1 = .speakFirst (.awaiting tk sess h) (.bundle (bundleOf prm tk σ' sess)) := by
  simp only [recipient] at hz
  rcases hσ : tk.spkSig with e | σ' <;> simp only [hσ] at hz
  · left; change z ∈ support (pure (_, s) : ProbComp _) at hz; simp at hz; subst hz; rfl
  · simp only [StateT.run_bind] at hz
    obtain ⟨⟨x, s'⟩, -, hz⟩ := support_bind_exists hz
    rcases x with _ | ⟨sess, h⟩
    · left; change z ∈ support (pure (_, s') : ProbComp _) at hz; simp at hz; subst hz; rfl
    · right; change z ∈ support (pure (_, s') : ProbComp _) at hz; simp at hz; subst hz
      exact ⟨sess, h, σ', rfl⟩
end Wrapper

section Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (ideal : Bool)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- The core of Alice fails when her encapsulation failed. -/
theorem aliceCore_error_enc (p : AParams t) (e : t.Err) (r : Keys t × t.CT × KM t) :
    (aliceCore o p (.error e)).1 ≠ .ok r := by
  unfold aliceCore
  rcases o.agree p.identity.2 p.signed with e1 | d1 <;>
  rcases o.agree p.base.2 p.remote with e2 | d2 <;>
  rcases o.agree p.base.2 p.signed with e3 | d3 <;>
  simp [liftExcept] <;> (try (intro h; cases h))
  rcases p.one with _ | k
  · intro h; cases h
  · rcases h4 : o.agree p.base.2 k with _ | _ <;> simp [Option.mapM_some, h4] <;>
      (intro h; cases h)

omit [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq C]
  [SampleableType t.Key] [DecidableEq Msg] in
/-- Alice's accepted record exists exactly when her step returns a view. -/
theorem aliceAccept_map_fst (uk : AliceLT t Msg) (B : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT)) :
    (aliceAccept o prm uk B key enc).map Prod.fst = (aliceTry o prm uk B key enc).toOption := by
  unfold aliceAccept
  rcases h : aliceTry o prm uk B key enc with e | av
  · simp; rfl
  · obtain ⟨km, hkm⟩ := aliceStep_km o prm.a prm.b _ _ _ B key enc av h
    rcases enc with e | ⟨ss, ct⟩
    · exact absurd hkm (aliceCore_error_enc o _ _ _)
    · simp [hkm]; rfl

omit [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq C]
  [SampleableType t.Key] [DecidableEq Msg] in
/-- The key material of Alice's accepted record is the key material of her core. -/
theorem aliceAccept_km (uk : AliceLT t Msg) (B : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT)) (av : AView t) (rec : AliceRec t)
    (h : aliceAccept o prm uk B key enc = some (av, rec)) :
    ∃ x : Keys t × t.CT, (aliceCore o av.params enc).1 = .ok (x.1, x.2, rec.km) := by
  unfold aliceAccept at h
  rcases ht : aliceTry o prm uk B key enc with e | av' <;> rw [ht] at h
  · cases h
  rcases enc with e | ⟨ss, ct⟩
  · cases h
  simp only at h
  rcases hc : (aliceCore o av'.params (.ok (ss, ct))).1 with e | ⟨k, c, km⟩ <;> rw [hc] at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(k, c), hc⟩

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
theorem loggedOps_false (log : UAKELog t) (pk : t.PK) : loggedOps o false log pk = o := by
  unfold loggedOps; cases log.alice <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
/-- Bob's logged view with `ideal = false` exists exactly when his step returns a view. -/
theorem loggedBob_false_map_fst (log : UAKELog t) (tk : BobLT t) (s : BobSession t)
    (w : Wire t) :
    (loggedBob o prm false log tk s w).map Prod.fst =
      (match bobTry o prm tk s w with | .ok (some bv) => some bv | _ => none) := by
  unfold loggedBob
  simp only [loggedOps_false]
  rcases h : bobTry o prm tk s w with e | _ | bv
  · rfl
  · rfl
  · obtain ⟨km, hkm⟩ := bobStep_km o prm.a prm.b _ _ _ _ bv h
    simp [hkm]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
/-- The key material of Bob's logged view with `ideal = false` is the key material of his
core. -/
theorem loggedBob_false_km (log : UAKELog t) (tk : BobLT t) (s : BobSession t) (w : Wire t)
    (bv : BView t) (km : KM t) (h : loggedBob o prm false log tk s w = some (bv, km)) :
    ∃ k, bobCore o bv.params = .ok (k, km) := by
  unfold loggedBob at h
  simp only [loggedOps_false] at h
  rcases hb : bobTry o prm tk s w with e | _ | bv' <;> rw [hb] at h
  · cases h
  · cases h
  simp only at h
  rcases hc : bobCore o bv'.params with e | ⟨k, km'⟩ <;> rw [hc] at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k, hc⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem mem_run_pure {σ α : Type} (a : α) (s : σ) (z : α × σ) :
    z ∈ support ((pure a : StateT σ ProbComp α).run s) ↔ z = (a, s) := by
  change z ∈ support (pure (a, s) : ProbComp _) ↔ _
  simp

/-- Every outcome of Alice's step in the logged scheme: a rejection that keeps the log, an
accepted bundle that sets her record, or a completion that keeps the log. -/
theorem aliceStep_logged_mem (st : AliceState t Msg (KM t)) (w : UMsg t C) (s : UAKELog t)
    (z : AKE.UAKE.Party.StepResult (AliceState t Msg (KM t)) (UMsg t C) × UAKELog t)
    (hz : z ∈ support
      (((initiator prm (loggedHooks o ae prm msg hasOPK kind ideal)).step st w).run s)) :
    (z.1 = .reject ∧ z.2 = s) ∨
    (∃ uk B key enc av rec c, st = .start uk ∧ w = .bundle B ∧
      aliceAccept o prm uk B key enc = some (av, rec) ∧
      z.1 = .acceptAndSend (.sent uk av enc rec.km) (.initial (wireOf prm B av) c) false ∧
      z.2 = { s with alice := some rec }) ∨
    (∃ uk av enc g, st = .sent uk av enc g ∧ z.1 = .complete (.done uk av enc g) ∧ z.2 = s) := by
  rcases st with uk | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (left; simp only [initiator] at hz; subst hz; exact ⟨rfl, rfl⟩)
  · simp only [initiator, loggedHooks, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      StateT.run_lift, bind_assoc, pure_bind] at hz
    obtain ⟨⟨key, enc⟩, -, hz⟩ := support_bind_exists hz
    rcases ha : aliceAccept o prm uk B key enc with _ | ⟨av, rec⟩ <;> simp only [ha] at hz
    · left; simp at hz; subst hz; exact ⟨rfl, rfl⟩
    · right; left
      simp [StateT.run_modify, StateT.run_lift] at hz
      obtain ⟨c, -, rfl⟩ := hz
      exact ⟨uk, B, key, enc, av, rec, c, rfl, rfl, ha, rfl, rfl⟩
  · simp only [initiator, loggedHooks, pure_bind] at hz
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m <;> simp only [hd] at hz
    · left; simp at hz; subst hz; exact ⟨rfl, rfl⟩
    · by_cases hm : m = uk.msg
      · right; right
        simp [hm] at hz; subst hz
        exact ⟨uk, av, enc, g, rfl, rfl, rfl⟩
      · left; simp [hm] at hz; subst hz; exact ⟨rfl, rfl⟩

/-- Every outcome of Bob's step in the logged scheme: the record of Alice is kept, the list of
key material only grows, and only while Alice has no record; the step rejects, or completes the
session with the logged view. -/
theorem bobStep_logged_mem (st : BobState t Unit (KM t)) (w : UMsg t C) (s : UAKELog t)
    (z : AKE.UAKE.Party.StepResult (BobState t Unit (KM t)) (UMsg t C) × UAKELog t)
    (hz : z ∈ support
      (((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).step st w).run s)) :
    z.2.alice = s.alice ∧ (∃ l, z.2.pre = s.pre ++ l) ∧ (s.alice.isSome → z.2.pre = s.pre) ∧
    (z.1 = .reject ∨ ∃ tk sess h wi c bv km c', st = .awaiting tk sess h ∧ w = .initial wi c ∧
      loggedBob o prm ideal s tk sess wi = some (bv, km) ∧
      z.1 = .acceptAndSend (.done tk sess h bv km) (.confirmation c') true) := by
  rcases st with _ | ⟨tk, sess, h⟩ | ⟨tk, sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp only [recipient] at hz; simp at hz; subst hz; refine ⟨rfl, ?_, ?_, ?_⟩)
  all_goals try exact ⟨[], by simp⟩
  all_goals try exact fun _ => rfl
  all_goals try exact Or.inl rfl
  simp only [recipient, loggedHooks, StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hl : loggedBob o prm ideal s tk sess wi with _ | ⟨bv, km⟩ <;> simp only [hl] at hz
  · simp at hz; subst hz; exact ⟨rfl, ⟨[], by simp⟩, fun _ => rfl, Or.inl rfl⟩
  · obtain ⟨⟨x, s₁⟩, hs₁, hz⟩ := support_bind_exists hz
    have hs : x = some (bv, km) ∧ s₁.alice = s.alice ∧ (∃ l, s₁.pre = s.pre ++ l) ∧
        (s.alice.isSome → s₁.pre = s.pre) := by
      by_cases ha : s.alice.isNone = true
      · simp [ha, StateT.run_set] at hs₁
        obtain ⟨rfl, rfl⟩ := hs₁
        refine ⟨rfl, rfl, ⟨[km], rfl⟩, fun h => ?_⟩
        simp [Option.isNone_iff_eq_none.1 ha] at h
      · simp [ha] at hs₁
        obtain ⟨rfl, rfl⟩ := hs₁
        exact ⟨rfl, rfl, ⟨[], by simp⟩, fun _ => rfl⟩
    obtain ⟨rfl, h1, h2, h3⟩ := hs
    simp only at hz
    rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m <;> simp only [hd] at hz
    · simp at hz; subst hz; exact ⟨h1, h2, h3, Or.inl rfl⟩
    · simp at hz
      obtain ⟨c', -, rfl⟩ := hz
      exact ⟨h1, h2, h3, Or.inr ⟨tk, sess, h, wi, c, bv, km, c', rfl, rfl, hl, rfl⟩⟩

/-- Every outcome of Bob's initialization in the logged scheme keeps the log, and starts dead or
waiting for Alice's message with the long-term input `tk`. -/
theorem bobInit_logged_mem (tk : BobLT t) (s : UAKELog t)
    (z : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C) × UAKELog t)
    (hz : z ∈ support
      (((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).init tk).run s)) :
    z.2 = s ∧ (z.1.state = .dead ∨ ∃ sess, z.1.state = .awaiting tk sess ()) := by
  simp only [recipient, loggedHooks] at hz
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact ⟨rfl, Or.inl rfl⟩
  · simp only [StateT.run_bind] at hz
    obtain ⟨⟨a, s'⟩, ha, hz⟩ := support_bind_exists hz
    have hs' : s' = s := by
      simp [liftM, monadLift, MonadLift.monadLift, StateT.run_lift] at ha
      obtain ⟨_, _, _, h⟩ := ha
      exact h.symm
    subst hs'
    rcases a with _ | ⟨sess, u⟩
    · simp at hz; subst hz; exact ⟨rfl, Or.inl rfl⟩
    · simp at hz; subst hz; exact ⟨rfl, Or.inr ⟨sess, rfl⟩⟩

/-- The log has no record of Alice exactly while she is in `start`. -/
def UBInv (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : Prop :=
  x.2.alice = none ↔ ∃ uk, (x.1.challenge.state : AliceState t Msg (KM t)) = .start uk

/-- One step of the logged scheme: the sessions grow, Alice's record is kept once set, the list
of key material only grows, and a done challenge is kept. -/
def LStep (x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    Prop :=
  Grows x.1 y.1 ∧ (x.2.alice.isSome → y.2.alice = x.2.alice) ∧ (∃ l, y.2.pre = x.2.pre ++ l) ∧
    (x.1.challengeDone = true → y.1.challengeDone = true ∧ y.1.challenge = x.1.challenge)

theorem LStep.refl (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    LStep o ae prm msg hasOPK kind ideal x x :=
  ⟨Grows.refl _, fun _ => rfl, ⟨[], by simp⟩, fun h => ⟨h, rfl⟩⟩

theorem LStep.trans {x y z : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (h₁ : LStep o ae prm msg hasOPK kind ideal x y)
    (h₂ : LStep o ae prm msg hasOPK kind ideal y z) :
    LStep o ae prm msg hasOPK kind ideal x z := by
  obtain ⟨g₁, a₁, ⟨l₁, p₁⟩, d₁⟩ := h₁
  obtain ⟨g₂, a₂, ⟨l₂, p₂⟩, d₂⟩ := h₂
  refine ⟨g₁.trans g₂, fun h => ?_, ⟨l₁ ++ l₂, by rw [p₂, p₁, List.append_assoc]⟩, fun h => ?_⟩
  · rw [a₂ (by rw [a₁ h]; exact h), a₁ h]
  · obtain ⟨h', hc⟩ := d₁ h
    obtain ⟨h'', hc'⟩ := d₂ h'
    exact ⟨h'', hc'.trans hc⟩

/-- **One step of the logged scheme**, for both values of `ideal`: from a state with `UBInv`,
every step keeps `UBInv` and satisfies `LStep`. -/
theorem lstep_step (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : UBInv o ae prm msg hasOPK kind ideal x)
    (z) (hz : z ∈ support
      (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk) q).run x)) :
    UBInv o ae prm msg hasOPK kind ideal z.2 ∧ LStep o ae prm msg hasOPK kind ideal x z.2 := by
  refine flat_rel _ tk (UBInv o ae prm msg hasOPK kind ideal)
    (fun x y => UBInv o ae prm msg hasOPK kind ideal y ∧ LStep o ae prm msg hasOPK kind ideal x y)
    (fun x hx => ⟨hx, LStep.refl ..⟩) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx hd z hz
    rcases aliceStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk, B, key, enc, av, rec, c, hst, -, -, h1, h2⟩ | ⟨uk, av, enc, g, hst, h1, h2⟩
    · rw [h1, h2]; exact ⟨hx, LStep.refl ..⟩
    · rw [h1, h2]
      refine ⟨?_, Grows.refl _, fun h => ?_, ⟨[], by simp⟩, fun h => by simp [hd] at h⟩
      · simp [UBInv, chalNext]
      · exfalso
        have : s.alice = none := hx.2 ⟨uk, hst⟩
        simp [this] at h
    · rw [h1, h2]
      refine ⟨?_, Grows.refl _, fun _ => rfl, ⟨[], by simp⟩, fun h => by simp [hd] at h⟩
      have hs : s.alice ≠ none := fun h => by
        obtain ⟨u, hu⟩ := hx.1 h
        rw [hst] at hu; cases hu
      simp [UBInv, chalNext, hs]
  · intro e s sid ts w hx hts hk z hz
    obtain ⟨ha, ⟨l, hp⟩, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', hst, -, -, hr⟩
    · rw [hr]
      refine ⟨?_, Grows.refl _, fun _ => ha, ⟨l, hp⟩, fun h => ⟨h, rfl⟩⟩
      simp only [UBInv, ha]; exact hx
    · rw [hr]
      refine ⟨?_, ?_, fun _ => ha, ⟨l, hp⟩, fun h => ⟨h, rfl⟩⟩
      · simp only [UBInv, tNext, ha]; exact hx
      · refine grows_set e _ sid ts _ hts ?_ ?_
        · change bobPair (BobState.done tk' sess h bv km) = bobPair (ts.state : BobState ..)
          rw [hst]; rfl
        · exact (recordOne_prefix _ _ _).trans (recordOne_prefix _ _ _)
  · intro e s hx z hz
    obtain ⟨h2, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s z hz
    rw [h2]
    exact ⟨hx, grows_append e _ _, fun _ => rfl, ⟨[], by simp⟩, fun h => ⟨h, rfl⟩⟩
  · intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact ⟨hx, LStep.refl ..⟩
    · rcases hk : ts.key with _ | k <;> simp only [hk]
      · exact ⟨hx, LStep.refl ..⟩
      · refine ⟨hx, ?_, fun _ => rfl, ⟨[], by simp⟩, fun h => ⟨h, rfl⟩⟩
        exact grows_set e e.clock sid ts _ hts rfl (List.prefix_refl _)

/-- **A whole simulation of the logged scheme**: from a state with `UBInv`, every run ends in a
state with `UBInv` that satisfies `LStep` with the start. -/
theorem lstep_sim {α : Type} (tk : BobLT t)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : UBInv o ae prm msg hasOPK kind ideal x)
    (z) (hz : z ∈ support ((simulateQ (flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind ideal) tk) oa).run x)) :
    UBInv o ae prm msg hasOPK kind ideal z.2 ∧ LStep o ae prm msg hasOPK kind ideal x z.2 :=
  sim_rel _ _ (LStep o ae prm msg hasOPK kind ideal)
    (fun _ _ _ h₁ h₂ => LStep.trans o ae prm msg hasOPK kind ideal h₁ h₂)
    (fun q y hy z hz => lstep_step o ae prm msg hasOPK kind ideal tk q y hy z hz) oa x hx
    (LStep.refl ..) z hz

/-- `decapsErr` is kept by `LStep`. -/
theorem decapsErr_lstep (tk : BobLT t)
    {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (h : LStep o ae prm msg hasOPK kind ideal x y) (hd : decapsErr o tk x.1 x.2 = true) :
    decapsErr o tk y.1 y.2 = true := by
  obtain ⟨hg, ha, -, -⟩ := h
  unfold decapsErr at hd ⊢
  rcases hx : x.2.alice with _ | rec <;> rw [hx] at hd
  · cases hd
  rw [ha (by simp [hx]), hx]
  simp only [List.any_eq_true, List.mem_append] at hd ⊢
  obtain ⟨pq, hpq, hP⟩ := hd
  refine ⟨pq, ?_, hP⟩
  rcases hpq with hpq | hpq
  · exact Or.inl hpq
  · exact Or.inr (hg.mem_pairs pq hpq)

/-- `preHit` is kept by `LStep`. -/
theorem preHit_lstep
    {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (h : LStep o ae prm msg hasOPK kind ideal x y) (hp : preHit x.2 = true) :
    preHit y.2 = true := by
  obtain ⟨-, ha, ⟨l, hl⟩, -⟩ := h
  unfold preHit at hp ⊢
  rcases hx : x.2.alice with _ | rec <;> rw [hx] at hp
  · cases hp
  rw [ha (by simp [hx]), hx, hl]
  simp only [decide_eq_true_eq] at hp ⊢
  exact List.mem_append_left _ hp

/-- `predicted` is kept when the challenge is kept and the sessions grow. -/
theorem predicted_grows {e e' : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)}
    (hg : Grows e e') (hc : e'.challenge = e.challenge) (hp : predicted e = true) :
    predicted e' = true := by
  unfold predicted at hp ⊢
  rw [hc]
  split at hp
  swap
  · cases hp
  rename_i av ta hav hta
  simp only [hav, hta]
  simp only [List.any_eq_true] at hp ⊢
  obtain ⟨ts, hts, hP⟩ := hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hts
  obtain ⟨ts', h', hpair, htr⟩ := hg i _ (List.getElem?_eq_getElem hi)
  refine ⟨ts', List.mem_of_getElem? h', ?_⟩
  rw [hpair]
  simp only [Bool.and_eq_true] at hP ⊢
  refine ⟨hP.1, ?_⟩
  obtain ⟨-, h2⟩ := hP
  unfold startTime at h2 ⊢
  rcases he : e.tSessions[i].transcript.entries with _ | ⟨a, as⟩ <;> rw [he] at h2 htr
  · cases h2
  obtain ⟨l, hl⟩ := htr
  rw [← hl]
  exact h2

/-- Alice's state carries the key material of her core as its tag. -/
def ErA : AliceState t Msg (KM t) → Prop
  | .start _ => True
  | .sent _ av enc g => ∃ x : Keys t × t.CT, (aliceCore o av.params enc).1 = .ok (x.1, x.2, g)
  | .done _ av enc g => ∃ x : Keys t × t.CT, (aliceCore o av.params enc).1 = .ok (x.1, x.2, g)

/-- A done session of Bob carries the key material of his core under `o` as its tag. -/
def ErB : BobState t Unit (KM t) → Prop
  | .done _ _ _ bv g => ∃ k, bobCore o bv.params = .ok (k, g)
  | _ => True

/-- The tags of an environment of the logged scheme are the key material of the cores. -/
def ErInv (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false)) : Prop :=
  ErA o (e.challenge.state : AliceState t Msg (KM t)) ∧
    ∀ ts ∈ e.tSessions, ErB o (ts.state : BobState t Unit (KM t))

theorem erInv_set (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false))
    (he : ErInv o ae prm msg hasOPK kind e) (c sid : ℕ)
    (ts' : AKE.UAKE.TSession (uakeLogged o ae prm msg hasOPK kind false))
    (h : ErB o (ts'.state : BobState t Unit (KM t))) :
    ErInv o ae prm msg hasOPK kind { e with clock := c, tSessions := e.tSessions.set sid ts' } :=
  ⟨he.1, fun ts hts => by
    rcases List.mem_or_eq_of_mem_set hts with h' | rfl
    · exact he.2 ts h'
    · exact h⟩

/-- **The tag invariant** of the logged scheme with `ideal = false`: every step keeps
`ErInv`. -/
theorem erInv_step (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t)
    (hx : ErInv o ae prm msg hasOPK kind x.1)
    (z) (hz : z ∈ support
      (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk) q).run x)) :
    ErInv o ae prm msg hasOPK kind z.2.1 := by
  refine flat_rel _ tk (fun x => ErInv o ae prm msg hasOPK kind x.1)
    (fun _ y => ErInv o ae prm msg hasOPK kind y.1) (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx hd z hz
    rcases aliceStep_logged_mem o ae prm msg hasOPK kind false _ w s z hz with
      ⟨h1, -⟩ | ⟨uk, B, key, enc, av, rec, c, -, -, hacc, h1, -⟩ | ⟨uk, av, enc, g, hst, h1, -⟩
    · rw [h1]; exact hx
    · rw [h1]
      exact ⟨aliceAccept_km o prm uk B key enc av rec hacc, hx.2⟩
    · rw [h1]
      have := hx.1
      rw [hst] at this
      exact ⟨this, hx.2⟩
  · intro e s sid ts w hx hts hk z hz
    obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind false _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', -, -, hl, hr⟩
    · rw [hr]; exact hx
    · rw [hr]
      exact erInv_set o ae prm msg hasOPK kind e hx _ sid _
        (loggedBob_false_km o prm s tk' sess wi bv km hl)
  · intro e s hx z hz
    obtain ⟨-, hst⟩ := bobInit_logged_mem o ae prm msg hasOPK kind false tk s z hz
    refine ⟨hx.1, fun ts hts => ?_⟩
    rcases List.mem_append.1 hts with h' | h'
    · exact hx.2 ts h'
    · simp only [List.mem_singleton] at h'
      subst h'
      rcases hst with hst | ⟨sess, hst⟩
      · change ErB o z.1.state; erw [hst]; trivial
      · change ErB o z.1.state; erw [hst]; trivial
  · intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts <;> dsimp only
    · exact hx
    · rcases hk : ts.key with _ | k <;> dsimp only
      · exact hx
      · refine erInv_set o ae prm msg hasOPK kind e hx e.clock sid _ ?_
        exact hx.2 ts (List.mem_of_getElem? hts)

/-- A whole simulation of the logged scheme with `ideal = false` keeps `ErInv`. -/
theorem erInv_sim {α : Type} (tk : BobLT t)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t)
    (hx : ErInv o ae prm msg hasOPK kind x.1)
    (z) (hz : z ∈ support ((simulateQ (flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind false) tk) oa).run x)) :
    ErInv o ae prm msg hasOPK kind z.2.1 :=
  simulateQ_run_preserves_inv_of_query _ (fun y => ErInv o ae prm msg hasOPK kind y.1)
    (fun q y hy z hz => erInv_step o ae prm msg hasOPK kind tk q y hy z hz) oa x hx z hz

/-- **`LiveStarted` in the logged scheme**: every step keeps it and does not decrease the
clock. -/
theorem liveStarted_step (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : LiveStarted x.1) (z) (hz : z ∈ support
      (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk) q).run x)) :
    LiveStarted z.2.1 ∧ x.1.clock ≤ z.2.1.clock := by
  refine flat_rel _ tk (fun x => LiveStarted x.1)
    (fun x y => LiveStarted y.1 ∧ x.1.clock ≤ y.1.clock) (fun x hx => ⟨hx, le_rfl⟩)
    ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx hd z hz
    change LiveStarted e at hx
    have hle : e.clock ≤ (chalNext prm _ e w z.1).2.clock := by
      rcases z.1 with _ | _ | _ <;> simp [chalNext, AKE.UAKE.recordOne]
      omega
    have hts : (chalNext prm _ e w z.1).2.tSessions = e.tSessions := by
      rcases z.1 with _ | _ | _ <;> rfl
    exact ⟨hx.mono hts hle, hle⟩
  · intro e s sid ts w hx hts hk z hz
    change LiveStarted e at hx
    obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', hst, hw, -, hr⟩
    · rw [hr]; exact ⟨hx, le_rfl⟩
    · rw [hr]
      refine ⟨fun ts₀ h₀ hp => ?_, by simp [tNext, AKE.UAKE.recordOne]; omega⟩
      rcases List.mem_or_eq_of_mem_set h₀ with h₀ | rfl
      · obtain ⟨B, c₀, es, h1, h2⟩ := hx ts₀ h₀ hp
        exact ⟨B, c₀, es, h1, by simp [tNext, AKE.UAKE.recordOne]; omega⟩
      · have hp' : (bobPair (ts.state : BobState t Unit (KM t))).isSome := by
          rw [hst]; rfl
        obtain ⟨B, c₀, es, h1, h2⟩ := hx ts (List.mem_of_getElem? hts) hp'
        subst hw
        refine ⟨B, c₀, es ++ [(UMsg.initial wi c, e.clock), (UMsg.confirmation c', e.clock + 1)],
          ?_, by simp [tNext, AKE.UAKE.recordOne]; omega⟩
        simp [AKE.UAKE.recordOne, h1]
  · intro e s hx z hz
    change LiveStarted e at hx
    rcases recipient_init_mem _ tk s z hz with hr | ⟨sess, h, σ', hr⟩
    · rw [hr]
      refine ⟨fun ts₀ h₀ hp => ?_, by simp [openNext, AKE.UAKE.recordOpt]⟩
      rcases List.mem_append.1 h₀ with h₀ | h₀
      · obtain ⟨B, c₀, es, h1, h2⟩ := hx ts₀ h₀ hp
        exact ⟨B, c₀, es, h1, by simpa [openNext, AKE.UAKE.recordOpt] using h2⟩
      · simp only [List.mem_singleton] at h₀; subst h₀; cases hp
    · rw [hr]
      refine ⟨fun ts₀ h₀ hp => ?_, by simp [openNext, AKE.UAKE.recordOpt, AKE.UAKE.recordOne]⟩
      rcases List.mem_append.1 h₀ with h₀ | h₀
      · obtain ⟨B, c₀, es, h1, h2⟩ := hx ts₀ h₀ hp
        exact ⟨B, c₀, es, h1, by simp [openNext, AKE.UAKE.recordOpt, AKE.UAKE.recordOne]; omega⟩
      · simp only [List.mem_singleton] at h₀; subst h₀
        exact ⟨bundleOf prm tk σ' sess, e.clock, [],
          by simp [AKE.UAKE.recordOpt, AKE.UAKE.recordOne],
          by simp [openNext, AKE.UAKE.recordOpt, AKE.UAKE.recordOne]⟩
  · intro e s sid hx
    change LiveStarted e at hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts <;> dsimp only
    · exact ⟨hx, le_rfl⟩
    · rcases hk : ts.key with _ | k <;> dsimp only
      · exact ⟨hx, le_rfl⟩
      · refine ⟨fun ts₀ h₀ hp => ?_, le_rfl⟩
        rcases List.mem_or_eq_of_mem_set h₀ with h₀ | rfl
        · exact hx ts₀ h₀ hp
        · exact hx ts (List.mem_of_getElem? hts) hp

/-- A whole simulation of the logged scheme keeps `LiveStarted` and does not decrease the
clock. -/
theorem liveStarted_sim {α : Type} (tk : BobLT t)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : LiveStarted x.1) (z) (hz : z ∈ support ((simulateQ (flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind ideal) tk) oa).run x)) :
    LiveStarted z.2.1 ∧ x.1.clock ≤ z.2.1.clock :=
  sim_rel _ (fun y => LiveStarted y.1) (fun y y' => y.1.clock ≤ y'.1.clock)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun q y hy z hz => liveStarted_step o ae prm msg hasOPK kind ideal tk q y hy z hz)
    oa x hx le_rfl z hz

end Logged

end Invariants

end Protocols.Models.PQXDHGen.UAKE
