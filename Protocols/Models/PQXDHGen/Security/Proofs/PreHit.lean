/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Coll
import Protocols.Models.PQXDHGen.Security.Proofs.Eligible

/-!
# The bound on an early evaluation of Alice's key material

`preHitProb_le_aux` bounds the probability of `preHit` without `sigBad` in the Diffie-Hellman
logged run by `β.ch.steps * εdh`.

Without `sigBad`, Alice's accepted view has Bob's signed prekey and a drawn Kyber key (`GoodView`),
and the key material of her record was evaluated by a session of Bob before she accepted; this
frozen event `Bad2` is decided at the end of the challenge stage (`preHit_frozen`). In the challenge
stage the potential `pot` (the event, plus `εdh` per key material evaluated so far or by a
remaining step of Bob, while Alice has no record) does not increase in expectation
(`probEvent_simulateQ_le_potential`): a step of Bob spends one unit of the budget (`pot_stepT`);
on a bundle with a drawn Kyber key and Bob's signed prekey, Alice's acceptance is the same on every
draw (`accept_isSome`), and her accepted key material, whose third value is the agreement of her
fresh base key with the signed prekey, equals an earlier one with probability at most `εdh` per
earlier key material (`pot_alice`, by `AliceAgreeUnpredictable`); every other step keeps the
potential (`pot_free`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PreHit

open EnvMap OpSteps Invariants Flatten SigBad Coll

section Tsum

variable {β : Type}

theorem tsum_mono_support (mx : ProbComp β) (f g : β → ℝ≥0∞)
    (h : ∀ z ∈ support mx, f z ≤ g z) :
    ∑' z, Pr{let y ← mx}[y = z] * f z ≤ ∑' z, Pr{let y ← mx}[y = z] * g z := by
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support mx
  · exact mul_le_mul_right (h z hz) _
  · rw [show Pr{let y ← mx}[y = z] = 0 from
      (OracleComp.prEvent_eq_zero_iff _ _).2 fun y hy h => hz (h ▸ hy)]
    simp

theorem tsum_le_const (mx : ProbComp β) (f : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ z ∈ support mx, f z ≤ c) : ∑' z, Pr{let y ← mx}[y = z] * f z ≤ c := by
  refine (tsum_mono_support mx f (fun z => (if (fun _ : β => false) z = true then 1 else 0) + c)
    fun z hz => by simpa using h z hz).trans ?_
  refine (OracleComp.tsum_indicator_add_le mx (fun _ => false) c).trans ?_
  simp

theorem tsum_le_prEvent (mx : ProbComp β) (f : β → ℝ≥0∞) (B : β → Bool)
    (h : ∀ z ∈ support mx, f z ≤ if B z then 1 else 0) :
    ∑' z, Pr{let y ← mx}[y = z] * f z ≤ Pr{let y ← mx}[B y = true] := by
  refine (tsum_mono_support mx f (fun z => (if B z then 1 else 0) + 0)
    fun z hz => by simpa using h z hz).trans ?_
  simpa using OracleComp.tsum_indicator_add_le mx B 0

/-- A union bound over a list of events. -/
theorem pe_exists_le {γ : Type} (mx : ProbComp β) (L : List γ) (Q : γ → β → Prop) (ε : ℝ≥0∞)
    (h : ∀ d, Pr{let a ← mx}[Q d a] ≤ ε) : Pr{let a ← mx}[∃ d ∈ L, Q d a] ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons d L ih =>
    calc Pr{let a ← mx}[∃ d' ∈ d :: L, Q d' a] ≤
          Pr{let a ← mx}[Q d a] + Pr{let a ← mx}[∃ d' ∈ L, Q d' a] :=
          (prEvent_mono _ _ _ fun a ha => by simpa using ha).trans (prEvent_or_le _ _ _)
      _ ≤ ε + L.length * ε := add_le_add (h d) ih
      _ = (d :: L).length * ε := by simp; ring

end Tsum

section Wrapper

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
variable {σ η τ : Type} {H : Hooks t Msg C η τ (StateT σ ProbComp)}

variable (H) in
/-- **One step that is not a step of Bob.** As `flat_rel`, for a query other than `stepT`. -/
theorem flat_rel_noStep (tk : BobLT t) (P : AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (R : AKE.UAKE.Env (uakeSim prm H) × σ → AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (hq : ¬AKE.UAKE.IsStepQuery q)
    (hrefl : ∀ x, P x → R x x)
    (hU : ∀ e s w, q = Sum.inr (.stepChallenge w) → P (e, s) → e.challengeDone = false →
      ∀ z ∈ support (((initiator prm H).step e.challenge.state w).run s),
        R (e, s) ((chalNext prm H e w z.1).2, z.2))
    (hI : ∀ e s, P (e, s) → ∀ z ∈ support (((recipient prm H).init tk).run s),
        R (e, s) ((openNext prm H e z.1).2, z.2))
    (hR : ∀ e s sid, P (e, s) → R (e, s) ((revealNext prm H e sid).2, s))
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
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
    exact hI e s hx a ha
  · exact absurd rfl hq
  · rw [opImpl_revealT_run] at hz
    rw [mem_flat_pure _ _ _ hz]; exact hR e s sid hx
  · rw [opImpl_stepChallenge_run] at hz
    rcases hd : e.challengeDone <;> simp only [hd] at hz
    · obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
      exact hU e s w rfl hx hd a ha
    · rw [mem_flat_pure _ _ _ hz]; exact hrefl _ hx

end Wrapper

section Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) {ideal : Bool}

/-- Bob's step keeps Alice's record and adds at most one key material, only while she has no
record. -/
theorem bobStep_pre (st : BobState t Unit (KM t)) (w : UMsg t C) (s : UAKELog t)
    (z : AKE.UAKE.Party.StepResult (BobState t Unit (KM t)) (UMsg t C) × UAKELog t)
    (hz : z ∈ support
      (((recipient prm (loggedHooks o ae prm msg hasOPK kind ideal)).step st w).run s)) :
    z.2.alice = s.alice ∧ (z.2.pre = s.pre ∨ (s.alice = none ∧ ∃ km, z.2.pre = s.pre ++ [km])) := by
  rcases st with _ | ⟨tk, sess, h⟩ | ⟨tk, sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp only [recipient] at hz; simp at hz; subst hz; exact ⟨rfl, Or.inl rfl⟩)
  simp only [recipient, loggedHooks, StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hl : loggedBob o prm ideal s tk sess wi with _ | ⟨bv, km⟩ <;> simp only [hl] at hz
  · simp at hz; subst hz; exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨⟨x, s₁⟩, hs₁, hz⟩ := support_bind_exists hz
    have hs : s₁.alice = s.alice ∧
        (s₁.pre = s.pre ∨ (s.alice = none ∧ ∃ km, s₁.pre = s.pre ++ [km])) := by
      by_cases ha : s.alice.isNone = true
      · simp [ha, StateT.run_set] at hs₁
        obtain ⟨-, rfl⟩ := hs₁
        exact ⟨rfl, Or.inr ⟨Option.isNone_iff_eq_none.1 ha, km, rfl⟩⟩
      · simp [ha] at hs₁
        obtain ⟨-, rfl⟩ := hs₁
        exact ⟨rfl, Or.inl rfl⟩
    have hx : x = some (bv, km) := by
      by_cases ha : s.alice.isNone = true
      · simp [ha, StateT.run_set] at hs₁; exact hs₁.1
      · simp [ha] at hs₁; exact hs₁.1
    subst hx
    simp only at hz
    rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m <;> simp only [hd] at hz
    · simp at hz; subst hz; exact hs
    · simp at hz
      obtain ⟨c', -, rfl⟩ := hz
      exact hs

/-- **Alice's step on a bundle** from `start`, as a draw of `o.aliceDraw` followed by the
record of an accepted attempt. -/
theorem alice_run (tk : BobLT t) (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal))
    (s : UAKELog t) (uk : AliceLT t Msg) (B : Bundle t)
    (hst : (e.challenge.state : AliceState t Msg (KM t)) = .start uk)
    (hd : e.challengeDone = false) :
    ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      (Sum.inr (.stepChallenge (.bundle B)))).run (e, s) =
      o.aliceDraw B.kyber >>= fun ke => match aliceAccept o prm uk B ke.1 ke.2 with
        | none => pure (Sum.inr (), (e, s))
        | some (av, rec) => (fun c =>
            ((chalNext prm _ e (.bundle B) (.acceptAndSend (.sent uk av ke.2 rec.km)
                (.initial (wireOf prm B av) c) false)).1,
              ((chalNext prm _ e (.bundle B) (.acceptAndSend (.sent uk av ke.2 rec.km)
                (.initial (wireOf prm B av) c) false)).2, { s with alice := some rec }))) <$>
            ae.encrypt av.keys.chain (aliceAD av) uk.msg := by
  rw [flatImpl_inr_run, opImpl_stepChallenge_run]
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rcases e with ⟨c, ⟨st, tr⟩, d, ts⟩
  simp only at hst
  subst hst
  change (fun z => (z.1.1, (z.1.2, z.2))) <$> (((initiator prm
    (loggedHooks o ae prm msg hasOPK kind ideal)).step (.start uk) (.bundle B)).run s >>= fun p =>
    (pure (chalNext prm _ ⟨c, ⟨.start uk, tr⟩, d, ts⟩ (.bundle B) p.1) :
      StateT (UAKELog t) ProbComp _).run p.2) = _
  simp only [initiator, loggedHooks, StateT.run_bind, liftM_run_pc, bind_map_left, map_bind,
    bind_assoc, StateT.run_pure, pure_bind]
  refine bind_congr fun ke => ?_
  rcases aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩
  · simp [chalNext]; rfl
  · simp [StateT.run_modify, liftM_run_pc, chalNext]; rfl

omit [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
/-- On a bundle with a drawn Kyber key of the right shape, Alice's acceptance on a draw is her
eligibility, the same on every draw. -/
theorem accept_isSome {valid : EC t → Prop} {shape : PQ t → Prop} {good : t.Bytes → Prop}
    {cipher : t.CT → Prop} (h : ModelReqs o valid shape good cipher) (uk : AliceLT t Msg)
    (huk : valid uk.ik) (B : Bundle t) (k : PQ t) (hk : k ∈ support o.pqKeys) (hB : B.kyber = k.1)
    (ke : Ans t (EC t) × Ans t (t.Bytes × t.CT)) (hke : ke ∈ support (o.aliceDraw B.kyber)) :
    (aliceAccept o prm uk B ke.1 ke.2).isSome = aliceEligible o prm uk B := by
  have h1 := Eligible.aliceStep_ok_iff_eligible_aux o prm valid shape good cipher
    h.aliceDrawValid h.agreeGood h.agreeErrorPublic h.deriveReturns uk huk B k (h.pqShape k hk) hB
    ke hke
  have h2 := aliceAccept_map_fst o prm uk B ke.1 ke.2
  rw [← h1]
  rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at h2 <;>
    rcases ht : aliceTry o prm uk B ke.1 ke.2 with e | av' <;> rw [ht] at h2 <;>
    simp [Except.toOption] at h2 <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- The third value of Alice's key material is the agreement of her base key with the signed
prekey. -/
theorem aliceCore_d3 (p : AParams t) (enc : Ans t (t.Bytes × t.CT)) (k : Keys t) (c : t.CT)
    (km : KM t) (h : (aliceCore o p enc).1 = .ok (k, c, km)) :
    o.agree p.base.2 p.signed = .ok km.2.2.1 := by
  unfold aliceCore at h
  rcases h1 : o.agree p.identity.2 p.signed with e1 | d1 <;>
  rcases h2 : o.agree p.base.2 p.remote with e2 | d2 <;>
  rcases h3 : o.agree p.base.2 p.signed with e3 | d3 <;>
  simp [liftExcept, h1, h2, h3] at h <;> (try (cases h))
  rcases enc with e | ⟨ss, ct⟩
  · rcases hone : p.one with _ | y
    · simp [hone] at h; cases h
    · rcases h4 : o.agree p.base.2 y with _ | d4 <;> simp [hone, h4, Option.mapM] at h <;> cases h
  rcases hone : p.one with _ | y
  · rcases hd : o.derive d1 d2 d3 none ss with _ | kk <;> simp [hone, hd] at h
    · cases h
    · cases h; rfl
  · rcases h4 : o.agree p.base.2 y with _ | d4 <;> simp [hone, h4, Option.mapM] at h
    · cases h
    rcases hd : o.derive d1 d2 d3 (some d4) ss with _ | kk <;> simp [hd] at h
    · cases h
    · cases h; rfl

omit [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
/-- The facts of an accepted attempt of Alice: her step returned the view, on the drawn base
key; the view records the bundle's keys; the record holds her Kyber key and encapsulation, and
the third value of her key material is the agreement of the base key with the signed prekey. -/
theorem accept_facts (uk : AliceLT t Msg) (B : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT)) (av : AView t) (rec : AliceRec t)
    (h : aliceAccept o prm uk B key enc = some (av, rec)) :
    aliceTry o prm uk B key enc = .ok av ∧ key = .ok av.params.base ∧
      av.params.signed = B.signed ∧ av.params.kyber = B.kyber ∧
      o.agree av.params.base.2 B.signed = .ok rec.km.2.2.1 ∧ rec.pk = av.params.kyber ∧
      enc = .ok (rec.ss, rec.ct) := by
  have hok : aliceTry o prm uk B key enc = .ok av := by
    have h2 := aliceAccept_map_fst o prm uk B key enc
    rw [h] at h2
    cases h' : aliceTry o prm uk B key enc with
    | error e => rw [h'] at h2; cases h2
    | ok av' => rw [h'] at h2; cases h2; rfl
  obtain ⟨-, -, -, hs, hk, hb, -⟩ := aliceTry_ok_facts o prm uk B key enc av hok
  obtain ⟨x, hx⟩ := aliceAccept_km o prm uk B key enc av rec h
  have hd := aliceCore_d3 o av.params enc x.1 x.2 rec.km hx
  refine ⟨hok, hb, hs, hk, by rw [← hs]; exact hd, ?_⟩
  unfold aliceAccept at h
  rw [hok] at h
  rcases enc with e | ⟨ss, ct⟩
  · cases h
  simp only at h
  rcases hc : (aliceCore o av.params (.ok (ss, ct))).1 with e | ⟨k, c, km⟩ <;> rw [hc] at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- Alice's view has Bob's signed prekey and a drawn Kyber key. -/
def GoodView (tk : BobLT t) (av : AView t) : Prop :=
  av.params.signed = tk.spk.1 ∧ ∃ k ∈ support o.pqKeys, k.1 = av.params.kyber

/-- Alice's key material was evaluated earlier, on a good view. -/
def Bad2 (tk : BobLT t) (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    Prop :=
  ∃ rec av, x.2.alice = some rec ∧ rec.km ∈ x.2.pre ∧
    aliceView (x.1.challenge.state : AliceState t Msg (KM t)) = some av ∧ GoodView o tk av

open Classical in
/-- The potential: the bad event, plus `ε` per key material evaluated so far or still possible
while Alice has no record. -/
noncomputable def pot (ε : ℝ≥0∞) (tk : BobLT t) (b : ℕ)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : ℝ≥0∞ :=
  (if Bad2 o ae prm msg hasOPK kind tk x then 1 else 0) +
    (if x.2.alice = none then ε * (x.2.pre.length + b) else 0)

theorem pot_congr (ε : ℝ≥0∞) (tk : BobLT t) (b : ℕ)
    {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (hl : y.2 = x.2) (hv : aliceView (y.1.challenge.state : AliceState t Msg (KM t)) =
      aliceView (x.1.challenge.state : AliceState t Msg (KM t))) :
    pot o ae prm msg hasOPK kind ε tk b y = pot o ae prm msg hasOPK kind ε tk b x := by
  unfold pot Bad2; rw [hl, hv]

theorem pot_grow (ε : ℝ≥0∞) (tk : BobLT t) (b : ℕ)
    {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (ha : y.2.alice = x.2.alice) (hv : aliceView (y.1.challenge.state : AliceState t Msg (KM t)) =
      aliceView (x.1.challenge.state : AliceState t Msg (KM t)))
    (hp : y.2.pre = x.2.pre ∨ (x.2.alice = none ∧ ∃ km, y.2.pre = x.2.pre ++ [km])) :
    pot o ae prm msg hasOPK kind ε tk b y ≤ pot o ae prm msg hasOPK kind ε tk (b + 1) x := by
  unfold pot Bad2
  rw [ha, hv]
  rcases hp with hp | ⟨hn, km, hp⟩
  · rw [hp]
    gcongr
    split_ifs
    · gcongr; exact_mod_cast Nat.le_succ b
    · exact le_rfl
  · have hb : ¬∃ rec av, x.2.alice = some rec ∧ rec.km ∈ y.2.pre ∧
        aliceView (x.1.challenge.state : AliceState t Msg (KM t)) = some av ∧ GoodView o tk av :=
      fun ⟨rec, _, h, _⟩ => by rw [hn] at h; cases h
    have hb' : ¬∃ rec av, x.2.alice = some rec ∧ rec.km ∈ x.2.pre ∧
        aliceView (x.1.challenge.state : AliceState t Msg (KM t)) = some av ∧ GoodView o tk av :=
      fun ⟨rec, _, h, _⟩ => by rw [hn] at h; cases h
    rw [ite_eq_right hb, ite_eq_right hb', ite_eq_left hn, hp, List.length_append,
      List.length_singleton]
    exact le_of_eq (by simp only [hn, ↓reduceIte]; push_cast; ring)

/-- **A step of Bob** raises the potential by at most one unit of the budget. -/
theorem pot_stepT (ε : ℝ≥0∞) (tk : BobLT t) (b : ℕ) (sid : ℕ) (w : UMsg t C)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      (Sum.inr (.stepT sid w))).run x)) :
    pot o ae prm msg hasOPK kind ε tk b z.2 ≤ pot o ae prm msg hasOPK kind ε tk (b + 1) x := by
  rcases x with ⟨e, s⟩
  rw [flatImpl_inr_run, opImpl_stepT_run] at hz
  rcases h : e.tSessions[sid]? with _ | ts <;> simp only [h] at hz
  · rw [mem_flat_pure _ _ _ hz]
    exact pot_grow o ae prm msg hasOPK kind ε tk b rfl rfl (Or.inl rfl)
  rcases hk : ts.key with _ | k <;> simp only [hk] at hz
  swap
  · rw [mem_flat_pure _ _ _ hz]
    exact pot_grow o ae prm msg hasOPK kind ε tk b rfl rfl (Or.inl rfl)
  obtain ⟨a, ha, rfl⟩ := mem_flat_bind_pure _ _ s z hz
  obtain ⟨hal, hpre⟩ := bobStep_pre o ae prm msg hasOPK kind _ w s a ha
  have hch := (tNext_clock prm e sid ts w a.1).1
  exact pot_grow o ae prm msg hasOPK kind ε tk b (x := (e, s)) hal (by rw [hch]) hpre

/-- **Alice's step on a bundle** from `start` does not raise the expected potential. -/
theorem pot_alice {valid : EC t → Prop} {shape : PQ t → Prop} {good : t.Bytes → Prop}
    {cipher : t.CT → Prop} (h : ModelReqs o valid shape good cipher) (εdh : ℝ)
    (hdh : AliceAgreeUnpredictable o valid εdh) (hε0 : 0 ≤ εdh) (uk : AliceLT t Msg)
    (tk : BobLT t) (huk : valid uk.ik) (hspk : valid tk.spk) (b : ℕ) (B : Bundle t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t)
    (hst : (e.challenge.state : AliceState t Msg (KM t)) = .start uk) (hs : s.alice = none)
    (hd : e.challengeDone = false) :
    ∑' z, Pr{let y ← ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
        (Sum.inr (.stepChallenge (.bundle B)))).run (e, s)}[y = z] *
        pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b z.2 ≤
      pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b (e, s) := by
  classical
  have hx : pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b (e, s) =
      ENNReal.ofReal εdh * (s.pre.length + b) := by
    unfold pot Bad2
    rw [ite_eq_right (fun ⟨_, _, h, _⟩ => by simp [hs] at h), ite_eq_left hs, zero_add]
  rw [alice_run o ae prm msg hasOPK kind tk e s uk B hst hd, hx]
  -- the accepted outcomes
  have hacc : ∀ (ke : Ans t (EC t) × Ans t (t.Bytes × t.CT)) av rec,
      aliceAccept o prm uk B ke.1 ke.2 = some (av, rec) →
      ∀ z ∈ support ((fun c =>
          ((chalNext prm _ e (.bundle B) (.acceptAndSend (.sent uk av ke.2 rec.km)
              (.initial (wireOf prm B av) c) false)).1,
            ((chalNext prm _ e (.bundle B) (.acceptAndSend (.sent uk av ke.2 rec.km)
              (.initial (wireOf prm B av) c) false)).2, { s with alice := some rec }))) <$>
          ae.encrypt av.keys.chain (aliceAD av) uk.msg),
        z.2.2 = { s with alice := some rec } ∧
          aliceView (z.2.1.challenge.state : AliceState t Msg (KM t)) = some av := by
    intro ke av rec _ z hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨c, -, rfl⟩ := hz
    exact ⟨rfl, rfl⟩
  by_cases hG : (B.signed = tk.spk.1 ∧ ∃ k ∈ support o.pqKeys, k.1 = B.kyber) ∧
      aliceEligible o prm uk B = true
  · obtain ⟨⟨hsg, k, hk, hkB⟩, hel⟩ := hG
    refine (tsum_le_prEvent _ _ (fun z => decide (Bad2 o ae prm msg hasOPK kind tk z.2))
      fun z hz => ?_).trans ?_
    · obtain ⟨ke, hke, hz⟩ := support_bind_exists hz
      have hsome := accept_isSome o prm h uk huk B k hk hkB.symm ke hke
      rw [hel] at hsome
      rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at hsome hz
      · cases hsome
      obtain ⟨h1, -⟩ := hacc ke av rec ha z hz
      unfold pot
      simp only [h1, reduceCtorEq, ↓reduceIte, add_zero]
      split_ifs <;> simp_all
    · refine (pe_bind_le_of_imp _ _ _ (fun ke => ∃ d ∈ s.pre.map (fun km => km.2.2.1),
        ∃ a, ke.1 = .ok a ∧ o.agree a.2 tk.spk.1 = .ok d) fun ke hke z hz hb => ?_).trans ?_
      · simp only [decide_eq_true_eq] at hb
        rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at hz
        · simp at hz; subst hz
          obtain ⟨rec, _, h1, _⟩ := hb; simp [hs] at h1
        obtain ⟨h1, h2⟩ := hacc ke av rec ha z hz
        obtain ⟨rec', av', hr, hm, -⟩ := hb
        rw [h1] at hr hm
        simp only [Option.some.injEq] at hr
        subst hr
        obtain ⟨-, hkey, -, -, hagree, -⟩ := accept_facts o prm uk B ke.1 ke.2 av rec ha
        exact ⟨rec.km.2.2.1, List.mem_map_of_mem hm, av.params.base, hkey,
          by rw [← hsg]; exact hagree⟩
      · refine (pe_exists_le _ _ _ (ENNReal.ofReal εdh) fun d => ?_).trans ?_
        · have := hdh B.kyber tk.spk hspk d
          exact (ENNReal.le_ofReal_iff_toReal_le (Union.prEvent_ne_top _ _) hε0).2 this
        · rw [List.length_map, mul_comm]
          gcongr
          exact le_self_add
  · refine tsum_le_const _ _ _ fun z hz => ?_
    obtain ⟨ke, hke, hz⟩ := support_bind_exists hz
    rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at hz
    · simp at hz; subst hz; exact le_of_eq hx
    obtain ⟨h1, h2⟩ := hacc ke av rec ha z hz
    have hnb : ¬Bad2 o ae prm msg hasOPK kind tk z.2 := by
      rintro ⟨rec', av', -, -, hv, hsg, k, hk, hkB⟩
      rw [h2] at hv
      simp only [Option.some.injEq] at hv
      subst hv
      obtain ⟨-, -, hs1, hk1, -⟩ := accept_facts o prm uk B ke.1 ke.2 av rec ha
      have hsome := accept_isSome o prm h uk huk B k hk (by rw [← hk1, hkB]) ke hke
      rw [ha] at hsome
      exact hG ⟨⟨hs1 ▸ hsg, k, hk, hkB.trans hk1⟩, hsome.symm⟩
    unfold pot
    simp [hnb, h1]

/-- **Every step other than Bob's** does not raise the expected potential. -/
theorem pot_free {valid : EC t → Prop} {shape : PQ t → Prop} {good : t.Bytes → Prop}
    {cipher : t.CT → Prop} (h : ModelReqs o valid shape good cipher) (εdh : ℝ)
    (hdh : AliceAgreeUnpredictable o valid εdh) (hε0 : 0 ≤ εdh) (uk : AliceLT t Msg)
    (tk : BobLT t) (huk : valid uk.ik) (hspk : valid tk.spk) (b : ℕ)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (hq : ¬AKE.UAKE.IsStepQuery q)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : AliceOk o ae prm msg hasOPK kind uk x) :
    ∑' z, Pr{let y ← ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
        q).run x}[y = z] * pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b z.2 ≤
      pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b x := by
  rcases x with ⟨e, s⟩
  -- the case of Alice's step on a bundle from `start`
  by_cases hA : ∃ B, q = Sum.inr (.stepChallenge (.bundle B)) ∧ e.challengeDone = false ∧
    ∃ uk', (e.challenge.state : AliceState t Msg (KM t)) = .start uk'
  · obtain ⟨B, rfl, hd, uk', hst⟩ := hA
    have hx' := hx
    unfold AliceOk at hx'
    rw [hst] at hx'
    obtain ⟨rfl, -, hs⟩ := hx'
    exact pot_alice o ae prm msg hasOPK kind h εdh hdh hε0 _ tk huk hspk b B e s hst hs hd
  -- every other step keeps the log and Alice's view
  refine tsum_le_const _ _ _ fun z hz => le_of_eq ?_
  refine flat_rel_noStep _ tk (fun y => y = (e, s))
    (fun _ y => pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b y =
      pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk b (e, s)) q hq (fun _ h => by rw [h])
    ?_ ?_ ?_ (e, s) rfl z hz
  · rintro e' s' w hqw hes hd z hz
    cases hes
    rcases aliceStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk', B, key, enc, av, rec, c, hst, hw, -⟩ | ⟨uk', av, enc, g, hst, h1, h2⟩
    · rw [h1, h2]; rfl
    · exact absurd ⟨B, by rw [hqw, hw], hd, uk', hst⟩ hA
    · rw [h1]
      refine pot_congr o ae prm msg hasOPK kind _ tk b h2 ?_
      change aliceView (AliceState.done uk' av enc g : AliceState t Msg (KM t)) = _
      rw [hst]; rfl
  · rintro e' s' hes z hz
    cases hes
    obtain ⟨h0, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s z hz
    exact pot_congr o ae prm msg hasOPK kind _ tk b h0
      (by rw [(openNext_clock prm e z.1).1])
  · rintro e' s' sid hes
    cases hes
    exact pot_congr o ae prm msg hasOPK kind _ tk b rfl
      (by rw [(revealNext_clock prm e sid).1])

/-- **The challenge stage of the Diffie-Hellman logged scheme.** The frozen bad event holds at
its end with probability at most `εdh` per step of Bob. -/
theorem stage_preHit {valid : EC t → Prop} {shape : PQ t → Prop} {good : t.Bytes → Prop}
    {cipher : t.CT → Prop} (h : ModelReqs o valid shape good cipher) (εdh : ℝ)
    (hdh : AliceAgreeUnpredictable o valid εdh) (hε0 : 0 ≤ εdh) (uk : AliceLT t Msg)
    (tk : BobLT t) (huk : valid uk.ik) (hspk : valid tk.spk) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) (q : ℕ)
    (hq : oa.IsQueryBoundP AKE.UAKE.IsStepQuery q) :
    Pr{let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      oa).run (initE uk, (⟨none, []⟩ : UAKELog t))}[Bad2 o ae prm msg hasOPK kind tk z.2] ≤
      ENNReal.ofReal εdh * q := by
  classical
  have h := probEvent_simulateQ_le_potential
    (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk) AKE.UAKE.IsStepQuery
    (AliceOk o ae prm msg hasOPK kind uk) (Bad2 o ae prm msg hasOPK kind tk)
    (pot o ae prm msg hasOPK kind (ENNReal.ofReal εdh) tk)
    (fun q x hx z hz => (aliceOk_step o ae prm msg hasOPK kind uk tk q x hx z hz).1)
    (fun b x _ hb => by unfold pot; rw [ite_eq_left hb]; exact le_self_add)
    (fun q x b _ hq => by
      rcases q with u | op
      · simp at hq
      rcases op with _ | ⟨sid, w⟩ | _ | _ <;> simp at hq
      exact tsum_le_const _ _ _ fun z hz =>
        pot_stepT o ae prm msg hasOPK kind _ tk b sid w x z hz)
    (fun q x b hx hq => pot_free o ae prm msg hasOPK kind h εdh hdh hε0 uk tk huk hspk b q hq x hx)
    oa q hq (initE uk, ⟨none, []⟩) ⟨rfl, rfl, rfl⟩
  refine h.trans (le_of_eq ?_)
  unfold pot
  simp [Bad2, initE, aliceView]

/-- The facts of a setup draw: the empty log, drawn curve25519 keys for Alice's identity and
Bob's signed prekey, and a drawn last-resort pair for last-resort keys only. -/
theorem setup_mem (p : (AliceLT t Msg × BobLT t) × UAKELog t)
    (hp : p ∈ support ((loggedHooks o ae prm msg hasOPK kind ideal).setup.run ⟨none, []⟩)) :
    p.2 = ⟨none, []⟩ ∧ p.1.1.ik ∈ support o.ecKeys ∧ p.1.2.spk ∈ support o.ecKeys ∧
      (∀ pq σ, p.1.2.lr = some (pq, σ) → pq ∈ support o.pqKeys) ∧
      (kind = .oneTime → p.1.2.lr = none) := by
  simp only [loggedHooks, liftM_run_pc, support_map, Set.mem_image] at hp
  obtain ⟨⟨uk, tk⟩, hu, rfl⟩ := hp
  simp only [uakeSetup] at hu
  obtain ⟨ikA, hA, hu⟩ := support_bind_exists hu
  obtain ⟨ikB, -, hu⟩ := support_bind_exists hu
  obtain ⟨spk, hspk, hu⟩ := support_bind_exists hu
  obtain ⟨σ, -, hu⟩ := support_bind_exists hu
  obtain ⟨lr, hlr, hu⟩ := support_bind_exists hu
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨h1, h2⟩ := lastResortDraw_mem o kind ikB lr hlr
  exact ⟨rfl, hA, hspk, h1, h2⟩

/-- In a stage with a done challenge, Alice's record is kept, and so is the list of key material
once she has a record. -/
def PostLog (x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    Prop :=
  x.1.challengeDone = true →
    y.1.challengeDone = true ∧ y.2.alice = x.2.alice ∧ (x.2.alice.isSome → y.2.pre = x.2.pre)

theorem postLog_sim (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) (z)
    (hz : z ∈ support ((simulateQ (flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind ideal) tk) oa).run x)) :
    PostLog o ae prm msg hasOPK kind x z.2 := by
  refine (sim_rel _ (fun _ => True) (PostLog o ae prm msg hasOPK kind) ?_ ?_ oa x trivial
    (fun h => ⟨h, rfl, fun _ => rfl⟩) z hz).2
  · intro x y z h1 h2 hx
    obtain ⟨hy, ha, hp⟩ := h1 hx
    obtain ⟨hz, ha', hp'⟩ := h2 hy
    exact ⟨hz, ha'.trans ha, fun h => (hp' (by rw [ha]; exact h)).trans (hp h)⟩
  · intro q x _ z hz
    refine ⟨trivial, fun hd => ⟨done_step o ae prm msg hasOPK kind tk q x hd z hz, ?_⟩⟩
    refine flat_rel _ tk (fun x => x.1.challengeDone = true)
      (fun x y => y.2.alice = x.2.alice ∧ (x.2.alice.isSome → y.2.pre = x.2.pre))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) ?_ ?_ ?_ ?_ q x hd z hz
    · intro e s w hx hd'; simp [hd'] at hx
    · intro e s sid ts w _ _ _ z hz
      obtain ⟨hal, hpre⟩ := bobStep_pre o ae prm msg hasOPK kind _ w s z hz
      refine ⟨hal, fun hs => ?_⟩
      rcases hpre with hpre | ⟨hn, -⟩
      · exact hpre
      · simp [hn] at hs
    · intro e s _ z hz
      obtain ⟨h0, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s z hz
      rw [h0]; exact ⟨rfl, fun _ => rfl⟩
    · intro e s sid _; exact ⟨rfl, fun _ => rfl⟩

end Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- `preHit` without `sigBad` at the end of the run implies the frozen bad event at the end of
the challenge stage. -/
theorem preHit_frozen (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (y) (hy : y ∈ support (Split.nfL o ae prm msg hasOPK kind false
      ⟨A.State, A.challenge, A.post⟩))
    (hE : preHit y.sPo = true ∧ sigBad kind y.tk y.envCh = false) :
    Bad2 o ae prm msg hasOPK kind y.tk (y.envCh, y.sCh) := by
  unfold Split.nfL runNF at hy
  obtain ⟨p, hp, hy⟩ := support_bind_exists hy
  obtain ⟨b, -, hy⟩ := support_bind_exists hy
  obtain ⟨z, hz, hy⟩ := support_bind_exists hy
  obtain ⟨K1, -, hy⟩ := support_bind_exists hy
  obtain ⟨w, hw, hy⟩ := support_bind_exists hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  obtain ⟨hp2, -, -, hlr, -⟩ := setup_mem o ae prm msg hasOPK kind p hp
  rw [hp2] at hz
  obtain ⟨hA, hP⟩ := stageL_inv o ae prm msg hasOPK kind A p.1.1 p.1.2 hlr z hz
  obtain ⟨-, hal, hpre⟩ :=
    postLog_sim o ae prm msg hasOPK kind p.1.2 _ (doneE z.2.1, z.2.2) w hw rfl
  obtain ⟨h1, h2⟩ := hE
  simp only at h1 h2 hal hpre ⊢
  unfold preHit at h1
  rcases hr : w.2.2.alice with _ | rec <;> rw [hr] at h1
  · cases h1
  rw [hr] at hal
  have hpre' := hpre (by rw [← hal]; rfl)
  simp only [decide_eq_true_eq] at h1
  rw [hpre'] at h1
  unfold AliceOk at hA
  unfold sigBad at h2
  split at hA
  · rename_i uk h; obtain ⟨-, -, h⟩ := hA; rw [h] at hal; cases hal
  all_goals
    rename_i uk av enc g hst
    obtain ⟨B, c, es, key, rec', -, -, -, hal'⟩ := hA
    rw [hal'] at hal
    simp only [Option.some.injEq] at hal
    have hv : aliceView (z.2.1.challenge.state : AliceState t Msg (KM t)) = some av := by
      rw [hst]; rfl
    rw [hv] at h2
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨rec, av, by rw [hal]; exact hal', h1, hv, h2.1, ?_⟩
    obtain ⟨-, hpub⟩ := h2
    unfold kyberPublished at hpub
    split at hpub
    · simp only [Option.any_eq_true, decide_eq_true_eq] at hpub
      obtain ⟨⟨pq, σ⟩, hl, hpk⟩ := hpub
      exact ⟨pq, hlr pq σ hl, hpk⟩
    · simp only [decide_eq_true_eq] at hpub
      obtain ⟨ts, hts, pq, hpq, hpk⟩ := mem_sessionKybers prm z.2.1 _ hpub
      exact ⟨pq, hP ts hts pq hpq, hpk⟩

/-- **The early-evaluation bound.** The probability of `preHit` without `sigBad` in the
Diffie-Hellman logged run is at most `β.ch.steps * εdh`. -/
theorem preHitProb_le_aux (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (εdh : ℝ) (hdh : AliceAgreeUnpredictable o valid εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    preHitProb o ae prm msg hasOPK kind A ≤ (β.ch.steps : ℝ) * εdh := by
  obtain ⟨k₀, hk₀⟩ := support_nonempty o.ecKeys
  obtain ⟨pq₀, hpq₀⟩ := support_nonempty o.pqKeys
  obtain ⟨z₀, hz₀⟩ := support_nonempty (o.aliceDraw pq₀.1)
  obtain ⟨-, ss₀, -, -, -⟩ := h.aliceDrawValid pq₀ (h.pqShape pq₀ hpq₀) z₀ hz₀
  have hε0 : 0 ≤ εdh := le_trans ENNReal.toReal_nonneg (hdh pq₀.1 k₀ (h.ecValid k₀ hk₀) ss₀)
  have hle : Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A}[
      (preHit x.2 && !sigBad kind x.1.tk x.1.envCh) = true] ≤
      ENNReal.ofReal εdh * β.ch.steps := by
    unfold loggedRun
    rw [simRun_logged, Erasure.pe_map1]
    refine (Split.prefix_le o ae prm msg hasOPK kind false ⟨A.State, A.challenge, A.post⟩ _
      (fun w => Bad2 o ae prm msg hasOPK kind w.1.2 (w.1.1, w.2)) fun y hy hE => ?_).trans ?_
    · simp only [mkRun, Bool.and_eq_true, Bool.not_eq_true'] at hE
      exact preHit_frozen o ae prm msg hasOPK kind A y hy hE
    · unfold Split.chL chNF
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
      obtain ⟨hp2, huk, hspk, -, -⟩ := setup_mem o ae prm msg hasOPK kind p hp
      rw [bind_pure_comp, Erasure.pe_map1, hp2]
      exact stage_preHit o ae prm msg hasOPK kind h εdh hdh hε0 p.1.1 p.1.2
        (h.ecValid _ huk) (h.ecValid _ hspk) _ _ (hβ.1 p.1.1 none).2.1
  unfold preHitProb
  have hr : ENNReal.ofReal εdh * (β.ch.steps : ℝ≥0∞) = ENNReal.ofReal ((β.ch.steps : ℝ) * εdh) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
  rw [hr] at hle
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

end PreHit

end Protocols.Models.PQXDHGen.UAKE
