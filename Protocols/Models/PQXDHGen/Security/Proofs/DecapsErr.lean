/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PreHit
import Protocols.Models.PQXDHGen.Security.Proofs.QueryBoundsSteps

/-!
# The bound on a decapsulation error

`decapsErrProb_le_aux` bounds the probability of `decapsErr` without `sigBad` or `coll` in the
post-quantum logged run by `mult kind β * δ`.

The failure probability `pf` of a Kyber pair is the probability that Alice's draw on its public
key returns no encapsulation that the pair decapsulates; over a drawn pair it is at most `δ`
(`kem_fail_le`, by `KemDeltaCorrect`). Without `coll`, a failing pair with Alice's key belongs to a
session that started no later than Alice, or is the last-resort pair; this frozen event `Bad3` is
decided at the end of the challenge stage (`decaps_frozen`). In the challenge stage the potential
`pot3` (the event, plus, while Alice has no record, the failure probabilities of the pairs at risk
and `δ` per remaining opening for one-time keys) does not increase in expectation: an opening adds
the failure probability of its new pair, at most `δ` on average (`openT_reserve`); on a bundle with
a drawn Kyber key Alice's acceptance is the same on every draw, so her attempt fails for a pair at
risk with at most its failure probability (`pot3_alice`); every other step keeps the potential.
For a last-resort key the setup's pair fails with probability at most `δ` (`setup_lr_le`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace DecapsErr

open EnvMap OpSteps Invariants Flatten SigBad Coll PreHit

section Kem

variable {t : Types} (o : Ops t)

/-- A Kyber secret key fails on a draw of Alice: the draw returns no key pair and encapsulation,
or the key does not decapsulate the ciphertext to the secret. -/
def fails (sk : t.SK) (z : Ans t (EC t) × Ans t (t.Bytes × t.CT)) : Prop :=
  ¬∃ a ss ct, z = (.ok a, .ok (ss, ct)) ∧ o.decaps sk ct = .ok ss

/-- The probability that a Kyber pair fails on Alice's draw on its public key. -/
noncomputable def pf (pq : PQ t) : ℝ≥0∞ :=
  Pr{let z ← o.aliceDraw pq.1}[fails o pq.2 z]

theorem kem_fail_le (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    Pr{let pq ← o.pqKeys; let z ← o.aliceDraw pq.1}[fails o pq.2 z] ≤ δ := by
  have h1 := (kemOf_deltaCorrect_iff o δ).1 hδ
  have h2 : Pr{let pq ← o.pqKeys; let z ← o.aliceDraw pq.1}[fails o pq.2 z] =
      Pr{let b ← kemOK o}[b = false] := by
    unfold kemOK
    simp only [map_bind]
    refine Experiments.pe_congr _ _ _ fun pq => ?_
    rw [show Pr{let x ← o.aliceDraw pq.1}[fails o pq.2 x] =
      prEvent (o.aliceDraw pq.1 >>= fun x => pure (fails o pq.2 x)) by rw [bind_pure_comp]]
    refine Experiments.pe_congr _ _ _ fun z => ?_
    rcases z with ⟨g | a, e | ⟨ss, ct⟩⟩
    · simp [fails]
    · simp [fails]
    · simp [fails]
    · rcases hd : o.decaps pq.2 ct with x | ss'
      · simp [fails, hd]
      · by_cases hs : ss' = ss
        · simp [fails, hd, hs]
        · have hs' : ¬ss = ss' := fun h => hs h.symm
          simp [fails, hd, hs, hs']
  rw [h2]
  have h3 := prEvent_add_prEvent_not_eq_prEvent_true (kemOK o) (fun b => b = true)
  rw [Erasure.pe_true_one] at h3
  simp only [Bool.not_eq_true] at h3
  have h4 : Pr{let b ← kemOK o}[b = false] + (1 - δ) ≤ Pr{let b ← kemOK o}[b = false] +
      Pr{let b ← kemOK o}[b = true] := add_le_add le_rfl h1
  rw [add_comm (Pr{let b ← kemOK o}[b = false]) (Pr{let b ← kemOK o}[b = true]), h3] at h4
  have h5 : (1 : ℝ≥0∞) ≤ δ + (1 - δ) := le_add_tsub
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).1
    (h4.trans h5)

theorem pe_bind_tsum {α β : Type} (mx : ProbComp α) (g : α → ProbComp β) (P : β → Prop) :
    Pr{let y ← mx >>= g}[P y] = ∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← g x}[P y] := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, OracleComp.lintegral_evalDist_eq_tsum_aux]

theorem pe_bind_map {α β : Type} (mx : ProbComp α) (g : α → ProbComp β) (P : β → Prop) :
    Pr{let y ← mx >>= g}[P y] = prEvent (mx >>= fun x => (fun y => P y) <$> g x) := by
  change prEvent ((fun y => P y) <$> (mx >>= g)) = _
  rw [map_bind]

/-- A union bound with a sum over a list of events. -/
theorem pe_exists_sum {α β : Type} (mx : ProbComp α) (L : List β) (Q : β → α → Prop) :
    Pr{let a ← mx}[∃ d ∈ L, Q d a] ≤ (L.map fun d => Pr{let a ← mx}[Q d a]).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    calc Pr{let a ← mx}[∃ d' ∈ d :: L, Q d' a] ≤
          Pr{let a ← mx}[Q d a] + Pr{let a ← mx}[∃ d' ∈ L, Q d' a] :=
          (prEvent_mono _ _ _ fun a ha => by simpa using ha).trans (prEvent_or_le _ _ _)
      _ ≤ Pr{let a ← mx}[Q d a] + (L.map fun d => Pr{let a ← mx}[Q d a]).sum :=
          add_le_add le_rfl ih
      _ = _ := by simp

theorem tsum_affine_le {β : Type} (mx : ProbComp β) (g f : β → ℝ≥0∞) (A c : ℝ≥0∞)
    (h : ∀ z ∈ support mx, g z ≤ A + c * f z) :
    ∑' z, Pr{let y ← mx}[y = z] * g z ≤ A + c * ∑' z, Pr{let y ← mx}[y = z] * f z := by
  refine (tsum_mono_support mx g _ h).trans ?_
  simp only [mul_add, ENNReal.tsum_add]
  refine add_le_add (tsum_le_const mx (fun _ => A) A fun _ _ => le_rfl) (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext z; ring

end Kem

section Wrapper

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
variable {σ η τ : Type} {H : Hooks t Msg C η τ (StateT σ ProbComp)}

variable (H) in
/-- As `flat_rel`, with the query known in each case. -/
theorem flat_rel_q (tk : BobLT t) (P : AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (R : AKE.UAKE.Env (uakeSim prm H) × σ → AKE.UAKE.Env (uakeSim prm H) × σ → Prop)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (hrefl : ∀ x, P x → R x x)
    (hU : ∀ e s w, q = Sum.inr (.stepChallenge w) → P (e, s) → e.challengeDone = false →
      ∀ z ∈ support (((initiator prm H).step e.challenge.state w).run s),
        R (e, s) ((chalNext prm H e w z.1).2, z.2))
    (hT : ∀ e s sid ts w, P (e, s) → e.tSessions[sid]? = some ts → ts.key = none →
      ∀ z ∈ support (((recipient prm H).step ts.state w).run s),
        R (e, s) ((tNext prm H e sid ts w z.1).2, z.2))
    (hI : ∀ e s, q = Sum.inr .openT → P (e, s) →
      ∀ z ∈ support (((recipient prm H).init tk).run s),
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
    exact hI e s rfl hx a ha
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
      exact hU e s w rfl hx hd a ha
    · rw [mem_flat_pure _ _ _ hz]; exact hrefl _ hx

end Wrapper

section Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) {ideal : Bool}

/-- A Kyber secret key does not decapsulate Alice's ciphertext to her secret. -/
def failsRec (sk : t.SK) (rec : AliceRec t) : Prop := o.decaps sk rec.ct ≠ .ok rec.ss

/-- The Kyber pairs at risk for Alice's record: for one-time keys, the pairs of the sessions of
the trace `tr` that started no later than Alice's start time `ta`; for a last-resort key, its
pair. -/
def Risky (tk : BobLT t) (tr : List (Option (PQ t) × Option ℕ)) (ta : Option ℕ) (pq : PQ t) :
    Prop :=
  match kind with
  | .oneTime => ∃ p ∈ tr, p.1 = some pq ∧ ∃ tb a, p.2 = some tb ∧ ta = some a ∧ tb ≤ a
  | .lastResort => ∃ σ, tk.lr = some (pq, σ)

/-- A pair at risk with Alice's Kyber key fails for her record. -/
def Bad3 (tk : BobLT t)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : Prop :=
  ∃ rec, x.2.alice = some rec ∧ ∃ pq, Risky kind tk (trace x.1)
    (startTime x.1.challenge.transcript) pq ∧ pq.1 = rec.pk ∧ failsRec o pq.2 rec

/-- The pairs that Alice's record could still hit. -/
noncomputable def pairs (tk : BobLT t)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : List (PQ t) :=
  match kind with
  | .oneTime => (trace x.1).filterMap Prod.fst
  | .lastResort => (tk.lr.map Prod.fst).toList

open Classical in
/-- The potential: the bad event, plus, while Alice has no record, the failure probabilities of
the pairs at risk and `δ` per possible opening. -/
noncomputable def pot3 (δ : ℝ≥0∞) (tk : BobLT t) (b : ℕ)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : ℝ≥0∞ :=
  (if Bad3 o ae prm msg hasOPK kind tk x then 1 else 0) +
    (if x.2.alice = none then ((pairs o ae prm msg hasOPK kind tk x).map (pf o)).sum + b * δ
      else 0)

theorem pot3_congr (δ : ℝ≥0∞) (tk : BobLT t) (b : ℕ)
    {x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t}
    (htr : trace y.1 = trace x.1)
    (hst : startTime y.1.challenge.transcript = startTime x.1.challenge.transcript)
    (ha : y.2.alice = x.2.alice) :
    pot3 o ae prm msg hasOPK kind δ tk b y = pot3 o ae prm msg hasOPK kind δ tk b x := by
  have h1 : Bad3 o ae prm msg hasOPK kind tk y ↔ Bad3 o ae prm msg hasOPK kind tk x := by
    unfold Bad3; rw [htr, hst, ha]
  have h2 : pairs o ae prm msg hasOPK kind tk y = pairs o ae prm msg hasOPK kind tk x := by
    cases kind
    · show (trace y.1).filterMap Prod.fst = (trace x.1).filterMap Prod.fst
      rw [htr]
    · rfl
  unfold pot3
  rw [h2, ha]
  congr 1
  by_cases hb : Bad3 o ae prm msg hasOPK kind tk x
  · rw [ite_eq_left hb, ite_eq_left (h1.2 hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb (h1.1 h))]

/-- The draw of Alice on a pair, if any. -/
noncomputable def drawOn : Option (PQ t) →
    ProbComp (Option (PQ t × (Ans t (EC t) × Ans t (t.Bytes × t.CT))))
  | none => pure none
  | some pq => (fun w => some (pq, w)) <$> o.aliceDraw pq.1

/-- The pair of a draw fails on it. -/
def failsOn (w : Option (PQ t × (Ans t (EC t) × Ans t (t.Bytes × t.CT)))) : Prop :=
  ∃ pq d, w = some (pq, d) ∧ fails o pq.2 d

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem pr_drawOn (op : Option (PQ t)) :
    Pr{let w ← drawOn o op}[failsOn o w] = op.elim 0 (pf o) := by
  rcases op with _ | pq
  · simp [drawOn, failsOn]
  · simp only [drawOn, Option.elim, pf]
    rw [Erasure.pe_map1]
    rcases pq with ⟨a, b⟩
    congr 2
    funext y
    rcases y with ⟨y1, y2⟩
    simp [failsOn]

/-- The pair of the last session. -/
def lastPair (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) :
    Option (PQ t) :=
  x.1.tSessions.getLast?.bind fun ts => bobPair (ts.state : BobState t Unit (KM t))

/-- **The reserve of an opening.** For one-time keys, the expected failure probability of the
pair of a new session is at most that of a pair drawn by `o.pqKeys`. -/
theorem openT_reserve (hk : kind = .oneTime) (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t) :
    ∑' z, Pr{let y ← ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
        (Sum.inr .openT)).run (e, s)}[y = z] *
        (lastPair o ae prm msg hasOPK kind z.2).elim 0 (pf o) ≤
      Pr{let pq ← o.pqKeys; let z ← o.aliceDraw pq.1}[fails o pq.2 z] := by
  simp only [← pr_drawOn]
  rw [← pe_bind_tsum, openT_run]
  erw [bind_map_left]
  subst hk
  have hopen : ((loggedHooks o ae prm msg hasOPK .oneTime ideal).openT tk).run s =
      (fun a => (a, s)) <$> ((fun s? => s?.map fun x => (x, ())) <$>
        openDraw o hasOPK .oneTime tk) := liftM_run_pc _ _
  simp only [recipient]
  rcases hσ : tk.spkSig with err | σ
  · simp only [hσ, pure_bind]
    simp [lastPair, openNext, drawOn, bobPair, failsOn]
  simp only [hσ, StateT.run_bind, hopen, bind_map_left, bind_assoc]
  have key : ∀ (mx : ProbComp (Option (BobSession t)))
      (f : Option (BobSession t) → ProbComp (Option (PQ t × (Ans t (EC t) ×
        Ans t (t.Bytes × t.CT))))), (∀ s?, f s? = drawOn o (s?.map fun x => x.pq)) →
      Pr{let w ← mx >>= f}[failsOn o w] =
        Pr{let w ← mx >>= fun s? => drawOn o (s?.map fun x => x.pq)}[failsOn o w] :=
    fun mx f hf => by rw [bind_congr hf]
  refine (le_of_eq (key _ _ fun s? => by
    rcases s? with _ | x <;> simp [lastPair, openNext, bobPair])).trans ?_
  have hD : ∀ {γ : Type} (A : ProbComp γ) (g : γ → Option (EC t)),
      Pr{let w ← (A >>= fun a => o.pqKeys >>= fun pq => o.sign tk.ik.2 (o.encodePQ pq.1) >>=
          fun σ? => match σ? with
            | .ok σ => pure (some (⟨g a, pq, σ⟩ : BobSession t))
            | .error _ => pure none) >>= fun s? => drawOn o (s?.map fun x => x.pq)}[failsOn o w] ≤
        prEvent (o.pqKeys >>= fun pq => (fun z => fails o pq.2 z) <$> o.aliceDraw pq.1) := by
    intro γ A g
    simp only [bind_assoc]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ => ?_
    rw [pe_bind_map]
    refine prEvent_bind_mono_of_support _ _ _ fun pq _ => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun σ? _ => ?_
    rcases σ? with _ | σ
    · simp [drawOn, failsOn]
    · simp only [pure_bind, Option.map_some]
      rw [pr_drawOn o (some pq)]
      rfl
  cases hasOPK
  · exact hD (pure none) id
  · exact hD (some <$> o.ecKeys) id

/-- The pairs at risk once Alice accepts at the current clock are the pairs of the sessions. -/
theorem risky_now (tk : BobLT t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t)
    (hl : LiveStarted e) (pq : PQ t) (ta : Option ℕ) (hta : ta = some e.clock)
    (h : Risky kind tk (trace e) ta pq) : pq ∈ pairs o ae prm msg hasOPK kind tk (e, s) := by
  unfold Risky at h; unfold pairs
  cases kind
  · obtain ⟨p, hp, h1, -⟩ := h
    exact List.mem_filterMap.2 ⟨p, hp, h1⟩
  · obtain ⟨σ, hσ⟩ := h
    simp [hσ]

/-- **Alice's step on a bundle** from `start` does not raise the expected potential, when every
pair at risk is a drawn pair. -/
theorem pot3_alice {valid : EC t → Prop} {shape : PQ t → Prop} {good : t.Bytes → Prop}
    {cipher : t.CT → Prop} (h : ModelReqs o valid shape good cipher) (δ : ℝ≥0∞)
    (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik) (b : ℕ) (B : Bundle t)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t)
    (hst : (e.challenge.state : AliceState t Msg (KM t)) = .start uk) (hs : s.alice = none)
    (hd : e.challengeDone = false) (hl : LiveStarted e)
    (htr : e.challenge.transcript.entries = [])
    (hdr : ∀ pq ∈ pairs o ae prm msg hasOPK kind tk (e, s), pq ∈ support o.pqKeys) :
    ∑' z, Pr{let y ← ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
        (Sum.inr (.stepChallenge (.bundle B)))).run (e, s)}[y = z] *
        pot3 o ae prm msg hasOPK kind δ tk b z.2 ≤ pot3 o ae prm msg hasOPK kind δ tk b (e, s) := by
  classical
  have hx : pot3 o ae prm msg hasOPK kind δ tk b (e, s) =
      ((pairs o ae prm msg hasOPK kind tk (e, s)).map (pf o)).sum + b * δ := by
    unfold pot3 Bad3
    rw [ite_eq_right (fun ⟨_, h, _⟩ => by simp [hs] at h), ite_eq_left hs, zero_add]
  rw [alice_run o ae prm msg hasOPK kind tk e s uk B hst hd, hx]
  have hacc : ∀ (ke : Ans t (EC t) × Ans t (t.Bytes × t.CT)) av rec,
      aliceAccept o prm uk B ke.1 ke.2 = some (av, rec) →
      ∀ z ∈ support ((fun c =>
          ((chalNext prm _ e (.bundle B) (.acceptAndSend (.sent uk av ke.2 rec.km)
              (.initial (wireOf prm B av) c) false)).1,
            ((chalNext prm _ e (.bundle B) (.acceptAndSend (.sent uk av ke.2 rec.km)
              (.initial (wireOf prm B av) c) false)).2, { s with alice := some rec }))) <$>
          ae.encrypt av.keys.chain (aliceAD av) uk.msg),
        z.2.2 = { s with alice := some rec } ∧ trace z.2.1 = trace e ∧
          startTime z.2.1.challenge.transcript = some e.clock := by
    intro ke av rec _ z hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨c, -, rfl⟩ := hz
    refine ⟨rfl, rfl, ?_⟩
    simp [chalNext, AKE.UAKE.recordOne, startTime, htr]
  -- an accepted outcome with the bad event hits a pair at risk with the bundle's key
  have hbad : ∀ (ke : Ans t (EC t) × Ans t (t.Bytes × t.CT)) av rec,
      aliceAccept o prm uk B ke.1 ke.2 = some (av, rec) →
      ∀ z : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t,
      z.2 = { s with alice := some rec } → trace z.1 = trace e →
      startTime z.1.challenge.transcript = some e.clock →
      Bad3 o ae prm msg hasOPK kind tk z →
      ∃ pq ∈ pairs o ae prm msg hasOPK kind tk (e, s), pq.1 = B.kyber ∧ fails o pq.2 ke := by
    intro ke av rec ha z h1 h2 h3 hb
    obtain ⟨rec', hr, pq, hrk, hpk, hf⟩ := hb
    rw [h1] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    rw [h2, h3] at hrk
    obtain ⟨-, -, -, hk1, -, hrp, henc⟩ := accept_facts o prm uk B ke.1 ke.2 av rec ha
    refine ⟨pq, risky_now o ae prm msg hasOPK kind tk e s hl pq _ rfl hrk, by rw [hpk, hrp, hk1],
      ?_⟩
    rintro ⟨a, ss, ct, hke, hdec⟩
    rcases ke with ⟨k1, k2⟩
    simp only [Prod.mk.injEq] at hke
    obtain ⟨-, rfl⟩ := hke
    simp only [Except.ok.injEq, Prod.mk.injEq] at henc
    obtain ⟨rfl, rfl⟩ := henc
    exact hf hdec
  by_cases hG : (∃ pq ∈ pairs o ae prm msg hasOPK kind tk (e, s), pq.1 = B.kyber) ∧
      aliceEligible o prm uk B = true
  · obtain ⟨⟨k, hk, hkB⟩, hel⟩ := hG
    refine (tsum_le_prEvent _ _ (fun z => decide (Bad3 o ae prm msg hasOPK kind tk z.2))
      fun z hz => ?_).trans ?_
    · obtain ⟨ke, hke, hz⟩ := support_bind_exists hz
      have hsome := accept_isSome o prm h uk huk B k (hdr k hk) hkB.symm ke hke
      rw [hel] at hsome
      rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at hsome hz
      · cases hsome
      obtain ⟨h1, -⟩ := hacc ke av rec ha z hz
      unfold pot3
      simp only [h1, reduceCtorEq, ↓reduceIte, add_zero]
      split_ifs <;> simp_all
    · refine (pe_bind_le_of_imp _ _ _ (fun ke => ∃ pq ∈ pairs o ae prm msg hasOPK kind tk (e, s),
        pq.1 = B.kyber ∧ fails o pq.2 ke) fun ke _ z hz hb => ?_).trans ?_
      · simp only [decide_eq_true_eq] at hb
        rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at hz
        · simp at hz; subst hz
          obtain ⟨rec, h1, _⟩ := hb; simp [hs] at h1
        obtain ⟨h1, h2, h3⟩ := hacc ke av rec ha z hz
        exact hbad ke av rec ha z.2 h1 h2 h3 hb
      · refine (pe_exists_sum _ _ _).trans (le_trans ?_ le_self_add)
        refine List.sum_le_sum fun pq _ => ?_
        by_cases hpq : pq.1 = B.kyber
        · rw [← hpq]
          exact prEvent_mono _ _ _ fun _ h => h.2
        · exact (le_of_eq ((OracleComp.prEvent_eq_zero_iff _ _).2
            fun _ _ h => hpq h.1)).trans zero_le
  · refine tsum_le_const _ _ _ fun z hz => ?_
    obtain ⟨ke, hke, hz⟩ := support_bind_exists hz
    rcases ha : aliceAccept o prm uk B ke.1 ke.2 with _ | ⟨av, rec⟩ <;> rw [ha] at hz
    · simp at hz; subst hz; exact le_of_eq hx
    obtain ⟨h1, h2, h3⟩ := hacc ke av rec ha z hz
    have hnb : ¬Bad3 o ae prm msg hasOPK kind tk z.2 := by
      intro hb
      obtain ⟨k, hk, hkB, -⟩ := hbad ke av rec ha z.2 h1 h2 h3 hb
      have hsome := accept_isSome o prm h uk huk B k (hdr k hk) hkB.symm ke hke
      rw [ha] at hsome
      exact hG ⟨⟨k, hk, hkB⟩, hsome.symm⟩
    unfold pot3
    simp [hnb, h1]

open Classical in
/-- After an opening, the potential grows by at most the failure probability of the new pair, and
only for one-time keys while Alice has no record. -/
theorem pot3_openNext (δ : ℝ≥0∞) (uk : AliceLT t Msg) (tk : BobLT t) (b : ℕ)
    (e : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal)) (s : UAKELog t)
    (hA : AliceOk o ae prm msg hasOPK kind uk (e, s))
    (r : AKE.UAKE.Party.InitResult (BobState t Unit (KM t)) (UMsg t C))
    (hr : r = .waitForMsg .dead ∨ ∃ sess h σ', r = .speakFirst (.awaiting tk sess h)
      (.bundle (bundleOf prm tk σ' sess))) :
    pot3 o ae prm msg hasOPK kind δ tk b ((openNext prm _ e r).2, s) ≤
      pot3 o ae prm msg hasOPK kind δ tk b (e, s) +
        (if s.alice = none ∧ kind = .oneTime then (bobPair r.state).elim 0 (pf o) else 0) := by
  have htr := trace_openNext o ae prm msg hasOPK kind e r
  have hst : startTime (openNext prm (loggedHooks o ae prm msg hasOPK kind ideal) e
      r).2.challenge.transcript = startTime e.challenge.transcript := rfl
  -- the new session, if live, starts at the current clock
  have hnew : ∀ pq, bobPair r.state = some pq →
      startTime (AKE.UAKE.recordOpt ⟨[]⟩ r.opening e.clock).1 = some e.clock := by
    intro pq hpq
    rcases hr with rfl | ⟨sess, h, σ', rfl⟩
    · cases hpq
    · simp [AKE.UAKE.recordOpt, AKE.UAKE.recordOne, startTime, AKE.UAKE.Party.InitResult.opening]
  have hbad : Bad3 o ae prm msg hasOPK kind tk ((openNext prm _ e r).2, s) ↔
      Bad3 o ae prm msg hasOPK kind tk (e, s) := by
    unfold Bad3
    simp only [htr, hst]
    constructor
    · rintro ⟨rec, hrec, pq, hrk, h2, h3⟩
      refine ⟨rec, hrec, pq, ?_, h2, h3⟩
      cases kind
      · obtain ⟨p, hp, h1, tb, a, htb, hta, hle⟩ := hrk
        rcases List.mem_append.1 hp with hp | hp
        · exact ⟨p, hp, h1, tb, a, htb, hta, hle⟩
        · simp only [List.mem_singleton] at hp
          subst hp
          rw [hnew pq h1] at htb
          cases htb
          unfold AliceOk at hA
          split at hA
          · obtain ⟨-, -, h⟩ := hA; simp only at hrec h; rw [h] at hrec; cases hrec
          all_goals
            obtain ⟨B, c, es, -, -, htr', hc, -⟩ := hA
            simp only at htr' hc
            simp [startTime, htr'] at hta
            omega
      · exact hrk
    · rintro ⟨rec, hrec, pq, hrk, h2, h3⟩
      refine ⟨rec, hrec, pq, ?_, h2, h3⟩
      cases kind
      · obtain ⟨p, hp, h1, tb, a, htb, hta, hle⟩ := hrk
        exact ⟨p, List.mem_append_left _ hp, h1, tb, a, htb, hta, hle⟩
      · exact hrk
  unfold pot3
  rw [if_congr hbad rfl rfl, add_assoc]
  gcongr
  by_cases hn : s.alice = none
  · rw [ite_eq_left hn, ite_eq_left hn]
    cases kind
    · rw [ite_eq_left ⟨hn, rfl⟩]
      simp only [pairs, htr, List.filterMap_append, List.map_append, List.sum_append]
      rcases bobPair r.state with _ | pq <;> simp [add_right_comm]
    · rw [ite_eq_right (by simp)]
      simp [pairs]
  · simp [hn]

/-- **The challenge stage.** The frozen bad event holds at the end of the challenge stage with
at most the initial potential, for a budget `n` of counted openings. -/
theorem stage3 {valid : EC t → Prop} {shape : PQ t → Prop} {good : t.Bytes → Prop}
    {cipher : t.CT → Prop} (h : ModelReqs o valid shape good cipher) (δ : ℝ≥0∞)
    (hδ : KemDeltaCorrect o δ) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (isCounted : ℕ ⊕ AKE.UAKE.Op (UMsg t C) → Prop) [DecidablePred isCounted]
    (hc1 : ∀ q, isCounted q → kind = .oneTime ∧ AKE.UAKE.IsOpenQuery q)
    (hc2 : ∀ q, kind = .oneTime → AKE.UAKE.IsOpenQuery q → isCounted q) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) (n : ℕ)
    (hn : oa.IsQueryBoundP isCounted n) :
    Pr{let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk)
      oa).run (initE uk, (⟨none, []⟩ : UAKELog t))}[Bad3 o ae prm msg hasOPK kind tk z.2] ≤
      pot3 (ideal := ideal) o ae prm msg hasOPK kind δ tk n (initE uk, ⟨none, []⟩) := by
  classical
  have hkem := kem_fail_le o δ hδ
  -- the drawn pairs at risk
  have hdr : ∀ x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t,
      PairsDrawn o ae prm msg hasOPK kind x →
      ∀ pq ∈ pairs o ae prm msg hasOPK kind tk x, pq ∈ support o.pqKeys := by
    intro x hP pq hpq
    unfold pairs at hpq
    cases kind
    · obtain ⟨p, hp, hp1⟩ := List.mem_filterMap.1 hpq
      simp only [trace, List.mem_map] at hp
      obtain ⟨ts, hts, rfl⟩ := hp
      exact hP ts hts pq hp1
    · rcases hl : tk.lr with _ | ⟨pq', σ⟩ <;> rw [hl] at hpq
      · simp at hpq
      · simp at hpq; subst hpq; exact hlr _ _ hl
  refine probEvent_simulateQ_le_potential
    (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal) tk) isCounted
    (fun x => (LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x) ∧
      PairsDrawn o ae prm msg hasOPK kind x) (Bad3 o ae prm msg hasOPK kind tk)
    (pot3 o ae prm msg hasOPK kind δ tk)
    (fun q x hx z hz => ⟨⟨(liveStarted_step o ae prm msg hasOPK kind ideal tk q x hx.1.1 z hz).1,
      (aliceOk_step o ae prm msg hasOPK kind uk tk q x hx.1.2 z hz).1⟩,
      pairsDrawn_step o ae prm msg hasOPK kind tk hlr q x hx.2 z hz⟩)
    (fun b x _ hb => by unfold pot3; rw [ite_eq_left hb]; exact le_self_add)
    ?_ ?_ oa n hn (initE uk, ⟨none, []⟩)
    ⟨⟨fun ts hts => by simp [initE] at hts, rfl, rfl, rfl⟩, fun ts hts => by simp [initE] at hts⟩
  · -- a counted opening, for one-time keys
    intro q x b hx hq
    obtain ⟨hk, hq'⟩ := hc1 q hq
    obtain rfl := isOpen_eq q hq'
    rcases x with ⟨e, s⟩
    refine (tsum_affine_le _ _ (fun z => (lastPair o ae prm msg hasOPK kind z.2).elim 0 (pf o))
      (pot3 o ae prm msg hasOPK kind δ tk b (e, s)) (if s.alice = none then 1 else 0)
      fun z hz => ?_).trans ?_
    · obtain ⟨r, hr, hz2⟩ := openT_mem o ae prm msg hasOPK kind tk e s z hz
      obtain ⟨hr2, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s r hr
      have hsh := recipient_init_mem (loggedHooks o ae prm msg hasOPK kind ideal) tk s r hr
      rw [hz2, hr2]
      refine (pot3_openNext o ae prm msg hasOPK kind δ uk tk b e s hx.1.2 r.1 hsh).trans
        (add_le_add le_rfl ?_)
      have hlp : lastPair o ae prm msg hasOPK kind ((openNext prm _ e r.1).2, s) =
          bobPair (r.1.state : BobState t Unit (KM t)) := by
        simp [lastPair, openNext] <;> rfl
      rw [hlp]
      by_cases hn : s.alice = none
      · simp [hn, hk] <;> exact le_rfl
      · simp [hn]
    · have hE := (openT_reserve o ae prm msg hasOPK kind hk tk e s).trans hkem
      by_cases hn : s.alice = none
      · rw [ite_eq_left hn, one_mul]
        refine (add_le_add le_rfl hE).trans (le_of_eq ?_)
        unfold pot3
        simp only [ite_eq_left hn]
        push_cast; ring
      · rw [ite_eq_right hn, zero_mul, add_zero]
        unfold pot3
        simp [hn]
  · intro q x b hx hq
    rcases x with ⟨e, s⟩
    by_cases hO : q = Sum.inr .openT
    · subst hO
      have hk : kind ≠ .oneTime := fun hk => hq (hc2 _ hk rfl)
      refine tsum_le_const _ _ _ fun z hz => ?_
      obtain ⟨r, hr, hz2⟩ := openT_mem o ae prm msg hasOPK kind tk e s z hz
      obtain ⟨hr2, -⟩ := bobInit_logged_mem o ae prm msg hasOPK kind ideal tk s r hr
      have hsh := recipient_init_mem (loggedHooks o ae prm msg hasOPK kind ideal) tk s r hr
      rw [hz2, hr2]
      refine (pot3_openNext o ae prm msg hasOPK kind δ uk tk b e s hx.1.2 r.1 hsh).trans
        (le_of_eq ?_)
      rw [ite_eq_right (fun h => hk h.2), add_zero]
    by_cases hA : ∃ B, q = Sum.inr (.stepChallenge (.bundle B)) ∧ e.challengeDone = false ∧
      ∃ uk', (e.challenge.state : AliceState t Msg (KM t)) = .start uk'
    · obtain ⟨B, rfl, hd, uk', hst⟩ := hA
      have hA' := hx.1.2
      unfold AliceOk at hA'
      rw [hst] at hA'
      obtain ⟨rfl, htr, hs⟩ := hA'
      exact pot3_alice o ae prm msg hasOPK kind h δ _ tk huk b B e s hst hs hd hx.1.1 htr
        (hdr _ hx.2)
    refine tsum_le_const _ _ _ fun z hz => le_of_eq ?_
    have htr := (noOpen_rel o ae prm msg hasOPK kind uk tk q
      (fun hq' => hO (isOpen_eq q hq')) (e, s) hx.1 z hz).1
    have hrel : z.2.2.alice = s.alice ∧
        startTime z.2.1.challenge.transcript = startTime e.challenge.transcript := by
      refine flat_rel_q _ tk (fun y => y = (e, s) ∧ AliceOk o ae prm msg hasOPK kind uk y)
        (fun x y => y.2.alice = x.2.alice ∧
          startTime y.1.challenge.transcript = startTime x.1.challenge.transcript) q
        (fun _ _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ ?_ (e, s) ⟨rfl, hx.1.2⟩ z hz
      · rintro e' s' w hqw ⟨hes, hA'⟩ hd z hz
        cases hes
        rcases aliceStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz with
          ⟨h1, h2⟩ | ⟨uk', B, key, enc, av, rec, c, hst, hw, -⟩ | ⟨uk', av, enc, g, hst, h1, h2⟩
        · rw [h1, h2]; exact ⟨rfl, rfl⟩
        · exact absurd ⟨B, by rw [hqw, hw], hd, uk', hst⟩ hA
        · rw [h1, h2]
          refine ⟨rfl, ?_⟩
          unfold AliceOk at hA'
          rw [hst] at hA'
          obtain ⟨B, c, es, -, -, htr', -⟩ := hA'
          simp only at htr'
          simp only [chalNext, AKE.UAKE.recordOne]
          exact startTime_append _ _ (by simp [htr'])
      · rintro e' s' sid ts w ⟨hes, -⟩ _ _ z hz
        cases hes
        obtain ⟨ha, -⟩ := bobStep_pre o ae prm msg hasOPK kind _ w s z hz
        exact ⟨ha, by rw [(tNext_clock prm e sid ts w z.1).1]⟩
      · rintro e' s' hqo; exact absurd hqo hO
      · rintro e' s' sid ⟨hes, -⟩
        cases hes
        exact ⟨rfl, by rw [(revealNext_clock prm e sid).1]⟩
    exact pot3_congr o ae prm msg hasOPK kind δ tk b htr hrel.2 hrel.1

/-- Later steps append sessions that start no earlier than the clock, keep a done challenge and
do not decrease the clock. -/
def PostRel (x y : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : Prop :=
  (∃ l, trace y.1 = trace x.1 ++ l ∧ ∀ p ∈ l, p.1.isSome → ∃ tb, p.2 = some tb ∧ x.1.clock ≤ tb) ∧
    (x.1.challengeDone = true → y.1.challengeDone = true ∧ y.1.challenge = x.1.challenge) ∧
    x.1.clock ≤ y.1.clock

theorem postRel_sim (uk : AliceLT t Msg) (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : LiveStarted x.1 ∧ AliceOk o ae prm msg hasOPK kind uk x) (z)
    (hz : z ∈ support ((simulateQ (flatImpl (prm := prm)
      (loggedHooks o ae prm msg hasOPK kind ideal) tk) oa).run x)) :
    PostRel o ae prm msg hasOPK kind x z.2 := by
  refine (sim_rel _ (fun y => LiveStarted y.1 ∧ AliceOk o ae prm msg hasOPK kind uk y)
    (PostRel o ae prm msg hasOPK kind) ?_ ?_ oa x hx
    ⟨⟨[], by simp, by simp⟩, fun h => ⟨h, rfl⟩, le_rfl⟩ z hz).2
  · rintro x y z ⟨⟨l₁, h1, h1'⟩, c1, k1⟩ ⟨⟨l₂, h2, h2'⟩, c2, k2⟩
    refine ⟨⟨l₁ ++ l₂, by rw [h2, h1, List.append_assoc], fun p hp hs => ?_⟩,
      fun hd => ?_, k1.trans k2⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact h1' p hp hs
      · obtain ⟨tb, htb, hle⟩ := h2' p hp hs
        exact ⟨tb, htb, k1.trans hle⟩
    · obtain ⟨hd', hc⟩ := c1 hd
      obtain ⟨hd'', hc'⟩ := c2 hd'
      exact ⟨hd'', hc'.trans hc⟩
  · intro q y hy w hw
    refine ⟨⟨(liveStarted_step o ae prm msg hasOPK kind ideal tk q y hy.1 w hw).1,
      (aliceOk_step o ae prm msg hasOPK kind uk tk q y hy.2 w hw).1⟩, ?_⟩
    have hk := (liveStarted_step o ae prm msg hasOPK kind ideal tk q y hy.1 w hw).2
    by_cases hO : AKE.UAKE.IsOpenQuery q
    · obtain rfl := isOpen_eq q hO
      obtain ⟨r, hr, hw2⟩ := openT_mem o ae prm msg hasOPK kind tk y.1 y.2 w hw
      have hsh := recipient_init_mem (loggedHooks o ae prm msg hasOPK kind ideal) tk y.2 r hr
      rw [hw2] at hk ⊢
      refine ⟨⟨_, trace_openNext o ae prm msg hasOPK kind y.1 r.1, fun p hp hs => ?_⟩,
        fun hd => ⟨hd, rfl⟩, hk⟩
      simp only [List.mem_singleton] at hp
      subst hp
      rcases hsh with h0 | ⟨sess, h, σ', h0⟩
      · rw [h0] at hs; cases hs
      · rw [h0]
        exact ⟨y.1.clock, by simp [AKE.UAKE.recordOpt, AKE.UAKE.recordOne, startTime,
          AKE.UAKE.Party.InitResult.opening], le_rfl⟩
    · have hr := noOpen_rel o ae prm msg hasOPK kind uk tk q hO y hy w hw
      exact ⟨⟨[], by rw [hr.1, List.append_nil], by simp⟩,
        fun hd => ⟨done_step o ae prm msg hasOPK kind tk q y hd w hw, hr.2.2.1 hd⟩, hk⟩

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem openDraw_lr (hk : kind = .lastResort) (tk : BobLT t) (s? : Option (BobSession t))
    (h : s? ∈ support (openDraw o hasOPK kind tk)) (sess : BobSession t) (hs : s? = some sess) :
    ∃ σ, tk.lr = some (sess.pq, σ) := by
  subst hs hk
  obtain ⟨ik, spk, σs, lr⟩ := tk
  cases hasOPK <;> rcases lr with _ | ⟨pq, _ | σ⟩ <;> simp [openDraw] at h
  · subst h; exact ⟨_, rfl⟩
  · obtain ⟨_, _, _, rfl⟩ := h; exact ⟨_, rfl⟩

/-- For a last-resort key, every session holds the last-resort pair. -/
def PairsLr (tk : BobLT t)
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t) : Prop :=
  ∀ ts ∈ x.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Unit (KM t)) = some pq →
    ∃ σ, tk.lr = some (pq, σ)

theorem pairsLr_step (hk : kind = .lastResort) (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind ideal) × UAKELog t)
    (hx : PairsLr o ae prm msg hasOPK kind tk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind ideal)
      tk) q).run x)) : PairsLr o ae prm msg hasOPK kind tk z.2 := by
  refine flat_rel _ tk (PairsLr o ae prm msg hasOPK kind tk)
    (fun _ y => PairsLr o ae prm msg hasOPK kind tk y) (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx _ z _
    have : (chalNext prm _ e w z.1).2.tSessions = e.tSessions := by cases z.1 <;> rfl
    intro ts hts; rw [this] at hts; exact hx ts hts
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨-, -, -, hr⟩ := bobStep_logged_mem o ae prm msg hasOPK kind ideal _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, wi, c, bv, km, c', hst, -, -, hr⟩
    · rw [hr]; exact hx
    · rw [hr]
      intro ts' hts' pq hpq
      rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
      · exact hx ts' h1 pq hpq
      · subst h1
        refine hx ts (List.mem_of_getElem? hts) pq ?_
        rw [hst]; exact hpq
  · intro e s hx z hz ts hts pq hpq
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact hx ts hts pq hpq
    · rcases init_sess o ae prm msg hasOPK kind tk s z hz with hst | ⟨sess, hst, hs⟩ <;>
        erw [hst] at hpq
      · cases hpq
      · cases hpq
        exact openDraw_lr o hasOPK kind hk tk _ hs sess rfl
  · intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact hx
    · rcases hk : ts.key with _ | k <;> simp only [hk]
      · exact hx
      · intro ts' hts' pq hpq
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact hx ts' h1 pq hpq
        · subst h1
          exact hx ts (List.mem_of_getElem? hts) pq hpq

/-- `decapsErr` without `sigBad` or `coll` at the end of the run implies the frozen bad event at
the end of the challenge stage. -/
theorem decaps_frozen (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (y)
    (hy : y ∈ support (Split.nfL o ae prm msg hasOPK kind true ⟨A.State, A.challenge, A.post⟩))
    (hd : decapsErr o y.tk y.envPo y.sPo = true) (hc : coll kind y.envCh y.envPo = false) :
    Bad3 o ae prm msg hasOPK kind y.tk (y.envCh, y.sCh) := by
  unfold Split.nfL runNF at hy
  obtain ⟨p, hp, hy⟩ := support_bind_exists hy
  obtain ⟨b, -, hy⟩ := support_bind_exists hy
  obtain ⟨z, hz, hy⟩ := support_bind_exists hy
  obtain ⟨K1, -, hy⟩ := support_bind_exists hy
  obtain ⟨w, hw, hy⟩ := support_bind_exists hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  obtain ⟨hp2, -, -, hlr, hone⟩ := setup_mem o ae prm msg hasOPK kind p hp
  rw [hp2] at hz
  obtain ⟨hl, hA⟩ := stage_inv o ae prm msg hasOPK kind p.1.1 p.1.2 _ z hz
  obtain ⟨-, hal, -⟩ := postLog_sim o ae prm msg hasOPK kind p.1.2 _ (doneE z.2.1, z.2.2) w hw rfl
  obtain ⟨⟨l, htrl, hl'⟩, hch, -⟩ := postRel_sim o ae prm msg hasOPK kind p.1.1 p.1.2 _
    (doneE z.2.1, z.2.2) ⟨hl, hA⟩ w hw
  obtain ⟨-, hch⟩ := hch rfl
  simp only at hd hc hal htrl hl' hch ⊢
  unfold decapsErr at hd
  rcases hr : w.2.2.alice with _ | rec <;> rw [hr] at hd
  · cases hd
  rw [hr] at hal
  refine ⟨rec, hal.symm, ?_⟩
  simp only [List.any_eq_true, List.mem_append, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨pq, hpq, hpk, hf⟩ := hd
  have hfr : failsRec o pq.2 rec := by
    intro h; rw [h] at hf; simp at hf
  refine ⟨pq, ?_, hpk, hfr⟩
  obtain hk | hk : kind = .oneTime ∨ kind = .lastResort := by cases kind <;> simp
  · -- one-time keys: no last-resort pair; the session started no later than Alice
    simp only [Risky, hk]
    have hlr0 := hone hk
    rcases hpq with hpq | hpq
    · rw [hlr0] at hpq; simp at hpq
    obtain ⟨ts, hts, hpair⟩ := List.mem_filterMap.1 hpq
    have hlw := (liveStarted_sim o ae prm msg hasOPK kind true p.1.2 _ (doneE z.2.1, z.2.2) hl w
      hw).1
    obtain ⟨B₀, tb, es₀, hts1, -⟩ := hlw ts hts (by rw [hpair]; rfl)
    -- Alice's accepted record and start time
    have hA' := hA
    unfold AliceOk at hA'
    have hview : ∃ av c, aliceView (z.2.1.challenge.state : AliceState t Msg (KM t)) = some av ∧
        startTime z.2.1.challenge.transcript = some c ∧ c < z.2.1.clock ∧
        rec.pk = av.params.kyber := by
      split at hA'
      · obtain ⟨-, -, h⟩ := hA'; simp only at h; rw [h] at hal; cases hal
      all_goals
        rename_i uk av enc g hst
        obtain ⟨B, c, es, key, rec', htr, hc', ha, hal'⟩ := hA'
        simp only at htr hc' hal'
        rw [hal'] at hal; cases hal
        obtain ⟨-, -, -, -, -, hrp, -⟩ := accept_facts o prm _ B key enc av _ ha
        exact ⟨av, c, by rw [hst]; rfl, by simp [startTime, htr], hc', hrp⟩
    obtain ⟨av, c, hav, hc0, hcl, hrp⟩ := hview
    have hpred : predicted w.2.1 = false := by
      simp only [coll, hk, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hc
      exact hc.2
    rw [predicted_trace, hch] at hpred
    simp only [doneE] at hpred
    rw [hav, hc0] at hpred
    simp only [List.any_eq_false, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
      not_and, forall_exists_index, and_imp] at hpred
    have hp : ((some pq : Option (PQ t)), some tb) ∈ trace w.2.1 := by
      simp only [trace, List.mem_map]
      exact ⟨ts, hts, by rw [hpair]; simp [startTime, hts1]⟩
    have hle : tb ≤ c := by
      by_contra hlt
      exact hpred _ hp pq rfl (by rw [hpk, hrp]) ⟨tb, rfl, by omega⟩
    rw [htrl] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨_, hp, rfl, tb, c, rfl, hc0, hle⟩
    · obtain ⟨tb', htb', hle'⟩ := hl' _ hp rfl
      simp only [Option.some.injEq] at htb'
      subst htb'
      simp only [doneE] at hle'
      omega
  · simp only [Risky, hk]
    rcases hpq with hpq | hpq
    · rcases hl0 : p.1.2.lr with _ | ⟨lp, σ⟩ <;> rw [hl0] at hpq
      · simp at hpq
      · simp at hpq; subst hpq; exact ⟨σ, rfl⟩
    · obtain ⟨ts, hts, hpair⟩ := List.mem_filterMap.1 hpq
      have h0 : PairsLr o ae prm msg hasOPK kind p.1.2 (initE (prm := prm)
          (H := loggedHooks o ae prm msg hasOPK kind true) p.1.1, (⟨none, []⟩ : UAKELog t)) :=
        fun ts hts => by simp [initE] at hts
      have hz' := simulateQ_run_preserves_inv_of_query _ (PairsLr o ae prm msg hasOPK kind p.1.2)
        (fun q x hx y hy => pairsLr_step o ae prm msg hasOPK kind hk p.1.2 q x hx y hy) _ _ h0 z hz
      have hw' := simulateQ_run_preserves_inv_of_query _ (PairsLr o ae prm msg hasOPK kind p.1.2)
        (fun q x hx y hy => pairsLr_step o ae prm msg hasOPK kind hk p.1.2 q x hx y hy) _
        (doneE z.2.1, z.2.2) hz' w hw
      exact hw' ts hts pq hpair

end Logged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- The last-resort pair drawn by the setup fails with probability at most `δ`. -/
theorem setup_lr_le (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    Pr{let w ← ((loggedHooks o ae prm msg hasOPK .lastResort true).setup.run ⟨none, []⟩ >>=
      fun p => drawOn o (p.1.2.lr.map Prod.fst))}[failsOn o w] ≤ δ := by
  refine le_trans ?_ (kem_fail_le o δ hδ)
  simp only [loggedHooks, liftM_run_pc, bind_map_left, uakeSetup, lastResortDraw, bind_assoc,
    pure_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun _ _ => ?_
  rw [pe_bind_map]
  change _ ≤ prEvent (o.pqKeys >>= fun pq => (fun z => fails o pq.2 z) <$> o.aliceDraw pq.1)
  refine prEvent_bind_mono_of_support _ _ _ fun pq _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun σ _ => ?_
  simp only [Option.map_some]
  rw [pr_drawOn o (some pq)]
  rfl

/-- **The decapsulation bound.** The probability of `decapsErr` without `sigBad` or `coll` in
the post-quantum logged run is at most `mult kind β * δ`. -/
theorem decapsErrProb_le_aux (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) (hδtop : δ ≠ ⊤)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    decapsErrProb o ae prm msg hasOPK kind A ≤ (mult kind β : ℝ) * δ.toReal := by
  have hle : Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A}[
      (decapsErr o x.1.tk x.1.envPo x.2 &&
        !(sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo)) = true] ≤
      (mult kind β : ℝ≥0∞) * δ := by
    unfold loggedRun
    rw [simRun_logged, Erasure.pe_map1]
    refine (Split.prefix_le o ae prm msg hasOPK kind true ⟨A.State, A.challenge, A.post⟩ _
      (fun w => Bad3 o ae prm msg hasOPK kind w.1.2 (w.1.1, w.2)) fun y hy hE => ?_).trans ?_
    · simp only [mkRun, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hE
      exact decaps_frozen o ae prm msg hasOPK kind A y hy hE.1 hE.2.2
    unfold Split.chL chNF
    obtain hk | hk : kind = .oneTime ∨ kind = .lastResort := by cases kind <;> simp
    · subst hk
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp => ?_
      obtain ⟨hp2, huk, -, hlr, -⟩ := setup_mem o ae prm msg hasOPK _ p hp
      rw [bind_pure_comp, Erasure.pe_map1, hp2]
      refine (stage3 o ae prm msg hasOPK _ h δ hδ p.1.1 p.1.2 (h.ecValid _ huk) hlr
        AKE.UAKE.IsOpenQuery (fun q hq => ⟨rfl, hq⟩) (fun q _ hq => hq) _ β.ch.opens
        (hβ.1 p.1.1 none).1).trans (le_of_eq ?_)
      unfold pot3 Bad3 pairs
      simp [mult, initE, trace]
    · subst hk
      refine le_trans ?_ ((setup_lr_le o ae prm msg hasOPK δ hδ).trans (le_of_eq (by simp [mult])))
      rw [pe_bind_map, pe_bind_map]
      refine prEvent_bind_mono_of_support _ _ _ fun p hp => ?_
      obtain ⟨hp2, huk, -, hlr, -⟩ := setup_mem o ae prm msg hasOPK _ p hp
      rw [bind_pure_comp, Erasure.pe_map1, hp2]
      refine (stage3 o ae prm msg hasOPK _ h δ hδ p.1.1 p.1.2 (h.ecValid _ huk) hlr
        (fun _ => False) (fun q hq => hq.elim) (fun q hk _ => by cases hk) _ 0
        (QueryBoundsSteps.isQueryBoundP_false _)).trans (le_of_eq ?_)
      rw [pr_drawOn]
      unfold pot3 Bad3 pairs
      rcases p.1.2.lr with _ | ⟨lp, σ⟩ <;> simp [initE]
  unfold decapsErrProb
  have hne : (mult kind β : ℝ≥0∞) * δ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hδtop
  refine (ENNReal.toReal_mono hne hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

end DecapsErr

end Protocols.Models.PQXDHGen.UAKE
