/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Observe
import Protocols.ToVCVio.EvalDist.UniformSlot
import Protocols.ToVCVio.OracleComp.SimSemantics.DeferredSample

/-!
# Per-slot identities of the post-quantum reductions

For each reduction, world and slot `i`, the reduction's observer has the distribution of the same
observer on the per-slot hybrid world with the game's key pair at the opening `i` (the projections
of `Observe.lean`). The per-slot world agrees with the slot-free world with the ghost handles of `i`
until `SBad kind i` (Alice accepted, and not through the target path on a key first published by
the opening `i`), which is absorbing; every event under `GFired kind i` excludes `SBad kind i`
(`step_agree`, `sbad_mono`, `ub_run2`). The key pair of the opening `i` and the effective secret
of the target path are then drawn lazily (`run2_defer`, `defer_pin`, `defer_eff`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Slot

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe

noncomputable section

section FlatQ

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
  {σ η₁ τ₁ η₂ τ₂ : Type}
  {H₁ : Hooks t Msg C η₁ τ₁ (StateT σ ProbComp)} {H₂ : Hooks t Msg C η₂ τ₂ (StateT σ ProbComp)}
  (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)

/-- `flat_flat_step` for one query: Alice's step is needed only for a step of the challenge
session. -/
theorem flat_flat_step_q (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁)) (s : σ)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (hU : ∀ w, q = .inr (.stepChallenge w) → e.challengeDone = false →
      (fun z => (mapR fA z.1, z.2)) <$> ((initiator prm H₁).step e.challenge.state w).run s =
        ((initiator prm H₂).step (fA e.challenge.state) w).run s)
    (hT : ∀ (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C),
      e.tSessions[sid]? = some ts →
      ts.key = none →
      (fun z => (mapR fB z.1, z.2)) <$> ((recipient prm H₁).step ts.state w).run s =
        ((recipient prm H₂).step (fB ts.state) w).run s)
    (hI : q = .inr .openT → (fun z => (mapI fB z.1, z.2)) <$> ((recipient prm H₁).init tk).run s =
      ((recipient prm H₂).init tk).run s)
    (hout : ∀ st, bobOut (fB st) = bobOut st) :
    Prod.map id (fun z => (envMap fA fB z.1, z.2)) <$>
        ((flatImpl (prm := prm) H₁ tk) q).run (e, s) =
      ((flatImpl (prm := prm) H₂ tk) q).run (envMap fA fB e, s) := by
  rcases q with u | op
  · rw [flatImpl_inl_run, flatImpl_inl_run]
    simp
  rw [flatImpl_inr_run, flatImpl_inr_run]
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run, opImpl_openT_run]
    exact Proj.map_flat_bind_pure' _ _ _ _ _ (openNext_envMap fA fB e) _ s (hI rfl)
  · rw [opImpl_stepT_run, opImpl_stepT_run, envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp; rfl
    · rcases hk : ts.key with _ | k
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = none := hk
        simp only [Option.map_some, hk', hk]
        exact Proj.map_flat_bind_pure' _ _ _ _ _ (tNext_envMap fA fB hout e sid ts w) _ s
          (hT sid ts w h hk)
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = some k := hk
        simp only [Option.map_some, hk', hk]
        simp; rfl
  · rw [opImpl_revealT_run, opImpl_revealT_run, ← revealNext_envMap fA fB]
    simp; rfl
  · rw [opImpl_stepChallenge_run, opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Proj.map_flat_bind_pure' _ _ _ _ _ (chalNext_envMap fA fB e w) _ s (hU w rfl hd)
    · simp; rfl

end FlatQ

section FlatMem

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {σ η τ : Type}
  (H : Hooks t Msg C η τ (StateT σ ProbComp))

/-- The state after a flattened step: unchanged, or the state of a step of a party. -/
theorem flat_mem (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H))
    (s : σ) (z) (hz : z ∈ support (((flatImpl (prm := prm) H tk) q).run (e, s))) :
    z.2.2 = s ∨
    (q = .inr .openT ∧ ∃ a ∈ support (((recipient prm H).init tk).run s), z.2.2 = a.2) ∨
    (∃ sid w ts, q = .inr (.stepT sid w) ∧ e.tSessions[sid]? = some ts ∧
      ∃ a ∈ support (((recipient prm H).step ts.state w).run s), z.2.2 = a.2) ∨
    (∃ w, q = .inr (.stepChallenge w) ∧ e.challengeDone = false ∧
      ∃ a ∈ support (((initiator prm H).step e.challenge.state w).run s), z.2.2 = a.2) := by
  rcases q with u | op
  · rw [flatImpl_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact Or.inl rfl
  rw [flatImpl_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
    exact Or.inr (Or.inl ⟨rfl, a, ha, rfl⟩)
  · rw [opImpl_stepT_run] at hz
    rcases h : e.tSessions[sid]? with _ | ts <;> simp only [h] at hz
    · rw [Invariants.mem_flat_pure _ _ _ hz]; exact Or.inl rfl
    · rcases hk : ts.key with _ | k <;> simp only [hk] at hz
      · obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
        exact Or.inr (Or.inr (Or.inl ⟨sid, w, ts, rfl, h, a, ha, rfl⟩))
      · rw [Invariants.mem_flat_pure _ _ _ hz]; exact Or.inl rfl
  · rw [opImpl_revealT_run] at hz
    rw [Invariants.mem_flat_pure _ _ _ hz]; exact Or.inl rfl
  · rw [opImpl_stepChallenge_run] at hz
    by_cases hd : e.challengeDone = true
    · simp only [hd, ↓reduceIte] at hz
      rw [Invariants.mem_flat_pure _ _ _ hz]; exact Or.inl rfl
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hz
      obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
      exact Or.inr (Or.inr (Or.inr ⟨w, rfl, by simpa using hd, a, ha, rfl⟩))

/-- A step once the challenge session is done keeps it done, and does not step Alice. -/
theorem flat_done (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ) (hd : e.challengeDone = true) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) H tk) q).run (e, s))) :
    z.2.1.challengeDone = true ∧ (z.2.2 = s ∨
    (q = .inr .openT ∧ ∃ a ∈ support (((recipient prm H).init tk).run s), z.2.2 = a.2) ∨
    (∃ sid w ts, q = .inr (.stepT sid w) ∧ e.tSessions[sid]? = some ts ∧
      ∃ a ∈ support (((recipient prm H).step ts.state w).run s), z.2.2 = a.2)) := by
  rcases q with u | op
  · rw [flatImpl_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨hd, Or.inl rfl⟩
  rw [flatImpl_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
    exact ⟨hd, Or.inr (Or.inl ⟨rfl, a, ha, rfl⟩)⟩
  · rw [opImpl_stepT_run] at hz
    rcases h : e.tSessions[sid]? with _ | ts <;> simp only [h] at hz
    · rw [Invariants.mem_flat_pure _ _ _ hz]; exact ⟨hd, Or.inl rfl⟩
    · rcases hk : ts.key with _ | k <;> simp only [hk] at hz
      · obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
        refine ⟨?_, Or.inr (Or.inr ⟨sid, w, ts, rfl, h, a, ha, rfl⟩)⟩
        show (tNext prm H e sid ts w a.1).2.challengeDone = true
        rcases a.1 <;> exact hd
      · rw [Invariants.mem_flat_pure _ _ _ hz]; exact ⟨hd, Or.inl rfl⟩
  · rw [opImpl_revealT_run] at hz
    rw [Invariants.mem_flat_pure _ _ _ hz]
    refine ⟨?_, Or.inl rfl⟩
    show (revealNext prm H e sid).2.challengeDone = true
    unfold revealNext
    split
    · exact hd
    · split
      · exact hd
      · exact hd
  · rw [opImpl_stepChallenge_run] at hz
    simp only [hd, ↓reduceIte] at hz
    rw [Invariants.mem_flat_pure _ _ _ hz]; exact ⟨hd, Or.inl rfl⟩

/-- The flattened step of the challenge session before it is done. -/
theorem flat_chal_run (tk : BobLT t) (w : UMsg t C) (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ)
    (hd : e.challengeDone = false) :
    ((flatImpl (prm := prm) H tk) (.inr (.stepChallenge w))).run (e, s) =
      ((initiator prm H).step e.challenge.state w).run s >>= fun a =>
        pure ((chalNext prm H e w a.1).1, ((chalNext prm H e w a.1).2, a.2)) := by
  rw [flatImpl_inr_run, opImpl_stepChallenge_run]
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  erw [StateT.run_bind]
  simp only [map_bind]
  refine bind_congr (m := ProbComp) fun a => ?_
  erw [StateT.run_pure]
  simp
  rfl

/-- The flattened opening step. -/
theorem flat_open_run (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ) :
    ((flatImpl (prm := prm) H tk) (.inr .openT)).run (e, s) =
      ((recipient prm H).init tk).run s >>= fun a =>
        pure ((openNext prm H e a.1).1, ((openNext prm H e a.1).2, a.2)) := by
  rw [flatImpl_inr_run, opImpl_openT_run]
  erw [StateT.run_bind]
  simp only [map_bind]
  refine bind_congr (m := ProbComp) fun a => ?_
  erw [StateT.run_pure]
  simp
  rfl

end FlatMem

section Conj

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {σ η τ : Type}

theorem envMap_self {H₀ : Hooks t Msg C η τ (StateT σ ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H₀)) : envMap (H₂ := H₀) id id e = e := by
  rcases e with ⟨c, ⟨st, tr⟩, d, ts⟩
  simp only [envMap]
  congr
  induction ts with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]; cases x; rfl

/-- A flattened handler carried to the environments of `H₀`. -/
def conjI (H₀ H : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT t) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (AKE.UAKE.Env (uakeSim prm H₀) × σ) ProbComp) :=
  fun q => StateT.mk fun x => Prod.map id (Prod.map (envMap (H₂ := H₀) id id) id) <$>
    ((flatImpl (prm := prm) H tk) q).run (envMap (H₂ := H) id id x.1, x.2)

theorem conjI_self (H₀ : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT t) :
    conjI (prm := prm) H₀ H₀ tk = flatImpl (prm := prm) H₀ tk := by
  funext q
  refine StateT.ext fun x => ?_
  change Prod.map id (Prod.map (envMap (H₂ := H₀) id id) id) <$>
    ((flatImpl (prm := prm) H₀ tk) q).run (envMap (H₂ := H₀) id id x.1, x.2) = _
  rw [envMap_self]
  conv_rhs => rw [← id_map ((flatImpl (prm := prm) H₀ tk q).run x)]
  congr 1
  funext z
  simp only [Prod.map, envMap_self, id]

/-- Two handlers whose flattened steps agree up to the cast agree after conjugation. -/
theorem conjI_eq {H₁ H₂ : Hooks t Msg C η τ (StateT σ ProbComp)} (H₀ : Hooks t Msg C η τ
      (StateT σ ProbComp)) (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm H₀) × σ)
    (h : Prod.map id (fun z => (envMap (H₂ := H₂) id id z.1, z.2)) <$>
        ((flatImpl (prm := prm) H₁ tk) q).run (envMap (H₂ := H₁) id id x.1, x.2) =
      ((flatImpl (prm := prm) H₂ tk) q).run (envMap (H₂ := H₂) id id
        (envMap (H₂ := H₁) id id x.1), x.2)) :
    ((conjI H₀ H₁ tk) q).run x = ((conjI H₀ H₂ tk) q).run x := by
  change Prod.map id (Prod.map (envMap (H₂ := H₀) id id) id) <$> _ =
    Prod.map id (Prod.map (envMap (H₂ := H₀) id id) id) <$> _
  rw [envMap_envMap] at h
  have : (id ∘ id : AliceState t Msg τ → AliceState t Msg τ) = id := rfl
  have h2 : (id ∘ id : BobState t η τ → BobState t η τ) = id := rfl
  rw [this, h2] at h
  rw [← h, Functor.map_map]
  congr 1
  funext z
  simp only [Prod.map, id]
  rw [envMap_envMap]
  rfl

/-- The run of a conjugated handler is the cast of the run of the handler. -/
theorem run2_conjI [SampleableType t.Key] (H₀ H : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT
    t) {St : Type}
    (key : AKE.UAKE.Env (uakeSim prm H₀) × σ → Option t.Key)
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (x₀ : AKE.UAKE.Env (uakeSim prm H) × σ) :
    Run2.map (Prod.map (envMap (H₂ := H₀) id id) id) <$>
        run2 (flatImpl (prm := prm) H tk) x₀ (fun x => (Flatten.doneE x.1, x.2))
          (fun x => key (envMap (H₂ := H₀) id id x.1, x.2)) ch po =ᵈ
      run2 (conjI H₀ H tk) (envMap (H₂ := H₀) id id x₀.1, x₀.2)
        (fun x => (Flatten.doneE x.1, x.2)) key ch po := by
  refine run2_dist _ _ (fun _ => True) (Prod.map (envMap (H₂ := H₀) id id) id)
    (fun _ _ _ _ _ => trivial) (fun q x _ => ?_) _ _ _ _ (fun x _ => ⟨trivial, ?_⟩)
    (fun _ => rfl) ch po x₀ trivial
  · change _ =ᵈ Prod.map id (Prod.map (envMap (H₂ := H₀) id id) id) <$>
      ((flatImpl (prm := prm) H tk) q).run (envMap (H₂ := H) id id
        (envMap (H₂ := H₀) id id x.1), x.2)
    rw [envMap_id_id]
  · simp only [Prod.map]
    rcases x with ⟨⟨c, ⟨st, tr⟩, d, ts⟩, s⟩
    rfl

theorem mem_conjI (H₀ H : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : AKE.UAKE.Env (uakeSim prm H₀) × σ) (z)
    (hz : z ∈ support (((conjI H₀ H tk) q).run x)) :
    ∃ z' ∈ support (((flatImpl (prm := prm) H tk) q).run (envMap (H₂ := H) id id x.1, x.2)),
      z = (z'.1, (envMap (H₂ := H₀) id id z'.2.1, z'.2.2)) := by
  change z ∈ support (Prod.map id (Prod.map (envMap (H₂ := H₀) id id) id) <$> _) at hz
  rw [support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact ⟨z', hz', rfl⟩

end Conj

section Run2UB

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S St K : Type} [SampleableType K]

/-- **Until bad for two stages.** If the handlers agree on every step from a state with `inv`
and without `bad`, and `bad` is absorbing in both, then every event of the run without `bad` at
the end has the same probability in both runs. -/
theorem run2_untilBad (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp)) (inv bad : S → Prop)
    (hinv₁ : ∀ q x, inv x → ∀ z ∈ support ((impl₁ q).run x), inv z.2)
    (hinv₂ : ∀ q x, inv x → ∀ z ∈ support ((impl₂ q).run x), inv z.2)
    (hagree : ∀ q x, inv x → ¬bad x → ∀ Q : spec.Range q × S → Prop,
      Pr{let z ← (impl₁ q).run x}[Q z ∧ ¬bad z.2] = Pr{let z ← (impl₂ q).run x}[Q z ∧ ¬bad z.2])
    (habs₁ : ∀ q x, inv x → bad x → ∀ z ∈ support ((impl₁ q).run x), bad z.2)
    (habs₂ : ∀ q x, inv x → bad x → ∀ z ∈ support ((impl₂ q).run x), bad z.2)
    (done : S → S) (hdone : ∀ x, inv x → inv (done x)) (hdoneBad : ∀ x, bad (done x) ↔ bad x)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (s₀ : S) (h₀ : inv s₀) (Q : Run2 S St → Prop) :
    Pr{let r ← run2 impl₁ s₀ done key ch po}[Q r ∧ ¬bad r.sPo] =
      Pr{let r ← run2 impl₂ s₀ done key ch po}[Q r ∧ ¬bad r.sPo] := by
  unfold run2
  simp only [map_bind]
  refine pe_congr _ _ _ fun b => ?_
  have hI₁ := simulateQ_run_preserves_inv_of_query impl₁ inv hinv₁ ch s₀ h₀
  have hI₂ := simulateQ_run_preserves_inv_of_query impl₂ inv hinv₂ ch s₀ h₀
  have key' := bind_bridge ((simulateQ impl₁ ch).run s₀) ((simulateQ impl₂ ch).run s₀)
    (fun z => drawK1 (key z.2) >>= fun K1 =>
      (fun w => (⟨b, z.1, z.2, w.1, w.2⟩ : Run2 S St)) <$>
        (simulateQ impl₁ (po z.1 (if b then K1 else key z.2))).run (done z.2))
    (fun z => drawK1 (key z.2) >>= fun K1 =>
      (fun w => (⟨b, z.1, z.2, w.1, w.2⟩ : Run2 S St)) <$>
        (simulateQ impl₂ (po z.1 (if b then K1 else key z.2))).run (done z.2))
    (fun z => inv z.2) (fun z => bad z.2) (fun _ y => bad y.sPo)
    hI₁ hI₂ ?_ ?_ ?_ ?_ (fun _ y => Q y)
  · simpa only [map_bind, bind_map_left, map_pure, Functor.map_map, bind_assoc, bind_pure_comp,
      Function.comp_def] using key'
  · exact untilBad_inv impl₁ impl₂ inv bad hinv₁ hinv₂ hagree habs₁ habs₂ ch s₀ h₀
  · intro z hz hnb q
    simp only [map_bind]
    refine pe_congr _ _ _ fun K1 => ?_
    have := untilBad_inv impl₁ impl₂ inv bad hinv₁ hinv₂ hagree habs₁ habs₂
      (po z.1 (if b then K1 else key z.2)) (done z.2) (hdone _ hz)
      (fun w => q ⟨b, z.1, z.2, w.1, w.2⟩)
    simpa only [map_bind, bind_map_left, map_pure, Functor.map_map, bind_assoc, bind_pure_comp,
      Function.comp_def] using this
  · intro z hz hb y hy
    obtain ⟨K1, -, hy⟩ := support_bind_exists hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (simulateQ_run_preserves_inv_of_query impl₁ (fun x => inv x ∧ bad x)
      (fun q x hx z hz => ⟨hinv₁ q x hx.1 z hz, habs₁ q x hx.1 hx.2 z hz⟩) _ _
      ⟨hdone _ (hI₁ z hz), (hdoneBad _).2 hb⟩ w hw).2
  · intro z hz hb y hy
    obtain ⟨K1, -, hy⟩ := support_bind_exists hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact (simulateQ_run_preserves_inv_of_query impl₂ (fun x => inv x ∧ bad x)
      (fun q x hx z hz => ⟨hinv₂ q x hx.1 z hz, habs₂ q x hx.1 hx.2 z hz⟩) _ _
      ⟨hdone _ (hI₂ z hz), (hdoneBad _).2 hb⟩ w hw).2

/-- **A counter of the queries in `p`**: a state counter that grows by at most one on each query
in `p`, and is kept by the others, grows by at most the query bound. -/
theorem counter_le (impl : QueryImpl spec (StateT S ProbComp)) (p : ι → Prop) [DecidablePred p]
    (c : S → ℕ) (hc : ∀ q x, ∀ z ∈ support ((impl q).run x), c z.2 ≤ c x + if p q then 1 else 0)
    {α : Type} (oa : OracleComp spec α) (n : ℕ) (hb : oa.IsQueryBoundP p n) (x : S) :
    ∀ z ∈ support ((simulateQ impl oa).run x), c z.2 ≤ c x + n := by
  induction oa using OracleComp.inductionOn generalizing n x with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind q k ih =>
    intro z hz
    rw [run_simulateQ_query_bind] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rw [isQueryBoundP_query_bind_iff] at hb
    have h1 := hc q x y hy
    have h2 := ih y.1 _ (hb.2 y.1) y.2 z hz
    by_cases hp : p q
    · simp only [hp, ↓reduceIte] at h1 h2
      have hn : 0 < n := hb.1.resolve_left (not_not.2 hp)
      omega
    · simp only [hp, ↓reduceIte] at h1 h2
      omega

/-- The states of a run: after the challenge stage, and after the key-distinguishing stage from
the state after `done`. -/
theorem run2_mem (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (r) (hr : r ∈ support (run2 impl s₀ done key ch po)) :
    ∃ z ∈ support ((simulateQ impl ch).run s₀), ∃ k, ∃ w ∈ support ((simulateQ impl
      (po z.1 k)).run (done z.2)), r.sCh = z.2 ∧ r.sPo = w.2 := by
  unfold run2 at hr
  obtain ⟨b, -, hr⟩ := support_bind_exists hr
  obtain ⟨z, hz, hr⟩ := support_bind_exists hr
  obtain ⟨K1, -, hr⟩ := support_bind_exists hr
  obtain ⟨w, hw, hr⟩ := support_bind_exists hr
  rw [(mem_support_pure_iff _ _).1 hr]
  exact ⟨z, hz, _, w, hw, rfl, rfl⟩

omit [SampleableType K] in
/-- **A disjoint cover by slots**: an event covered on the support by pairwise disjoint events
indexed below `N` has the sum of their probabilities. -/
theorem pe_sum_disjoint {α : Type} (mx : ProbComp α) (G : ℕ → α → Prop) (N : ℕ) (P : α → Prop)
    (hcov : ∀ a ∈ support mx, P a ↔ ∃ i < N, G i a)
    (hdisj : ∀ a i j, G i a → G j a → i = j) :
    ∑ i ∈ Finset.range N, Pr{let a ← mx}[G i a] = Pr{let a ← mx}[P a] := by
  induction N generalizing P with
  | zero =>
    rw [Finset.sum_range_zero, prEvent_congr_of_support mx P (fun _ => False)
      (fun a ha => by simpa using hcov a ha)]
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, prEvent_eq_prEvent_and_add_prEvent_and_not mx P (G N),
      ih (fun a => P a ∧ ¬G N a), add_comm]
    · congr 1
      exact prEvent_congr_of_support mx _ _ fun a ha =>
        ⟨fun h => ⟨(hcov a ha).2 ⟨N, Nat.lt_succ_self N, h⟩, h⟩, fun h => h.2⟩
    · intro a ha
      constructor
      · rintro ⟨hp, hn⟩
        obtain ⟨i, hi, hg⟩ := (hcov a ha).1 hp
        refine ⟨i, ?_, hg⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hi
        · exact absurd hg hn
      · rintro ⟨i, hi, hg⟩
        refine ⟨(hcov a ha).2 ⟨i, Nat.lt_succ_of_lt hi, hg⟩, fun hN => ?_⟩
        exact absurd (hdisj a i N hg hN) (Nat.ne_of_lt hi)

/-- An invariant kept by every step and by `done` holds after both stages. -/
theorem run2_inv (impl : QueryImpl spec (StateT S ProbComp)) (inv : S → Prop)
    (hinv : ∀ q x, inv x → ∀ z ∈ support ((impl q).run x), inv z.2) (s₀ : S) (h₀ : inv s₀)
    (done : S → S) (hdone : ∀ x, inv x → inv (done x)) (key : S → Option K)
    (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool) (r)
    (hr : r ∈ support (run2 impl s₀ done key ch po)) : inv r.sCh ∧ inv r.sPo := by
  obtain ⟨z, hz, k, w, hw, h1, h2⟩ := run2_mem impl s₀ done key ch po r hr
  have hz' := simulateQ_run_preserves_inv_of_query impl inv hinv ch s₀ h₀ z hz
  exact ⟨h1 ▸ hz', h2 ▸ simulateQ_run_preserves_inv_of_query impl inv hinv _ _ (hdone _ hz') w hw⟩

section Defer

open Classical in
/-- **Deferral of a single-use draw for two stages.** A family of handlers `impl p`, which draws
`smp p` at one firing step and never again after it (the value is then `stored`): drawing
`v ← D` first and running the handler of `pE v` (with `smp (pE v) = pure v`) has the distribution of
running the handler of `pL` (with `smp pL = D`). The decomposition of each step before firing,
`hdec`, need not be uniform in the step: it is chosen per step. -/
theorem run2_defer {P β Y : Type} (impl : P → QueryImpl spec (StateT S ProbComp))
    (smp : P → ProbComp β) (pE : β → P) (pL : P) (D : ProbComp β)
    (hpE : ∀ v, smp (pE v) = pure v) (hpL : smp pL = D) (stored : S → Option β)
    (inv : S → Prop)
    (hdec : ∀ q x, inv x → stored x = none →
      ∃ (pre : ProbComp ((spec.Range q × S) ⊕ Y)) (fire : Y → β → ProbComp (spec.Range q × S)),
        (∀ p, (impl p q).run x = pre >>= Sum.elim pure fun y => smp p >>= fire y) ∧
        (∀ z, Sum.inl z ∈ support pre → inv z.2 ∧ stored z.2 = none) ∧
        (∀ y v, ∀ z ∈ support (fire y v), inv z.2 ∧ stored z.2 = some v))
    (h_after : ∀ q x v, inv x → stored x = some v → (impl pL q).run x = (impl (pE v) q).run x)
    (h_keep : ∀ q x v, inv x → stored x = some v →
      ∀ z ∈ support ((impl (pE v) q).run x), inv z.2 ∧ stored z.2 = some v)
    (done : S → S) (hdone_inv : ∀ x, inv x → inv (done x))
    (hdone_st : ∀ x, stored (done x) = stored x) (key : S → Option K)
    (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool) (s₀ : S)
    (h₀ : inv s₀) (hn₀ : stored s₀ = none) :
    (D >>= fun v => run2 (impl (pE v)) s₀ done key ch po) =ᵈ run2 (impl pL) s₀ done key ch po := by
  let pre : (q : spec.Domain) → S → ProbComp ((spec.Range q × S) ⊕ Y) := fun q x =>
    if h : inv x ∧ stored x = none then Classical.choose (hdec q x h.1 h.2)
    else Sum.inl <$> (impl pL q).run x
  let fire : (q : spec.Domain) → S → Y → β → ProbComp (spec.Range q × S) := fun q x =>
    if h : inv x ∧ stored x = none then Classical.choose (Classical.choose_spec (hdec q x h.1 h.2))
    else fun _ _ => (impl pL q).run x
  have hspec : ∀ q x (h : inv x ∧ stored x = none),
      (∀ p, (impl p q).run x = pre q x >>= Sum.elim pure fun y => smp p >>= fire q x y) ∧
      (∀ z, Sum.inl z ∈ support (pre q x) → inv z.2 ∧ stored z.2 = none) ∧
      (∀ y v, ∀ z ∈ support (fire q x y v), inv z.2 ∧ stored z.2 = some v) := by
    intro q x h
    simp only [pre, fire, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (hdec q x h.1 h.2))
  -- the bit first
  unfold run2
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) (EvalDistEq.bind_right _ fun b => ?_)
  have key2 := OracleComp.deferred_two_stage D (fun v => impl (pE v)) (impl pL) stored inv pre fire
    (fun q x v hx hn => by
      rw [(hspec q x ⟨hx, hn⟩).1 (pE v)]
      simp only [hpE, pure_bind]
      exact EvalDistEq.rfl)
    (fun q x hx hn => by
      rw [(hspec q x ⟨hx, hn⟩).1 pL, hpL])
    (fun q x hx hn => (hspec q x ⟨hx, hn⟩).2.1)
    (fun q x y v hx hn => (hspec q x ⟨hx, hn⟩).2.2 y v)
    (fun q x v hx hv => by rw [h_after q x v hx hv])
    h_keep ch
    (fun z => (fun K1 => (z, if b then K1 else key z.2)) <$> drawK1 (key z.2))
    (fun _ m => (fun g => (m.1, g)) <$> po m.1.1 m.2) done hdone_inv hdone_st
    (fun w => pure (⟨b, w.1.1.1, w.1.1.2, w.1.2, w.2⟩ : Run2 S St)) s₀ h₀ hn₀
  simpa only [simulateQ_map, StateT.run_map, bind_map_left, map_bind, bind_assoc, pure_bind,
    Functor.map_map] using key2

end Defer

end Run2UB


section Eff

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)

/-- The part of Alice's target path before the effective secret: the draw and her
Diffie-Hellman input, or a failure. -/
def tPre (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) :
    ProbComp ((Option (AView t × Ans t (t.Bytes × t.CT) × Tag t) × PQState t) ⊕
      (EC t × t.Bytes × t.CT × GIn t)) := do
  let (key, enc) ← o.aliceDraw B.kyber
  match key, enc with
  | .ok a, .ok (ss, ct) =>
      match aliceDH o uk' B a with
      | .ok dA => pure (.inr (a, ss, ct, dA))
      | .error _ => pure (.inl (none, s))
  | _, _ => pure (.inl (none, s))

/-- The part of Alice's target path after the effective secret `e`. -/
def tFire (uk' : AliceLT t Msg) (B : Bundle t) (y : EC t × t.Bytes × t.CT × GIn t)
    (e : t.Bytes) :
    StateT (PQState t) ProbComp (Option (AView t × Ans t (t.Bytes × t.CT) × Tag t)) := do
  modify fun st => { st with tgt := some ⟨y.2.1, e⟩, queried := st.queried ++ [y.2.2.2] }
  match ← kdf o keysMode y.2.2.2 e with
  | some ks =>
      match aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok y.1)
          (.ok (y.2.1, y.2.2.1)) with
      | .ok av => do
          modify fun st => { st with
            log := { st.log with alice := some ⟨B.kyber, y.2.2.1, e, aliceAD av,
              mkKM y.2.2.2 e⟩ }
            dhA := some y.2.2.2 }
          pure (some (av, .ok (y.2.1, y.2.2.1), (mkKM y.2.2.2 e, (y.2.2.2, true))))
      | .error _ => pure none
  | none => pure none

/-- **Alice's target path, split at the effective secret.** -/
theorem tPath_dec (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (g : Option (TgtSec t))
    (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) :
    (tPath o prm keysMode ed g uk' B).run s = tPre o uk' B s >>= Sum.elim pure
      fun y => ed g y.2.1 >>= fun e => (tFire o prm keysMode uk' B y e).run s := by
  unfold tPath tPre
  simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, bind_assoc]
  refine bind_congr (m := ProbComp) fun ke => ?_
  rcases ke with ⟨_ | a, _ | ⟨ss, ct⟩⟩
  · simp
  · simp
  · simp
  · rcases hd : aliceDH o uk' B a with _ | dA
    · simp [hd]
    · simp only [hd, pure_bind, Sum.elim_inr]
      simp only [tFire, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left]
      rfl

/-- Alice's party step on a bundle from `start`: her hook, then the encryption of her message. -/
def contA (uk' : AliceLT t Msg) (B : Bundle t)
    (r : Option (AView t × Ans t (t.Bytes × t.CT) × Tag t) × PQState t) :
    ProbComp (AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) :=
  match r.1 with
  | none => pure (.reject, r.2)
  | some (av, enc, g) => (fun c => (.acceptAndSend (.sent uk' av enc g)
      (.initial (wireOf prm B av) c) false, r.2)) <$> ae.encrypt av.keys.chain (aliceAD av) uk'.msg

theorem alice_party (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ)
    (gi rt : Bool) (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)
    (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) :
    ((initiator prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk)).step (.start uk')
      (.bundle B)).run s =
      ((pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk).alice uk' B).run s >>=
        contA ae prm uk' B := by
  simp only [initiator, StateT.run_bind]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases r with ⟨_ | ⟨av, enc, g⟩, s'⟩
  · rfl
  · simp only [contA, pqCore, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left,
      StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]


/-- The effective secret drawn by `smp` while there is no target record, else the recorded one. -/
def edS (smp : ProbComp t.Bytes) : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes :=
  fun g _ => match g with
    | some g => pure g.eff
    | none => smp

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem edOf_ssIdeal {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) :
    edOf enc .ssIdeal = edS (ssDist enc) := by
  funext g ss
  cases g <;> rfl

omit [DecidableEq C] in
theorem tFire_tgt (uk' : AliceLT t Msg) (B : Bundle t) (y : EC t × t.Bytes × t.CT × GIn t)
    (v : t.Bytes) (s : PQState t) (z)
    (hz : z ∈ support ((tFire o prm keysMode uk' B y v).run s)) :
    z.2.tgt = some ⟨y.2.1, v⟩ := by
  unfold tFire at hz
  simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
  obtain ⟨w, hw, hz⟩ := support_bind_exists hz
  have hw' := (kdf_mem o keysMode _ _ _ w hw).1
  rcases hw1 : w.1 with _ | ks <;> simp only [hw1] at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rw [hw']
  · split at hz
    · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; simp only; rw [hw']
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rw [hw']

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem tPre_inl (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) (r)
    (hr : Sum.inl r ∈ support (tPre o uk' B s)) : r = (none, s) := by
  unfold tPre at hr
  obtain ⟨⟨key, enc⟩, -, hr⟩ := support_bind_exists hr
  rcases key with _ | a <;> rcases enc with _ | ⟨ss, ct⟩
  · simp at hr; exact hr
  · simp at hr; exact hr
  · simp at hr; exact hr
  · rcases hd : aliceDH o uk' B a with _ | dA <;> simp [hd] at hr
    exact hr

/-- The guard of Alice's target path. -/
abbrev guardT (gs : Option ℕ) (gi : Bool) (tk : BobLT t) (uk' : AliceLT t Msg) (B : Bundle t)
    (s : PQState t) : Bool :=
  aliceEligible o prm uk' B && (if gi then gateAt kind tk (gs.getD 0) s B else targetOk tk s B)

/-- The outcomes of Alice's hook: the target record unchanged, or set by her target path with an
outcome of the effective-secret draw. -/
theorem alice_tgt (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ)
    (gi rt : Bool) (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)
    (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) (y)
    (hy : y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk).alice uk'
      B).run s)) :
    y.2.tgt = s.tgt ∨ (guardT o prm kind gs gi tk uk' B s = true ∧
      ∃ ss v, v ∈ support (ed s.tgt ss) ∧ y.2.tgt = some ⟨ss, v⟩) := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
  by_cases hg : guardT o prm kind gs gi tk uk' B s = true
  · rw [if_pos hg] at hy
    rw [tPath_dec] at hy
    obtain ⟨r, hr, hy⟩ := support_bind_exists hy
    rcases r with r | y'
    · simp only [Sum.elim_inl, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rw [tPre_inl o uk' B s _ hr]
      exact Or.inl rfl
    · simp only [Sum.elim_inr] at hy
      obtain ⟨v, hv, hy⟩ := support_bind_exists hy
      exact Or.inr ⟨hg, y'.2.1, v, hv, tFire_tgt o prm keysMode uk' B y' v s y hy⟩
  · rw [if_neg hg] at hy
    rcases fbPath_mem o prm uk' B s y hy with ⟨-, h2⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
    · rw [h2]; exact Or.inl rfl
    · exact Or.inl rfl

/-- The outcomes of a step for the target record: unchanged, or set by Alice's target path from
`start` on a bundle with the guard. -/
theorem step_tgt (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ)
    (gi rt : Bool) (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (e : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk)))
    (s : PQState t) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi rt
      pin uk tk) tk) q).run (e, s))) :
    z.2.2.tgt = s.tgt ∨ ∃ uk' B, q = .inr (.stepChallenge (.bundle B)) ∧
      e.challengeDone = false ∧ (e.challenge.state : AliceState t Msg (Tag t)) = .start uk' ∧
      guardT o prm kind gs gi tk uk' B s = true ∧
      ∃ ss v, v ∈ support (ed s.tgt ss) ∧ z.2.2.tgt = some ⟨ss, v⟩ := by
  rcases flat_mem _ tk q e s z hz with h | ⟨-, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩ |
    ⟨w, hq, hd, a, ha, h⟩
  · rw [h]; exact Or.inl rfl
  · rw [h]
    rcases init_mem o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk s a ha with
      ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact Or.inl rfl
    · rw [h2]; exact Or.inl rfl
  · rw [h]
    exact Or.inl (bob_step_mem o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk _ w s a
        ha).2.2.2.1
  · rw [h]
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk _ w s a ha with
      ⟨-, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h2⟩
    · rw [h2]; exact Or.inl rfl
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      rw [hya]
      rcases alice_tgt o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk uk' B s y hy with
        h3 | ⟨hg, h3⟩
      · exact Or.inl h3
      · subst hw
        exact Or.inr ⟨uk', B, hq, hd, hst, hg, h3⟩
    · rw [h2]; exact Or.inl rfl
theorem alice_party' (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ)
    (gi rt : Bool) (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)
    (st : (initiator prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk)).State)
    (uk' : AliceLT t Msg) (hst : st = .start uk') (B : Bundle t) (s : PQState t) :
    ((initiator prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk)).step st
      (.bundle B)).run s =
      ((pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk).alice uk' B).run s >>=
        contA ae prm uk' B := by
  subst hst
  exact alice_party o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk uk' B s

section DeferEff

variable (gs : Option ℕ) (gi rt : Bool) (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)

/-- The world whose effective secret is drawn by `smp`. -/
abbrev HE (smp : ProbComp t.Bytes) :=
  pqCore o ae prm hasOPK kind keysMode (edS smp) gs gi rt pin uk tk

/-- The step that draws the effective secret: Alice's step from `start` on a bundle with the
guard. -/
def FiresE {E : Type} (done : E → Bool) (st : E → AliceState t Msg (Tag t))
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : E × PQState t) : Prop :=
  ∃ uk' B, q = .inr (.stepChallenge (.bundle B)) ∧ done x.1 = false ∧ st x.1 = .start uk' ∧
    guardT o prm kind gs gi tk uk' B x.2 = true

/-- **The steps of two samplers agree** off the drawing step, or once the secret is recorded. -/
theorem conj_eqE (D smp₁ smp₂ : ProbComp t.Bytes) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)) ×
      PQState t)
    (hx : ¬FiresE o prm kind gs gi tk (fun e => e.challengeDone) (fun e => e.challenge.state) q x ∨
      x.2.tgt.isSome) :
    ((conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
        (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₁) tk) q).run x =
      ((conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
        (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₂) tk) q).run x := by
  refine conjI_eq _ tk q x (flat_flat_step_q id id tk _ x.2 q ?_ ?_ ?_ fun _ => rfl)
  · intro w hw hd
    generalize hst : (envMap (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₁) id id
      x.1).challenge.state = st
    have hst' : (x.1.challenge.state : AliceState t Msg (Tag t)) = st := hst
    cases st with
    | start uk' =>
      rcases w with B | ⟨wi, c⟩ | c
      · have hA : ((HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₁).alice uk' B).run x.2 =
            ((HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₂).alice uk' B).run x.2 := by
          simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hg : guardT o prm kind gs gi tk uk' B x.2 = true
          · have htg : ∃ g, x.2.tgt = some g := by
              rcases hx with hx | hx
              · exact absurd ⟨uk', B, hw, hd, hst', hg⟩ hx
              · exact Option.isSome_iff_exists.1 hx
            obtain ⟨g, htg⟩ := htg
            rw [if_pos hg, if_pos hg, htg]
            rfl
          · rw [if_neg hg, if_neg hg]
        simp only [id]
        rw [alice_party, alice_party, hA]
        exact Erasure.mapR_id_map _
      · simp [initiator, mapR]
      · simp [initiator, mapR]
    | sent uk' av enc g =>
      rcases w with B | ⟨wi, c⟩ | c
      · simp [initiator, mapR]
      · simp [initiator, mapR]
      · simp only [initiator, pqCore, id]
        rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
        · simp [mapR]
        · by_cases hm : m = uk'.msg <;> simp [hm, mapR]
    | done uk' av enc g => rcases w with B | ⟨wi, c⟩ | c <;> simp [initiator, mapR]
  · intro sid ts w _ _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := bob_step_map (prm := prm) (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₁)
      (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₂) id id id x.2
      (fun _ _ _ _ => by simp; rfl) (fun _ _ _ _ _ => by simp [pqCore])
      (fun _ _ _ _ _ => by simp [pqCore]) ts.state w
    rw [hm] at this
    exact this
  · intro _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := init_map (prm := prm) (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₁)
      (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp₂) id id id tk x.2 (by simp; rfl)
    rw [hm] at this
    exact this


/-- The flattened output of Alice's party step on the bundle `B` from the environment `e`. -/
abbrev foE (D : ProbComp t.Bytes)
    (e : AKE.UAKE.Env (uakeSim prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)))
    (B : Bundle t)
    (a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) :=
  ((chalNext prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D) e (.bundle B) a.1).1,
    ((chalNext prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D) e (.bundle B) a.1).2,
      a.2))

/-- **The drawing step, split at the draw.** -/
theorem fire_decE (D smp : ProbComp t.Bytes)
    (x : AKE.UAKE.Env (uakeSim prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)) ×
      PQState t) (uk' : AliceLT t Msg) (B : Bundle t) (hd : x.1.challengeDone = false)
    (hst : (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk')
    (hg : guardT o prm kind gs gi tk uk' B x.2 = true) (htg : x.2.tgt = none) :
    ((conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
        (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp) tk)
        (.inr (.stepChallenge (.bundle B)))).run x =
      (tPre o uk' B x.2 >>= Sum.elim
        (fun r => (fun a => Sum.inl (foE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D x.1 B
          a)) <$> contA ae prm uk' B r) (fun y => pure (Sum.inr y))) >>= Sum.elim pure
        fun y => smp >>= fun v => (tFire o prm keysMode uk' B y v).run x.2 >>= fun r =>
          (foE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D x.1 B) <$> contA ae prm
              uk' B r := by
  have hfo : ∀ a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t,
      Prod.map id (Prod.map (envMap (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
        id id) id) ((chalNext prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp)
          (envMap id id x.1) (.bundle B) a.1).1, ((chalNext prm (HE o ae prm hasOPK kind keysMode
          gs gi rt pin uk tk smp) (envMap id id x.1) (.bundle B) a.1).2, a.2)) =
        foE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D x.1 B a := by
    intro a
    have h := chalNext_envMap (H₁ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp)
      (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D) id id
      (envMap id id x.1) (.bundle B) a.1
    rw [envMap_id_id, mapR_id] at h
    simp only [foE, ← h]
    rfl
  change Prod.map id (Prod.map (envMap (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
    id id) id) <$> ((flatImpl (prm := prm) (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp)
      tk) (.inr (.stepChallenge (.bundle B)))).run (envMap id id x.1, x.2) = _
  have hd' : (envMap (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp) id id
    x.1).challengeDone = false := hd
  have hst' : (envMap (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp) id id
    x.1).challenge.state = .start uk' := hst
  rw [flat_chal_run _ tk _ _ _ hd',
    alice_party' o ae prm hasOPK kind keysMode _ gs gi rt pin uk tk _ uk' hst']
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
  rw [if_pos hg, tPath_dec, htg]
  simp only [bind_assoc]
  show Prod.map id (Prod.map (envMap (H₂ := HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
    id id) id) <$> ((tPre o uk' B x.2 >>= fun r => Sum.elim pure (fun y => edS smp none y.2.1 >>=
      fun e => (tFire o prm keysMode uk' B y e).run x.2) r >>= contA ae prm uk' B) >>=
      fun (a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) =>
        pure ((chalNext prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp)
          (envMap id id x.1) (.bundle B) a.1).1, ((chalNext prm (HE o ae prm hasOPK kind keysMode
          gs gi rt pin uk tk smp) (envMap id id x.1) (.bundle B) a.1).2, a.2))) = _
  simp only [map_bind, bind_assoc, map_pure]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases r with r | y
  · simp only [Sum.elim_inl, pure_bind, bind_map_left]
    refine bind_congr (m := ProbComp) fun a => ?_
    rw [hfo a]
  · simp only [Sum.elim_inr, pure_bind, edS, bind_assoc]
    refine bind_congr (m := ProbComp) fun v => bind_congr (m := ProbComp) fun r => ?_
    rw [map_eq_bind_pure_comp]
    refine bind_congr (m := ProbComp) fun a => ?_
    rw [hfo a]
    rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq C] [SampleableType t.Key] in
theorem contA_state (uk' : AliceLT t Msg) (B : Bundle t) (r) (a)
    (ha : a ∈ support (contA ae prm uk' B r)) : a.2 = r.2 := by
  unfold contA at ha
  split at ha
  · simp at ha; rw [ha]
  · simp only [support_map, Set.mem_image] at ha
    obtain ⟨c, -, rfl⟩ := ha
    rfl

/-- **Deferral of the effective secret.** Drawing it first has the distribution of drawing it at
Alice's target step. -/
theorem defer_eff (D : ProbComp t.Bytes) {St : Type}
    (key : AKE.UAKE.Env (uakeSim prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)) ×
      PQState t → Option t.Key)
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (s₀ : AKE.UAKE.Env (uakeSim prm (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)) ×
      PQState t) (hn₀ : s₀.2.tgt = none) :
    (D >>= fun v => run2 (conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
        (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk (pure v)) tk) s₀
        (fun x => (Flatten.doneE x.1, x.2)) key ch po) =ᵈ
      run2 (flatImpl (prm := prm) (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D) tk) s₀
        (fun x => (Flatten.doneE x.1, x.2)) key ch po := by
  rw [← conjI_self]
  refine run2_defer (Y := EC t × t.Bytes × t.CT × GIn t)
    (fun smp => conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
      (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk smp) tk) id pure D D (fun _ => rfl) rfl
    (fun x => x.2.tgt.map (·.eff)) (fun _ => True) ?_ ?_ ?_ (fun x => (Flatten.doneE x.1, x.2))
    (fun _ _ => trivial) (fun _ => rfl) key ch po s₀ trivial (by simp [hn₀])
  · intro q x _ hn
    have htg : x.2.tgt = none := by simpa using hn
    by_cases hF : FiresE o prm kind gs gi tk (fun e => e.challengeDone)
        (fun e => e.challenge.state) q x
    · obtain ⟨uk', B, rfl, hd, hst, hg⟩ := hF
      refine ⟨_, _, fun p => fire_decE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D p x uk' B
        hd hst hg htg, ?_, ?_⟩
      · intro z hz
        obtain ⟨r, hr, hz⟩ := support_bind_exists hz
        rcases r with r | y
        · rw [tPre_inl o uk' B x.2 r hr] at hz
          change Sum.inl z ∈ support ((fun a => Sum.inl (foE o ae prm hasOPK kind keysMode gs gi
            rt pin uk tk D x.1 B a)) <$> contA ae prm uk' B (none, x.2)) at hz
          rw [support_map] at hz
          obtain ⟨a, ha, he⟩ := hz
          have hz' := Sum.inl.inj he
          subst hz'
          have h1 : a.2 = x.2 := contA_state ae prm uk' B _ a ha
          refine ⟨trivial, ?_⟩
          show Option.map _ a.2.tgt = _
          rw [h1, htg]
          rfl
        · change Sum.inl z ∈ support (pure (Sum.inr y) : ProbComp _) at hz
          simp at hz
      · intro y v z hz
        obtain ⟨r, hr, hz⟩ := support_bind_exists hz
        change z ∈ support ((foE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D x.1 B) <$>
          contA ae prm uk' B r) at hz
        rw [support_map] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        refine ⟨trivial, ?_⟩
        have h1 := contA_state ae prm uk' B _ a ha
        have h2 := tFire_tgt o prm keysMode uk' B y v x.2 r hr
        show Option.map _ a.2.tgt = _
        rw [h1, h2]
        rfl
    · refine ⟨Sum.inl <$> ((conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
        (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D) tk) q).run x,
        fun y v => (fun z => (z.1, (z.2.1, { z.2.2 with tgt := some ⟨y.2.1, v⟩ }))) <$>
          ((conjI (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D)
            (HE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D) tk) q).run x,
        fun p => ?_, fun z hz => ?_, fun y v z hz => ?_⟩
      · rw [conj_eqE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D p D q x (Or.inl hF)]
        simp
      · simp only [support_map, Set.mem_image, Sum.inl.injEq, exists_eq_right] at hz
        obtain ⟨z', hz', rfl⟩ := mem_conjI _ _ tk q x z hz
        refine ⟨trivial, ?_⟩
        rcases step_tgt o ae prm hasOPK kind keysMode _ gs gi rt pin uk tk q _ x.2 z' hz' with
          h | ⟨uk', B, hq, hd, hst, hg, -⟩
        · simp only; rw [h, htg]; rfl
        · exact absurd ⟨uk', B, hq, hd, hst, hg⟩ hF
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨z', -, rfl⟩ := hz
        exact ⟨trivial, rfl⟩
  · intro q x v _ hv
    refine conj_eqE o ae prm hasOPK kind keysMode gs gi rt pin uk tk D D (pure v) q x (Or.inr ?_)
    rcases h : x.2.tgt with _ | g
    · rw [h] at hv; cases hv
    · rfl
  · intro q x v _ hv z hz
    refine ⟨trivial, ?_⟩
    obtain ⟨z', hz', rfl⟩ := mem_conjI _ _ tk q x z hz
    obtain ⟨g, hg, hgv⟩ := Option.map_eq_some_iff.1 hv
    rcases step_tgt o ae prm hasOPK kind keysMode _ gs gi rt pin uk tk q _ x.2 z' hz' with
      h | ⟨uk', B, -, -, -, -, ss, v', hv', h⟩
    · simp only; rw [h]; exact hv
    · simp only; rw [h]
      have hx : x.2.tgt = some g := hg
      rw [hx] at hv'
      simp only [edS, support_pure, Set.mem_singleton_iff] at hv'
      simp [hv', hgv]

end DeferEff

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem inl_not_mem_inr (α β : Type) (m : ProbComp β) (z : α) :
    Sum.inl z ∉ support ((fun b => (Sum.inr b : α ⊕ β)) <$> m) := by
  rw [support_map]
  rintro ⟨_, _, h⟩
  cases h

section DeferPin

variable (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ) (gi rt : Bool)
  (uk : AliceLT t Msg) (tk : BobLT t)

/-- The world whose key pair of the opening `i` is `p`, or drawn at the opening. -/
abbrev HP (p : Option (PQ t)) :=
  pqCore o ae prm hasOPK kind keysMode ed (some i) gi rt p uk tk

/-- The key pair of the opening `i`. -/
def smpP (p : Option (PQ t)) : ProbComp (PQ t) :=
  match p with
  | some q => pure q
  | none => o.pqKeys

/-- The one-time prekey of an opening. -/
def opkDraw : ProbComp (Option (EC t)) := if hasOPK then some <$> o.ecKeys else pure none

/-- The opening `i` after the key pair `pq`. -/
def openRest (tk' : BobLT t) (opk : Option (EC t)) (pq : PQ t) :
    ProbComp (Option (BobSession t) × Option (PQ t)) := do
  match ← o.sign tk'.ik.2 (o.encodePQ pq.1) with
  | .ok σ => pure (some ⟨opk, pq, σ⟩, some pq)
  | .error _ => pure (none, some pq)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem openAt_fire (hk : kind = .oneTime) (p : Option (PQ t)) (tk' : BobLT t) :
    openAt o hasOPK kind (some i) p i tk' =
      opkDraw o hasOPK >>= fun opk => smpP o p >>= openRest o tk' opk := by
  subst hk
  unfold openAt opkDraw
  simp only [↓reduceIte]
  cases hasOPK <;> cases p <;> simp [smpP, openRest] <;> rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem openAt_nf (c : ℕ) (hc : kind = .oneTime → c ≠ i) (p p' : Option (PQ t))
    (tk' : BobLT t) : openAt o hasOPK kind (some i) p c tk' = openAt o hasOPK kind (some i) p'
        c tk' := by
  unfold openAt
  cases kind
  · have : ¬(some i = some c) := fun h => hc rfl (Option.some.inj h).symm
    simp [this]
  · rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem openAt_snd (gs : Option ℕ) (p : Option (PQ t)) (c : ℕ) (tk' : BobLT t) (r)
    (hr : r ∈ support (openAt o hasOPK kind gs p c tk')) :
    r.2 = none ∨ (kind = .oneTime ∧ gs = some c) := by
  unfold openAt at hr
  cases kind
  · by_cases hc : gs = some c
    · exact Or.inr ⟨rfl, hc⟩
    · simp only [hc, ↓reduceIte, support_map, Set.mem_image] at hr
      obtain ⟨_, _, rfl⟩ := hr
      exact Or.inl rfl
  · simp only [support_map, Set.mem_image] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact Or.inl rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem openRest_snd (tk' : BobLT t) (opk : Option (EC t)) (v : PQ t) (r)
    (hr : r ∈ support (openRest o tk' opk v)) : r.2 = some v := by
  unfold openRest at hr
  obtain ⟨σ, -, hr⟩ := support_bind_exists hr
  rcases σ with _ | σ <;> simp at hr <;> rw [hr]

/-- The rest of Bob's opening after the draw `r`. -/
def contI (σ : t.Sig) (s : PQState t) (r : Option (BobSession t) × Option (PQ t)) :
    AKE.UAKE.Party.InitResult (BobState t Bool (Tag t)) (UMsg t C) × PQState t :=
  (match r.1 with
    | none => .waitForMsg .dead
    | some sess => .speakFirst (.awaiting tk sess (decide (some i = some s.opens) ||
        ((some i).isSome && decide (kind = .lastResort)))) (.bundle (bundleOf prm tk σ sess)),
            afterOpenP s r)

theorem init_party (p : Option (PQ t)) (σ : t.Sig) (hσ : tk.spkSig = .ok σ) (s : PQState t) :
    ((recipient prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p)).init tk).run s =
      openAt o hasOPK kind (some i) p s.opens tk >>= fun r =>
        pure (contI prm kind i tk σ s r) := by
  simp only [recipient, hσ]
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, Hybrids.liftM_run_st,
    bind_map_left, StateT.run_modify, StateT.run_pure, bind_assoc]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases hr : r.1 with _ | sess <;> simp [hr, contI]

theorem init_dead (p : Option (PQ t)) (e : t.Bytes ⊕ Unit → Prop) (hσ : ∀ σ, tk.spkSig ≠ .ok σ)
    (s : PQState t) :
    ((recipient prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p)).init tk).run s =
      pure (.waitForMsg .dead, s) := by
  rcases h : tk.spkSig with e' | σ
  · simp only [recipient, h]; rfl
  · exact absurd h (hσ σ)


omit [DecidableEq C] in
theorem alice_frame (ed' : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ)
    (gi' rt' : Bool) (pin : Option (PQ t)) (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t)
    (y) (hy : y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed' gs gi' rt' pin uk tk).alice
      uk' B).run s)) : y.2.slotPair = s.slotPair ∧ y.2.opens = s.opens := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
  by_cases hg : guardT o prm kind gs gi' tk uk' B s = true
  · rw [if_pos hg] at hy
    obtain ⟨-, h2, h3, -⟩ := tPath_mem o prm keysMode ed' s.tgt uk' B s y hy
    exact ⟨h3, h2⟩
  · rw [if_neg hg] at hy
    rcases fbPath_mem o prm uk' B s y hy with ⟨-, h2⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
    · rw [h2]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- The outcomes of a step for the key pair of the opening `i`: unchanged, except at the opening
`i` of a one-time key with a valid signature; the counter grows. -/
theorem step_slot (p : Option (PQ t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (e : AKE.UAKE.Env (uakeSim prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p)))
    (s : PQState t) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk
      p) tk) q).run (e, s))) :
    s.opens ≤ z.2.2.opens ∧ (z.2.2.slotPair = s.slotPair ∨
      (q = .inr .openT ∧ kind = .oneTime ∧ s.opens = i ∧ ∃ σ, tk.spkSig = .ok σ)) := by
  rcases flat_mem _ tk q e s z hz with h | ⟨hq, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩ |
    ⟨w, hq, hd, a, ha, h⟩
  · rw [h]; exact ⟨le_rfl, Or.inl rfl⟩
  · rw [h]
    rcases hσ : tk.spkSig with e' | σ
    · rw [init_dead o ae prm hasOPK kind keysMode ed i gi rt uk tk p (fun _ => True)
        (fun σ h' => by rw [hσ] at h'; cases h')] at ha
      simp only [support_pure, Set.mem_singleton_iff] at ha
      rw [ha]; exact ⟨le_rfl, Or.inl rfl⟩
    · rw [init_party o ae prm hasOPK kind keysMode ed i gi rt uk tk p σ hσ] at ha
      obtain ⟨r, hr, ha⟩ := support_bind_exists ha
      rw [(mem_support_pure_iff _ _).1 ha]
      refine ⟨Nat.le_succ _, ?_⟩
      rcases openAt_snd o hasOPK kind _ p _ tk r hr with h2 | ⟨hk, hc⟩
      · left; simp [contI, afterOpenP, h2]
      · right; exact ⟨hq, hk, (Option.some.inj hc).symm, σ, rfl⟩
  · rw [h]
    obtain ⟨-, -, -, -, -, h4, h5⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed (some i) gi rt p
      uk tk _ w s a ha
    exact ⟨h4.ge, Or.inl h5⟩
  · rw [h]
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed (some i) gi rt p uk tk _ w s a ha with
      ⟨-, h2⟩ | ⟨uk', B, y, -, -, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h2⟩
    · rw [h2]; exact ⟨le_rfl, Or.inl rfl⟩
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      obtain ⟨h3, h4⟩ := alice_frame o ae prm hasOPK kind keysMode uk tk ed (some i) gi rt p uk' B
        s y hy
      rw [hya, h3, h4]; exact ⟨le_rfl, Or.inl rfl⟩
    · rw [h2]; exact ⟨le_rfl, Or.inl rfl⟩

/-- **The steps of two key pairs of the opening `i` agree** off that opening. -/
theorem conj_eqP (p₀ p₁ p₂ : Option (PQ t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₀)) ×
      PQState t)
    (hx : ¬(q = .inr .openT ∧ kind = .oneTime ∧ x.2.opens = i) ∨ ∀ σ, tk.spkSig ≠ .ok σ) :
    ((conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₀)
        (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₁) tk) q).run x =
      ((conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₀)
        (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₂) tk) q).run x := by
  refine conjI_eq _ tk q x (flat_flat_step_q id id tk _ x.2 q ?_ ?_ ?_ fun _ => rfl)
  · intro w _ _
    exact (Erasure.mapR_id_map _).trans rfl
  · intro sid ts w _ _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := bob_step_map (prm := prm) (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₁)
      (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p₂) id id id x.2
      (fun _ _ _ _ => by simp; rfl) (fun _ _ _ _ _ => by simp [pqCore])
      (fun _ _ _ _ _ => by simp [pqCore]) ts.state w
    rw [hm] at this
    exact this
  · intro hq
    refine (Erasure.mapI_id_map _).trans ?_
    rcases hσ : tk.spkSig with e' | σ
    · rw [init_dead o ae prm hasOPK kind keysMode ed i gi rt uk tk p₁ (fun _ => True)
          (fun σ h' => by rw [hσ] at h'; cases h'),
        init_dead o ae prm hasOPK kind keysMode ed i gi rt uk tk p₂ (fun _ => True)
          (fun σ h' => by rw [hσ] at h'; cases h')]
      rfl
    · rw [init_party o ae prm hasOPK kind keysMode ed i gi rt uk tk p₁ σ hσ,
        init_party o ae prm hasOPK kind keysMode ed i gi rt uk tk p₂ σ hσ,
        openAt_nf o hasOPK kind i _ ?_ p₁ p₂]
      intro hk hc
      rcases hx with hx | hx
      · exact hx ⟨hq, hk, hc⟩
      · exact hx σ hσ

/-- The flattened output of Bob's opening from the environment `e`. -/
abbrev foP (e : AKE.UAKE.Env (uakeSim prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)))
    (a : AKE.UAKE.Party.InitResult (BobState t Bool (Tag t)) (UMsg t C) × PQState t) :=
  ((openNext prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none) e a.1).1,
    ((openNext prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none) e a.1).2, a.2))

/-- **The opening `i`, split at the draw of its key pair.** -/
theorem fire_decP (p : Option (PQ t))
    (x : AKE.UAKE.Env (uakeSim prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)) ×
      PQState t) (hk : kind = .oneTime) (hc : x.2.opens = i) (σ : t.Sig)
    (hσ : tk.spkSig = .ok σ) :
    ((conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)
        (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p) tk) (.inr .openT)).run x =
      ((fun opk => Sum.inr opk) <$> opkDraw o hasOPK) >>= Sum.elim pure fun opk =>
        smpP o p >>= fun v => openRest o tk opk v >>= fun r =>
          pure (foP o ae prm hasOPK kind keysMode ed i gi rt uk tk x.1
            (contI prm kind i tk σ x.2 r)) := by
  have hfo : ∀ a : AKE.UAKE.Party.InitResult (BobState t Bool (Tag t)) (UMsg t C) × PQState t,
      Prod.map id (Prod.map (envMap (H₂ := HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)
        id id) id) ((openNext prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p)
          (envMap id id x.1) a.1).1, ((openNext prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk
          tk p) (envMap id id x.1) a.1).2, a.2)) =
        foP o ae prm hasOPK kind keysMode ed i gi rt uk tk x.1 a := by
    intro a
    have h := openNext_envMap (H₁ := HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p)
      (H₂ := HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none) id id
      (envMap id id x.1) a.1
    rw [envMap_id_id, mapI_id] at h
    simp only [foP, ← h]
    rfl
  change Prod.map id (Prod.map (envMap (H₂ := HP o ae prm hasOPK kind keysMode ed i gi rt uk tk
    none) id id) id) <$> ((flatImpl (prm := prm) (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk
      p) tk) (.inr .openT)).run (envMap id id x.1, x.2) = _
  rw [flat_open_run, init_party o ae prm hasOPK kind keysMode ed i gi rt uk tk p σ hσ, hc,
    openAt_fire o hasOPK kind i hk]
  show Prod.map id (Prod.map (envMap (H₂ := HP o ae prm hasOPK kind keysMode ed i gi rt uk tk
    none) id id) id) <$> (((opkDraw o hasOPK >>= fun opk => smpP o p >>= openRest o tk opk) >>=
      fun r => pure (contI prm kind i tk σ x.2 r)) >>=
      fun (a : AKE.UAKE.Party.InitResult (BobState t Bool (Tag t)) (UMsg t C) × PQState t) =>
        pure ((openNext prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p)
          (envMap id id x.1) a.1).1, ((openNext prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk
          tk p) (envMap id id x.1) a.1).2, a.2))) = _
  simp only [map_bind, bind_assoc, pure_bind, map_pure, bind_map_left, Sum.elim_inr]
  refine bind_congr (m := ProbComp) fun opk => bind_congr (m := ProbComp) fun v =>
    bind_congr (m := ProbComp) fun r => ?_
  rw [hfo]

/-- **Deferral of the key pair of the opening `i`.** Drawing it first has the distribution of
drawing it at the opening `i`. -/
theorem defer_pin {St : Type}
    (key : AKE.UAKE.Env (uakeSim prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)) ×
      PQState t → Option t.Key)
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (s₀ : AKE.UAKE.Env (uakeSim prm (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)) ×
      PQState t) (hn₀ : s₀.2.slotPair = none) :
    (o.pqKeys >>= fun v => run2 (conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)
        (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk (some v)) tk) s₀
        (fun x => (Flatten.doneE x.1, x.2)) key ch po) =ᵈ
      run2 (flatImpl (prm := prm) (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none) tk) s₀
        (fun x => (Flatten.doneE x.1, x.2)) key ch po := by
  rw [← conjI_self]
  refine run2_defer (Y := Option (EC t))
    (fun p => conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)
      (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk p) tk) (smpP o) some none o.pqKeys
    (fun _ => rfl) rfl (fun x => x.2.slotPair) (fun x => x.2.slotPair.isSome → i < x.2.opens)
    ?_ ?_ ?_ (fun x => (Flatten.doneE x.1, x.2)) (fun _ h => h) (fun _ => rfl) key ch po s₀
    (by simp [hn₀]) hn₀
  · intro q x _ hn
    by_cases hF : q = .inr .openT ∧ kind = .oneTime ∧ x.2.opens = i ∧ ∃ σ, tk.spkSig = .ok σ
    · obtain ⟨rfl, hk, hc, σ, hσ⟩ := hF
      refine ⟨_, _, fun p => fire_decP o ae prm hasOPK kind keysMode ed i gi rt uk tk p x hk hc σ
        hσ, ?_, ?_⟩
      · intro z hz
        exact absurd hz (inl_not_mem_inr _ _ _ _)
      · intro opk v z hz
        obtain ⟨r, hr, hz⟩ := support_bind_exists hz
        rw [(mem_support_pure_iff _ _).1 hz]
        have h2 := openRest_snd o tk opk v r hr
        refine ⟨fun _ => ?_, ?_⟩
        · show i < (afterOpenP x.2 r).opens
          simp [afterOpenP, hc]
        · show (afterOpenP x.2 r).slotPair = some v
          simp [afterOpenP, h2]
    · refine ⟨Sum.inl <$> ((conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)
        (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none) tk) q).run x,
        fun _ v => (fun z => (z.1, (z.2.1, { z.2.2 with slotPair := some v, opens := i + 1 }))) <$>
          ((conjI (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none)
            (HP o ae prm hasOPK kind keysMode ed i gi rt uk tk none) tk) q).run x,
        fun p => ?_, fun z hz => ?_, fun y v z hz => ?_⟩
      · have hx : ¬(q = .inr .openT ∧ kind = .oneTime ∧ x.2.opens = i) ∨
            ∀ σ, tk.spkSig ≠ .ok σ := by
          by_cases h3 : q = .inr .openT ∧ kind = .oneTime ∧ x.2.opens = i
          · exact Or.inr fun σ hσ => hF ⟨h3.1, h3.2.1, h3.2.2, σ, hσ⟩
          · exact Or.inl h3
        rw [conj_eqP o ae prm hasOPK kind keysMode ed i gi rt uk tk none p none q x hx]
        simp
      · simp only [support_map, Set.mem_image, Sum.inl.injEq, exists_eq_right] at hz
        obtain ⟨z', hz', rfl⟩ := mem_conjI _ _ tk q x z hz
        rcases (step_slot o ae prm hasOPK kind keysMode ed i gi rt uk tk none q _ x.2 z' hz').2 with
          h | ⟨hq, hk, hc, σ, hσ⟩
        · refine ⟨fun h' => ?_, ?_⟩
          · have : z'.2.2.slotPair = none := by rw [h]; exact hn
            simp [this] at h'
          · show z'.2.2.slotPair = none
            rw [h]; exact hn
        · exact absurd ⟨hq, hk, hc, σ, hσ⟩ hF
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨z', -, rfl⟩ := hz
        exact ⟨fun _ => Nat.lt_succ_self i, rfl⟩
  · intro q x v hinv hv
    have hlt : i < x.2.opens := hinv (by simp [hv])
    exact conj_eqP o ae prm hasOPK kind keysMode ed i gi rt uk tk none none (some v) q x
      (Or.inl fun h => absurd h.2.2 (Nat.ne_of_gt hlt))
  · intro q x v hinv hv z hz
    have hlt : i < x.2.opens := hinv (by simp [hv])
    obtain ⟨z', hz', rfl⟩ := mem_conjI _ _ tk q x z hz
    obtain ⟨hle, h⟩ := step_slot o ae prm hasOPK kind keysMode ed i gi rt uk tk (some v) q _ x.2 z'
      hz'
    rcases h with h | ⟨-, -, hc, -⟩
    · exact ⟨fun _ => lt_of_lt_of_le hlt hle, by show z'.2.2.slotPair = _; rw [h]; exact hv⟩
    · exact absurd hc (Nat.ne_of_gt hlt)

end DeferPin

end Eff

section UB

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ) (rt : Bool)
  (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
/-- The first opening of a published key is kept by later openings. -/
theorem firstPub_append_of_mem (l m : List (ℕ × t.PK)) (pk : t.PK) (h : pk ∈ l.map Prod.snd) :
    firstPub (l ++ m) pk = firstPub l pk := by
  unfold firstPub
  rw [List.find?_append]
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  rcases hf : l.find? (fun x => decide (x.2 = y.2)) with _ | z
  · rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true rfl) (hf y hy)
  · rw [hf]; rfl

/-- **Monotonicity.** Once Alice has a record, a step keeps her record and her target attempt, and
only appends published keys. -/
theorem step_mono {gs : Option ℕ} {gi rawTrue gr : Bool} (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk
      tk)) × PQState t)
    (hx : HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr x)
    (ha : x.2.log.alice.isSome) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi
      rawTrue pin uk tk) tk) q).run x)) :
    z.2.2.log.alice = x.2.log.alice ∧ z.2.2.dhA = x.2.dhA ∧
      ∃ m, z.2.2.published = x.2.published ++ m := by
  refine Invariants.flat_rel _ tk
    (fun y => HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr y ∧
      y.2.log.alice.isSome)
    (fun y y' => y'.2.log.alice = y.2.log.alice ∧ y'.2.dhA = y.2.dhA ∧
      ∃ m, y'.2.published = y.2.published ++ m)
    (fun _ _ => ⟨rfl, rfl, [], by simp⟩) ?_ ?_ ?_ ?_ q x ⟨hx, ha⟩ z hz
  · intro e s w hy _ z hz
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk _ w s z hz with
      ⟨-, h2⟩ | ⟨uk', B, y, hst, -, -, -⟩ | ⟨uk', av, enc, g, -, hzz⟩
    · rw [h2]; exact ⟨rfl, rfl, [], by simp⟩
    · have := (hy.1.start uk' hst).2.1
      have h2 := hy.2
      rw [show s.log.alice = none from this] at h2
      cases h2
    · rw [hzz]; exact ⟨rfl, rfl, [], by simp⟩
  · intro e s sid ts w _ _ _ z hz
    obtain ⟨-, f1, f2, -, f4, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed gs gi rawTrue pin
      uk tk _ w s z hz
    exact ⟨f1, f2, [], by simp [f4]⟩
  · intro e s _ z hz
    rcases init_mem o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk s z hz with
      ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact ⟨rfl, rfl, [], by simp⟩
    · rw [h2]; exact ⟨rfl, rfl, _, rfl⟩
  · intro e s sid _
    exact ⟨rfl, rfl, [], by simp⟩

/-- **`SBad` is absorbing.** -/
theorem sbad_mono {gs : Option ℕ} {gi rawTrue gr : Bool} (j : ℕ) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk
      tk)) × PQState t)
    (hx : HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr x)
    (hb : SBad kind j x.2) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi
      rawTrue pin uk tk) tk) q).run x)) : SBad kind j z.2.2 := by
  obtain ⟨h1, h2, m, h3⟩ := step_mono o ae prm hasOPK kind keysMode ed pin uk tk q x hx hb.1 z hz
  refine ⟨by rw [h1]; exact hb.1, fun hg => hb.2 ⟨?_, ?_⟩⟩
  · have := hg.1; simp only [TFired] at this ⊢; rwa [h2] at this
  · have hs := hg.2
    obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hg.1
    rw [h2] at hd
    obtain ⟨rec, g, hrec, -, -, -, -, -, hpub⟩ := hx.target dA hd
    revert hs hpub
    cases kind
    · intro hs hpub
      simp only [slotOf, h1, h3, hrec, Option.bind_some] at hs ⊢
      rwa [firstPub_append_of_mem _ _ _ (hpub rfl)] at hs
    · intro hs _
      simpa [slotOf] using hs

/-- The per-slot world of the opening `i`. -/
abbrev H1 := pqCore o ae prm hasOPK kind keysMode ed (some i) true rt pin uk tk

/-- The slot-free world with the ghost of the opening `i`. -/
abbrev H2 := pqCore o ae prm hasOPK kind keysMode ed (some i) false false pin uk tk

/-- Off `SBad`, a session of Bob off the target path decapsulates the same in both worlds. -/
theorem decaps_off (s : PQState t) (hns : ¬SBad kind i s)
    (htgt : ∀ dA, s.dhA = some dA → s.log.alice.isSome) (sess : BobSession t) (p : BParams t)
    (hk : p.kyber = sess.pq) (htg : tagOf s p = none) :
    (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct = o.decaps p.kyber.2 p.ct := by
  rcases ha : s.log.alice with _ | rec
  · simp [loggedOps, ha]
  · have hg : GFired kind i s := by
      by_contra hg
      exact hns ⟨by rw [ha]; rfl, hg⟩
    obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hg.1
    have hn : ¬ (p.kyber.1 = rec.pk ∧ p.ct = rec.ct) := by
      intro hc
      simp [tagOf, hd, ha, hc] at htg
    rw [hk] at hn
    simp [loggedOps, ha, substDecaps, hn, hk]

/-- **Bob's step hooks agree off `SBad`.** -/
theorem bobKeys_agree (s : PQState t) (hns : ¬SBad kind i s)
    (htgt : ∀ dA, s.dhA = some dA → s.log.alice.isSome) (tk' : BobLT t) (sess : BobSession t)
    (h : Bool) (wi : Wire t) :
    ((H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk).bobKeys tk' sess h wi).run s =
      ((H2 o ae prm hasOPK kind keysMode ed i pin uk tk).bobKeys tk' sess h wi).run s := by
  simp only [pqCore, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases hp : bobPrefix o prm tk' sess wi with e | _ | p
  · rfl
  · rfl
  have hk := Erasure.bobPrefix_kyber o prm tk' sess wi p hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases htg : tagOf s p with _ | rec
  · simp only
    rw [decaps_off o kind i s hns htgt sess p hk htg]
    cases rt <;> cases h <;> rfl
  · rfl

omit [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
theorem bobSess_envMap_id {τ : Type} (st : BobState t Bool τ) : bobSess (mapB id id st) =
    bobSess st := by
  cases st <;> rfl

/-- The invariant moves along the cast between two worlds that differ only in the guard of the
target path and the decapsulation of handle `true`. -/
theorem hinv_cast (gi gi' rt' : Bool) (gr : Bool)
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed (some i) gi rt pin uk
      tk)) × PQState t)
    (hx : HInv o ae prm hasOPK kind keysMode ed (some i) gi rt pin uk tk gr x) :
    HInv o ae prm hasOPK kind keysMode ed (some i) gi' rt' pin uk tk gr
      (envMap (H₂ := pqCore o ae prm hasOPK kind keysMode ed (some i) gi' rt' pin uk tk) id id x.1,
        x.2) where
  start uk' hu := hx.start uk' hu
  sent hu := hx.sent hu
  target := hx.target
  bob ts hts := by
    simp only [envMap, List.mem_map] at hts
    obtain ⟨ts₀, h₀, rfl⟩ := hts
    exact hx.bob ts₀ h₀
  pub := hx.pub
  sorted := hx.sorted
  eff := hx.eff


/-- The cast from the environments of the slot-free world. -/
abbrev cX : AKE.UAKE.Env (uakeSim prm (H2 o ae prm hasOPK kind keysMode ed i pin uk tk)) →
    AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)) := envMap id id

/-- The cast to the environments of the slot-free world. -/
abbrev cY : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)) →
    AKE.UAKE.Env (uakeSim prm (H2 o ae prm hasOPK kind keysMode ed i pin uk tk)) := envMap id id

/-- The handler of the slot-free world, carried to the environments of the per-slot world. -/
noncomputable def implX :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)) ×
        PQState t) ProbComp) :=
  fun q => StateT.mk fun x => Prod.map id (Prod.map (cX o ae prm hasOPK kind keysMode ed i rt pin uk
    tk) id) <$> ((flatImpl (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i pin uk tk) tk) q).run
      (cY o ae prm hasOPK kind keysMode ed i rt pin uk tk x.1, x.2)

theorem implX_sim {α : Type} (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (H2 o ae prm hasOPK kind keysMode ed i pin uk tk)) × PQState t) :
    (fun z => (z.1, (cX o ae prm hasOPK kind keysMode ed i rt pin uk tk z.2.1, z.2.2))) <$>
        (simulateQ (flatImpl (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i pin uk tk) tk)
          oa).run x =
      (simulateQ (implX o ae prm hasOPK kind keysMode ed i rt pin uk tk) oa).run
        (cX o ae prm hasOPK kind keysMode ed i rt pin uk tk x.1, x.2) :=
  Proj.proj_sim _ _ (fun _ => True) (Prod.map (cX o ae prm hasOPK kind keysMode ed i rt pin
      uk tk) id)
    (fun _ _ _ _ _ => trivial)
    (fun q s _ => by
      change _ = Prod.map id (Prod.map (cX o ae prm hasOPK kind keysMode ed i rt pin uk
          tk) id) <$> _
      simp only [Prod.map, cX, cY, envMap_id_id]
      rfl) oa x trivial

/-- Alice's hooks agree when the two guards agree. -/
theorem alice_agree (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t)
    (hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) =
      (aliceEligible o prm uk' B && targetOk tk s B)) :
    ((H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk).alice uk' B).run s =
      ((H2 o ae prm hasOPK kind keysMode ed i pin uk tk).alice uk' B).run s := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte, Bool.false_eq_true,
    Option.getD_some]
  rw [hg]

/-- **The steps agree** off `SBad` and off a challenge step on which the two guards differ. -/
theorem step_agree
    (e : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)))
    (s : PQState t) (hns : ¬SBad kind i s)
    (htgt : ∀ dA, s.dhA = some dA → s.log.alice.isSome) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (hq : ∀ uk' B, q = .inr (.stepChallenge (.bundle B)) → e.challengeDone = false →
      (e.challenge.state : AliceState t Msg (Tag t)) = .start uk' →
      (aliceEligible o prm uk' B && gateAt kind tk i s B) =
        (aliceEligible o prm uk' B && targetOk tk s B)) :
    ((implX o ae prm hasOPK kind keysMode ed i rt pin uk tk) q).run (e, s) =
      ((flatImpl (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk) tk) q).run
        (e, s) := by
  have key := flat_flat_step_q (H₁ := H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)
    (H₂ := H2 o ae prm hasOPK kind keysMode ed i pin uk tk) id id tk e s q ?_ ?_ ?_
    (fun _ => rfl)
  · change Prod.map id (Prod.map (cX o ae prm hasOPK kind keysMode ed i rt pin uk tk) id) <$>
      ((flatImpl (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i pin uk tk) tk) q).run
        (envMap id id e, s) = _
    rw [← key, Functor.map_map]
    conv_rhs => rw [← id_map ((flatImpl (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt pin
      uk tk) tk q).run (e, s))]
    congr 1
    funext z
    simp only [Prod.map, id, cX]
    rw [envMap_envMap]
    rcases z with ⟨a, ⟨c, ⟨ch, tr⟩, dn, ts⟩, s'⟩
    simp only [envMap, tsMap, Function.comp_apply, id]
    congr
    induction ts with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, ih]; cases x; rfl
  · intro w hw hd
    subst hw
    have hq' := hq
    generalize hst : e.challenge.state = st at *
    cases st with
    | start uk' =>
      rcases w with B | ⟨wi, c⟩ | c
      · have hg := hq uk' B rfl hd rfl
        simp only [initiator, id, StateT.run_bind, map_bind]
        rw [alice_agree o ae prm hasOPK kind keysMode ed i rt pin uk tk uk' B s hg]
        refine bind_congr (m := ProbComp) fun z => ?_
        rcases z with ⟨_ | ⟨av, enc, g⟩, s'⟩
        · simp [mapR]
        · simp [StateT.run_bind, Hybrids.liftM_run_st, pqCore, mapR]
      · simp [initiator, mapR]
      · simp [initiator, mapR]
    | sent uk' av enc g =>
      rcases w with B | ⟨wi, c⟩ | c
      · simp [initiator, mapR]
      · simp [initiator, mapR]
      · simp only [initiator, pqCore, id]
        rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
        · simp [mapR]
        · by_cases hm : m = uk'.msg <;> simp [hm, mapR]
    | done uk' av enc g => rcases w with B | ⟨wi, c⟩ | c <;> simp [initiator, mapR]
  · intro sid ts w _ _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := bob_step_map (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i pin uk tk) id id id s (fun tk' sess h wi => by
        rw [bobKeys_agree o ae prm hasOPK kind keysMode ed i rt pin uk tk s hns htgt]
        simp) (fun _ _ _ _ _ => by simp [pqCore]) (fun _ _ _ _ _ => by simp [pqCore]) ts.state w
    rw [hm] at this
    exact this
  · intro _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := init_map (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i pin uk tk) id id id tk s (by simp; rfl)
    rw [hm] at this
    exact this

/-- A step of Alice on a bundle from `start` ends in a state of an outcome of her hook. -/
theorem alice_bundle_state {gi' rt' : Bool} (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t)
    (z) (hz : z ∈ support (((initiator prm (pqCore o ae prm hasOPK kind keysMode ed (some i) gi' rt'
      pin uk tk)).step (.start uk') (.bundle B)).run s)) :
    ∃ y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed (some i) gi' rt' pin uk tk).alice uk'
      B).run s), z.2 = y.2 := by
  simp only [initiator] at hz
  rw [StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  refine ⟨y, hy, ?_⟩
  rcases hy1 : y.1 with _ | ⟨av, enc, g⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    rw [(mem_support_pure_iff _ _).1 hz]
  · simp only [pqCore] at hz
    rw [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
    obtain ⟨c', -, hz⟩ := support_bind_exists hz
    change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    rw [(mem_support_pure_iff _ _).1 hz]

/-- A step of the challenge session ends in a state of an outcome of Alice's party step. -/
theorem chal_state {gi' rt' : Bool} (e : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind
      keysMode ed (some i) gi' rt' pin uk tk))) (s : PQState t) (w : UMsg t C)
    (hd : e.challengeDone = false) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed (some i) gi'
      rt' pin uk tk) tk) (.inr (.stepChallenge w))).run (e, s))) :
    ∃ a ∈ support (((initiator prm (pqCore o ae prm hasOPK kind keysMode ed (some i) gi' rt' pin uk
      tk)).step e.challenge.state w).run s), z.2.2 = a.2 := by
  rw [flatImpl_inr_run, opImpl_stepChallenge_run] at hz
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at hz
  obtain ⟨a, ha, rfl⟩ := Invariants.mem_flat_bind_pure _ _ s z hz
  exact ⟨a, ha, rfl⟩

section Fb

variable (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- On an eligible bundle with a drawn Kyber key, every outcome of the fallback path succeeds. -/
theorem fbPath_some (h : ModelReqs o valid shape good cipher) (uk' : AliceLT t Msg)
    (huk : valid uk'.ik) (B : Bundle t) (hel : aliceEligible o prm uk' B = true) (k : PQ t)
    (hk : k ∈ support o.pqKeys) (hB : B.kyber = k.1) (s : PQState t) (z)
    (hz : z ∈ support ((fbPath o prm uk' B).run s)) : z.1.isSome := by
  rcases fbPath_mem o prm uk' B s z hz with ⟨-, -⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
  · -- a failed acceptance has no support
    unfold fbPath at hz
    simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
    obtain ⟨zd, hdraw, hz⟩ := support_bind_exists hz
    obtain ⟨a, ss, ct, rfl, -, hss, dA, hd, -, hok, hder⟩ :=
      tpath_facts o prm valid shape good cipher h uk' huk B hel k hk hB zd hdraw
    obtain ⟨ks, hks⟩ := hder ss hss
    have hacc : (aliceAccept o prm uk' B (.ok a) (.ok (ss, ct))).isSome := by
      have h1 := hok ks
      rw [aliceAccept_tp]
      rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
        (.ok (ss, ct)) with e | av
      · rw [hx] at h1; cases h1
      · have h3 := congrArg Except.toOption hx
        rw [aliceTry_tp] at h3
        have hc : aChecks { o with derive := fun _ _ _ _ _ => .ok ks } uk' B = aChecks o uk' B :=
          rfl
        have hd' : aliceDH { o with derive := fun _ _ _ _ _ => .ok ks } uk' B a =
            aliceDH o uk' B a := rfl
        rw [hc, hd', hd] at h3
        split at h3
        · rename_i hck
          rw [if_pos hck]
          rcases hacc : o.account uk'.ik.1 prm.a B.identity prm.b with e' | self
          · simp [hacc] at h3
          · simp [hd, hks]
        · simp at h3
    rcases hx : aliceAccept o prm uk' B (.ok a) (.ok (ss, ct)) with _ | ⟨av, rec⟩
    · rw [hx] at hacc; cases hacc
    · simp only [hx] at hz
      simp [StateT.run_bind, StateT.run_modify] at hz
      subst hz; rfl
  · simp


/-- **The per-slot world on a differing guard**: Alice takes her fallback path and accepts, so
every outcome is in `SBad`. -/
theorem zero₁ (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (e : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)))
    (s : PQState t) (hx : HInv o ae prm hasOPK kind keysMode ed (some i) true rt pin uk tk false
      (e, s)) (uk' : AliceLT t Msg) (B : Bundle t) (hd : e.challengeDone = false)
    (hst : (e.challenge.state : AliceState t Msg (Tag t)) = .start uk')
    (hg1 : (aliceEligible o prm uk' B && gateAt kind tk i s B) = false)
    (hg2 : (aliceEligible o prm uk' B && targetOk tk s B) = true) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)
      tk) (.inr (.stepChallenge (.bundle B)))).run (e, s))) : SBad kind i z.2.2 := by
  obtain ⟨huk', -, hdA, -⟩ := hx.start uk' hst
  obtain ⟨a, ha, hza⟩ := chal_state o ae prm hasOPK kind keysMode ed i pin uk tk e s _ hd z hz
  rw [hst] at ha
  obtain ⟨y, hy, hya⟩ := alice_bundle_state o ae prm hasOPK kind keysMode ed i pin uk tk uk' B s a
    ha
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte,
    Option.getD_some] at hy
  rw [if_neg (by rw [hg1]; exact Bool.false_ne_true)] at hy
  have hel : aliceEligible o prm uk' B = true := by
    simp only [Bool.and_eq_true] at hg2; exact hg2.1
  have hg2' : (if false then gateAt kind tk ((some i).getD 0) s B else targetOk tk s B) = true := by
    simp only [Bool.and_eq_true] at hg2; simpa using hg2.2
  obtain ⟨k, hk, hB⟩ := guard_shaped _ (hinv_cast o ae prm hasOPK kind keysMode ed i rt pin uk tk
    true false false false (e, s) hx) hlr B hg2'
  have hsome := fbPath_some o prm valid shape good cipher h uk' (huk' ▸ huk) B hel k hk hB s y hy
  rcases fbPath_mem o prm uk' B s y hy with ⟨hn, -⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
  · rw [hn] at hsome; cases hsome
  · rw [hza, hya]
    refine ⟨rfl, fun hg => ?_⟩
    have := hg.1
    simp only [TFired] at this
    change s.dhA.isSome = true at this
    rw [show s.dhA = none from hdA] at this
    cases this

/-- **The slot-free world on a differing guard**: Alice takes her target path and accepts on a key
not first published by the opening `i`, so every outcome is in `SBad`. -/
theorem zero₂ (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e)
    (e : AKE.UAKE.Env (uakeSim prm (H2 o ae prm hasOPK kind keysMode ed i pin uk tk)))
    (s : PQState t) (hx : HInv o ae prm hasOPK kind keysMode ed (some i) false false pin uk tk false
      (e, s)) (uk' : AliceLT t Msg) (B : Bundle t) (hd : e.challengeDone = false)
    (hst : (e.challenge.state : AliceState t Msg (Tag t)) = .start uk')
    (hg1 : (aliceEligible o prm uk' B && gateAt kind tk i s B) = false)
    (hg2 : (aliceEligible o prm uk' B && targetOk tk s B) = true) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i pin uk tk)
      tk) (.inr (.stepChallenge (.bundle B)))).run (e, s))) : SBad kind i z.2.2 := by
  obtain ⟨huk', -, hdA, htg⟩ := hx.start uk' hst
  obtain ⟨a, ha, hza⟩ := chal_state o ae prm hasOPK kind keysMode ed i pin uk tk e s _ hd z hz
  rw [hst] at ha
  obtain ⟨y, hy, hya⟩ := alice_bundle_state o ae prm hasOPK kind keysMode ed i pin uk tk uk' B s a
    ha
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte, Bool.false_eq_true,
    Option.getD_some] at hy
  rw [if_pos hg2] at hy
  have hel : aliceEligible o prm uk' B = true := by
    simp only [Bool.and_eq_true] at hg2; exact hg2.1
  have hgate : gateAt kind tk i s B = false := by simpa [hel] using hg1
  have hg2' : (if false then gateAt kind tk ((some i).getD 0) s B else targetOk tk s B) = true := by
    simp only [Bool.and_eq_true] at hg2; simpa using hg2.2
  obtain ⟨k, hk, hB⟩ := guard_shaped (e, s) hx hlr B hg2'
  have hsome := tPath_some o prm keysMode ed valid shape good cipher h s.tgt
    (by rw [htg]; exact hed) uk' (huk' ▸ huk) B
    hel k hk hB s y hy
  obtain ⟨p1, -, -, -, -, p6⟩ := tPath_mem o prm keysMode ed s.tgt uk' B s y hy
  obtain ⟨⟨av, enc, g⟩, hy1⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨-, ss, ct, dA, e', ks, -, -, -, -, -, hlog, -⟩ := p6 av enc g hy1
  rw [hza, hya]
  refine ⟨by rw [hlog]; rfl, fun hg => ?_⟩
  have hsl := hg.2
  simp only [slotOf] at hsl
  cases hkd : kind
  · rw [hkd] at hsl
    simp only [hlog, Option.bind_some, p1] at hsl
    simp [gateAt, hkd, hsl] at hgate
  · -- for a last-resort key the two guards agree
    have hT : targetOk tk s B = true := by
      simp only [Bool.and_eq_true] at hg2; exact hg2.2
    simp only [targetOk, Bool.or_eq_true, decide_eq_true_eq] at hT
    have hkp : kyberPublished .lastResort tk [] B.kyber = true := by
      rcases hT with hT | hT
      · simp only [List.mem_map] at hT
        obtain ⟨⟨c, pk⟩, hm, hpk⟩ := hT
        have := (hx.pub c pk hm).2.2.2 hkd
        rw [← hpk]; exact this
      · exact hT
    simp [gateAt, hkd, hkp] at hgate

theorem mem_implX (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)) ×
        PQState t)
    (z) (hz : z ∈ support ((implX o ae prm hasOPK kind keysMode ed i rt pin uk tk q).run x)) :
    ∃ z' ∈ support (((flatImpl (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i pin uk tk) tk)
      q).run (cY o ae prm hasOPK kind keysMode ed i rt pin uk tk x.1, x.2)),
      z = (z'.1, (cX o ae prm hasOPK kind keysMode ed i rt pin uk tk z'.2.1, z'.2.2)) := by
  change z ∈ support (Prod.map id (Prod.map (cX o ae prm hasOPK kind keysMode ed i rt pin uk tk) id)
    <$> _) at hz
  rw [support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact ⟨z', hz', rfl⟩

omit [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
/-- A gate implies the slot-free guard. -/
theorem gate_target (st : PQState t) (B : Bundle t) (hg : gateAt kind tk i st B = true) :
    targetOk tk st B = true := by
  unfold gateAt at hg
  unfold targetOk
  cases kind
  · simp only [decide_eq_true_eq] at hg
    simp [List.mem_map.2 ⟨_, firstPub_mem hg, rfl⟩]
  · simp [hg]

/-- **Until `SBad`.** The per-slot world of the opening `i` and the slot-free world with the ghost
of `i` agree on every event of the two stages without `SBad kind i` at the end. -/
theorem ub_run2 (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (hpin : ∀ p, pin = some p → p ∈ support o.pqKeys)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (key : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)) ×
      PQState t → Option t.Key)
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (Q : Run2 (AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)) ×
      PQState t) St → Prop) :
    Pr{let r ← run2 (flatImpl (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt pin uk tk)
          tk) (Flatten.initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2)) key ch po}[
        Q r ∧ ¬SBad kind i r.sPo.2] =
      Pr{let r ← run2 (implX o ae prm hasOPK kind keysMode ed i rt pin uk tk)
            (Flatten.initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2)) key ch po}[
        Q r ∧ ¬SBad kind i r.sPo.2] := by
  have hgr : (false = true → true = true) := fun _ => rfl
  have hgr' : (false = true → false = true) := id
  -- the invariant of the slot-free world at the cast of a state
  have hY : ∀ x, HInv o ae prm hasOPK kind keysMode ed (some i) true rt pin uk tk false x →
      HInv o ae prm hasOPK kind keysMode ed (some i) false false pin uk tk false
        (cY o ae prm hasOPK kind keysMode ed i rt pin uk tk x.1, x.2) :=
    fun x hx => hinv_cast o ae prm hasOPK kind keysMode ed i rt pin uk tk true false false
        false x hx
  have hX : ∀ x, HInv o ae prm hasOPK kind keysMode ed (some i) false false pin uk tk false x →
      HInv o ae prm hasOPK kind keysMode ed (some i) true rt pin uk tk false
        (cX o ae prm hasOPK kind keysMode ed i rt pin uk tk x.1, x.2) :=
    fun x hx => hinv_cast o ae prm hasOPK kind keysMode ed i false pin uk tk false true rt
        false x hx
  refine run2_untilBad _ _
    (HInv o ae prm hasOPK kind keysMode ed (some i) true rt pin uk tk false)
    (fun x => SBad kind i x.2) ?_ ?_ ?_ ?_ ?_ _ (fun x hx => hx.done) (fun _ => Iff.rfl) key ch po
    _ hinv_init Q
  · exact fun q x hx z hz => hinv_step valid shape good cipher h huk hlr hlr1 hgr hpin hed q x hx z
      hz
  · intro q x hx z hz
    obtain ⟨z', hz', rfl⟩ := mem_implX o ae prm hasOPK kind keysMode ed i rt pin uk tk q x z hz
    exact hX _ (hinv_step valid shape good cipher h huk hlr hlr1 hgr' hpin hed q _ (hY x hx) z'
      hz')
  · intro q x hx hnb Q'
    rcases x with ⟨e, s⟩
    have htgt : ∀ dA, s.dhA = some dA → s.log.alice.isSome := fun dA hd => by
      obtain ⟨rec, -, hrec, -⟩ := hx.target dA hd
      rw [show s.log.alice = some rec from hrec]; rfl
    by_cases hD : ∃ uk' B, q = .inr (.stepChallenge (.bundle B)) ∧ e.challengeDone = false ∧
        (e.challenge.state : AliceState t Msg (Tag t)) = .start uk' ∧
        (aliceEligible o prm uk' B && gateAt kind tk i s B) ≠
          (aliceEligible o prm uk' B && targetOk tk s B)
    · obtain ⟨uk', B, rfl, hd, hst, hne⟩ := hD
      have hg1 : (aliceEligible o prm uk' B && gateAt kind tk i s B) = false := by
        by_contra hc
        rw [Bool.not_eq_false, Bool.and_eq_true] at hc
        exact hne (by rw [hc.1, hc.2, gate_target kind i tk s B hc.2])
      have hg2 : (aliceEligible o prm uk' B && targetOk tk s B) = true := by
        rw [hg1] at hne
        exact Bool.eq_true_of_not_eq_false (Ne.symm hne)
      rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz hq => hq.2
          (zero₁ o ae prm hasOPK kind keysMode ed i rt pin uk tk valid shape good cipher h huk hlr
            e s hx uk' B hd hst hg1 hg2 z hz),
        (OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz hq => ?_]
      obtain ⟨z', hz', rfl⟩ := mem_implX o ae prm hasOPK kind keysMode ed i rt pin uk tk _ (e, s) z
        hz
      exact hq.2 (zero₂ o ae prm hasOPK kind keysMode ed i pin uk tk valid shape good cipher h huk
        hlr hed _ s (hY (e, s) hx) uk' B hd hst hg1 hg2 z' hz')
    · rw [step_agree o ae prm hasOPK kind keysMode ed i rt pin uk tk e s hnb htgt q
        fun uk' B hq hd hst => by_contra fun hne => hD ⟨uk', B, hq, hd, hst, hne⟩]
  · exact fun q x hx hb z hz => sbad_mono o ae prm hasOPK kind keysMode ed pin uk tk i q x
      hx hb z hz
  · intro q x hx hb z hz
    obtain ⟨z', hz', rfl⟩ := mem_implX o ae prm hasOPK kind keysMode ed i rt pin uk tk q x z hz
    exact sbad_mono o ae prm hasOPK kind keysMode ed pin uk tk i q _ (hY x hx) hb z' hz'

/-- The slot-free world with the ghost of the opening `i`, its key pair drawn at the opening. -/
abbrev HN := pqCore o ae prm hasOPK kind keysMode ed (some i) false false none uk tk

/-- The slot-free world. -/
abbrev HM := pqCore o ae prm hasOPK kind keysMode ed none false false none uk tk

/-- From the slot-free world with the ghost and the key pair `p` to the slot-free world. -/
def π2 (p : PQ t)
    (x : AKE.UAKE.Env (uakeSim prm (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk)) ×
      PQState t) :
    AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t :=
  forgetX o ae prm hasOPK kind keysMode ed i uk tk
    (envMap (H₂ := HN o ae prm hasOPK kind keysMode ed i uk tk) id id x.1, x.2)

/-- From the per-slot world with the key pair `p` to the slot-free world. -/
def π1 (p : PQ t)
    (x : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)) ×
      PQState t) :
    AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t :=
  π2 o ae prm hasOPK kind keysMode ed i uk tk p
    (envMap (H₂ := H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) id id x.1, x.2)

omit [DecidableEq C] in
theorem pe_iff {α : Type} (mx : ProbComp α) (P Q : α → Prop) (h : ∀ a, P a ↔ Q a) :
    Pr{let a ← mx}[P a] = Pr{let a ← mx}[Q a] := by
  have : P = Q := funext fun a => propext (h a)
  rw [this]

theorem keyOf_envMap_id {η₁ τ₁ σ₁ : Type} {H₁ H₂ : Hooks t Msg C η₁ τ₁ (StateT σ₁ ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    Flatten.keyOf (envMap (H₂ := H₂) id id e) = Flatten.keyOf e := rfl

/-- The two stages of a hybrid world from the start, for the long-term inputs `uk` and `tk`. -/
abbrev runH (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) (uk' : AliceLT t Msg)
    (tk' : BobLT t) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    ProbComp (Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) St) :=
  run2 (flatImpl (prm := prm) H tk') (Flatten.initE uk', PQState.init t)
    (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1) ch po

/-- **The per-slot chain.** The gated events of the per-slot world of the opening `i`, its key
pair drawn first, have the probabilities of the gated events of the slot-free world. -/
theorem slot_chain (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (E : Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
      PQState t) St → Prop) :
    Pr{let p ← o.pqKeys
       let r ← runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk) uk tk
         ch po}[
        GFired kind i r.sPo.2 ∧ E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r)] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po}[
        GFired kind i r.sPo.2 ∧ E r] := by
  -- the slot-free world with the ghost, its key pair drawn at the opening
  have hF : Run2.map (forgetX o ae prm hasOPK kind keysMode ed i uk tk) <$>
      runH (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk) uk tk ch po =ᵈ
      runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po :=
    run2_dist (flatImpl (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk) tk)
      (flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) tk) (fun _ => True)
      (forgetX o ae prm hasOPK kind keysMode ed i uk tk) (fun _ _ _ _ _ => trivial)
      (fun q x _ => by rw [forget_step o ae prm hasOPK kind keysMode ed i uk tk q x])
      (fun x => (Flatten.doneE x.1, x.2)) (fun x => (Flatten.doneE x.1, x.2))
      (fun x => Flatten.keyOf x.1) (fun x => Flatten.keyOf x.1) (fun _ _ => ⟨trivial, rfl⟩)
      (fun x => by
        rcases x with ⟨⟨c, ⟨st, tr⟩, d, ts⟩, s'⟩
        cases st <;> rfl) ch po (Flatten.initE uk, PQState.init t) trivial
  have hD := defer_pin o ae prm hasOPK kind keysMode ed i false false uk tk
    (fun x => Flatten.keyOf x.1) ch po (Flatten.initE uk, PQState.init t) rfl
  rw [← (EvalDistEq.prEvent_eq hF), prEvent_map]
  unfold runH
  rw [← EvalDistEq.prEvent_eq hD]
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  -- the per-slot world to the slot-free world with the ghost and the key pair `p`
  have hU := ub_run2 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk valid shape good cipher h
    huk hlr hlr1 (fun p' hp' => by cases hp'; exact hp) hed (fun x => Flatten.keyOf x.1) ch po
    (fun r => GFired kind i r.sPo.2 ∧ E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p)
      r))
  have hX : Run2.map (Prod.map (envMap (H₂ := H1 o ae prm hasOPK kind keysMode ed i rt (some p)
      uk tk) id id) id) <$> runH (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk)
        uk tk ch po =ᵈ
      run2 (conjI (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
        (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) (Flatten.initE uk,
            PQState.init t)
        (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1) ch po :=
    run2_conjI (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk (fun x => Flatten.keyOf x.1) ch po
      (Flatten.initE uk, PQState.init t)
  have hN : Run2.map (Prod.map (envMap (H₂ := HN o ae prm hasOPK kind keysMode ed i uk tk) id id)
      id) <$> runH (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) uk
          tk ch po =ᵈ
      run2 (conjI (HN o ae prm hasOPK kind keysMode ed i uk tk)
        (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) (Flatten.initE uk,
            PQState.init t)
        (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1) ch po :=
    run2_conjI (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk (fun x => Flatten.keyOf x.1) ch po
      (Flatten.initE uk, PQState.init t)
  have e1 := pe_iff (runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk) uk
    tk ch po) (fun r => GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r))
    (fun r => (GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r)) ∧ ¬SBad kind i r.sPo.2)
    fun r => ⟨fun hq => ⟨hq, fun hb => hb.2 hq.1⟩, fun hq => hq.1⟩
  have e2 := pe_iff (run2 (implX o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
    (Flatten.initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2))
    (fun x => Flatten.keyOf x.1) ch po)
    (fun r => (GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r)) ∧ ¬SBad kind i r.sPo.2)
    (fun r => GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r))
    fun r => ⟨fun hq => hq.1, fun hq => ⟨hq, fun hb => hb.2 hq.1⟩⟩
  unfold runH at e1
  rw [e1, hU, e2]
  change Pr{let r ← run2 (conjI (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) _ _ _ ch po}[_] = _
  rw [← EvalDistEq.prEvent_eq hX, prEvent_map]
  change _ = Pr{let r ← run2 (conjI (HN o ae prm hasOPK kind keysMode ed i uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) _ _ _ ch po}[_]
  rw [← EvalDistEq.prEvent_eq hN, prEvent_map]
  refine pe_iff _ _ _ fun r => ?_
  have hr : Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p)
      (Run2.map (Prod.map (envMap (H₂ := H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
        id id) id) r) =
      Run2.map (forgetX o ae prm hasOPK kind keysMode ed i uk tk)
        (Run2.map (Prod.map (envMap (H₂ := HN o ae prm hasOPK kind keysMode ed i uk tk) id id) id)
          r) := by
    simp only [Run2.map, π1, π2, Prod.map, envMap_envMap]
    rfl
  rw [hr]
  rfl


/-- **The per-slot chain for the last-resort key**: the pin of the opening is never used, and
the gated events of the per-slot world have the probabilities of those of the slot-free world. -/
theorem slot_chain_lr (hk : kind = .lastResort) (h : ModelReqs o valid shape good cipher)
    (huk : valid uk.ik) (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (E : Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
      PQState t) St → Prop) (p : PQ t) (hp : p ∈ support o.pqKeys) :
    Pr{let r ← runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk) uk tk
        ch po}[
        GFired kind i r.sPo.2 ∧ E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r)] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po}[
        GFired kind i r.sPo.2 ∧ E r] := by
  have hlr1 : kind = .oneTime → tk.lr = none := fun h' => by rw [hk] at h'; cases h'
  have hF : Run2.map (forgetX o ae prm hasOPK kind keysMode ed i uk tk) <$>
      runH (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk) uk tk ch po =ᵈ
      runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po :=
    run2_dist (flatImpl (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk) tk)
      (flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) tk) (fun _ => True)
      (forgetX o ae prm hasOPK kind keysMode ed i uk tk) (fun _ _ _ _ _ => trivial)
      (fun q x _ => by rw [forget_step o ae prm hasOPK kind keysMode ed i uk tk q x])
      (fun x => (Flatten.doneE x.1, x.2)) (fun x => (Flatten.doneE x.1, x.2))
      (fun x => Flatten.keyOf x.1) (fun x => Flatten.keyOf x.1) (fun _ _ => ⟨trivial, rfl⟩)
      (fun x => by
        rcases x with ⟨⟨c, ⟨st, tr⟩, d, ts⟩, s'⟩
        cases st <;> rfl) ch po (Flatten.initE uk, PQState.init t) trivial
  -- the pin of the opening is never used
  have hP : conjI (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk =
      flatImpl (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk) tk := by
    rw [← conjI_self]
    funext q
    refine StateT.ext fun x => ?_
    exact conj_eqP o ae prm hasOPK kind keysMode ed i false false uk tk none (some p) none q x
      (Or.inl fun h' => by have h3 := h'.2.1; rw [hk] at h3; cases h3)
  rw [← (EvalDistEq.prEvent_eq hF), prEvent_map]
  have hU := ub_run2 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk valid shape good cipher h
    huk hlr hlr1 (fun p' hp' => by cases hp'; exact hp) hed (fun x => Flatten.keyOf x.1) ch po
    (fun r => GFired kind i r.sPo.2 ∧ E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p)
      r))
  have hX : Run2.map (Prod.map (envMap (H₂ := H1 o ae prm hasOPK kind keysMode ed i rt (some p)
      uk tk) id id) id) <$> runH (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk)
        uk tk ch po =ᵈ
      run2 (conjI (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
        (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) (Flatten.initE uk,
            PQState.init t)
        (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1) ch po :=
    run2_conjI (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk (fun x => Flatten.keyOf x.1) ch po
      (Flatten.initE uk, PQState.init t)
  have hN : Run2.map (Prod.map (envMap (H₂ := HN o ae prm hasOPK kind keysMode ed i uk tk) id id)
      id) <$> runH (prm := prm) (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) uk
          tk ch po =ᵈ
      run2 (conjI (HN o ae prm hasOPK kind keysMode ed i uk tk)
        (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) (Flatten.initE uk,
            PQState.init t)
        (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1) ch po :=
    run2_conjI (prm := prm) (HN o ae prm hasOPK kind keysMode ed i uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk (fun x => Flatten.keyOf x.1) ch po
      (Flatten.initE uk, PQState.init t)
  have e1 := pe_iff (runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk) uk
    tk ch po) (fun r => GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r))
    (fun r => (GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r)) ∧ ¬SBad kind i r.sPo.2)
    fun r => ⟨fun hq => ⟨hq, fun hb => hb.2 hq.1⟩, fun hq => hq.1⟩
  have e2 := pe_iff (run2 (implX o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
    (Flatten.initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2))
    (fun x => Flatten.keyOf x.1) ch po)
    (fun r => (GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r)) ∧ ¬SBad kind i r.sPo.2)
    (fun r => GFired kind i r.sPo.2 ∧
      E (Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p) r))
    fun r => ⟨fun hq => hq.1, fun hq => ⟨hq, fun hb => hb.2 hq.1⟩⟩
  unfold runH at e1
  rw [e1, hU, e2]
  change Pr{let r ← run2 (conjI (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
      (H2 o ae prm hasOPK kind keysMode ed i (some p) uk tk) tk) _ _ _ ch po}[_] = _
  rw [← EvalDistEq.prEvent_eq hX, prEvent_map]
  unfold runH
  rw [← hP, ← EvalDistEq.prEvent_eq hN, prEvent_map]
  refine pe_iff _ _ _ fun r => ?_
  have hr : Run2.map (π1 o ae prm hasOPK kind keysMode ed i rt uk tk p)
      (Run2.map (Prod.map (envMap (H₂ := H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
        id id) id) r) =
      Run2.map (forgetX o ae prm hasOPK kind keysMode ed i uk tk)
        (Run2.map (Prod.map (envMap (H₂ := HN o ae prm hasOPK kind keysMode ed i uk tk) id id) id)
          r) := by
    simp only [Run2.map, π1, π2, Prod.map, envMap_envMap]
    rfl
  rw [hr]
  rfl

/-- **The gate of the per-slot world**: a successful target attempt is first published by the
opening `i`, and has a recorded effective secret. -/
theorem h1_gate (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) (hi : kind = .lastResort → i = 0)
    {St : Type} (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (p : PQ t) (hp : p ∈ support o.pqKeys) (r)
    (hr : r ∈ support (runH (prm := prm) (H1 o ae prm hasOPK kind keysMode ed i rt (some p) uk tk)
      uk tk ch po)) :
    (TFired r.sPo.2 ↔ GFired kind i r.sPo.2) ∧ (TFired r.sPo.2 → r.sPo.2.tgt.isSome) ∧
      HInv o ae prm hasOPK kind keysMode ed (some i) true rt (some p) uk tk true r.sPo := by
  have hgr : (true = true → true = true) := fun _ => rfl
  obtain ⟨-, hI⟩ := run2_inv _ (HInv o ae prm hasOPK kind keysMode ed (some i) true rt
      (some p) uk tk
    true) (fun q x hx z hz => hinv_step valid shape good cipher h huk hlr hlr1 hgr
      (fun p' hp' => by cases hp'; exact hp) hed q x hx z hz) _ hinv_init _
    (fun x hx => hx.done) _ ch po r hr
  refine ⟨⟨fun hT => ⟨hT, ?_⟩, fun hG => hG.1⟩, fun hT => ?_, hI⟩
  · obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hT
    obtain ⟨rec, g, hrec, -, -, -, -, hgate, -⟩ := hI.target dA hd
    have hg := hgate rfl
    simp only [Option.getD_some] at hg
    revert hg hi
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
    · intro _ hg
      simp only [slotOf, hrec, Option.bind_some]
      exact hg
    · intro hi _
      simp [slotOf, hi rfl]
  · obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hT
    obtain ⟨rec, g, -, hg, -⟩ := hI.target dA hd
    rw [hg]; rfl

/-- A step increments the number of openings at most on an opening. -/
theorem opens_le {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)}
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk)) ×
      PQState t) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi rt'
      pin' uk tk) tk) q).run x)) :
    z.2.2.opens ≤ x.2.opens + if AKE.UAKE.IsOpenQuery q then 1 else 0 := by
  rcases flat_mem _ tk q x.1 x.2 z hz with h | ⟨hq, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩ |
    ⟨w, hq, hd, a, ha, h⟩
  · rw [h]; exact Nat.le_add_right _ _
  · rw [h, hq]
    rcases init_mem o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk x.2 a ha with
      ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact Nat.le_add_right _ _
    · rw [h2]; simp [afterOpenP]
  · rw [h]
    obtain ⟨-, -, -, -, -, h4, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk
      tk _ w x.2 a ha
    rw [h4]; exact Nat.le_add_right _ _
  · rw [h]
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk _ w x.2 a ha with
      ⟨-, h2⟩ | ⟨uk', B, y, -, -, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h2⟩
    · rw [h2]; exact Nat.le_add_right _ _
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      rw [hya, (alice_frame o ae prm hasOPK kind keysMode uk tk ed gs gi rt' pin' uk' B x.2 y hy).2]
      exact Nat.le_add_right _ _
    · rw [h2]; exact Nat.le_add_right _ _

/-- **The key-distinguishing stage** keeps Alice's record and target attempt, and only appends
published keys. -/
theorem post_state {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)} {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk)) ×
      PQState t) (hd : x.1.challengeDone = true) (z)
    (hz : z ∈ support ((simulateQ (flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed
      gs gi rt' pin' uk tk) tk) oa).run x)) :
    z.2.2.log.alice = x.2.log.alice ∧ z.2.2.dhA = x.2.dhA ∧
      ∃ m, z.2.2.published = x.2.published ++ m := by
  have := simulateQ_run_preserves_inv_of_query _
    (fun y : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk
      tk)) × PQState t => y.1.challengeDone = true ∧ y.2.log.alice = x.2.log.alice ∧
      y.2.dhA = x.2.dhA ∧ ∃ m, y.2.published = x.2.published ++ m)
    (fun q y hy z hz => by
      obtain ⟨hd', hst⟩ := flat_done _ tk q y.1 y.2 hy.1 z hz
      refine ⟨hd', ?_⟩
      obtain ⟨-, h1, h2, m, h3⟩ := hy
      rcases hst with h | ⟨-, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩
      · rw [h]; exact ⟨h1, h2, m, h3⟩
      · rw [h]
        rcases init_mem o ae prm hasOPK kind keysMode ed gs gi rt' pin' uk tk y.2 a ha with
          ⟨-, h4⟩ | ⟨r, -, h4, -⟩
        · rw [h4]; exact ⟨h1, h2, m, h3⟩
        · rw [h4]
          exact ⟨h1, h2, m ++ (r.1.map fun s => (y.2.opens, s.pq.1)).toList,
            by simp [afterOpenP, h3]⟩
      · rw [h]
        obtain ⟨-, f1, f2, -, f4, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed gs gi rt' pin'
          uk tk _ w y.2 a ha
        exact ⟨f1.trans h1, f2.trans h2, m, f4.trans h3⟩) oa x ⟨hd, rfl, rfl, [], by simp⟩ z hz
  exact this.2

/-- **The gate of a run is an opening of the challenge stage**: on a run whose challenge stage
makes at most `N₀` openings, a successful target attempt has a first publisher; it is below `N₀`
for one-time keys, and `0` for the last-resort key. -/
theorem gate_cover (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (N₀ : ℕ) (hch : ch.IsQueryBoundP AKE.UAKE.IsOpenQuery N₀) (r)
    (hr : r ∈ support (runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po))
    (hT : TFired r.sPo.2) :
    ∃ j, slotOf kind r.sPo.2 = some j ∧ (kind = .oneTime → j < N₀) ∧
      (kind = .lastResort → j = 0) := by
  obtain ⟨z, hz, k, w, hw, -, hrw⟩ := run2_mem _ _ _ _ ch po r hr
  have hgr : (false = true → false = true) := id
  have hinit : HInv o ae prm hasOPK kind keysMode ed none false false none uk tk false
      (kd := keysDist t) (Flatten.initE uk, PQState.init t) := hinv_init
  have hIz := simulateQ_run_preserves_inv_of_query _ _
    (fun q x hx z hz => hinv_step (gs := none) (gi := false) (rawTrue := false) (pin := none)
      (gr := false) valid shape good cipher h huk hlr hlr1 hgr
      (fun p (hp : (none : Option (PQ t)) = some p) => by cases hp) hed q x hx z hz) ch _ hinit z hz
  obtain ⟨hal, hdA, m, hpub⟩ := post_state o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  have hop := counter_le _ AKE.UAKE.IsOpenQuery (fun y => y.2.opens)
    (fun q x z hz => opens_le o ae prm hasOPK kind keysMode ed uk tk q x z hz) ch N₀ hch _ z hz
  rw [hrw] at hT ⊢
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  · obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hT
    rw [hdA] at hd
    obtain ⟨rec, g, hrec, -, -, -, -, -, hmem⟩ := hIz.target dA hd
    have hmem' := hmem rfl
    obtain ⟨⟨j, pk⟩, hj, hpk⟩ := List.mem_map.1 hmem'
    simp only at hpk
    subst hpk
    obtain ⟨j', hj'⟩ : ∃ j', firstPub z.2.2.published rec.pk = some j' := by
      unfold firstPub
      rcases hf : z.2.2.published.find? (fun y => decide (y.2 = rec.pk)) with _ | y
      · rw [List.find?_eq_none] at hf
        exact absurd (decide_eq_true rfl) (hf _ hj)
      · exact ⟨y.1, by simp [hf]⟩
    refine ⟨j', ?_, fun _ => ?_, fun h' => by cases h'⟩
    · simp only [slotOf, hal, hpub]
      show (Flatten.doneE z.2.1, z.2.2).2.log.alice.bind _ = _
      simp only [hrec, Option.bind_some]
      rw [firstPub_append_of_mem _ _ _ hmem']
      exact hj'
    · have hlt := (hIz.pub _ _ (firstPub_mem hj')).1
      have hop' : z.2.2.opens ≤ N₀ := by simpa [PQState.init] using hop
      exact lt_of_lt_of_le hlt hop'
  · exact ⟨0, by simp [slotOf], (fun h' => by cases h'), fun _ => rfl⟩

/-- **The gate identity**: the gated events of the slots below `N` add up to the event on a
successful target attempt, when every first publisher is below `N`. -/
theorem gate_sum (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (N₀ : ℕ) (hch : ch.IsQueryBoundP AKE.UAKE.IsOpenQuery N₀) (N : ℕ)
    (hN : ∀ j, (kind = .oneTime → j < N₀) → (kind = .lastResort → j = 0) → j < N)
    (E : Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
      PQState t) St → Prop) :
    ∑ i ∈ Finset.range N,
        Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po}[
          GFired kind i r.sPo.2 ∧ E r] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po}[
        TFired r.sPo.2 ∧ E r] := by
  refine pe_sum_disjoint _ _ N _ (fun r hr => ⟨fun ⟨hT, hE⟩ => ?_, fun ⟨i, _, hG, hE⟩ =>
    ⟨hG.1, hE⟩⟩) fun r i j hi hj => ?_
  · obtain ⟨j, hj, h1, h2⟩ := gate_cover o ae prm hasOPK kind keysMode ed uk tk valid shape good
      cipher h huk hlr hlr1 hed ch po N₀ hch r hr hT
    exact ⟨j, hN j h1 h2, ⟨hT, hj⟩, hE⟩
  · have := hi.1.2.symm.trans hj.1.2
    exact Option.some.inj this
end Fb

end UB

end

end PQ.Slot

end Protocols.Models.PQXDHGen.UAKE
