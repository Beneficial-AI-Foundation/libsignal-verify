/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Hybrids

/-!
# The two projections of the hybrid worlds

The per-slot hybrid worlds of the two variants project, step by step, to the post-quantum
reductions run under their games.

`comp_map_step` is the generic step: a world over `StateT σ ProbComp`, mapped by maps of the party
states and a map `ρ` of `σ` to the reduction state and the game state, has the distribution of the
reduction under the game, when every party step does.

**The CCA projection** (`projCCA`). The per-slot world of the CCA variant with the game's key pair
`(pkG, skG)` at the chosen opening maps to `ccaHooks` under the `GenINDCCA` game, with the
reduction's placeholder `d` in place of the private half of every selected key pair (`scrubSel`).
Alice's stored encapsulation and the challenge secret carry the effective secret; the tags keep
their key material.

**The PRF projection** (`projPRF`). The per-slot world of the PRF variant with the slot pair and the
encoding `e` of the game's key maps to `prfHooks` under the `GenPRF` game. Alice's record carries
the
secret of her draw; the tags keep their Diffie-Hellman part; the reduction's list `hits` is the
part of `keyed` under the slot key.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Observe

open EnvMap OpSteps Flatten DH.Coupling PQ.Hybrids

noncomputable section

section Comp

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
  [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] {prm : UParams t}
  {ιS : Type}
  {S : OracleSpec.{0, 0} ιS} {R G σ η₁ τ₁ η₂ τ₂ : Type}

theorem evalDistEq_of_eq {α : Type} {a b : ProbComp α} (h : a = b) : a =ᵈ b := h ▸ EvalDistEq.rfl

/-- **One step of a world mapped to a reduction under its game**, from the party steps. -/
theorem comp_map_step (Jg : QueryImpl S (StateT G ProbComp))
    (H₁ : Hooks t Msg C η₁ τ₁ (StateT σ ProbComp))
    (H₂ : Hooks t Msg C η₂ τ₂ (StateT R (OracleComp (unifSpec + S))))
    (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)
    (ρ : σ → R × G) (tk₁ tk₂ : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁)) (s : σ)
    (hU : ∀ w, e.challengeDone = false →
      (simulateQ (AEAD.withUnif Jg) (((initiator prm H₂).step (fA e.challenge.state) w).run
        (ρ s).1)).run (ρ s).2 =ᵈ
        (fun z => ((mapR fA z.1, (ρ z.2).1), (ρ z.2).2)) <$>
          ((initiator prm H₁).step e.challenge.state w).run s)
    (hT : ∀ (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C),
      e.tSessions[sid]? = some ts →
      ts.key = none →
      (simulateQ (AEAD.withUnif Jg) (((recipient prm H₂).step (fB ts.state) w).run
        (ρ s).1)).run (ρ s).2 =ᵈ
        (fun z => ((mapR fB z.1, (ρ z.2).1), (ρ z.2).2)) <$>
          ((recipient prm H₁).step ts.state w).run s)
    (hI : (simulateQ (AEAD.withUnif Jg) (((recipient prm H₂).init tk₂).run (ρ s).1)).run
        (ρ s).2 =ᵈ
        (fun z => ((mapI fB z.1, (ρ z.2).1), (ρ z.2).2)) <$> ((recipient prm H₁).init tk₁).run s)
    (hout : ∀ st, bobOut (fB st) = bobOut st) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) :
    Prod.map id (fun x : AKE.UAKE.Env (uakeSim prm H₁) × σ =>
        (((envMap (H₂ := H₂) fA fB x.1, (ρ x.2).1), (ρ x.2).2) :
          (AKE.UAKE.Env (uakeSim prm H₂) × R) × G)) <$>
        ((flatImpl (prm := prm) H₁ tk₁) q).run (e, s) =ᵈ
      ((compI (prm := prm) Jg H₂ tk₂) q).run ((envMap fA fB e, (ρ s).1), (ρ s).2) := by
  rcases q with u | op
  · rw [flatImpl_inl_run, compI_inl_run, Functor.map_map]
    rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [flatImpl_inr_run, compI_inr_run, opImpl_openT_run, opImpl_openT_run]
    refine SigBad.joint_step _ _ _ _ _ _ _ _ _ _ hI fun z _ => ?_
    have h := openNext_envMap (H₂ := H₂) fA fB e z.1
    refine ⟨congrArg Prod.fst h, ?_⟩
    have h2 := congrArg Prod.snd h
    simp only [Prod.map, id] at h2
    simp only [h2]
    try rfl
  · rw [flatImpl_inr_run, compI_inr_run, opImpl_stepT_run, opImpl_stepT_run,
      envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp
      exact EvalDistEq.rfl
    rcases hk : ts.key with _ | k
    · have hk' : (tsMap (H₂ := H₂) fB ts).key = none := hk
      simp only [Option.map_some, hk', hk]
      refine SigBad.joint_step _ _ _ _ _ _ _ _ _ _ (hT sid ts w h hk) fun z _ => ?_
      have h1 := tNext_envMap (H₂ := H₂) fA fB hout e sid ts w z.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [h2]
      try rfl
    · have hk' : (tsMap (H₂ := H₂) fB ts).key = some k := hk
      simp only [Option.map_some, hk', hk]
      simp
      exact EvalDistEq.rfl
  · rw [flatImpl_inr_run, compI_inr_run, opImpl_revealT_run, opImpl_revealT_run,
      ← revealNext_envMap fA fB]
    simp
    exact EvalDistEq.rfl
  · rw [flatImpl_inr_run, compI_inr_run, opImpl_stepChallenge_run, opImpl_stepChallenge_run,
      envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine SigBad.joint_step _ _ _ _ _ _ _ _ _ _ (by
        erw [envMap_challenge_state]; exact hU w hd) fun z _ => ?_
      have h1 := chalNext_envMap (H₂ := H₂) fA fB e w z.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [h2]
      try rfl
    · simp only [↓reduceIte]
      exact EvalDistEq.rfl


/-- A map of Alice's states that may change her stored encapsulation and her tag. -/
def mapAE (fe : τ₁ → Ans t (t.Bytes × t.CT) → Ans t (t.Bytes × t.CT)) (fτ : τ₁ → τ₂) :
    AliceState t Msg τ₁ → AliceState t Msg τ₂
  | .start uk => .start uk
  | .sent uk av enc g => .sent uk av (fe g enc) (fτ g)
  | .done uk av enc g => .done uk av (fe g enc) (fτ g)

/-- A map of Bob's states that may change his long-term input, his session, his handle, his view
and his tag, keeping the keys and the associated data of the view. -/
def mapBE (ftk : BobLT t → BobLT t) (fs : η₁ → BobSession t → BobSession t) (fh : η₁ → η₂)
    (fv : η₁ → BView t → BView t) (fτ : τ₁ → τ₂) : BobState t η₁ τ₁ → BobState t η₂ τ₂
  | .dead => .dead
  | .awaiting tk s h => .awaiting (ftk tk) (fs h s) (fh h)
  | .done tk s h bv g => .done (ftk tk) (fs h s) (fh h) (fv h bv) (fτ g)

variable (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)

/-- **Alice's party step mapped to a reduction**, from her hook on a bundle. -/
theorem alice_step_comp (Jg : QueryImpl S (StateT G ProbComp))
    (H₁ : Hooks t Msg C η₁ τ₁ (StateT σ ProbComp))
    (H₂ : Hooks t Msg C η₂ τ₂ (StateT R (OracleComp (unifSpec + S))))
    (hE₁ : ∀ g k ad m, H₁.aliceEnc g k ad m = liftM (ae.encrypt k.chain ad m))
    (hD₁ : ∀ g k ad c, H₁.aliceDec g k ad c = pure (ae.decrypt k.pqr ad c))
    (hE₂ : ∀ g k ad m, H₂.aliceEnc g k ad m = liftM (ae.encrypt k.chain ad m))
    (hD₂ : ∀ g k ad c, H₂.aliceDec g k ad c = pure (ae.decrypt k.pqr ad c))
    (fe : τ₁ → Ans t (t.Bytes × t.CT) → Ans t (t.Bytes × t.CT)) (fτ : τ₁ → τ₂)
    (ρ : σ → R × G) (st : AliceState t Msg τ₁) (w : UMsg t C) (s : σ)
    (hA : ∀ uk' B, st = .start uk' →
      (simulateQ (AEAD.withUnif Jg) ((H₂.alice uk' B).run (ρ s).1)).run (ρ s).2 =ᵈ
        (fun z => ((z.1.map fun x => (x.1, fe x.2.2 x.2.1, fτ x.2.2), (ρ z.2).1), (ρ z.2).2)) <$>
          (H₁.alice uk' B).run s) :
    (simulateQ (AEAD.withUnif Jg) (((initiator prm H₂).step (mapAE fe fτ st) w).run
      (ρ s).1)).run (ρ s).2 =ᵈ
      (fun z => ((mapR (mapAE fe fτ) z.1, (ρ z.2).1), (ρ z.2).2)) <$>
        ((initiator prm H₁).step st w).run s := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, mapAE, mapR] <;> exact EvalDistEq.rfl)
  · simp only [initiator, mapAE, StateT.run_bind, simulateQ_bind]
    refine EvalDistEq.trans (EvalDistEq.bind (hA uk' B rfl) fun _ => EvalDistEq.rfl) ?_
    rw [bind_map_left, map_bind]
    refine EvalDistEq.bind_congr_of_support _ fun z _ => ?_
    rcases z with ⟨_ | ⟨av, enc, g⟩, s'⟩
    · simp [mapR] <;> exact EvalDistEq.rfl
    · simp only [Option.map_some, hE₁, hE₂, StateT.run_bind, simulateQ_bind,
        Hybrids.liftM_run_st, Lift.liftM_run_eq_liftComp, Lift.run_withUnif_liftComp]
      simp [mapR, mapAE, bind_map_left, map_bind] <;> exact EvalDistEq.rfl
  · simp only [initiator, mapAE, hD₁, hD₂]
    rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp [mapR] <;> exact EvalDistEq.rfl
    · by_cases hm : m = uk'.msg <;> simp [hm, mapR, mapAE] <;> exact EvalDistEq.rfl


/-- **Bob's party step mapped to a reduction**, from his step hook. -/
theorem bob_step_comp (Jg : QueryImpl S (StateT G ProbComp))
    (H₁ : Hooks t Msg C η₁ τ₁ (StateT σ ProbComp))
    (H₂ : Hooks t Msg C η₂ τ₂ (StateT R (OracleComp (unifSpec + S))))
    (hD₁ : ∀ g k ad c, H₁.bobDec g k ad c = pure (ae.decrypt k.chain ad c))
    (hE₁ : ∀ g k ad m, H₁.bobEnc g k ad m = liftM (ae.encrypt k.pqr ad m))
    (hD₂ : ∀ g k ad c, H₂.bobDec g k ad c = pure (ae.decrypt k.chain ad c))
    (hE₂ : ∀ g k ad m, H₂.bobEnc g k ad m = liftM (ae.encrypt k.pqr ad m))
    (ftk : BobLT t → BobLT t) (fs : η₁ → BobSession t → BobSession t) (fh : η₁ → η₂)
    (fv : η₁ → BView t → BView t) (fτ : τ₁ → τ₂)
    (hfv : ∀ h bv, (fv h bv).keys = bv.keys ∧ bobAD (fv h bv) = bobAD bv)
    (ρ : σ → R × G) (st : BobState t η₁ τ₁) (w : UMsg t C) (s : σ)
    (hK : ∀ tk sess h wi, st = .awaiting tk sess h →
      (simulateQ (AEAD.withUnif Jg) ((H₂.bobKeys (ftk tk) (fs h sess) (fh h) wi).run
        (ρ s).1)).run (ρ s).2 =ᵈ
        (fun z => ((z.1.map fun x => (fv h x.1, fτ x.2), (ρ z.2).1), (ρ z.2).2)) <$>
          (H₁.bobKeys tk sess h wi).run s) :
    (simulateQ (AEAD.withUnif Jg) (((recipient prm H₂).step (mapBE ftk fs fh fv fτ st) w).run
      (ρ s).1)).run (ρ s).2 =ᵈ
      (fun z => ((mapR (mapBE ftk fs fh fv fτ) z.1, (ρ z.2).1), (ρ z.2).2)) <$>
        ((recipient prm H₁).step st w).run s := by
  rcases st with _ | ⟨tk, sess, h⟩ | ⟨tk, sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, mapBE, mapR] <;> exact EvalDistEq.rfl)
  simp only [recipient, mapBE, StateT.run_bind, simulateQ_bind]
  refine EvalDistEq.trans (EvalDistEq.bind (hK tk sess h wi rfl) fun _ => EvalDistEq.rfl) ?_
  rw [bind_map_left, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z _ => ?_
  rcases z with ⟨_ | ⟨bv, g⟩, s'⟩
  · simp [mapR] <;> exact EvalDistEq.rfl
  · obtain ⟨hk, had⟩ := hfv h bv
    simp only [Option.map_some, hD₁, hD₂, hk, had, StateT.run_bind, simulateQ_bind,
      StateT.run_pure, simulateQ_pure, pure_bind]
    rcases ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
    · simp [mapR] <;> exact EvalDistEq.rfl
    · simp only [hE₁, hE₂, StateT.run_bind, simulateQ_bind, Hybrids.liftM_run_st,
        Lift.liftM_run_eq_liftComp, Lift.run_withUnif_liftComp, hk, had]
      simp [mapR, mapBE, bind_map_left, map_bind] <;> exact EvalDistEq.rfl

end Comp

section CCADefs

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]

/-- The oracles of `GenINDCCA` other than the uniform oracle. -/
abbrev CCAGame (t : Types) :=
  QueryImpl ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))
    (StateT (GCCAState t) ProbComp)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem liftM_cca_run {α : Type} (Jg : CCAGame t) (x : ProbComp α) (r : RedState t)
    (g : GCCAState t) :
    (simulateQ (AEAD.withUnif Jg)
      ((liftM x : StateT (RedState t) (OracleComp (GCCASpec t)) α).run r)).run g =
      (fun a => ((a, r), g)) <$> x := by
  rw [Lift.liftM_run_eq_liftComp, Lift.run_withUnif_liftComp, Functor.map_map]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem ccaDecQ_run (Jg : CCAGame t) (ct : t.CT) (r : RedState t) (g : GCCAState t) :
    (simulateQ (AEAD.withUnif Jg) ((ccaDecQ ct).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> (Jg (Sum.inl ct)).run g := by
  simp only [ccaDecQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, StateT.run_bind]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem ccaChalQ_run (Jg : CCAGame t) (r : RedState t) (g : GCCAState t) :
    (simulateQ (AEAD.withUnif Jg) ((ccaChalQ (t := t)).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> (Jg (Sum.inr ())).run g := by
  simp only [ccaChalQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, StateT.run_bind]

/-- Alice's stored encapsulation in the image of the CCA projection: on the target path it
carries the effective secret, the last component of her key material. -/
def encC (g : Tag t) (enc : Ans t (t.Bytes × t.CT)) : Ans t (t.Bytes × t.CT) :=
  if g.2.2 then enc.map fun x => (g.1.2.2.2.2, x.2) else enc

/-- The map of Alice's states of the CCA projection. -/
def aC : AliceState t Msg (Tag t) → AliceState t Msg (KM t)
  | .start uk => .start uk
  | .sent uk av enc g => .sent uk av (encC g enc) g.1
  | .done uk av enc g => .done uk av (encC g enc) g.1

/-- The map of Bob's states of the CCA projection: the key material, and the placeholder `d` in
the selected private halves. -/
def bC (d : t.SK) (st : BobState t Bool (Tag t)) : BobState t Bool (KM t) :=
  scrubSel d (mapB id Prod.fst st)

theorem bobOut_bC (d : t.SK) (st : BobState t Bool (Tag t)) : bobOut (bC d st) = bobOut st := by
  rcases st with _ | ⟨tk, s, h⟩ | ⟨tk, s, h, bv, g⟩ <;> [rfl; rfl; cases h] <;> rfl

/-- The reduction state and the game state of the CCA projection, for the slot `i` and the
game's public key `pkG`. -/
def redC (kind : PrekeyKind) (pkG : t.PK) (i : ℕ) (s : PQState t) : RedState t × GCCAState t :=
  (⟨⟨s.log.alice, []⟩, s.opens, s.published.map Prod.snd, none, none,
      if s.dhA.isSome then s.tgt.map TgtSec.eff else none, none, [], [], [],
      decide (kind = .lastResort) || decide (firstPub s.published pkG = some i)⟩,
    ⟨if s.dhA.isSome then s.log.alice.map AliceRec.ct else none, s.dhA.isSome⟩)

end CCADefs

section CCAStep

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (real : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
  (pkG : t.PK) (skG : t.SK) (d : t.SK) (i : ℕ) (uk : AliceLT t Msg) (tk : BobLT t)

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
theorem firstPub_append (l : List (ℕ × t.PK)) (x : ℕ × t.PK) (pk : t.PK) :
    firstPub (l ++ [x]) pk = (firstPub l pk).or (if x.2 = pk then some x.1 else none) := by
  unfold firstPub
  rw [List.find?_append]
  rcases hl : l.find? (fun y => decide (y.2 = pk)) with _ | y
  · by_cases h : x.2 = pk <;> simp [h, hl]
  · simp [hl]

/-- The slot flag of the CCA reduction after an opening is the flag computed from the new
openings. -/
theorem slotPub_after (s : PQState t) (hlt : ∀ x ∈ s.published, x.1 < s.opens)
    (pk? : Option t.PK) :
    (decide (kind = .lastResort) || decide (firstPub s.published pkG = some i) ||
        (pk?.map fun pk => decide (s.opens = i) && decide (pk = pkG) &&
          decide (pkG ∉ s.published.map Prod.snd)).getD false) =
      (decide (kind = .lastResort) || decide (firstPub (s.published ++
        (pk?.map fun pk => (s.opens, pk)).toList) pkG = some i)) := by
  rcases pk? with _ | pk
  · simp
  · simp only [Option.map_some, Option.getD_some, Option.toList_some]
    simp only [firstPub_append]
    rcases hf : firstPub s.published pkG with _ | j
    · have hn : pkG ∉ s.published.map Prod.snd := by
        intro hm
        simp only [List.mem_map] at hm
        obtain ⟨x, hx, rfl⟩ := hm
        unfold firstPub at hf
        simp only [Option.map_eq_none_iff, List.find?_eq_none] at hf
        exact hf x hx (by simp)
      by_cases hp : pk = pkG
      · subst hp
        by_cases hc : s.opens = i <;> simp [hc, hn]
      · simp [hp]
    · have hm : (j, pkG) ∈ s.published := firstPub_mem hf
      have hn : pkG ∈ s.published.map Prod.snd := List.mem_map.2 ⟨_, hm, rfl⟩
      simp [hn]

/-- The slot flag after the chosen opening publishes the slot key. -/
theorem slot_fresh (s : PQState t) (hlt : ∀ x ∈ s.published, x.1 < s.opens) :
    (decide (firstPub s.published pkG = some s.opens) ||
        !decide (pkG ∈ List.map Prod.snd s.published)) =
      decide (firstPub (s.published ++ [(s.opens, pkG)]) pkG = some s.opens) := by
  rw [firstPub_append]
  rcases hf : firstPub s.published pkG with _ | j
  · have hn : pkG ∉ s.published.map Prod.snd := by
      intro hm
      simp only [List.mem_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      unfold firstPub at hf
      simp only [Option.map_eq_none_iff, List.find?_eq_none] at hf
      exact hf x hx (by simp)
    simp [hn]
  · have hm : (j, pkG) ∈ s.published := firstPub_mem hf
    have hj : j ≠ s.opens := Nat.ne_of_lt (hlt _ hm)
    have hn : pkG ∈ s.published.map Prod.snd := List.mem_map.2 ⟨_, hm, rfl⟩
    simp [hn, hj]

/-- The slot flag after an opening other than the chosen one. -/
theorem slot_other (s : PQState t) (hlt : ∀ x ∈ s.published, x.1 < s.opens) (pk : t.PK)
    (hc : s.opens ≠ i) :
    decide (firstPub s.published pkG = some i) =
      decide (firstPub (s.published ++ [(s.opens, pk)]) pkG = some i) := by
  rw [firstPub_append]
  rcases hf : firstPub s.published pkG with _ | j
  · by_cases hp : pk = pkG <;> simp [hp, hc]
  · rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem bobPrefix_scrubLr (tk' : BobLT t) (sess : BobSession t) (w : Wire t) :
    bobPrefix o prm (scrubLr d tk') sess w = bobPrefix o prm tk' sess w := rfl

/-- Bob's parameters with the private half of his Kyber pair replaced by `d`. -/
def scrubPK (p : BParams t) : BParams t := { p with kyber := (p.kyber.1, d) }

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem bobPrefix_scrubSk (tk' : BobLT t) (sess : BobSession t) (w : Wire t) :
    bobPrefix o prm tk' (scrubSk d sess) w =
      Option.map (scrubPK d) <$> bobPrefix o prm tk' sess w := by
  unfold bobPrefix
  simp only [storesOf, scrubSk]
  rcases (o.reuse w o.fresh).1 with e | _ | _
  · rfl
  · cases o.preKyber w.version
    · change _ = Option.map (scrubPK d) <$> (pure false >>= _)
      change (pure false >>= _) = _
      simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Option.map_some]
      by_cases hi : w.signedId = prm.idEC tk'.spk.1 <;> simp only [hi, ↓reduceIte] <;> try rfl
      rcases hp : w.payload with _ | ⟨kid, ct⟩
      · rfl
      · simp only [orError, Option.map_some]
        by_cases hk : kid = prm.idPQ sess.pq.1
        · subst hk
          simp only [bind, Except.bind, ↓reduceIte]
          split <;> try rfl
        · simp only [bind, Except.bind, hk, ↓reduceIte]
    · rfl
  · rfl

/-- The per-slot world of the CCA variant. -/
abbrev hybC := pqCore o ae prm hasOPK kind false ed (some i) true true (some (pkG, skG)) uk tk

/-- The CCA reduction with the slot `i`, the game's public key and the placeholder `d`. -/
abbrev ccaR := ccaHooks o ae prm msg hasOPK kind pkG d i uk (scrubLr d tk)

/-- The `GenINDCCA` game with the key pair `(pkG, skG)` in the world `real`. -/
abbrev gC := gccaImpl o enc pkG skG real

theorem bundleOf_scrub (σ : t.Sig) (sess : BobSession t) (h : Bool) :
    bundleOf prm (scrubLr d tk) σ (if h then scrubSk d sess else sess) = bundleOf prm tk σ
        sess := by
  cases h <;> rfl

/-- **The opening step of the CCA projection.** -/
theorem cca_init (s : PQState t) (hlt : ∀ x ∈ s.published, x.1 < s.opens)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkG, skG), σ)) :
    (simulateQ (AEAD.withUnif (gC o enc real pkG skG))
      (((recipient prm (ccaR o ae prm msg hasOPK kind pkG d i uk tk)).init (scrubLr d tk)).run
        (redC kind pkG i s).1)).run (redC kind pkG i s).2 =
      (fun z => ((mapI (bC d) z.1, (redC kind pkG i z.2).1), (redC kind pkG i z.2).2)) <$>
        ((recipient prm (hybC o ae prm hasOPK kind ed pkG skG i uk tk)).init tk).run s := by
  have hσ : (scrubLr d tk).spkSig = tk.spkSig := rfl
  simp only [recipient, hσ]
  rcases tk.spkSig with e | σ
  · simp [mapI, bC, mapB, scrubSel]
  have hop : (redC kind pkG i s).1.opens = s.opens := rfl
  simp only [ccaHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    liftM_cca_run, Hybrids.liftM_run_st, bind_map_left, map_bind, StateT.run_modify,
        StateT.run_pure,
    simulateQ_pure, simulateQ_map, StateT.run_map, hop, bind_assoc]
  cases kind
  · by_cases hc : s.opens = i
    · subst hc
      simp only [↓reduceIte, openAt, bind_map_left, map_bind, bind_assoc, Hybrids.liftM_run_st,
        simulateQ_bind, StateT.run_bind, liftM_cca_run, pure_bind]
      cases hasOPK
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_map_left, map_bind,
          bind_assoc]
        refine bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel]
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel,
            scrubSk, bundleOf_scrub]
          exact ⟨rfl, slot_fresh pkG s hlt⟩
      · simp only [↓reduceIte, pure_bind, bind_map_left, map_bind, bind_assoc]
        refine bind_congr (m := ProbComp) fun opk => bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel]
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel,
            scrubSk, bundleOf_scrub]
          exact ⟨rfl, slot_fresh pkG s hlt⟩
    · have hc' : some i ≠ some s.opens := fun h => hc (Option.some_inj.1 h).symm
      have hc'' : ¬ s.opens = i := hc
      simp only [hc'', ↓reduceIte, openAt, hc', bind_map_left, map_bind, bind_assoc,
        Hybrids.liftM_run_st, simulateQ_bind, StateT.run_bind, liftM_cca_run, pure_bind, openDraw]
      cases hasOPK
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_map_left, map_bind,
          bind_assoc]
        refine bind_congr (m := ProbComp) fun pq => bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel]
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel,
            bundleOf_scrub, hc'', hc']
          exact ⟨rfl, decide_eq_decide.1 (slot_other pkG i s hlt pq.1 hc'')⟩
      · simp only [↓reduceIte, pure_bind, bind_map_left, map_bind, bind_assoc]
        refine bind_congr (m := ProbComp) fun opk => bind_congr (m := ProbComp) fun pq =>
          bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel]
        · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel,
            bundleOf_scrub, hc'', hc']
          exact ⟨rfl, decide_eq_decide.1 (slot_other pkG i s hlt pq.1 hc'')⟩
  · obtain ⟨σl, hl⟩ := hlr rfl
    have hl' : (scrubLr d tk).lr = some ((pkG, d), σl) := by simp [scrubLr, hl]
    simp only [openAt, hl, hl', bind_map_left, map_bind, bind_assoc, Hybrids.liftM_run_st,
      simulateQ_bind, StateT.run_bind, liftM_cca_run, pure_bind, openDraw]
    rcases σl with e' | σl
    · cases hasOPK <;>
        simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel]
    · cases hasOPK
      · simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel,
          scrubSk, bundleOf_scrub]
        rfl
      · simp only [↓reduceIte, bind_map_left, map_bind, map_pure, bind_assoc, pure_bind]
        refine bind_congr (m := ProbComp) fun opk => ?_
        simp [StateT.run_modify, mapI, redC, RedState.afterOpen, afterOpenP, bC, mapB, scrubSel,
          scrubSk]
        rfl

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
theorem loggedOps_log (a : Option (AliceRec t)) (pre pre' : List (KM t)) (pk : t.PK) :
    loggedOps o true ⟨a, pre⟩ pk = loggedOps o true ⟨a, pre'⟩ pk := rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem bobCore_scrubPK (D : Ans t t.Bytes) (p : BParams t) :
    bobCore { o with decaps := fun _ _ => D } (scrubPK d p) =
      bobCore { o with decaps := fun _ _ => D } p := rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem bobDH_scrubPK (p : BParams t) : bobDH o (scrubPK d p) = bobDH o p := rfl

/-- The image of a session's view under the CCA projection. -/
def scrubV (h : Bool) (bv : BView t) : BView t := if h then scrubViewSk d bv else bv

/-- **Bob's step hook of the CCA projection.** -/
theorem cca_bobKeys (s : PQState t) (sess : BobSession t) (h : Bool) (wi : Wire t)
    (hsess : h = true → sess.pq = (pkG, skG))
    (htgt : ∀ dA, s.dhA = some dA → ∃ rec g, s.log.alice = some rec ∧ s.tgt = some g ∧
      rec.ss = g.eff ∧ rec.pk = pkG) :
    (simulateQ (AEAD.withUnif (gC o enc real pkG skG))
      (((ccaR o ae prm msg hasOPK kind pkG d i uk tk).bobKeys (scrubLr d tk)
        (if h then scrubSk d sess else sess) h wi).run (redC kind pkG i s).1)).run
        (redC kind pkG i s).2 =
      (fun z => ((z.1.map fun x => (scrubV d h x.1, x.2.1), (redC kind pkG i z.2).1),
          (redC kind pkG i z.2).2)) <$>
        ((hybC o ae prm hasOPK kind ed pkG skG i uk tk).bobKeys tk sess h wi).run s := by
  have hpre : bobPrefix o prm (scrubLr d tk) (if h then scrubSk d sess else sess) wi =
      if h then Option.map (scrubPK d) <$> bobPrefix o prm tk sess wi
      else bobPrefix o prm tk sess wi := by
    cases h <;> simp [bobPrefix_scrubLr, bobPrefix_scrubSk]
  simp only [ccaHooks, pqCore, hpre]
  rcases hp : bobPrefix o prm tk sess wi with e | _ | p
  · cases h <;> simp [hp] <;> rfl
  · cases h <;> simp [hp] <;> rfl
  have hk := Erasure.bobPrefix_kyber o prm tk sess wi p hp
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, StateT.run_bind,
      StateT.run_get, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_pure]
    have hl : loggedOps o true (redC kind pkG i s).1.log sess.pq.1 =
        loggedOps o true s.log sess.pq.1 := rfl
    rw [hl]
    rcases htg : tagOf s p with _ | rec
    · simp only [offPath, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rcases hss : (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct with e' | v
      · simp only [hss, StateT.run_bind, StateT.run_pure, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .error e' } p with _ | ⟨keys, km⟩
        · simp [hb]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, scrubV, redC]
          · simp [hb, ha, scrubV]
      · simp only [hss, StateT.run_bind, StateT.run_modify, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
        · simp [hb, redC]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, scrubV, redC]
          · simp [hb, ha, scrubV, redC]
    · simp only [tagPath]
      rw [loggedOps_tag o sess htg hk, bobCore_const_ok]
      rcases hbd : bobDH o p with _ | dB
      · simp
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, kdf, Bool.false_eq_true,
          ↓reduceIte, StateT.run_pure]
        rcases hdv : o.derive dB.1 dB.2.1 dB.2.2.1 dB.2.2.2 rec.ss with _ | ks
        · simp [hdv, redC]
        · simp [hdv, scrubV, redC]
  · have hpq := hsess rfl
    have hmap : (Option.map (scrubPK d) <$> (Except.ok (some p) : Ans t (Option (BParams t)))) =
        Except.ok (some (scrubPK d p)) := rfl
    simp only [↓reduceIte, hmap, Bool.true_and, StateT.run_bind, StateT.run_get, pure_bind,
      simulateQ_bind, simulateQ_pure, StateT.run_pure]
    rw [ccaDecQ_run]
    simp only [gC, gccaImpl, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_pure, map_pure, bind_map_left]
    have hct : (scrubPK d p).ct = p.ct := rfl
    have hsk : (scrubPK d p).kyber.2 = d := rfl
    rw [hct]
    rcases htg : tagOf s p with _ | rec
    · -- off the target path: the game answers the decapsulation
      have hnot : (redC kind pkG i s).2.chal ≠ some p.ct := by
        simp only [redC]
        rcases hd : s.dhA with _ | dA
        · simp
        · obtain ⟨rec, g, ha, -, -, hpk⟩ := htgt dA hd
          simp only [Option.isSome_some, ↓reduceIte, ha, Option.map_some, ne_eq,
            Option.some.injEq]
          intro hc
          have : tagOf s p = some rec := by
            simp only [tagOf, hd, ha, hk, hpq, hpk, hc, and_self, ↓reduceIte]
          rw [htg] at this; cases this
      simp only [hnot, ↓reduceIte, bobCore_scrubPK, simulateQ_pure, StateT.run_pure, offPath]
      have hd' : o.decaps p.kyber.2 p.ct = o.decaps skG p.ct := by rw [hk, hpq]
      rw [hd']
      rcases hss : o.decaps skG p.ct with e' | v
      · simp only [StateT.run_bind, StateT.run_pure, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .error e' } p with _ | ⟨keys, km⟩
        · simp [hb]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, scrubV, redC]; rfl
          · simp [hb, ha, scrubV]; rfl
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
        · simp [hb, redC]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, scrubV, redC]; rfl
          · simp [hb, ha, scrubV, redC]; rfl
    · -- on the target path: the game refuses, and the challenge secret is Alice's
      obtain ⟨hdA, ha, hpk, hct'⟩ := tagOf_some htg
      obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hdA
      obtain ⟨rec', g, ha', htg', hss, -⟩ := htgt dA hd
      rw [ha] at ha'; cases ha'
      have hyes : (redC kind pkG i s).2.chal = some p.ct := by
        simp [redC, hd, ha, hct']
      have hcs : (redC kind pkG i s).1.chalSS = some rec.ss := by
        simp [redC, hd, htg', hss]
      simp only [hyes, ↓reduceIte, hcs, bobCore_scrubPK, simulateQ_pure, StateT.run_pure,
        tagPath]
      rw [bobCore_const_ok]
      rcases hbd : bobDH o p with _ | dB
      · simp
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, kdf, Bool.false_eq_true,
          ↓reduceIte, StateT.run_pure]
        rcases hdv : o.derive dB.1 dB.2.1 dB.2.2.1 dB.2.2.2 rec.ss with _ | ks
        · simp [hdv, redC]
        · simp [hdv, scrubV, redC]; rfl

/-- The guard of the CCA reduction's target path is the hybrid's guard `gateAt`. -/
theorem cca_guard (s : PQState t) (uk' : AliceLT t Msg) (B : Bundle t)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkG, skG), σ))
    (hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkG) :
    (aliceEligible o prm uk' B && decide (B.kyber = pkG) && (redC kind pkG i s).1.slotPub) =
      (aliceEligible o prm uk' B && gateAt kind tk i s B) := by
  simp only [redC]
  cases kind
  · simp only [gateAt, reduceCtorEq, decide_false, Bool.false_or]
    by_cases hB : B.kyber = pkG
    · subst hB; simp
    · have : firstPub s.published B.kyber ≠ some i := fun hf =>
        hB (hpin rfl _ _ (firstPub_mem hf) rfl)
      simp [hB, this]
  · obtain ⟨σ, hl⟩ := hlr rfl
    simp only [gateAt, kyberPublished, hl, Option.any_some, decide_true, Bool.true_or,
      Bool.and_true]
    by_cases hB : B.kyber = pkG
    · subst hB; simp
    · have hB' : ¬ pkG = B.kyber := fun h => hB h.symm
      simp [hB, hB']


/-- The image of Alice's hook result under the CCA projection. -/
def resC (r : Option (AView t × Ans t (t.Bytes × t.CT) × Tag t)) :
    Option (AView t × Ans t (t.Bytes × t.CT) × KM t) :=
  r.map fun x => (x.1, encC x.2.2 x.2.1, x.2.2.1)

/-- **Alice's hook of the CCA projection, on her fallback path.** -/
theorem cca_alice_fb (s : PQState t) (uk' : AliceLT t Msg) (B : Bundle t)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkG, skG), σ))
    (hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkG)
    (hdA : s.dhA = none) (hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) = false) :
    (simulateQ (AEAD.withUnif (gC o enc real pkG skG))
      (((ccaR o ae prm msg hasOPK kind pkG d i uk tk).alice uk' B).run
        (redC kind pkG i s).1)).run (redC kind pkG i s).2 =
      (fun z => ((resC z.1, (redC kind pkG i z.2).1), (redC kind pkG i z.2).2)) <$>
        ((hybC o ae prm hasOPK kind ed pkG skG i uk tk).alice uk' B).run s := by
  have hg' := cca_guard o prm kind pkG skG i tk s uk' B hlr hpin
  rw [hg] at hg'
  simp only [ccaHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    Option.getD_some, ↓reduceIte]
  rw [if_neg (by rw [hg']; exact Bool.false_ne_true), if_neg (by rw [hg]; exact Bool.false_ne_true)]
  simp only [fbPath, StateT.run_bind, simulateQ_bind, liftM_cca_run, Hybrids.liftM_run_st,
    bind_map_left, map_bind]
  refine bind_congr (m := ProbComp) fun z => ?_
  rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
  · simp [resC]
  · simp [StateT.run_modify, resC, encC, redC, hdA]


omit [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
theorem eq_ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x <;> simp at h ⊢; exact h

omit [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
/-- On the target path, Alice's step with the effective secret `k` is her step with the constant
derivation of `k`, and her core gives the key material of `k`. -/
theorem tp_ccaStep (uk' : AliceLT t Msg) (B : Bundle t) (a : EC t) (ss k : t.Bytes) (ct : t.CT)
    (dA : GIn t) (ks : Keys t) (hd : aliceDH o uk' B a = .ok dA)
    (hdv : o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 k = .ok ks) (av : AView t)
    (hav : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
      (.ok (ss, ct)) = .ok av) :
    aliceTry o prm uk' B (.ok a) (.ok (k, ct)) = .ok av ∧
      (aliceCore o av.params (.ok (k, ct))).1 = .ok (ks, ct, mkKM dA k) := by
  have h1 := congrArg Except.toOption hav
  rw [aliceTry_tp] at h1
  have hc : aChecks { o with derive := fun _ _ _ _ _ => .ok ks } uk' B = aChecks o uk' B := rfl
  have hd' : aliceDH { o with derive := fun _ _ _ _ _ => .ok ks } uk' B a = aliceDH o uk' B a :=
    rfl
  rw [hc, hd', hd] at h1
  split at h1
  · rename_i hck
    rcases hacc : o.account uk'.ik.1 prm.a B.identity prm.b with e | self
    · simp [hacc] at h1
    · simp only [hacc, toOpt_ok, Option.bind_some, Option.map_some, Option.some.injEq] at h1
      subst h1
      refine ⟨eq_ok_of_toOption ?_, ?_⟩
      · rw [aliceTry_tp, if_pos hck, hacc]
        simp [hd, hdv]
      · apply eq_ok_of_toOption
        rw [aliceCore_toOption]
        simp [hd, hdv]
  · simp at h1

/-- **Alice's hook of the CCA projection, on her target path**, from `start`, for a game key pair
that `o.pqKeys` draws. -/
theorem cca_alice_tp (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (hEnc : ∀ k, good (enc k)) (hpkG : (pkG, skG) ∈ support o.pqKeys)
    (hed : ∀ ss, ed none ss = if real then pure ss else ssDist enc)
    (s : PQState t) (uk' : AliceLT t Msg) (huk : valid uk'.ik) (B : Bundle t)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkG, skG), σ))
    (hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkG)
    (hdA : s.dhA = none) (htgt : s.tgt = none)
    (hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) = true) :
    (simulateQ (AEAD.withUnif (gC o enc real pkG skG))
      (((ccaR o ae prm msg hasOPK kind pkG d i uk tk).alice uk' B).run
        (redC kind pkG i s).1)).run (redC kind pkG i s).2 =ᵈ
      (fun z => ((resC z.1, (redC kind pkG i z.2).1), (redC kind pkG i z.2).2)) <$>
        ((hybC o ae prm hasOPK kind ed pkG skG i uk tk).alice uk' B).run s := by
  have hg' := cca_guard o prm kind pkG skG i tk s uk' B hlr hpin
  rw [hg] at hg'
  have hB : B.kyber = pkG := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
    exact hg'.1.2
  have hel : aliceEligible o prm uk' B = true := by
    simp only [Bool.and_eq_true] at hg
    exact hg.1
  simp only [ccaHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    Option.getD_some, ↓reduceIte]
  rw [if_pos hg', if_pos hg]
  simp only [StateT.run_bind, simulateQ_bind]
  rw [ccaChalQ_run]
  simp only [gC, gccaImpl, QueryImpl.add_apply_inr, StateT.run_bind, StateT.run_get, pure_bind]
  have hused : (redC kind pkG i s).2.used = false := by simp [redC, hdA]
  simp only [hused, Bool.false_eq_true, ↓reduceIte, StateT.run_set, pure_bind,
    StateT.run_bind, liftM_cca_run]
  rw [Hybrids.liftM_run_st]
  simp only [tPath, htgt, hB, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, map_bind,
    bind_assoc]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  obtain ⟨a, ss, ct, rfl, -, hss, dA, hd, -, hok, hder⟩ :=
    tpath_facts o prm valid shape good cipher h uk' huk B hel (pkG, skG) hpkG hB z (hB ▸ hz)
  simp only [hd, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, map_bind, bind_assoc,
    hed]
  refine EvalDistEq.bind_congr_of_support _ fun k hk => ?_
  have hgk : good k := by
    cases real
    · simp only [Bool.false_eq_true, ↓reduceIte, ssDist, support_map, Set.mem_image] at hk
      obtain ⟨x, -, rfl⟩ := hk
      exact hEnc x
    · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hk
      subst hk; exact hss
  obtain ⟨ks, hks⟩ := hder k hgk
  obtain ⟨av, hav⟩ : ∃ av, aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
      (.ok (ss, ct)) = .ok av := by
    have := hok ks
    rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
      (.ok (ss, ct)) with e | av
    · rw [hx] at this; cases this
    · exact ⟨av, rfl⟩
  obtain ⟨hr1, hr2⟩ := tp_ccaStep o prm uk' B a ss k ct dA ks hd hks av hav
  simp only [StateT.run_modify, StateT.run_pure, pure_bind, map_pure, simulateQ_pure, hr1, hr2,
    kdf, Bool.false_eq_true, ↓reduceIte, hks, toOpt_ok, hav]
  simp [StateT.run_modify, resC, encC, redC, mkKM, hB]


theorem aC_eq : (aC : AliceState t Msg (Tag t) → AliceState t Msg (KM t)) = mapAE encC
    Prod.fst := by
  funext st; cases st <;> rfl

theorem bC_eq : bC (t := t) d = mapBE (scrubLr d) (fun h s => if h then scrubSk d s else s) id
    (scrubV d) Prod.fst := by
  funext st; rcases st with _ | ⟨tk, s, h⟩ | ⟨tk, s, h, bv, g⟩ <;> [rfl; rfl; cases h] <;> rfl

/-- The CCA projection of a state of the per-slot world. -/
def projCCA (x : AKE.UAKE.Env (uakeSim prm (hybC o ae prm hasOPK kind ed pkG skG i uk tk)) ×
      PQState t) :
    (AKE.UAKE.Env (uakeSim prm (ccaR o ae prm msg hasOPK kind pkG d i uk tk)) × RedState t) ×
      GCCAState t :=
  ((envMap aC (bC d) x.1, (redC kind pkG i x.2).1), (redC kind pkG i x.2).2)

/-- **The CCA projection commutes with every step** of the per-slot world from a state with the
invariant: mapped by `projCCA`, a step has the distribution of the step of `ccaRed` with the
placeholder `d` under the `GenINDCCA` game with the pair `(pkG, skG)`. -/
theorem projCCA_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hEnc : ∀ k, good (enc k)) (hpkG : (pkG, skG) ∈ support o.pqKeys)
    (hed : ∀ ss, ed none ss = if real then pure ss else ssDist enc)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkG, skG), σ))
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (hybC o ae prm hasOPK kind ed pkG skG i uk tk)) × PQState t)
    (hx : HInv o ae prm hasOPK kind false ed (some i) true true (some (pkG, skG)) uk tk true x) :
    Prod.map id (projCCA o ae prm msg hasOPK kind ed pkG skG d i uk tk) <$>
        ((flatImpl (prm := prm) (hybC o ae prm hasOPK kind ed pkG skG i uk tk) tk) q).run x =ᵈ
      ((compI (prm := prm) (gC o enc real pkG skG) (ccaR o ae prm msg hasOPK kind pkG d i uk tk)
        (scrubLr d tk)) q).run (projCCA o ae prm msg hasOPK kind ed pkG skG d i uk tk x) := by
  rcases x with ⟨e, s⟩
  have hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkG :=
    fun hk c pk hm hc => (hx.pub c pk hm).2.2.1 hk i _ rfl rfl hc
  have htgt : ∀ dA, s.dhA = some dA → ∃ rec g, s.log.alice = some rec ∧ s.tgt = some g ∧
      rec.ss = g.eff ∧ rec.pk = pkG := by
    intro dA hd
    obtain ⟨rec, g, ha, hg, hss, -, -, hgr, -⟩ := hx.target dA hd
    refine ⟨rec, g, ha, hg, hss, ?_⟩
    have := hgr rfl
    revert this
    cases kind <;> intro this <;> simp only [GateRec] at this
    · exact hpin rfl _ _ (firstPub_mem this) rfl
    · obtain ⟨σ, hl⟩ := hlr rfl
      simp only [kyberPublished, hl, Option.any_some, decide_eq_true_eq] at this
      exact this.symm
  refine comp_map_step (gC o enc real pkG skG) _ _ aC (bC d) (redC kind pkG i) tk (scrubLr d tk) e
    s ?_ ?_ ?_ (bobOut_bC d) q
  · intro w _
    rw [aC_eq]
    refine alice_step_comp ae _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) encC Prod.fst (redC kind pkG i) _ w s ?_
    intro uk' B hst
    obtain ⟨huk', -, hdA, htg⟩ := hx.start uk' hst
    by_cases hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) = true
    · exact cca_alice_tp o ae prm msg hasOPK kind enc real ed pkG skG d i uk tk valid shape good
        cipher h hEnc hpkG hed s uk' (huk' ▸ huk) B hlr hpin hdA htg hg
    · rw [Bool.not_eq_true] at hg
      exact evalDistEq_of_eq (cca_alice_fb o ae prm msg hasOPK kind enc real ed pkG skG d i uk tk s
        uk' B hlr hpin hdA hg)
  · intro sid ts w hts _
    rw [bC_eq]
    refine bob_step_comp ae _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ id (scrubV d) Prod.fst
      (fun hh bv => by cases hh <;> exact ⟨rfl, rfl⟩) (redC kind pkG i) _ w s ?_
    intro tk' sess hh wi hst
    have hb := hx.bob ts (List.mem_of_getElem? hts)
    rw [hst] at hb
    obtain ⟨rfl, -, -, hho⟩ := hb (tk', sess, hh) rfl
    refine evalDistEq_of_eq (cca_bobKeys o ae prm msg hasOPK kind enc real ed pkG skG d i uk tk' s
      sess hh wi (fun hh' => ?_) htgt)
    obtain ⟨-, hlr', hpin'⟩ := hho hh'
    cases hk : kind
    · exact hpin' hk _ rfl
    · obtain ⟨σ, hl⟩ := hlr' hk
      obtain ⟨σ', hl'⟩ := hlr hk
      rw [hl'] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      exact hl.1.symm
  · exact evalDistEq_of_eq (cca_init o ae prm msg hasOPK kind enc real ed pkG skG d i uk tk s
      (fun x hx' => (hx.pub x.1 x.2 hx').1) hlr)

end CCAStep

section PRFStep

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (good : t.Bytes → Prop)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (k : κ) (real : Bool) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
  (pkS : t.PK) (skS : t.SK) (i : ℕ) (uk : AliceLT t Msg) (tk : BobLT t)

/-- The oracle of `GenPRF` other than the uniform oracle. -/
abbrev PRFGame (t : Types) :=
  QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem liftM_prf_run {α : Type} (Jg : PRFGame t) (x : ProbComp α) (r : RedState t)
    (g : List (GIn t × Keys t)) :
    (simulateQ (AEAD.withUnif Jg)
      ((liftM x : StateT (RedState t) (OracleComp (GPRFSpec t)) α).run r)).run g =
      (fun a => ((a, r), g)) <$> x := by
  rw [Lift.liftM_run_eq_liftComp, Lift.run_withUnif_liftComp, Functor.map_map]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem prfQ_run (Jg : PRFGame t) (x : GIn t) (r : RedState t) (g : List (GIn t × Keys t)) :
    (simulateQ (AEAD.withUnif Jg) ((prfQ x).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> (Jg x).run g := by
  simp only [prfQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, StateT.run_bind]

/-- Alice's record in the image of the PRF projection: after a successful target attempt it
carries the secret of her draw. -/
def aliceP (s : PQState t) : Option (AliceRec t) :=
  if s.dhA.isSome then s.log.alice.map fun rec => match s.tgt with
    | some g => { rec with ss := g.raw, km := mkKM (dhPart rec.km) g.raw }
    | none => rec
  else s.log.alice

/-- The reduction state and the game state of the PRF projection, for the slot pair's public key
`pkS` and the slot `i`: `hits` is the part of `keyed` under `pkS`. -/
def redP (s : PQState t) : RedState t × List (GIn t × Keys t) :=
  (⟨⟨aliceP s, []⟩, s.opens, s.published.map Prod.snd, none, none, none, s.dhA, [], s.queried,
      (s.keyed.filter fun x => decide (x.1 = pkS)).map Prod.snd,
      decide (kind = .lastResort) || decide (firstPub s.published pkS = some i)⟩,
    s.table)

/-- The map of Alice's states of the PRF projection: the Diffie-Hellman tag. -/
abbrev aP : AliceState t Msg (Tag t) → AliceState t Msg (GIn t × Bool) :=
  mapAE (fun _ enc => enc) Prod.snd

/-- The map of Bob's states of the PRF projection: the Diffie-Hellman tag, no handle. -/
abbrev bP : BobState t Bool (Tag t) → BobState t Unit (GIn t × Bool) :=
  mapBE id (fun _ s => s) (fun _ => ()) (fun _ bv => bv) Prod.snd

/-- The per-slot world of the PRF variant. -/
abbrev hybP := pqCore o ae prm hasOPK kind keysMode ed (some i) true false (some (pkS, skS)) uk tk

/-- The PRF reduction with the slot `i` and the slot pair. -/
abbrev prfR := prfHooks o ae prm msg hasOPK kind pkS skS i uk tk

/-- The `GenPRF` game with the key `k` in the world `real`. -/
abbrev gP := gprfImpl o good enc k real

/-- **The opening step of the PRF projection.** -/
theorem prf_init (s : PQState t) (hlt : ∀ x ∈ s.published, x.1 < s.opens)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkS, skS), σ)) :
    (simulateQ (AEAD.withUnif (gP o good enc k real))
      (((recipient prm (prfR o ae prm msg hasOPK kind pkS skS i uk tk)).init tk).run
        (redP kind pkS i s).1)).run (redP kind pkS i s).2 =
      (fun z => ((mapI bP z.1, (redP kind pkS i z.2).1), (redP kind pkS i z.2).2)) <$>
        ((recipient prm (hybP o ae prm hasOPK kind keysMode ed pkS skS i uk tk)).init
            tk).run s := by
  simp only [recipient]
  rcases tk.spkSig with e | σ
  · simp [mapI, mapBE]
  have hop : (redP kind pkS i s).1.opens = s.opens := rfl
  simp only [prfHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    liftM_prf_run, Hybrids.liftM_run_st, bind_map_left, map_bind, StateT.run_modify,
    StateT.run_pure, simulateQ_pure, simulateQ_map, StateT.run_map, hop, bind_assoc]
  cases kind
  · by_cases hc : s.opens = i
    · subst hc
      simp only [↓reduceIte, openAt, bind_map_left, map_bind, bind_assoc, Hybrids.liftM_run_st,
        simulateQ_bind, StateT.run_bind, liftM_prf_run, pure_bind]
      cases hasOPK
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_map_left, map_bind,
          bind_assoc]
        refine bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
          exact slot_fresh pkS s hlt
      · simp only [↓reduceIte, pure_bind, bind_map_left, map_bind, bind_assoc]
        refine bind_congr (m := ProbComp) fun opk => bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
          exact slot_fresh pkS s hlt
    · have hc' : some i ≠ some s.opens := fun h => hc (Option.some_inj.1 h).symm
      have hc'' : ¬ s.opens = i := hc
      simp only [hc'', ↓reduceIte, openAt, hc', bind_map_left, map_bind, bind_assoc,
        Hybrids.liftM_run_st, simulateQ_bind, StateT.run_bind, liftM_prf_run, pure_bind, openDraw]
      cases hasOPK
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_map_left, map_bind,
          bind_assoc]
        refine bind_congr (m := ProbComp) fun pq => bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP,
            hc'', hc']
          exact decide_eq_decide.1 (slot_other pkS i s hlt pq.1 hc'')
      · simp only [↓reduceIte, pure_bind, bind_map_left, map_bind, bind_assoc]
        refine bind_congr (m := ProbComp) fun opk => bind_congr (m := ProbComp) fun pq =>
          bind_congr (m := ProbComp) fun σ' => ?_
        rcases σ' with e' | σ'
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
        · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP,
            hc'', hc']
          exact decide_eq_decide.1 (slot_other pkS i s hlt pq.1 hc'')
  · obtain ⟨σl, hl⟩ := hlr rfl
    simp only [openAt, hl, bind_map_left, map_bind, bind_assoc, Hybrids.liftM_run_st,
      simulateQ_bind, StateT.run_bind, liftM_prf_run, pure_bind, openDraw]
    rcases σl with e' | σl
    · cases hasOPK <;> simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP,
        mapBE, aliceP]
    · cases hasOPK
      · simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]
      · simp only [↓reduceIte, bind_map_left, map_bind, map_pure, bind_assoc, pure_bind]
        refine bind_congr (m := ProbComp) fun opk => ?_
        simp [StateT.run_modify, mapI, redP, RedState.afterOpen, afterOpenP, mapBE, aliceP]


/-- **The raw secret is dead in the PRF image**: off the target path, the logged decapsulation
with Alice's record of the PRF image is the one with the hybrid's record. -/
theorem prf_raw_dead (s : PQState t) (sess : BobSession t) (p : BParams t)
    (hk : p.kyber = sess.pq) (htg : tagOf s p = none) :
    (loggedOps o true ⟨aliceP s, []⟩ sess.pq.1).decaps p.kyber.2 p.ct =
      (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct := by
  unfold aliceP
  rcases hd : s.dhA with _ | dA
  · simp [loggedOps]
  · rcases ha : s.log.alice with _ | rec
    · simp [loggedOps, ha]
    · have hn : ¬ (p.kyber.1 = rec.pk ∧ p.ct = rec.ct) := by
        intro hc
        simp [tagOf, hd, ha, hc] at htg
      rw [hk] at hn
      rcases htg' : s.tgt with _ | g <;>
        simp [loggedOps, ha, substDecaps, hn, hk]

/-- The target-path test of the PRF reduction on the image is the hybrid's test. -/
theorem redP_tag (s : PQState t) (p : BParams t) :
    (match (redP kind pkS i s).1.dhA, (redP kind pkS i s).1.log.alice with
      | some _, some rec => if p.kyber.1 = rec.pk ∧ p.ct = rec.ct then some rec else none
      | _, _ => none).isSome = (tagOf s p).isSome := by
  simp only [redP, aliceP, tagOf]
  rcases s.dhA with _ | dA
  · rfl
  · rcases s.log.alice with _ | rec
    · rfl
    · rcases s.tgt with _ | g <;> by_cases hc : p.kyber.1 = rec.pk ∧ p.ct = rec.ct <;> simp [hc]

/-- **Bob's step hook of the PRF projection.** -/
theorem prf_bobKeys (s : PQState t) (sess : BobSession t) (h : Bool) (wi : Wire t)
    (hgood : ∀ p, bobPrefix o prm tk sess wi = .ok (some p) → ∀ dB, bobDH o p = .ok dB →
      goodIn good dB)
    (htgt : ∀ dA, s.dhA = some dA → ∃ rec g, s.log.alice = some rec ∧ s.tgt = some g ∧
      rec.ss = g.eff ∧ (real = true → g.eff = enc k))
    (hkm : keysMode = !real) :
    (simulateQ (AEAD.withUnif (gP o good enc k real))
      (((prfR o ae prm msg hasOPK kind pkS skS i uk tk).bobKeys tk sess () wi).run
        (redP kind pkS i s).1)).run (redP kind pkS i s).2 =
      (fun z => ((z.1.map fun x => (x.1, x.2.2), (redP kind pkS i z.2).1),
          (redP kind pkS i z.2).2)) <$>
        ((hybP o ae prm hasOPK kind keysMode ed pkS skS i uk tk).bobKeys tk sess h wi).run s := by
  simp only [prfHooks, pqCore]
  rcases hp : bobPrefix o prm tk sess wi with e | _ | p
  · simp [hp]
  · simp [hp]
  have hk := Erasure.bobPrefix_kyber o prm tk sess wi p hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind, simulateQ_pure,
    StateT.run_pure, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hl : (redP kind pkS i s).1.log = ⟨aliceP s, []⟩ := rfl
  have hdA : (redP kind pkS i s).1.dhA = s.dhA := rfl
  rw [hl, hdA]
  rcases hd : s.dhA with _ | dA
  · have htg : tagOf s p = none := by simp [tagOf, hd]
    simp only [htg, prf_raw_dead o s sess p hk htg]
    simp only [offPath]
    rcases hss : (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct with e' | v
    · simp only [hss, StateT.run_bind, StateT.run_pure, pure_bind]
      rcases hb : bobCore { o with decaps := fun _ _ => .error e' } p with _ | ⟨keys, km⟩
      · by_cases hpk : p.kyber.1 = pkS <;> simp [hb, hpk]
      · by_cases hpk : p.kyber.1 = pkS <;> by_cases ha : s.log.alice.isNone = true <;>
          simp [hb, hpk, ha, StateT.run_modify, redP, aliceP]
    · simp only [hss, StateT.run_bind, StateT.run_modify, pure_bind]
      rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
      · by_cases hpk : p.kyber.1 = pkS <;> simp [hb, hpk, StateT.run_modify, redP, aliceP]
      · by_cases hpk : p.kyber.1 = pkS <;> by_cases ha : s.log.alice.isNone = true <;>
          simp [hb, hpk, ha, StateT.run_modify, redP, aliceP]
  · obtain ⟨rec, g, ha, htgS, hss0, hreal⟩ := htgt dA hd
    have hal : aliceP s = some (match s.tgt with
        | some g => { rec with ss := g.raw, km := mkKM (dhPart rec.km) g.raw }
        | none => rec) := by simp [aliceP, hd, ha]
    rw [hal, htgS]
    by_cases hc : p.kyber.1 = rec.pk ∧ p.ct = rec.ct
    · -- on the target path
      have htg : tagOf s p = some rec := by simp [tagOf, hd, ha, hc]
      simp only [hc, and_self, ↓reduceIte, htg, tagPath]
      rcases hbd : bobDH o p with _ | dB
      · simp [hbd]
      have hgd := hgood p hp dB hbd
      simp only [hbd, StateT.run_bind, StateT.run_modify, pure_bind, simulateQ_bind]
      rw [prfQ_run]
      simp only [gP, gprfImpl, hgd, ↓reduceIte]
      have htb : (redP kind pkS i s).2 = s.table := rfl
      rw [htb]
      cases real
      · simp only [Bool.not_false] at hkm
        subst hkm
        simp only [Bool.false_eq_true, ↓reduceIte, kdf, StateT.run_bind, StateT.run_get,
          pure_bind]
        rcases hl : s.table.lookup dB with _ | y
        · simp only [hl, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, map_bind,
            StateT.run_set, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure,
            bind_assoc]
          refine bind_congr (m := ProbComp) fun y => ?_
          simp only [map_pure, pure_bind, simulateQ_pure, StateT.run_pure, Option.map_some]
          rfl
        · simp only [hl, StateT.run_pure, map_pure, pure_bind, simulateQ_pure, Option.map_some]
          rfl
      · simp only [Bool.not_true] at hkm
        subst hkm
        have he : rec.ss = enc k := by rw [hss0, hreal rfl]
        simp only [↓reduceIte, kdf, Bool.false_eq_true, he, StateT.run_pure, pure_bind]
        rcases hdv : o.derive dB.1 dB.2.1 dB.2.2.1 dB.2.2.2 (enc k) with _ | ks
        · simp only [hdv, toOpt_err, StateT.run_pure, map_pure, pure_bind, simulateQ_pure,
            Option.map_none]
          rfl
        · simp only [hdv, toOpt_ok, StateT.run_pure, map_pure, pure_bind, simulateQ_pure,
            Option.map_some]
          rfl
    · have htg : tagOf s p = none := by simp [tagOf, hd, ha, hc]
      have hc' : ¬ (sess.pq.1 = rec.pk ∧ p.ct = rec.ct) := by rw [← hk]; exact hc
      have h12 : (loggedOps o true ⟨some ⟨rec.pk, rec.ct, g.raw, rec.ad,
          mkKM (dhPart rec.km) g.raw⟩, []⟩ sess.pq.1).decaps p.kyber.2 p.ct =
          (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct := by
        simp [loggedOps, ha, substDecaps, hc']
      simp only [hc, ↓reduceIte, htg, h12]
      simp only [offPath]
      rcases hss : (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct with e' | v
      · simp only [hss, StateT.run_bind, StateT.run_pure, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .error e' } p with _ | ⟨keys, km⟩
        · by_cases hpk : p.kyber.1 = pkS <;> simp [hb, hpk]
        · by_cases hpk : p.kyber.1 = pkS <;> by_cases ha : s.log.alice.isNone = true <;>
            simp [hb, hpk, ha, StateT.run_modify, redP, aliceP]
      · simp only [hss, StateT.run_bind, StateT.run_modify, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
        · by_cases hpk : p.kyber.1 = pkS <;> simp [hb, hpk, StateT.run_modify, redP, aliceP]
        · by_cases hpk : p.kyber.1 = pkS <;> by_cases ha : s.log.alice.isNone = true <;>
            simp [hb, hpk, ha, StateT.run_modify, redP, aliceP]


/-- The guard of the PRF reduction's target path is the hybrid's guard `gateAt`. -/
theorem prf_guard (s : PQState t) (uk' : AliceLT t Msg) (B : Bundle t)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkS, skS), σ))
    (hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkS) :
    (aliceEligible o prm uk' B && decide (B.kyber = pkS) && (redP kind pkS i s).1.slotPub) =
      (aliceEligible o prm uk' B && gateAt kind tk i s B) := by
  have := cca_guard o prm kind pkS skS i tk s uk' B hlr hpin
  simpa [redC, redP] using this

/-- The image of Alice's hook result under the PRF projection. -/
def resP (r : Option (AView t × Ans t (t.Bytes × t.CT) × Tag t)) :
    Option (AView t × Ans t (t.Bytes × t.CT) × (GIn t × Bool)) :=
  r.map fun x => (x.1, x.2.1, x.2.2.2)

/-- **Alice's hook of the PRF projection, on her fallback path.** -/
theorem prf_alice_fb (s : PQState t) (uk' : AliceLT t Msg) (B : Bundle t)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkS, skS), σ))
    (hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkS)
    (hdA : s.dhA = none) (hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) = false) :
    (simulateQ (AEAD.withUnif (gP o good enc k real))
      (((prfR o ae prm msg hasOPK kind pkS skS i uk tk).alice uk' B).run
        (redP kind pkS i s).1)).run (redP kind pkS i s).2 =
      (fun z => ((resP z.1, (redP kind pkS i z.2).1), (redP kind pkS i z.2).2)) <$>
        ((hybP o ae prm hasOPK kind keysMode ed pkS skS i uk tk).alice uk' B).run s := by
  have hg' := prf_guard o prm kind pkS skS i tk s uk' B hlr hpin
  rw [hg] at hg'
  simp only [prfHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    Option.getD_some, ↓reduceIte]
  rw [if_neg (by rw [hg']; exact Bool.false_ne_true), if_neg (by rw [hg]; exact Bool.false_ne_true)]
  simp only [fbPath, StateT.run_bind, simulateQ_bind, liftM_prf_run, Hybrids.liftM_run_st,
    bind_map_left, map_bind]
  refine bind_congr (m := ProbComp) fun z => ?_
  rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
  · simp [resP]
  · simp [StateT.run_modify, resP, redP, aliceP, hdA]


/-- **Alice's hook of the PRF projection, on her target path**, from `start`. -/
theorem prf_alice_tp (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hpkS : (pkS, skS) ∈ support o.pqKeys)
    (hed : ∀ ss, ed none ss = pure (if real then enc k else ss)) (hkm : keysMode = !real)
    (s : PQState t) (uk' : AliceLT t Msg) (huk : valid uk'.ik) (B : Bundle t)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkS, skS), σ))
    (hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkS)
    (hdA : s.dhA = none) (htgt : s.tgt = none)
    (hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) = true) :
    (simulateQ (AEAD.withUnif (gP o good enc k real))
      (((prfR o ae prm msg hasOPK kind pkS skS i uk tk).alice uk' B).run
        (redP kind pkS i s).1)).run (redP kind pkS i s).2 =ᵈ
      (fun z => ((resP z.1, (redP kind pkS i z.2).1), (redP kind pkS i z.2).2)) <$>
        ((hybP o ae prm hasOPK kind keysMode ed pkS skS i uk tk).alice uk' B).run s := by
  have hg' := prf_guard o prm kind pkS skS i tk s uk' B hlr hpin
  rw [hg] at hg'
  have hB : B.kyber = pkS := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
    exact hg'.1.2
  have hel : aliceEligible o prm uk' B = true := by
    simp only [Bool.and_eq_true] at hg
    exact hg.1
  simp only [prfHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
    Option.getD_some, ↓reduceIte]
  rw [if_pos hg', if_pos hg]
  simp only [tPath, htgt, hB, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, map_bind,
    bind_assoc, simulateQ_bind, liftM_prf_run]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  obtain ⟨a, ss, ct, rfl, -, hss, dA, hd, hgd, hok, hder⟩ :=
    tpath_facts o prm valid shape good cipher h uk' huk B hel (pkS, skS) hpkS hB z (hB ▸ hz)
  simp only [hd, hed, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, map_bind,
    bind_assoc, StateT.run_modify, pure_bind, simulateQ_bind]
  rw [prfQ_run]
  simp only [gP, gprfImpl, hgd, ↓reduceIte]
  have htb : (redP kind pkS i s).2 = s.table := rfl
  rw [htb]
  have hav : ∀ ks, ∃ av, aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
      (.ok (ss, ct)) = .ok av := by
    intro ks
    have := hok ks
    rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
      (.ok (ss, ct)) with e | av
    · rw [hx] at this; cases this
    · exact ⟨av, rfl⟩
  cases real
  · simp only [Bool.not_false] at hkm
    subst hkm
    simp only [Bool.false_eq_true, ↓reduceIte, kdf, StateT.run_bind, StateT.run_get, pure_bind]
    rcases hl : s.table.lookup dA with _ | y
    · simp only [hl, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, map_bind,
        StateT.run_set, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, bind_assoc]
      refine EvalDistEq.bind_congr_of_support _ fun y _ => ?_
      obtain ⟨av, hav'⟩ := hav y
      simp [hav', StateT.run_modify, resP, redP, aliceP, hB, mkKM]
      exact EvalDistEq.rfl
    · obtain ⟨av, hav'⟩ := hav y
      simp [hl, hav', StateT.run_modify, resP, redP, aliceP, hB, mkKM]
      exact EvalDistEq.rfl
  · simp only [Bool.not_true] at hkm
    subst hkm
    simp only [↓reduceIte, kdf, Bool.false_eq_true, StateT.run_pure, pure_bind]
    rcases hdv : o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 (enc k) with _ | ks
    · simp [hdv]
      exact evalDistEq_of_eq (by simp [resP, redP, aliceP, hdA])
    · obtain ⟨av, hav'⟩ := hav ks
      simp [hdv, hav', StateT.run_modify, resP, redP, aliceP, hB, mkKM]
      exact EvalDistEq.rfl


omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- Bob's Diffie-Hellman part with valid private keys is good. -/
theorem bobDH_good (valid : EC t → Prop) (hAG : AgreeGood o valid good) (p : BParams t)
    (hi : valid p.identity) (hs : valid p.signed) (ho : ∀ k, p.one = some k → valid k)
    (dB : GIn t) (h : bobDH o p = .ok dB) : goodIn good dB := by
  unfold bobDH at h
  rcases hc : o.canonical p.base
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  rcases h₁ : o.agree p.signed.2 p.remote with _ | d₁
  · simp [hc, h₁] at h
  rcases h₂ : o.agree p.identity.2 p.base with _ | d₂
  · simp [hc, h₁, h₂] at h
  rcases h₃ : o.agree p.signed.2 p.base with _ | d₃
  · simp [hc, h₁, h₂, h₃] at h
  rcases hone : p.one with _ | k
  · simp [hc, h₁, h₂, h₃, hone] at h
    subst h
    exact ⟨hAG _ _ _ hs h₁, hAG _ _ _ hi h₂, hAG _ _ _ hs h₃, fun d hd => by cases hd⟩
  · rcases h₄ : o.agree k.2 p.base with _ | d₄
    · simp [hc, h₁, h₂, h₃, hone, h₄] at h
    simp [hc, h₁, h₂, h₃, hone, h₄] at h
    subst h
    exact ⟨hAG _ _ _ hs h₁, hAG _ _ _ hi h₂, hAG _ _ _ hs h₃, fun d hd => by
      cases hd; exact hAG _ _ _ (ho k hone) h₄⟩

/-- The PRF projection of a state of the per-slot world. -/
def projPRF (x : AKE.UAKE.Env (uakeSim prm (hybP o ae prm hasOPK kind keysMode ed pkS skS
    i uk tk)) ×
      PQState t) :
    (AKE.UAKE.Env (uakeSim prm (prfR o ae prm msg hasOPK kind pkS skS i uk tk)) × RedState t) ×
      List (GIn t × Keys t) :=
  ((envMap aP bP x.1, (redP kind pkS i x.2).1), (redP kind pkS i x.2).2)

/-- **The PRF projection commutes with every step** of the per-slot world from a state with the
invariant: mapped by `projPRF`, a step has the distribution of the step of `prfRed` with the slot
pair `(pkS, skS)` under the `GenPRF` game with the key `k`. -/
theorem projPRF_step (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik) (hik : valid tk.ik)
    (hspk : valid tk.spk) (hpkS : (pkS, skS) ∈ support o.pqKeys)
    (hed : ∀ ss, ed none ss = pure (if real then enc k else ss)) (hkm : keysMode = !real)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pkS, skS), σ))
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (hybP o ae prm hasOPK kind keysMode ed pkS skS i uk tk)) ×
      PQState t)
    (hx : HInv o ae prm hasOPK kind keysMode ed (some i) true false (some (pkS, skS)) uk tk true
      x) :
    Prod.map id (projPRF o ae prm msg hasOPK kind keysMode ed pkS skS i uk tk) <$>
        ((flatImpl (prm := prm) (hybP o ae prm hasOPK kind keysMode ed pkS skS i uk tk) tk)
          q).run x =ᵈ
      ((compI (prm := prm) (gP o good enc k real) (prfR o ae prm msg hasOPK kind pkS skS i uk tk)
        tk) q).run (projPRF o ae prm msg hasOPK kind keysMode ed pkS skS i uk tk x) := by
  rcases x with ⟨e, s⟩
  have hpin : kind = .oneTime → ∀ c pk, (c, pk) ∈ s.published → c = i → pk = pkS :=
    fun hk c pk hm hc => (hx.pub c pk hm).2.2.1 hk i _ rfl rfl hc
  have htgt : ∀ dA, s.dhA = some dA → ∃ rec g, s.log.alice = some rec ∧ s.tgt = some g ∧
      rec.ss = g.eff ∧ (real = true → g.eff = enc k) := by
    intro dA hd
    obtain ⟨rec, g, ha, hg, hss, -⟩ := hx.target dA hd
    refine ⟨rec, g, ha, hg, hss, fun hr => ?_⟩
    have := hx.eff g hg
    rw [hed, hr] at this
    simpa using this
  refine comp_map_step (gP o good enc k real) _ _ aP bP (redP kind pkS i) tk tk e s ?_ ?_ ?_
    (bobOut_mapB _ _) q
  · intro w _
    refine alice_step_comp ae _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ Prod.snd (redP kind pkS i) _ w s ?_
    intro uk' B hst
    obtain ⟨huk', -, hdA, htg⟩ := hx.start uk' hst
    by_cases hg : (aliceEligible o prm uk' B && gateAt kind tk i s B) = true
    · exact prf_alice_tp o ae prm msg hasOPK kind good enc k real keysMode ed pkS skS i uk tk
        valid shape cipher h hpkS hed hkm s uk' (huk' ▸ huk) B hlr hpin hdA
        htg hg
    · rw [Bool.not_eq_true] at hg
      exact evalDistEq_of_eq (prf_alice_fb o ae prm msg hasOPK kind good enc k real keysMode ed
        pkS skS i uk tk s uk' B hlr hpin hdA hg)
  · intro sid ts w hts _
    refine bob_step_comp ae _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ _ _ Prod.snd
      (fun _ _ => ⟨rfl, rfl⟩) (redP kind pkS i) _ w s ?_
    intro tk' sess hh wi hst
    have hb := hx.bob ts (List.mem_of_getElem? hts)
    rw [hst] at hb
    obtain ⟨rfl, -, hopk, -⟩ := hb (tk', sess, hh) rfl
    refine evalDistEq_of_eq (prf_bobKeys o ae prm msg hasOPK kind good enc k real keysMode ed pkS
      skS i uk tk' s sess hh wi (fun p hp dB hdB => ?_) htgt hkm)
    obtain ⟨hpi, hps, -, hpo⟩ := DH.Coupling.bobPrefix_facts o prm tk' sess wi p hp
    exact bobDH_good o good valid h.agreeGood p (by rw [hpi]; exact hik) (by rw [hps]; exact hspk)
      (fun k' hk' => h.ecValid _ (hopk k' (hpo k' hk'))) dB hdB
  · exact evalDistEq_of_eq (prf_init o ae prm msg hasOPK kind good enc k real keysMode ed pkS skS
      i uk tk s (fun x hx' => (hx.pub x.1 x.2 hx').1) hlr)

end PRFStep

end

end PQ.Observe

end Protocols.Models.PQXDHGen.UAKE
