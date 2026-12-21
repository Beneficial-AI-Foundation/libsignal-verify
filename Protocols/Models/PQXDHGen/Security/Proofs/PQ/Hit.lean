/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Forge

/-!
# The hit of the effective secret, and the other facts of the slot-free worlds

* The partner switch (`switch_le`): in the world with an independent effective secret, the
  indistinguishability scores on the key material and on the tag differ only on `HIT`, an off-target
  decapsulation of Alice's effective secret under her Kyber key (`partner_hit`, `F6_switch`).
* The mass of a successful target attempt is the same in all slot-free worlds (`tmass_gen`): the
  worlds take the same steps until Alice's target attempt is recorded, and a recorded attempt
  succeeds.
* The real identity of the indistinguishability experiment (`indist_real`): off the target path
  the score is the coin, or, when Alice has no key, the guess of a run that does not read the bit
  (`run2_half`, `F6_off`), so it has half the mass.
* `prfHitRed` (`hit_real`, `hit_ideal`): in the real `GenPRF` game its final query is answered with
  the derivation at Alice's effective secret, which some keyed secret matches on `HIT`
  (`fin_real_hit`); in the ideal game the answer at the fresh input is a fresh draw of ideal keys
  (`fin_ideal_le`), matched by at most `β.ch.steps + β.po.steps` keyed secrets.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Hit

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot PQ.Scores
  PQ.Forge

noncomputable section

section Switch

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

omit [DecidableEq C] in
/-- A step of Bob only appends to the keyed history. -/
theorem bob_step_keyed {gs : Option ℕ} {gi rt' : Bool} {pin' : Option (PQ t)}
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
  obtain ⟨⟨m, hm⟩, -⟩ := bobKeys_tags o ae prm hasOPK kind keysMode ed uk tk tk₀ sess₀ hh₀ wi s y hy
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

/-- **The key-distinguishing stage** keeps Alice's record and the target secrets, and only
appends to the keyed history. -/
theorem post_keyed {α : Type} (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hd : x.1.challengeDone = true) (z)
    (hz : z ∈ support ((simulateQ (flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk
      tk) tk) oa).run x)) :
    z.2.2.log.alice = x.2.log.alice ∧ z.2.2.tgt = x.2.tgt ∧ ∃ m, z.2.2.keyed = x.2.keyed ++ m := by
  have := simulateQ_run_preserves_inv_of_query _
    (fun y : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t =>
      y.1.challengeDone = true ∧ y.2.log.alice = x.2.log.alice ∧ y.2.tgt = x.2.tgt ∧
        ∃ m, y.2.keyed = x.2.keyed ++ m)
    (fun q y hy z hz => by
      obtain ⟨hd', hst⟩ := flat_done _ tk q y.1 y.2 hy.1 z hz
      refine ⟨hd', ?_⟩
      obtain ⟨-, h1, h2, m, h3⟩ := hy
      rcases hst with h | ⟨-, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩
      · rw [h]; exact ⟨h1, h2, m, h3⟩
      · rw [h]
        rcases init_mem o ae prm hasOPK kind keysMode ed none false false none uk tk y.2 a ha with
          ⟨-, h4⟩ | ⟨r, -, h4, -⟩
        · rw [h4]; exact ⟨h1, h2, m, h3⟩
        · rw [h4]; exact ⟨h1, h2, m, h3⟩
      · rw [h]
        obtain ⟨-, f1, -, f3, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed none false false
          none uk tk _ w y.2 a ha
        obtain ⟨m', hm'⟩ := bob_step_keyed o ae prm hasOPK kind keysMode ed uk tk _ w y.2 a ha
        exact ⟨f1.trans h1, f3.trans h2, m ++ m', by rw [hm', h3, List.append_assoc]⟩) oa x
      ⟨hd, rfl, rfl, [], by simp⟩ z hz
  exact this.2

/-- `HIT` is kept by the key-distinguishing stage. -/
theorem hit_post {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) ×
      PQState t) St)
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (hr : r ∈ support (runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po))
    (hH : HIT r.sCh.2) : HIT r.sPo.2 := by
  obtain ⟨z, -, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨h1, h2, m, h3⟩ := post_keyed o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  obtain ⟨rec, hrec, g, hg, hk⟩ := hH
  rw [hz1] at hrec hg hk
  refine ⟨rec, ?_, g, ?_, ?_⟩
  · rw [hw1, h1]; exact hrec
  · rw [hw1, h2]; exact hg
  · rw [hw1, h3]; exact List.mem_append_left _ hk

/-- **Without `HIT`, the two partner relations agree** on a state with the invariant of the tags
and a fired target path. -/
theorem partner_hit
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hx : PInv o ae prm hasOPK kind keysMode ed uk tk x) (hT : x.2.dhA.isSome)
    (hn : ¬HIT x.2) (ts) (hts : ts ∈ x.1.tSessions) :
    (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)).partner x.1.challenge.state ts.state ↔
      (tgP (HM o ae prm hasOPK kind keysMode ed uk tk)).partner x.1.challenge.state ts.state := by
  constructor
  · rintro ⟨uk', av, enc, g, tk', s', h', bv, g', ha, hb, hg, had⟩
    refine ⟨uk', av, enc, g, tk', s', h', bv, g', ha, hb, ?_, had⟩
    rcases hg2 : g.2.2 with _ | _
    · rw [hx.fbA uk' av enc g (Or.inr ha) hg2] at hT; cases hT
    obtain ⟨rec, gt, hrec, hg1, -, hkm, hpk, hgt, hgte⟩ := hx.alice uk' av enc g (Or.inr ha) hg2
    rcases hg2' : g'.2.2 with _ | _
    · exfalso
      apply hn
      have hk := hx.bobF ts hts _ _ _ _ _ hb hg2'
      refine ⟨rec, hrec, gt, hgt, ?_⟩
      have h3 : av.params.kyber = bv.params.kyber.1 := congrArg (fun a => a.2.2) had
      rw [hpk, h3, hgte]
      rw [← hg, hg1, hkm] at hk
      exact hk
    · obtain ⟨rec', hrec', hg1'⟩ := hx.bobT ts hts _ _ _ _ _ hb hg2'
      rw [hrec] at hrec'
      cases hrec'
      have : g.2.1 = g'.2.1 := by
        have := congrArg dhPart ((hkm.symm.trans hg1.symm).trans (hg.trans hg1'))
        simpa using this
      exact Prod.ext this (hg2.trans hg2'.symm)
  · exact pinv_partner o ae prm hasOPK kind keysMode ed uk tk x hx hT ts hts


/-- **On a fired target path without `HIT`, the indistinguishability scores on the key material
and on the tag agree.** -/
theorem F6_switch (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (r) (hr : r ∈ support (runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk
        tk ch po))
    (hT : TFired r.sPo.2) (hn : ¬HIT r.sPo.2) (c : Bool) :
    F6 (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind tk r c =
      F6 (tgP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind tk r c := by
  have hinv := fun q x (hx : HInv o ae prm hasOPK kind keysMode ed none false false none uk tk false
      x ∧ PInv o ae prm hasOPK kind keysMode ed uk tk x) z hz =>
    And.intro (hinv_step (kd := keysDist t) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
        (kind := kind)
      (keysMode := keysMode) (ed := ed) (gs := none) (gi := false) (rawTrue := false) (pin := none)
      (uk := uk) (tk := tk) (gr := false) valid shape good cipher h huk hlr hlr1
      (fun h' => by cases h') (fun p' hp' => by cases hp') hed q x hx.1 z hz)
      (pinv_step o ae prm hasOPK kind keysMode ed uk tk q x hx.1 hx.2 z hz)
  obtain ⟨hIch, hIpo⟩ := run2_inv _ _ hinv _
    ⟨hinv_init, pinv_init o ae prm hasOPK kind keysMode ed uk tk⟩
    _ (fun x hx => ⟨hx.1.done, ⟨hx.2.alice, hx.2.fbA, hx.2.bobT, hx.2.bobF⟩⟩) _ ch po r hr
  obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  have hdA' : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
  have hTch : r.sCh.2.dhA.isSome := by rw [← hdA']; exact hT
  have hnch : ¬HIT r.sCh.2 := fun hh => hn (hit_post o ae prm hasOPK kind keysMode ed uk tk r ch po
    hr hh)
  have hPch := partner_hit o ae prm hasOPK kind keysMode ed uk tk r.sCh hIch.2 hTch hnch
  have hPpo := partner_hit o ae prm hasOPK kind keysMode ed uk tk r.sPo hIpo.2 hT hn
  unfold F6
  split_ifs
  · rfl
  refine DH.Indist.simOutcome_congr _ _ _ _ _ _ rfl rfl rfl ?_ ?_
  · refine DH.Indist.simForge_congr _ _ _ _ _ _ rfl ?_
    simp only [AKE.UAKE.authPartnered, srOf]
    constructor
    · rintro ⟨ts, hts, h1, h2, h3⟩
      exact ⟨ts, hts, h1, (hPch ts hts).1 h2, h3⟩
    · rintro ⟨ts, hts, h1, h2, h3⟩
      exact ⟨ts, hts, h1, (hPch ts hts).2 h2, h3⟩
  · simp only [AKE.UAKE.revealedPartnered, srOf]
    constructor
    · rintro ⟨ts, hts, h1, h2⟩
      exact ⟨ts, hts, h1, (hPpo ts hts).1 h2⟩
    · rintro ⟨ts, hts, h1, h2⟩
      exact ⟨ts, hts, h1, (hPpo ts hts).2 h2⟩

end Switch


theorem pe_le_add {α : Type} (mx : ProbComp α) (F G H : α → ProbComp Prop)
    (h : ∀ x ∈ support mx, prEvent (F x) ≤ prEvent (G x) + prEvent (H x)) :
    prEvent (mx >>= F) ≤ prEvent (mx >>= G) + prEvent (mx >>= H) := by
  have := DH.Indist.pe_lin_le mx F G H 1 1 1 (by simpa using h)
  simpa using this

section SwitchProb

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)
  (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- **The partner switch**: in the world with an independent effective secret, the scores on the
key material and on the tag differ at most on `HIT`. -/
theorem switch_le (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    Pr{let s ← uakeSetup o msg kind
       let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2) s.1 s.2
         (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 ((if b then kmP else tgP) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2))
          kind s.2 r c = true] ≤
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2) s.1
           s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 ((if b then tgP else kmP) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2))
          kind s.2 r c = true] +
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2) s.1
           s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧ HIT r.sPo.2] := by
  refine pe_le_add _ _ _ _ fun s hs => ?_
  obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
  refine pe_le_add _ _ _ _ fun c _ => ?_
  refine (prEvent_mono_of_support _ _ _ fun r hr hE => ?_).trans (prEvent_or_le _ _ _)
  obtain ⟨hT, hF⟩ := hE
  by_cases hH : HIT r.sPo.2
  · exact Or.inr ⟨hT, hH⟩
  refine Or.inl ⟨hT, ?_⟩
  have hed : ∀ ss, good ss → ∀ e ∈ support (edS (t := t) (ssDist enc) none ss), good e := by
    intro ss hss e he
    rw [← edOf_ssIdeal enc] at he
    exact edC_good enc good hEnc false ss hss e he
  have := F6_switch o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2 valid shape good cipher h
    (h.ecValid _ hik) hlr hlr1 hed _ _ r hr hT hH c
  cases b
  · simpa [this] using hF
  · simpa [← this] using hF

end SwitchProb


/-- Two computations that share a prefix, and differ only after its right branch, agree on every
event that fails on both right branches. -/
theorem pe_split {γ Y : Type} (pre : ProbComp (γ ⊕ Y)) (F₁ F₂ : Y → ProbComp γ) (P : γ → Prop)
    (h₁ : ∀ y, ∀ z ∈ support (F₁ y), ¬P z) (h₂ : ∀ y, ∀ z ∈ support (F₂ y), ¬P z) :
    Pr{let z ← pre >>= Sum.elim pure F₁}[P z] = Pr{let z ← pre >>= Sum.elim pure F₂}[P z] := by
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun r _ => ?_
  rcases r with a | y
  · rfl
  · simp only [Sum.elim_inr]
    rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz hq => h₁ y z hz hq,
      (OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz hq => h₂ y z hz hq]

section TMass

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (uk : AliceLT t Msg) (tk : BobLT t)

/-- The flattened output of Alice's party step on the bundle `B` from the environment `e`. -/
abbrev foG (H₀ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
    (e : AKE.UAKE.Env (uakeSim prm H₀)) (B : Bundle t)
    (a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) :=
  ((chalNext prm H₀ e (.bundle B) a.1).1, ((chalNext prm H₀ e (.bundle B) a.1).2, a.2))

/-- **Alice's target step in a slot-free world, split at the effective secret.** -/
theorem fire_dec (km₀ km : Bool) (ed₀ ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk)) × PQState t)
    (uk' : AliceLT t Msg) (B : Bundle t) (hd : x.1.challengeDone = false)
    (hst : (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk')
    (hg : guardT o prm kind none false tk uk' B x.2 = true) (htg : x.2.tgt = none) :
    ((conjI (HM o ae prm hasOPK kind km₀ ed₀ uk tk) (HM o ae prm hasOPK kind km ed uk tk) tk)
        (.inr (.stepChallenge (.bundle B)))).run x =
      (tPre o uk' B x.2 >>= Sum.elim
        (fun r => (fun a => Sum.inl (foG prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk) x.1 B a)) <$>
          contA ae prm uk' B r) (fun y => pure (Sum.inr y))) >>= Sum.elim pure
        fun y => ed none y.2.1 >>= fun v => (tFire o prm km uk' B y v).run x.2 >>= fun r =>
          (foG prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk) x.1 B) <$> contA ae prm uk' B r := by
  have hfo : ∀ a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t,
      Prod.map id (Prod.map (envMap (H₂ := HM o ae prm hasOPK kind km₀ ed₀ uk tk)
        id id) id) ((chalNext prm (HM o ae prm hasOPK kind km ed uk tk)
          (envMap id id x.1) (.bundle B) a.1).1, ((chalNext prm (HM o ae prm hasOPK kind
              km ed uk tk)
          (envMap id id x.1) (.bundle B) a.1).2, a.2)) =
        foG prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk) x.1 B a := by
    intro a
    have h := chalNext_envMap (H₁ := HM o ae prm hasOPK kind km ed uk tk)
      (H₂ := HM o ae prm hasOPK kind km₀ ed₀ uk tk) id id
      (envMap id id x.1) (.bundle B) a.1
    rw [envMap_id_id, mapR_id] at h
    simp only [foG, ← h]
    rfl
  change Prod.map id (Prod.map (envMap (H₂ := HM o ae prm hasOPK kind km₀ ed₀ uk tk)
    id id) id) <$> ((flatImpl (prm := prm) (HM o ae prm hasOPK kind km ed uk tk)
      tk) (.inr (.stepChallenge (.bundle B)))).run (envMap id id x.1, x.2) = _
  have hd' : (envMap (H₂ := HM o ae prm hasOPK kind km ed uk tk) id id
    x.1).challengeDone = false := hd
  have hst' : (envMap (H₂ := HM o ae prm hasOPK kind km ed uk tk) id id
    x.1).challenge.state = .start uk' := hst
  rw [flat_chal_run _ tk _ _ _ hd',
    alice_party' o ae prm hasOPK kind km _ none false false none uk tk _ uk' hst']
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
  rw [if_pos hg, tPath_dec, htg]
  simp only [bind_assoc]
  show Prod.map id (Prod.map (envMap (H₂ := HM o ae prm hasOPK kind km₀ ed₀ uk tk)
    id id) id) <$> ((tPre o uk' B x.2 >>= fun r => Sum.elim pure (fun y => ed none y.2.1 >>=
      fun e => (tFire o prm km uk' B y e).run x.2) r >>= contA ae prm uk' B) >>=
      fun (a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) =>
        pure ((chalNext prm (HM o ae prm hasOPK kind km ed uk tk)
          (envMap id id x.1) (.bundle B) a.1).1, ((chalNext prm (HM o ae prm hasOPK kind
              km ed uk tk)
          (envMap id id x.1) (.bundle B) a.1).2, a.2))) = _
  simp only [map_bind, bind_assoc, map_pure]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases r with r | y
  · simp only [Sum.elim_inl, pure_bind, bind_map_left]
    refine bind_congr (m := ProbComp) fun a => ?_
    rw [hfo a]
  · simp only [Sum.elim_inr, pure_bind, bind_assoc]
    refine bind_congr (m := ProbComp) fun v => bind_congr (m := ProbComp) fun r => ?_
    rw [map_eq_bind_pure_comp]
    refine bind_congr (m := ProbComp) fun a => ?_
    rw [hfo a]
    rfl


/-- **Off Alice's target step and before her target attempt, the steps of all slot-free worlds
agree.** -/
theorem conj_eq_off (km₀ km : Bool) (ed₀ ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk)) × PQState t)
    (hdA : x.2.dhA = none)
    (hx : ¬FiresE o prm kind none false tk (fun e => e.challengeDone) (fun e => e.challenge.state)
      q x) :
    ((conjI (HM o ae prm hasOPK kind km₀ ed₀ uk tk) (HM o ae prm hasOPK kind km ed uk tk) tk)
        q).run x =
      ((conjI (HM o ae prm hasOPK kind km₀ ed₀ uk tk) (HM o ae prm hasOPK kind km₀ ed₀ uk tk) tk)
        q).run x := by
  refine conjI_eq _ tk q x (flat_flat_step_q id id tk _ x.2 q ?_ ?_ ?_ fun _ => rfl)
  · intro w hw hd
    generalize hst : (envMap (H₂ := HM o ae prm hasOPK kind km ed uk tk) id id
      x.1).challenge.state = st
    have hst' : (x.1.challenge.state : AliceState t Msg (Tag t)) = st := hst
    cases st with
    | start uk' =>
      rcases w with B | ⟨wi, c⟩ | c
      · have hA : ((HM o ae prm hasOPK kind km ed uk tk).alice uk' B).run x.2 =
            ((HM o ae prm hasOPK kind km₀ ed₀ uk tk).alice uk' B).run x.2 := by
          simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
          have hg : guardT o prm kind none false tk uk' B x.2 = false := by
            by_contra hc
            exact hx ⟨uk', B, hw, hd, hst', Bool.eq_true_of_not_eq_false hc⟩
          simp only [guardT, Bool.false_eq_true, ↓reduceIte] at hg
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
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
    have := bob_step_map (prm := prm) (HM o ae prm hasOPK kind km ed uk tk)
      (HM o ae prm hasOPK kind km₀ ed₀ uk tk) id id id x.2
      (fun tk' sess h wi => by
        simp only [pqCore]
        rcases bobPrefix o prm tk' sess wi with _ | _ | p
        · simp
        · simp
        · simp only [StateT.run_bind, StateT.run_get, pure_bind, tagOf, hdA, id]
          simp only [Prod.map_id, Option.map_id', id_map']
          rw [show (fun z : Option (BView t × Tag t) × PQState t => (Option.map id z.1, z.2)) = id
            from funext fun z => by simp, id_map])
      (fun _ _ _ _ _ => by simp [pqCore]) (fun _ _ _ _ _ => by simp [pqCore]) ts.state w
    rw [hm] at this
    exact this
  · intro _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := init_map (prm := prm) (HM o ae prm hasOPK kind km ed uk tk)
      (HM o ae prm hasOPK kind km₀ ed₀ uk tk) id id id tk x.2 (by simp; rfl)
    rw [hm] at this
    exact this


/-- Alice's target attempt was recorded. -/
def TB (s : PQState t) : Prop := s.tgt.isSome = true ∨ s.dhA.isSome = true

/-- **The slot-free worlds agree before Alice's target attempt**, on every event of a step that
excludes the attempt. -/
theorem agree_off (km₀ km : Bool) (ed₀ ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk)) × PQState t)
    (hx : ¬TB x.2)
    (Q : (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)).Range q ×
      (AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk)) × PQState t) → Prop) :
    Pr{let z ← ((flatImpl (prm := prm) (HM o ae prm hasOPK kind km₀ ed₀ uk tk) tk) q).run x}[
        Q z ∧ ¬TB z.2.2] =
      Pr{let z ← ((conjI (HM o ae prm hasOPK kind km₀ ed₀ uk tk)
          (HM o ae prm hasOPK kind km ed uk tk) tk) q).run x}[Q z ∧ ¬TB z.2.2] := by
  have htg : x.2.tgt = none := by
    by_contra h; exact hx (Or.inl (Option.isSome_iff_ne_none.2 h))
  have hdA : x.2.dhA = none := by
    by_contra h; exact hx (Or.inr (Option.isSome_iff_ne_none.2 h))
  rw [← conjI_self (prm := prm) (HM o ae prm hasOPK kind km₀ ed₀ uk tk) tk]
  by_cases hF : FiresE o prm kind none false tk (fun e => e.challengeDone)
      (fun e => e.challenge.state) q x
  · obtain ⟨uk', B, rfl, hd, hst, hg⟩ := hF
    have e1 := fire_dec o ae prm hasOPK kind uk tk km₀ km₀ ed₀ ed₀ x uk' B hd hst hg htg
    have e2 := fire_dec o ae prm hasOPK kind uk tk km₀ km ed₀ ed x uk' B hd hst hg htg
    have hz : ∀ (km' : Bool) (ed' : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) y z,
        z ∈ support (ed' none y.2.1 >>= fun v => (tFire o prm km' uk' B y v).run x.2 >>=
          fun r => (foG prm (HM o ae prm hasOPK kind km₀ ed₀ uk tk) x.1 B) <$>
            contA ae prm uk' B r) → TB z.2.2 := by
      intro km' ed' y z hz
      obtain ⟨v, -, hz⟩ := support_bind_exists hz
      obtain ⟨r, hr, hz⟩ := support_bind_exists hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      left
      simp only [foG]
      rw [contA_state ae prm uk' B r a ha, tFire_tgt o prm km' uk' B y v x.2 r hr]
      rfl
    rw [e1, e2]
    exact pe_split _ _ _ _ (fun y z hz' hq => hq.2 (hz km₀ ed₀ y z hz'))
      (fun y z hz' hq => hq.2 (hz km ed y z hz'))
  · rw [conj_eq_off o ae prm hasOPK kind uk tk km₀ km ed₀ ed q x hdA hF]


omit [DecidableEq C] in
/-- The outcomes of Alice's hook in a slot-free world: unchanged, the fallback record, or the
target path on the guard. -/
theorem alice_hook_mem (km : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) (y)
    (hy : y ∈ support (((HM o ae prm hasOPK kind km ed uk tk).alice uk' B).run s)) :
    (y.2.dhA = s.dhA ∧ y.2.tgt = s.tgt) ∨
      (guardT o prm kind none false tk uk' B s = true ∧
        y ∈ support ((tPath o prm km ed s.tgt uk' B).run s)) := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
  by_cases hg : guardT o prm kind none false tk uk' B s = true
  · rw [if_pos hg] at hy
    exact Or.inr ⟨hg, hy⟩
  · rw [if_neg hg] at hy
    rcases fbPath_mem o prm uk' B s y hy with ⟨-, h2⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
    · rw [h2]; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- **The record of Alice's target attempt is absorbing.** -/
theorem tb_step (km : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km ed uk tk)) × PQState t)
    (hx : TB x.2) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HM o ae prm hasOPK kind km ed uk tk) tk) q).run
      x)) : TB z.2.2 := by
  rcases flat_mem _ tk q x.1 x.2 z hz with h | ⟨-, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩ |
    ⟨w, hq, hd, a, ha, h⟩
  · rw [h]; exact hx
  · rw [h]
    rcases init_mem o ae prm hasOPK kind km ed none false false none uk tk x.2 a ha with
      ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact hx
    · rw [h2]; exact hx
  · rw [h]
    obtain ⟨-, -, f2, f3, -⟩ := bob_step_mem o ae prm hasOPK kind km ed none false false none uk tk
      _ w x.2 a ha
    unfold TB; rw [f2, f3]; exact hx
  · rw [h]
    rcases alice_step_mem o ae prm hasOPK kind km ed none false false none uk tk _ w x.2 a ha with
      ⟨-, h2⟩ | ⟨uk', B, y, -, -, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h2⟩
    · rw [h2]; exact hx
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      rw [hya]
      rcases hx with hx | hx
      · left
        rcases alice_tgt o ae prm hasOPK kind km ed none false false none uk tk uk' B x.2 y hy with
          e | ⟨-, ss, v, -, e⟩
        · rw [e]; exact hx
        · rw [e]; rfl
      · right
        rcases alice_hook_mem o ae prm hasOPK kind uk tk km ed uk' B x.2 y hy with ⟨e1, -⟩ |
          ⟨-, hy'⟩
        · rw [e1]; exact hx
        · obtain ⟨-, -, -, -, h5, h6⟩ := tPath_mem o prm km ed x.2.tgt uk' B x.2 y hy'
          rcases hy1 : y.1 with _ | ⟨av, enc, gg⟩
          · rw [(h5 hy1).2]; exact hx
          · obtain ⟨_, _, _, dA, _, _, -, -, -, -, -, -, h8, -⟩ := h6 av enc gg hy1
            rw [h8]; rfl
    · rw [h2]; exact hx


/-- **A recorded target secret has a successful target attempt**, along a run of a slot-free
world. -/
theorem tgt_dhA_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (km : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km ed uk tk)) × PQState t)
    (hI : HInv o ae prm hasOPK kind km ed none false false none uk tk false x)
    (hx : x.2.tgt.isSome → x.2.dhA.isSome) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HM o ae prm hasOPK kind km ed uk tk) tk) q).run
      x)) : z.2.2.tgt.isSome → z.2.2.dhA.isSome := by
  rcases flat_mem _ tk q x.1 x.2 z hz with h' | ⟨-, a, ha, h'⟩ | ⟨sid, w, ts, -, -, a, ha, h'⟩ |
    ⟨w, hq, hd, a, ha, h'⟩
  · rw [h']; exact hx
  · rw [h']
    rcases init_mem o ae prm hasOPK kind km ed none false false none uk tk x.2 a ha with
      ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact hx
    · rw [h2]; exact hx
  · rw [h']
    obtain ⟨-, -, f2, f3, -⟩ := bob_step_mem o ae prm hasOPK kind km ed none false false none uk tk
      _ w x.2 a ha
    rw [f2, f3]; exact hx
  · rw [h']
    rcases alice_step_mem o ae prm hasOPK kind km ed none false false none uk tk _ w x.2 a ha with
      ⟨-, h2⟩ | ⟨uk', B, y, hst, -, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h2⟩
    · rw [h2]; exact hx
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      rw [hya]
      rcases alice_hook_mem o ae prm hasOPK kind uk tk km ed uk' B x.2 y hy with ⟨e1, e2⟩ |
        ⟨hg, hy'⟩
      · rw [e1, e2]; exact hx
      · intro _
        obtain ⟨huk', -, -, htg⟩ := hI.start uk' hst
        have hukv : valid uk'.ik := huk' ▸ huk
        simp only [guardT, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hg
        obtain ⟨hel, hto⟩ := hg
        have hk : ∃ k ∈ support o.pqKeys, B.kyber = k.1 := by
          simp only [targetOk, Bool.or_eq_true, decide_eq_true_eq] at hto
          rcases hto with hto | hto
          · obtain ⟨⟨c, pk⟩, hm, hpk⟩ := List.mem_map.1 hto
            obtain ⟨-, ⟨k, hk, hk1⟩, -⟩ := hI.pub c pk hm
            exact ⟨k, hk, hpk.symm.trans hk1⟩
          · simp only [kyberPublished, Option.any_eq_true, decide_eq_true_eq] at hto
            obtain ⟨⟨pq, σ⟩, hlr', hpk⟩ := hto
            exact ⟨pq, hlr pq σ hlr', hpk.symm⟩
        obtain ⟨k, hk, hB⟩ := hk
        rw [htg] at hy'
        have hs := tPath_some o prm km ed valid shape good cipher h none hed uk' hukv B hel k hk hB
          x.2 y hy'
        obtain ⟨-, -, -, -, -, h6⟩ := tPath_mem o prm km ed none uk' B x.2 y hy'
        obtain ⟨⟨av, enc, gg⟩, hy1⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨_, _, _, dA, _, _, -, -, -, -, -, -, h8, -⟩ := h6 av enc gg hy1
        rw [h8]; rfl
    · rw [h2]; exact hx


/-- A successful target attempt is a recorded target attempt, at the end of a run. -/
theorem tfired_tb (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (km : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind km ed uk tk) uk tk ch po}[
        TFired r.sPo.2] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind km ed uk tk) uk tk ch po}[
        TB r.sPo.2] := by
  refine prEvent_congr_of_support _ _ _ fun r hr => ?_
  have hinv := fun q x (hx : HInv o ae prm hasOPK kind km ed none false false none uk tk false x ∧
      (x.2.tgt.isSome → x.2.dhA.isSome)) z hz =>
    And.intro (hinv_step (kd := keysDist t) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
        (kind := kind)
      (keysMode := km) (ed := ed) (gs := none) (gi := false) (rawTrue := false) (pin := none)
      (uk := uk) (tk := tk) (gr := false) valid shape good cipher h huk hlr hlr1
      (fun h' => by cases h') (fun p' hp' => by cases hp') hed q x hx.1 z hz)
      (tgt_dhA_step o ae prm hasOPK kind uk tk valid shape good cipher h huk hlr km ed hed q x hx.1
        hx.2 z hz)
  obtain ⟨-, hIpo⟩ := run2_inv _ _ hinv _ ⟨hinv_init, fun h' => by simp [PQState.init] at h'⟩
    _ (fun x hx => ⟨hx.1.done, hx.2⟩) _ ch po r hr
  unfold TFired TB
  exact ⟨fun h' => Or.inr h', fun h' => h'.elim hIpo.2 id⟩

/-- The record of Alice's target attempt is absorbing in a conjugated world. -/
theorem tb_conj (km₁ km₂ : Bool) (ed₁ ed₂ : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km₁ ed₁ uk tk)) × PQState t)
    (hx : TB x.2) (z)
    (hz : z ∈ support (((conjI (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk)
      (HM o ae prm hasOPK kind km₂ ed₂ uk tk) tk) q).run x)) : TB z.2.2 := by
  obtain ⟨z', hz', e⟩ := mem_conjI (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk)
    (HM o ae prm hasOPK kind km₂ ed₂ uk tk) tk q x z hz
  have h3 := tb_step o ae prm hasOPK kind uk tk km₂ ed₂ q
    (envMap (H₂ := HM o ae prm hasOPK kind km₂ ed₂ uk tk) id id x.1, x.2) hx z' hz'
  subst e
  exact h3

/-- Before Alice's target attempt two slot-free worlds agree, so the attempt has the same mass. -/
theorem tb_eq (km₁ km₂ : Bool) (ed₁ ed₂ : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    {St : Type} (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let r ← run2 (flatImpl (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk) tk)
          (initE uk, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po}[
        TB r.sPo.2] =
      Pr{let r ← run2 (conjI (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk)
            (HM o ae prm hasOPK kind km₂ ed₂ uk tk) tk)
            (initE uk, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po}[
        TB r.sPo.2] := by
  refine prEvent_bad_eq _ _ (fun (r : Run2 (AKE.UAKE.Env (uakeSim prm
    (HM o ae prm hasOPK kind km₁ ed₁ uk tk)) × PQState t) St) => TB r.sPo.2) ?_
  exact run2_untilBad (flatImpl (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk) tk)
    (conjI (HM o ae prm hasOPK kind km₁ ed₁ uk tk) (HM o ae prm hasOPK kind km₂ ed₂ uk tk) tk)
    (fun _ => True) (fun x => TB x.2) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun q x _ hnb Q => agree_off o ae prm hasOPK kind uk tk km₁ km₂ ed₁ ed₂ q x hnb Q)
    (fun q x _ hb z hz => tb_step o ae prm hasOPK kind uk tk km₁ ed₁ q x hb z hz)
    (fun q x _ hb z hz => tb_conj o ae prm hasOPK kind uk tk km₁ km₂ ed₁ ed₂ q x hb z hz)
    (fun x => (doneE x.1, x.2)) (fun _ _ => trivial) (fun _ => Iff.rfl) (fun x => keyOf x.1) ch po
    (initE uk, PQState.init t) trivial (fun _ => True)

/-- **The mass of a successful target attempt is the same in all slot-free worlds.** -/
theorem tmass_gen (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (km₁ km₂ : Bool) (ed₁ ed₂ : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (hed₁ : ∀ ss, good ss → ∀ e ∈ support (ed₁ none ss), good e)
    (hed₂ : ∀ ss, good ss → ∀ e ∈ support (ed₂ none ss), good e) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk) uk tk ch po}[
        TFired r.sPo.2] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind km₂ ed₂ uk tk) uk tk ch po}[
        TFired r.sPo.2] := by
  rw [tfired_tb o ae prm hasOPK kind uk tk valid shape good cipher h huk hlr hlr1 km₁ ed₁ hed₁,
    tfired_tb o ae prm hasOPK kind uk tk valid shape good cipher h huk hlr hlr1 km₂ ed₂ hed₂]
  have hD := run2_conjI (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ uk tk)
    (HM o ae prm hasOPK kind km₂ ed₂ uk tk) tk (fun x => keyOf x.1) ch po (initE uk, PQState.init t)
  have hk : (fun x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind km₂ ed₂ uk tk)) ×
      PQState t => keyOf (envMap (H₂ := HM o ae prm hasOPK kind km₁ ed₁ uk tk) id id x.1, x.2).1) =
      fun x => keyOf x.1 := funext fun x => keyOf_envMap_id prm x.1
  rw [hk] at hD
  have e3 := EvalDistEq.prEvent_eq hD (fun r => TB r.sPo.2)
  rw [prEvent_map] at e3
  unfold runH
  refine Eq.trans ?_ (e3.symm.trans rfl)
  exact tb_eq o ae prm hasOPK kind uk tk km₁ km₂ ed₁ ed₂ ch po

end TMass

section TMassSetup

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)
  (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- The mass of a successful target attempt after the setup, in two slot-free worlds. -/
theorem tmass_setup (h : ModelReqs o valid shape good cipher)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (km₁ km₂ : Bool) (ed₁ ed₂ : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (hed₁ : ∀ ss, good ss → ∀ e ∈ support (ed₁ none ss), good e)
    (hed₂ : ∀ ss, good ss → ∀ e ∈ support (ed₂ none ss), good e) :
    Pr{let s ← uakeSetup o msg kind
       let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind km₁ ed₁ s.1 s.2) s.1 s.2
         (A.challenge s.1 none) A.post}[TFired r.sPo.2] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind km₂ ed₂ s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2] := by
  refine prEvent_bind_congr_of_support _ _ _ fun s hs => ?_
  obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
  refine pe_congr _ _ _ fun c => ?_
  exact tmass_gen o ae prm hasOPK kind s.1 s.2 valid shape good cipher h (h.ecValid _ hik) hlr hlr1
    km₁ km₂ ed₁ ed₂ hed₁ hed₂ _ _

theorem hed_real : ∀ ss, good ss → ∀ e ∈ support (edC (t := t) enc true none ss), good e :=
  fun ss hss e he => by simp only [edC_none, if_true, support_pure, Set.mem_singleton_iff] at he
                        rw [he]; exact hss

theorem hed_ss (hEnc : ∀ k, good (enc k)) :
    ∀ ss, good ss → ∀ e ∈ support (edS (t := t) (ssDist enc) none ss), good e := by
  intro ss hss e he
  rw [← edOf_ssIdeal enc] at he
  exact edC_good enc good hEnc false ss hss e he

theorem hed_keys : ∀ ss, good ss → ∀ e ∈ support (edOf (t := t) enc .keysIdeal none ss), good e :=
  fun ss hss e he => by simp only [edOf, support_pure, Set.mem_singleton_iff] at he
                        rw [he]; exact hss

end TMassSetup


theorem pe_zero {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) = 0) : prEvent (mx >>= f) = 0 := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete]
  simp [h]

section Half

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S St K : Type} [SampleableType K]

/-- The run of both stages for a fixed challenge bit. -/
def runB (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (b : Bool) : ProbComp (Run2 S St) := do
  let z ← (simulateQ impl ch).run s₀
  let K1 ← drawK1 (key z.2)
  let w ← (simulateQ impl (po z.1 (if b then K1 else key z.2))).run (done z.2)
  pure ⟨b, z.1, z.2, w.1, w.2⟩

/-- The run of both stages with no test key. -/
def runN (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool) :
    ProbComp ((St × S) × (Bool × S)) := do
  let z ← (simulateQ impl ch).run s₀
  let w ← (simulateQ impl (po z.1 none)).run (done z.2)
  pure (z, w)

theorem run2_bit (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (P : Run2 S St → Prop) :
    Pr{let r ← run2 impl s₀ done key ch po}[P r] =
      2⁻¹ * (Pr{let r ← runB impl s₀ done key ch po false}[P r] +
        Pr{let r ← runB impl s₀ done key ch po true}[P r]) := by
  have : Pr{let r ← run2 impl s₀ done key ch po}[P r] =
      prEvent (($ᵗ Bool) >>= fun b => runB impl s₀ done key ch po b >>= fun r => pure (P r)) := by
    simp only [run2, runB, bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  rw [this, SymbolicRoot.prEvent_uniformBool_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- With no key of Alice, the run for a fixed bit is the run with no test key. -/
theorem runB_none (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (b : Bool) (P : Run2 S St → Prop) (hP : ∀ r, P r → key r.sCh = none) :
    Pr{let r ← runB impl s₀ done key ch po b}[P r] =
      Pr{let y ← runN impl s₀ done ch po}[P ⟨b, y.1.1, y.1.2, y.2.1, y.2.2⟩] := by
  simp only [runB, runN, map_bind, bind_assoc, pure_bind, map_pure]
  refine prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rcases hk : key z.2 with _ | k
  · simp only [drawK1, hk, Option.isNone_none, if_true, pure_bind, ite_self]
  · have hF : ∀ g s', ¬P ⟨b, z.1, z.2, g, s'⟩ := fun g s' h => by
      have := hP _ h; simp [hk] at this
    simp only [hF]
    rw [pe_zero _ _ fun _ => pe_zero _ _ fun _ => by simp, pe_zero _ _ fun _ => by simp]


/-- **The half of a run without a key of Alice.** An event `N` of the run that does not read the
bit, scored by the coin when Alice output a key or `D` holds, and by `guess == b` otherwise, has
half the probability of `N`: without a key the run does not read the bit. -/
theorem run2_half (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool)
    (N : St → S → Bool → S → Prop) (D : St → S → Bool → S → Bool) :
    Pr{let c ← ($ᵗ Bool); let r ← run2 impl s₀ done key ch po}[N r.st r.sCh r.guess r.sPo ∧
        (if ((key r.sCh).isSome || D r.st r.sCh r.guess r.sPo) then c else (r.guess == r.b)) =
          true] =
      2⁻¹ * Pr{let r ← run2 impl s₀ done key ch po}[N r.st r.sCh r.guess r.sPo] := by
  set mx := run2 impl s₀ done key ch po
  let G : Run2 S St → Bool := fun r => (key r.sCh).isSome || D r.st r.sCh r.guess r.sPo
  let Nr : Run2 S St → Prop := fun r => N r.st r.sCh r.guess r.sPo
  have hc : Pr{let c ← ($ᵗ Bool); let r ← mx}[Nr r ∧ (if G r then c else (r.guess == r.b)) = true] =
      2⁻¹ * (Pr{let r ← mx}[Nr r ∧ (if G r then false else (r.guess == r.b)) = true] +
        Pr{let r ← mx}[Nr r ∧ (if G r then true else (r.guess == r.b)) = true]) := by
    have := SymbolicRoot.prEvent_uniformBool_bind (fun c => mx >>= fun r =>
      pure (Nr r ∧ (if G r then c else (r.guess == r.b)) = true))
    simp only [map_eq_bind_pure_comp, Function.comp_def] at this ⊢
    exact this
  have e0 : Pr{let r ← mx}[Nr r ∧ (if G r then false else (r.guess == r.b)) = true] =
      Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ (r.guess == r.b) = true] :=
    prEvent_congr _ _ _ fun r => by cases G r <;> simp
  have e1 : Pr{let r ← mx}[Nr r ∧ (if G r then true else (r.guess == r.b)) = true] =
      Pr{let r ← mx}[Nr r ∧ G r = true] +
        Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ (r.guess == r.b) = true] := by
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not mx _ (fun r => G r = true)]
    congr 1
    · exact prEvent_congr _ _ _ fun r => by cases G r <;> simp
    · exact prEvent_congr _ _ _ fun r => by cases G r <;> simp
  have eN : Pr{let r ← mx}[Nr r] = Pr{let r ← mx}[Nr r ∧ G r = true] +
      (Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ (r.guess == r.b) = true] +
        Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ ¬(r.guess == r.b) = true]) := by
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not mx _ (fun r => G r = true)]
    congr 1
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not mx _ (fun r => (r.guess == r.b) = true)]
    congr 1
    · exact prEvent_congr _ _ _ fun r => by cases G r <;> simp
    · exact prEvent_congr _ _ _ fun r => by cases G r <;> simp
  -- the two halves of the bit agree without a key
  have hsym : ∀ P : Bool → Bool → Prop,
      Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ P r.guess r.b] =
        2⁻¹ * (Pr{let y ← runN impl s₀ done ch po}[(N y.1.1 y.1.2 y.2.1 y.2.2 ∧
            ((key y.1.2).isSome || D y.1.1 y.1.2 y.2.1 y.2.2) = false) ∧ P y.2.1 false] +
          Pr{let y ← runN impl s₀ done ch po}[(N y.1.1 y.1.2 y.2.1 y.2.2 ∧
            ((key y.1.2).isSome || D y.1.1 y.1.2 y.2.1 y.2.2) = false) ∧ P y.2.1 true]) := by
    intro P
    rw [run2_bit]
    congr 2
    · exact runB_none impl s₀ done key ch po false _ fun r hr => by
        have h2 := hr.1.2
        simp only [G, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
          at h2
        exact h2.1
    · exact runB_none impl s₀ done key ch po true _ fun r hr => by
        have h2 := hr.1.2
        simp only [G, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
          at h2
        exact h2.1
  have hB : Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ (r.guess == r.b) = true] =
      Pr{let r ← mx}[(Nr r ∧ G r = false) ∧ ¬(r.guess == r.b) = true] := by
    rw [hsym (fun g b => (g == b) = true), hsym (fun g b => ¬(g == b) = true)]
    congr 1
    rw [add_comm]
    congr 1
    · refine prEvent_congr _ _ _ fun y => ?_
      cases y.2.1 <;> simp
    · refine prEvent_congr _ _ _ fun y => ?_
      cases y.2.1 <;> simp
  show Pr{let c ← ($ᵗ Bool); let r ← mx}[Nr r ∧ (if G r then c else (r.guess == r.b)) = true] =
    2⁻¹ * Pr{let r ← mx}[Nr r]
  rw [hc, e0, e1, eN, ← hB]
  ring

end Half


section Grow

variable {t : Types} {Msg C : Type} [DecidableEq t.PK] [DecidableEq Msg] {prm : UParams t}
  {η τ σ : Type} {H : Hooks t Msg C η τ (StateT σ ProbComp)}

/-- `predicted` is kept when the challenge is kept and the sessions grow. -/
theorem predicted_grows' {e e' : AKE.UAKE.Env (uakeSim prm H)}
    (hg : Invariants.Grows e e') (hc : e'.challenge = e.challenge) (hp : predicted e = true) :
    predicted e' = true := by
  unfold predicted at hp ⊢
  rw [hc]
  rcases h1 : aliceView (e.challenge.state : AliceState t Msg τ) with _ | av <;>
    rcases h2 : startTime e.challenge.transcript with _ | ta <;> simp only [h1, h2] at hp ⊢
  all_goals try (cases hp; done)
  simp only [List.any_eq_true] at hp ⊢
  obtain ⟨ts, hts, hP⟩ := hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hts
  obtain ⟨ts', h', hpair, htr⟩ := hg i _ (List.getElem?_eq_getElem hi)
  refine ⟨ts', List.mem_of_getElem? h', ?_⟩
  rw [hpair]
  simp only [Bool.and_eq_true] at hP ⊢
  refine ⟨hP.1, ?_⟩
  obtain ⟨-, h3⟩ := hP
  unfold startTime at h3 ⊢
  rcases he : e.tSessions[i].transcript.entries with _ | ⟨a, as⟩ <;> rw [he] at h3 htr
  · cases h3
  obtain ⟨l, hl⟩ := htr
  rw [← hl]
  exact h3

end Grow

section GrowHM

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

/-- **The key-distinguishing stage of a slot-free world** keeps the challenge and grows the
sessions. -/
theorem post_grows {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t)
    (hd : x.1.challengeDone = true) (z)
    (hz : z ∈ support ((simulateQ (flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk
      tk) tk) oa).run x)) :
    Invariants.Grows x.1 z.2.1 ∧ z.2.1.challenge = x.1.challenge := by
  have := Invariants.sim_rel _ (fun y : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind
      keysMode ed uk tk)) × PQState t => y.1.challengeDone = true)
    (fun y y' => Invariants.Grows y.1 y'.1 ∧ y'.1.challenge = y.1.challenge)
    (fun _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩)
    (fun q y hy z hz => by
      refine Invariants.flat_rel _ tk (fun y : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind
          keysMode ed uk tk)) × PQState t => y.1.challengeDone = true)
        (fun y y' => y'.1.challengeDone = true ∧ Invariants.Grows y.1 y'.1 ∧
          y'.1.challenge = y.1.challenge)
        (fun y hy => ⟨hy, Invariants.Grows.refl _, rfl⟩) ?_ ?_ ?_ ?_ q y hy z hz |>.elim
        fun h1 h2 => ⟨h1, h2⟩
      · intro e s w he hd' _ _
        rw [he] at hd'; cases hd'
      · intro e s sid ts w he hts _ a ha
        obtain ⟨hr, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed none false false none uk tk
          _ w s a ha
        rcases hr with hr | ⟨tk', sess, hh, bv, g, w', hst, hr⟩
        · rw [hr]; exact ⟨he, Invariants.Grows.refl _, rfl⟩
        · rw [hr]
          refine ⟨he, Invariants.grows_set e _ sid ts _ hts ?_ ?_, rfl⟩
          · change bobPair (BobState.done tk' sess hh bv g) = bobPair (ts.state : BobState ..)
            rw [hst]; rfl
          · exact (Invariants.recordOne_prefix _ _ _).trans (Invariants.recordOne_prefix _ _ _)
      · intro e s he a _
        exact ⟨he, Invariants.grows_append e _ _, rfl⟩
      · intro e s sid he
        simp only [revealNext]
        rcases hts : e.tSessions[sid]? with _ | ts
        · exact ⟨he, Invariants.Grows.refl _, rfl⟩
        · rcases hk : ts.key with _ | k <;> simp only [hk]
          · exact ⟨he, Invariants.Grows.refl _, trivial⟩
          · exact ⟨he, Invariants.grows_set e e.clock sid ts _ hts rfl (List.prefix_refl _),
              trivial⟩)
    oa x hd ⟨Invariants.Grows.refl _, rfl⟩ z hz
  exact this.2


open Classical in
/-- The coin events of the score of a run off the target path: a mask, or a revealed partner. -/
def DOff {St : Type} (st : St)
    (eCh : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk) ) × PQState t)
    (g : Bool)
    (ePo : AKE.UAKE.Env (uakeSim prm (HM o ae prm hasOPK kind keysMode ed uk tk)) × PQState t) :
    Bool :=
  let _ := st; let _ := g
  sigBad kind tk eCh.1 || coll kind eCh.1 ePo.1 ||
    decide (AKE.UAKE.revealedPartnered (kmP (HM o ae prm hasOPK kind keysMode ed uk tk))
      ePo.1.challenge.state ePo.1.tSessions)

/-- **Off the target path the score is the coin or the guess**: a view of Alice off the target
path is masked, and without a view the score is the coin on a revealed partner and the guess
otherwise. -/
theorem F6_off (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (r) (hr : r ∈ support (runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk
        tk ch po))
    (hT : ¬TFired r.sPo.2) (c : Bool) :
    F6 (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind tk r c =
      if ((keyOf r.sCh.1).isSome ||
        DOff o ae prm hasOPK kind keysMode ed uk tk r.st r.sCh r.guess r.sPo) then c
      else (r.guess == r.b) := by
  obtain ⟨hI, -⟩ := run2_inv _ (TInv o ae prm hasOPK kind keysMode ed uk tk)
    (fun q x hx z hz => tinv_step o ae prm hasOPK kind keysMode ed uk tk valid shape good
        cipher h huk
      hlr q x hx z hz) _ (tinv_init o ae prm hasOPK kind keysMode ed uk tk) _
    (fun x hx => tinv_done o ae prm hasOPK kind keysMode ed uk tk x hx) _ ch po r hr
  obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  obtain ⟨hg, hc⟩ := post_grows o ae prm hasOPK kind keysMode ed uk tk _ _ rfl w hw
  have hdA' : r.sCh.2.dhA = none := by
    have : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
    rw [← this]
    simpa [TFired] using hT
  have hgr : Invariants.Grows r.sCh.1 r.sPo.1 := by rw [hw1, hz1]; exact hg
  have hcr : r.sPo.1.challenge = r.sCh.1.challenge := by rw [hw1, hz1]; exact hc
  unfold F6 DOff
  by_cases hm : (sigBad kind tk r.sCh.1 || coll kind r.sCh.1 r.sPo.1) = true
  · simp [hm]
  have hm' : (sigBad kind tk r.sCh.1 || coll kind r.sCh.1 r.sPo.1) = false :=
    Bool.eq_false_iff.2 hm
  rcases hK : keyOf r.sCh.1 with _ | K
  · simp only [hm', Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_or]
    unfold simOutcome
    simp only [srOf, crOf, hK, Option.isNone_none, ↓reduceIte]
    by_cases hrv : AKE.UAKE.revealedPartnered (kmP (HM o ae prm hasOPK kind keysMode ed uk tk))
        r.sPo.1.challenge.state r.sPo.1.tSessions <;> simp [hrv]
  · exfalso
    have hv : (aliceView (r.sCh.1.challenge.state : AliceState t Msg (Tag t))).isSome := by
      have hK' : (keyOf r.sCh.1).isSome := by rw [hK]; rfl
      simp only [keyOf, Option.isSome_join] at hK'
      rcases hs : (r.sCh.1.challenge.state : AliceState t Msg (Tag t)) with _ | _ | _ <;>
        simp_all [aliceOut, aliceView]
    rcases fallback_masked o ae prm hasOPK kind keysMode ed uk tk hlr r.sCh hI hv hdA' with h1 | h1
    · simp [h1] at hm'
    · have : coll kind r.sCh.1 r.sPo.1 = true := by
        simp only [collCh, Bool.and_eq_true, Bool.or_eq_true] at h1
        simp only [coll, Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨h1.1, h1.2.imp_right fun h' => predicted_grows' hgr hcr h'⟩
      simp [this] at hm'


theorem pe_bind_add {α : Type} (mx : ProbComp α) (F G H : α → ProbComp Prop)
    (h : ∀ x ∈ support mx, prEvent (F x) = prEvent (G x) + prEvent (H x)) :
    prEvent (mx >>= F) = prEvent (mx >>= G) + prEvent (mx >>= H) := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    MeasureTheory.lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx h),
    MeasureTheory.lintegral_add_left Measurable.of_discrete]

/-- **Off the target path the score has half the mass**, in a slot-free world. -/
theorem off_half (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po}[
        ¬TFired r.sPo.2 ∧ F6 (kmP (HM o ae prm hasOPK kind keysMode ed uk tk)) kind tk r c = true] =
      2⁻¹ * Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) uk tk ch po}[
        ¬TFired r.sPo.2] := by
  have e := run2_half (flatImpl (prm := prm) (HM o ae prm hasOPK kind keysMode ed uk tk) tk)
    (initE uk, PQState.init t) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1) ch po
    (fun _ _ _ sPo => ¬TFired sPo.2) (DOff o ae prm hasOPK kind keysMode ed uk tk)
  unfold runH
  rw [← e]
  refine pe_congr _ _ _ fun c => ?_
  refine prEvent_congr_of_support _ _ _ fun r hr => ?_
  refine and_congr_right fun hT => ?_
  rw [F6_off o ae prm hasOPK kind keysMode ed uk tk valid shape good cipher h huk hlr ch po
      r hr hT c]

end GrowHM

section IndistReal

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- The indistinguishability experiment of the post-quantum notion as the setup draws and both
stages of the logged scheme, then the coin. -/
theorem indistExp_logged (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let s ← uakeSetup o msg kind
         let w ← run2 (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) s.2)
           (initE s.1, (⟨none, []⟩ : UAKELog t)) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1)
           (A.challenge s.1 none) A.post
         let c ← ($ᵗ Bool)}[F6 (loggedPartnering o ae prm msg hasOPK kind true) kind s.2 w c =
           true] := by
  unfold indistGoodExp loggedRun
  rw [simRun_logged, runNF_eq_run2]
  have hs : (loggedHooks o ae prm msg hasOPK kind true).setup.run
      (⟨none, []⟩ : UAKELog t) = (fun a => (a, (⟨none, []⟩ : UAKELog t))) <$>
        uakeSetup o msg kind := Hybrids.liftM_run_st _ _
  simp only [decide_true, hs, map_bind, bind_map_left, bind_assoc, map_pure, pure_bind]
  rfl


/-- Both stages of the real hybrid world map to the logged scheme. -/
theorem real_logged (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let w ← run2 (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk)
         (initE uk, (⟨none, []⟩ : UAKELog t)) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1)
         (A.challenge uk none) A.post
       let c ← ($ᵗ Bool)}[F6 (loggedPartnering o ae prm msg hasOPK kind true) kind tk w c =
         true] =
      Pr{let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) uk tk) uk tk
           (A.challenge uk none) A.post}[
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc true) uk tk)) kind tk r c = true] := by
  have hD := run2_dist (flatImpl (prm := prm) (realH o ae prm hasOPK kind uk tk) tk)
    (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk) (fun _ => True)
    (toLog o ae prm msg hasOPK kind uk tk) (fun _ _ _ _ _ => trivial)
    (fun q y _ => by rw [logged_step]) (fun x => (doneE x.1, x.2)) (fun x => (doneE x.1, x.2))
    (fun x => keyOf x.1) (fun x => keyOf x.1) (fun _ _ => ⟨trivial, rfl⟩)
    (fun x => by
      simp only [toLog, keyOf]
      erw [envMap_challenge_state, keeps_log.out]) (A.challenge uk none) A.post
    (initE uk, PQState.init t) trivial
  have h0 : toLog o ae prm msg hasOPK kind uk tk (initE uk, PQState.init t) =
      (initE uk, (⟨none, []⟩ : UAKELog t)) := rfl
  rw [h0] at hD
  rw [← pe_bind_eqd hD, bind_map_left, pe_swap]
  refine pe_congr _ _ _ fun c => ?_
  have hF : ∀ r : Run2 (AKE.UAKE.Env (uakeSim prm (realH o ae prm hasOPK kind uk tk)) × PQState t)
      A.State, F6 (loggedPartnering o ae prm msg hasOPK kind true) kind tk
      (Run2.map (toLog o ae prm msg hasOPK kind uk tk) r) c =
      F6 (kmP (prm := prm) (realH o ae prm hasOPK kind uk tk)) kind tk r c :=
    fun (r : Run2 _ A.State) =>
    F6_keeps keeps_log (kmP (prm := prm) (realH o ae prm hasOPK kind uk tk))
      (loggedPartnering o ae prm msg hasOPK kind true)
      (fun sa sb => partner_log o ae prm msg hasOPK kind uk tk sa sb) kind tk tk rfl rfl
      PQState.log r c
  simp only [hF]
  rfl


/-- **The real identity of the indistinguishability experiment**: off the target path its score
has half the mass, so its centred probability is the centred score on the target path of the
real hybrid world. -/
theorem indist_real (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .pq A}[b = true]).toReal - 1 / 2 =
      (Pr{let s ← uakeSetup o msg kind
          let c ← ($ᵗ Bool)
          let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2) s.1 s.2
            (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)) kind s.2 r c =
            true]).toReal -
        1 / 2 * (Pr{let s ← uakeSetup o msg kind
                    let c ← ($ᵗ Bool)
                    let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)
                      s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2]).toReal := by
  have hX : Pr{let b ← indistGoodExp o ae prm msg hasOPK kind .pq A}[b = true] =
      Pr{let s ← uakeSetup o msg kind
          let c ← ($ᵗ Bool)
          let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2) s.1 s.2
            (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (kmP (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)) kind s.2 r c = true] +
      2⁻¹ * Pr{let s ← uakeSetup o msg kind
                let c ← ($ᵗ Bool)
                let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)
                  s.1 s.2 (A.challenge s.1 none) A.post}[¬TFired r.sPo.2] := by
    rw [indistExp_logged]
    refine DH.Indist.pe_lin _ _ _ _ fun s hs => ?_
    obtain ⟨hik, hlr, -⟩ := setup_mem o msg kind s hs
    rw [real_logged o ae prm msg hasOPK kind enc s.1 s.2 A]
    have e1 := pe_bind_add ($ᵗ Bool) _ _ _ fun c _ => prEvent_eq_prEvent_and_add_prEvent_and_not
      (runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2) s.1 s.2
        (A.challenge s.1 none) A.post)
      (fun r => F6 (kmP (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)) kind s.2 r c =
        true) (fun r => TFired r.sPo.2)
    refine e1.trans ?_
    congr 1
    · refine pe_congr _ _ _ fun c => prEvent_congr _ _ _ fun r => and_comm
    · have e2 := off_half o ae prm hasOPK kind false (edC enc true) s.1 s.2 valid shape
        good cipher h
        (h.ecValid _ hik) hlr (A.challenge s.1 none) A.post
      rw [pe_const]
      refine Eq.trans ?_ e2
      refine pe_congr _ _ _ fun c => prEvent_congr _ _ _ fun r => and_comm
  have h1 : Pr{let s ← uakeSetup o msg kind
                let c ← ($ᵗ Bool)
                let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)
                  s.1 s.2 (A.challenge s.1 none) A.post}[¬TFired r.sPo.2] +
      Pr{let s ← uakeSetup o msg kind
          let c ← ($ᵗ Bool)
          let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true) s.1 s.2)
            s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2] = 1 := by
    refine DH.Indist.pe_add_one _ _ _ fun s _ => DH.Indist.pe_add_one _ _ _ fun c _ => ?_
    have := prEvent_not_eq_one_sub (runH (prm := prm) (HM o ae prm hasOPK kind false (edC enc true)
      s.1 s.2) s.1 s.2 (A.challenge s.1 none) A.post) (fun r => TFired r.sPo.2)
    rw [this]
    exact tsub_add_cancel_of_le (prEvent_le_one _)
  rw [hX, ENNReal.toReal_add (prEvent_ne_top _) (ENNReal.mul_ne_top (by simp) (prEvent_ne_top _)),
    ENNReal.toReal_mul]
  have r1 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at r1
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one] at r1 ⊢
  linarith

end IndistReal


section HitRun

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (good : t.Bytes → Prop)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (freshIn : List (GIn t) → GIn t)

open Classical in
/-- The output of `prfHitRed` from the reduction state `st` with the answer `y` of its final
query. -/
def hitOut (st : RedState t) (y : Option (Keys t)) : Bool :=
  match y with
  | some k => st.hits.any fun v => decide (o.derive (freshIn st.queried).1
      (freshIn st.queried).2.1 (freshIn st.queried).2.2.1 (freshIn st.queried).2.2.2 v = .ok k)
  | none => false

/-- The final step of `prfHitRed` from the reduction state `st` and the game state `g`. -/
def finH (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (st : RedState t) (g : List (GIn t × Keys t)) : ProbComp Bool :=
  if !st.dhA.isSome then pure false
  else (fun y => hitOut o freshIn st y.1) <$> (Jg (freshIn st.queried)).run g

/-- The run of `prfHitRed` with the slot `i` and the slot pair `(pk, sk)` under the game `Jg`,
from the setup draws of the reduction. -/
def prfHitRun (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp))
    (pk : t.PK) (sk : t.SK) (i : ℕ) : ProbComp Bool := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  let lr ← lrRed o kind pk sk ikB
  let w ← run2 (compI (prm := prm) Jg (prfHooks o ae prm msg hasOPK kind pk sk i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) ⟨ikB, spk, σspk, lr⟩)
      ((initE ⟨ikA, ikB.1, msg⟩, RedState.initFor kind), [])
      (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1)
      (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post
  finH o freshIn Jg w.sPo.1.2 w.sPo.2

/-- `prfHitRed` under a game: the guessed opening, the slot pair, then `prfHitRun`. -/
theorem prfHitRed_run (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget)
    (Jg : QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp)) :
    Prod.fst <$> (simulateQ (AEAD.withUnif Jg)
        (prfHitRed o ae prm msg hasOPK kind freshIn A β).run).run [] =
      (if mult kind β = 0 then pure false else do
        let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
        let p ← o.pqKeys
        prfHitRun o ae prm msg hasOPK kind freshIn A Jg p.1 p.2 i) := by
  unfold prfHitRed
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List (GIn t × Keys t)),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GPRFSpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  by_cases hN : mult kind β = 0
  · simp [hN]
  simp only [hN, ↓reduceIte, simulateQ_bind, StateT.run_bind, hl, bind_map_left, map_bind]
  refine bind_congr fun i => bind_congr fun p => ?_
  simp only [prfHitRun]
  refine bind_congr fun ikA => bind_congr fun ikB => bind_congr fun spk =>
    bind_congr fun σspk => ?_
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with rfl | rfl
  all_goals
    simp only [lrRed]
    refine bind_congr fun lr => ?_
    rw [simRun_comp (H := prfHooks o ae prm msg hasOPK _ p.1 p.2 i ⟨ikA, ikB.1, msg⟩
      ⟨ikB, spk, σspk, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σspk, lr⟩) (hsetup := rfl)]
    simp only [bind_map_left, map_bind]
    refine bind_congr fun w => ?_
    simp only [finH]
    by_cases hd : w.sPo.1.2.dhA.isSome = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        StateT.run_bind, map_bind]
      rw [simulateQ_HasQuery_query]
      simp only [AEAD.withUnif, StateT.run_bind, hitOut]
      simp
      congr 1
      funext a
      rcases a with ⟨_ | k, g⟩
      · rfl
      · congr 1
    · simp [hd]

end HitRun

section CounterInv

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S : Type}

/-- **A counter of the queries in `p` along an invariant**: a state counter that grows by at most
one on each query in `p`, and is kept by the others, from states with `inv`, grows by at most the
query bound. -/
theorem counter_le_inv (impl : QueryImpl spec (StateT S ProbComp)) (p : ι → Prop)
    [DecidablePred p] (c : S → ℕ) (inv : S → Prop)
    (hinv : ∀ q x, inv x → ∀ z ∈ support ((impl q).run x), inv z.2)
    (hc : ∀ q x, inv x → ∀ z ∈ support ((impl q).run x), c z.2 ≤ c x + if p q then 1 else 0)
    {α : Type} (oa : OracleComp spec α) (n : ℕ) (hb : oa.IsQueryBoundP p n) (x : S)
    (hx : inv x) : ∀ z ∈ support ((simulateQ impl oa).run x), c z.2 ≤ c x + n := by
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
    have h1 := hc q x hx y hy
    have h2 := ih y.1 _ (hb.2 y.1) y.2 (hinv q x hx y hy) z hz
    by_cases hp : p q
    · simp only [hp, ↓reduceIte] at h1 h2
      have hn : 0 < n := hb.1.resolve_left (not_not.2 hp)
      omega
    · simp only [hp, ↓reduceIte] at h1 h2
      omega


end CounterInv

section Count

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)

/-- The count of the inputs of the key derivation, with one for a target attempt still to come. -/
def cq (s : PQState t) : ℕ := s.queried.length + if s.tgt = none then 1 else 0

/-- Every key of the table was queried. -/
def TQ (s : PQState t) : Prop := ∀ e ∈ s.table, e.1 ∈ s.queried

theorem kdf_tq (d : GIn t) (v : t.Bytes) (s : PQState t) (z)
    (hz : z ∈ support ((kdf o keysMode d v).run s)) :
    (∀ e ∈ z.2.table, e ∈ s.table ∨ e.1 = d) ∧ z.2.queried = s.queried ∧ z.2.keyed = s.keyed ∧
      z.2.tgt = s.tgt := by
  have h0 := (kdf_mem o keysMode d v s z hz).1
  refine ⟨?_, by rw [h0], by rw [h0], by rw [h0]⟩
  unfold kdf at hz
  cases keysMode
  · simp at hz; subst hz; exact fun e he => Or.inl he
  · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hl : s.table.lookup d with _ | y <;> simp only [hl] at hz
    · simp [StateT.run_bind, Hybrids.liftM_run_st, StateT.run_modify] at hz
      obtain ⟨y, -, rfl⟩ := hz
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact Or.inl he
      · exact Or.inr rfl
    · simp at hz; subst hz; exact fun e he => Or.inl he

theorem tagPath_tq (p : BParams t) (rec : AliceRec t) (s : PQState t) (hs : TQ s) (z)
    (hz : z ∈ support ((tagPath o keysMode p rec).run s)) :
    TQ z.2 ∧ cq z.2 ≤ cq s + 1 ∧ z.2.keyed = s.keyed := by
  unfold tagPath at hz
  rcases hb : bobDH o p with _ | dB <;> simp only [hb] at hz
  · simp at hz; subst hz; exact ⟨hs, Nat.le_succ _, rfl⟩
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind, support_bind, Set.mem_iUnion,
      exists_prop] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨ht, hq, hk, hg⟩ := kdf_tq o keysMode dB rec.ss _ y hy
    have hy2 : z.2 = y.2 := by
      rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz <;> simp at hz <;> subst hz <;> rfl
    rw [hy2]
    simp only at hq hk hg
    refine ⟨fun e he => ?_, ?_, hk⟩
    · rw [hq]
      rcases ht e he with he | he
      · exact List.mem_append_left _ (hs e he)
      · rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · unfold cq; rw [hq, hg]; simp; omega

theorem offPath_tq (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool) (s : PQState t) (z)
    (hz : z ∈ support ((offPath o p ss? noRec).run s)) :
    z.2.queried = s.queried ∧ z.2.table = s.table ∧ z.2.tgt = s.tgt ∧
      z.2.keyed.length ≤ s.keyed.length + 1 := by
  obtain ⟨-, -, h3, -, -, -, h7, h8, -⟩ := offPath_mem o p ss? noRec s z hz
  refine ⟨h7, h8, h3, ?_⟩
  unfold offPath at hz
  rcases ss? with e | v
  · simp only [StateT.run_bind, StateT.run_pure, pure_bind] at hz
    rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩ <;>
      simp only [hb] at hz
    · simp at hz; subst hz; simp
    · cases noRec
      · simp at hz; subst hz; simp
      · simp [StateT.run_bind, StateT.run_modify] at hz; subst hz; simp
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩ <;>
      simp only [hb] at hz
    · simp at hz; subst hz; simp
    · cases noRec
      · simp at hz; subst hz; simp
      · simp [StateT.run_bind, StateT.run_modify] at hz; subst hz; simp


variable {Msg : Type} [DecidableEq Msg] in
theorem tFire_tq (uk' : AliceLT t Msg) (B : Bundle t) (y : EC t × t.Bytes × t.CT × GIn t)
    (v : t.Bytes) (s : PQState t) (hs : TQ s) (z)
    (hz : z ∈ support ((tFire o prm keysMode uk' B y v).run s)) :
    TQ z.2 ∧ z.2.queried = s.queried ++ [y.2.2.2] ∧ z.2.tgt.isSome ∧ z.2.keyed = s.keyed := by
  have htg := tFire_tgt o prm keysMode uk' B y v s z hz
  unfold tFire at hz
  simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
  obtain ⟨w, hw, hz⟩ := support_bind_exists hz
  obtain ⟨ht, hq, hk, -⟩ := kdf_tq o keysMode y.2.2.2 v _ w hw
  have hz2 : z.2.queried = w.2.queried ∧ z.2.table = w.2.table ∧ z.2.keyed = w.2.keyed := by
    rcases hw1 : w.1 with _ | ks <;> simp only [hw1] at hz
    · simp at hz; subst hz; exact ⟨rfl, rfl, rfl⟩
    · split at hz
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz; exact ⟨rfl, rfl, rfl⟩
      · simp at hz; subst hz; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3⟩ := hz2
  simp only at hq hk
  refine ⟨fun e he => ?_, by rw [e1, hq], by rw [htg]; rfl, by rw [e3, hk]⟩
  rw [e2] at he
  rw [e1, hq]
  rcases ht e he with he | he
  · exact List.mem_append_left _ (hs e he)
  · rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _)

variable {Msg C : Type} [DecidableEq Msg] [DecidableEq C]
  (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ) (gi rt : Bool)
  (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t)

theorem bobKeys_tq (tk' : BobLT t) (sess : BobSession t) (hh : Bool) (wi : Wire t)
    (s : PQState t) (hs : TQ s) (y)
    (hy : y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk).bobKeys tk'
      sess hh wi).run s)) :
    TQ y.2 ∧ cq y.2 ≤ cq s + 1 ∧ y.2.keyed.length ≤ s.keyed.length + 1 := by
  simp only [pqCore] at hy
  rcases hp : bobPrefix o prm tk' sess wi with _ | _ | p <;> simp only [hp] at hy
  · simp at hy; subst hy; exact ⟨hs, Nat.le_succ _, Nat.le_succ _⟩
  · simp at hy; subst hy; exact ⟨hs, Nat.le_succ _, Nat.le_succ _⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hy
  · obtain ⟨h1, h2, h3, h4⟩ := offPath_tq o p _ _ s y hy
    refine ⟨fun e he => ?_, ?_, h4⟩
    · rw [h1]; rw [h2] at he; exact hs e he
    · unfold cq; rw [h1, h3]; omega
  · obtain ⟨h1, h2, h3⟩ := tagPath_tq o keysMode p rec s hs y hy
    exact ⟨h1, h2, by rw [h3]; omega⟩

theorem bob_step_tq (st : BobState t Bool (Tag t)) (w : UMsg t C) (s : PQState t) (hs : TQ s) (z)
    (hz : z ∈ support (((recipient prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk
      tk)).step st w).run s)) :
    TQ z.2 ∧ cq z.2 ≤ cq s + 1 ∧ z.2.keyed.length ≤ s.keyed.length + 1 := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     simp at hz; subst hz; exact ⟨hs, Nat.le_succ _, Nat.le_succ _⟩)
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  have hY := bobKeys_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk tk₀ sess₀ hh₀ wi s hs y
    hy
  rcases hy1 : y.1 with _ | ⟨bv', g'⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact hY
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m' <;> simp only [hd] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact hY
  rw [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  change z ∈ support (pure (_, y.2) : ProbComp _) at hz
  obtain rfl := (mem_support_pure_iff _ _).1 hz
  exact hY

theorem alice_hook_tq (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) (hs : TQ s)
    (htg : s.tgt = none) (y)
    (hy : y ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk).alice uk'
      B).run s)) :
    TQ y.2 ∧ cq y.2 ≤ cq s ∧ y.2.keyed = s.keyed := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
  by_cases hg : guardT o prm kind gs gi tk uk' B s = true
  · rw [if_pos hg, tPath_dec] at hy
    obtain ⟨r, hr, hy⟩ := support_bind_exists hy
    rcases r with r | y'
    · simp only [Sum.elim_inl, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rw [tPre_inl o uk' B s _ hr]
      exact ⟨hs, le_refl _, rfl⟩
    · simp only [Sum.elim_inr] at hy
      obtain ⟨v, -, hy⟩ := support_bind_exists hy
      obtain ⟨h1, h2, h3, h4⟩ := tFire_tq o prm keysMode uk' B y' v s hs y hy
      refine ⟨h1, ?_, h4⟩
      unfold cq
      rw [h2, htg, if_neg (Option.isSome_iff_ne_none.1 h3)]
      simp
  · rw [if_neg hg] at hy
    rcases fbPath_mem o prm uk' B s y hy with ⟨-, h2⟩ | ⟨key, enc, av, rec, -, -, rfl⟩
    · rw [h2]; exact ⟨hs, le_refl _, rfl⟩
    · exact ⟨hs, le_refl _, rfl⟩

/-- **The counts along a step** of a per-slot or slot-free world, from a state where Alice in
`start` has no target record. -/
theorem flat_tq (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk)) ×
      PQState t) (hx : TQ x.2)
    (hst : ∀ uk', (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk' → x.2.tgt = none)
    (z) (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi
      rt pin uk tk) tk) q).run x)) :
    TQ z.2.2 ∧ cq z.2.2 ≤ cq x.2 + (if AKE.UAKE.IsStepQuery q then 1 else 0) ∧
      z.2.2.keyed.length ≤ x.2.keyed.length + (if AKE.UAKE.IsStepQuery q then 1 else 0) := by
  rcases flat_mem _ tk q x.1 x.2 z hz with h | ⟨hq, a, ha, h⟩ | ⟨sid, w, ts, hq, -, a, ha, h⟩ |
    ⟨w, hq, hd, a, ha, h⟩
  · rw [h]; exact ⟨hx, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · rw [h]
    rcases init_mem o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk x.2 a ha with
      ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact ⟨hx, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · rw [h2]; exact ⟨hx, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · rw [h, hq]
    obtain ⟨h1, h2, h3⟩ := bob_step_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk
        _ w x.2 hx
      a ha
    simp only [AKE.UAKE.IsStepQuery, ↓reduceIte]
    exact ⟨h1, h2, h3⟩
  · rw [h, hq]
    have hns : ¬AKE.UAKE.IsStepQuery (Sum.inr (AKE.UAKE.Op.stepChallenge w) :
        ℕ ⊕ AKE.UAKE.Op (UMsg t C)) := by simp [AKE.UAKE.IsStepQuery]
    simp only [hns, ↓reduceIte, add_zero]
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk _ w x.2 a ha with
      ⟨-, h2⟩ | ⟨uk', B, y, hs', -, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h2⟩
    · rw [h2]; exact ⟨hx, le_refl _, le_refl _⟩
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      rw [hya]
      obtain ⟨h1, h2, h3⟩ := alice_hook_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk uk' B
        x.2 hx (hst uk' hs') y hy
      exact ⟨h1, h2, by rw [h3]⟩
    · rw [h2]; exact ⟨hx, le_refl _, le_refl _⟩


/-- **The counts of a run** of a per-slot or slot-free world, for an adversary within `β`. -/
theorem run_counts
    (inv : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin uk tk)) ×
      PQState t → Prop)
    (hinv : ∀ q x, inv x → ∀ z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind
      keysMode ed gs gi rt pin uk tk) tk) q).run x), inv z.2)
    (h₀ : inv (initE uk, PQState.init t)) (hdone : ∀ x, inv x → inv (doneE x.1, x.2))
    (hst : ∀ x, inv x → ∀ uk', (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk' →
      x.2.tgt = none)
    {St : Type} (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (n₁ n₂ : ℕ) (hch : ch.IsQueryBoundP AKE.UAKE.IsStepQuery n₁)
    (hpo : ∀ a k, (po a k).IsQueryBoundP AKE.UAKE.IsStepQuery n₂) (r)
    (hr : r ∈ support (runH (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi rt
        pin uk tk)
      uk tk ch po)) :
    TQ r.sPo.2 ∧ cq r.sPo.2 ≤ 1 + n₁ + n₂ ∧ r.sPo.2.keyed.length ≤ n₁ + n₂ := by
  let I := fun x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rt pin
    uk tk)) × PQState t => inv x ∧ TQ x.2
  have hI : ∀ q x, I x → ∀ z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind
      keysMode ed gs gi rt pin uk tk) tk) q).run x), I z.2 := fun q x hx z hz =>
    ⟨hinv q x hx.1 z hz, (flat_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk q x hx.2
      (hst x hx.1) z hz).1⟩
  have hI0 : I (initE uk, PQState.init t) := ⟨h₀, fun e he => by simp [PQState.init] at he⟩
  obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
  have hzI : I z.2 := simulateQ_run_preserves_inv_of_query _ I hI ch _ hI0 z hz
  have hdI : I (doneE z.2.1, z.2.2) := ⟨hdone _ hzI.1, hzI.2⟩
  have hwI : I w.2 := simulateQ_run_preserves_inv_of_query _ I hI _ _ hdI w hw
  have c1 := counter_le_inv _ AKE.UAKE.IsStepQuery (fun x => cq x.2) I hI (fun q x hx z hz =>
    (flat_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk q x hx.2 (hst x hx.1) z hz).2.1)
    ch n₁ hch _ hI0 z hz
  have c2 := counter_le_inv _ AKE.UAKE.IsStepQuery (fun x => cq x.2) I hI (fun q x hx z hz =>
    (flat_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk q x hx.2 (hst x hx.1) z hz).2.1)
    _ n₂ (hpo _ _) _ hdI w hw
  have k1 := counter_le_inv _ AKE.UAKE.IsStepQuery (fun x => x.2.keyed.length) I hI
    (fun q x hx z hz =>
      (flat_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk q x hx.2 (hst x hx.1) z hz).2.2)
    ch n₁ hch _ hI0 z hz
  have k2 := counter_le_inv _ AKE.UAKE.IsStepQuery (fun x => x.2.keyed.length) I hI
    (fun q x hx z hz =>
      (flat_tq o prm hasOPK kind keysMode ae ed gs gi rt pin uk tk q x hx.2 (hst x hx.1) z hz).2.2)
    _ n₂ (hpo _ _) _ hdI w hw
  rw [hw1]
  refine ⟨hwI.2, ?_, ?_⟩
  · have : cq (PQState.init t) = 1 := by simp [cq, PQState.init]
    simp only [this] at c1
    simp only at c2
    omega
  · simp only [PQState.init, List.length_nil, zero_add] at k1
    simp only at k2
    omega

end Count


theorem pe_bind_le {α : Type} (mx : ProbComp α) (F : α → ProbComp Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (F a) ≤ ε) : prEvent (mx >>= F) ≤ ε := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete]
  calc ∫⁻ a, prEvent (F a) ∂𝒟[mx] ≤ ∫⁻ _, ε ∂𝒟[mx] :=
        MeasureTheory.lintegral_mono_ae (ae_evalDist_of_forall_mem_support mx h)
    _ ≤ ε := by
        rw [MeasureTheory.lintegral_const, ← prEvent_true_eq_evalDist_apply_univ,
          prEvent_true_eq_one, mul_one]

section Fresh

variable {t : Types} [SampleableType t.Key] [Fintype t.Key]

/-- A uniform draw pinned to one value has the reciprocal mass of the sample space. -/
theorem pe_unif_pin {K : Type} [SampleableType K] [Fintype K] (F : K → ProbComp Prop) (a : K)
    (h : ∀ r, r ≠ a → prEvent (F r) = 0) (b : ℝ≥0∞) (hb : prEvent (F a) ≤ b) :
    prEvent (($ᵗ K) >>= F) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * b := by
  classical
  let _ : MeasurableSpace K := ⊤
  rw [prEvent_bind_of_discrete, MeasureTheory.lintegral_fintype,
    Finset.sum_eq_single a (fun r _ hr => by rw [h r hr, zero_mul]) (fun h' => absurd
      (Finset.mem_univ a) h'), SampleableType.evalDist_uniformSample_singleton, mul_comm]
  gcongr

/-- A draw of ideal keys hits fixed keys with mass at most `|t.Key|⁻³`. -/
theorem keysDist_eq_le (ks : Keys t) :
    Pr{let y ← keysDist t}[y = ks] ≤ ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 := by
  classical
  unfold keysDist
  simp only [map_bind, map_pure]
  refine le_trans (pe_unif_pin _ ks.root (fun r hr => ?_)
    ((Fintype.card t.Key : ℝ≥0∞)⁻¹ * (Fintype.card t.Key : ℝ≥0∞)⁻¹) ?_) (le_of_eq (by ring))
  · refine pe_zero _ _ fun c => pe_zero _ _ fun p => ?_
    simp only [prEvent_pure_prop]
    rw [if_neg]
    intro he
    exact hr (congrArg Keys.root he)
  refine le_trans (pe_unif_pin _ ks.chain (fun c hc => ?_) ((Fintype.card t.Key : ℝ≥0∞)⁻¹ * 1) ?_)
    (le_of_eq (by ring))
  · refine pe_zero _ _ fun p => ?_
    simp only [prEvent_pure_prop]
    rw [if_neg]
    intro he
    exact hc (congrArg Keys.chain he)
  refine (pe_unif_pin _ ks.pqr (fun p hp => ?_) 1 ?_)
  · rw [prEvent_pure_prop, if_neg]
    intro he
    exact hp (congrArg Keys.pqr he)
  · exact prEvent_le_one _


/-- **Union bound on a fresh draw**: the draw of ideal keys equals one of the derivations of a
list of secrets with mass at most the length of the list times `|t.Key|⁻³`. -/
theorem any_draw_le (d : t.Bytes → Ans t (Keys t)) (l : List t.Bytes)
    (P : Keys t → Prop) (hP : ∀ y, P y ↔ ∃ v ∈ l, d v = .ok y) :
    Pr{let y ← keysDist t}[P y] ≤ l.length * ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 := by
  induction l generalizing P with
  | nil =>
    rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun y _ hy => by simpa using (hP y).1 hy]
    exact bot_le
  | cons v l ih =>
    have h1 : Pr{let y ← keysDist t}[P y] ≤
        Pr{let y ← keysDist t}[d v = .ok y] + Pr{let y ← keysDist t}[∃ w ∈ l, d w = .ok y] :=
      (prEvent_mono_of_support _ _ _ fun y _ hy => by
        obtain ⟨w, hw, hd⟩ := (hP y).1 hy
        rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hd
        · exact Or.inr ⟨w, hw, hd⟩).trans (prEvent_or_le _ _ _)
    refine h1.trans ?_
    have h2 : Pr{let y ← keysDist t}[d v = .ok y] ≤ ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 := by
      rcases hdv : d v with e | ks
      · rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun y _ hy => by cases hy]
        exact bot_le
      · refine le_trans (le_of_eq (prEvent_congr _ _ _ fun y => ?_)) (keysDist_eq_le ks)
        exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩
    have h3 := ih (fun y => ∃ w ∈ l, d w = .ok y) fun y => Iff.rfl
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc _ ≤ ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 + l.length * ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 :=
          add_le_add h2 h3
      _ = _ := by ring

end Fresh

section HitProj

variable {t : Types} {Msg C : Type} {valid : EC t → Prop} {shape : PQ t → Prop}
  {cipher : t.CT → Prop}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (good : t.Bytes → Prop)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- **The per-slot projection of a run of the PRF reduction with a final step**: the run of the
PRF reduction under `GenPRF` followed by a final step reading its last state is the run of the
per-slot world followed by the final step on the projected state. -/
theorem hitProj (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k)) (k : κ) (real : Bool)
    (i : ℕ) (pk : t.PK) (sk : t.SK)
    (hpk : (pk, sk) ∈ support o.pqKeys) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik)
    (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (fin : RedState t → List (GIn t × Keys t) → ProbComp Bool) :
    Pr{let w ← run2 (compI (prm := prm) (gprfImpl o good enc k real)
          (prfHooks o ae prm msg hasOPK kind pk sk i uk tk) tk)
          ((initE uk, RedState.initFor kind), [])
          (fun x => ((doneE x.1.1, x.1.2), x.2)) (fun x => keyOf x.1.1) ch po
       let b ← fin w.sPo.1.2 w.sPo.2}[b = true] =
      Pr{let r ← runH (prm := prm) (H1 o ae prm hasOPK kind (!real) (edP enc k real) i false
            (some (pk, sk)) uk tk) uk tk ch po
         let b ← fin (redP kind pk i r.sPo.2).1 (redP kind pk i r.sPo.2).2}[b = true] := by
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
  rw [← pe_bind_eqd hD, bind_map_left]
  rfl


/-- The Kyber key of a successful target attempt in the per-slot world of the opening `i` is the
public half of its slot pair. -/
theorem gate_pk {keysMode : Bool} {ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes} {i : ℕ}
    {pk : t.PK} {sk : t.SK} {rt : Bool} {uk : AliceLT t Msg} {tk : BobLT t}
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (x : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind keysMode ed i rt (some (pk, sk)) uk
      tk)) × PQState t)
    (hx : HInv o ae prm hasOPK kind keysMode ed (some i) true rt (some (pk, sk)) uk tk true x)
    (dA : GIn t) (hd : x.2.dhA = some dA) :
    ∃ rec g, x.2.log.alice = some rec ∧ x.2.tgt = some g ∧ rec.pk = pk ∧
      g.eff ∈ support (ed none g.raw) := by
  obtain ⟨rec, g, hrec, hg, -, -, -, hgate, -⟩ := hx.target dA hd
  refine ⟨rec, g, hrec, hg, ?_, hx.eff g hg⟩
  have hgr := hgate rfl
  simp only [Option.getD_some] at hgr
  revert hgr
  rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
  · intro hgr
    unfold GateRec at hgr
    simp only [hk] at hgr
    have hm := firstPub_mem hgr
    exact ((hx.pub i rec.pk hm).2.2.1 hk i (pk, sk) rfl rfl rfl).symm ▸ rfl
  · intro hgr
    unfold GateRec at hgr
    simp only [hk] at hgr
    obtain ⟨σ, hσ⟩ := hlr hk
    simp only [kyberPublished, hσ, Option.any_some, decide_eq_true_eq] at hgr
    exact hgr.symm

/-- **The final step of `prfHitRed` in the real world succeeds on `HIT`**: on a run of the
per-slot world with the real secret `enc k` whose target attempt fired at the opening `i`, an
off-target decapsulation of her secret under her key gives a matching derivation at the fresh
input. -/
theorem fin_real_hit (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (freshIn : List (GIn t) → GIn t) (n : ℕ)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ n + 1 → goodIn good (freshIn L) ∧ freshIn L ∉ L)
    (k : κ) (i : ℕ) (pk : t.PK) (sk : t.SK) {uk : AliceLT t Msg} {tk : BobLT t}
    (hlr : kind = .lastResort → ∃ σ, tk.lr = some ((pk, sk), σ))
    (x : AKE.UAKE.Env (uakeSim prm (H1 o ae prm hasOPK kind false (edP enc k true) i false
      (some (pk, sk)) uk tk)) × PQState t)
    (hx : HInv o ae prm hasOPK kind false (edP enc k true) (some i) true false (some (pk, sk)) uk tk
      true x) (hq : x.2.queried.length ≤ n + 1)
    (hT : TFired x.2) (hH : HIT x.2) :
    finH o freshIn (gprfImpl o good enc k true) (redP kind pk i x.2).1 (redP kind pk i x.2).2 =
      pure true := by
  obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hT
  obtain ⟨rec, g, hrec, hg, hpk, heff⟩ := gate_pk o ae prm hasOPK kind hlr x hx dA hd
  rw [edP_none] at heff
  simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at heff
  obtain ⟨rec', hrec', g', hg', hk⟩ := hH
  rw [hrec] at hrec'; cases hrec'
  rw [hg] at hg'; cases hg'
  rw [hpk, heff] at hk
  obtain ⟨hgood, -⟩ := hFreshIn x.2.queried hq
  obtain ⟨y, hy, -⟩ := h.deriveReturns _ _ _ _ (enc k) hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
    (hEnc k)
  unfold finH
  have hdA : (redP kind pk i x.2).1.dhA.isSome = true := by simp [redP, hd]
  simp only [hdA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [redP, gprfImpl, hgood, ↓reduceIte, StateT.run_pure, hy, Except.toOption,
    map_pure]
  congr 1
  simp only [hitOut, List.any_eq_true, decide_eq_true_eq, List.mem_map, List.mem_filter]
  exact ⟨enc k, ⟨(pk, enc k), ⟨hk, by simp⟩, rfl⟩, hy⟩


/-- **`GenPRF` for `prfHitRed`, averaged over the guessed opening.** -/
theorem hitExp_avg (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (real : Bool) (hN : mult kind β ≠ 0) :
    Pr{let b ← GenPRFExp o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) real}[
        b = true] =
      ((mult kind β : ℝ≥0∞))⁻¹ * ∑ i ∈ Finset.range (mult kind β),
        Pr{let k ← ($ᵗ κ); let p ← o.pqKeys
           let b ← prfHitRun o ae prm msg hasOPK kind freshIn A (gprfImpl o good enc k real) p.1 p.2
             i}[b = true] := by
  have h1 : GenPRFExp o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) real = (do
      let k ← ($ᵗ κ)
      let i ← ((fun i => i.val) <$> $[0..mult kind β - 1] : ProbComp ℕ)
      let p ← o.pqKeys
      prfHitRun o ae prm msg hasOPK kind freshIn A (gprfImpl o good enc k real) p.1 p.2 i) := by
    unfold GenPRFExp
    refine bind_congr fun k => ?_
    have := prfHitRed_run o ae prm msg hasOPK kind freshIn A β (gprfImpl o good enc k real)
    rw [if_neg hN] at this
    rw [← this]
    rfl
  rw [h1]
  simp only [map_bind]
  rw [prEvent_bind_bind_swap]
  have := prEvent_uniformSlot_eq_avg (mult kind β) (Nat.pos_of_ne_zero hN)
    (fun i => do
      let k ← ($ᵗ κ)
      let p ← o.pqKeys
      prfHitRun o ae prm msg hasOPK kind freshIn A (gprfImpl o good enc k real) p.1 p.2 i)
    (fun b => b = true)
  simp only [map_bind] at this
  rw [← this]


theorem pe_mono_fin {α : Type} (mx : ProbComp α) (E : α → Prop) (fin : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, E a → fin a = pure true) :
    Pr{let a ← mx; let _c ← ($ᵗ Bool)}[E a] ≤ Pr{let a ← mx; let b ← fin a}[b = true] := by
  rw [pe_drop_coin]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  refine prEvent_bind_mono_of_support _ _ _ fun a ha => ?_
  classical
  rw [prEvent_pure_prop]
  split_ifs with hE
  · rw [h a ha hE]; simp
  · exact bot_le

/-- **One slot of `prfHitRed`, real world**: `HIT` on a successful target attempt at the opening
`i` in the slot-free world with the real secret `enc k` is a win of `prfHitRed` with that slot. -/
theorem hit_slot_real (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L)
    (k : κ) (i : ℕ) (hi : kind = .lastResort → i = 0) :
    Pr{let s ← uakeSetup o msg kind
       let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edP enc k true) s.1 s.2) s.1 s.2
         (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧ HIT r.sPo.2] ≤
      Pr{let p ← o.pqKeys
         let b ← prfHitRun o ae prm msg hasOPK kind freshIn A (gprfImpl o good enc k true) p.1 p.2
           i}[b = true] := by
  rw [← slot_assemble o ae prm msg hasOPK kind valid shape good cipher h false (edP enc k true)
    (edP_good good enc hEnc k true) false A i (fun _ _ r _ => HIT r.sPo.2)]
  refine prEvent_bind_mono_of_support _ _ _ fun p hp => ?_
  simp only [prfHitRun, map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun ikA hikA => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun ikB hikB => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun spk hspk => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun σspk _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun lr hlr => ?_
  obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind p.1 p.2 ikB lr hlr
  have hlr' : ∀ pq σ, lr = some (pq, σ) → pq ∈ support o.pqKeys := by
    intro pq σ hl
    rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
    · rw [hlr2 hk] at hl; cases hl
    · obtain ⟨σ', hσ⟩ := hlr1 hk
      rw [hσ] at hl
      cases hl
      exact hp
  have e := hitProj o ae prm msg hasOPK kind good enc (valid := valid) (shape := shape)
    (cipher := cipher) h hEnc k true i p.1 p.2 hp ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
    (h.ecValid ikA hikA) (h.ecValid ikB hikB) (h.ecValid spk hspk)
    (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post (finH o freshIn (gprfImpl o good enc k true))
  refine le_of_le_of_eq (pe_mono_fin _ _ _ fun r hr hE => ?_) e.symm
  have hgr : (true = true → true = true) := fun _ => rfl
  obtain ⟨-, -, hI⟩ := h1_gate o ae prm hasOPK kind false (edP enc k true) i false
    ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ valid shape good cipher h (h.ecValid ikA hikA) hlr'
    hlr2 (edP_good good enc hEnc k true) hi (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post p hp r hr
  obtain ⟨-, hq, -⟩ := run_counts o prm hasOPK kind false ae (edP enc k true) (some i) true false
    (some p) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
    (HInv o ae prm hasOPK kind false (edP enc k true) (some i) true false (some p)
      ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ true)
    (fun q x hx z hz => hinv_step valid shape good cipher h (h.ecValid ikA hikA) hlr' hlr2 hgr
      (fun p' hp' => by cases hp'; exact hp) (edP_good good enc hEnc k true) q x hx z hz)
    hinv_init (fun x hx => hx.done) (fun x hx uk' hs => (hx.start uk' hs).2.2.2)
    (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post β.ch.steps β.po.steps
    (hβ.1 _ _).2.1 (fun a k' => (hβ.2 a k').2.1) r hr
  have hq' : r.sPo.2.queried.length ≤ β.ch.steps + β.po.steps + 1 := by
    unfold cq at hq; omega
  exact fin_real_hit o ae prm hasOPK kind good enc h hEnc freshIn (β.ch.steps + β.po.steps)
    hFreshIn k i p.1 p.2 (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) r.sPo hI hq'
    hE.1.1 hE.2


/-- **`prfHitRed`, real world**: `HIT` on a successful target attempt in the world with an
independent effective secret is at most `N` times the probability that `prfHitRed` wins the real
`GenPRF` game. -/
theorem hit_real (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    Pr{let s ← uakeSetup o msg kind
       let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist enc)) s.1 s.2) s.1 s.2
         (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧ HIT r.sPo.2] ≤
      (mult kind β : ℝ≥0∞) *
        Pr{let b ← GenPRFExp o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) true}[
          b = true] := by
  have hdef : Pr{let s ← uakeSetup o msg kind
                 let c ← ($ᵗ Bool)
                 let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edS (ssDist
                     enc)) s.1 s.2)
                   s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧ HIT r.sPo.2] =
      Pr{let k ← ($ᵗ κ)
         let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edP enc k true) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧ HIT r.sPo.2] := by
    symm
    rw [prEvent_bind_bind_swap]
    refine pe_congr _ _ _ fun s => ?_
    rw [prEvent_bind_bind_swap]
    refine pe_congr _ _ _ fun c => ?_
    exact defer_key_gen o ae prm hasOPK kind enc s.1 s.2 (A.challenge s.1 none) A.post
      (fun _ r => TFired r.sPo.2 ∧ HIT r.sPo.2) (fun r => TFired r.sPo.2 ∧ HIT r.sPo.2)
      (fun _ _ => Iff.rfl)
  rw [hdef]
  have hg : ∀ k : κ, ∑ i ∈ Finset.range (mult kind β),
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edP enc k true) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[GFired kind i r.sPo.2 ∧ HIT r.sPo.2] =
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind false (edP enc k true) s.1 s.2) s.1 s.2
           (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧ HIT r.sPo.2] := by
    intro k
    have := gate_full o ae prm msg hasOPK kind valid shape good cipher h false (edP enc k true)
      (edP_good good enc hEnc k true) A β hβ (fun _ _ r _ => HIT r.sPo.2)
    beta_reduce at this
    exact this
  rw [← pe_bind_sum _ _ _ _ fun k _ => hg k]
  by_cases hN : mult kind β = 0
  · rw [hN]; simp
  rw [hitExp_avg o ae prm msg hasOPK kind good enc freshIn A β true hN, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _), one_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun k _ => ?_
  exact hit_slot_real o ae prm msg hasOPK kind good enc valid shape cipher h hEnc freshIn A β hβ
    hFreshIn k i fun hk => by
      rw [Finset.mem_range] at hi
      subst hk
      simpa [mult] using hi


/-- **The final step of `prfHitRed` in the ideal world**: from a state whose table keys were all
queried, with at most `n + 1` queries and `n` keyed secrets, the answer at the fresh input is a
fresh draw, which some keyed secret derives with mass at most `n · |t.Key|⁻³`. -/
theorem fin_ideal_le [Fintype t.Key] (freshIn : List (GIn t) → GIn t) (n : ℕ)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ n + 1 → goodIn good (freshIn L) ∧ freshIn L ∉ L)
    (k : κ) (i : ℕ) (pk : t.PK) (x : PQState t) (hTQ : TQ x) (hq : x.queried.length ≤ n + 1)
    (hk : x.keyed.length ≤ n) :
    Pr{let b ← finH o freshIn (gprfImpl o good enc k false) (redP kind pk i x).1
        (redP kind pk i x).2}[b = true] ≤ n * ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 := by
  classical
  unfold finH
  by_cases hd : (redP kind pk i x).1.dhA.isSome = true
  swap
  · rw [if_pos (by simpa using hd)]
    simp
  rw [if_neg (by simp [hd])]
  obtain ⟨hgood, hfresh⟩ := hFreshIn x.queried hq
  have hq' : (redP kind pk i x).1.queried = x.queried := rfl
  have ht : (redP kind pk i x).2 = x.table := rfl
  rw [hq', ht]
  have hlook : x.table.lookup (freshIn x.queried) = none := by
    rw [List.lookup_eq_none_iff]
    intro e he
    simp only [bne_iff_ne, ne_eq]
    intro hfe
    exact hfresh (hfe ▸ hTQ e he)
  simp only [gprfImpl, hgood, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get,
    pure_bind, hlook, StateT.run_set]
  simp only [map_bind, map_pure, bind_pure_comp, Hybrids.liftM_run_st, StateT.run_pure,
    bind_map_left]
  have hl' : (redP kind pk i x).1.hits.length ≤ n := by
    have h1 : (redP kind pk i x).1.hits.length ≤ x.keyed.length := by
      simp only [redP, List.length_map]
      exact List.length_filter_le _ _
    exact h1.trans hk
  have hl : ((redP kind pk i x).1.hits.length : ℝ≥0∞) ≤ n := by exact_mod_cast hl'
  simp only [Functor.map_map, prEvent_map]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl bot_le)
  refine le_trans (le_of_eq ?_) (any_draw_le (fun v => o.derive (freshIn x.queried).1
    (freshIn x.queried).2.1 (freshIn x.queried).2.2.1 (freshIn x.queried).2.2.2 v)
    (redP kind pk i x).1.hits (fun y => hitOut o freshIn (redP kind pk i x).1 (some y) = true)
    fun y => ?_)
  · simp only [map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hitOut, List.any_eq_true, decide_eq_true_eq]
    rfl


/-- **`prfHitRed`, ideal world**: the probability that `prfHitRed` wins the ideal `GenPRF` game is
at most `(β.ch.steps + β.po.steps) / |t.Key|³`. -/
theorem hit_ideal_le [Fintype t.Key] (valid : EC t → Prop) (shape : PQ t → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    Pr{let b ← GenPRFExp o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) false}[
        b = true] ≤
      ((β.ch.steps + β.po.steps : ℕ) : ℝ≥0∞) * ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 := by
  set n := β.ch.steps + β.po.steps
  set q := (n : ℝ≥0∞) * ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3
  by_cases hN : mult kind β = 0
  · have : GenPRFExp o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) false =
        ($ᵗ κ) >>= fun _ => pure false := by
      unfold GenPRFExp
      refine bind_congr fun k => ?_
      have := prfHitRed_run o ae prm msg hasOPK kind freshIn A β (gprfImpl o good enc k false)
      rw [if_pos hN] at this
      rw [← this]
      rfl
    rw [this]
    simp
  rw [hitExp_avg o ae prm msg hasOPK kind good enc freshIn A β false hN]
  have hs : ∀ i ∈ Finset.range (mult kind β),
      Pr{let k ← ($ᵗ κ); let p ← o.pqKeys
         let b ← prfHitRun o ae prm msg hasOPK kind freshIn A (gprfImpl o good enc k false) p.1 p.2
           i}[b = true] ≤ q := by
    intro i hi
    have hi' : kind = .lastResort → i = 0 := fun hk => by
      rw [Finset.mem_range] at hi
      subst hk
      simpa [mult] using hi
    refine pe_bind_le _ _ _ fun k _ => pe_bind_le _ _ _ fun p hp => ?_
    simp only [prfHitRun, map_bind]
    refine pe_bind_le _ _ _ fun ikA hikA => pe_bind_le _ _ _ fun ikB hikB => ?_
    refine pe_bind_le _ _ _ fun spk hspk => pe_bind_le _ _ _ fun σspk _ => ?_
    refine pe_bind_le _ _ _ fun lr hlr => ?_
    obtain ⟨hlr1, hlr2⟩ := lrRed_mem o kind p.1 p.2 ikB lr hlr
    have hlr' : ∀ pq σ, lr = some (pq, σ) → pq ∈ support o.pqKeys := by
      intro pq σ hl
      rcases (show kind = .oneTime ∨ kind = .lastResort by cases kind <;> simp) with hk | hk
      · rw [hlr2 hk] at hl; cases hl
      · obtain ⟨σ', hσ⟩ := hlr1 hk
        rw [hσ] at hl
        cases hl
        exact hp
    have e := hitProj o ae prm msg hasOPK kind good enc (valid := valid) (shape := shape)
      (cipher := cipher) h hEnc k false i p.1 p.2 hp ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
      (h.ecValid ikA hikA) (h.ecValid ikB hikB) (h.ecValid spk hspk)
      (fun hk => by obtain ⟨σ, hσ⟩ := hlr1 hk; exact ⟨σ, hσ⟩) hlr2
      (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post (finH o freshIn (gprfImpl o good enc k false))
    simp only [map_eq_bind_pure_comp, Function.comp_def] at e ⊢
    rw [e]
    refine pe_bind_le _ _ _ fun r hr => ?_
    have hgr : (true = true → true = true) := fun _ => rfl
    obtain ⟨hTQ, hq, hk⟩ := run_counts o prm hasOPK kind true ae (edP enc k false) (some i) true
      false (some p) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩
      (HInv o ae prm hasOPK kind true (edP enc k false) (some i) true false (some p)
        ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σspk, lr⟩ true)
      (fun q x hx z hz => hinv_step valid shape good cipher h (h.ecValid ikA hikA) hlr' hlr2 hgr
        (fun p' hp' => by cases hp'; exact hp) (edP_good good enc hEnc k false) q x hx z hz)
      hinv_init (fun x hx => hx.done) (fun x hx uk' hs => (hx.start uk' hs).2.2.2)
      (A.challenge ⟨ikA, ikB.1, msg⟩ none) A.post β.ch.steps β.po.steps
      (hβ.1 _ _).2.1 (fun a k' => (hβ.2 a k').2.1) r hr
    have hq' : r.sPo.2.queried.length ≤ n + 1 := by unfold cq at hq; omega
    have := fin_ideal_le o kind good enc freshIn n hFreshIn k i p.1 r.sPo.2 hTQ hq' hk
    simp only [map_eq_bind_pure_comp, Function.comp_def] at this
    exact this
  calc _ ≤ ((mult kind β : ℝ≥0∞))⁻¹ * ∑ i ∈ Finset.range (mult kind β), q :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs) bot_le
    _ = q := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _), one_mul]


/-- The ideal-world bound of `prfHitRed` as a real number. -/
theorem hit_ideal [Fintype t.Key] (valid : EC t → Prop) (shape : PQ t → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hEnc : ∀ k, good (enc k))
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    (Pr{let b ← GenPRFExp o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β) false}[
      b = true]).toReal ≤ (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3 := by
  have := hit_ideal_le o ae prm msg hasOPK kind good enc valid shape cipher h hEnc A β hβ freshIn
    hFreshIn
  have hne : ((β.ch.steps + β.po.steps : ℕ) : ℝ≥0∞) * ((Fintype.card t.Key : ℝ≥0∞)⁻¹) ^ 3 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2
      (by exact_mod_cast Fintype.card_ne_zero)))
  refine (ENNReal.toReal_mono hne this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv, inv_pow]
  push_cast
  ring

end HitProj

end

end PQ.Hit

end Protocols.Models.PQXDHGen.UAKE
