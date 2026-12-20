/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Hit

/-!
# The terminal bounds of the slot-free worlds

* The forgery terminal (`forge_terminal`): in the slot-free world with ideal keys, a forgery on
  the tag of the target path is a win of the INT-CTXT game with a decryption oracle for the
  post-quantum ratchet key of Alice's target attempt, played by `aeRed₅`.
* The indistinguishability terminal (`indist_terminal`): in the slot-free world with ideal keys,
  the root of Alice's keys on the target path is symbolic (`PQ.Token`): the centred score, gated on
  the target path, is at most the probability of a session of Bob that completes on Alice's tag
  with other associated data, and that event is a win of the INT-CTXT game with a decryption
  oracle for the chain key of her target attempt, played by `aeRed₆` over both stages.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Terminal

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot PQ.Scores
  PQ.Forge PQ.Hit DH.Forge

noncomputable section

section Ghost

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

/-- The state of the INT-CTXT game with a decryption oracle. -/
abbrev GameL (t : Types) (C : Type) := List ((t.Pub × t.Pub × t.PK) × C) × Bool

/-- Keys of Alice's target attempt with the post-quantum ratchet key fixed to `k`. -/
def kdP (k : t.Key) : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let c ← $ᵗ t.Key
  pure ⟨r, c, 0, k⟩

/-- The slot-free world with ideal keys and the keys of Alice's target attempt drawn by `kd`. -/
abbrev HK (kd : ProbComp (Keys t)) :=
  pqCore o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk kd

/-- A tag of the slot-free world on the INT-CTXT path of Alice's Diffie-Hellman part `d`. -/
def tOn (d : Option (GIn t)) (g : Tag t) : Bool := g.2.2 && decide (d = some g.2.1)

/-- A step of the slot-free world with the ghost game state unchanged. -/
def liftS {α : Type} (x : StateT (PQState t) ProbComp α) :
    StateT (PQState t × GameL t C) ProbComp α :=
  StateT.mk fun y => (fun z => (z.1, (z.2, y.2))) <$> x.run y.1

/-- **The ghost world**: the slot-free world `H` whose encryptions of Bob on the INT-CTXT path
append to the ghost log, and whose decryption of Alice on her target path updates the ghost
flag, as the INT-CTXT game does. -/
def HG (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) :
    Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp) where
  setup := liftS H.setup
  openT tk' := liftS (H.openT tk')
  bobKeys tk' s h w := liftS (H.bobKeys tk' s h w)
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc g k ad m := do
    let x ← get
    let c ← liftM (ae.encrypt k.pqr ad m)
    if tOn x.1.dhA g then set (x.1, (x.2.1 ++ [(ad, c)], x.2.2)) else pure ()
    pure c
  alice uk' B := liftS (H.alice uk' B)
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec g k ad c := do
    let x ← get
    if g.2.2 then
      set (x.1, (x.2.1, x.2.2 || ((ae.decrypt k.pqr ad c).isSome && decide ((ad, c) ∉ x.2.1))))
    else pure ()
    pure (ae.decrypt k.pqr ad c)

theorem liftS_run {α : Type} (x : StateT (PQState t) ProbComp α) (y : PQState t × GameL t C) :
    (fun z => (z.1, z.2.1)) <$> (liftS x).run y = x.run y.1 := by
  simp [liftS, Functor.map_map]

/-- **Forgetting the ghost**, step by step. -/
theorem forget_ghost (kd : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HG ae (HK o ae prm hasOPK kind enc uk tk kd))) ×
      (PQState t × GameL t C)) :
    Prod.map id (fun z => (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk kd) id id z.1,
        z.2.1)) <$>
        ((flatImpl (prm := prm) (HG ae (HK o ae prm hasOPK kind enc uk tk kd)) tk) q).run x =
      ((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk) q).run
        (envMap id id x.1, x.2.1) := by
  have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
    funext mapB_id
  have hma : (mapA id : AliceState t Msg (Tag t) → AliceState t Msg (Tag t)) = id :=
    funext mapA_id
  refine DH.Coupling.flat_map_step (fA := id) (fB := id) Prod.fst tk x.1 x.2 ?_ ?_ ?_
    (fun _ => rfl) q
  · intro w _
    have := alice_step_map (prm := prm) (HG ae (HK o ae prm hasOPK kind enc uk tk kd))
      (HK o ae prm hasOPK kind enc uk tk kd) id Prod.fst x.2
      (fun uk' B => by simpa [HG] using liftS_run _ x.2)
      (fun g k ad m s => by simp [HG, Hybrids.liftM_run_st, pqCore])
      (fun g k ad c => by
        simp only [HG, pqCore, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> simp)
      x.1.challenge.state w
    rw [hma] at this
    simpa using this
  · intro sid ts w _ _
    have := bob_step_map (prm := prm) (HG ae (HK o ae prm hasOPK kind enc uk tk kd))
      (HK o ae prm hasOPK kind enc uk tk kd) id id Prod.fst x.2
      (fun tk' sess h wi => by simpa [HG] using liftS_run _ x.2)
      (fun g k ad c s => by simp [HG, pqCore])
      (fun g k ad m s => by
        simp only [HG, pqCore, StateT.run_bind, StateT.run_get, pure_bind, Hybrids.liftM_run_st,
          bind_map_left, map_bind]
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun c => ?_
        split_ifs <;> simp)
      ts.state w
    rw [hm] at this
    simpa using this
  · have := init_map (prm := prm) (HG ae (HK o ae prm hasOPK kind enc uk tk kd))
      (HK o ae prm hasOPK kind enc uk tk kd) id id Prod.fst tk x.2
      (by simpa [HG] using liftS_run _ x.2)
    rw [hm] at this
    simpa using this

end Ghost

section AEMap

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (dk : t.Key)

/-- Keys with the post-quantum ratchet key replaced by `dk`. -/
def pqrTo (ks : Keys t) : Keys t := { ks with pqr := dk }

/-- The map of Alice's states to `aeRed₅`: on the target path her view carries `dk` as its
post-quantum ratchet key, and the tag is the flag of the target path. -/
def aF : AliceState t Msg (Tag t) → AliceState t Msg Bool
  | .start uk => .start uk
  | .sent uk av enc g =>
      .sent uk (if g.2.2 then { av with keys := pqrTo dk av.keys } else av) enc g.2.2
  | .done uk av enc g =>
      .done uk (if g.2.2 then { av with keys := pqrTo dk av.keys } else av) enc g.2.2

/-- The view of a session of Bob in `aeRed₅`. -/
def bvF (d : Option (GIn t)) (g : Tag t) (bv : BView t) : BView t :=
  if tOn d g then { bv with keys := pqrTo dk bv.keys } else bv

/-- The map of Bob's states to `aeRed₅` for Alice's Diffie-Hellman part `d`. -/
def bF (d : Option (GIn t)) : BobState t Bool (Tag t) → BobState t Unit Bool
  | .dead => .dead
  | .awaiting tk s _ => .awaiting tk s ()
  | .done tk s _ bv g => .done tk s () (bvF dk d g bv) (tOn d g)

/-- The reduction state of `aeRed₅` for a state of the slot-free world. -/
def redF (s : PQState t) : RedState t :=
  ⟨⟨s.log.alice, []⟩, 0, s.published.map Prod.snd, s.table.head?.map fun e => pqrTo dk e.2, none,
    none, s.dhA, s.table.tail, [], [], false⟩

/-- The table of the slot-free world after Alice's target attempt: her keys with the game key
first, then keys at other inputs. -/
def PT (k : t.Key) (s : PQState t) : Prop :=
  (s.dhA = none → s.table = []) ∧
  ∀ dA, s.dhA = some dA → ∃ KA rest, s.table = (dA, KA) :: rest ∧ KA.pqr = k ∧
    ∀ e ∈ rest, e.1 ≠ dA

theorem offPath_eq (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool) (s : PQState t) :
    ∃ s', (offPath o p ss? noRec).run s =
      pure ((bobCore { o with decaps := fun _ _ => ss? } p).toOption.map
        (fun r => ((⟨p, r.1⟩ : BView t), (r.2, (dhPart r.2, false)))), s') ∧
      redF dk s' = redF dk s := by
  unfold offPath
  rcases ss? with e | v
  · rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩
    · exact ⟨s, by simp [hb], rfl⟩
    · cases noRec
      · exact ⟨s, by simp [hb], rfl⟩
      · refine ⟨?w1, ?h1a, ?h1b⟩
        case h1a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
        case h1b => rfl
  · rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
    · refine ⟨?w2, ?h2a, ?h2b⟩
      case h2a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
      case h2b => rfl
    · cases noRec
      · refine ⟨?w3, ?h3a, ?h3b⟩
        case h3a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
        case h3b => rfl
      · refine ⟨?w4, ?h4a, ?h4b⟩
        case h4a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
        case h4b => rfl

theorem ae_logged_run (k : t.Key) (X : Option (BView t × KM t)) (r : RedState t) (G : GameL t C) :
    (simulateQ (ctxJ ae k) ((match X with
      | some (bv, _) => (pure (some (bv, false)) :
          StateT (RedState t) (OracleComp (AESpec t Msg C)) (Option (BView t × Bool)))
      | none => pure none).run r)).run G = pure ((X.map fun x => (x.1, false), r), G) := by
  rcases X with _ | ⟨bv, km⟩ <;> simp

theorem off_map (d : Option (GIn t)) (p : BParams t) (X : Ans t (Keys t × KM t)) :
    Option.map (fun x => (bvF dk d x.2 x.1, tOn d x.2))
        (X.toOption.map fun r => ((⟨p, r.1⟩ : BView t), (r.2, (dhPart r.2, false)))) =
      Option.map (fun x => (x.1, false)) (X.toOption.map fun r => ((⟨p, r.1⟩ : BView t), r.2)) := by
  rcases X with _ | ⟨ks, km⟩ <;> simp [bvF, tOn]

theorem bobKeys_ae (k : t.Key) (s : PQState t) (hs : PT k s) (G : GameL t C) (tk' : BobLT t)
    (sess : BobSession t) (h : Bool) (w : Wire t) :
    (simulateQ (ctxJ ae k) (((aeHooks o ae prm msg hasOPK kind .pq false dk uk tk).bobKeys tk'
      sess () w).run (redF dk s))).run G =
      (fun z => ((z.1.map fun x => (bvF dk s.dhA x.2 x.1, tOn s.dhA x.2), redF dk z.2), G)) <$>
        ((HK o ae prm hasOPK kind enc uk tk (kdP k)).bobKeys tk' sess h w).run s := by
  have hlog : ∀ pk, (loggedOps o true (redF dk s).log pk).decaps =
      (loggedOps o true s.log pk).decaps := fun pk => by unfold loggedOps redF; rfl
  simp only [aeHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind]
  rw [loggedBob_prefix]
  rcases hp : bobPrefix o prm tk' sess w with e | _ | p
  · simp [redF]
  · simp [redF]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases htg : tagOf s p with _ | rec
  · obtain ⟨s', hs', hr⟩ := offPath_eq o dk p ((loggedOps o true s.log sess.pq.1).decaps p.kyber.2
      p.ct) s.log.alice.isNone s
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs', map_pure, hr, hlog]
    have hd : (redF dk s).dhA = s.dhA := rfl
    have ha : (redF dk s).log.alice = s.log.alice := rfl
    rw [hd, ha]
    rcases hdA : s.dhA with _ | dA
    · simp only []
      rcases hX : (bobCore { o with decaps := fun _ _ =>
        (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct } p) with _ | ⟨ks, km⟩ <;>
        simp [hX, bvF, tOn]
    rcases hal : s.log.alice with _ | rec'
    · simp only []
      rcases hX : (bobCore { o with decaps := fun _ _ =>
        (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct } p) with _ | ⟨ks, km⟩ <;>
        simp [hX, bvF, tOn]
    by_cases hon : p.kyber.1 = rec'.pk ∧ p.ct = rec'.ct
    · exfalso
      simp [tagOf, hdA, hal, hon] at htg
    · simp only [hon, ↓reduceIte]
      rcases hX : (bobCore { o with decaps := fun _ _ =>
        (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct } p) with _ | ⟨ks, km⟩ <;>
        simp [hX, bvF, tOn]
  · obtain ⟨hdA, hal, hpk, hct⟩ := tagOf_some htg
    obtain ⟨dA, hdA'⟩ := Option.isSome_iff_exists.1 hdA
    obtain ⟨KA, rest, htab, hKA, hrest⟩ := hs.2 dA hdA'
    have hd : (redF dk s).dhA = some dA := hdA'
    have ha : (redF dk s).log.alice = some rec := hal
    have hck : (redF dk s).chalKeys = some (pqrTo dk KA) := by simp [redF, htab]
    have htb : (redF dk s).table = rest := by simp [redF, htab]
    rw [hd, ha]
    simp only [hpk, hct, and_self, ↓reduceIte, hck, htb, tagPath]
    rcases hb : bobDH o p with e | dB
    · simp [hdA']
    simp only [StateT.run_bind, StateT.run_modify, pure_bind, kdf, ↓reduceIte, StateT.run_get,
      htab]
    by_cases hdB : dB = dA
    · subst hdB
      simp [bvF, tOn, hdA', redF, htab]
    · have hl : List.lookup dB ((dA, KA) :: rest) = List.lookup dB rest := by
        have : (dB == dA) = false := by simpa using hdB
        simp [List.lookup, this]
      simp only [hdB, ↓reduceIte, hl]
      rcases hlr : List.lookup dB rest with _ | y
      · simp [bvF, tOn, hdA', hdB, redF, htab, Hybrids.liftM_run_st, liftM_ae_run,
          StateT.run_modify,
          StateT.run_bind, Ne.symm hdB]
      · simp [bvF, tOn, hdA', hdB, redF, htab, Ne.symm hdB]

/-- Alice's view in `aeRed₅`: on the target path it carries `dk` as its post-quantum ratchet
key. -/
def avF (g : Tag t) (av : AView t) : AView t :=
  if g.2.2 then { av with keys := pqrTo dk av.keys } else av

theorem alice_ae (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (k : t.Key)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (s : PQState t) (hdA : s.dhA = none) (htab : s.table = [])
    (hpub : ∀ c pk, (c, pk) ∈ s.published → ∃ q ∈ support o.pqKeys, pk = q.1)
    (G : GameL t C) (uk' : AliceLT t Msg) (huk : valid uk'.ik) (B : Bundle t) :
    (simulateQ (ctxJ ae k) (((aeHooks o ae prm msg hasOPK kind .pq false dk uk tk).alice uk'
      B).run (redF dk s))).run G =ᵈ
      (fun z => ((z.1.map fun x => (avF dk x.2.2 x.1, x.2.1, x.2.2.2.2), redF dk z.2), G)) <$>
        ((HK o ae prm hasOPK kind enc uk tk (kdP k)).alice uk' B).run s := by
  simp only [aeHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind]
  have hg : (aliceEligible o prm uk' B && (decide (B.kyber ∈ (redF dk s).published) ||
      kyberPublished .lastResort tk [] B.kyber)) =
      (aliceEligible o prm uk' B && targetOk tk s B) := by
    unfold targetOk redF; rfl
  rw [hg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hgd : (aliceEligible o prm uk' B && targetOk tk s B) = true
  · rw [if_pos hgd, if_pos hgd]
    obtain ⟨hel, hto⟩ := Bool.and_eq_true_iff.1 hgd
    have hkq : ∃ q ∈ support o.pqKeys, B.kyber = q.1 := by
      simp only [targetOk, Bool.or_eq_true, decide_eq_true_eq] at hto
      rcases hto with hto | hto
      · obtain ⟨⟨c, pk⟩, hm, hpk⟩ := List.mem_map.1 hto
        obtain ⟨q, hq, hq1⟩ := hpub c pk hm
        exact ⟨q, hq, hpk.symm.trans hq1⟩
      · simp only [kyberPublished, Option.any_eq_true, decide_eq_true_eq] at hto
        obtain ⟨⟨pq, σ⟩, hlr', hpk⟩ := hto
        exact ⟨pq, hlr pq σ hlr', hpk.symm⟩
    obtain ⟨q, hq, hB⟩ := hkq
    simp only [tPath, StateT.run_bind, Hybrids.liftM_run_st, liftM_ae_run, bind_map_left,
      map_bind, simulateQ_bind]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    obtain ⟨a, ss, ct, rfl, -, hss, dA, hdh, -, hok, hder⟩ :=
      tpath_facts o prm valid shape good cipher h uk' huk B hel q hq hB z hz
    obtain ⟨ksr, hksr⟩ := hder ss hss
    have hT0 := hok ksr
    have htp := aliceTry_tp { o with derive := fun _ _ _ _ _ => .ok ksr } prm uk' B a ss ct
    obtain ⟨v, hv⟩ : ∃ v, aliceTry { o with derive := fun _ _ _ _ _ => .ok ksr } prm uk' B (.ok a)
        (.ok (ss, ct)) = .ok v := by
      rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok ksr } prm uk' B (.ok a)
        (.ok (ss, ct)) with e | v
      · rw [hx] at hT0; cases hT0
      · exact ⟨v, rfl⟩
    rw [hv] at htp
    have hc : aChecks o uk' B = true := by
      by_contra hc
      have : aChecks { o with derive := fun _ _ _ _ _ => .ok ksr } uk' B = false :=
        Bool.eq_false_iff.2 hc
      rw [this] at htp
      simp [Except.toOption] at htp
    have hc' : aChecks { o with derive := fun _ _ _ _ _ => .ok ksr } uk' B = true := hc
    rw [if_pos hc'] at htp
    obtain ⟨self, hacc⟩ : ∃ self, o.account uk'.ik.1 prm.a B.identity prm.b = .ok self := by
      rcases hx : o.account uk'.ik.1 prm.a B.identity prm.b with e | self
      · have hacc' : ({ o with derive := fun _ _ _ _ _ => .ok ksr } : Ops t).account uk'.ik.1 prm.a
            B.identity prm.b = .error e := hx
        rw [hacc'] at htp
        simp [Except.toOption] at htp
      · exact ⟨self, rfl⟩
    have hacpt : aliceAccept o prm uk' B (.ok a) (.ok (ss, ct)) =
        some (⟨pOf uk' B a self, ksr, ct⟩, ⟨B.kyber, ct, ss,
          aliceAD (⟨pOf uk' B a self, ksr, ct⟩ : AView t), mkKM dA ss⟩) := by
      rw [aliceAccept_tp]
      simp [hc, hacc, hdh, hksr, Except.toOption]
    have htry : ∀ y : Keys t, aliceTry { o with derive := fun _ _ _ _ _ => .ok y } prm uk' B (.ok a)
        (.ok (ss, ct)) = .ok ⟨pOf uk' B a self, y, ct⟩ := by
      intro y
      have h2 := aliceTry_tp { o with derive := fun _ _ _ _ _ => .ok y } prm uk' B a ss ct
      have h3 : aChecks { o with derive := fun _ _ _ _ _ => .ok y } uk' B = true := hc
      have h4 : ({ o with derive := fun _ _ _ _ _ => .ok y } : Ops t).account uk'.ik.1 prm.a
          B.identity prm.b = .ok self := hacc
      have h5 : aliceDH { o with derive := fun _ _ _ _ _ => .ok y } uk' B a = .ok dA := hdh
      rw [h3, h4, h5] at h2
      simp [Except.toOption] at h2
      rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok y } prm uk' B (.ok a)
        (.ok (ss, ct)) with _ | v <;> rw [hx] at h2 <;> simp_all
    refine evalDistEq_of_eq ?_
    simp only [hacpt, hdh, edOf, StateT.run_bind, StateT.run_modify, StateT.run_get, pure_bind,
      Hybrids.liftM_run_st, liftM_ae_run, simulateQ_bind, map_pure, bind_map_left, kdf, ↓reduceIte,
      htab, List.lookup_nil, map_bind, kdP, htry, simulateQ_pure, StateT.run_pure]
    simp only [bind_assoc, pure_bind, map_bind, map_pure]
    refine bind_congr fun r => bind_congr fun c => ?_
    simp [avF, pqrTo, redF, aliceAD, StateT.run_modify, hdA, htab]
  · rw [if_neg hgd, if_neg hgd]
    refine evalDistEq_of_eq ?_
    simp only [fbPath, StateT.run_bind, Hybrids.liftM_run_st, liftM_ae_run, bind_map_left, map_bind,
      simulateQ_bind]
    refine bind_congr fun z => ?_
    rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp
    · simp [avF, redF, StateT.run_modify]

/-- A session of Bob on the INT-CTXT path receives Alice's keys, with the game key. -/
theorem bobKeys_tag_key (k : t.Key) (s : PQState t) (hs : PT k s) (tk' : BobLT t)
    (sess : BobSession t) (h : Bool) (w : Wire t) (z)
    (hz : z ∈ support (((HK o ae prm hasOPK kind enc uk tk (kdP k)).bobKeys tk' sess h w).run s))
    (bv : BView t) (g : Tag t) (hzg : z.1 = some (bv, g)) (hg : tOn s.dhA g = true) :
    bv.keys.pqr = k := by
  simp only [tOn, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hg2, hd⟩ := hg
  obtain ⟨KA, rest, htab, hKA, -⟩ := hs.2 g.2.1 hd
  simp only [pqCore] at hz
  rcases hp : bobPrefix o prm tk' sess w with _ | _ | p <;> simp only [hp] at hz
  · simp at hz; rw [hz] at hzg; cases hzg
  · simp at hz; rw [hz] at hzg; cases hzg
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hz
  · obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := offPath_mem o p _ _ s z hz
    obtain ⟨-, -, -, -, -, hg', -⟩ := h9 bv g hzg
    rw [hg'] at hg2; cases hg2
  · unfold tagPath at hz
    rcases hb : bobDH o p with _ | dB <;> simp only [hb] at hz
    · simp at hz; rw [hz] at hzg; cases hzg
    simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz
    · simp at hz; rw [hz] at hzg; cases hzg
    rw [StateT.run_pure, mem_support_pure_iff] at hz
    rw [hz] at hzg
    simp only [Option.some.injEq, Prod.mk.injEq] at hzg
    obtain ⟨rfl, rfl⟩ := hzg
    simp only at hd
    have hl : List.lookup dB ({ s with queried := s.queried ++ [dB] } : PQState t).table =
        some KA := by
      show s.table.lookup dB = some KA
      rw [htab]; simp [List.lookup]
    unfold kdf at hy
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hl, StateT.run_pure,
      mem_support_pure_iff] at hy
    rw [hy] at hy1
    cases hy1
    exact hKA

/-- The state of `aeRed₅` under the INT-CTXT game for a state of the ghost world. -/
def ρF (y : PQState t × GameL t C) : RedState t × GameL t C := (redF dk y.1, y.2)

/-- The opening of a session in the ghost world, mapped to `aeRed₅`. -/
theorem init_g (k : t.Key) (d : Option (GIn t)) (y : PQState t × GameL t C) :
    (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .pq false dk uk
      tk)).init tk).run (ρF dk y).1)).run (ρF dk y).2 =ᵈ
      (fun z => ((mapI (bF dk d) z.1, (ρF dk z.2).1), (ρF dk z.2).2)) <$>
        ((recipient prm (HG ae (HK o ae prm hasOPK kind enc uk tk (kdP k)))).init tk).run y := by
  refine evalDistEq_of_eq ?_
  simp only [recipient]
  rcases tk.spkSig with e | σ
  · simp [mapI, bF, ρF]
  · have ho : openAt o hasOPK kind none none y.1.opens tk =
        (·, none) <$> openDraw o hasOPK kind tk := by
      unfold openAt; cases kind <;> simp
    simp only [aeHooks, HG, liftS, pqCore, StateT.run_bind, StateT.run_get, pure_bind,
      simulateQ_bind, liftM_ae_run, Hybrids.liftM_run_st, StateT.run_mk, bind_map_left,
          map_bind, ho]
    simp only [bind_assoc, map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | sess <;> simp [mapI, bF, ρF, redF, afterOpenP, StateT.run_modify]


/-- A step of a session of Bob in the ghost world, mapped to `aeRed₅`. -/
theorem bob_g (k : t.Key) (y : PQState t × GameL t C) (hs : PT k y.1)
    (st : BobState t Bool (Tag t)) (w : UMsg t C) :
    (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .pq false dk uk
      tk)).step (bF dk y.1.dhA st) w).run (ρF dk y).1)).run (ρF dk y).2 =ᵈ
      (fun z => ((mapR (bF dk y.1.dhA) z.1, (ρF dk z.2).1), (ρF dk z.2).2)) <$>
        ((recipient prm (HG ae (HK o ae prm hasOPK kind enc uk tk (kdP k)))).step st w).run y := by
  rcases st with _ | ⟨tk', sess, hh⟩ | ⟨tk', sess, hh, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, bF, mapR, ρF] <;> exact EvalDistEq.rfl)
  simp only [recipient, bF, StateT.run_bind, simulateQ_bind]
  have hK := bobKeys_ae o ae prm msg hasOPK kind enc uk tk dk k y.1 hs y.2 tk' sess hh wi
  simp only [ρF] at hK ⊢
  rw [hK]
  simp only [HG, liftS, StateT.run_mk, bind_map_left, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rcases hz1 : z.1 with _ | ⟨bv, g⟩
  · simp [hz1, mapR] <;> exact EvalDistEq.rfl
  have hfr := (bobKeys_frame o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
    uk tk tk' sess hh wi y.1 z hz).2.1
  have hkey := bobKeys_tag_key o ae prm hasOPK kind enc uk tk k y.1 hs tk' sess hh wi z hz bv g hz1
  have hbv : (bvF dk y.1.dhA g bv).keys.chain = bv.keys.chain := by
    unfold bvF; split_ifs <;> rfl
  have had : bobAD (bvF dk y.1.dhA g bv) = bobAD bv := by
    unfold bvF; split_ifs <;> rfl
  refine evalDistEq_of_eq ?_
  simp only [Option.map_some, aeHooks, hbv, had, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, pure_bind, StateT.run_get,
    Bool.not_false, Bool.true_and]
  rcases hdec : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
  · simp [mapR]
  simp only [hfr]
  by_cases ht : tOn y.1.dhA g = true
  · simp only [ht, ↓reduceIte, hkey ht]
    simp only [StateT.run_bind, simulateQ_bind, StateT.run_pure, simulateQ_pure]
    rw [aeEncQ_run]
    simp [mapR, bF, bvF, ht, StateT.run_set, hfr, Hybrids.liftM_run_st, StateT.run_bind]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind, simulateQ_bind, StateT.run_pure, simulateQ_pure]
    rw [liftM_ae_run]
    have hb : (bvF dk y.1.dhA g bv).keys.pqr = bv.keys.pqr := by unfold bvF; simp [ht]
    simp [mapR, bF, bvF, ht, hfr, Hybrids.liftM_run_st, StateT.run_bind, hb]

/-- A step of Alice in the ghost world, mapped to `aeRed₅`. -/
theorem alice_g (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (k : t.Key)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (y : PQState t × GameL t C)
    (hpub : ∀ c pk, (c, pk) ∈ y.1.published → ∃ q ∈ support o.pqKeys, pk = q.1)
    (st : AliceState t Msg (Tag t))
    (hS : ∀ uk', st = .start uk' → valid uk'.ik ∧ y.1.dhA = none ∧ y.1.table = [])
    (hK : ∀ uk' av enc g, st = .sent uk' av enc g → g.2.2 = true → av.keys.pqr = k)
    (w : UMsg t C) :
    (simulateQ (ctxJ ae k) (((initiator prm (aeHooks o ae prm msg hasOPK kind .pq false dk uk
      tk)).step (aF dk st) w).run (ρF dk y).1)).run (ρF dk y).2 =ᵈ
      (fun z => ((mapR (aF dk) z.1, (ρF dk z.2).1), (ρF dk z.2).2)) <$>
        ((initiator prm (HG ae (HK o ae prm hasOPK kind enc uk tk (kdP k)))).step st w).run y := by
  rcases st with uk' | ⟨uk', av, enc', g⟩ | ⟨uk', av, enc', g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, aF, mapR, ρF] <;> exact EvalDistEq.rfl)
  · obtain ⟨huk, hdA, htab⟩ := hS uk' rfl
    simp only [initiator, aF, StateT.run_bind, simulateQ_bind, ρF]
    have hA := alice_ae o ae prm msg hasOPK kind enc uk tk dk valid shape good cipher h k hlr y.1
      hdA htab hpub y.2 uk' huk B
    refine EvalDistEq.trans (EvalDistEq.bind hA fun _ => EvalDistEq.rfl) ?_
    simp only [HG, liftS, StateT.run_mk, bind_map_left, map_bind]
    refine evalDistEq_of_eq ?_
    refine bind_congr fun z => ?_
    rcases hz1 : z.1 with _ | ⟨av, enc, g⟩
    · simp [mapR]
    · have hc : (avF dk g av).keys.chain = av.keys.chain := by unfold avF; split_ifs <;> rfl
      have had : aliceAD (avF dk g av) = aliceAD av := by unfold avF; split_ifs <;> rfl
      have hw : wireOf prm B (avF dk g av) = wireOf prm B av := by unfold avF; split_ifs <;> rfl
      simp only [Option.map_some, aeHooks, hc, had, hw, StateT.run_bind, simulateQ_bind,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [liftM_ae_run]
      simp [Hybrids.liftM_run_st, mapR, aF, avF]
  · refine evalDistEq_of_eq ?_
    by_cases hg : g.2.2 = true
    · have hk := hK uk' av enc' g rfl hg
      have had : aliceAD ({ av with keys := pqrTo dk av.keys } : AView t) = aliceAD av := rfl
      simp only [initiator, aF, hg, ↓reduceIte, HG, aeHooks, Bool.not_false, Bool.true_and,
        StateT.run_bind, simulateQ_bind, StateT.run_get, pure_bind, ρF, had]
      rw [aeDecQ_run]
      rcases hd : ae.decrypt k (aliceAD av) c with _ | m
      · simp [hd, hk, mapR, StateT.run_set]
      · by_cases hm : m = uk'.msg <;> simp [hd, hk, hm, hg, mapR, aF, StateT.run_set]
    · have hg' : g.2.2 = false := Bool.eq_false_iff.2 hg
      simp only [initiator, aF, hg', Bool.false_eq_true, ↓reduceIte, HG, aeHooks, Bool.not_false,
        Bool.true_and, Bool.and_false, StateT.run_bind, simulateQ_bind, StateT.run_get, pure_bind,
        ρF, StateT.run_pure, simulateQ_pure]
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd, mapR]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, hg', mapR, aF]

end AEMap

section KInv

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

theorem aliceTry_keys (uk' : AliceLT t Msg) (B : Bundle t) (a : EC t) (ss : t.Bytes) (ct : t.CT)
    (ks : Keys t) (av : AView t)
    (h : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a) (.ok (ss, ct)) =
      .ok av) : av.keys = ks := by
  have h2 := aliceTry_tp { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B a ss ct
  rw [h] at h2
  split_ifs at h2 with hc
  · simp only [Except.toOption] at h2
    rcases hacc : ({ o with derive := fun _ _ _ _ _ => .ok ks } : Ops t).account uk'.ik.1 prm.a
      B.identity prm.b with e | self <;> rw [hacc] at h2 <;> simp [Except.toOption] at h2
    rcases hd : aliceDH { o with derive := fun _ _ _ _ _ => .ok ks } uk' B a with e | dA <;>
      rw [hd] at h2 <;> simp [Except.toOption] at h2
    rw [h2]
  · simp [Except.toOption] at h2

/-- Alice's target path with ideal keys from an empty table: her keys are a draw of `kd`, stored
at her Diffie-Hellman part. -/
theorem tPath_kd (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (g : Option (TgtSec t))
    (kd : ProbComp (Keys t)) (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t)
    (htab : s.table = []) (z) (hz : z ∈ support ((tPath o prm true ed g uk' B kd).run s))
    (av : AView t) (enc' : Ans t (t.Bytes × t.CT)) (gg : Tag t) (hzg : z.1 = some (av, enc', gg)) :
    ∃ dA ks, ks ∈ support kd ∧ z.2.table = [(dA, ks)] ∧ av.keys = ks ∧ z.2.dhA = some dA ∧
      gg.2 = (dA, true) := by
  unfold tPath at hz
  simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, support_bind, Set.mem_iUnion,
    exists_prop] at hz
  obtain ⟨⟨key, enc⟩, -, hz⟩ := hz
  rcases key with ek | a <;> rcases enc with ee | ⟨ss, ct⟩
  all_goals try (simp at hz; rw [hz] at hzg; cases hzg)
  rcases hd : aliceDH o uk' B a with _ | dA <;> simp only [hd] at hz
  · simp at hz; rw [hz] at hzg; cases hzg
  simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, StateT.run_modify, pure_bind,
    support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨e, -, y, hy, hz⟩ := hz
  unfold kdf at hy
  simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, htab, List.lookup_nil,
    Hybrids.liftM_run_st, bind_map_left, StateT.run_modify, StateT.run_pure, support_bind,
    support_map, Set.mem_iUnion, Set.mem_image, exists_prop] at hy
  obtain ⟨ks, hks, hy⟩ := hy
  rw [mem_support_pure_iff] at hy
  subst hy
  simp only at hz
  rcases ha : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
    (.ok (ss, ct)) with _ | av' <;> simp only [ha] at hz
  · simp at hz; rw [hz] at hzg; cases hzg
  simp [StateT.run_bind, StateT.run_modify] at hz
  rw [hz] at hzg
  simp only [Option.some.injEq, Prod.mk.injEq] at hzg
  obtain ⟨rfl, -, rfl⟩ := hzg
  exact ⟨dA, ks, hks, by rw [hz], aliceTry_keys o prm uk' B a ss ct ks _ ha, by rw [hz], rfl⟩

/-- The table of the slot-free world with ideal keys: empty before Alice's target attempt, then
her keys (with the property `P`) first, at her Diffie-Hellman part only. -/
def PTP (P : Keys t → Prop) (s : PQState t) : Prop :=
  (s.dhA = none → s.table = []) ∧
  ∀ dA, s.dhA = some dA → ∃ KA rest, s.table = (dA, KA) :: rest ∧ P KA ∧ ∀ e ∈ rest, e.1 ≠ dA

/-- Bob's key step keeps the table shape, and a tag of the target path needs Alice's target
attempt. -/
theorem bobKeys_ptp (P : Keys t → Prop) (kd : ProbComp (Keys t)) (tk' : BobLT t)
    (sess : BobSession t) (h : Bool) (w : Wire t) (s : PQState t) (hs : PTP P s) (z)
    (hz : z ∈ support (((HK o ae prm hasOPK kind enc uk tk kd).bobKeys tk' sess h w).run s)) :
    PTP P z.2 ∧ ∀ bv g, z.1 = some (bv, g) → g.2.2 = true → s.dhA.isSome := by
  have hfr := bobKeys_frame o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
    uk tk tk' sess h w s z hz
  simp only [pqCore] at hz
  rcases hp : bobPrefix o prm tk' sess w with _ | _ | p <;> simp only [hp] at hz
  · simp at hz; subst hz; exact ⟨hs, fun _ _ h => by cases h⟩
  · simp at hz; subst hz; exact ⟨hs, fun _ _ h => by cases h⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hz
  · obtain ⟨-, h2, -, -, -, -, -, h8, h9⟩ := offPath_mem o p _ _ s z hz
    refine ⟨⟨fun hd => by rw [h8]; exact hs.1 (h2 ▸ hd), fun dA hd => by
      rw [h8]; exact hs.2 dA (h2 ▸ hd)⟩, fun bv g hzg hg2 => ?_⟩
    obtain ⟨-, -, -, -, -, hg, -⟩ := h9 bv g hzg
    rw [hg] at hg2; cases hg2
  · have hdA := (tagOf_some htg).1
    refine ⟨?_, fun _ _ _ _ => hdA⟩
    obtain ⟨dA, hd⟩ := Option.isSome_iff_exists.1 hdA
    obtain ⟨KA, rest, htab, hP, hrest⟩ := hs.2 dA hd
    unfold tagPath at hz
    rcases hb : bobDH o p with _ | dB <;> simp only [hb] at hz
    · simp at hz; subst hz; exact hs
    simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    have hy2 : z.2 = y.2 := by
      rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz <;>
        (rw [StateT.run_pure, mem_support_pure_iff] at hz; rw [hz])
    rw [hy2]
    obtain ⟨hk1, -, -⟩ := kdf_mem o true dB rec.ss _ y hy
    have hdy : y.2.dhA = some dA := by rw [hk1]; exact hd
    refine ⟨fun h' => by (rw [hdy] at h'; cases h'), fun dA' hd' => ?_⟩
    rw [hdy] at hd'; cases hd'
    unfold kdf at hy
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hy
    rcases hl : List.lookup dB ({ s with queried := s.queried ++ [dB] } : PQState t).table with
      _ | ks <;> simp only [hl] at hy
    · simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, StateT.run_modify,
        pure_bind, StateT.run_pure, support_bind, support_map, Set.mem_iUnion, Set.mem_image,
        exists_prop, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨ks, -, hy⟩ := hy
      rw [hy]
      refine ⟨KA, rest ++ [(dB, ks)], by simp [htab], hP, fun e he => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hrest e he
      · intro hdB
        simp only at hdB
        subst hdB
        simp [htab, List.lookup] at hl
    · rw [StateT.run_pure, mem_support_pure_iff] at hy
      rw [hy]
      exact ⟨KA, rest, htab, hP, hrest⟩

theorem bob_step_ptp (P : Keys t → Prop) (kd : ProbComp (Keys t)) (st : BobState t Bool (Tag t))
    (w : UMsg t C) (s : PQState t) (hs : PTP P s) (z)
    (hz : z ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).step st w).run s)) :
    PTP P z.2 ∧ ∀ tk'' sess' hh' bv g w', z.1 = .acceptAndSend (.done tk'' sess' hh' bv g) w' true →
      g.2.2 = true → s.dhA.isSome := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     simp at hz; subst hz; exact ⟨hs, fun _ _ _ _ _ _ h => by cases h⟩)
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  obtain ⟨hY, hT⟩ := bobKeys_ptp o ae prm hasOPK kind enc uk tk P kd tk₀ sess₀ hh₀ wi s hs y hy
  rcases hy1 : y.1 with _ | ⟨bv', g'⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨hY, fun _ _ _ _ _ _ h => by cases h⟩
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m' <;> simp only [hd] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨hY, fun _ _ _ _ _ _ h => by cases h⟩
  rw [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  change z ∈ support (pure (_, y.2) : ProbComp _) at hz
  obtain rfl := (mem_support_pure_iff _ _).1 hz
  refine ⟨hY, fun tk'' sess' hh' bv g w' h' hg => ?_⟩
  simp only [AKE.UAKE.Party.StepResult.acceptAndSend.injEq, BobState.done.injEq] at h'
  obtain ⟨⟨-, -, -, rfl, rfl⟩, -, -⟩ := h'
  exact hT bv' g' hy1 hg

/-- The invariant of the slot-free world with ideal keys drawn by `kd` for Alice's target
attempt: the table shape, Alice's keys on the target path, and the tags of the target path only
after her target attempt. -/
structure KI (P : Keys t → Prop) (kd : ProbComp (Keys t))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd)) × PQState t) : Prop where
  tab : PTP P x.2
  alice : ∀ uk' av enc' g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc' g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g) → g.2.2 = true →
    P av.keys ∧ x.2.dhA = some g.2.1
  fb : ∀ uk' av enc' g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc' g ∨
    (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g) → g.2.2 = false →
    x.2.dhA = none
  bob : ∀ ts ∈ x.1.tSessions, ∀ tk' s h bv g,
    (ts.state : BobState t Bool (Tag t)) = .done tk' s h bv g → g.2.2 = true → x.2.dhA.isSome

theorem kinv_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (P : Keys t → Prop) (kd : ProbComp (Keys t)) (hkd : ∀ ks ∈ support kd, P ks)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd)) × PQState t)
    (hx : HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk false x ∧
      KI o ae prm hasOPK kind enc uk tk P kd x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk) q).run
      x)) : KI o ae prm hasOPK kind enc uk tk P kd z.2 := by
  refine Invariants.flat_rel _ tk (fun y => HInv o ae prm hasOPK kind true (edOf enc .keysIdeal)
    none false false none uk tk false y ∧ KI o ae prm hasOPK kind enc uk tk P kd y)
    (fun _ y => KI o ae prm hasOPK kind enc uk tk P kd y) (fun _ h => h.2) ?_ ?_ ?_ ?_ q x hx z hz
  · -- Alice
    intro e s w hx _ z hz
    rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false
        none uk tk
      _ w s z hz with ⟨h1, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨uk', av, enc', g, hst, hzz⟩
    · rw [h1, h2]; exact hx.2
    · obtain ⟨huk', -, hdA, -⟩ := hx.1.start uk' hst
      subst huk'
      have htab : s.table = [] := hx.2.tab.1 hdA
      simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
      by_cases hg : (aliceEligible o prm uk' B &&
          (if false = true then gateAt kind tk (none.getD 0) s B else targetOk tk s B)) = true
      · rw [if_pos hg] at hy
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hB⟩ := guard_shaped (e, s) hx.1 hlr B hg.2
        have hsome := tPath_some o prm true (edOf enc .keysIdeal) valid shape good cipher h s.tgt
          (fun ss hss e' he' => by simp only [edOf, support_pure, Set.mem_singleton_iff] at he';
                                   rw [he']; exact hss) uk' huk B hg.1 k hk hB s y hy
        rcases hres with ⟨hnone, -⟩ | ⟨av, enc', g, w', hy1, hz⟩
        · rw [hnone] at hsome; cases hsome
        · obtain ⟨dA, ks, hks, htb, hav, hdy, hg2⟩ := tPath_kd o prm (edOf enc .keysIdeal) s.tgt kd
            uk' B s htab y hy av enc' g hy1
          rw [hz]
          refine ⟨⟨fun h' => by (simp only at h'; rw [hdy] at h'; cases h'), fun dA' hd' => ?_⟩,
            fun uk'' av' enc'' g' hs' hg' => ?_, fun uk'' av' enc'' g' hs' hg' => ?_,
            fun ts hts tk' s' h' bv' g' _ _ => ?_⟩
          · simp only at hd' ⊢
            rw [hdy] at hd'; cases hd'
            exact ⟨ks, [], htb, hkd ks hks, fun e he => by cases he⟩
          · simp only [chalNext] at hs'
            rcases hs' with hs' | hs' <;> cases hs'
            simp only
            rw [hav, hdy, hg2]
            exact ⟨hkd ks hks, rfl⟩
          · simp only [chalNext] at hs'
            rcases hs' with hs' | hs' <;> cases hs'
            rw [hg2] at hg'; cases hg'
          · simp only; rw [hdy]; rfl
      · rw [if_neg hg] at hy
        rcases fbPath_mem o prm uk' B s y hy with ⟨hn, hy2⟩ | ⟨key, enc', av, rec, -, -, hyy⟩
        · rcases hres with ⟨-, hz⟩ | ⟨av, enc', g, w', hy1, -⟩
          · rw [hz, hy2]; exact hx.2
          · rw [hn] at hy1; cases hy1
        · rcases hres with ⟨hnone, -⟩ | ⟨av', enc'', g', w', hy1, hz⟩
          · rw [hyy] at hnone; cases hnone
          · rw [hz, hyy]
            rw [hyy] at hy1
            simp only [Option.some.injEq, Prod.mk.injEq] at hy1
            obtain ⟨rfl, rfl, rfl⟩ := hy1
            refine ⟨⟨fun h' => hx.2.tab.1 h', fun dA' hd' => hx.2.tab.2 dA' hd'⟩,
              fun uk'' av' enc'' g' hs' hg' => ?_, fun _ _ _ _ _ _ => hdA,
              fun ts hts => hx.2.bob ts hts⟩
            simp only [chalNext] at hs'
            rcases hs' with hs' | hs' <;> cases hs'
            simp at hg'
    · rw [hzz]
      refine ⟨hx.2.tab, fun uk'' av' enc'' g' hs' hg' => ?_, fun uk'' av' enc'' g' hs' hg' => ?_,
        hx.2.bob⟩
      · simp only [chalNext] at hs'
        rcases hs' with hs' | hs' <;> cases hs'
        exact hx.2.alice uk' av enc' g (Or.inl hst) hg'
      · simp only [chalNext] at hs'
        rcases hs' with hs' | hs' <;> cases hs'
        exact hx.2.fb uk' av enc' g (Or.inl hst) hg'
  · -- Bob
    intro e s sid ts w hx hts hk z hz
    obtain ⟨hr, f1, f2, f3, f4, f5, -⟩ := bob_step_mem o ae prm hasOPK kind true
      (edOf enc .keysIdeal) none false false none uk tk _ w s z hz
    obtain ⟨hP, hT⟩ := bob_step_ptp o ae prm hasOPK kind enc uk tk P kd _ w s hx.2.tab z hz
    rcases hr with hr | ⟨tk', sess, hh, bv, g, w', hst, hr⟩
    · rw [hr]
      exact ⟨hP, fun uk'' av' enc'' g' hs' hg' => by
        rw [f2]; exact hx.2.alice uk'' av' enc'' g' hs' hg', fun uk'' av' enc'' g' hs' hg' => by
        rw [f2]; exact hx.2.fb uk'' av' enc'' g' hs' hg', fun ts' hts' => by
        rw [f2]; exact hx.2.bob ts' hts'⟩
    · rw [hr]
      refine ⟨hP, fun uk'' av' enc'' g' hs' hg' => by
        rw [f2]; exact hx.2.alice uk'' av' enc'' g' hs' hg', fun uk'' av' enc'' g' hs' hg' => by
        rw [f2]; exact hx.2.fb uk'' av' enc'' g' hs' hg', fun ts' hts' => ?_⟩
      rcases mem_set_or hts' with h' | h'
      · rw [f2]; exact hx.2.bob ts' h'
      · subst h'
        intro tk'' s'' h'' bv'' g'' hd'' hg''
        simp only at hd''
        cases hd''
        rw [f2]
        exact hT tk' sess hh bv g w' hr hg''
  · -- opening
    intro e s hx z hz
    rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk s
      z hz with ⟨h1, h2⟩ | ⟨r, hr, h2, hnone, hsome⟩
    · rw [h2]
      refine ⟨hx.2.tab, hx.2.alice, hx.2.fb, fun ts hts => ?_⟩
      simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with h' | h'
      · exact hx.2.bob ts h'
      · subst h'; rw [h1]; intro _ _ _ _ _ hd; cases hd
    · rw [h2]
      refine ⟨⟨fun h' => hx.2.tab.1 h', fun dA hd => hx.2.tab.2 dA hd⟩, hx.2.alice, hx.2.fb,
        fun ts hts => ?_⟩
      simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with h' | h'
      · exact hx.2.bob ts h'
      · subst h'
        intro tk'' s'' h'' bv'' g'' hd'' _
        rcases hr1 : r.1 with _ | sess
        · rw [hnone hr1] at hd''; cases hd''
        · obtain ⟨σ, hz1⟩ := hsome sess hr1
          rw [hz1] at hd''; cases hd''
  · -- reveal
    intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · simp only [hts]; exact hx.2
    rcases hk : ts.key with _ | k
    · simp only [hts, hk]; exact hx.2
    simp only [hts, hk]
    refine ⟨hx.2.tab, hx.2.alice, hx.2.fb, fun ts' hts' => ?_⟩
    rcases mem_set_or hts' with h' | h'
    · exact hx.2.bob ts' h'
    · subst h'
      exact hx.2.bob ts (List.mem_of_getElem? hts)

end KInv

section GhostMem

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (kd : ProbComp (Keys t))

/-- The ghost after a step of Bob with the result `r`. -/
def gB (d : Option (GIn t)) (r : AKE.UAKE.Party.StepResult (BobState t Bool (Tag t)) (UMsg t C))
    (G : GameL t C) : GameL t C :=
  match r with
  | .acceptAndSend (.done _ _ _ bv g) (.confirmation c) _ =>
      if tOn d g then (G.1 ++ [(bobAD bv, c)], G.2) else G
  | _ => G

/-- The ghost after a step of Alice in the state `st` on the message `w`. -/
def gA (st : AliceState t Msg (Tag t)) (w : UMsg t C) (G : GameL t C) : GameL t C :=
  match st, w with
  | .sent _ av _ g, .confirmation c =>
      if g.2.2 then
        (G.1, G.2 || ((ae.decrypt av.keys.pqr (aliceAD av) c).isSome &&
          decide ((aliceAD av, c) ∉ G.1)))
      else G
  | _, _ => G

theorem hg_bob_mem (st : BobState t Bool (Tag t)) (w : UMsg t C) (y : PQState t × GameL t C) (z)
    (hz : z ∈ support (((recipient prm (HG ae (HK o ae prm hasOPK kind enc uk tk kd))).step st
      w).run y)) :
    (z.1, z.2.1) ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).step st
      w).run y.1) ∧ z.2.2 = gB y.1.dhA z.1 y.2 := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (simp only [recipient, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
     subst hz; exact ⟨rfl, rfl⟩)
  simp only [recipient, StateT.run_bind] at hz ⊢
  obtain ⟨a, ha, hz⟩ := support_bind_exists hz
  simp only [HG, liftS, StateT.run_mk, support_map, Set.mem_image] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  have hfr := bobKeys_frame o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
    uk tk tk₀ sess₀ hh₀ wi y.1 a' ha'
  rcases ha1 : a'.1 with _ | ⟨bv', g'⟩
  · simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, rfl⟩
    simp [ha1]
  simp only [ha1, HG, pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m'
  · simp only [hd, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, rfl⟩
    simp [ha1, pqCore, hd]
  simp only [hd, StateT.run_bind, StateT.run_get, pure_bind, Hybrids.liftM_run_st,
    bind_map_left, bind_assoc] at hz
  obtain ⟨c', hc', hz⟩ := support_bind_exists hz
  have key : z = (.acceptAndSend (.done tk₀ sess₀ hh₀ bv' g') (.confirmation c') true, a'.2,
      gB y.1.dhA (.acceptAndSend (.done tk₀ sess₀ hh₀ bv' g') (.confirmation c') true) y.2) := by
    simp only [gB, ← hfr.2.1]
    split_ifs at hz ⊢ <;>
      (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure]
        at hz; exact hz)
  subst key
  refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, rfl⟩
  simp only [ha1, pqCore, StateT.run_bind, StateT.run_pure, pure_bind, hd, Hybrids.liftM_run_st,
    bind_map_left]
  exact (mem_support_bind_iff _ _ _).2 ⟨c', hc', by simp; rfl⟩

theorem hg_alice_mem (st : AliceState t Msg (Tag t)) (w : UMsg t C) (y : PQState t × GameL t C) (z)
    (hz : z ∈ support (((initiator prm (HG ae (HK o ae prm hasOPK kind enc uk tk kd))).step st
      w).run y)) :
    (z.1, z.2.1) ∈ support (((initiator prm (HK o ae prm hasOPK kind enc uk tk kd)).step st
      w).run y.1) ∧ z.2.2 = gA ae st w y.2 := by
  rcases st with uk₀ | ⟨uk₀, av₀, e₀, g₀⟩ | ⟨uk₀, av₀, e₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (simp only [initiator, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
     subst hz; exact ⟨rfl, rfl⟩)
  · simp only [initiator, StateT.run_bind] at hz ⊢
    obtain ⟨a, ha, hz⟩ := support_bind_exists hz
    simp only [HG, liftS, StateT.run_mk, support_map, Set.mem_image] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rcases ha1 : a'.1 with _ | ⟨av', e', g'⟩
    · simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', by simp [ha1]⟩, rfl⟩
    simp only [ha1, HG, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
    obtain ⟨c', hc', hz⟩ := support_bind_exists hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, rfl⟩
    simp only [ha1, pqCore, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left]
    exact (mem_support_bind_iff _ _ _).2 ⟨c', hc', by simp⟩
  · simp only [initiator, HG, pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hz ⊢
    by_cases hg : g₀.2.2 = true
    · rcases hd : ae.decrypt av₀.keys.pqr (aliceAD av₀) c with _ | m' <;>
        simp only [hg, hd, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
          StateT.run_pure, support_pure] at hz ⊢ <;>
        (have hz' : z = _ := hz; subst hz'; exact ⟨rfl, by simp [gA, hg, hd]⟩)
    · rcases hd : ae.decrypt av₀.keys.pqr (aliceAD av₀) c with _ | m' <;>
        simp only [hg, hd, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind,
          StateT.run_pure, support_pure] at hz ⊢ <;>
        (have hz' : z = _ := hz; subst hz'; exact ⟨rfl, by simp [gA, hg]⟩)

theorem hg_init_mem (y : PQState t × GameL t C) (z)
    (hz : z ∈ support (((recipient prm (HG ae (HK o ae prm hasOPK kind enc uk tk kd))).init
      tk).run y)) :
    (z.1, z.2.1) ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).init
      tk).run y.1) ∧ z.2.2 = y.2 := by
  simp only [recipient] at hz ⊢
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz ⊢
  · simp only [StateT.run_pure, mem_support_pure_iff] at hz ⊢
    subst hz; exact ⟨rfl, rfl⟩
  rw [StateT.run_bind] at hz ⊢
  obtain ⟨a, ha, hz⟩ := support_bind_exists hz
  simp only [HG, liftS, StateT.run_mk, support_map, Set.mem_image] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, ?_⟩
  · rcases ha1 : a'.1 with _ | ⟨sess, hh⟩ <;>
      simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢ <;> rw [hz]
  · rcases ha1 : a'.1 with _ | ⟨sess, hh⟩ <;>
      simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;> rw [hz]

end GhostMem

section DeferKeys

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)


/-- The part of Alice's target path with ideal keys after her keys `v`, from an empty table. -/
def tFireK (uk' : AliceLT t Msg) (B : Bundle t) (y : EC t × t.Bytes × t.CT × GIn t)
    (v : Keys t) :
    StateT (PQState t) ProbComp (Option (AView t × Ans t (t.Bytes × t.CT) × Tag t)) := do
  modify fun st => { st with tgt := some ⟨y.2.1, y.2.1⟩, queried := st.queried ++ [y.2.2.2] }
  modify fun st => { st with table := st.table ++ [(y.2.2.2, v)] }
  match aliceTry { o with derive := fun _ _ _ _ _ => .ok v } prm uk' B (.ok y.1)
      (.ok (y.2.1, y.2.2.1)) with
  | .ok av => do
      modify fun st => { st with
        log := { st.log with alice := some ⟨B.kyber, y.2.2.1, y.2.1, aliceAD av,
          mkKM y.2.2.2 y.2.1⟩ }
        dhA := some y.2.2.2 }
      pure (some (av, .ok (y.2.1, y.2.2.1), (mkKM y.2.2.2 y.2.1, (y.2.2.2, true))))
  | .error _ => pure none

/-- **Alice's target path with ideal keys, split at the draw of her keys.** -/
theorem tPath_decK (g : Option (TgtSec t)) (uk' : AliceLT t Msg) (B : Bundle t)
    (kd : ProbComp (Keys t)) (s : PQState t) (htab : s.table = []) :
    (tPath o prm true (edOf enc .keysIdeal) g uk' B kd).run s = tPre o uk' B s >>= Sum.elim pure
      fun y => kd >>= fun v => (tFireK o prm uk' B y v).run s := by
  unfold tPath tPre
  simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, bind_assoc]
  refine bind_congr (m := ProbComp) fun ke => ?_
  rcases ke with ⟨_ | a, _ | ⟨ss, ct⟩⟩
  · simp
  · simp
  · simp
  · rcases hd : aliceDH o uk' B a with _ | dA
    · simp [hd]
    · simp only [hd, pure_bind, Sum.elim_inr, edOf, StateT.run_modify, kdf, ↓reduceIte,
        StateT.run_bind, StateT.run_get, htab, List.lookup_nil, Hybrids.liftM_run_st,
        bind_map_left, StateT.run_pure, tFireK, bind_assoc, pure_bind]
      refine bind_congr (m := ProbComp) fun v => ?_
      simp only [List.nil_append]
      rfl

theorem alice_partyK (kd : ProbComp (Keys t))
    (st : (initiator prm (HK o ae prm hasOPK kind enc uk tk kd)).State)
    (uk' : AliceLT t Msg) (hst : st = .start uk') (B : Bundle t) (s : PQState t) :
    ((initiator prm (HK o ae prm hasOPK kind enc uk tk kd)).step st (.bundle B)).run s =
      ((HK o ae prm hasOPK kind enc uk tk kd).alice uk' B).run s >>= contA ae prm uk' B := by
  subst hst
  simp only [initiator, StateT.run_bind]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases r with ⟨_ | ⟨av, enc, g⟩, s'⟩
  · rfl
  · simp only [contA, pqCore, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left,
      StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- **The steps of two key samplers agree** off the drawing step. -/
theorem conj_eqK (D kd₁ kd₂ : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t)
    (hx : ¬FiresE o prm kind none false tk (fun e => e.challengeDone) (fun e => e.challenge.state)
      q x) :
    ((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind enc uk tk kd₁) tk)
        q).run x =
      ((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind enc uk tk kd₂) tk)
        q).run x := by
  refine conjI_eq _ tk q x (flat_flat_step_q id id tk _ x.2 q ?_ ?_ ?_ fun _ => rfl)
  · intro w hw hd
    generalize hst : (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk kd₁) id id
      x.1).challenge.state = st
    have hst' : (x.1.challenge.state : AliceState t Msg (Tag t)) = st := hst
    cases st with
    | start uk' =>
      rcases w with B | ⟨wi, c⟩ | c
      · have hA : ((HK o ae prm hasOPK kind enc uk tk kd₁).alice uk' B).run x.2 =
            ((HK o ae prm hasOPK kind enc uk tk kd₂).alice uk' B).run x.2 := by
          simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hg : guardT o prm kind none false tk uk' B x.2 = true
          · have h1 : x.1.challengeDone = false := by
              rw [envMap_challengeDone] at hd; exact hd
            have h2 : FiresE o prm kind none false tk (fun e => e.challengeDone)
                (fun e => e.challenge.state) q x := ⟨uk', B, hw, h1, hst', hg⟩
            exact (hx h2).elim
          · rw [if_neg hg, if_neg hg]
        simp only [id]
        rw [alice_partyK o ae prm hasOPK kind enc uk tk kd₁ _ uk' rfl,
          alice_partyK o ae prm hasOPK kind enc uk tk kd₂ _ uk' rfl, hA]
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
    have := bob_step_map (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd₁)
      (HK o ae prm hasOPK kind enc uk tk kd₂) id id id x.2
      (fun _ _ _ _ => by simp; rfl) (fun _ _ _ _ _ => by simp [pqCore])
      (fun _ _ _ _ _ => by simp [pqCore]) ts.state w
    rw [hm] at this
    exact this
  · intro _
    have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
      funext mapB_id
    have := init_map (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd₁)
      (HK o ae prm hasOPK kind enc uk tk kd₂) id id id tk x.2 (by simp; rfl)
    rw [hm] at this
    exact this

/-- The flattened output of Alice's party step on the bundle `B` from the environment `e`. -/
abbrev foK (D : ProbComp (Keys t))
    (e : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D))) (B : Bundle t)
    (a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) :=
  ((chalNext prm (HK o ae prm hasOPK kind enc uk tk D) e (.bundle B) a.1).1,
    ((chalNext prm (HK o ae prm hasOPK kind enc uk tk D) e (.bundle B) a.1).2, a.2))

/-- **The drawing step of Alice's keys, split at the draw.** -/
theorem fire_decK (D kd : ProbComp (Keys t))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t)
    (uk' : AliceLT t Msg) (B : Bundle t) (hd : x.1.challengeDone = false)
    (hst : (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk')
    (hg : guardT o prm kind none false tk uk' B x.2 = true) (htab : x.2.table = []) :
    ((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind enc uk tk kd) tk)
        (.inr (.stepChallenge (.bundle B)))).run x =
      (tPre o uk' B x.2 >>= Sum.elim
        (fun r => (fun a => Sum.inl (foK o ae prm hasOPK kind enc uk tk D x.1 B a)) <$>
          contA ae prm uk' B r) (fun y => pure (Sum.inr y))) >>= Sum.elim pure
        fun y => kd >>= fun v => (tFireK o prm uk' B y v).run x.2 >>= fun r =>
          (foK o ae prm hasOPK kind enc uk tk D x.1 B) <$> contA ae prm uk' B r := by
  have hfo : ∀ a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t,
      Prod.map id (Prod.map (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk D) id id) id)
        ((chalNext prm (HK o ae prm hasOPK kind enc uk tk kd) (envMap id id x.1) (.bundle B)
          a.1).1, ((chalNext prm (HK o ae prm hasOPK kind enc uk tk kd) (envMap id id x.1)
          (.bundle B) a.1).2, a.2)) =
        foK o ae prm hasOPK kind enc uk tk D x.1 B a := by
    intro a
    have h := chalNext_envMap (H₁ := HK o ae prm hasOPK kind enc uk tk kd)
      (H₂ := HK o ae prm hasOPK kind enc uk tk D) id id (envMap id id x.1) (.bundle B) a.1
    rw [envMap_id_id, mapR_id] at h
    simp only [foK, ← h]
    rfl
  change Prod.map id (Prod.map (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk D) id id) id) <$>
    ((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk)
      (.inr (.stepChallenge (.bundle B)))).run (envMap id id x.1, x.2) = _
  have hd' : (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk kd) id id
      x.1).challengeDone = false := by rw [envMap_challengeDone]; exact hd
  have hst' : (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk kd) id id
      x.1).challenge.state = .start uk' := hst
  rw [flat_chal_run _ tk _ _ _ hd', alice_partyK o ae prm hasOPK kind enc uk tk kd _ uk' hst']
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
  rw [if_pos hg, tPath_decK o prm enc _ uk' B kd x.2 htab]
  simp only [bind_assoc]
  show Prod.map id (Prod.map (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk D) id id) id) <$>
    ((tPre o uk' B x.2 >>= fun r => Sum.elim pure (fun y => kd >>= fun v =>
      (tFireK o prm uk' B y v).run x.2) r >>= contA ae prm uk' B) >>=
      fun (a : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) =>
        pure ((chalNext prm (HK o ae prm hasOPK kind enc uk tk kd)
          (envMap id id x.1) (.bundle B) a.1).1, ((chalNext prm (HK o ae prm hasOPK kind enc uk tk
          kd) (envMap id id x.1) (.bundle B) a.1).2, a.2))) = _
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

theorem hinv_cast (gr : Bool) (kd₁ kd₂ : ProbComp (Keys t))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd₁)) × PQState t)
    (hx : HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk gr
      (kd := kd₁) x) :
    HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk gr
      (kd := kd₂) (envMap id id x.1, x.2) := by
  refine ⟨fun uk' h => ?_, fun h => ?_, hx.target, fun ts hts => ?_, hx.pub, hx.sorted, hx.eff⟩
  · rw [envMap_challenge_state] at h
    exact hx.start uk' h
  · refine hx.sent fun uk' h' => h uk' ?_
    rw [envMap_challenge_state]
    exact h'
  · simp only [envMap, List.mem_map] at hts
    obtain ⟨ts₀, h₀, rfl⟩ := hts
    simp only [tsMap, id]
    exact hx.bob ts₀ h₀

end DeferKeys



section DeferD

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S St K : Type} [SampleableType K]

open Classical in
/-- `run2_defer` with the split of each step before firing up to distribution. -/
theorem run2_defer' {P β Y : Type} (impl : P → QueryImpl spec (StateT S ProbComp))
    (smp : P → ProbComp β) (pE : β → P) (pL : P) (D : ProbComp β)
    (hpE : ∀ v, smp (pE v) = pure v) (hpL : smp pL = D) (stored : S → Option β)
    (inv : S → Prop)
    (hdec : ∀ q x, inv x → stored x = none →
      ∃ (pre : ProbComp ((spec.Range q × S) ⊕ Y)) (fire : Y → β → ProbComp (spec.Range q × S)),
        (∀ p, (impl p q).run x =ᵈ pre >>= Sum.elim pure fun y => smp p >>= fire y) ∧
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
      (∀ p, (impl p q).run x =ᵈ pre q x >>= Sum.elim pure fun y => smp p >>= fire q x y) ∧
      (∀ z, Sum.inl z ∈ support (pre q x) → inv z.2 ∧ stored z.2 = none) ∧
      (∀ y v, ∀ z ∈ support (fire q x y v), inv z.2 ∧ stored z.2 = some v) := by
    intro q x h
    simp only [pre, fire, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (hdec q x h.1 h.2))
  unfold run2
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) (EvalDistEq.bind_right _ fun b => ?_)
  have key2 := OracleComp.deferred_two_stage D (fun v => impl (pE v)) (impl pL) stored inv pre fire
    (fun q x v hx hn => by
      refine EvalDistEq.trans ((hspec q x ⟨hx, hn⟩).1 (pE v)) ?_
      simp only [hpE, pure_bind]
      exact EvalDistEq.rfl)
    (fun q x hx hn => by
      refine EvalDistEq.trans ((hspec q x ⟨hx, hn⟩).1 pL) ?_
      rw [hpL])
    (fun q x hx hn => (hspec q x ⟨hx, hn⟩).2.1)
    (fun q x y v hx hn => (hspec q x ⟨hx, hn⟩).2.2 y v)
    (fun q x v hx hv => by rw [h_after q x v hx hv])
    h_keep ch
    (fun z => (fun K1 => (z, if b then K1 else key z.2)) <$> drawK1 (key z.2))
    (fun _ m => (fun g => (m.1, g)) <$> po m.1.1 m.2) done hdone_inv hdone_st
    (fun w => pure (⟨b, w.1.1.1, w.1.1.2, w.1.2, w.2⟩ : Run2 S St)) s₀ h₀ hn₀
  simpa only [simulateQ_map, StateT.run_map, bind_map_left, map_bind, bind_assoc, pure_bind,
    Functor.map_map] using key2

end DeferD


section CastGen

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}

theorem envMap_initE (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
    (uk : AliceLT t Msg) :
    envMap (H₂ := H₂) id id (initE (prm := prm) (H := H₁) uk) = initE uk := rfl

theorem keyOf_cast (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) :
    (fun x : AKE.UAKE.Env (uakeSim prm H₁) × PQState t =>
      Flatten.keyOf (envMap (H₂ := H₂) id id x.1, x.2).1) = fun x => Flatten.keyOf x.1 := rfl

end CastGen

section DeferKeys2

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

theorem ki_cast (P : Keys t → Prop) (kd₁ kd₂ : ProbComp (Keys t))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd₁)) × PQState t)
    (hx : KI o ae prm hasOPK kind enc uk tk P kd₁ x) :
    KI o ae prm hasOPK kind enc uk tk P kd₂ (envMap id id x.1, x.2) := by
  refine ⟨hx.tab, fun uk' av enc' g h hg => ?_, fun uk' av enc' g h hg => ?_, fun ts hts => ?_⟩
  · rw [envMap_challenge_state] at h
    exact hx.alice uk' av enc' g h hg
  · rw [envMap_challenge_state] at h
    exact hx.fb uk' av enc' g h hg
  · simp only [envMap, List.mem_map] at hts
    obtain ⟨ts₀, h₀, rfl⟩ := hts
    simp only [tsMap, id]
    exact hx.bob ts₀ h₀

/-- The invariant of the deferral of Alice's keys. -/
def DI (D : ProbComp (Keys t))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t) : Prop :=
  HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk false
    (kd := D) x ∧ KI o ae prm hasOPK kind enc uk tk (fun _ => True) D x

theorem di_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (D p : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t)
    (hx : DI o ae prm hasOPK kind enc uk tk D x) (z)
    (hz : z ∈ support (((conjI (HK o ae prm hasOPK kind enc uk tk D)
      (HK o ae prm hasOPK kind enc uk tk p) tk) q).run x)) :
    DI o ae prm hasOPK kind enc uk tk D z.2 := by
  obtain ⟨z', hz', rfl⟩ := mem_conjI _ _ tk q x z hz
  have hx' : DI o ae prm hasOPK kind enc uk tk p (envMap id id x.1, x.2) :=
    ⟨hinv_cast o ae prm hasOPK kind enc uk tk false D p x hx.1,
      ki_cast o ae prm hasOPK kind enc uk tk _ D p x hx.2⟩
  have hed : ∀ ss, good ss → ∀ e ∈ support (edOf enc .keysIdeal none ss), good e := by
    intro ss hss e he
    simp only [edOf, support_pure, Set.mem_singleton_iff] at he
    rw [he]; exact hss
  have h1 := hinv_step (kd := p) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
    (kind := kind) (keysMode := true) (ed := edOf enc .keysIdeal) (gs := none) (gi := false)
    (rawTrue := false) (pin := none) (uk := uk) (tk := tk) (gr := false) valid shape good cipher
    h huk hlr hlr1 (fun h' => by cases h') (fun p' hp' => by cases hp') hed q _ hx'.1 z' hz'
  have h2 := kinv_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr
    (fun _ => True) p (fun _ _ => trivial) q _ hx' z' hz'
  exact ⟨hinv_cast o ae prm hasOPK kind enc uk tk false p D z'.2 h1,
    ki_cast o ae prm hasOPK kind enc uk tk _ p D z'.2 h2⟩

theorem bobKeys_app (kd : ProbComp (Keys t)) (tk' : BobLT t) (sess : BobSession t) (h : Bool)
    (w : Wire t) (s : PQState t) (z)
    (hz : z ∈ support (((HK o ae prm hasOPK kind enc uk tk kd).bobKeys tk' sess h w).run s)) :
    ∃ l, z.2.table = s.table ++ l := by
  simp only [pqCore] at hz
  rcases hp : bobPrefix o prm tk' sess w with _ | _ | p <;> simp only [hp] at hz
  · simp at hz; subst hz; exact ⟨[], by simp⟩
  · simp at hz; subst hz; exact ⟨[], by simp⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hz
  · obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := offPath_mem o p _ _ s z hz
    exact ⟨[], by rw [h8]; simp⟩
  · unfold tagPath at hz
    rcases hb : bobDH o p with _ | dB <;> simp only [hb] at hz
    · simp at hz; subst hz; exact ⟨[], by simp⟩
    simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    have hy2 : z.2 = y.2 := by
      rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz <;>
        (rw [StateT.run_pure, mem_support_pure_iff] at hz; rw [hz])
    rw [hy2]
    unfold kdf at hy
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hy
    rcases hl : List.lookup dB ({ s with queried := s.queried ++ [dB] } : PQState t).table with
      _ | ks <;> simp only [hl] at hy
    · simp only [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left, StateT.run_modify,
        pure_bind, StateT.run_pure, support_bind, support_map, Set.mem_iUnion, Set.mem_image,
        exists_prop, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨ks, -, hy⟩ := hy
      rw [hy]
      exact ⟨[(dB, ks)], rfl⟩
    · rw [StateT.run_pure, mem_support_pure_iff] at hy
      rw [hy]
      exact ⟨[], by simp⟩

theorem bob_step_app (kd : ProbComp (Keys t)) (st : BobState t Bool (Tag t)) (w : UMsg t C)
    (s : PQState t) (z)
    (hz : z ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).step st w).run s)) :
    ∃ l, z.2.table = s.table ++ l := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     simp at hz; subst hz; exact ⟨[], by simp⟩)
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  obtain ⟨l, hl⟩ := bobKeys_app o ae prm hasOPK kind enc uk tk kd tk₀ sess₀ hh₀ wi s y hy
  rcases hy1 : y.1 with _ | ⟨bv', g'⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨l, hl⟩
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m' <;> simp only [hd] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨l, hl⟩
  rw [StateT.run_bind, Hybrids.liftM_run_st, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  change z ∈ support (pure (_, y.2) : ProbComp _) at hz
  obtain rfl := (mem_support_pure_iff _ _).1 hz
  exact ⟨l, hl⟩

/-- A step in which Alice cannot start only appends to the table, and keeps the challenge
session done. -/
theorem flat_app (kd : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd)) × PQState t)
    (hNF : ∀ uk', (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk' →
      x.1.challengeDone = true) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk) q).run
      x)) :
    ∃ l, z.2.2.table = x.2.table ++ l := by
  rcases flat_mem _ tk q x.1 x.2 z hz with h | ⟨-, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩ |
    ⟨w, -, hd, a, ha, h⟩
  · rw [h]; exact ⟨[], by simp⟩
  · rw [h]
    rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
      x.2 a ha with ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]; exact ⟨[], by simp⟩
    · rw [h2]; exact ⟨[], by simp [afterOpenP]⟩
  · rw [h]
    exact bob_step_app o ae prm hasOPK kind enc uk tk kd _ w x.2 a ha
  · rw [h]
    rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk
      tk _ w x.2 a ha with ⟨-, h2⟩ | ⟨uk', B, y, hst, -⟩ | ⟨u1, u2, u3, u4, -, h3⟩
    · rw [h2]; exact ⟨[], by simp⟩
    · rw [hNF uk' hst] at hd; cases hd
    · rw [h3]; exact ⟨[], by simp⟩

omit [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq C] [SampleableType t.Key] in
theorem tFireK_table (uk' : AliceLT t Msg) (B : Bundle t) (y : EC t × t.Bytes × t.CT × GIn t)
    (v : Keys t) (s : PQState t) (r) (hr : r ∈ support ((tFireK o prm uk' B y v).run s)) :
    r.2.table = s.table ++ [(y.2.2.2, v)] := by
  unfold tFireK at hr
  simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hr
  split at hr
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    rw [hr]
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]

/-- A step that does not draw Alice's keys keeps her Diffie-Hellman part. -/
theorem flat_nofire (kd : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd)) × PQState t)
    (hF : ¬FiresE o prm kind none false tk (fun e => e.challengeDone)
      (fun e => e.challenge.state) q x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk) q).run
      x)) :
    z.2.2.dhA = x.2.dhA := by
  rcases flat_mem _ tk q x.1 x.2 z hz with h | ⟨-, a, ha, h⟩ | ⟨sid, w, ts, -, -, a, ha, h⟩ |
    ⟨w, hq, hd, a, ha, h⟩
  · rw [h]
  · rw [h]
    rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
      x.2 a ha with ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]
    · rw [h2]; rfl
  · rw [h]
    exact (bob_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk
      tk _ w x.2 a ha).2.2.1
  · rw [h]
    rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk
      tk _ w x.2 a ha with ⟨-, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨u1, u2, u3, u4, -, h3⟩
    · rw [h2]
    · have hya : a.2 = y.2 := by
        rcases hres with ⟨-, h3⟩ | ⟨_, _, _, _, -, h3⟩ <;> rw [h3]
      rw [hya]
      subst hw
      simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
      by_cases hg : guardT o prm kind none false tk uk' B x.2 = true
      · exact absurd ⟨uk', B, hq, hd, hst, hg⟩ hF
      · rw [if_neg hg] at hy
        rcases fbPath_mem o prm uk' B x.2 y hy with ⟨-, hy2⟩ | ⟨key, enc', av, rec, -, -, hyy⟩
        · rw [hy2]
        · rw [hyy]
    · rw [h3]

/-- The bad outcome of a step: the answers of the step with a done challenge session and the
table holding only the keys `v`. -/
def badC (D : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t)
    (y : EC t × t.Bytes × t.CT × GIn t) (v : Keys t) :=
  (fun z => (z.1, (Flatten.doneE x.1, { x.2 with table := [(y.2.2.2, v)] }))) <$>
    ((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk D) tk) q).run x

open Classical in
theorem fire_split (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (D : ProbComp (Keys t))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t)
    (uk' : AliceLT t Msg) (B : Bundle t) (hd : x.1.challengeDone = false)
    (hst : (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk')
    (hg : guardT o prm kind none false tk uk' B x.2 = true) (htab : x.2.table = [])
    (hDI : DI o ae prm hasOPK kind enc uk tk D x) :
    ∃ (pre : ProbComp (((UMsg t C ⊕ Unit) × AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc
        uk tk D)) × PQState t) ⊕
        (EC t × t.Bytes × t.CT × GIn t)))
      (fire : (EC t × t.Bytes × t.CT × GIn t) → Keys t →
        ProbComp ((UMsg t C ⊕ Unit) × AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk
            D)) × PQState t)),
      (∀ p, ((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind enc uk tk p) tk)
          (.inr (.stepChallenge (.bundle B)))).run x =ᵈ
        pre >>= Sum.elim pure fun y => id p >>= fire y) ∧
      (∀ z, Sum.inl z ∈ support pre → (DI o ae prm hasOPK kind enc uk tk D z.2 ∨
        (z.2.1.challengeDone = true ∧ z.2.2.table ≠ [])) ∧ z.2.2.table.head?.map Prod.snd = none) ∧
      (∀ y v, ∀ z ∈ support (fire y v), (DI o ae prm hasOPK kind enc uk tk D z.2 ∨
        (z.2.1.challengeDone = true ∧ z.2.2.table ≠ [])) ∧
        z.2.2.table.head?.map Prod.snd = some v) := by
  let pre := tPre o uk' B x.2 >>= Sum.elim
    (fun r => (fun a => Sum.inl (foK o ae prm hasOPK kind enc uk tk D x.1 B a)) <$>
      contA ae prm uk' B r) (fun y => pure (Sum.inr y))
  refine ⟨pre, fun y v => if Sum.inr y ∈ support pre then
    ((tFireK o prm uk' B y v).run x.2 >>= fun r =>
      (foK o ae prm hasOPK kind enc uk tk D x.1 B) <$> contA ae prm uk' B r)
    else pure ((Sum.inr () : UMsg t C ⊕ Unit),
      (Flatten.doneE x.1, { x.2 with table := [(y.2.2.2, v)] })),
    fun p => ?_, fun z hz => ?_, fun y v z hz => ?_⟩
  · rw [fire_decK o ae prm hasOPK kind enc uk tk D p x uk' B hd hst hg htab]
    refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
    rcases r with r | y
    · exact EvalDistEq.rfl
    · simp only [Sum.elim_inr, id]
      refine EvalDistEq.bind_congr_of_support _ fun v _ => ?_
      rw [if_pos hr]
      exact EvalDistEq.rfl
  · have hzD : z ∈ support (((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind
      enc uk tk D) tk)
        (.inr (.stepChallenge (.bundle B)))).run x) := by
      rw [fire_decK o ae prm hasOPK kind enc uk tk D D x uk' B hd hst hg htab]
      refine (mem_support_bind_iff _ _ _).2 ⟨Sum.inl z, hz, ?_⟩
      exact (mem_support_pure_iff _ _).2 rfl
    refine ⟨Or.inl (di_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk
        hlr hlr1 D D
      (.inr (.stepChallenge (.bundle B))) x hDI z hzD), ?_⟩
    obtain ⟨r, hr, hz⟩ := support_bind_exists hz
    rcases r with r | y
    · rw [tPre_inl o uk' B x.2 r hr] at hz
      rw [Sum.elim_inl, support_map] at hz
      obtain ⟨a, ha, he⟩ := hz
      have he' := Sum.inl.inj he
      subst he'
      have h1 : a.2 = x.2 := contA_state ae prm uk' B _ a ha
      show (a.2.table.head?.map Prod.snd) = none
      rw [h1, htab]; rfl
    · rw [Sum.elim_inr, mem_support_pure_iff] at hz
      cases hz
  · dsimp only at hz
    split_ifs at hz with hy
    · have hzv : z ∈ support (((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind
        enc uk tk (pure v)) tk)
          (.inr (.stepChallenge (.bundle B)))).run x) := by
        rw [fire_decK o ae prm hasOPK kind enc uk tk D (pure v) x uk' B hd hst hg htab]
        exact (mem_support_bind_iff _ _ _).2 ⟨Sum.inr y, hy, by simpa using hz⟩
      refine ⟨Or.inl (di_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
          D (pure v)
        (.inr (.stepChallenge (.bundle B))) x hDI z hzv), ?_⟩
      obtain ⟨r, hr, hz⟩ := support_bind_exists hz
      rw [support_map] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      have h1 := contA_state ae prm uk' B _ a ha
      have h2 := tFireK_table o prm uk' B y v x.2 r hr
      show (a.2.table.head?.map Prod.snd) = some v
      rw [h1, h2, htab]; rfl
    · rw [mem_support_pure_iff] at hz
      subst hz
      exact ⟨Or.inr ⟨rfl, by simp⟩, rfl⟩

/-- **Deferral of Alice's keys.** Drawing her keys first has the distribution of drawing them at her
target attempt. -/
theorem defer_keys (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (D : ProbComp (Keys t)) {St : Type}
    (key : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk D)) × PQState t →
      Option t.Key)
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    (D >>= fun v => run2 (conjI (HK o ae prm hasOPK kind enc uk tk D)
        (HK o ae prm hasOPK kind enc uk tk (pure v)) tk) (initE uk, PQState.init t)
        (fun x => (Flatten.doneE x.1, x.2)) key ch po) =ᵈ
      run2 (flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk D) tk)
        (initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2)) key ch po := by
  classical
  rw [← conjI_self]
  refine run2_defer' (Y := EC t × t.Bytes × t.CT × GIn t)
    (fun p => conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind enc uk tk p) tk)
    id pure D D (fun _ => rfl) rfl (fun x => x.2.table.head?.map Prod.snd)
    (fun x => DI o ae prm hasOPK kind enc uk tk D x ∨ (x.1.challengeDone = true ∧ x.2.table ≠ []))
    ?_ ?_ ?_ (fun x => (Flatten.doneE x.1, x.2)) ?_ (fun _ => rfl) key ch po _ ?_ rfl
  · intro q x hx hn
    have htab : x.2.table = [] := by
      rcases ht : x.2.table with _ | ⟨a, rest⟩
      · rfl
      · rw [ht] at hn; simp at hn
    have hDI : DI o ae prm hasOPK kind enc uk tk D x := by
      rcases hx with hx | hx
      · exact hx
      · exact absurd htab hx.2
    have hdA : x.2.dhA = none := by
      rcases hd : x.2.dhA with _ | dA
      · rfl
      · obtain ⟨KA, rest, ht, -⟩ := hDI.2.tab.2 dA hd
        rw [htab] at ht; cases ht
    by_cases hF : FiresE o prm kind none false tk (fun e => e.challengeDone)
        (fun e => e.challenge.state) q x
    · obtain ⟨uk', B, rfl, hd, hst, hg⟩ := hF
      obtain ⟨pre, fire, h1, h2, h3⟩ := fire_split o ae prm hasOPK kind enc uk tk valid shape good
        cipher h huk hlr hlr1 D x uk' B hd hst hg htab hDI
      exact ⟨pre, fire, h1, h2, h3⟩
    · refine ⟨Sum.inl <$> ((conjI (HK o ae prm hasOPK kind enc uk tk D) (HK o ae prm hasOPK kind enc
        uk tk D) tk) q).run x,
        fun y v => badC o ae prm hasOPK kind enc uk tk D q x y v, fun p => ?_, fun z hz => ?_,
        fun y v z hz => ?_⟩
      · rw [conj_eqK o ae prm hasOPK kind enc uk tk D p D q x hF]
        simp
      · simp only [support_map, Set.mem_image, Sum.inl.injEq, exists_eq_right] at hz
        have hDz := di_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1 D
            D q x hDI z hz
        refine ⟨Or.inl hDz, ?_⟩
        rw [conjI_self] at hz
        have hdz := flat_nofire o ae prm hasOPK kind enc uk tk D q x hF z hz
        show (z.2.2.table.head?.map Prod.snd) = none
        rw [hDz.2.tab.1 (by rw [hdz, hdA])]; rfl
      · unfold badC at hz
        rw [support_map] at hz
        obtain ⟨z', -, rfl⟩ := hz
        exact ⟨Or.inr ⟨rfl, by simp⟩, rfl⟩
  · intro q x v hx hv
    have hne : x.2.table ≠ [] := by intro h'; rw [h'] at hv; cases hv
    refine conj_eqK o ae prm hasOPK kind enc uk tk D D (pure v) q x ?_
    rintro ⟨uk', B, -, hd, hst, -⟩
    rcases hx with hx | hx
    · exact hne (hx.2.tab.1 (hx.1.start uk' hst).2.2.1)
    · simp only at hd; rw [hx.1] at hd; cases hd
  · intro q x v hx hv z hz
    have hne : x.2.table ≠ [] := by intro h'; rw [h'] at hv; cases hv
    have hz0 := hz
    obtain ⟨z', hz', rfl⟩ := mem_conjI _ _ tk q x z hz
    have hNF : ∀ uk', ((envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (pure v)) id id
        x.1).challenge.state : AliceState t Msg (Tag t)) = .start uk' →
        (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (pure v)) id id x.1).challengeDone =
          true := by
      intro uk' hst
      rw [envMap_challenge_state] at hst
      rw [envMap_challengeDone]
      rcases hx with hx | hx
      · exact absurd (hx.2.tab.1 (hx.1.start uk' hst).2.2.1) hne
      · exact hx.1
    obtain ⟨l, hl⟩ := flat_app o ae prm hasOPK kind enc uk tk (pure v) q
      (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (pure v)) id id x.1, x.2) hNF z' hz'
    have hst : (z'.2.2.table.head?.map Prod.snd) = some v := by
      rw [hl]
      rcases ht : x.2.table with _ | ⟨a, rest⟩
      · exact absurd ht hne
      · rw [ht] at hv; simpa using hv
    refine ⟨?_, hst⟩
    rcases hx with hx | hx
    · exact Or.inl (di_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1 D
        (pure v) q x hx _ hz0)
    · refine Or.inr ⟨?_, ?_⟩
      · have := (flat_done _ tk q _ x.2 (by rw [envMap_challengeDone]; exact hx.1) z' hz').1
        show (envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk D)) id id
            z'.2.1).challengeDone = true
        rw [envMap_challengeDone]; exact this
      · show z'.2.2.table ≠ []
        rw [hl]; intro h'; exact hne (List.append_eq_nil_iff.1 h').1
  · intro x hx
    rcases hx with hx | hx
    · exact Or.inl ⟨hx.1.done, ⟨hx.2.tab, hx.2.alice, hx.2.fb, hx.2.bob⟩⟩
    · exact Or.inr ⟨rfl, hx.2⟩
  · refine Or.inl ⟨hinv_init, ⟨⟨fun _ => rfl, fun dA hd => by cases hd⟩, ?_, ?_, ?_⟩⟩
    · intro uk' av enc' g h' _
      simp only [Flatten.initE] at h'
      rcases h' with h' | h' <;> cases h'
    · intro uk' av enc' g h' _
      simp only [Flatten.initE] at h'
      rcases h' with h' | h' <;> cases h'
    · intro ts hts
      simp [Flatten.initE] at hts

/-- The forgery on the tag after a successful target attempt, at the end of the challenge
stage. -/
def EvF (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
    (x : AKE.UAKE.Env (uakeSim prm H) × PQState t) : Prop :=
  TFired x.2 ∧ F5 (tgP (prm := prm) H) kind tk x.1 = true

theorem evF_cast (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
    (x : AKE.UAKE.Env (uakeSim prm H₁) × PQState t) :
    EvF prm kind tk H₂ (envMap id id x.1, x.2) ↔ EvF prm kind tk H₁ x := by
  unfold EvF
  rw [F5_keeps keeps_id (tgP (prm := prm) H₁) (tgP (prm := prm) H₂) (fun _ _ => Iff.rfl) kind tk tk
    rfl rfl x.1]

/-- **Deferral of Alice's keys for the forgery.** -/
theorem defer_pr (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (D : ProbComp (Keys t)) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let v ← D
       let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (pure v)) uk tk ch po}[
        EvF prm kind tk (HK o ae prm hasOPK kind enc uk tk (pure v)) r.sCh] =
      Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk D) uk tk ch po}[
        EvF prm kind tk (HK o ae prm hasOPK kind enc uk tk D) r.sCh] := by
  have hD := defer_keys o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1 D
    (fun x => Flatten.keyOf x.1) ch po
  unfold runH
  rw [← EvalDistEq.prEvent_eq hD]
  simp only [map_bind]
  refine Experiments.pe_congr _ _ _ fun v => ?_
  have hC := run2_conjI (prm := prm) (HK o ae prm hasOPK kind enc uk tk D)
    (HK o ae prm hasOPK kind enc uk tk (pure v)) tk (fun x => Flatten.keyOf x.1) ch po
    (initE uk, PQState.init t)
  rw [keyOf_cast, envMap_initE] at hC
  simp only at hC
  rw [← EvalDistEq.prEvent_eq hC, prEvent_map]
  have hE : ∀ r : Run2 (AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk (pure v))) ×
      PQState t) St, EvF prm kind tk (HK o ae prm hasOPK kind enc uk tk D)
        (Run2.map (Prod.map (envMap id id) id) r).sCh =
      EvF prm kind tk (HK o ae prm hasOPK kind enc uk tk (pure v)) r.sCh :=
    fun r => propext (evF_cast prm kind tk _ _ r.sCh)
  simp only [Function.comp_def, hE]

end DeferKeys2


section ProjF

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (dk k : t.Key)

/-- The ghost world of the fixed-key world `HK (kdP k)`. -/
abbrev HGk := HG ae (HK o ae prm hasOPK kind enc uk tk (kdP k))

/-- The invariant of the ghost world, read through the world without the ghost. -/
def JI (x : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) ×
    (PQState t × GameL t C)) : Prop :=
  HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk false
    (kd := kdP k) (envMap id id x.1, x.2.1) ∧
  KI o ae prm hasOPK kind enc uk tk (fun ks => ks.pqr = k) (kdP k) (envMap id id x.1, x.2.1)

theorem kdP_pqr (ks : Keys t) (hks : ks ∈ support (kdP k)) : ks.pqr = k := by
  simp only [kdP, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hks
  obtain ⟨r, -, c, -, rfl⟩ := hks
  rfl

theorem ji_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) ×
      (PQState t × GameL t C))
    (hx : JI o ae prm hasOPK kind enc uk tk k x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HGk o ae prm hasOPK kind enc uk tk k) tk) q).run
      x)) : JI o ae prm hasOPK kind enc uk tk k z.2 := by
  have hF := forget_ghost o ae prm hasOPK kind enc uk tk (kdP k) q x
  have hz' : (z.1, (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id z.2.1,
      z.2.2.1)) ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k))
      tk) q).run (envMap id id x.1, x.2.1)) := by
    rw [← hF, support_map]
    exact ⟨z, hz, rfl⟩
  have hed : ∀ ss, good ss → ∀ e ∈ support (edOf enc .keysIdeal none ss), good e := by
    intro ss hss e he
    simp only [edOf, support_pure, Set.mem_singleton_iff] at he
    rw [he]; exact hss
  exact ⟨hinv_step (kd := kdP k) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
    (kind := kind) (keysMode := true) (ed := edOf enc .keysIdeal) (gs := none) (gi := false)
    (rawTrue := false) (pin := none) (uk := uk) (tk := tk) (gr := false) valid shape good cipher
    h huk hlr hlr1 (fun h' => by cases h') (fun p' hp' => by cases hp') hed q _ hx.1 _ hz',
    kinv_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr
      (fun ks => ks.pqr = k) (kdP k) (kdP_pqr k) q _ hx _ hz'⟩

/-- A step keeps Alice's Diffie-Hellman part, or sets it from `none` and keeps the sessions of
Bob. -/
theorem dhA_or_sess (kd : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk kd)) × PQState t)
    (hx : HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk false
      (kd := kd) x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk) q).run
      x)) :
    z.2.2.dhA = x.2.dhA ∨ (x.2.dhA = none ∧ z.2.1.tSessions = x.1.tSessions) := by
  refine DecapsErr.flat_rel_q _ tk (HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none
    false false none uk tk false (kd := kd))
    (fun x z => z.2.dhA = x.2.dhA ∨ (x.2.dhA = none ∧ z.1.tSessions = x.1.tSessions)) q
    (fun _ _ => Or.inl rfl) ?_ ?_ ?_ (fun _ _ _ _ => Or.inl rfl) x hx z hz
  · intro e s w _ hP _ z hz
    rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk
      tk _ w s z hz with ⟨-, h2⟩ | ⟨uk', B, y, hst, -⟩ | ⟨u1, u2, u3, u4, -, h3⟩
    · exact Or.inl (by rw [h2])
    · refine Or.inr ⟨(hP.start uk' hst).2.2.1, ?_⟩
      generalize z.1 = r
      cases r <;> rfl
    · exact Or.inl (by rw [h3])
  · intro e s sid ts w _ _ _ z hz
    exact Or.inl (bob_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false
      none uk tk _ w s z hz).2.2.1
  · intro e s _ _ z hz
    left
    rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
      s z hz with ⟨-, h2⟩ | ⟨r, -, h2, -⟩
    · rw [h2]
    · rw [h2]; rfl

theorem bF_eq (d₁ d₂ : Option (GIn t)) (st : BobState t Bool (Tag t))
    (hno : ∀ tk' s h bv g, st = .done tk' s h bv g → g.2.2 = false) :
    bF dk d₁ st = bF dk d₂ st := by
  rcases st with _ | ⟨tk', s, h⟩ | ⟨tk', s, h, bv, g⟩
  · rfl
  · rfl
  · have hg := hno tk' s h bv g rfl
    simp only [bF, bvF, tOn, hg, Bool.false_and]

theorem bobOut_bF (d : Option (GIn t)) (st : BobState t Bool (Tag t)) :
    bobOut (bF dk d st) = bobOut st := by
  rcases st with _ | ⟨tk', s, h⟩ | ⟨tk', s, h, bv, g⟩
  · rfl
  · rfl
  · simp only [bF, bobOut, bvF]
    split_ifs <;> rfl

theorem envMap_bF {H₁ : Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp)}
    {H₂ : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (d₁ d₂ : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (h : ∀ ts ∈ e.tSessions, bF dk d₁ ts.state = bF dk d₂ ts.state) :
    envMap (H₂ := H₂) (aF dk) (bF dk d₁) e = envMap (H₂ := H₂) (aF dk) (bF dk d₂) e := by
  simp only [envMap]
  congr 1
  refine List.map_congr_left fun ts hts => ?_
  simp only [tsMap, h ts hts]

/-- The state of `aeRed₅` under the INT-CTXT game for a state of the ghost world. -/
def πF (x : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) ×
    (PQState t × GameL t C)) :
    (AKE.UAKE.Env (uakeSim prm (aeHooks o ae prm msg hasOPK kind .pq false dk uk tk)) ×
      RedState t) × GameL t C :=
  ((envMap (aF dk) (bF dk x.2.1.dhA) x.1, (ρF dk x.2).1), (ρF dk x.2).2)

/-- **The ghost world projects to `aeRed₅`** step by step. -/
theorem ja_stepF (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) ×
      (PQState t × GameL t C))
    (hx : JI o ae prm hasOPK kind enc uk tk k x) :
    Prod.map id (πF o ae prm msg hasOPK kind enc uk tk dk k) <$>
        ((flatImpl (prm := prm) (HGk o ae prm hasOPK kind enc uk tk k) tk) q).run x =ᵈ
      ((compI (prm := prm) (AEAD.ctxtDecImpl ae k) (aeHooks o ae prm msg hasOPK kind .pq false dk
        uk tk) tk) q).run (πF o ae prm msg hasOPK kind enc uk tk dk k x) := by
  have hC := comp_map_step (prm := prm) (AEAD.ctxtDecImpl ae k)
    (HGk o ae prm hasOPK kind enc uk tk k) (aeHooks o ae prm msg hasOPK kind .pq false dk uk tk)
    (aF dk) (bF dk x.2.1.dhA) (ρF dk) tk tk x.1 x.2 ?_ ?_ ?_ (bobOut_bF dk _) q
  · refine EvalDistEq.trans ?_ hC
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    have hF := forget_ghost o ae prm hasOPK kind enc uk tk (kdP k) q x
    have hz' : (z.1, (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id z.2.1,
        z.2.2.1)) ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k))
        tk) q).run (envMap id id x.1, x.2.1)) := by
      rw [← hF, support_map]
      exact ⟨z, hz, rfl⟩
    have hor := dhA_or_sess o ae prm hasOPK kind enc uk tk (kdP k) q _ hx.1 _ hz'
    have heq : envMap (H₂ := aeHooks o ae prm msg hasOPK kind .pq false dk uk tk) (aF dk)
        (bF dk z.2.2.1.dhA) z.2.1 = envMap (aF dk) (bF dk x.2.1.dhA) z.2.1 := by
      rcases hor with h1 | ⟨h0, h2⟩
      · simp only at h1; rw [h1]
      · refine envMap_bF prm dk _ _ _ fun ts hts => ?_
        have hm : tsMap id ts ∈ (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id
            x.1).tSessions := by
          have h2' : (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id
              z.2.1).tSessions = (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id
              x.1).tSessions := h2
          rw [← h2']
          simp only [envMap, List.mem_map]
          exact ⟨ts, hts, rfl⟩
        refine bF_eq dk _ _ _ fun tk' s' h' bv g hd => ?_
        by_contra hg
        have hb := hx.2.bob _ hm tk' s' h' bv g (by simp only [tsMap, id]; exact hd)
          (by simpa using hg)
        simp only at h0
        rw [h0] at hb
        cases hb
    show pure (Prod.map id (πF o ae prm msg hasOPK kind enc uk tk dk k) z) =ᵈ pure _
    simp only [Prod.map, πF, heq, id]
    exact EvalDistEq.rfl
  · intro w _
    refine alice_g o ae prm msg hasOPK kind enc uk tk dk valid shape good cipher h k hlr x.2
      (fun c pk hm => (hx.1.pub c pk hm).2.1) _ (fun uk' hs' => ?_)
      (fun uk' av enc' g hs' hg => ?_) w
    · have hs'' : ((envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id
          x.1).challenge.state : AliceState t Msg (Tag t)) = .start uk' := by
        rw [envMap_challenge_state]; exact hs'
      obtain ⟨rfl, -, hd, -⟩ := hx.1.start uk' hs''
      exact ⟨huk, hd, hx.2.tab.1 hd⟩
    · have hs'' : ((envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdP k)) id id
          x.1).challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc' g := by
        rw [envMap_challenge_state]; exact hs'
      exact (hx.2.alice uk' av enc' g (Or.inl hs'') hg).1
  · intro sid ts w _ _
    exact bob_g o ae prm msg hasOPK kind enc uk tk dk k x.2 hx.2.tab ts.state w
  · exact init_g o ae prm msg hasOPK kind enc uk tk dk k x.2.1.dhA x.2

/-- A session of Bob done on the tag of the target path at `dA`, with the associated data `ad`,
that accepted before `bound`. -/
def TagDoneG {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp)}
    (ts : AKE.UAKE.TSession (uakeSim prm H)) (dA : GIn t) (ad : t.Pub × t.Pub × t.PK)
    (bound : ℕ) : Prop :=
  (∃ tk' s h bv g, (ts.state : BobState t Bool (Tag t)) = .done tk' s h bv g ∧
    g.2 = (dA, true) ∧ bobAD bv = ad) ∧
  (∃ kk, ts.key = some (some kk)) ∧
    ∃ ti, AKE.UAKE.acceptTime ts.transcript = some ti ∧ ti < bound

theorem tagDoneG_mono {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp)}
    {ts : AKE.UAKE.TSession (uakeSim prm H)} {dA : GIn t} {ad : t.Pub × t.Pub × t.PK} {b b' : ℕ}
    (h : TagDoneG prm ts dA ad b) (hb : b ≤ b') : TagDoneG prm ts dA ad b' :=
  ⟨h.1, h.2.1, by obtain ⟨ti, h1, h2⟩ := h.2.2; exact ⟨ti, h1, by omega⟩⟩

/-- The pathwise invariant of the ghost world: every pair of the ghost log comes from a session
of Bob done on the tag of the target path that accepted before the clock; and once Alice is done
on the target path, the ghost flag is set or such a session with her associated data accepted no
later than her. -/
def FG {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp)}
    (x : AKE.UAKE.Env (uakeSim prm H) × (PQState t × GameL t C)) : Prop :=
  (∀ p ∈ x.2.2.1, ∃ dA, x.2.1.dhA = some dA ∧ ∃ ts ∈ x.1.tSessions,
    TagDoneG prm ts dA p.1 x.1.clock) ∧
  ∀ uk' av enc' g, (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g →
    g.2.2 = true → x.2.2.2 = true ∨ ∃ tc, AKE.UAKE.acceptTime x.1.challenge.transcript = some tc ∧
      ∃ ts ∈ x.1.tSessions, TagDoneG prm ts g.2.1 (aliceAD av) (tc + 1)

theorem gA_fst (st : AliceState t Msg (Tag t)) (w : UMsg t C) (G : GameL t C) :
    (gA ae st w G).1 = G.1 := by
  rcases st with _ | ⟨uk', av, enc', g⟩ | _ <;> rcases w with _ | _ | c <;> try rfl
  simp only [gA]; split_ifs <;> rfl

theorem gA_mono (st : AliceState t Msg (Tag t)) (w : UMsg t C) (G : GameL t C)
    (h : G.2 = true) : (gA ae st w G).2 = true := by
  rcases st with _ | ⟨uk', av, enc', g⟩ | _ <;> rcases w with _ | _ | c <;> try exact h
  simp only [gA]; split_ifs <;> simp [h]

theorem alice_complete (kd : ProbComp (Keys t)) (uk' : AliceLT t Msg) (av : AView t)
    (enc' : Ans t (t.Bytes × t.CT)) (g : Tag t) (w : UMsg t C) (s : PQState t) (z)
    (hz : z ∈ support (((initiator prm (HK o ae prm hasOPK kind enc uk tk kd)).step
      (.sent uk' av enc' g) w).run s))
    (hc : z.1 ≠ .reject) : ∃ c m, w = .confirmation c ∧ ae.decrypt av.keys.pqr (aliceAD av) c =
        some m := by
  rcases w with B | ⟨wi, c⟩ | c
  · simp only [initiator, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hc; exact absurd rfl hc
  · simp only [initiator, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hc; exact absurd rfl hc
  · refine ⟨c, ?_⟩
    simp only [initiator, pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp only [hd, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz] at hc; exact absurd rfl hc
    · exact ⟨m, rfl, rfl⟩

/-- **The pathwise invariant** of the ghost world is kept by every step. -/
theorem fg_step (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) × (PQState t ×
        GameL t C))
    (hJ : JI o ae prm hasOPK kind enc uk tk k x) (hx : FG prm x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HGk o ae prm hasOPK kind enc uk tk k) tk) q).run
        x)) : FG prm z.2 := by
  refine DecapsErr.flat_rel_q _ tk (fun y => JI o ae prm hasOPK kind enc uk tk k y ∧ FG prm y)
    (fun _ y => FG prm y) q (fun _ h => h.2) ?_ ?_ ?_ ?_ x ⟨hJ, hx⟩ z hz
  · intro e s w _ hy hd z hz
    obtain ⟨hJ, f1, f2⟩ := hy
    obtain ⟨hzK, hG⟩ := hg_alice_mem o ae prm hasOPK kind enc uk tk (kdP k) _ w s z hz
    have hstart : ∀ uk', (e.challenge.state : AliceState t Msg (Tag t)) = .start uk' →
        s.1.dhA = none := fun uk' h' =>
      (hJ.1.start uk' (by rw [envMap_challenge_state]; exact h')).2.2.1
    rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk
        tk (kd := kdP k) _ w s.1 _ hzK with ⟨h1, h2⟩ |
      ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨uk', av, enc', g, hst, hzz⟩
    · simp only at h1 h2
      rw [h1]
      have hL : z.2.2.1 = s.2.1 := by rw [hG]; exact gA_fst ae _ w s.2
      have hW : s.2.2 = true → z.2.2.2 = true := fun hw' => by rw [hG]; exact gA_mono ae _ w s.2 hw'
      refine ⟨fun p hp => ?_, fun uk'' av' enc'' g' hd' hg' => ?_⟩
      · rw [hL] at hp
        obtain ⟨dA, hdA, ts, hts, htd⟩ := f1 p hp
        exact ⟨dA, by rw [h2]; exact hdA, ts, hts, htd⟩
      · rcases f2 uk'' av' enc'' g' hd' hg' with hw' | hr'
        · exact Or.inl (hW hw')
        · exact Or.inr hr'
    · subst hw
      have hdA0 := hstart uk' hst
      have hL : z.2.2.1 = s.2.1 := by rw [hG, hst]; rfl
      have hLe : s.2.1 = [] := by
        rcases hL0 : s.2.1 with _ | ⟨p, rest⟩
        · rfl
        · obtain ⟨dA, hdA, -⟩ := f1 p (by rw [hL0]; exact List.mem_cons_self)
          rw [hdA0] at hdA; cases hdA
      refine ⟨fun p hp => ?_, fun uk'' av' enc'' g' hd' _ => ?_⟩
      · rw [hL, hLe] at hp; cases hp
      · exfalso
        rcases hres with ⟨-, hz1⟩ | ⟨av, enc, g, w', -, hz1⟩
        · have h' : z.1 = .reject := congrArg Prod.fst hz1
          rw [h'] at hd'
          change (e.challenge.state : AliceState t Msg (Tag t)) = _ at hd'
          rw [hst] at hd'; cases hd'
        · have h' : z.1 = .acceptAndSend (.sent uk' av enc g) w' false := congrArg Prod.fst hz1
          rw [h'] at hd'
          cases hd'
    · have hz1 : z.1 = .complete (.done uk' av enc' g) := congrArg Prod.fst hzz
      have hz2 : z.2.1 = s.1 := congrArg Prod.snd hzz
      obtain ⟨c, m, rfl, hdec⟩ := alice_complete o ae prm hasOPK kind enc uk tk (kdP k) uk' av enc'
        g w s.1 _ (by rw [← hst]; exact hzK) (by simp only; rw [hz1]; exact fun h' => by cases h')
      rw [hz1]
      have hG' : z.2.2 = gA ae (.sent uk' av enc' g) (.confirmation c) s.2 := by rw [hG, hst]
      refine ⟨fun p hp => ?_, fun uk'' av' enc'' g' hd' hg' => ?_⟩
      · have hp' : p ∈ s.2.1 := by
          rw [hG'] at hp; simp only [gA] at hp; split_ifs at hp <;> exact hp
        obtain ⟨dA, hdA, ts, hts, htd⟩ := f1 p hp'
        exact ⟨dA, by rw [hz2]; exact hdA, ts, hts,
          tagDoneG_mono prm htd (by simp [chalNext, AKE.UAKE.recordOne])⟩
      · change AliceState.done uk' av enc' g = _ at hd'
        cases hd'
        have hka := hJ.2.alice uk' av enc' g
          (Or.inl (by rw [envMap_challenge_state]; exact hst)) hg'
        by_cases hin : (aliceAD av, c) ∈ s.2.1
        · obtain ⟨dA, hdA, ts, hts, htd⟩ := f1 _ hin
          have hdA' : s.1.dhA = some g.2.1 := hka.2
          rw [hdA'] at hdA
          cases hdA
          exact Or.inr ⟨e.clock, by simp [chalNext, AKE.UAKE.recordOne, AKE.UAKE.acceptTime], ts,
            hts, tagDoneG_mono prm htd (Nat.le_succ _)⟩
        · left
          rw [hG']
          simp [gA, hg', hdec, hin]
  · intro e s sid ts w hy hts hk z hz
    obtain ⟨hJ, f1, f2⟩ := hy
    obtain ⟨hzK, hG⟩ := hg_bob_mem o ae prm hasOPK kind enc uk tk (kdP k) _ w s z hz
    obtain ⟨hr, -, hdA, -⟩ := bob_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none
        false false none uk tk (kd := kdP k) _ w s.1 _ hzK
    simp only at hdA
    have hkey : ∀ t', e.tSessions[sid]? = some t' → ¬ ∃ kk, t'.key = some kk := by
      intro t' h' ⟨kk, hkk⟩; rw [hts] at h'; cases h'; rw [hk] at hkk; cases hkk
    rcases hr with hr | ⟨tk', sess, hh, bv, g, w', hst, hr⟩
    · simp only at hr
      rw [hr]
      have hG' : z.2.2 = s.2 := by rw [hG, hr]; rfl
      change FG prm (e, z.2)
      refine ⟨fun p hp => ?_, fun uk'' av' enc'' g' hd' hg' => ?_⟩
      · rw [hG'] at hp
        obtain ⟨dA, hdA', ts', hts', htd⟩ := f1 p hp
        exact ⟨dA, by rw [hdA]; exact hdA', ts', hts', htd⟩
      · rw [hG']; exact f2 uk'' av' enc'' g' hd' hg'
    · simp only at hr
      rw [hr]
      have hlt : sid < e.tSessions.length := by
        rcases List.getElem?_eq_some_iff.1 hts with ⟨hl, -⟩; exact hl
      have hmem : ∀ ts' ∈ e.tSessions, (∃ kk, ts'.key = some kk) →
          ts' ∈ (tNext prm (HGk o ae prm hasOPK kind enc uk tk k) e sid ts w
            (.acceptAndSend (.done tk' sess hh bv g) w' true)).2.tSessions :=
        fun ts' h' hk' => mem_set_of_key (fun t' => ∃ kk, t'.key = some kk) h' hk' hkey
      have hclock : e.clock ≤ (tNext prm (HGk o ae prm hasOPK kind enc uk tk k) e sid ts w
          (.acceptAndSend (.done tk' sess hh bv g) w' true)).2.clock := by
        simp [tNext, AKE.UAKE.recordOne]; omega
      have hold : ∀ p ∈ s.2.1, ∃ dA, z.2.1.dhA = some dA ∧ ∃ ts' ∈ (tNext prm (HGk o ae prm hasOPK
          kind enc uk tk k) e sid ts w
          (.acceptAndSend (.done tk' sess hh bv g) w' true)).2.tSessions,
          TagDoneG prm ts' dA p.1 (tNext prm (HGk o ae prm hasOPK kind enc uk tk k) e sid ts w
            (.acceptAndSend (.done tk' sess hh bv g) w' true)).2.clock := by
        intro p hp
        obtain ⟨dA, hdA', ts', hts', htd⟩ := f1 p hp
        exact ⟨dA, by rw [hdA]; exact hdA', ts', hmem ts' hts' (let ⟨kk, hkk⟩ := htd.2.1;
          ⟨some kk, hkk⟩), tagDoneG_mono prm htd hclock⟩
      refine ⟨fun p hp => ?_, fun uk'' av' enc'' g' hd' hg' => ?_⟩
      · rw [hG, hr] at hp
        rcases w' with B' | ⟨wi', c'⟩ | c'
        · exact hold p hp
        · exact hold p hp
        · simp only [gB] at hp
          split_ifs at hp with htg
          · rcases List.mem_append.1 hp with hp | hp
            · exact hold p hp
            · simp only [List.mem_singleton] at hp
              subst hp
              simp only [tOn, Bool.and_eq_true, decide_eq_true_eq] at htg
              refine ⟨g.2.1, by rw [hdA]; exact htg.2, _, List.mem_set hlt _,
                ⟨⟨tk', sess, hh, bv, g, rfl, Prod.ext rfl htg.1, rfl⟩, ⟨_, rfl⟩, e.clock +
                    1, ?_, ?_⟩⟩
              · simp [AKE.UAKE.acceptTime, AKE.UAKE.recordOne]
              · simp [tNext, AKE.UAKE.recordOne]
          · exact hold p hp
      · have hw : z.2.2.2 = s.2.2 := by
          rw [hG, hr]
          rcases w' with B' | ⟨wi', c'⟩ | c'
          · rfl
          · rfl
          · simp only [gB]; split_ifs <;> rfl
        rw [hw]
        rcases f2 uk'' av' enc'' g' (by simpa [tNext] using hd') hg' with h' |
          ⟨tc, htc, ts', hts', htd⟩
        · exact Or.inl h'
        · exact Or.inr ⟨tc, by simpa [tNext] using htc, ts',
            hmem ts' hts' (let ⟨kk, hkk⟩ := htd.2.1; ⟨some kk, hkk⟩), htd⟩
  · intro e s _ hy z hz
    obtain ⟨hJ, f1, f2⟩ := hy
    obtain ⟨hzK, hG⟩ := hg_init_mem o ae prm hasOPK kind enc uk tk (kdP k) s z hz
    have hdA : z.2.1.dhA = s.1.dhA := by
      rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
          (kd := kdP k) s.1 _ hzK with ⟨-, h2⟩ | ⟨r, -, h2, -⟩
      · simp only at h2; rw [h2]
      · simp only at h2; rw [h2]; rfl
    have hclock : e.clock ≤ (openNext prm (HGk o ae prm hasOPK kind enc uk tk k) e
        z.1).2.clock := by
      generalize z.1 = res
      cases res <;> simp [openNext, AKE.UAKE.recordOpt, AKE.UAKE.recordOne]
    refine ⟨fun p hp => ?_, fun uk' av enc' g hd' hg' => ?_⟩
    · rw [hG] at hp
      obtain ⟨dA, hdA', ts', hts', htd⟩ := f1 p hp
      exact ⟨dA, by rw [hdA]; exact hdA', ts', by simp [openNext, hts'], tagDoneG_mono prm
          htd hclock⟩
    · rw [hG]
      rcases f2 uk' av enc' g hd' hg' with h' | ⟨tc, htc, ts', hts', htd⟩
      · exact Or.inl h'
      · exact Or.inr ⟨tc, htc, ts', by simp [openNext, hts'], htd⟩
  · intro e s sid hy
    obtain ⟨hJ, f1, f2⟩ := hy
    have hc : (revealNext prm (HGk o ae prm hasOPK kind enc uk tk k) e sid).2.challenge =
        e.challenge ∧
        (revealNext prm (HGk o ae prm hasOPK kind enc uk tk k) e sid).2.clock = e.clock := by
      unfold revealNext; split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    have hmem : ∀ ts' ∈ e.tSessions, ∃ ts'' ∈ (revealNext prm (HGk o ae prm hasOPK kind enc uk tk k)
        e sid).2.tSessions,
        ts''.state = ts'.state ∧ ts''.key = ts'.key ∧ ts''.transcript = ts'.transcript := by
      intro ts' hts'
      simp only [revealNext]
      rcases h : e.tSessions[sid]? with _ | ts
      · exact ⟨ts', hts', rfl, rfl, rfl⟩
      · rcases hk : ts.key with _ | kk
        · simp only [hk]; exact ⟨ts', hts', rfl, rfl, rfl⟩
        · simp only [hk]
          by_cases heq : ts' = ts
          · subst heq
            exact ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 h).1 _, rfl, hk.symm, rfl⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hts'
            refine ⟨_, ?_, rfl, rfl, rfl⟩
            by_cases hs : i = sid
            · subst hs; rw [List.getElem?_eq_getElem hi] at h; cases h; exact absurd rfl heq
            · rw [List.mem_iff_getElem]
              exact ⟨i, by simpa using hi, by rw [List.getElem_set_ne (Ne.symm hs)]⟩
    have htd : ∀ ts' ∈ e.tSessions, ∀ dA ad b, TagDoneG prm ts' dA ad b →
        ∃ ts'' ∈ (revealNext prm (HGk o ae prm hasOPK kind enc uk tk k) e sid).2.tSessions, TagDoneG
            prm ts'' dA ad b := by
      intro ts' hts' dA ad b h
      obtain ⟨ts'', h1, h2, h3, h4⟩ := hmem ts' hts'
      refine ⟨ts'', h1, ?_⟩
      unfold TagDoneG at h ⊢
      rw [h2, h3, h4]; exact h
    refine ⟨fun p hp => ?_, fun uk' av enc' g hd' hg' => ?_⟩
    · obtain ⟨dA, hdA, ts', hts', h⟩ := f1 p hp
      obtain ⟨ts'', h1, h2⟩ := htd ts' hts' _ _ _ h
      exact ⟨dA, hdA, ts'', h1, by rw [hc.2]; exact h2⟩
    · have hd'' : (e.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g := by
        rw [← hc.1]; exact hd'
      rcases f2 uk' av enc' g hd'' hg' with h | ⟨tc, htc, ts', hts', h⟩
      · exact Or.inl h
      · obtain ⟨ts'', h1, h2⟩ := htd ts' hts' _ _ _ h
        exact Or.inr ⟨tc, by rw [hc.1]; exact htc, ts'', h1, h2⟩

open Classical in
/-- **Pathwise flag.** A forgery on the tag of the target path after a successful target attempt
sets the ghost flag. -/
theorem forge_won_pq (x : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) ×
    (PQState t × GameL t C))
    (hJ : JI o ae prm hasOPK kind enc uk tk k x) (hF : FG prm x) (hT : TFired x.2.1)
    (hM : F5 (tgP (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k))) kind tk (envMap id id
        x.1) = true) : x.2.2.2 = true := by
  simp only [F5, simForge, crOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    at hM
  obtain ⟨⟨hK, hnp⟩, -⟩ := hM
  rw [keyOf, envMap_challenge_state] at hK
  rcases hst : (x.1.challenge.state : AliceState t Msg (Tag t)) with uk' | ⟨uk', av, enc', g⟩ |
    ⟨uk', av, enc', g⟩
  · rw [hst] at hK; simp [aliceOut] at hK
  · rw [hst] at hK; simp [aliceOut] at hK
  have hst' : ((envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdP k))) id id
      x.1).challenge.state : AliceState t Msg (Tag t)) =
      .done uk' av enc' g := by rw [envMap_challenge_state]; exact hst
  by_cases hg : g.2.2 = true
  · rcases hF.2 uk' av enc' g hst hg with hw | ⟨tc, htc, ts, hts, ⟨tk', s', h', bv, g', hsd, hg',
      had⟩, ⟨kk, hkk⟩, ti, hti, hlt⟩
    · exact hw
    · exfalso
      apply of_decide_eq_false hnp
      refine ⟨tsMap id ts, by simp only [envMap, List.mem_map]; exact ⟨ts, hts, rfl⟩,
        ⟨kk, hkk⟩, ?_, tc, ti, htc, hti, by omega⟩
      refine ⟨uk', av, enc', g, tk', s', h', bv, g', hst', ?_, ?_, had.symm⟩
      · simp only [tsMap, id]; exact hsd
      · rw [hg']; exact Prod.ext rfl hg
  · exfalso
    have := hJ.2.fb uk' av enc' g (Or.inr hst') (by simpa using hg)
    unfold TFired at hT
    simp only at this
    rw [this] at hT
    cases hT

theorem ji_init : JI o ae prm hasOPK kind enc uk tk k
    ((initE uk, (PQState.init t, ([], false))) :
      AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) × (PQState t × GameL
          t C)) := by
  refine ⟨hinv_init, ⟨⟨fun _ => rfl, fun dA hd => by cases hd⟩, ?_, ?_, ?_⟩⟩
  · intro uk' av enc' g h' _
    rcases h' with h' | h' <;> cases h'
  · intro uk' av enc' g h' _
    rcases h' with h' | h' <;> cases h'
  · intro ts hts
    simp [Flatten.initE, envMap] at hts

theorem fg_init : FG prm ((initE uk, (PQState.init t, ([], false))) :
    AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) × (PQState t × GameL t C)) :=
  ⟨fun p hp => (by cases hp), fun uk' av enc' g h' _ => (by cases h')⟩

/-- **The forgery stage of the fixed-key world**: a forgery on the tag of the target path after a
successful target attempt has at most the probability of a win of `aeRed₅` in the INT-CTXT game
for the key `k`. -/
theorem forge_stage (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St) :
    Pr{let z ← (simulateQ (flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k)) tk)
           ch).run (initE uk, PQState.init t)}[
        TFired z.2.2 ∧ F5 (tgP (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k))) kind tk
            z.2.1 = true] ≤
      Pr{let w ← (simulateQ (compI (prm := prm) (AEAD.ctxtDecImpl ae k)
          (aeHooks o ae prm msg hasOPK kind .pq false dk uk tk) tk) ch).run
          ((initE uk, RedState.init), (([], false) : GameL t C))}[w.2.2.2 = true] := by
  let x₀ : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) × (PQState t ×
      GameL t C) :=
    (initE uk, (PQState.init t, ([], false)))
  have hG := Proj.proj_sim_dist (flatImpl (prm := prm) (HGk o ae prm hasOPK kind enc uk tk k) tk)
      (flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k)) tk)
    (fun _ => True) (fun y => (envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdP k))) id id y.1,
        y.2.1)) (fun _ _ _ _ _ => trivial)
    (fun q y _ => by rw [forget_ghost o ae prm hasOPK kind enc uk tk (kdP k) q y]) ch x₀ trivial
  have hO := Proj.proj_sim_dist (flatImpl (prm := prm) (HGk o ae prm hasOPK kind enc uk tk k) tk) _
    (JI o ae prm hasOPK kind enc uk tk k) (πF o ae prm msg hasOPK kind enc uk tk dk k)
    (fun q y hy z hz => ji_step o ae prm hasOPK kind enc uk tk k valid shape good cipher h huk
      hlr hlr1 q y hy z hz)
    (fun q y hy => ja_stepF o ae prm msg hasOPK kind enc uk tk dk k valid shape good cipher h huk
      hlr q y hy) ch x₀ (ji_init o ae prm hasOPK kind enc uk tk k)
  have h1 : (fun y : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc uk tk k)) × (PQState t
      × GameL t C) =>
      (envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdP k))) id id y.1, y.2.1)) x₀ = (initE uk,
          PQState.init t) := rfl
  have h2 : πF o ae prm msg hasOPK kind enc uk tk dk k x₀ =
      ((initE uk, RedState.init), (([], false) : GameL t C)) := rfl
  have hG' : Prod.map id (fun y : AKE.UAKE.Env (uakeSim prm (HGk o ae prm hasOPK kind enc
      uk tk k)) ×
      (PQState t × GameL t C) => (envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdP k))) id id
          y.1, y.2.1)) <$>
      (simulateQ (flatImpl (prm := prm) (HGk o ae prm hasOPK kind enc uk tk k) tk) ch).run x₀ =ᵈ
      (simulateQ (flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k)) tk) ch).run
          (initE uk, PQState.init t) := by
    rw [← h1]; exact hG
  have hO' := hO
  rw [h2] at hO'
  rw [← EvalDistEq.prEvent_eq hG', ← EvalDistEq.prEvent_eq hO', prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hM => ?_
  have hJz := simulateQ_run_preserves_inv_of_query _ (JI o ae prm hasOPK kind enc uk tk k)
    (fun q y hy w hw => ji_step o ae prm hasOPK kind enc uk tk k valid shape good cipher h huk
      hlr hlr1 q y hy w hw) ch x₀ (ji_init o ae prm hasOPK kind enc uk tk k) z hz
  have hFz := simulateQ_run_preserves_inv_of_query _
    (fun y => JI o ae prm hasOPK kind enc uk tk k y ∧ FG prm y)
    (fun q y hy w hw => ⟨ji_step o ae prm hasOPK kind enc uk tk k valid shape good cipher h huk
      hlr hlr1 q y hy.1 w hw, fg_step o ae prm hasOPK kind enc uk tk k q y hy.1 hy.2 w hw⟩) ch x₀
    ⟨ji_init o ae prm hasOPK kind enc uk tk k, fg_init o ae prm hasOPK kind enc uk tk k⟩ z hz
  exact forge_won_pq o ae prm hasOPK kind enc uk tk k z.2 hJz hFz.2 hM.1 hM.2

end ProjF


section Unfold

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- The challenge stage of `aeRed₅` for the post-quantum notion in the INT-CTXT game for the key
`k`. -/
noncomputable abbrev stagePQ (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  (simulateQ (compI (prm := prm) (AEAD.ctxtDecImpl ae k)
    (aeHooks o ae prm msg hasOPK kind .pq false dk uk tk) tk) (A.challenge uk none)).run
    ((initE uk, RedState.init), (([], false) : GameL t C))

/-- `aeRed₅` for the post-quantum notion under the INT-CTXT game for the key `k`. -/
theorem aeRed₅_run_pq (k : t.Key)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (simulateQ (ctxJ ae k) (aeRed₅ o ae prm msg hasOPK kind .pq A).run).run ([], false) = (do
      let dk ← ($ᵗ t.Key : ProbComp t.Key)
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let spk ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind ikB
      let w ← stagePQ o ae prm msg hasOPK kind k dk ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σ, lr⟩ A
      pure ((), w.2.2)) := by
  unfold aeRed₅
  simp only [simulateQ_bind, StateT.run_bind]
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List ((t.Pub × t.Pub × t.PK) × C) × Bool),
      (simulateQ (ctxJ ae k) (liftM x : OracleComp (AESpec t Msg C) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left]
  refine bind_congr fun dk => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun spk => bind_congr fun σ => bind_congr fun lr => ?_
  rw [SigBad.simChallenge_joint (H := aeHooks o ae prm msg hasOPK kind .pq false dk ⟨ikA, ikB.1,
      msg⟩ ⟨ikB, spk, σ, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σ, lr⟩) (hsetup := rfl)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure]

end Unfold


theorem keysDist_split {t : Types} [SampleableType t.Key] :
    keysDist t =ᵈ (($ᵗ t.Key : ProbComp t.Key) >>= fun k => kdP k) := by
  unfold keysDist kdP
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_bind_swap _ _ _) ?_
  exact EvalDistEq.bind_bind_swap _ _ _


section PerSetup

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

theorem forge_per_setup (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (dk : t.Key) :
    Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) uk tk) uk tk
        ch po}[TFired r.sPo.2 ∧
        F5 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) uk tk)) kind tk r.sCh.1 =
          true] ≤
      Pr{let k ← ($ᵗ t.Key : ProbComp t.Key)
         let w ← (simulateQ (compI (prm := prm) (AEAD.ctxtDecImpl ae k)
           (aeHooks o ae prm msg hasOPK kind .pq false dk uk tk) tk) ch).run
           ((initE uk, RedState.init), (([], false) : GameL t C))}[w.2.2.2 = true] := by
  -- the event at the end of the challenge stage
  refine (prEvent_mono_of_support _ _ (fun r => EvF prm kind tk
    (HK o ae prm hasOPK kind enc uk tk (keysDist t)) r.sCh) fun r hr hE => ?_).trans ?_
  · obtain ⟨z, hz, k, w, hw, hz1, hw1⟩ := run2_mem _ _ _ _ ch po r hr
    obtain ⟨-, hdA, -⟩ := post_state o ae prm hasOPK kind true (edOf enc .keysIdeal) uk tk _ _ rfl
      w hw
    have hdA' : r.sPo.2.dhA = r.sCh.2.dhA := by rw [hw1, hz1]; exact hdA
    refine ⟨?_, hE.2⟩
    unfold TFired
    rw [← hdA']
    exact hE.1
  rw [← defer_pr o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (keysDist t) ch po]
  rw [prEvent_congr_dist (EvalDistEq.bind keysDist_split fun _ => EvalDistEq.rfl), bind_assoc]
  refine prEvent_bind_mono_of_support _ _ _ fun k _ => ?_
  rw [defer_pr o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1 (kdP k) ch po]
  have hch := run2_ch (flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdP k)) tk)
    (initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1)
    ch po (fun z => EvF prm kind tk (HK o ae prm hasOPK kind enc uk tk (kdP k)) z.2)
  unfold runH
  rw [hch]
  exact forge_stage o ae prm msg hasOPK kind enc uk tk dk k valid shape good cipher h huk hlr
    hlr1 ch

end PerSetup


section Top

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- **The terminal step of the forgery bound**: in the slot-free world with ideal keys, the
masked forgery on the tag after a successful target attempt is an INT-CTXT win of `aeRed₅`. -/
theorem forge_terminal (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let s ← uakeSetup o msg kind
       let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1
         s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
      F5 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r.sCh.1 =
        true] ≤
      Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₅ o ae prm msg hasOPK kind .pq A)}[b = true] := by
  refine (prEvent_bind_mono_of_support _ _ (fun s => ($ᵗ t.Key : ProbComp t.Key) >>= fun dk =>
    ($ᵗ t.Key : ProbComp t.Key) >>= fun k =>
      (fun w => w.2.2.2 = true) <$> stagePQ o ae prm msg hasOPK kind k dk s.1 s.2 A)
    fun s hs => ?_).trans ?_
  · obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
    rw [Experiments.pe_const, ← Experiments.pe_const ($ᵗ t.Key : ProbComp t.Key)]
    refine prEvent_bind_mono_of_support _ _ _ fun dk _ => ?_
    have := forge_per_setup o ae prm msg hasOPK kind enc s.1 s.2 valid shape good cipher h
      (h.ecValid _ hik) hlr hlr1 (A.challenge s.1 none) A.post dk
    simpa only [map_bind] using this
  · apply le_of_eq
    unfold AEAD.INT_CTXT_D_Game uakeSetup
    simp only [map_bind, bind_assoc, pure_bind]
    simp only [aeRed₅_run_pq, bind_assoc, pure_bind, map_pure]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      pe_congr _ _ _ fun d => pe_congr _ _ _ fun e => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      pe_congr _ _ _ fun d => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => prEvent_bind_bind_swap _ _ _]
    rw [prEvent_bind_bind_swap]
    refine Experiments.pe_congr _ _ _ fun k => ?_
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      pe_congr _ _ _ fun d => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => prEvent_bind_bind_swap _ _ _]
    rw [prEvent_bind_bind_swap]
    simp only [map_eq_bind_pure_comp, Function.comp_def]

end Top

end

end PQ.Terminal

namespace PQ.Token

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot PQ.Scores
  PQ.Forge PQ.Hit PQ.Terminal

noncomputable section


section FlatRun

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {σ η τ : Type}
  {H : Hooks t Msg C η τ (StateT σ ProbComp)}

theorem flat_stepT_run (tk : BobLT t) (sid : ℕ) (w : UMsg t C) (e : AKE.UAKE.Env (uakeSim prm H))
    (s : σ) (ts : AKE.UAKE.TSession (uakeSim prm H)) (h : e.tSessions[sid]? = some ts)
    (hk : ts.key = none) :
    ((flatImpl (prm := prm) H tk) (.inr (.stepT sid w))).run (e, s) =
      ((recipient prm H).step ts.state w).run s >>= fun a =>
        pure ((tNext prm H e sid ts w a.1).1, ((tNext prm H e sid ts w a.1).2, a.2)) := by
  rw [flatImpl_inr_run, opImpl_stepT_run]
  simp only [h, hk]
  erw [StateT.run_bind]
  simp only [map_bind]
  refine bind_congr (m := ProbComp) fun a => ?_
  erw [StateT.run_pure]
  simp
  rfl

theorem flat_stepT_skip (tk : BobLT t) (sid : ℕ) (w : UMsg t C) (e : AKE.UAKE.Env (uakeSim prm H))
    (s : σ) (h : ∀ ts, e.tSessions[sid]? = some ts → ts.key ≠ none) :
    ((flatImpl (prm := prm) H tk) (.inr (.stepT sid w))).run (e, s) =
      pure ((.inr () : UMsg t C ⊕ Unit), (e, s)) := by
  rw [flatImpl_inr_run, opImpl_stepT_run]
  rcases hts : e.tSessions[sid]? with _ | ts
  · simp only
    erw [StateT.run_pure]
    simp
    rfl
  · rcases hk : ts.key with _ | k
    · exact absurd hk (h ts hts)
    · simp only [hk]
      erw [StateT.run_pure]
      simp
      rfl

theorem flat_reveal_run (tk : BobLT t) (sid : ℕ) (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ) :
    ((flatImpl (prm := prm) H tk) (.inr (.revealT sid))).run (e, s) =
      pure ((revealNext prm H e sid).1, ((revealNext prm H e sid).2, s)) := by
  rw [flatImpl_inr_run, opImpl_revealT_run]
  erw [StateT.run_pure]
  simp
  rfl

theorem flat_chal_done (tk : BobLT t) (w : UMsg t C) (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ)
    (hd : e.challengeDone = true) :
    ((flatImpl (prm := prm) H tk) (.inr (.stepChallenge w))).run (e, s) =
      pure ((.inr () : UMsg t C ⊕ Unit), (e, s)) := by
  rw [flatImpl_inr_run, opImpl_stepChallenge_run]
  simp only [hd, ↓reduceIte]
  erw [StateT.run_pure]
  simp
  rfl

end FlatRun

section Interp

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
  [DecidableEq t.Bytes] [DecidableEq Msg] {prm : UParams t}
  {H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}

/-- Alice's state with the root of her view replaced by `ρ` on the target path. -/
def aIP (ρ : t.Key) : AliceState t Msg (Tag t) → AliceState t Msg (Tag t)
  | .start uk => .start uk
  | .sent uk av enc g =>
      .sent uk (if g.2.2 then { av with keys := DH.Terminal.setRoot ρ av.keys } else av) enc g
  | .done uk av enc g =>
      .done uk (if g.2.2 then { av with keys := DH.Terminal.setRoot ρ av.keys } else av) enc g

/-- A session of Bob done on the tag of the target path at Alice's part `d`. -/
def tokP (d : Option (GIn t)) : BobState t Bool (Tag t) → Bool
  | .done _ _ _ _ g => tOn d g
  | _ => false

/-- Bob's state with the root of his view replaced by `ρ` when it holds the token. -/
def bIP (ρ : t.Key) (d : Option (GIn t)) : BobState t Bool (Tag t) → BobState t Bool (Tag t)
  | .done tk s h bv g =>
      .done tk s h (if tOn d g then { bv with keys := DH.Terminal.setRoot ρ bv.keys } else bv) g
  | st => st

/-- A session of Bob with the root of its view and its key replaced by `ρ` when it holds the
token. -/
def tsIP (ρ : t.Key) (d : Option (GIn t)) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) :
    AKE.UAKE.TSession (uakeSim prm H₂) :=
  ⟨bIP ρ d ts.state, ts.transcript,
    if tokP d (ts.state : BobState t Bool (Tag t)) then ts.key.map (Option.map fun _ => ρ)
      else ts.key,
    ts.revealed⟩

/-- The environment with every root of the token positions replaced by `ρ`. -/
def envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    AKE.UAKE.Env (uakeSim prm H₂) :=
  ⟨e.clock, ⟨aIP ρ e.challenge.state, e.challenge.transcript⟩, e.challengeDone,
    e.tSessions.map (tsIP ρ d)⟩

/-- The table with the root of its first entry, Alice's keys, replaced by `ρ`. -/
def tabIP (ρ : t.Key) : List (GIn t × Keys t) → List (GIn t × Keys t)
  | [] => []
  | (d, ks) :: rest => (d, DH.Terminal.setRoot ρ ks) :: rest

/-- The slot-free state with the root of Alice's keys replaced by `ρ`. -/
def stIP (ρ : t.Key) (s : PQState t) : PQState t := { s with table := tabIP ρ s.table }

/-- The state of the slot-free world that a token state means when the token is `ρ`. -/
def interpP (ρ : t.Key) (x : AKE.UAKE.Env (uakeSim prm H₁) × PQState t) :
    AKE.UAKE.Env (uakeSim prm H₂) × PQState t :=
  (envIP ρ x.2.dhA x.1, stIP ρ x.2)

theorem bobOut_bIP (ρ : t.Key) (d : Option (GIn t)) (st : BobState t Bool (Tag t)) :
    bobOut (bIP ρ d st) =
      if tokP d st then (bobOut st).map (Option.map fun _ => ρ) else bobOut st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, g⟩
  · rfl
  · rfl
  · simp only [bIP, tokP, bobOut]
    split_ifs with hg <;> simp [hg, DH.Terminal.setRoot]

theorem tokP_bIP (ρ : t.Key) (d : Option (GIn t)) (st : BobState t Bool (Tag t)) :
    tokP d (bIP ρ d st) = tokP d st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, g⟩ <;> rfl

theorem chalNext_envIP (ρ : t.Key) (d d' : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (w : UMsg t C) (r : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C))
    (hd : ∀ ts ∈ e.tSessions, tsIP (H₂ := H₂) ρ d' ts = tsIP ρ d ts) :
    Prod.map id (envIP (H₂ := H₂) ρ d') (chalNext prm H₁ e w r) =
      chalNext prm H₂ (envIP ρ d e) w (mapR (aIP ρ) r) := by
  have hs : e.tSessions.map (tsIP (H₂ := H₂) ρ d') = e.tSessions.map (tsIP ρ d) :=
    List.map_congr_left hd
  cases r with
  | reject => simp only [chalNext, Prod.map, id, envIP, mapR, hs]
  | acceptAndSend => simp only [chalNext, Prod.map, id, envIP, mapR, hs]
  | complete => simp only [chalNext, Prod.map, id, envIP, mapR, hs]

theorem tNext_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (BobState t Bool (Tag t)) (UMsg t C)) (hk : ts.key = none) :
    Prod.map id (envIP (H₂ := H₂) ρ d) (tNext prm H₁ e sid ts w r) =
      tNext prm H₂ (envIP ρ d e) sid (tsIP ρ d ts) w (mapR (bIP ρ d) r) := by
  cases r with
  | reject => rfl
  | acceptAndSend st w' dn =>
    simp only [tNext, Prod.map, id, envIP, List.map_set, mapR, tsIP, bobOut_bIP, tokP_bIP]
    cases dn <;> simp [hk]
  | complete st =>
    simp only [tNext, Prod.map, id, envIP, List.map_set, mapR, tsIP, bobOut_bIP, tokP_bIP]

theorem openNext_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (r : AKE.UAKE.Party.InitResult (BobState t Bool (Tag t)) (UMsg t C))
    (hr : tokP d (r.state : BobState t Bool (Tag t)) = false) :
    Prod.map id (envIP (H₂ := H₂) ρ d) (openNext prm H₁ e r) =
      openNext prm H₂ (envIP ρ d e) (mapI (bIP ρ d) r) := by
  have hb : ∀ st : BobState t Bool (Tag t), tokP d st = false → bIP ρ d st = st := by
    intro st h
    rcases st with _ | _ | ⟨tk, s, h', bv, g⟩
    · rfl
    · rfl
    · simp only [tokP] at h; simp [bIP, h]
  cases r with
  | speakFirst st op =>
    simp only [AKE.UAKE.Party.InitResult.state] at hr
    simp [openNext, envIP, mapI, tsIP, hb _ hr, hr]
  | waitForMsg st =>
    simp only [AKE.UAKE.Party.InitResult.state] at hr
    simp [openNext, envIP, mapI, tsIP, hb _ hr, hr]

/-- The session `sid` holds the token and has a key. -/
def tokAtP (e : AKE.UAKE.Env (uakeSim prm H₁)) (d : Option (GIn t)) (sid : ℕ) : Bool :=
  match e.tSessions[sid]? with
  | some ts => tokP d (ts.state : BobState t Bool (Tag t)) && (ts.key.bind id).isSome
  | none => false

/-- The query reveals a session holding the token. -/
def isTokRevP (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : AKE.UAKE.Env (uakeSim prm H₁) × PQState t) :
    Bool :=
  match q with
  | .inr (.revealT sid) => tokAtP x.1 x.2.dhA sid
  | _ => false

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] in
theorem revealNext_none' {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (h : e.tSessions[sid]? = none) :
    revealNext prm H e sid = (none, e) := by
  simp [revealNext, h]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] in
theorem revealNext_nokey {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H))
    (h : e.tSessions[sid]? = some ts) (hk : ts.key = none) :
    revealNext prm H e sid = (none, e) := by
  simp [revealNext, h, hk]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes] in
theorem revealNext_key {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H))
    (k : Option t.Key) (h : e.tSessions[sid]? = some ts) (hk : ts.key = some k) :
    revealNext prm H e sid =
      (k, { e with tSessions := e.tSessions.set sid { ts with revealed := true } }) := by
  simp [revealNext, h, hk]

theorem envIP_get (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) (sid : ℕ) :
    (envIP (H₂ := H₂) ρ d e).tSessions[sid]? = e.tSessions[sid]?.map (tsIP ρ d) := by
  simp [envIP]

theorem revealNext_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (sid : ℕ) :
    revealNext prm H₂ (envIP ρ d e) sid =
      (if tokAtP e d sid then some ρ else (revealNext prm H₁ e sid).1,
        envIP ρ d (revealNext prm H₁ e sid).2) := by
  rcases h : e.tSessions[sid]? with _ | ts
  · rw [revealNext_none' _ _ (by rw [envIP_get, h]; rfl), revealNext_none' _ _ h]
    simp [tokAtP, h]
  rcases hk : ts.key with _ | k
  · rw [revealNext_nokey _ _ (tsIP ρ d ts) (by rw [envIP_get, h]; rfl) (by simp [tsIP, hk]),
      revealNext_nokey _ _ ts h hk]
    simp [tokAtP, h, hk]
  by_cases hb : tokP d (ts.state : BobState t Bool (Tag t)) = true
  · rcases k with _ | r
    · rw [revealNext_key _ _ (tsIP ρ d ts) none (by rw [envIP_get, h]; rfl)
        (by simp [tsIP, hk, hb]), revealNext_key _ _ ts none h hk]
      simp only [tokAtP, h, hb, hk, Option.bind_some, id, Option.isSome_none, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, envIP, List.map_set, Prod.mk.injEq, true_and]
      congr 2
      simp [tsIP, hb, hk]
    · rw [revealNext_key _ _ (tsIP ρ d ts) (some ρ) (by rw [envIP_get, h]; rfl)
        (by simp [tsIP, hk, hb]), revealNext_key _ _ ts (some r) h hk]
      simp only [tokAtP, h, hb, hk, Option.bind_some, id, Option.isSome_some, Bool.and_self,
        ↓reduceIte, envIP, List.map_set, Prod.mk.injEq, true_and]
      congr 2
      simp [tsIP, hb, hk]
  · rw [revealNext_key _ _ (tsIP ρ d ts) k (by rw [envIP_get, h]; rfl)
      (by simp [tsIP, hk, hb]), revealNext_key _ _ ts k h hk]
    simp only [tokAtP, h, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, envIP,
      List.map_set, Prod.mk.injEq, true_and]
    congr 2

theorem map_tail_dist {α α' β β' : Type} (x : ProbComp α) (y : ProbComp α') (m : α → α')
    (G₁ : α → β) (G₂ : α' → β') (P : β → β') (hxy : m <$> x =ᵈ y)
    (hG : ∀ z ∈ support x, P (G₁ z) = G₂ (m z)) : P <$> (G₁ <$> x) =ᵈ G₂ <$> y := by
  have h2 : (m <$> x >>= fun a => pure (G₂ a)) =ᵈ (y >>= fun a => pure (G₂ a)) :=
    EvalDistEq.bind hxy fun _ => EvalDistEq.rfl
  have e1 : G₂ <$> y = (y >>= fun a => pure (G₂ a)) := by simp [map_eq_bind_pure_comp]
  have e2 : (m <$> x >>= fun a => pure (G₂ a)) = (x >>= fun z => pure (G₂ (m z))) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  have e3 : P <$> (G₁ <$> x) = (x >>= fun z => pure (P (G₁ z))) := by
    simp [map_eq_bind_pure_comp, bind_assoc]
  rw [e1, e3]
  rw [e2] at h2
  refine EvalDistEq.trans ?_ h2
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rw [hG z hz]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] in
theorem bind_pure_map' {α β : Type} (x : ProbComp α) (f : α → β) :
    (x >>= fun a => pure (f a)) = f <$> x := by
  simp [map_eq_bind_pure_comp]

variable (H₁ H₂) in
/-- **The token handler** over the world `H₁` for the interpretation `ρ` of the token: the step of
`H₁`, which answers `ρ` to a reveal of a session holding the token and then sets the mark. -/
def implTG (tk : BobLT t) (ρ : t.Key) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT ((AKE.UAKE.Env (uakeSim prm H₁) × PQState t) × Bool) ProbComp) :=
  fun q => StateT.mk fun s =>
    (fun z => (if isTokRevP q s.1 then DH.Terminal.relabel ρ q z.1 else z.1,
      (z.2, s.2 || isTokRevP q s.1))) <$> ((flatImpl (prm := prm) H₁ tk) q).run s.1

theorem nat_stepG (tk : BobLT t) (ρ : t.Key) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (s : (AKE.UAKE.Env (uakeSim prm H₁) × PQState t) × Bool)
    (hU : ∀ w, s.1.1.challengeDone = false →
      Prod.map (mapR (aIP ρ)) (stIP ρ) <$>
          ((initiator prm H₁).step s.1.1.challenge.state w).run s.1.2 =ᵈ
        ((initiator prm H₂).step (aIP ρ s.1.1.challenge.state) w).run (stIP ρ s.1.2))
    (hUd : ∀ w, s.1.1.challengeDone = false →
      ∀ z ∈ support (((initiator prm H₁).step s.1.1.challenge.state w).run s.1.2),
        ∀ ts ∈ s.1.1.tSessions, tsIP (H₂ := H₂) ρ z.2.dhA ts = tsIP ρ s.1.2.dhA ts)
    (hT : ∀ (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C),
      s.1.1.tSessions[sid]? = some ts → ts.key = none →
      Prod.map (mapR (bIP ρ s.1.2.dhA)) (stIP ρ) <$>
          ((recipient prm H₁).step ts.state w).run s.1.2 =ᵈ
        ((recipient prm H₂).step (bIP ρ s.1.2.dhA ts.state) w).run (stIP ρ s.1.2))
    (hTd : ∀ (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C),
      ∀ z ∈ support (((recipient prm H₁).step ts.state w).run s.1.2), z.2.dhA = s.1.2.dhA)
    (hI : Prod.map (mapI (bIP ρ s.1.2.dhA)) (stIP ρ) <$>
        ((recipient prm H₁).init tk).run s.1.2 =ᵈ
      ((recipient prm H₂).init tk).run (stIP ρ s.1.2))
    (hId : ∀ z ∈ support (((recipient prm H₁).init tk).run s.1.2),
      z.2.dhA = s.1.2.dhA ∧ tokP s.1.2.dhA (z.1.state : BobState t Bool (Tag t)) = false) :
    Prod.map id (fun s' => interpP (H₂ := H₂) ρ s'.1) <$> ((implTG H₁ tk ρ) q).run s =ᵈ
      ((flatImpl (prm := prm) H₂ tk) q).run (interpP ρ s.1) := by
  obtain ⟨⟨e, st⟩, bd⟩ := s
  simp only [implTG, StateT.run_mk, Functor.map_map]
  rcases q with u | op
  · simp only [isTokRevP, Bool.false_eq_true, ↓reduceIte]
    rw [flatImpl_inl_run, flatImpl_inl_run]
    simp only [Functor.map_map]
    exact EvalDistEq.rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · simp only [isTokRevP, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    simp only [interpP]
    rw [flat_open_run, flat_open_run, bind_pure_map', bind_pure_map']
    refine map_tail_dist _ _ _ _ _ _ hI fun z hz => ?_
    obtain ⟨hd, ht⟩ := hId z hz
    have h := openNext_envIP (H₂ := H₂) ρ st.dhA e z.1 ht
    simp only [Prod.map, id, interpP, hd]
    rw [← h]
    rfl
  · simp only [isTokRevP, Bool.false_eq_true, ↓reduceIte, Bool.or_false, interpP]
    rcases h : e.tSessions[sid]? with _ | ts
    · rw [flat_stepT_skip _ _ _ _ _ (fun ts' h' => by rw [h] at h'; cases h'),
        flat_stepT_skip _ _ _ _ _ (fun ts' h' => by rw [envIP_get, h] at h'; cases h')]
      simp only [map_pure, Prod.map, id]
      exact EvalDistEq.rfl
    rcases hk : ts.key with _ | k
    · rw [flat_stepT_run _ _ _ _ _ ts h hk, flat_stepT_run _ _ _ _ _ (tsIP ρ st.dhA ts)
        (by rw [envIP_get, h]; rfl) (by simp [tsIP, hk]), bind_pure_map', bind_pure_map']
      refine map_tail_dist _ _ _ _ _ _ (hT sid ts w h hk) fun z hz => ?_
      have hd := hTd sid ts w z hz
      have h1 := tNext_envIP (H₂ := H₂) ρ st.dhA e sid ts w z.1 hk
      simp only [Prod.map, id, hd]
      rw [← h1]
      rfl
    · rw [flat_stepT_skip _ _ _ _ _ (fun ts' h' => by rw [h] at h'; cases h'; rw [hk]; simp),
        flat_stepT_skip _ _ _ _ _ (fun ts' h' => by
          rw [envIP_get, h] at h'; cases h'; simp only [tsIP, hk]; split_ifs <;> simp)]
      simp only [map_pure, Prod.map, id]
      exact EvalDistEq.rfl
  · simp only [isTokRevP, interpP]
    rw [flat_reveal_run, flat_reveal_run, revealNext_envIP]
    by_cases hb : tokAtP e st.dhA sid = true
    · simp only [hb, ↓reduceIte, map_pure, Prod.map, id, Bool.or_true]
      exact EvalDistEq.rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, map_pure, Prod.map, id, Bool.or_false]
      exact EvalDistEq.rfl
  · simp only [isTokRevP, Bool.false_eq_true, ↓reduceIte, Bool.or_false, interpP]
    by_cases hd : e.challengeDone = true
    · rw [flat_chal_done _ _ _ _ hd, flat_chal_done _ _ _ _ (by simpa [envIP] using hd)]
      simp only [map_pure, Prod.map, id]
      exact EvalDistEq.rfl
    · have hd' : e.challengeDone = false := by simpa using hd
      rw [flat_chal_run _ _ _ _ _ hd', flat_chal_run _ _ _ _ _ (by simpa [envIP] using hd'),
        bind_pure_map', bind_pure_map']
      refine map_tail_dist _ _ _ _ _ _ (hU w hd') fun z hz => ?_
      have h1 := chalNext_envIP (H₂ := H₂) ρ st.dhA z.2.dhA e w z.1
        (fun ts hts => hUd w hd' z hz ts hts)
      simp only [Prod.map, id]
      rw [← h1]
      rfl

end Interp



section Inv

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
  [DecidableEq t.Bytes] [DecidableEq Msg] {prm : UParams t}
  {H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}

theorem bobPair_bIP (ρ : t.Key) (d : Option (GIn t)) (st : BobState t Bool (Tag t)) :
    bobPair (bIP ρ d st) = bobPair st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, g⟩ <;> rfl

theorem sessionKybers_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    sessionKybers (envIP (H₂ := H₂) ρ d e) = sessionKybers e := by
  simp only [sessionKybers, envIP, List.filterMap_map]
  congr 1
  funext ts
  simp only [Function.comp_apply, tsIP]
  exact congrArg _ (bobPair_bIP ρ d _)

theorem sigBad_envIP (kind : PrekeyKind) (tk : BobLT t) (ρ : t.Key) (d : Option (GIn t))
    (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    sigBad kind tk (envIP (H₂ := H₂) ρ d e) = sigBad kind tk e := by
  have hk := sessionKybers_envIP (H₂ := H₂) ρ d e
  unfold sigBad
  rw [hk]
  rcases e with ⟨cl, ⟨st, tr⟩, dn, tss⟩
  rcases st with _ | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩ <;>
    simp only [envIP, aIP, aliceView] <;> split_ifs <;> rfl

theorem predicted_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    predicted (envIP (H₂ := H₂) ρ d e) = predicted e := by
  rcases e with ⟨cl, ⟨st, tr⟩, dn, tss⟩
  have hts : ∀ (P : PQ t → Bool) (ta : ℕ), (tss.map (tsIP (H₂ := H₂) ρ d)).any (fun ts =>
      ((bobPair (ts.state : BobState t Bool (Tag t))).any P) &&
        (startTime ts.transcript).any fun tb => decide (ta < tb)) =
      tss.any (fun ts => ((bobPair (ts.state : BobState t Bool (Tag t))).any P) &&
        (startTime ts.transcript).any fun tb => decide (ta < tb)) := by
    intro P ta
    simp only [List.any_map]
    congr 1
    funext ts
    simp only [Function.comp_apply, tsIP]
    have hb := bobPair_bIP ρ d (ts.state : BobState t Bool (Tag t))
    exact congrArg (fun x => Option.any P x && Option.any (fun tb => decide (ta < tb))
      (startTime ts.transcript)) hb
  rcases st with _ | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩ <;>
    simp only [predicted, envIP, aIP, aliceView]
  all_goals try rfl
  all_goals
    rcases startTime tr with _ | ta
    · rfl
    · split_ifs <;> exact hts _ ta

theorem collCh_envIP (kind : PrekeyKind) (ρ : t.Key) (d : Option (GIn t))
    (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    collCh kind (envIP (H₂ := H₂) ρ d e) = collCh kind e := by
  simp only [collCh, sessionKybers_envIP, predicted_envIP]

theorem coll_envIP (kind : PrekeyKind) (ρ : t.Key) (d d' : Option (GIn t))
    (e e' : AKE.UAKE.Env (uakeSim prm H₁)) :
    coll kind (envIP (H₂ := H₂) ρ d e) (envIP (H₂ := H₂) ρ d' e') = coll kind e e' := by
  simp only [coll, sessionKybers_envIP, predicted_envIP]

/-- Partners on the tag, as a function of the two states. -/
def PF : AliceState t Msg (Tag t) → BobState t Bool (Tag t) → Prop
  | .done _ av _ g, .done _ _ _ bv g' => g.2 = g'.2 ∧ aliceAD av = bobAD bv
  | _, _ => False

theorem tgP_iff {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}
    (sa : AliceState t Msg (Tag t)) (sb : BobState t Bool (Tag t)) :
    (tgP (prm := prm) H).partner sa sb ↔ PF sa sb := by
  simp only [tgP]
  constructor
  · rintro ⟨uk, av, enc, g, tk, s, h, bv, g', rfl, rfl, hg, had⟩
    exact ⟨hg, had⟩
  · intro h
    rcases sa with _ | _ | ⟨uk, av, enc, g⟩ <;> rcases sb with _ | _ | ⟨tk, s, hh, bv, g'⟩ <;>
      simp only [PF] at h
    exact ⟨uk, av, enc, g, tk, s, hh, bv, g', rfl, rfl, h.1, h.2⟩

theorem PF_IP (ρ : t.Key) (d : Option (GIn t)) (sa : AliceState t Msg (Tag t))
    (sb : BobState t Bool (Tag t)) : PF (aIP ρ sa) (bIP ρ d sb) ↔ PF sa sb := by
  rcases sa with _ | _ | ⟨uk, av, enc, g⟩ <;> rcases sb with _ | _ | ⟨tk, s, hh, bv, g'⟩ <;>
    simp only [aIP, bIP, PF]
  have e1 : aliceAD (if g.2.2 = true then
      ({ av with keys := DH.Terminal.setRoot ρ av.keys } : AView t) else av) = aliceAD av := by
    split_ifs <;> rfl
  have e2 : bobAD (if tOn d g' = true then
      ({ bv with keys := DH.Terminal.setRoot ρ bv.keys } : BView t) else bv) = bobAD bv := by
    split_ifs <;> rfl
  rw [e1, e2]

theorem partner_envIP (ρ : t.Key) (d : Option (GIn t)) (sa : AliceState t Msg (Tag t))
    (sb : BobState t Bool (Tag t)) :
    (tgP (prm := prm) H₂).partner (aIP ρ sa) (bIP ρ d sb) ↔ (tgP (prm := prm) H₁).partner
        sa sb := by
  rw [tgP_iff, tgP_iff, PF_IP]

theorem revP_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    AKE.UAKE.revealedPartnered (tgP (prm := prm) H₂) (envIP (H₂ := H₂) ρ d e).challenge.state
        (envIP (H₂ := H₂) ρ d e).tSessions ↔
      AKE.UAKE.revealedPartnered (tgP (prm := prm) H₁) e.challenge.state e.tSessions := by
  simp only [AKE.UAKE.revealedPartnered, envIP, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hr, hp⟩
    exact ⟨ts, hts, hr, (partner_envIP ρ d _ _).1 hp⟩
  · rintro ⟨ts, hts, hr, hp⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, hr, (partner_envIP ρ d _ _).2 hp⟩

theorem authP_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (tr : AKE.UAKE.Transcript (UMsg t C)) :
    AKE.UAKE.authPartnered (tgP (prm := prm) H₂) (envIP (H₂ := H₂) ρ d e).challenge.state tr
        (envIP (H₂ := H₂) ρ d e).tSessions ↔
      AKE.UAKE.authPartnered (tgP (prm := prm) H₁) e.challenge.state tr e.tSessions := by
  have hkey : ∀ ts : AKE.UAKE.TSession (uakeSim prm H₁),
      (∃ k, (tsIP (H₂ := H₂) ρ d ts).key = some (some k)) ↔ ∃ k, ts.key = some (some k) := by
    intro ts
    simp only [tsIP]
    split
    · constructor
      · rintro ⟨k, hk⟩
        rcases h : ts.key with _ | _ | k'
        · rw [h] at hk; cases hk
        · rw [h] at hk; cases hk
        · exact ⟨k', rfl⟩
      · rintro ⟨k, hk⟩
        exact ⟨ρ, by rw [hk]; rfl⟩
    · exact Iff.rfl
  simp only [AKE.UAKE.authPartnered, envIP, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hk, hp, ht⟩
    exact ⟨ts, hts, (hkey ts).1 hk, (partner_envIP ρ d _ _).1 hp, ht⟩
  · rintro ⟨ts, hts, hk, hp, ht⟩
    exact ⟨_, ⟨ts, hts, rfl⟩, (hkey ts).2 hk, (partner_envIP ρ d _ _).2 hp, ht⟩

theorem keyOf_envIP_isSome (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    (keyOf (envIP (H₂ := H₂) ρ d e)).isSome = (keyOf e).isSome := by
  rcases e with ⟨cl, ⟨st, tr⟩, dn, tss⟩
  rcases st with _ | _ | ⟨uk, av, enc, g⟩ <;> simp only [keyOf, envIP, aIP, aliceOut] <;>
    try rfl

open Classical in
theorem simForge_envIP (ρ : t.Key) (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    simForge (tgP (prm := prm) H₂) (crOf (envIP (H₂ := H₂) ρ d e)) (envIP (H₂ := H₂) ρ d e) =
      simForge (tgP (prm := prm) H₁) (crOf e) e := by
  have h := authP_envIP (H₂ := H₂) ρ d e e.challenge.transcript
  have h' : (envIP (H₂ := H₂) ρ d e).challenge.transcript = e.challenge.transcript := rfl
  simp only [simForge, crOf, keyOf_envIP_isSome, h']
  by_cases hp : AKE.UAKE.authPartnered (tgP (prm := prm) H₁) e.challenge.state
    e.challenge.transcript e.tSessions
  · simp [hp, h.2 hp]
  · have hp' : ¬AKE.UAKE.authPartnered (tgP (prm := prm) H₂) (envIP (H₂ := H₂) ρ d
      e).challenge.state
        e.challenge.transcript (envIP (H₂ := H₂) ρ d e).tSessions := fun h2 => hp (h.1 h2)
    simp [hp, hp']

open Classical in
/-- **The score reads no root of a token position.** -/
theorem F6_interp (kind : PrekeyKind) (tk : BobLT t) (ρ : t.Key) {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × PQState t) St) (c : Bool) :
    F6 (tgP (prm := prm) H₂) kind tk (Run2.map (interpP (H₂ := H₂) ρ) r) c =
      F6 (tgP (prm := prm) H₁) kind tk r c := by
  have e1 : (Run2.map (interpP (H₂ := H₂) ρ) r).sCh.1 = envIP ρ r.sCh.2.dhA r.sCh.1 := rfl
  have e2 : (Run2.map (interpP (H₂ := H₂) ρ) r).sPo.1 = envIP ρ r.sPo.2.dhA r.sPo.1 := rfl
  simp only [F6, srOf, simOutcome, e1, e2, sigBad_envIP, coll_envIP]
  have hk : (keyOf (envIP (H₂ := H₂) ρ r.sCh.2.dhA r.sCh.1)).isNone = (keyOf r.sCh.1).isNone := by
    have := keyOf_envIP_isSome (H₂ := H₂) ρ r.sCh.2.dhA r.sCh.1
    rcases h1 : keyOf (envIP (H₂ := H₂) ρ r.sCh.2.dhA r.sCh.1) <;>
      rcases h2 : keyOf r.sCh.1 <;> simp_all
  have hr := propext (revP_envIP (H₂ := H₂) ρ r.sPo.2.dhA r.sPo.1)
  have hsf := simForge_envIP (H₂ := H₂) ρ r.sCh.2.dhA r.sCh.1
  have hk' : (crOf (envIP (H₂ := H₂) ρ r.sCh.2.dhA r.sCh.1)).K0.isNone =
      (crOf r.sCh.1).K0.isNone := hk
  simp only [hk', hsf, hr]
  rfl

end Inv

section Party

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

/-- Keys of Alice's target attempt with the root fixed to `ρ`. -/
def kdR (ρ : t.Key) : ProbComp (Keys t) := do
  let c ← $ᵗ t.Key
  let p ← $ᵗ t.Key
  pure ⟨ρ, c, 0, p⟩

theorem kdR_map (ρ₀ ρ : t.Key) : DH.Terminal.setRoot ρ <$> kdR ρ₀ = kdR (t := t) ρ := by
  simp [kdR, DH.Terminal.setRoot, map_bind]

/-- The view with the root of its keys replaced by `ρ`. -/
def avR (ρ : t.Key) (av : AView t) : AView t := { av with keys := DH.Terminal.setRoot ρ av.keys }

theorem aliceTry_root (ρ : t.Key) (uk' : AliceLT t Msg) (B : Bundle t) (a : EC t) (ss : t.Bytes)
    (ct : t.CT) (v : Keys t) :
    (aliceTry { o with derive := fun _ _ _ _ _ => .ok (DH.Terminal.setRoot ρ v) } prm uk' B (.ok a)
      (.ok (ss, ct))).toOption =
    (aliceTry { o with derive := fun _ _ _ _ _ => .ok v } prm uk' B (.ok a)
      (.ok (ss, ct))).toOption.map (avR ρ) := by
  rw [aliceTry_tp, aliceTry_tp]
  simp only [aChecks]
  have h1 : aliceDH { o with derive := fun _ _ _ _ _ => .ok (DH.Terminal.setRoot ρ v) } uk' B a =
      aliceDH o uk' B a := rfl
  have h2 : aliceDH { o with derive := fun _ _ _ _ _ => .ok v } uk' B a = aliceDH o uk' B a := rfl
  rw [h1, h2]
  split_ifs
  · rcases (o.account uk'.ik.1 prm.a B.identity prm.b) with _ | self <;>
      rcases aliceDH o uk' B a with _ | dA <;> simp [Except.toOption, avR]
  · rfl

theorem tFireK_root (ρ : t.Key) (uk' : AliceLT t Msg) (B : Bundle t)
    (y : EC t × t.Bytes × t.CT × GIn t) (v : Keys t) (s : PQState t) (htab : s.table = []) :
    (tFireK o prm uk' B y (DH.Terminal.setRoot ρ v)).run s =
      Prod.map (Option.map fun x => (avR ρ x.1, x.2.1, x.2.2)) (stIP ρ) <$>
        (tFireK o prm uk' B y v).run s := by
  have hr := aliceTry_root o prm ρ uk' B y.1 y.2.1 y.2.2.1 v
  unfold tFireK
  simp only [StateT.run_bind, StateT.run_modify, pure_bind]
  rcases ha : aliceTry { o with derive := fun _ _ _ _ _ => .ok v } prm uk' B (.ok y.1)
    (.ok (y.2.1, y.2.2.1)) with e | av
  · rw [ha] at hr
    rcases hb : aliceTry { o with derive := fun _ _ _ _ _ => .ok (DH.Terminal.setRoot ρ v) } prm
      uk' B (.ok y.1) (.ok (y.2.1, y.2.2.1)) with e' | av'
    · simp [StateT.run_pure, stIP, tabIP, htab]
    · rw [hb] at hr; simp [Except.toOption] at hr
  · rw [ha] at hr
    rcases hb : aliceTry { o with derive := fun _ _ _ _ _ => .ok (DH.Terminal.setRoot ρ v) } prm
      uk' B (.ok y.1) (.ok (y.2.1, y.2.2.1)) with e' | av'
    · rw [hb] at hr; simp [Except.toOption] at hr
    · rw [hb] at hr
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hr
      subst hr
      simp [StateT.run_pure, StateT.run_bind, StateT.run_modify, stIP, tabIP, htab, avR, aliceAD]

theorem map_id_support {α : Type} (m : ProbComp α) (f : α → α) (h : ∀ z ∈ support m, f z = z) :
    f <$> m =ᵈ m := by
  conv_rhs => rw [← bind_pure m]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  simp only [Function.comp_apply, h z hz]
  exact EvalDistEq.rfl

omit [DecidableEq t.CT] [DecidableEq C] [SampleableType t.Key] in
theorem stIP_nil (ρ : t.Key) (s : PQState t) (h : s.table = []) : stIP ρ s = s := by
  simp only [stIP, h, tabIP]
  rw [← h]

/-- The world with the root of Alice's keys fixed to `ρ`. -/
abbrev HR (ρ : t.Key) := HK o ae prm hasOPK kind enc uk tk (kdR ρ)

omit [DecidableEq t.CT] [DecidableEq C] [SampleableType t.Key] in
theorem tFireK_tag (uk' : AliceLT t Msg) (B : Bundle t) (y : EC t × t.Bytes × t.CT × GIn t)
    (v : Keys t) (s : PQState t) (r) (hr : r ∈ support ((tFireK o prm uk' B y v).run s))
    (av : AView t) (enc' : Ans t (t.Bytes × t.CT)) (g : Tag t) (h : r.1 = some (av, enc', g)) :
    g.2.2 = true := by
  unfold tFireK at hr
  simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hr
  split at hr
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    rw [hr] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr] at h; cases h

theorem contA_root (ρ : t.Key) (uk' : AliceLT t Msg) (B : Bundle t)
    (r : Option (AView t × Ans t (t.Bytes × t.CT) × Tag t) × PQState t)
    (hr : ∀ av enc' g, r.1 = some (av, enc', g) → g.2.2 = true) :
    contA ae prm uk' B (Prod.map (Option.map fun x => (avR ρ x.1, x.2.1, x.2.2)) (stIP ρ) r) =
      Prod.map (mapR (aIP ρ)) (stIP ρ) <$> contA ae prm uk' B r := by
  rcases r with ⟨_ | ⟨av, enc', g⟩, s'⟩
  · simp [contA, mapR]
  · have hg := hr av enc' g rfl
    simp only [contA, Prod.map, Option.map_some, Functor.map_map, mapR, aIP, hg, ↓reduceIte]
    rfl

theorem alice_root (ρ₀ ρ : t.Key) (st : AliceState t Msg (Tag t)) (w : UMsg t C) (s : PQState t)
    (hS : ∀ uk', st = .start uk' → s.table = []) :
    Prod.map (mapR (aIP ρ)) (stIP ρ) <$>
        ((initiator prm (HR o ae prm hasOPK kind enc uk tk ρ₀)).step st w).run s =ᵈ
      ((initiator prm (HR o ae prm hasOPK kind enc uk tk ρ)).step (aIP ρ st) w).run (stIP ρ s) := by
  rcases st with uk' | ⟨uk', av, enc', g⟩ | ⟨uk', av, enc', g⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (simp only [initiator, aIP, StateT.run_pure, map_pure, Prod.map, mapR]
     exact EvalDistEq.rfl)
  · have htab := hS uk' rfl
    rw [stIP_nil ρ s htab]
    simp only [aIP]
    rw [alice_partyK o ae prm hasOPK kind enc uk tk (kdR ρ₀) _ uk' rfl,
      alice_partyK o ae prm hasOPK kind enc uk tk (kdR ρ) _ uk' rfl]
    simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hg : guardT o prm kind none false tk uk' B s = true
    · rw [if_pos hg, if_pos hg, tPath_decK o prm enc _ uk' B (kdR ρ₀) s htab,
        tPath_decK o prm enc _ uk' B (kdR ρ) s htab, ← kdR_map ρ₀ ρ]
      simp only [bind_assoc, map_bind]
      refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
      rcases r with r | y
      · rw [tPre_inl o uk' B s r hr]
        simp only [Sum.elim_inl, pure_bind]
        rw [← contA_root ae prm ρ uk' B (none, s) (fun _ _ _ h => by cases h)]
        simp only [Prod.map, Option.map_none, stIP_nil ρ s htab]
        exact EvalDistEq.rfl
      · simp only [Sum.elim_inr]
        rw [bind_map_left, bind_assoc, bind_assoc]
        refine EvalDistEq.bind_congr_of_support _ fun v _ => ?_
        rw [tFireK_root o prm ρ uk' B y v s htab, bind_map_left]
        refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
        rw [contA_root ae prm ρ uk' B r (tFireK_tag o prm uk' B y v s r hr)]
    · rw [if_neg hg, if_neg hg]
      refine map_id_support _ _ fun z hz => ?_
      obtain ⟨y, hy, hz⟩ := support_bind_exists hz
      have hzs : z.2 = y.2 := contA_state ae prm uk' B y z hz
      have hyt : y.2.table = [] := by
        rcases fbPath_mem o prm uk' B s y hy with ⟨-, h2⟩ | ⟨key, enc'', av, rec, -, -, rfl⟩
        · rw [h2]; exact htab
        · exact htab
      rcases fbPath_mem o prm uk' B s y hy with ⟨h1, -⟩ | ⟨key, enc'', av, rec, -, -, rfl⟩
      · have : z.1 = .reject := by
          simp only [contA, h1, support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
        rcases z with ⟨z1, z2⟩
        simp only at this hzs
        subst this hzs
        simp only [Prod.map, mapR, stIP_nil ρ _ hyt]
      · simp only [contA, support_map, Set.mem_image] at hz
        obtain ⟨c', -, rfl⟩ := hz
        simp only [Prod.map, mapR, aIP, Bool.false_eq_true, ↓reduceIte, stIP_nil ρ _ hyt]
  · have hAD : ∀ ks : Keys t, aliceAD ({ av with keys := ks } : AView t) = aliceAD av :=
      fun _ => rfl
    by_cases hg : g.2.2 = true
    · simp only [initiator, pqCore, aIP, hg, ↓reduceIte, StateT.run_bind, StateT.run_pure,
        pure_bind, hAD]
      have hpq : (DH.Terminal.setRoot ρ av.keys).pqr = av.keys.pqr := rfl
      rw [hpq]
      rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp only [StateT.run_pure, map_pure, Prod.map, mapR]
        exact EvalDistEq.rfl
      · by_cases hm : m = uk'.msg
        · simp only [hm, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, mapR, aIP, hg]
          exact EvalDistEq.rfl
        · simp only [hm, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, mapR]
          exact EvalDistEq.rfl
    · simp only [initiator, pqCore, aIP, hg, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_pure, pure_bind]
      rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp only [StateT.run_pure, map_pure, Prod.map, mapR]
        exact EvalDistEq.rfl
      · by_cases hm : m = uk'.msg
        · simp only [hm, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, mapR, aIP, hg,
            Bool.false_eq_true]
          exact EvalDistEq.rfl
        · simp only [hm, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, mapR]
          exact EvalDistEq.rfl

omit [DecidableEq t.CT] [DecidableEq C] in
theorem kdf_root (ρ : t.Key) (dB : GIn t) (v : t.Bytes) (s : PQState t) (dA : GIn t) (KA : Keys t)
    (rest : List (GIn t × Keys t)) (htab : s.table = (dA, KA) :: rest)
    (hrest : ∀ e ∈ rest, e.1 ≠ dA) :
    (kdf o true dB v).run (stIP ρ s) =
      Prod.map (Option.map fun ks => if dB = dA then DH.Terminal.setRoot ρ ks else ks) (stIP ρ) <$>
        (kdf o true dB v).run s := by
  unfold kdf
  simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
  have hs : (stIP ρ s).table = (dA, DH.Terminal.setRoot ρ KA) :: rest := by
    simp [stIP, htab, tabIP]
  rw [hs, htab]
  by_cases hd : dB = dA
  · subst hd
    simp [List.lookup, StateT.run_pure, stIP, htab, tabIP]
  · have hl : List.lookup dB ((dA, DH.Terminal.setRoot ρ KA) :: rest) =
        List.lookup dB ((dA, KA) :: rest) := by
      have hb : (dB == dA) = false := by simp [hd]
      simp only [List.lookup, hb]
    rw [hl]
    rcases hlk : List.lookup dB ((dA, KA) :: rest) with _ | k
    · simp only [Hybrids.liftM_run_st, StateT.run_bind, bind_map_left, StateT.run_modify,
        StateT.run_pure, pure_bind, map_bind, map_pure, Prod.map, Option.map_some, hd,
        ↓reduceIte]
      refine bind_congr fun k => ?_
      simp [stIP, tabIP, hs, htab]
    · simp [StateT.run_pure, hd]

/-- Bob's view and tag with the root replaced by `ρ` when the tag is on the target path at `d`. -/
def bvIP (ρ : t.Key) (d : Option (GIn t)) (x : BView t × Tag t) : BView t × Tag t :=
  (if tOn d x.2 then { x.1 with keys := DH.Terminal.setRoot ρ x.1.keys } else x.1, x.2)

omit [DecidableEq t.CT] [DecidableEq C] [SampleableType t.Key] in
theorem offPath_stIP (ρ : t.Key) (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool)
    (s : PQState t) :
    (offPath o p ss? noRec).run (stIP ρ s) = Prod.map id (stIP ρ) <$> (offPath o p ss?
        noRec).run s := by
  unfold offPath
  rcases ss? with e | v <;>
    rcases bobCore { o with decaps := fun _ _ => (_ : Ans t t.Bytes) } p with _ | ⟨keys, km⟩ <;>
    cases noRec <;> simp [StateT.run_bind, StateT.run_modify, stIP]

theorem bobKeys_root (ρ : t.Key) (kd : ProbComp (Keys t)) (tk' : BobLT t) (sess : BobSession t)
    (hh : Bool) (wi : Wire t) (s : PQState t) (hP : PTP (fun _ => True) s) :
    ((HK o ae prm hasOPK kind enc uk tk kd).bobKeys tk' sess hh wi).run (stIP ρ s) =
      Prod.map (Option.map (bvIP ρ s.dhA)) (stIP ρ) <$>
        ((HK o ae prm hasOPK kind enc uk tk kd).bobKeys tk' sess hh wi).run s := by
  simp only [pqCore]
  rcases hp : bobPrefix o prm tk' sess wi with _ | _ | p
  · simp [StateT.run_pure]
  · simp [StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have htg : tagOf (stIP ρ s) p = tagOf s p := rfl
  rw [htg]
  rcases htg' : tagOf s p with _ | rec
  · simp only
    have hl : (stIP ρ s).log = s.log := rfl
    rw [hl, offPath_stIP]
    obtain ⟨s', hs', -⟩ := offPath_eq o ρ p _ _ s
    rw [hs']
    simp only [map_pure, Prod.map, id, Option.map_map]
    congr 3
  · obtain ⟨dA, hdA⟩ := Option.isSome_iff_exists.1 (tagOf_some htg').1
    obtain ⟨KA, rest, htab, -, hrest⟩ := hP.2 dA hdA
    unfold tagPath
    rcases hb : bobDH o p with _ | dB
    · simp [StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_modify, pure_bind]
    have hq : ({ stIP ρ s with queried := (stIP ρ s).queried ++ [dB] } : PQState t) =
        stIP ρ { s with queried := s.queried ++ [dB] } := rfl
    rw [hq, kdf_root o ρ dB rec.ss { s with queried := s.queried ++ [dB] } dA KA rest htab hrest]
    simp only [map_bind, bind_map_left]
    refine bind_congr fun y => ?_
    rcases hy : y.1 with _ | ks
    · simp only [hy, Option.map_none, Prod.map, StateT.run_pure, map_pure]
    · simp only [hy, Prod.map, Option.map_some, StateT.run_pure, map_pure]
      by_cases hd : dB = dA
      · subst hd; simp [bvIP, tOn, hdA]
      · simp [bvIP, tOn, hdA, hd, Ne.symm hd]

theorem bob_root (ρ₀ ρ : t.Key) (st : BobState t Bool (Tag t)) (w : UMsg t C) (s : PQState t)
    (hP : PTP (fun _ => True) s) :
    Prod.map (mapR (bIP ρ s.dhA)) (stIP ρ) <$>
        ((recipient prm (HR o ae prm hasOPK kind enc uk tk ρ₀)).step st w).run s =ᵈ
      ((recipient prm (HR o ae prm hasOPK kind enc uk tk ρ)).step (bIP ρ s.dhA st) w).run
        (stIP ρ s) := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (simp only [recipient, bIP, StateT.run_pure, map_pure, Prod.map, mapR]
     exact EvalDistEq.rfl)
  simp only [recipient, bIP, StateT.run_bind]
  have hBK : ((HR o ae prm hasOPK kind enc uk tk ρ).bobKeys tk₀ sess₀ hh₀ wi).run (stIP ρ s) =
      Prod.map (Option.map (bvIP ρ s.dhA)) (stIP ρ) <$>
        ((HR o ae prm hasOPK kind enc uk tk ρ₀).bobKeys tk₀ sess₀ hh₀ wi).run s :=
    bobKeys_root o ae prm hasOPK kind enc uk tk ρ (kdR ρ₀) tk₀ sess₀ hh₀ wi s hP
  rw [hBK, bind_map_left, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun y _ => ?_
  rcases hy : y.1 with _ | ⟨bv, g⟩
  · simp only [hy, Prod.map, Option.map_none, StateT.run_pure, map_pure, mapR]
    exact EvalDistEq.rfl
  · simp only [hy, Prod.map, Option.map_some, pqCore, StateT.run_bind, StateT.run_pure,
      pure_bind, bvIP]
    have hch : ∀ b : Bool, (if b = true then
        ({ bv with keys := DH.Terminal.setRoot ρ bv.keys } : BView t) else bv).keys.chain =
        bv.keys.chain := fun b => by split_ifs <;> rfl
    have hpq : ∀ b : Bool, (if b = true then
        ({ bv with keys := DH.Terminal.setRoot ρ bv.keys } : BView t) else bv).keys.pqr =
        bv.keys.pqr := fun b => by split_ifs <;> rfl
    have had : ∀ b : Bool, bobAD (if b = true then
        ({ bv with keys := DH.Terminal.setRoot ρ bv.keys } : BView t) else bv) = bobAD bv :=
      fun b => by split_ifs <;> rfl
    rw [hch, had]
    rcases ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
    · simp only [StateT.run_pure, map_pure, Prod.map, mapR]
      exact EvalDistEq.rfl
    · simp only [Hybrids.liftM_run_st, StateT.run_bind, bind_map_left, StateT.run_pure,
        map_bind, map_pure, hpq, had]
      refine EvalDistEq.bind_congr_of_support _ fun c' _ => ?_
      simp only [Prod.map, mapR, bIP]
      exact EvalDistEq.rfl

theorem init_root (ρ₀ ρ : t.Key) (d : Option (GIn t)) (s : PQState t) :
    Prod.map (mapI (bIP ρ d)) (stIP ρ) <$>
        ((recipient prm (HR o ae prm hasOPK kind enc uk tk ρ₀)).init tk).run s =ᵈ
      ((recipient prm (HR o ae prm hasOPK kind enc uk tk ρ)).init tk).run (stIP ρ s) := by
  simp only [recipient]
  rcases tk.spkSig with e | σ
  · simp only [StateT.run_pure, map_pure, Prod.map, mapI, bIP]
    exact EvalDistEq.rfl
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, Hybrids.liftM_run_st,
    bind_map_left, StateT.run_modify, map_bind]
  have ho : (stIP ρ s).opens = s.opens := rfl
  rw [ho]
  simp only [StateT.run_pure, pure_bind, bind_assoc]
  refine EvalDistEq.bind_congr_of_support (openAt o hasOPK kind none none s.opens tk)
    fun r _ => ?_
  rcases r with ⟨_ | sess, p?⟩
  · simp only [Option.map_none, StateT.run_pure, map_pure, Prod.map, mapI, bIP]
    exact EvalDistEq.rfl
  · simp only [Option.map_some, StateT.run_pure, map_pure, Prod.map, mapI, bIP]
    have : stIP ρ (afterOpenP s (some sess, p?)) = afterOpenP (stIP ρ s) (some sess, p?) := rfl
    rw [this]

end Party


section Tok

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (ρ₀ : t.Key)

/-- The token state: a state of the world with the placeholder root `ρ₀`, and the reveal mark. -/
abbrev TS := (AKE.UAKE.Env (uakeSim prm (HR o ae prm hasOPK kind enc uk tk ρ₀)) × PQState t) × Bool

/-- The invariant of the token world. -/
def TI (s : TS o ae prm hasOPK kind enc uk tk ρ₀) : Prop :=
  HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk false
    (kd := kdR ρ₀) s.1 ∧
  KI o ae prm hasOPK kind enc uk tk (fun _ => True) (kdR ρ₀) s.1

theorem implTG_mem (ρ : t.Key) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (s : TS o ae prm hasOPK kind enc uk tk ρ₀) (z)
    (hz : z ∈ support (((implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ) q).run
      s)) :
    ∃ z' ∈ support (((flatImpl (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ₀) tk) q).run s.1),
      z.2 = (z'.2, s.2 || isTokRevP q s.1) := by
  simp only [implTG, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact ⟨z', hz', rfl⟩

theorem ti_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (ρ : t.Key) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (s : TS o ae prm hasOPK kind enc uk tk ρ₀) (hs : TI o ae prm hasOPK kind enc uk tk ρ₀ s) (z)
    (hz : z ∈ support (((implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ) q).run
      s)) : TI o ae prm hasOPK kind enc uk tk ρ₀ z.2 := by
  obtain ⟨z', hz', he⟩ := implTG_mem o ae prm hasOPK kind enc uk tk ρ₀ ρ q s z hz
  rw [he]
  have hed : ∀ ss, good ss → ∀ e ∈ support (edOf enc .keysIdeal none ss), good e := by
    intro ss hss e he
    simp only [edOf, support_pure, Set.mem_singleton_iff] at he
    rw [he]; exact hss
  exact ⟨hinv_step (kd := kdR ρ₀) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
    (kind := kind) (keysMode := true) (ed := edOf enc .keysIdeal) (gs := none) (gi := false)
    (rawTrue := false) (pin := none) (uk := uk) (tk := tk) (gr := false) valid shape good cipher
    h huk hlr hlr1 (fun h' => by cases h') (fun p' hp' => by cases hp') hed q _ hs.1 _ hz',
    kinv_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr
      (fun _ => True) (kdR ρ₀) (fun _ _ => trivial) q _ hs _ hz'⟩

theorem tsIP_none (ρ : t.Key) (d : Option (GIn t)) {H₁ H₂ : Hooks t Msg C Bool (Tag t)
    (StateT (PQState t) ProbComp)} (ts : AKE.UAKE.TSession (uakeSim prm H₁))
    (h : ∀ tk' s' hh bv g, (ts.state : BobState t Bool (Tag t)) = .done tk' s' hh bv g →
      g.2.2 = false) :
    tsIP (H₂ := H₂) ρ d ts = tsIP ρ none ts := by
  have hb : bIP ρ d ts.state = bIP ρ none ts.state := by
    rcases hst : (ts.state : BobState t Bool (Tag t)) with _ | _ | ⟨tk', s', hh, bv, g⟩
    · rfl
    · rfl
    · have := h tk' s' hh bv g hst
      simp [bIP, tOn, this]
  have ht : tokP d (ts.state : BobState t Bool (Tag t)) = tokP none ts.state := by
    rcases hst : (ts.state : BobState t Bool (Tag t)) with _ | _ | ⟨tk', s', hh, bv, g⟩
    · rfl
    · rfl
    · have := h tk' s' hh bv g hst
      simp [tokP, tOn, this]
  simp only [tsIP, hb, ht]

/-- **The token world projects to the world with root `ρ`** step by step. -/
theorem nat_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (ρ : t.Key) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (s : TS o ae prm hasOPK kind enc uk tk ρ₀) (hs : TI o ae prm hasOPK kind enc uk tk ρ₀ s) :
    Prod.map id (fun s' => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s'.1) <$>
        ((implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ) q).run s =ᵈ
      ((flatImpl (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ) tk) q).run (interpP ρ s.1) := by
  obtain ⟨hH, hK⟩ := hs
  refine nat_stepG tk ρ q s (fun w _ => ?_) (fun w _ z hz ts hts => ?_)
    (fun sid ts w _ _ => ?_) (fun sid ts w z hz => ?_) ?_ (fun z hz => ?_)
  · refine alice_root o ae prm hasOPK kind enc uk tk ρ₀ ρ _ w s.1.2 fun uk' hst => ?_
    exact hK.tab.1 (hH.start uk' hst).2.2.1
  · rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
      uk tk (kd := kdR ρ₀) _ w s.1.2 z hz with ⟨-, h2⟩ | ⟨uk', B, y, hst, -⟩ | ⟨u1, u2, u3,
          u4, -, h3⟩
    · rw [h2]
    · have hd0 := (hH.start uk' hst).2.2.1
      have hno : ∀ tk' s' hh bv g, (ts.state : BobState t Bool (Tag t)) = .done tk' s' hh bv g →
          g.2.2 = false := by
        intro tk' s' hh bv g hd
        by_contra hg
        have := hK.bob ts hts tk' s' hh bv g hd (by simpa using hg)
        rw [show s.1.2.dhA = none from hd0] at this
        cases this
      rw [tsIP_none prm ρ z.2.dhA ts hno, tsIP_none prm ρ s.1.2.dhA ts hno]
    · rw [h3]
  · exact bob_root o ae prm hasOPK kind enc uk tk ρ₀ ρ ts.state w s.1.2 hK.tab
  · exact (bob_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
      (kd := kdR ρ₀) _ w s.1.2 z hz).2.2.1
  · exact init_root o ae prm hasOPK kind enc uk tk ρ₀ ρ s.1.2.dhA s.1.2
  · rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
      (kd := kdR ρ₀) s.1.2 z hz with ⟨h1, h2⟩ | ⟨r, -, h2, hnone, hsome⟩
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
    · refine ⟨by rw [h2]; rfl, ?_⟩
      rcases hr1 : r.1 with _ | sess
      · rw [hnone hr1]; rfl
      · obtain ⟨σ, hz1⟩ := hsome sess hr1
        rw [hz1]; rfl

/-- Alice's output at the stage boundary on the target path is the token. -/
def kindP : AliceState t Msg (Tag t) → SymbolicRoot.K0Kind t.Key
  | .done _ av _ g => if g.2.2 then .sym else .fallback av.keys.root
  | _ => .none

variable (msg : Msg) in
/-- **The token game** of the slot-free world with ideal keys. -/
noncomputable def symGP (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    SymbolicRoot.SymGame (ℕ ⊕ AKE.UAKE.Op (UMsg t C))
      (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) (TS o ae prm hasOPK kind enc uk tk ρ₀)
      A.State t.Key where
  impl ρ := implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ
  chal := A.challenge uk none
  post := A.post
  s₀ := ((initE uk, PQState.init t), false)
  bnd s := ((Flatten.doneE s.1.1, s.1.2), s.2)
  kind s := kindP s.1.1.challenge.state

theorem ti_init : TI o ae prm hasOPK kind enc uk tk ρ₀ ((initE uk, PQState.init t), false) := by
  refine ⟨hinv_init, ⟨⟨fun _ => rfl, fun dA hd => by cases hd⟩, ?_, ?_, ?_⟩⟩
  · intro uk' av enc' g h' _
    rcases h' with h' | h' <;> cases h'
  · intro uk' av enc' g h' _
    rcases h' with h' | h' <;> cases h'
  · intro ts hts
    simp [Flatten.initE] at hts

variable (msg : Msg) in
/-- **The token game satisfies the hypotheses of the symbolic-root theorem.** -/
theorem symGP_good (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).Good
      (TI o ae prm hasOPK kind enc uk tk ρ₀) (fun s => s.2 = true) where
  inv₀ := ti_init o ae prm hasOPK kind enc uk tk ρ₀
  hinv ρ q s hs := ti_step o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk hlr
    hlr1 ρ q s hs
  habs ρ q s _ hb z hz := by
    obtain ⟨z', -, he⟩ := implTG_mem o ae prm hasOPK kind enc uk tk ρ₀ ρ q s z hz
    rw [he]; simp [hb]
  hagree ρ ρ' q s _ hb E := by
    simp only [symGP, implTG, StateT.run_mk, prEvent_map]
    by_cases ht : isTokRevP q s.1 = true
    · rw [prEvent_eq_zero_of_forall_not _ _ fun y h => h.2 (by simp [ht]),
        prEvent_eq_zero_of_forall_not _ _ fun y h => h.2 (by simp [ht])]
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
  bnd_inv s hs := ⟨hs.1.done, ⟨hs.2.tab, hs.2.alice, hs.2.fb, hs.2.bob⟩⟩
  bnd_bad s hs := hs

end Tok


section Gen2

variable {t : Types} {Msg C : Type} [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
  [DecidableEq t.Bytes] [DecidableEq Msg] {prm : UParams t}
  {H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}

theorem interp_init (ρ : t.Key) (uk : AliceLT t Msg) :
    interpP (H₂ := H₂) ρ ((initE uk, PQState.init t) :
      AKE.UAKE.Env (uakeSim prm H₁) × PQState t) = (initE uk, PQState.init t) := rfl

theorem interp_done (ρ : t.Key) (x : AKE.UAKE.Env (uakeSim prm H₁) × PQState t) :
    interpP (H₂ := H₂) ρ (Flatten.doneE x.1, x.2) =
      (Flatten.doneE (interpP (H₂ := H₂) ρ x).1, (interpP (H₂ := H₂) ρ x).2) := rfl

theorem keyOf_interp (ρ : t.Key) (x : AKE.UAKE.Env (uakeSim prm H₁) × PQState t) :
    keyOf (interpP (H₂ := H₂) ρ x).1 = (kindP (x.1.challenge.state : AliceState t Msg (Tag
        t))).key ρ := by
  rcases x with ⟨⟨cl, ⟨st, tr⟩, dn, tss⟩, s⟩
  rcases st with _ | _ | ⟨uk, av, enc, g⟩ <;> try rfl
  simp only [interpP, envIP, keyOf, aIP, kindP, aliceOut]
  split_ifs <;> rfl

end Gen2


section TokRun

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (ρ₀ : t.Key)

/-- **The runs of the token world**, mapped by the interpretation `ρ`, are the runs of the world
with root `ρ`. -/
theorem tok_run2 (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (ρ : t.Key) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (E : Run2 (AKE.UAKE.Env (uakeSim prm (HR o ae prm hasOPK kind enc uk tk ρ)) × PQState t) St →
      Prop) :
    Pr{let w ← run2 (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
        ((initE uk, PQState.init t), false) (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2))
        (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ) ch po}[
        E (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1) w)] =
      Pr{let r ← runH (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ) uk tk ch po}[E r] := by
  have hD := run2_dist (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
    (flatImpl (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ) tk)
    (TI o ae prm hasOPK kind enc uk tk ρ₀)
    (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1)
    (fun q s hs z hz => ti_step o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk
      hlr hlr1 ρ q s hs z hz)
    (fun q s hs => nat_step o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk hlr
      hlr1 ρ q s hs)
    (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2)) (fun x => (Flatten.doneE x.1, x.2))
    (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ)
    (fun x => Flatten.keyOf x.1)
    (fun s hs => ⟨⟨hs.1.done, ⟨hs.2.tab, hs.2.alice, hs.2.fb, hs.2.bob⟩⟩, interp_done ρ s.1⟩)
    (fun s => keyOf_interp ρ s.1) ch po _ (ti_init o ae prm hasOPK kind enc uk tk ρ₀)
  rw [interp_init] at hD
  unfold runH
  rw [← EvalDistEq.prEvent_eq hD, prEvent_map]

/-- **Deferral of Alice's keys** for a continuation kept by the cast between the worlds. -/
theorem defer_gen (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (D : ProbComp (Keys t)) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (F : (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) →
      Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) St → ProbComp Prop)
    (hF : ∀ (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
      (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × PQState t) St),
      prEvent (F H₂ (Run2.map (Prod.map (envMap (H₂ := H₂) id id) id) r)) = prEvent (F H₁ r)) :
    prEvent (D >>= fun v => runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (pure v)) uk tk
        ch po >>= F (HK o ae prm hasOPK kind enc uk tk (pure v))) =
      prEvent (runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk D) uk tk ch po >>=
        F (HK o ae prm hasOPK kind enc uk tk D)) := by
  have hD := defer_keys o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1 D
    (fun x => Flatten.keyOf x.1) ch po
  unfold runH
  have e1 : prEvent (run2 (flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk D) tk)
      (initE uk, PQState.init t) (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1)
      ch po >>= F (HK o ae prm hasOPK kind enc uk tk D)) =
      prEvent ((D >>= fun v => run2 (conjI (HK o ae prm hasOPK kind enc uk tk D)
        (HK o ae prm hasOPK kind enc uk tk (pure v)) tk) (initE uk, PQState.init t)
        (fun x => (Flatten.doneE x.1, x.2)) (fun x => Flatten.keyOf x.1) ch po) >>=
        F (HK o ae prm hasOPK kind enc uk tk D)) :=
    DH.Forge.prEvent_congr_dist (EvalDistEq.bind hD.symm fun _ => EvalDistEq.rfl)
  rw [e1, bind_assoc]
  refine Experiments.pe_congr _ _ _ fun v => ?_
  have hC := run2_conjI (prm := prm) (HK o ae prm hasOPK kind enc uk tk D)
    (HK o ae prm hasOPK kind enc uk tk (pure v)) tk (fun x => Flatten.keyOf x.1) ch po
    (initE uk, PQState.init t)
  rw [keyOf_cast, envMap_initE] at hC
  simp only at hC
  rw [← DH.Forge.prEvent_congr_dist (EvalDistEq.bind hC fun _ => EvalDistEq.rfl), bind_map_left]
  refine Experiments.pe_congr _ _ _ fun r => ?_
  exact (hF _ _ r).symm

/-- **Deferral of the root of Alice's keys.** -/
theorem defer_root (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (F : (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) →
      Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) St → ProbComp Prop)
    (hF : ∀ (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
      (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × PQState t) St),
      prEvent (F H₂ (Run2.map (Prod.map (envMap (H₂ := H₂) id id) id) r)) = prEvent (F H₁ r)) :
    prEvent (runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk ch po >>=
        F (HK o ae prm hasOPK kind enc uk tk (keysDist t))) =
      prEvent (($ᵗ t.Key : ProbComp t.Key) >>= fun ρ =>
        runH (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ) uk tk ch po >>=
          F (HR o ae prm hasOPK kind enc uk tk ρ)) := by
  rw [← defer_gen o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (keysDist t) ch po F hF]
  have hk : keysDist t = (($ᵗ t.Key : ProbComp t.Key) >>= fun ρ => kdR ρ) := rfl
  rw [hk, bind_assoc]
  refine Experiments.pe_congr _ _ _ fun ρ => ?_
  exact defer_gen o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (kdR ρ) ch po F hF

/-- `tok_run2` with a continuation. -/
theorem tok_run2' (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (ρ : t.Key) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool)
    (G : Run2 (AKE.UAKE.Env (uakeSim prm (HR o ae prm hasOPK kind enc uk tk ρ)) × PQState t) St →
      ProbComp Prop) :
    prEvent (run2 (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
        ((initE uk, PQState.init t), false) (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2))
        (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ) ch po >>=
        fun w => G (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ
            s.1) w)) =
      prEvent (runH (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ) uk tk ch po >>= G) := by
  have hD := run2_dist (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
    (flatImpl (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ) tk)
    (TI o ae prm hasOPK kind enc uk tk ρ₀)
    (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1)
    (fun q s hs z hz => ti_step o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk
      hlr hlr1 ρ q s hs z hz)
    (fun q s hs => nat_step o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk hlr
      hlr1 ρ q s hs)
    (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2)) (fun x => (Flatten.doneE x.1, x.2))
    (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ)
    (fun x => Flatten.keyOf x.1)
    (fun s hs => ⟨⟨hs.1.done, ⟨hs.2.tab, hs.2.alice, hs.2.fb, hs.2.bob⟩⟩, interp_done ρ s.1⟩)
    (fun s => keyOf_interp ρ s.1) ch po _ (ti_init o ae prm hasOPK kind enc uk tk ρ₀)
  rw [interp_init] at hD
  unfold runH
  rw [← DH.Forge.prEvent_congr_dist (EvalDistEq.bind hD fun _ => EvalDistEq.rfl), bind_map_left]

/-- The key-distinguishing stage of the token world keeps Alice's Diffie-Hellman part. -/
theorem tok_post (ρ : t.Key) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (s : TS o ae prm hasOPK kind enc uk tk ρ₀) (hd : s.1.1.challengeDone = true) (z)
    (hz : z ∈ support ((simulateQ (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
      oa).run s)) : z.2.1.2.dhA = s.1.2.dhA := by
  have := simulateQ_run_preserves_inv_of_query _
    (fun y : TS o ae prm hasOPK kind enc uk tk ρ₀ =>
      y.1.1.challengeDone = true ∧ y.1.2.dhA = s.1.2.dhA)
    (fun q y hy w hw => by
      obtain ⟨w', hw', he⟩ := implTG_mem o ae prm hasOPK kind enc uk tk ρ₀ ρ q y w hw
      rw [he]
      obtain ⟨hd', hst⟩ := flat_done _ tk q y.1.1 y.1.2 hy.1 w' hw'
      refine ⟨hd', ?_⟩
      rcases hst with h1 | ⟨-, a, ha, h1⟩ | ⟨sid, w0, ts, -, -, a, ha, h1⟩
      · rw [h1]; exact hy.2
      · rw [h1, ← hy.2]
        rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
          (kd := kdR ρ₀) y.1.2 a ha with ⟨-, h2⟩ | ⟨r, -, h2, -⟩
        · rw [h2]
        · rw [h2]; rfl
      · rw [h1, ← hy.2]
        exact (bob_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
          uk tk (kd := kdR ρ₀) _ w0 y.1.2 a ha).2.2.1) oa s ⟨hd, rfl⟩ z hz
  exact this.2

end TokRun



section Keep

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {σ η τ : Type}
  {H : Hooks t Msg C η τ (StateT σ ProbComp)}

/-- A step keeps every session with a key, with its state, key and transcript, and keeps it
revealed. -/
theorem flat_keep (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm H) × σ) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) H tk) q).run x)) :
    ∀ ts ∈ x.1.tSessions, ts.key ≠ none → ∃ ts' ∈ z.2.1.tSessions, ts'.state = ts.state ∧
      ts'.key = ts.key ∧ (ts.revealed = true → ts'.revealed = true) := by
  refine DecapsErr.flat_rel_q _ tk (fun _ => True)
    (fun x z => ∀ ts ∈ x.1.tSessions, ts.key ≠ none → ∃ ts' ∈ z.1.tSessions,
      ts'.state = ts.state ∧ ts'.key = ts.key ∧ (ts.revealed = true → ts'.revealed = true)) q
    (fun x _ ts hts _ => ⟨ts, hts, rfl, rfl, id⟩) ?_ ?_ ?_ ?_ x trivial z hz
  · intro e s w _ _ _ z _ ts hts _
    refine ⟨ts, ?_, rfl, rfl, id⟩
    generalize z.1 = r
    cases r <;> exact hts
  · intro e s sid ts₀ w _ hts₀ hk₀ z _ ts hts hk
    have hne : ts ≠ ts₀ ∨ True := Or.inr trivial
    have hkey : ∀ t', e.tSessions[sid]? = some t' → ¬ (t'.key ≠ none) := by
      intro t' h'; rw [hts₀] at h'; cases h'; simp [hk₀]
    generalize hr : z.1 = r
    cases r with
    | reject => exact ⟨ts, hts, rfl, rfl, id⟩
    | acceptAndSend st w' dn =>
      exact ⟨ts, DH.Forge.mem_set_of_key (fun t' => t'.key ≠ none) hts hk hkey, rfl, rfl, id⟩
    | complete st =>
      exact ⟨ts, DH.Forge.mem_set_of_key (fun t' => t'.key ≠ none) hts hk hkey, rfl, rfl, id⟩
  · intro e s _ _ z _ ts hts _
    exact ⟨ts, by simp [openNext, hts], rfl, rfl, id⟩
  · intro e s sid _ ts hts _
    simp only [revealNext]
    rcases h : e.tSessions[sid]? with _ | ts₀
    · exact ⟨ts, hts, rfl, rfl, id⟩
    · rcases hk : ts₀.key with _ | kk
      · simp only [hk]; exact ⟨ts, hts, rfl, rfl, id⟩
      · simp only [hk]
        by_cases heq : ts = ts₀
        · subst heq
          exact ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 h).1 _, rfl, hk.symm, fun _ => rfl⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hts
          refine ⟨_, ?_, rfl, rfl, id⟩
          by_cases hs : i = sid
          · subst hs; rw [List.getElem?_eq_getElem hi] at h; cases h; exact absurd rfl heq
          · rw [List.mem_iff_getElem]
            exact ⟨i, by simpa using hi, by rw [List.getElem_set_ne (Ne.symm hs)]⟩

end Keep

section Score

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (ρ₀ : t.Key)

open Classical in
/-- The mask of the token game: off a successful target attempt, `sigBad`, `coll`, a revealed
partner on the tag, or a win without a partner on the tag. -/
def mkP {A : Type} (y : (A × TS o ae prm hasOPK kind enc uk tk ρ₀) ×
    (Bool × TS o ae prm hasOPK kind enc uk tk ρ₀)) : Bool :=
  !decide (TFired y.1.2.1.2) || sigBad kind tk y.1.2.1.1 || coll kind y.1.2.1.1 y.2.2.1.1 ||
    decide (AKE.UAKE.revealedPartnered (tgP (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ₀))
      y.2.2.1.1.challenge.state y.2.2.1.1.tSessions) ||
    simForge (tgP (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ₀)) (crOf y.1.2.1.1) y.1.2.1.1

open Classical in
theorem F6_mask {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)} {St : Type}
    (r : Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) St) (c : Bool) :
    F6 (tgP (prm := prm) H) kind tk r c =
      if (sigBad kind tk r.sCh.1 || coll kind r.sCh.1 r.sPo.1 ||
        decide (AKE.UAKE.revealedPartnered (tgP (prm := prm) H) r.sPo.1.challenge.state
          r.sPo.1.tSessions) || simForge (tgP (prm := prm) H) (crOf r.sCh.1) r.sCh.1) = true
      then c else (r.guess == r.b) := by
  unfold F6
  rw [DH.Terminal.simOutcome_true]
  simp only [srOf]
  by_cases h1 : (sigBad kind tk r.sCh.1 || coll kind r.sCh.1 r.sPo.1) = true
  · simp only [h1, ↓reduceIte, Bool.true_or]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_eq_true] at h1
    simp only [Bool.or_eq_false_iff] at h1
    simp only [h1.1, h1.2, Bool.false_or]
    congr

open Classical in
/-- **The score on a token run.** -/
theorem score_tok (ρ : t.Key) {St : Type} (w : Run2 (TS o ae prm hasOPK kind enc uk tk ρ₀) St)
    (hT : w.sPo.1.2.dhA = w.sCh.1.2.dhA) (c : Bool) :
    (TFired (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1)
        w).sPo.2 ∧
      F6 (tgP (prm := prm) (HR o ae prm hasOPK kind enc uk tk ρ)) kind tk
        (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1) w)
            c = true) ↔
      ((if mkP o ae prm hasOPK kind enc uk tk ρ₀ ((w.st, w.sCh), (w.guess, w.sPo)) then c
        else (w.guess == w.b)) = true ∧ TFired w.sCh.1.2) := by
  have hmap : Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1) w =
      Run2.map (interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ) (Run2.map Prod.fst w) := rfl
  have hT' : TFired (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1)
      w).sPo.2 ↔ TFired w.sCh.1.2 := by
    show (w.sPo.1.2.dhA).isSome ↔ (w.sCh.1.2.dhA).isSome
    rw [hT]
  rw [hT', hmap, F6_interp, F6_mask]
  simp only [Run2.map, mkP]
  by_cases hW : TFired w.sCh.1.2
  · simp only [hW, decide_true, Bool.not_true, Bool.false_or, and_true, true_and]
    have : ∀ (b₁ b₂ : Bool) (x y : Bool), b₁ = b₂ → ((if b₁ = true then x else y) = true ↔
        (if b₂ = true then x else y) = true) := by
      intro b₁ b₂ x y h; rw [h]
    exact this _ _ _ _ (by congr)
  · simp only [hW, and_false, iff_false]
    tauto

/-- After a reveal of a token, a revealed session holds the token. -/
def BI (s : TS o ae prm hasOPK kind enc uk tk ρ₀) : Prop :=
  s.2 = true → ∃ ts ∈ s.1.1.tSessions, ts.revealed = true ∧
    tokP s.1.2.dhA (ts.state : BobState t Bool (Tag t)) = true ∧ ts.key ≠ none

theorem bi_step (ρ : t.Key) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (s : TS o ae prm hasOPK kind enc uk tk ρ₀) (hs : TI o ae prm hasOPK kind enc uk tk ρ₀ s)
    (hb : BI o ae prm hasOPK kind enc uk tk ρ₀ s) (z)
    (hz : z ∈ support (((implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ) q).run
      s)) : BI o ae prm hasOPK kind enc uk tk ρ₀ z.2 := by
  obtain ⟨z', hz', he⟩ := implTG_mem o ae prm hasOPK kind enc uk tk ρ₀ ρ q s z hz
  rw [he]
  intro hb'
  rcases hs2 : s.2
  · rw [hs2, Bool.false_or] at hb'
    rcases q with u | op
    · simp [isTokRevP] at hb'
    rcases op with _ | ⟨sid, w⟩ | sid | w
    · simp [isTokRevP] at hb'
    · simp [isTokRevP] at hb'
    · simp only [isTokRevP, tokAtP] at hb'
      rcases h : s.1.1.tSessions[sid]? with _ | ts
      · rw [h] at hb'; cases hb'
      rw [h] at hb'
      simp only [Bool.and_eq_true] at hb'
      obtain ⟨htok, hk⟩ := hb'
      rcases hkk : ts.key with _ | kk
      · rw [hkk] at hk; simp at hk
      have hz'' := hz'
      rw [flat_reveal_run] at hz''
      have hz3 : z' = ((revealNext prm (HR o ae prm hasOPK kind enc uk tk ρ₀) s.1.1 sid).1,
          (revealNext prm (HR o ae prm hasOPK kind enc uk tk ρ₀) s.1.1 sid).2, s.1.2) := hz''
      rw [hz3]
      simp only [revealNext, h, hkk]
      exact ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 h).1 _, rfl, htok, by simp [hkk]⟩
    · simp [isTokRevP] at hb'
  · obtain ⟨ts, hts, hrev, htok, hk⟩ := hb hs2
    obtain ⟨ts', hts', hst, hkey, hrv⟩ := flat_keep tk q s.1 z' hz' ts hts hk
    have hd : z'.2.2.dhA = s.1.2.dhA := by
      rcases dhA_or_sess o ae prm hasOPK kind enc uk tk (kdR ρ₀) q s.1 hs.1 z' hz' with h1 | ⟨h0, -⟩
      · exact h1
      · rw [h0] at htok
        rcases hst' : (ts.state : BobState t Bool (Tag t)) with _ | _ | ⟨_, _, _, _, g⟩ <;>
          rw [hst'] at htok <;> simp [tokP, tOn] at htok
    refine ⟨ts', hts', hrv hrev, ?_, by rw [hkey]; exact hk⟩
    show tokP z'.2.2.dhA (ts'.state : BobState t Bool (Tag t)) = true
    rw [hd, hst]
    exact htok

/-- The key-distinguishing stage of the token world keeps Alice's state. -/
theorem tok_post_chal (ρ : t.Key) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (s : TS o ae prm hasOPK kind enc uk tk ρ₀) (hd : s.1.1.challengeDone = true) (z)
    (hz : z ∈ support ((simulateQ (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
      oa).run s)) : z.2.1.1.challenge.state = s.1.1.challenge.state := by
  have := simulateQ_run_preserves_inv_of_query _
    (fun y : TS o ae prm hasOPK kind enc uk tk ρ₀ =>
      y.1.1.challengeDone = true ∧ y.1.1.challenge.state = s.1.1.challenge.state)
    (fun q y hy w hw => by
      obtain ⟨w', hw', he⟩ := implTG_mem o ae prm hasOPK kind enc uk tk ρ₀ ρ q y w hw
      rw [he]
      refine ⟨(flat_done _ tk q y.1.1 y.1.2 hy.1 w' hw').1, ?_⟩
      rw [← hy.2]
      exact DecapsErr.flat_rel_q _ tk (fun x => x.1.challengeDone = true)
        (fun x z => z.1.challenge.state = x.1.challenge.state) q (fun _ _ => rfl)
        (fun e s' w _ h1 h2 => by rw [h1] at h2; cases h2)
        (fun e s' sid ts w _ _ _ z _ => by generalize z.1 = r; cases r <;> rfl)
        (fun e s' _ _ z _ => rfl)
        (fun e s' sid _ => by
          simp only [revealNext]
          split
          · rfl
          · split <;> rfl) y.1 hy.1 w' hw') oa s ⟨hd, rfl⟩ z hz
  exact this.2

/-- The charged event: Alice is done on the target path, and a session of Bob done on her tag has
associated data other than hers. -/
def NqP {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H)) : Prop :=
  ∃ uk' av enc' g, (e.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g ∧
    g.2.2 = true ∧ ∃ ts ∈ e.tSessions, ∃ tk' s' hh bv g',
      (ts.state : BobState t Bool (Tag t)) = .done tk' s' hh bv g' ∧ g'.2 = g.2 ∧
        bobAD bv ≠ aliceAD av

theorem NqP_envIP {H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)} (ρ : t.Key)
    (d : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    NqP prm (envIP (H₂ := H₂) ρ d e) ↔ NqP prm e := by
  rcases e with ⟨cl, ⟨st, tr⟩, dn, tss⟩
  have hb : ∀ (bst : BobState t Bool (Tag t)) tk' s' hh bv g',
      bIP ρ d bst = .done tk' s' hh bv g' → ∃ bv₀, bst = .done tk' s' hh bv₀ g' ∧
        bobAD bv₀ = bobAD bv := by
    intro bst tk' s' hh bv g' h
    rcases bst with _ | _ | ⟨tk₀, s₀, hh₀, bv₀, g₀⟩ <;> simp only [bIP] at h <;> try cases h
    exact ⟨bv₀, rfl, by split_ifs <;> rfl⟩
  constructor
  · rintro ⟨uk', av, enc', g, hst, hg, ts, hts, tk', s', hh, bv, g', hsb, hgg, hne⟩
    simp only [envIP] at hst hts
    rcases st with _ | _ | ⟨uk₀, av₀, enc₀, g₀⟩ <;> simp only [aIP] at hst <;> try cases hst
    obtain ⟨ts₀, hts₀, rfl⟩ := List.mem_map.1 hts
    obtain ⟨bv₀, hsb₀, hbv⟩ := hb _ _ _ _ _ _ hsb
    refine ⟨uk', av₀, enc', g, rfl, hg, ts₀, hts₀, tk', s', hh, bv₀, g', hsb₀, hgg, ?_⟩
    rw [hbv]
    have : aliceAD (if g.2.2 = true then
        ({ av₀ with keys := DH.Terminal.setRoot ρ av₀.keys } : AView t) else av₀) =
            aliceAD av₀ := by
      split_ifs <;> rfl
    rw [← this]; exact hne
  · rintro ⟨uk', av, enc', g, hst, hg, ts, hts, tk', s', hh, bv, g', hsb, hgg, hne⟩
    simp only at hst hts
    subst hst
    refine ⟨uk', _, enc', g, rfl, hg, tsIP ρ d ts, List.mem_map.2 ⟨ts, hts, rfl⟩, tk', s', hh,
      (if tOn d g' = true then ({ bv with keys := DH.Terminal.setRoot ρ bv.keys } : BView t)
        else bv), g', ?_, hgg, ?_⟩
    · simp only [tsIP, hsb, bIP]; rfl
    · have e1 : aliceAD (if g.2.2 = true then
          ({ av with keys := DH.Terminal.setRoot ρ av.keys } : AView t) else av) = aliceAD av := by
        split_ifs <;> rfl
      have e2 : bobAD (if tOn d g' = true then
          ({ bv with keys := DH.Terminal.setRoot ρ bv.keys } : BView t) else bv) = bobAD bv := by
        split_ifs <;> rfl
      rw [e1, e2]; exact hne

theorem NqP_cast {H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)}
    (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    NqP prm (envMap (H₂ := H₂) id id e) ↔ NqP prm e := by
  rcases e with ⟨cl, ⟨st, tr⟩, dn, tss⟩
  simp only [NqP, envMap, List.mem_map, tsMap, id]
  constructor
  · rintro ⟨uk', av, enc', g, hst, hg, _, ⟨ts, hts, rfl⟩, rest⟩
    exact ⟨uk', av, enc', g, hst, hg, ts, hts, rest⟩
  · rintro ⟨uk', av, enc', g, hst, hg, ts, hts, rest⟩
    exact ⟨uk', av, enc', g, hst, hg, _, ⟨ts, hts, rfl⟩, rest⟩

variable (msg : Msg) in
theorem world_facts (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    ∀ y ∈ support ((symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b),
      (TI o ae prm hasOPK kind enc uk tk ρ₀ y.1.2 ∧ BI o ae prm hasOPK kind enc uk tk ρ₀ y.1.2) ∧
      (TI o ae prm hasOPK kind enc uk tk ρ₀ y.2.2 ∧ BI o ae prm hasOPK kind enc uk tk ρ₀ y.2.2) ∧
      (y.2.2.1.2.dhA = y.1.2.1.2.dhA ∧ y.2.2.1.1.challenge.state = y.1.2.1.1.challenge.state) :=
  DH.Terminal.world_mem (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A)
    (fun s => TI o ae prm hasOPK kind enc uk tk ρ₀ s ∧ BI o ae prm hasOPK kind enc uk tk ρ₀ s)
    (fun s s' => s'.1.2.dhA = s.1.2.dhA ∧ s'.1.1.challenge.state = s.1.1.challenge.state)
    ⟨ti_init o ae prm hasOPK kind enc uk tk ρ₀, fun hb => by cases hb⟩
    (fun ρ q s hs z hz => ⟨ti_step o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk
      hlr hlr1 ρ q s hs.1 z hz, bi_step o ae prm hasOPK kind enc uk tk ρ₀ ρ q s hs.1 hs.2 z hz⟩)
    (fun s hs => ⟨⟨hs.1.1.done, ⟨hs.1.2.tab, hs.1.2.alice, hs.1.2.fb, hs.1.2.bob⟩⟩, hs.2⟩)
    (fun ρ s _ oa z hz => ⟨tok_post o ae prm hasOPK kind enc uk tk ρ₀ ρ oa
      ((Flatten.doneE s.1.1, s.1.2), s.2) rfl z hz,
      tok_post_chal o ae prm hasOPK kind enc uk tk ρ₀ ρ oa ((Flatten.doneE s.1.1, s.1.2), s.2) rfl
        z hz⟩) b

variable (msg : Msg) in
theorem symGP_hmF (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    ∀ y ∈ support ((symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b), ∀ k,
      (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).kind y.1.2 = .fallback k →
        mkP o ae prm hasOPK kind enc uk tk ρ₀ y = true := by
  intro y hy k hk
  obtain ⟨⟨hT, -⟩, -, -⟩ := world_facts o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good
    cipher h huk hlr hlr1 A b y hy
  simp only [symGP] at hk
  rcases hst : (y.1.2.1.1.challenge.state : AliceState t Msg (Tag t)) with _ | _ |
    ⟨uk', av, enc', g⟩ <;> rw [hst] at hk <;> simp only [kindP] at hk
  · cases hk
  · cases hk
  · split_ifs at hk with hg
    have hd := hT.2.fb uk' av enc' g (Or.inr hst) (by simpa using hg)
    simp only [mkP, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    left; left; left; left
    intro hT'
    unfold TFired at hT'
    rw [hd] at hT'
    cases hT'

open Classical in
variable (msg : Msg) in
theorem symGP_hmS (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    ∀ y ∈ support ((symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b),
      (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).kind y.1.2 = .sym → y.2.2.2 = true →
        ¬NqP prm y.2.2.1.1 → mkP o ae prm hasOPK kind enc uk tk ρ₀ y = true := by
  intro y hy hk hb hn
  obtain ⟨⟨hT, -⟩, ⟨-, hB⟩, hd, hc⟩ := world_facts o ae prm hasOPK kind enc uk tk ρ₀ msg valid
    shape good cipher h huk hlr hlr1 A b y hy
  simp only [symGP] at hk
  rcases hst : (y.1.2.1.1.challenge.state : AliceState t Msg (Tag t)) with _ | _ |
    ⟨uk', av, enc', g⟩ <;> rw [hst] at hk <;> simp only [kindP] at hk
  · cases hk
  · cases hk
  split_ifs at hk with hg
  have hka := (hT.2.alice uk' av enc' g (Or.inr hst) hg).2
  obtain ⟨ts, hts, hrev, htok, -⟩ := hB hb
  rw [hd, hka] at htok
  rcases hsb : (ts.state : BobState t Bool (Tag t)) with _ | _ | ⟨tk', s', hh, bv, g'⟩ <;>
    rw [hsb] at htok <;> simp only [tokP, tOn, Bool.and_eq_true, decide_eq_true_eq] at htok
  · cases htok
  · cases htok
  obtain ⟨hg2, hg1⟩ := htok
  have hgg : g'.2 = g.2 := Prod.ext (Option.some.inj hg1).symm (by rw [hg2, hg])
  have had : bobAD bv = aliceAD av := by
    by_contra hne
    exact hn ⟨uk', av, enc', g, by rw [hc, hst], hg, ts, hts, tk', s', hh, bv, g', hsb, hgg, hne⟩
  simp only [mkP, Bool.or_eq_true, decide_eq_true_eq]
  left; right
  refine ⟨ts, hts, hrev, (tgP_iff _ _).2 ?_⟩
  rw [hc, hst, hsb]
  exact ⟨hgg.symm, had.symm⟩

variable (msg : Msg) in
open Classical in
/-- **The score of the token game is the score of the world with ideal keys.** -/
theorem score_eq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← ($ᵗ Bool); let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b
       let c ← ($ᵗ Bool)}[(if mkP o ae prm hasOPK kind enc uk tk ρ₀ y then c else (y.2.1 == b)) =
          true ∧ TFired y.1.2.1.2] =
      Pr{let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
           (A.challenge uk none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t))) kind tk r c =
          true] := by
  let F : (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) →
      Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) A.State → ProbComp Prop := fun H r =>
    (fun c => TFired r.sPo.2 ∧ F6 (tgP (prm := prm) H) kind tk r c = true) <$> ($ᵗ Bool)
  have hF : ∀ (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
      (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × PQState t) A.State),
      prEvent (F H₂ (Run2.map (Prod.map (envMap (H₂ := H₂) id id) id) r)) = prEvent (F H₁ r) := by
    intro H₁ H₂ r
    simp only [F]
    congr 2
    funext c
    rw [F6_keeps keeps_id (tgP (prm := prm) H₁) (tgP (prm := prm) H₂) (fun _ _ => Iff.rfl)
        kind tk tk
      rfl rfl id r c]
    rfl
  have hR : Pr{let c ← ($ᵗ Bool)
               let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
                 (A.challenge uk none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t))) kind tk r c =
          true] = prEvent (runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
        (A.challenge uk none) A.post >>= F (HK o ae prm hasOPK kind enc uk tk (keysDist t))) := by
    simp only [F, map_eq_bind_pure_comp, Function.comp_def]
    rw [prEvent_bind_bind_swap]
  rw [hR, defer_root o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (A.challenge uk none) A.post F hF]
  have hL := DH.Terminal.world_run2' (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A)
    (fun b y => (fun c => (if mkP o ae prm hasOPK kind enc uk tk ρ₀ y then c else (y.2.1 == b)) =
      true ∧ TFired y.1.2.1.2) <$> ($ᵗ Bool))
  have hL' : Pr{let b ← ($ᵗ Bool); let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b
                let c ← ($ᵗ Bool)}[(if mkP o ae prm hasOPK kind enc uk tk ρ₀ y then c else
                    (y.2.1 == b)) =
          true ∧ TFired y.1.2.1.2] = prEvent (($ᵗ Bool) >>= fun b =>
        (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b >>= fun y =>
          (fun c => (if mkP o ae prm hasOPK kind enc uk tk ρ₀ y then c else (y.2.1 == b)) =
            true ∧ TFired y.1.2.1.2) <$> ($ᵗ Bool)) := rfl
  rw [hL', hL]
  refine Experiments.pe_congr _ _ _ fun ρ => ?_
  rw [← tok_run2' o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk hlr hlr1 ρ
    (A.challenge uk none) A.post (F (HR o ae prm hasOPK kind enc uk tk ρ))]
  refine prEvent_bind_congr_of_support _ _ _ fun w hw => ?_
  have hd : w.sPo.1.2.dhA = w.sCh.1.2.dhA :=
    (DH.Terminal.run2_mem3 _ _ _ _ _ _ (fun _ => True)
      (fun s s' => s'.1.2.dhA = s.1.2.dhA) trivial (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
      (fun s _ oa z hz => tok_post o ae prm hasOPK kind enc uk tk ρ₀ ρ oa
        ((Flatten.doneE s.1.1, s.1.2), s.2) rfl z hz) w hw).2.2
  simp only [F]
  congr 2
  funext c
  exact propext (score_tok o ae prm hasOPK kind enc uk tk ρ₀ ρ w hd c).symm

variable (msg : Msg) in
/-- **The weight of the token game is the mass of a successful target attempt.** -/
theorem weight_eq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (b : Bool) :
    Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b}[TFired y.1.2.1.2] =
      Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
            (A.challenge uk none) A.post}[TFired r.sPo.2] := by
  have hwp := SymbolicRoot.SymGame.world_prefix (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A) b
    (fun z => TFired z.2.1.2)
  try simp only at hwp
  rw [hwp]
  let F : (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) →
      Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) A.State → ProbComp Prop := fun _ r =>
    pure (TFired r.sPo.2)
  have hR : Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
                   (A.challenge uk none) A.post}[TFired r.sPo.2] =
      prEvent (runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
        (A.challenge uk none) A.post >>= F (HK o ae prm hasOPK kind enc uk tk (keysDist t))) := by
    simp only [F, map_eq_bind_pure_comp, Function.comp_def]
  rw [hR, defer_root o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (A.challenge uk none) A.post F (fun _ _ _ => rfl)]
  simp only [map_bind]
  refine Experiments.pe_congr _ _ _ fun ρ => ?_
  rw [← tok_run2' o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk hlr hlr1 ρ
    (A.challenge uk none) A.post (F (HR o ae prm hasOPK kind enc uk tk ρ))]
  have hch := run2_ch (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
    ((initE uk, PQState.init t), false) (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2))
    (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ)
    (A.challenge uk none) A.post (fun z => TFired z.2.1.2)
  have e1 : prEvent (run2 (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
      ((initE uk, PQState.init t), false) (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2))
      (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ)
      (A.challenge uk none) A.post >>= fun w => F (HR o ae prm hasOPK kind enc uk tk ρ)
        (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1) w)) =
      Pr{let r ← run2 (implTG (HR o ae prm hasOPK kind enc uk tk ρ₀) (prm := prm) tk ρ)
            ((initE uk, PQState.init t), false) (fun s => ((Flatten.doneE s.1.1, s.1.2), s.2))
            (fun s => (kindP (s.1.1.challenge.state : AliceState t Msg (Tag t))).key ρ)
            (A.challenge uk none) A.post}[TFired (r.st, r.sCh).2.1.2] := by
    simp only [F, map_eq_bind_pure_comp, Function.comp_def]
    refine prEvent_bind_congr_of_support _ _ _ fun w hw => ?_
    have hd : w.sPo.1.2.dhA = w.sCh.1.2.dhA :=
      (DH.Terminal.run2_mem3 _ _ _ _ _ _ (fun _ => True)
        (fun s s' => s'.1.2.dhA = s.1.2.dhA) trivial (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
        (fun s _ oa z hz => tok_post o ae prm hasOPK kind enc uk tk ρ₀ ρ oa
          ((Flatten.doneE s.1.1, s.1.2), s.2) rfl z hz) w hw).2.2
    have : TFired (Run2.map (fun s => interpP (H₂ := HR o ae prm hasOPK kind enc uk tk ρ) ρ s.1)
        w).sPo.2 = TFired w.sCh.1.2 := by
      show ((w.sPo.1.2.dhA).isSome = true) = ((w.sCh.1.2.dhA).isSome = true)
      rw [hd]
    rw [this]
  rw [e1, hch]
  rfl

variable (msg : Msg) in
/-- **The charged mass of the token game is twice the charged mass of the world with ideal
keys.** -/
theorem nq_eq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world false}[NqP prm y.2.2.1.1] +
      Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world true}[NqP prm y.2.2.1.1] =
      2 * Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
              (A.challenge uk none) A.post}[NqP prm r.sPo.1] := by
  have hu := SymbolicRoot.prEvent_uniformBool_bind (fun b =>
    (fun y => NqP prm y.2.2.1.1) <$> (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b)
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hL : Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world false}[
        NqP prm y.2.2.1.1] +
      Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world true}[NqP prm y.2.2.1.1] =
      2 * prEvent (($ᵗ Bool) >>= fun b =>
        (fun y => NqP prm y.2.2.1.1) <$> (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg
            A).world b) := by
    rw [hu, ← mul_assoc, h2, one_mul]
  rw [hL]
  congr 1
  have hw := DH.Terminal.world_run2' (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A)
    (fun _ y => pure (NqP prm y.2.2.1.1))
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hw ⊢
  rw [hw]
  let F : (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) →
      Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) A.State → ProbComp Prop := fun _ r =>
    pure (NqP prm r.sPo.1)
  have hR : prEvent (runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
      (A.challenge uk none) A.post >>= fun r => pure (NqP prm r.sPo.1)) =
      prEvent (runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
        (A.challenge uk none) A.post >>= F (HK o ae prm hasOPK kind enc uk tk (keysDist t))) := rfl
  rw [hR, defer_root o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (A.challenge uk none) A.post F
    (fun H₁ H₂ r => by simp only [F, Run2.map, Prod.map]; rw [NqP_cast])]
  refine Experiments.pe_congr _ _ _ fun ρ => ?_
  rw [← tok_run2' o ae prm hasOPK kind enc uk tk ρ₀ valid shape good cipher h huk hlr hlr1 ρ
    (A.challenge uk none) A.post (F (HR o ae prm hasOPK kind enc uk tk ρ))]
  simp only [F, Run2.map, interpP]
  congr 2
  funext w
  rw [NqP_envIP]

end Score


section Ineq

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

/-- **The symbolic-root inequality of the world with ideal keys**, for fixed long-term inputs:
twice the score on a successful target attempt is within the charged mass of its mass. -/
theorem tok_ineq_pq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    2 * Pr{let c ← ($ᵗ Bool)
           let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
             (A.challenge uk none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t))) kind tk r c = true] ≤
      Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
          (A.challenge uk none) A.post}[TFired r.sPo.2] +
        Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
            (A.challenge uk none) A.post}[NqP prm r.sPo.1] ∧
    Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
        (A.challenge uk none) A.post}[TFired r.sPo.2] ≤
      2 * Pr{let c ← ($ᵗ Bool)
             let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
               (A.challenge uk none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t))) kind tk r c = true] +
        Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
            (A.challenge uk none) A.post}[NqP prm r.sPo.1] := by
  obtain ⟨ρ₀, -⟩ := support_nonempty ($ᵗ t.Key : ProbComp t.Key)
  have key := SymbolicRoot.SymGame.symroot_weighted_marginal
    (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A)
    (symGP_good o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good cipher h huk hlr hlr1 A)
    (fun s => TFired s.1.2) (mkP o ae prm hasOPK kind enc uk tk ρ₀) (fun y => NqP prm y.2.2.1.1)
    (fun b => symGP_hmF o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good cipher h huk hlr
      hlr1 A b)
    (fun b => symGP_hmS o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good cipher h huk hlr
      hlr1 A b)
  have eS := score_eq o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good cipher h huk hlr hlr1 A
  have eW := weight_eq o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good cipher h huk hlr hlr1
    A false
  have eN := nq_eq o ae prm hasOPK kind enc uk tk ρ₀ msg valid shape good cipher h huk hlr hlr1 A
  have hNb : ∀ b, Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b}[
      TFired y.1.2.1.2 ∧ ((symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).kind y.1.2 = .sym ∧
        y.2.2.2 = true ∧ NqP prm y.2.2.1.1)] ≤
      Pr{let y ← (symGP o ae prm hasOPK kind enc uk tk ρ₀ msg A).world b}[NqP prm y.2.2.1.1] :=
    fun b => prEvent_mono _ _ _ fun y h => h.2.2.2
  have hN := add_le_add (hNb false) (hNb true)
  rw [eN] at hN
  obtain ⟨k1, k2⟩ := key
  rw [eS, eW] at k1 k2
  have k1' := k1.trans (add_le_add le_rfl hN)
  have k2' := k2.trans (add_le_add le_rfl hN)
  have h4 : ∀ x : ℝ≥0∞, 4 * x = 2 * (2 * x) := fun x => by ring
  rw [h4, ← mul_add] at k1'
  rw [h4, ← mul_add] at k2'
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hd : ∀ x y : ℝ≥0∞, 2 * x ≤ 2 * y → x ≤ y := fun x y hxy => by
    have : 2⁻¹ * (2 * x) ≤ 2⁻¹ * (2 * y) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel h2 h2', one_mul, one_mul] at this
  exact ⟨hd _ _ k1', hd _ _ k2'⟩

end Ineq

end

end PQ.Token

namespace PQ.Terminal

open EnvMap OpSteps Flatten Experiments DH.Coupling PQ.Hybrids PQ.Observe PQ.Slot PQ.Scores
  PQ.Forge PQ.Hit DH.Forge

noncomputable section

section Ghost6

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)

/-- Keys of Alice's target attempt with the chain key fixed to `k`. -/
def kdC (k : t.Key) : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let p ← $ᵗ t.Key
  pure ⟨r, k, 0, p⟩

/-- **The ghost world of the chain key**: the slot-free world `H` whose encryptions of Alice on
her target path append to the ghost log, and whose decryptions of Bob on the INT-CTXT path update
the ghost flag, as the INT-CTXT game does. -/
def HG6 (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) :
    Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp) where
  setup := liftS H.setup
  openT tk' := liftS (H.openT tk')
  bobKeys tk' s h w := liftS (H.bobKeys tk' s h w)
  bobDec g k ad c := do
    let x ← get
    if tOn x.1.dhA g then
      set (x.1, (x.2.1, x.2.2 || ((ae.decrypt k.chain ad c).isSome && decide ((ad, c) ∉ x.2.1))))
    else pure ()
    pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk' B := liftS (H.alice uk' B)
  aliceEnc g k ad m := do
    let x ← get
    let c ← liftM (ae.encrypt k.chain ad m)
    if g.2.2 then set (x.1, (x.2.1 ++ [(ad, c)], x.2.2)) else pure ()
    pure c
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- **Forgetting the ghost**, step by step. -/
theorem forget_ghost6 (kd : ProbComp (Keys t)) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))) ×
      (PQState t × GameL t C)) :
    Prod.map id (fun z => (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk kd) id id z.1,
        z.2.1)) <$>
        ((flatImpl (prm := prm) (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd)) tk) q).run x =
      ((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk kd) tk) q).run
        (envMap id id x.1, x.2.1) := by
  have hm : (mapB id id : BobState t Bool (Tag t) → BobState t Bool (Tag t)) = id :=
    funext mapB_id
  have hma : (mapA id : AliceState t Msg (Tag t) → AliceState t Msg (Tag t)) = id :=
    funext mapA_id
  refine DH.Coupling.flat_map_step (fA := id) (fB := id) Prod.fst tk x.1 x.2 ?_ ?_ ?_
    (fun _ => rfl) q
  · intro w _
    have := alice_step_map (prm := prm) (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))
      (HK o ae prm hasOPK kind enc uk tk kd) id Prod.fst x.2
      (fun uk' B => by simpa [HG6] using liftS_run _ x.2)
      (fun g k ad m s => by
        simp only [HG6, pqCore, StateT.run_bind, StateT.run_get, pure_bind, Hybrids.liftM_run_st,
          bind_map_left, map_bind]
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun c => ?_
        split_ifs <;> simp)
      (fun g k ad c => by simp [HG6, pqCore])
      x.1.challenge.state w
    rw [hma] at this
    simpa using this
  · intro sid ts w _ _
    have := bob_step_map (prm := prm) (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))
      (HK o ae prm hasOPK kind enc uk tk kd) id id Prod.fst x.2
      (fun tk' sess h wi => by simpa [HG6] using liftS_run _ x.2)
      (fun g k ad c s => by
        simp only [HG6, pqCore, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> simp)
      (fun g k ad m s => by simp [HG6, Hybrids.liftM_run_st, pqCore])
      ts.state w
    rw [hm] at this
    simpa using this
  · have := init_map (prm := prm) (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))
      (HK o ae prm hasOPK kind enc uk tk kd) id id Prod.fst tk x.2
      (by simpa [HG6] using liftS_run _ x.2)
    rw [hm] at this
    simpa using this

end Ghost6


section GhostMem6

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (kd : ProbComp (Keys t))

/-- The ghost of the chain key after a step of Bob on the message `w` with the result `r`. -/
def gB6 (d : Option (GIn t)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (BobState t Bool (Tag t)) (UMsg t C)) (G : GameL t C) :
    GameL t C :=
  match w, r with
  | .initial _ c, .acceptAndSend (.done _ _ _ bv g) _ _ =>
      if tOn d g then
        (G.1, G.2 || ((ae.decrypt bv.keys.chain (bobAD bv) c).isSome &&
          decide ((bobAD bv, c) ∉ G.1)))
      else G
  | _, _ => G

/-- The ghost of the chain key after a step of Alice from `st` with the result `r`. -/
def gA6 (st : AliceState t Msg (Tag t))
    (r : AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C)) (G : GameL t C) :
    GameL t C :=
  match st, r with
  | .start _, .acceptAndSend (.sent _ av _ g) (.initial _ c) _ =>
      if g.2.2 then (G.1 ++ [(aliceAD av, c)], G.2) else G
  | _, _ => G

theorem gB6_fst (d : Option (GIn t)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (BobState t Bool (Tag t)) (UMsg t C)) (G : GameL t C) :
    (gB6 ae d w r G).1 = G.1 := by
  unfold gB6
  split
  · split_ifs <;> rfl
  · rfl

theorem gB6_mono (d : Option (GIn t)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (BobState t Bool (Tag t)) (UMsg t C)) (G : GameL t C)
    (h : G.2 = true) : (gB6 ae d w r G).2 = true := by
  unfold gB6
  split
  · split_ifs
    · simp [h]
    · exact h
  · exact h

theorem hg6_bob_mem (st : BobState t Bool (Tag t)) (w : UMsg t C) (y : PQState t × GameL t C) (z)
    (hz : z ∈ support (((recipient prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))).step st
      w).run y)) :
    (z.1, z.2.1) ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).step st
      w).run y.1) ∧ z.2.2 = gB6 ae y.1.dhA w z.1 y.2 := by
  rcases st with _ | ⟨tk₀, sess₀, hh₀⟩ | ⟨tk₀, sess₀, hh₀, bv₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (simp only [recipient, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
     subst hz; exact ⟨rfl, rfl⟩)
  simp only [recipient, StateT.run_bind] at hz ⊢
  obtain ⟨a, ha, hz⟩ := support_bind_exists hz
  simp only [HG6, liftS, StateT.run_mk, support_map, Set.mem_image] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  have hfr := bobKeys_frame o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
    uk tk tk₀ sess₀ hh₀ wi y.1 a' ha'
  rcases ha1 : a'.1 with _ | ⟨bv', g'⟩
  · simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, rfl⟩
    simp [ha1]
  simp only [ha1, HG6, StateT.run_bind, StateT.run_get, pure_bind] at hz
  have hd0 : a'.2.dhA = y.1.dhA := hfr.2.1
  rw [hd0] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m'
  · have hz' : z = (.reject, a'.2, y.2) := by
      simp only [hd, Option.isSome_none, Bool.false_and, Bool.or_false] at hz
      have hy2 : ((y.2.1, y.2.2) : GameL t C) = y.2 := rfl
      split_ifs at hz <;>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, hy2,
          Set.mem_singleton_iff] at hz <;> exact hz
    subst hz'
    refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, rfl⟩
    simp [ha1, pqCore, hd]
    rfl
  · have hmem : ∀ c' ∈ support (ae.encrypt bv'.keys.pqr (bobAD bv') m'),
        ((.acceptAndSend (.done tk₀ sess₀ hh₀ bv' g') (.confirmation c') true, a'.2) :
          AKE.UAKE.Party.StepResult (BobState t Bool (Tag t)) (UMsg t C) × PQState t) ∈
        support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).step
          (.awaiting tk₀ sess₀ hh₀) (.initial wi c)).run y.1) := by
      intro c' hc'
      refine (mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩
      simp only [ha1, pqCore, StateT.run_bind, StateT.run_pure, pure_bind, hd,
        Hybrids.liftM_run_st, bind_map_left]
      refine (mem_support_bind_iff _ _ _).2 ⟨(c', a'.2), ?_, by simp; rfl⟩
      have := Hybrids.liftM_run_st (ae.encrypt bv'.keys.pqr (bobAD bv') m') a'.2
      change (c', a'.2) ∈ support ((liftM (ae.encrypt bv'.keys.pqr (bobAD bv') m') :
        StateT (PQState t) ProbComp C).run a'.2)
      rw [this, support_map]
      exact ⟨c', hc', rfl⟩
    split_ifs at hz with htn
    · simp only [hd, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        Hybrids.liftM_run_st, bind_map_left, bind_assoc] at hz
      obtain ⟨c', hc', hz⟩ := support_bind_exists hz
      have hz' : z = (.acceptAndSend (.done tk₀ sess₀ hh₀ bv' g') (.confirmation c') true, a'.2,
          (y.2.1, y.2.2 || ((some m').isSome && decide ((bobAD bv', c) ∉ y.2.1)))) := hz
      subst hz'
      exact ⟨hmem c' hc', by simp only [gB6, htn, ↓reduceIte, hd]⟩
    · simp only [hd, StateT.run_bind, StateT.run_pure, pure_bind, Hybrids.liftM_run_st,
        bind_map_left, bind_assoc] at hz
      obtain ⟨c', hc', hz⟩ := support_bind_exists hz
      have hz' : z = (.acceptAndSend (.done tk₀ sess₀ hh₀ bv' g') (.confirmation c') true, a'.2,
          y.2) := hz
      subst hz'
      exact ⟨hmem c' hc', by simp only [gB6, htn, Bool.false_eq_true, ↓reduceIte]⟩

theorem hg6_alice_mem (st : AliceState t Msg (Tag t)) (w : UMsg t C) (y : PQState t × GameL t C)
    (z) (hz : z ∈ support (((initiator prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))).step
      st w).run y)) :
    (z.1, z.2.1) ∈ support (((initiator prm (HK o ae prm hasOPK kind enc uk tk kd)).step st
      w).run y.1) ∧ z.2.2 = gA6 st z.1 y.2 := by
  rcases st with uk₀ | ⟨uk₀, av₀, e₀, g₀⟩ | ⟨uk₀, av₀, e₀, g₀⟩ <;>
    rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (simp only [initiator, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
     subst hz; exact ⟨rfl, rfl⟩)
  · simp only [initiator, StateT.run_bind] at hz ⊢
    obtain ⟨a, ha, hz⟩ := support_bind_exists hz
    simp only [HG6, liftS, StateT.run_mk, support_map, Set.mem_image] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rcases ha1 : a'.1 with _ | ⟨av', e', g'⟩
    · simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', by simp [ha1]⟩, rfl⟩
    have hmem : ∀ c' ∈ support (ae.encrypt av'.keys.chain (aliceAD av') uk₀.msg),
        ((.acceptAndSend (.sent uk₀ av' e' g') (.initial (wireOf prm B av') c') false, a'.2) :
          AKE.UAKE.Party.StepResult (AliceState t Msg (Tag t)) (UMsg t C) × PQState t) ∈
        support (((initiator prm (HK o ae prm hasOPK kind enc uk tk kd)).step (.start uk₀)
          (.bundle B)).run y.1) := by
      intro c' hc'
      simp only [initiator, StateT.run_bind]
      refine (mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩
      simp only [ha1, pqCore, StateT.run_bind, Hybrids.liftM_run_st, bind_map_left]
      exact (mem_support_bind_iff _ _ _).2 ⟨c', hc', by simp⟩
    simp only [ha1, HG6, StateT.run_bind, StateT.run_get, pure_bind, Hybrids.liftM_run_st,
      bind_map_left, bind_assoc] at hz
    obtain ⟨c', hc', hz⟩ := support_bind_exists hz
    by_cases hg : g'.2.2 = true
    · simp only [hg, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        at hz
      have hz' : z = (.acceptAndSend (.sent uk₀ av' e' g') (.initial (wireOf prm B av') c') false,
          a'.2, (y.2.1 ++ [(aliceAD av', c')], y.2.2)) := hz
      subst hz'
      exact ⟨hmem c' hc', by simp [gA6, hg]⟩
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind]
        at hz
      have hz' : z = (.acceptAndSend (.sent uk₀ av' e' g') (.initial (wireOf prm B av') c') false,
          a'.2, y.2) := hz
      subst hz'
      exact ⟨hmem c' hc', by simp [gA6, hg]⟩
  · simp only [initiator, HG6, pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz ⊢
    rcases hd : ae.decrypt av₀.keys.pqr (aliceAD av₀) c with _ | m' <;>
      simp only [hd, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢
    · subst hz; exact ⟨rfl, rfl⟩
    · subst hz; exact ⟨rfl, rfl⟩

theorem hg6_init_mem (y : PQState t × GameL t C) (z)
    (hz : z ∈ support (((recipient prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk kd))).init
      tk).run y)) :
    (z.1, z.2.1) ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).init
      tk).run y.1) ∧ z.2.2 = y.2 := by
  simp only [recipient] at hz ⊢
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz ⊢
  · simp only [StateT.run_pure, mem_support_pure_iff] at hz ⊢
    subst hz; exact ⟨rfl, rfl⟩
  rw [StateT.run_bind] at hz ⊢
  obtain ⟨a, ha, hz⟩ := support_bind_exists hz
  simp only [HG6, liftS, StateT.run_mk, support_map, Set.mem_image] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  refine ⟨(mem_support_bind_iff _ _ _).2 ⟨a', ha', ?_⟩, ?_⟩
  · rcases ha1 : a'.1 with _ | ⟨sess, hh⟩ <;>
      simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢ <;> rw [hz]
  · rcases ha1 : a'.1 with _ | ⟨sess, hh⟩ <;>
      simp only [ha1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;> rw [hz]

end GhostMem6

section AEMap6

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (dk : t.Key)

/-- Keys with the chain key replaced by `dk`. -/
def chainTo (ks : Keys t) : Keys t := { ks with chain := dk }

/-- The map of Alice's states to `aeRed₆`: on the target path her view carries `dk` as its
chain key, and the tag is the flag of the target path. -/
def aF6 : AliceState t Msg (Tag t) → AliceState t Msg Bool
  | .start uk => .start uk
  | .sent uk av enc g =>
      .sent uk (if g.2.2 then { av with keys := chainTo dk av.keys } else av) enc g.2.2
  | .done uk av enc g =>
      .done uk (if g.2.2 then { av with keys := chainTo dk av.keys } else av) enc g.2.2

/-- The view of a session of Bob in `aeRed₆`. -/
def bvF6 (d : Option (GIn t)) (g : Tag t) (bv : BView t) : BView t :=
  if tOn d g then { bv with keys := chainTo dk bv.keys } else bv

/-- The map of Bob's states to `aeRed₆` for Alice's Diffie-Hellman part `d`. -/
def bF6 (d : Option (GIn t)) : BobState t Bool (Tag t) → BobState t Unit Bool
  | .dead => .dead
  | .awaiting tk s _ => .awaiting tk s ()
  | .done tk s _ bv g => .done tk s () (bvF6 dk d g bv) (tOn d g)

/-- The reduction state of `aeRed₆` for a state of the slot-free world. -/
def redF6 (s : PQState t) : RedState t :=
  ⟨⟨s.log.alice, []⟩, 0, s.published.map Prod.snd, s.table.head?.map fun e => chainTo dk e.2, none,
    none, s.dhA, s.table.tail, [], [], false⟩

/-- The table of the slot-free world after Alice's target attempt: her keys with the game key
first, then keys at other inputs. -/
def PT6 (k : t.Key) (s : PQState t) : Prop :=
  (s.dhA = none → s.table = []) ∧
  ∀ dA, s.dhA = some dA → ∃ KA rest, s.table = (dA, KA) :: rest ∧ KA.chain = k ∧
    ∀ e ∈ rest, e.1 ≠ dA

theorem offPath_eq6 (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool) (s : PQState t) :
    ∃ s', (offPath o p ss? noRec).run s =
      pure ((bobCore { o with decaps := fun _ _ => ss? } p).toOption.map
        (fun r => ((⟨p, r.1⟩ : BView t), (r.2, (dhPart r.2, false)))), s') ∧
      redF6 dk s' = redF6 dk s := by
  unfold offPath
  rcases ss? with e | v
  · rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩
    · exact ⟨s, by simp [hb], rfl⟩
    · cases noRec
      · exact ⟨s, by simp [hb], rfl⟩
      · refine ⟨?w1, ?h1a, ?h1b⟩
        case h1a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
        case h1b => rfl
  · rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
    · refine ⟨?w2, ?h2a, ?h2b⟩
      case h2a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
      case h2b => rfl
    · cases noRec
      · refine ⟨?w3, ?h3a, ?h3b⟩
        case h3a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
        case h3b => rfl
      · refine ⟨?w4, ?h4a, ?h4b⟩
        case h4a => simp [hb, StateT.run_bind, StateT.run_modify] <;> rfl
        case h4b => rfl

theorem off_map6 (d : Option (GIn t)) (p : BParams t) (X : Ans t (Keys t × KM t)) :
    Option.map (fun x => (bvF6 dk d x.2 x.1, tOn d x.2))
        (X.toOption.map fun r => ((⟨p, r.1⟩ : BView t), (r.2, (dhPart r.2, false)))) =
      Option.map (fun x => (x.1, false)) (X.toOption.map fun r => ((⟨p, r.1⟩ : BView t), r.2)) := by
  rcases X with _ | ⟨ks, km⟩ <;> simp [bvF6, tOn]

theorem bobKeys_ae6 (k : t.Key) (s : PQState t) (hs : PT6 k s) (G : GameL t C) (tk' : BobLT t)
    (sess : BobSession t) (h : Bool) (w : Wire t) :
    (simulateQ (ctxJ ae k) (((aeHooks o ae prm msg hasOPK kind .pq true dk uk tk).bobKeys tk'
      sess () w).run (redF6 dk s))).run G =
      (fun z => ((z.1.map fun x => (bvF6 dk s.dhA x.2 x.1, tOn s.dhA x.2), redF6 dk z.2), G)) <$>
        ((HK o ae prm hasOPK kind enc uk tk (kdC k)).bobKeys tk' sess h w).run s := by
  have hlog : ∀ pk, (loggedOps o true (redF6 dk s).log pk).decaps =
      (loggedOps o true s.log pk).decaps := fun pk => by unfold loggedOps redF6; rfl
  simp only [aeHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind]
  rw [loggedBob_prefix]
  rcases hp : bobPrefix o prm tk' sess w with e | _ | p
  · simp [redF6]
  · simp [redF6]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases htg : tagOf s p with _ | rec
  · obtain ⟨s', hs', hr⟩ := offPath_eq6 o dk p ((loggedOps o true s.log sess.pq.1).decaps p.kyber.2
      p.ct) s.log.alice.isNone s
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs', map_pure, hr, hlog]
    have hd : (redF6 dk s).dhA = s.dhA := rfl
    have ha : (redF6 dk s).log.alice = s.log.alice := rfl
    rw [hd, ha]
    rcases hdA : s.dhA with _ | dA
    · simp only []
      rcases hX : (bobCore { o with decaps := fun _ _ =>
        (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct } p) with _ | ⟨ks, km⟩ <;>
        simp [hX, bvF6, tOn]
    rcases hal : s.log.alice with _ | rec'
    · simp only []
      rcases hX : (bobCore { o with decaps := fun _ _ =>
        (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct } p) with _ | ⟨ks, km⟩ <;>
        simp [hX, bvF6, tOn]
    by_cases hon : p.kyber.1 = rec'.pk ∧ p.ct = rec'.ct
    · exfalso
      simp [tagOf, hdA, hal, hon] at htg
    · simp only [hon, ↓reduceIte]
      rcases hX : (bobCore { o with decaps := fun _ _ =>
        (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct } p) with _ | ⟨ks, km⟩ <;>
        simp [hX, bvF6, tOn]
  · obtain ⟨hdA, hal, hpk, hct⟩ := tagOf_some htg
    obtain ⟨dA, hdA'⟩ := Option.isSome_iff_exists.1 hdA
    obtain ⟨KA, rest, htab, hKA, hrest⟩ := hs.2 dA hdA'
    have hd : (redF6 dk s).dhA = some dA := hdA'
    have ha : (redF6 dk s).log.alice = some rec := hal
    have hck : (redF6 dk s).chalKeys = some (chainTo dk KA) := by simp [redF6, htab]
    have htb : (redF6 dk s).table = rest := by simp [redF6, htab]
    rw [hd, ha]
    simp only [hpk, hct, and_self, ↓reduceIte, hck, htb, tagPath]
    rcases hb : bobDH o p with e | dB
    · simp [hdA']
    simp only [StateT.run_bind, StateT.run_modify, pure_bind, kdf, ↓reduceIte, StateT.run_get,
      htab]
    by_cases hdB : dB = dA
    · subst hdB
      simp [bvF6, tOn, hdA', redF6, htab]
    · have hl : List.lookup dB ((dA, KA) :: rest) = List.lookup dB rest := by
        have : (dB == dA) = false := by simpa using hdB
        simp [List.lookup, this]
      simp only [hdB, ↓reduceIte, hl]
      rcases hlr : List.lookup dB rest with _ | y
      · simp [bvF6, tOn, hdA', hdB, redF6, htab, Hybrids.liftM_run_st, liftM_ae_run,
          StateT.run_modify,
          StateT.run_bind, Ne.symm hdB]
      · simp [bvF6, tOn, hdA', hdB, redF6, htab, Ne.symm hdB]

/-- Alice's view in `aeRed₆`: on the target path it carries `dk` as its chain key. -/
def avF6 (g : Tag t) (av : AView t) : AView t :=
  if g.2.2 then { av with keys := chainTo dk av.keys } else av

theorem alice_ae6 (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (k : t.Key)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (s : PQState t) (hdA : s.dhA = none) (htab : s.table = [])
    (hpub : ∀ c pk, (c, pk) ∈ s.published → ∃ q ∈ support o.pqKeys, pk = q.1)
    (G : GameL t C) (uk' : AliceLT t Msg) (huk : valid uk'.ik) (B : Bundle t) :
    (simulateQ (ctxJ ae k) (((aeHooks o ae prm msg hasOPK kind .pq true dk uk tk).alice uk'
      B).run (redF6 dk s))).run G =ᵈ
      (fun z => ((z.1.map fun x => (avF6 dk x.2.2 x.1, x.2.1, x.2.2.2.2), redF6 dk z.2), G)) <$>
        ((HK o ae prm hasOPK kind enc uk tk (kdC k)).alice uk' B).run s := by
  simp only [aeHooks, pqCore, StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind]
  have hg : (aliceEligible o prm uk' B && (decide (B.kyber ∈ (redF6 dk s).published) ||
      kyberPublished .lastResort tk [] B.kyber)) =
      (aliceEligible o prm uk' B && targetOk tk s B) := by
    unfold targetOk redF6; rfl
  rw [hg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hgd : (aliceEligible o prm uk' B && targetOk tk s B) = true
  · rw [if_pos hgd, if_pos hgd]
    obtain ⟨hel, hto⟩ := Bool.and_eq_true_iff.1 hgd
    have hkq : ∃ q ∈ support o.pqKeys, B.kyber = q.1 := by
      simp only [targetOk, Bool.or_eq_true, decide_eq_true_eq] at hto
      rcases hto with hto | hto
      · obtain ⟨⟨c, pk⟩, hm, hpk⟩ := List.mem_map.1 hto
        obtain ⟨q, hq, hq1⟩ := hpub c pk hm
        exact ⟨q, hq, hpk.symm.trans hq1⟩
      · simp only [kyberPublished, Option.any_eq_true, decide_eq_true_eq] at hto
        obtain ⟨⟨pq, σ⟩, hlr', hpk⟩ := hto
        exact ⟨pq, hlr pq σ hlr', hpk.symm⟩
    obtain ⟨q, hq, hB⟩ := hkq
    simp only [tPath, StateT.run_bind, Hybrids.liftM_run_st, liftM_ae_run, bind_map_left,
      map_bind, simulateQ_bind]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    obtain ⟨a, ss, ct, rfl, -, hss, dA, hdh, -, hok, hder⟩ :=
      tpath_facts o prm valid shape good cipher h uk' huk B hel q hq hB z hz
    obtain ⟨ksr, hksr⟩ := hder ss hss
    have hT0 := hok ksr
    have htp := aliceTry_tp { o with derive := fun _ _ _ _ _ => .ok ksr } prm uk' B a ss ct
    obtain ⟨v, hv⟩ : ∃ v, aliceTry { o with derive := fun _ _ _ _ _ => .ok ksr } prm uk' B (.ok a)
        (.ok (ss, ct)) = .ok v := by
      rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok ksr } prm uk' B (.ok a)
        (.ok (ss, ct)) with e | v
      · rw [hx] at hT0; cases hT0
      · exact ⟨v, rfl⟩
    rw [hv] at htp
    have hc : aChecks o uk' B = true := by
      by_contra hc
      have : aChecks { o with derive := fun _ _ _ _ _ => .ok ksr } uk' B = false :=
        Bool.eq_false_iff.2 hc
      rw [this] at htp
      simp [Except.toOption] at htp
    have hc' : aChecks { o with derive := fun _ _ _ _ _ => .ok ksr } uk' B = true := hc
    rw [if_pos hc'] at htp
    obtain ⟨self, hacc⟩ : ∃ self, o.account uk'.ik.1 prm.a B.identity prm.b = .ok self := by
      rcases hx : o.account uk'.ik.1 prm.a B.identity prm.b with e | self
      · have hacc' : ({ o with derive := fun _ _ _ _ _ => .ok ksr } : Ops t).account uk'.ik.1 prm.a
            B.identity prm.b = .error e := hx
        rw [hacc'] at htp
        simp [Except.toOption] at htp
      · exact ⟨self, rfl⟩
    have hacpt : aliceAccept o prm uk' B (.ok a) (.ok (ss, ct)) =
        some (⟨pOf uk' B a self, ksr, ct⟩, ⟨B.kyber, ct, ss,
          aliceAD (⟨pOf uk' B a self, ksr, ct⟩ : AView t), mkKM dA ss⟩) := by
      rw [aliceAccept_tp]
      simp [hc, hacc, hdh, hksr, Except.toOption]
    have htry : ∀ y : Keys t, aliceTry { o with derive := fun _ _ _ _ _ => .ok y } prm uk' B (.ok a)
        (.ok (ss, ct)) = .ok ⟨pOf uk' B a self, y, ct⟩ := by
      intro y
      have h2 := aliceTry_tp { o with derive := fun _ _ _ _ _ => .ok y } prm uk' B a ss ct
      have h3 : aChecks { o with derive := fun _ _ _ _ _ => .ok y } uk' B = true := hc
      have h4 : ({ o with derive := fun _ _ _ _ _ => .ok y } : Ops t).account uk'.ik.1 prm.a
          B.identity prm.b = .ok self := hacc
      have h5 : aliceDH { o with derive := fun _ _ _ _ _ => .ok y } uk' B a = .ok dA := hdh
      rw [h3, h4, h5] at h2
      simp [Except.toOption] at h2
      rcases hx : aliceTry { o with derive := fun _ _ _ _ _ => .ok y } prm uk' B (.ok a)
        (.ok (ss, ct)) with _ | v <;> rw [hx] at h2 <;> simp_all
    refine evalDistEq_of_eq ?_
    simp only [hacpt, hdh, edOf, StateT.run_bind, StateT.run_modify, StateT.run_get, pure_bind,
      Hybrids.liftM_run_st, liftM_ae_run, simulateQ_bind, map_pure, bind_map_left, kdf, ↓reduceIte,
      htab, List.lookup_nil, map_bind, kdC, htry, simulateQ_pure, StateT.run_pure]
    simp only [bind_assoc, pure_bind, map_bind, map_pure]
    refine bind_congr fun r => bind_congr fun c => ?_
    simp [avF6, chainTo, redF6, aliceAD, StateT.run_modify, hdA, htab]
  · rw [if_neg hgd, if_neg hgd]
    refine evalDistEq_of_eq ?_
    simp only [fbPath, StateT.run_bind, Hybrids.liftM_run_st, liftM_ae_run, bind_map_left, map_bind,
      simulateQ_bind]
    refine bind_congr fun z => ?_
    rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp
    · simp [avF6, redF6, StateT.run_modify]

/-- A session of Bob on the INT-CTXT path receives Alice's keys, with the game key. -/
theorem bobKeys_tag_key6 (k : t.Key) (s : PQState t) (hs : PT6 k s) (tk' : BobLT t)
    (sess : BobSession t) (h : Bool) (w : Wire t) (z)
    (hz : z ∈ support (((HK o ae prm hasOPK kind enc uk tk (kdC k)).bobKeys tk' sess h w).run s))
    (bv : BView t) (g : Tag t) (hzg : z.1 = some (bv, g)) (hg : tOn s.dhA g = true) :
    bv.keys.chain = k := by
  simp only [tOn, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hg2, hd⟩ := hg
  obtain ⟨KA, rest, htab, hKA, -⟩ := hs.2 g.2.1 hd
  simp only [pqCore] at hz
  rcases hp : bobPrefix o prm tk' sess w with _ | _ | p <;> simp only [hp] at hz
  · simp at hz; rw [hz] at hzg; cases hzg
  · simp at hz; rw [hz] at hzg; cases hzg
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hz
  · obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := offPath_mem o p _ _ s z hz
    obtain ⟨-, -, -, -, -, hg', -⟩ := h9 bv g hzg
    rw [hg'] at hg2; cases hg2
  · unfold tagPath at hz
    rcases hb : bobDH o p with _ | dB <;> simp only [hb] at hz
    · simp at hz; rw [hz] at hzg; cases hzg
    simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz
    · simp at hz; rw [hz] at hzg; cases hzg
    rw [StateT.run_pure, mem_support_pure_iff] at hz
    rw [hz] at hzg
    simp only [Option.some.injEq, Prod.mk.injEq] at hzg
    obtain ⟨rfl, rfl⟩ := hzg
    simp only at hd
    have hl : List.lookup dB ({ s with queried := s.queried ++ [dB] } : PQState t).table =
        some KA := by
      show s.table.lookup dB = some KA
      rw [htab]; simp [List.lookup]
    unfold kdf at hy
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hl, StateT.run_pure,
      mem_support_pure_iff] at hy
    rw [hy] at hy1
    cases hy1
    exact hKA

/-- The state of `aeRed₆` under the INT-CTXT game for a state of the ghost world. -/
def ρF6 (y : PQState t × GameL t C) : RedState t × GameL t C := (redF6 dk y.1, y.2)

/-- The opening of a session in the ghost world, mapped to `aeRed₆`. -/
theorem init_g6 (k : t.Key) (d : Option (GIn t)) (y : PQState t × GameL t C) :
    (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .pq true dk uk
      tk)).init tk).run (ρF6 dk y).1)).run (ρF6 dk y).2 =ᵈ
      (fun z => ((mapI (bF6 dk d) z.1, (ρF6 dk z.2).1), (ρF6 dk z.2).2)) <$>
        ((recipient prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk (kdC k)))).init tk).run y := by
  refine evalDistEq_of_eq ?_
  simp only [recipient]
  rcases tk.spkSig with e | σ
  · simp [mapI, bF6, ρF6]
  · have ho : openAt o hasOPK kind none none y.1.opens tk =
        (·, none) <$> openDraw o hasOPK kind tk := by
      unfold openAt; cases kind <;> simp
    simp only [aeHooks, HG6, liftS, pqCore, StateT.run_bind, StateT.run_get, pure_bind,
      simulateQ_bind, liftM_ae_run, Hybrids.liftM_run_st, StateT.run_mk, bind_map_left,
          map_bind, ho]
    simp only [bind_assoc, map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | sess <;> simp [mapI, bF6, ρF6, redF6, afterOpenP, StateT.run_modify]


theorem kdC_chain (k : t.Key) (ks : Keys t) (hks : ks ∈ support (kdC k)) : ks.chain = k := by
  simp only [kdC, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hks
  obtain ⟨r, -, p, -, rfl⟩ := hks
  rfl

theorem alice_chain6 (k : t.Key) (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t)
    (htab : s.table = []) (z)
    (hz : z ∈ support (((HK o ae prm hasOPK kind enc uk tk (kdC k)).alice uk' B).run s))
    (av : AView t) (e : Ans t (t.Bytes × t.CT)) (g : Tag t) (hzg : z.1 = some (av, e, g))
    (hg : g.2.2 = true) : av.keys.chain = k := by
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hgd : guardT o prm kind none false tk uk' B s = true
  · rw [if_pos hgd] at hz
    obtain ⟨dA, ks, hks, -, hav, -, -⟩ := tPath_kd o prm (edOf enc .keysIdeal) s.tgt (kdC k) uk' B
      s htab z hz av e g hzg
    rw [hav]
    exact kdC_chain k ks hks
  · rw [if_neg hgd] at hz
    rcases fbPath_mem o prm uk' B s z hz with ⟨h1, -⟩ | ⟨key, enc', av', rec, -, -, rfl⟩
    · rw [h1] at hzg; cases hzg
    · simp only [Option.some.injEq, Prod.mk.injEq] at hzg
      obtain ⟨-, -, rfl⟩ := hzg
      simp at hg

/-- A step of a session of Bob in the ghost world, mapped to `aeRed₆`. -/
theorem bob_g6 (k : t.Key) (y : PQState t × GameL t C) (hs : PT6 k y.1)
    (st : BobState t Bool (Tag t)) (w : UMsg t C) :
    (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .pq true dk uk
      tk)).step (bF6 dk y.1.dhA st) w).run (ρF6 dk y).1)).run (ρF6 dk y).2 =ᵈ
      (fun z => ((mapR (bF6 dk y.1.dhA) z.1, (ρF6 dk z.2).1), (ρF6 dk z.2).2)) <$>
        ((recipient prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk (kdC k)))).step st w).run y := by
  rcases st with _ | ⟨tk', sess, hh⟩ | ⟨tk', sess, hh, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, bF6, mapR, ρF6] <;> exact EvalDistEq.rfl)
  simp only [recipient, bF6, StateT.run_bind, simulateQ_bind]
  have hK := bobKeys_ae6 o ae prm msg hasOPK kind enc uk tk dk k y.1 hs y.2 tk' sess hh wi
  simp only [ρF6] at hK ⊢
  rw [hK]
  simp only [HG6, liftS, StateT.run_mk, bind_map_left, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rcases hz1 : z.1 with _ | ⟨bv, g⟩
  · simp [hz1, mapR] <;> exact EvalDistEq.rfl
  have hfr := (bobKeys_frame o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none
    uk tk tk' sess hh wi y.1 z hz).2.1
  have hkey := bobKeys_tag_key6 o ae prm hasOPK kind enc uk tk k y.1 hs tk' sess hh wi z hz bv g hz1
  have had : bobAD (bvF6 dk y.1.dhA g bv) = bobAD bv := by
    unfold bvF6; split_ifs <;> rfl
  have hpq : (bvF6 dk y.1.dhA g bv).keys.pqr = bv.keys.pqr := by
    unfold bvF6; split_ifs <;> rfl
  refine evalDistEq_of_eq ?_
  by_cases ht : tOn y.1.dhA g = true
  · simp only [Option.map_some, aeHooks, ht, Bool.true_and, ↓reduceIte, had, hpq,
      StateT.run_bind, simulateQ_bind, StateT.run_get, pure_bind, hfr]
    rw [aeDecQ_run, hkey ht]
    rcases hdec : ae.decrypt k (bobAD bv) c with _ | m
    · simp [hdec, mapR, StateT.run_set]
    · simp only [hdec, pure_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, simulateQ_bind]
      rw [liftM_ae_run]
      simp [mapR, bF6, bvF6, ht, Hybrids.liftM_run_st, StateT.run_bind, StateT.run_set]
  · have hb : bvF6 dk y.1.dhA g bv = bv := by unfold bvF6; simp [ht]
    simp only [Option.map_some, aeHooks, ht, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb,
      StateT.run_bind, simulateQ_bind, StateT.run_get, pure_bind, StateT.run_pure,
      simulateQ_pure, hfr]
    rcases hdec : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
    · simp [hdec, mapR]
    · simp only [hdec, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, simulateQ_bind, StateT.run_pure, simulateQ_pure, pure_bind]
      rw [liftM_ae_run]
      simp [mapR, bF6, bvF6, ht, Hybrids.liftM_run_st, StateT.run_bind]

/-- A step of Alice in the ghost world, mapped to `aeRed₆`. -/
theorem alice_g6 (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (k : t.Key)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (y : PQState t × GameL t C)
    (hpub : ∀ c pk, (c, pk) ∈ y.1.published → ∃ q ∈ support o.pqKeys, pk = q.1)
    (st : AliceState t Msg (Tag t))
    (hS : ∀ uk', st = .start uk' → valid uk'.ik ∧ y.1.dhA = none ∧ y.1.table = [])
    (hK : ∀ uk' av enc g, st = .sent uk' av enc g → g.2.2 = true → av.keys.chain = k)
    (w : UMsg t C) :
    (simulateQ (ctxJ ae k) (((initiator prm (aeHooks o ae prm msg hasOPK kind .pq true dk uk
      tk)).step (aF6 dk st) w).run (ρF6 dk y).1)).run (ρF6 dk y).2 =ᵈ
      (fun z => ((mapR (aF6 dk) z.1, (ρF6 dk z.2).1), (ρF6 dk z.2).2)) <$>
        ((initiator prm (HG6 ae (HK o ae prm hasOPK kind enc uk tk (kdC k)))).step st w).run y := by
  rcases st with uk' | ⟨uk', av, enc', g⟩ | ⟨uk', av, enc', g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, aF6, mapR, ρF6] <;> exact EvalDistEq.rfl)
  · obtain ⟨huk, hdA, htab⟩ := hS uk' rfl
    simp only [initiator, aF6, StateT.run_bind, simulateQ_bind, ρF6]
    have hA := alice_ae6 o ae prm msg hasOPK kind enc uk tk dk valid shape good cipher h k hlr y.1
      hdA htab hpub y.2 uk' huk B
    refine EvalDistEq.trans (EvalDistEq.bind hA fun _ => EvalDistEq.rfl) ?_
    simp only [HG6, liftS, StateT.run_mk, bind_map_left, map_bind]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    refine evalDistEq_of_eq ?_
    rcases hz1 : z.1 with _ | ⟨av, enc'', g⟩
    · simp [mapR]
    · have had : aliceAD (avF6 dk g av) = aliceAD av := by unfold avF6; split_ifs <;> rfl
      have hw : wireOf prm B (avF6 dk g av) = wireOf prm B av := by unfold avF6; split_ifs <;> rfl
      by_cases hg : g.2.2 = true
      · have hk : av.keys.chain = k :=
          alice_chain6 o ae prm hasOPK kind enc uk tk k uk' B y.1 htab z hz av enc'' g hz1 hg
        simp only [Option.map_some, aeHooks, had, hw, hg, Bool.true_and, ↓reduceIte,
          StateT.run_bind, simulateQ_bind, StateT.run_get, pure_bind]
        rw [aeEncQ_run]
        simp [Hybrids.liftM_run_st, mapR, aF6, avF6, hg, hk, StateT.run_set, StateT.run_bind]
      · have hav : avF6 dk g av = av := by unfold avF6; simp [hg]
        simp only [Option.map_some, aeHooks, had, hw, hg, hav, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, StateT.run_bind, simulateQ_bind, StateT.run_get, pure_bind]
        rw [liftM_ae_run]
        simp [Hybrids.liftM_run_st, mapR, aF6, avF6, hg, StateT.run_bind]
  · refine evalDistEq_of_eq ?_
    have hpq : ∀ b : Bool, (if b = true then
        ({ av with keys := chainTo dk av.keys } : AView t) else av).keys.pqr = av.keys.pqr :=
      fun b => by split_ifs <;> rfl
    have had : ∀ b : Bool, aliceAD (if b = true then
        ({ av with keys := chainTo dk av.keys } : AView t) else av) = aliceAD av :=
      fun b => by split_ifs <;> rfl
    simp only [initiator, aF6, HG6, aeHooks, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, StateT.run_bind, simulateQ_bind, StateT.run_pure, simulateQ_pure, pure_bind,
      ρF6, hpq, had]
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp [hd, mapR]
    · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aF6]

end AEMap6

section ProjF6

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (uk : AliceLT t Msg) (tk : BobLT t)
  (dk k : t.Key)

/-- The ghost world of the fixed-key world `HK (kdC k)`. -/
abbrev HGk6 := HG6 ae (HK o ae prm hasOPK kind enc uk tk (kdC k))

/-- The invariant of the ghost world, read through the world without the ghost. -/
def JI6 (x : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) ×
    (PQState t × GameL t C)) : Prop :=
  HInv o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk false
    (kd := kdC k) (envMap id id x.1, x.2.1) ∧
  KI o ae prm hasOPK kind enc uk tk (fun ks => ks.chain = k) (kdC k) (envMap id id x.1, x.2.1)

theorem ji6_step (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) ×
      (PQState t × GameL t C))
    (hx : JI6 o ae prm hasOPK kind enc uk tk k x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HGk6 o ae prm hasOPK kind enc uk tk k) tk) q).run
      x)) : JI6 o ae prm hasOPK kind enc uk tk k z.2 := by
  have hF := forget_ghost6 o ae prm hasOPK kind enc uk tk (kdC k) q x
  have hz' : (z.1, (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id z.2.1,
      z.2.2.1)) ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdC k))
      tk) q).run (envMap id id x.1, x.2.1)) := by
    rw [← hF, support_map]
    exact ⟨z, hz, rfl⟩
  have hed : ∀ ss, good ss → ∀ e ∈ support (edOf enc .keysIdeal none ss), good e := by
    intro ss hss e he
    simp only [edOf, support_pure, Set.mem_singleton_iff] at he
    rw [he]; exact hss
  exact ⟨hinv_step (kd := kdC k) (o := o) (ae := ae) (prm := prm) (hasOPK := hasOPK)
    (kind := kind) (keysMode := true) (ed := edOf enc .keysIdeal) (gs := none) (gi := false)
    (rawTrue := false) (pin := none) (uk := uk) (tk := tk) (gr := false) valid shape good cipher
    h huk hlr hlr1 (fun h' => by cases h') (fun p' hp' => by cases hp') hed q _ hx.1 _ hz',
    kinv_step o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr
      (fun ks => ks.chain = k) (kdC k) (kdC_chain k) q _ hx _ hz'⟩

theorem bF6_eq (d₁ d₂ : Option (GIn t)) (st : BobState t Bool (Tag t))
    (hno : ∀ tk' s h bv g, st = .done tk' s h bv g → g.2.2 = false) :
    bF6 dk d₁ st = bF6 dk d₂ st := by
  rcases st with _ | ⟨tk', s, h⟩ | ⟨tk', s, h, bv, g⟩
  · rfl
  · rfl
  · have hg := hno tk' s h bv g rfl
    simp only [bF6, bvF6, tOn, hg, Bool.false_and]

theorem bobOut_bF6 (d : Option (GIn t)) (st : BobState t Bool (Tag t)) :
    bobOut (bF6 dk d st) = bobOut st := by
  rcases st with _ | ⟨tk', s, h⟩ | ⟨tk', s, h, bv, g⟩
  · rfl
  · rfl
  · simp only [bF6, bobOut, bvF6]
    split_ifs <;> rfl

theorem envMap_bF6 {H₁ : Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp)}
    {H₂ : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (d₁ d₂ : Option (GIn t)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (h : ∀ ts ∈ e.tSessions, bF6 dk d₁ ts.state = bF6 dk d₂ ts.state) :
    envMap (H₂ := H₂) (aF6 dk) (bF6 dk d₁) e = envMap (H₂ := H₂) (aF6 dk) (bF6 dk d₂) e := by
  simp only [envMap]
  congr 1
  refine List.map_congr_left fun ts hts => ?_
  simp only [tsMap, h ts hts]

/-- The state of `aeRed₆` under the INT-CTXT game for a state of the ghost world. -/
def πF6 (x : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) ×
    (PQState t × GameL t C)) :
    (AKE.UAKE.Env (uakeSim prm (aeHooks o ae prm msg hasOPK kind .pq true dk uk tk)) ×
      RedState t) × GameL t C :=
  ((envMap (aF6 dk) (bF6 dk x.2.1.dhA) x.1, (ρF6 dk x.2).1), (ρF6 dk x.2).2)

/-- **The ghost world projects to `aeRed₆`** step by step. -/
theorem ja6_stepF (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) ×
      (PQState t × GameL t C))
    (hx : JI6 o ae prm hasOPK kind enc uk tk k x) :
    Prod.map id (πF6 o ae prm msg hasOPK kind enc uk tk dk k) <$>
        ((flatImpl (prm := prm) (HGk6 o ae prm hasOPK kind enc uk tk k) tk) q).run x =ᵈ
      ((compI (prm := prm) (AEAD.ctxtDecImpl ae k) (aeHooks o ae prm msg hasOPK kind .pq true dk
        uk tk) tk) q).run (πF6 o ae prm msg hasOPK kind enc uk tk dk k x) := by
  have hC := comp_map_step (prm := prm) (AEAD.ctxtDecImpl ae k)
    (HGk6 o ae prm hasOPK kind enc uk tk k) (aeHooks o ae prm msg hasOPK kind .pq true dk uk tk)
    (aF6 dk) (bF6 dk x.2.1.dhA) (ρF6 dk) tk tk x.1 x.2 ?_ ?_ ?_ (bobOut_bF6 dk _) q
  · refine EvalDistEq.trans ?_ hC
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    have hF := forget_ghost6 o ae prm hasOPK kind enc uk tk (kdC k) q x
    have hz' : (z.1, (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id z.2.1,
        z.2.2.1)) ∈ support (((flatImpl (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdC k))
        tk) q).run (envMap id id x.1, x.2.1)) := by
      rw [← hF, support_map]
      exact ⟨z, hz, rfl⟩
    have hor := dhA_or_sess o ae prm hasOPK kind enc uk tk (kdC k) q _ hx.1 _ hz'
    have heq : envMap (H₂ := aeHooks o ae prm msg hasOPK kind .pq true dk uk tk) (aF6 dk)
        (bF6 dk z.2.2.1.dhA) z.2.1 = envMap (aF6 dk) (bF6 dk x.2.1.dhA) z.2.1 := by
      rcases hor with h1 | ⟨h0, h2⟩
      · simp only at h1; rw [h1]
      · refine envMap_bF6 prm dk _ _ _ fun ts hts => ?_
        have hm : tsMap id ts ∈ (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id
            x.1).tSessions := by
          have h2' : (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id
              z.2.1).tSessions = (envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id
              x.1).tSessions := h2
          rw [← h2']
          simp only [envMap, List.mem_map]
          exact ⟨ts, hts, rfl⟩
        refine bF6_eq dk _ _ _ fun tk' s' h' bv g hd => ?_
        by_contra hg
        have hb := hx.2.bob _ hm tk' s' h' bv g (by simp only [tsMap, id]; exact hd)
          (by simpa using hg)
        simp only at h0
        rw [h0] at hb
        cases hb
    show pure (Prod.map id (πF6 o ae prm msg hasOPK kind enc uk tk dk k) z) =ᵈ pure _
    simp only [Prod.map, πF6, heq, id]
    exact EvalDistEq.rfl
  · intro w _
    refine alice_g6 o ae prm msg hasOPK kind enc uk tk dk valid shape good cipher h k hlr x.2
      (fun c pk hm => (hx.1.pub c pk hm).2.1) _ (fun uk' hs' => ?_)
      (fun uk' av enc' g hs' hg => ?_) w
    · have hs'' : ((envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id
          x.1).challenge.state : AliceState t Msg (Tag t)) = .start uk' := by
        rw [envMap_challenge_state]; exact hs'
      obtain ⟨rfl, -, hd, -⟩ := hx.1.start uk' hs''
      exact ⟨huk, hd, hx.2.tab.1 hd⟩
    · have hs'' : ((envMap (H₂ := HK o ae prm hasOPK kind enc uk tk (kdC k)) id id
          x.1).challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc' g := by
        rw [envMap_challenge_state]; exact hs'
      exact (hx.2.alice uk' av enc' g (Or.inl hs'') hg).1
  · intro sid ts w _ _
    exact bob_g6 o ae prm msg hasOPK kind enc uk tk dk k x.2 hx.2.tab ts.state w
  · exact init_g6 o ae prm msg hasOPK kind enc uk tk dk k x.2.1.dhA x.2


theorem bob_done_dec (kd : ProbComp (Keys t)) (tk₀ : BobLT t) (sess₀ : BobSession t) (hh₀ : Bool)
    (wi : Wire t) (c : C) (s : PQState t) (z)
    (hz : z ∈ support (((recipient prm (HK o ae prm hasOPK kind enc uk tk kd)).step
      (.awaiting tk₀ sess₀ hh₀) (.initial wi c)).run s))
    (tk' : BobLT t) (s' : BobSession t) (hh : Bool) (bv : BView t) (g : Tag t) (w' : UMsg t C)
    (b : Bool) (hzr : z.1 = .acceptAndSend (.done tk' s' hh bv g) w' b) :
    (ae.decrypt bv.keys.chain (bobAD bv) c).isSome = true := by
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, -, hz⟩ := support_bind_exists hz
  rcases hy1 : y.1 with _ | ⟨bv', g'⟩ <;> simp only [hy1] at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hzr; cases hzr
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m <;> simp only [hd] at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hzr; cases hzr
  simp only [Hybrids.liftM_run_st, StateT.run_bind, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz] at hzr
  simp only [AKE.UAKE.Party.StepResult.acceptAndSend.injEq, BobState.done.injEq] at hzr
  obtain ⟨⟨-, -, -, rfl, -⟩, -, -⟩ := hzr
  rw [hd]; rfl

/-- The pathwise invariant of the ghost world of the chain key: every pair of the ghost log
carries the associated data of Alice's view on her target path; and a session of Bob done on the
INT-CTXT path with associated data other than Alice's has set the ghost flag. -/
def FG6 {H : Hooks t Msg C Bool (Tag t) (StateT (PQState t × GameL t C) ProbComp)}
    (x : AKE.UAKE.Env (uakeSim prm H) × (PQState t × GameL t C)) : Prop :=
  (∀ p ∈ x.2.2.1, ∃ uk' av enc' g, ((x.1.challenge.state : AliceState t Msg (Tag t)) =
    .sent uk' av enc' g ∨ (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g) ∧
      g.2.2 = true ∧ p.1 = aliceAD av) ∧
  ∀ ts ∈ x.1.tSessions, ∀ tk' s' hh bv g', (ts.state : BobState t Bool (Tag t)) =
    .done tk' s' hh bv g' → tOn x.2.1.dhA g' = true →
    (∀ uk' av enc' g, ((x.1.challenge.state : AliceState t Msg (Tag t)) = .sent uk' av enc' g ∨
      (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g) →
      bobAD bv ≠ aliceAD av) → x.2.2.2 = true

/-- **The pathwise invariant** of the ghost world of the chain key is kept by every step. -/
theorem fg6_step (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) × (PQState t ×
        GameL t C))
    (hJ : JI6 o ae prm hasOPK kind enc uk tk k x) (hx : FG6 prm x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (HGk6 o ae prm hasOPK kind enc uk tk k) tk) q).run
        x)) : FG6 prm z.2 := by
  refine DecapsErr.flat_rel_q _ tk (fun y => JI6 o ae prm hasOPK kind enc uk tk k y ∧ FG6 prm y)
    (fun _ y => FG6 prm y) q (fun _ h => h.2) ?_ ?_ ?_ ?_ x ⟨hJ, hx⟩ z hz
  · intro e s w _ hy hd z hz
    obtain ⟨hJ, f1, f2⟩ := hy
    obtain ⟨hzK, hG⟩ := hg6_alice_mem o ae prm hasOPK kind enc uk tk (kdC k) _ w s z hz
    have hnotag : s.1.dhA = none → ∀ ts ∈ e.tSessions, ∀ tk' s' hh bv g',
        (ts.state : BobState t Bool (Tag t)) = .done tk' s' hh bv g' → g'.2.2 = false := by
      intro hd0 ts hts tk' s' hh bv g' hsd
      by_contra hg
      have := hJ.2.bob (tsMap id ts) (by simp only [envMap, List.mem_map]; exact ⟨ts, hts, rfl⟩)
        tk' s' hh bv g' (by simp only [tsMap, id]; exact hsd) (by simpa using hg)
      simp only at this
      rw [hd0] at this
      cases this
    rcases alice_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk
        tk (kd := kdC k) _ w s.1 _ hzK with ⟨h1, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ |
      ⟨uk', av, enc', g, hst, hzz⟩
    · simp only at h1 h2
      rw [h1]
      have hG' : z.2.2 = s.2 := by rw [hG, h1]; rcases e.challenge.state <;> rfl
      change FG6 prm (e, z.2)
      refine ⟨fun p hp => ?_, fun ts hts tk' s' hh bv g' hsd hon hne => ?_⟩
      · rw [hG'] at hp; exact f1 p hp
      · have hon' : tOn s.1.dhA g' = true := by rw [← h2]; exact hon
        rw [hG']; exact f2 ts hts tk' s' hh bv g' hsd hon' hne
    · have hd0 : s.1.dhA = none :=
        (hJ.1.start uk' (by rw [envMap_challenge_state]; exact hst)).2.2.1
      have hL0 : s.2.1 = [] := by
        rcases hL : s.2.1 with _ | ⟨p, rest⟩
        · rfl
        · obtain ⟨_, _, _, _, hs', -⟩ := f1 p (by rw [hL]; exact List.mem_cons_self)
          rw [hst] at hs'; rcases hs' with hs' | hs' <;> cases hs'
      rcases hres with ⟨-, hz1⟩ | ⟨av, enc, g, w', -, hz1⟩
      · have hz1' : z.1 = .reject := congrArg Prod.fst hz1
        rw [hz1']
        have hG' : z.2.2 = s.2 := by rw [hG, hz1', hst]; rfl
        change FG6 prm (e, z.2)
        refine ⟨fun p hp => ?_, fun ts hts tk' s' hh bv g' hsd _ _ => ?_⟩
        · rw [hG', hL0] at hp; cases hp
        · exact absurd (hnotag hd0 ts hts tk' s' hh bv g' hsd) (by
            intro hf
            have hon := ‹tOn z.2.1.dhA g' = true›
            simp [tOn, hf] at hon)
      · have hz1' : z.1 = .acceptAndSend (.sent uk' av enc g) w' false := congrArg Prod.fst hz1
        rw [hz1']
        refine ⟨fun p hp => ?_, fun ts hts tk' s' hh bv g' hsd hon _ => ?_⟩
        · subst hw
          rcases w' with B' | ⟨wi', c'⟩ | c'
          · rw [hG, hz1', hst] at hp; simp [gA6] at hp; rw [hL0] at hp; cases hp
          · rw [hG, hz1', hst] at hp
            simp only [gA6] at hp
            split_ifs at hp with hg
            · rw [hL0] at hp
              simp only [List.nil_append, List.mem_singleton] at hp
              subst hp
              exact ⟨uk', av, enc, g, Or.inl rfl, hg, rfl⟩
            · rw [hL0] at hp; cases hp
          · rw [hG, hz1', hst] at hp; simp [gA6] at hp; rw [hL0] at hp; cases hp
        · exfalso
          have hf := hnotag hd0 ts (by simpa [chalNext] using hts) tk' s' hh bv g' hsd
          simp [tOn, hf] at hon
    · have hz1 : z.1 = .complete (.done uk' av enc' g) := congrArg Prod.fst hzz
      have hz2 : z.2.1 = s.1 := congrArg Prod.snd hzz
      rw [hz1]
      have hG' : z.2.2 = s.2 := by rw [hG, hz1, hst]; rfl
      refine ⟨fun p hp => ?_, fun ts hts tk' s' hh bv g' hsd hon hne => ?_⟩
      · rw [hG'] at hp
        obtain ⟨uk'', av', enc'', g'', hs', hg', hp1⟩ := f1 p hp
        rw [hst] at hs'
        rcases hs' with hs' | hs' <;> cases hs'
        exact ⟨uk', av, enc', g, Or.inr rfl, hg', hp1⟩
      · rw [hG']
        refine f2 ts hts tk' s' hh bv g' hsd (by rw [← hz2]; exact hon) fun uk'' av' enc''
            g'' hs' => ?_
        rw [hst] at hs'
        rcases hs' with hs' | hs' <;> cases hs'
        exact hne uk' av enc' g (Or.inr rfl)
  · intro e s sid ts w hy hts hk z hz
    obtain ⟨hJ, f1, f2⟩ := hy
    obtain ⟨hzK, hG⟩ := hg6_bob_mem o ae prm hasOPK kind enc uk tk (kdC k) _ w s z hz
    obtain ⟨hr, -, hdA, -⟩ := bob_step_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none
        false false none uk tk (kd := kdC k) _ w s.1 _ hzK
    simp only at hdA
    rcases hr with hr | ⟨tk', sess, hh, bv, g, w', hst, hr⟩
    · simp only at hr
      rw [hr]
      have hG' : z.2.2 = s.2 := by rw [hG, hr]; rcases w with _ | _ | _ <;> rfl
      change FG6 prm (e, z.2)
      refine ⟨fun p hp => ?_, fun ts' hts' tk'' s'' hh' bv' g' hsd hon hne => ?_⟩
      · rw [hG'] at hp; exact f1 p hp
      · rw [hG']; exact f2 ts' hts' tk'' s'' hh' bv' g' hsd (by rw [← hdA]; exact hon) hne
    · simp only at hr
      have hw : ∃ wi c, w = .initial wi c := by
        rcases w with B | ⟨wi, c⟩ | c
        · have := hzK; rw [hst] at this
          simp only [recipient, StateT.run_pure, support_pure, Set.mem_singleton_iff] at this
          have h1 := congrArg Prod.fst this
          simp only at h1
          rw [h1] at hr; cases hr
        · exact ⟨wi, c, rfl⟩
        · have := hzK; rw [hst] at this
          simp only [recipient, StateT.run_pure, support_pure, Set.mem_singleton_iff] at this
          have h1 := congrArg Prod.fst this
          simp only at h1
          rw [h1] at hr; cases hr
      obtain ⟨wi, c, rfl⟩ := hw
      have hdec := bob_done_dec o ae prm hasOPK kind enc uk tk (kdC k) tk' sess hh wi c s.1
          (z.1, z.2.1)
        (by rw [← hst]; exact hzK) tk' sess hh bv g w' true hr
      have hkey : ∀ t', e.tSessions[sid]? = some t' → ¬ ∃ kk, t'.key = some kk := by
        intro t' h' ⟨kk, hkk⟩; rw [hts] at h'; cases h'; rw [hk] at hkk; cases hkk
      have hG2 : z.2.2 = gB6 ae s.1.dhA (.initial wi c)
          (.acceptAndSend (.done tk' sess hh bv g) w' true) s.2 :=
        hG.trans (congrArg (fun r => gB6 ae s.1.dhA (.initial wi c) r s.2) hr)
      have hL : z.2.2.1 = s.2.1 := by rw [hG2]; exact gB6_fst ae _ _ _ _
      have hW : s.2.2 = true → z.2.2.2 = true := fun h => by rw [hG2]; exact gB6_mono ae _ _ _ _ h
      have hlt : sid < e.tSessions.length := by
        rcases List.getElem?_eq_some_iff.1 hts with ⟨hl, -⟩; exact hl
      rw [hr]
      refine ⟨fun p hp => ?_, fun ts' hts' tk'' s'' hh' bv' g' hsd hon hne => ?_⟩
      · simp only [hL] at hp
        obtain ⟨u1, u2, u3, u4, h1, h2, h3⟩ := f1 p hp
        exact ⟨u1, u2, u3, u4, h1, h2, h3⟩
      · have hne' : ∀ uk' av enc' g, ((e.challenge.state : AliceState t Msg (Tag t)) =
            .sent uk' av enc' g ∨ (e.challenge.state : AliceState t Msg (Tag t)) =
            .done uk' av enc' g) → bobAD bv' ≠ aliceAD av := fun uk' av enc' g hs' =>
          hne uk' av enc' g hs'
        have hon' : tOn s.1.dhA g' = true := by rw [← hdA]; exact hon
        rcases mem_set_or hts' with hts'' | hts''
        · exact hW (f2 ts' hts'' tk'' s'' hh' bv' g' hsd hon' hne')
        · subst hts''
          simp only at hsd
          injection hsd with e1 e2 e3 e4 e5
          subst e1 e2 e3 e4 e5
          rw [hG2]
          simp only [gB6, hon', ↓reduceIte, hdec, Bool.true_and, Bool.or_eq_true,
            decide_eq_true_eq]
          right
          intro hmem
          obtain ⟨u1, u2, u3, u4, h1, -, h3⟩ := f1 _ hmem
          exact hne' u1 u2 u3 u4 h1 h3
  · intro e s _ hy z hz
    obtain ⟨hJ, f1, f2⟩ := hy
    obtain ⟨hzK, hG⟩ := hg6_init_mem o ae prm hasOPK kind enc uk tk (kdC k) s z hz
    have hdA : z.2.1.dhA = s.1.dhA := by
      rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
          (kd := kdC k) s.1 _ hzK with ⟨-, h2⟩ | ⟨r, -, h2, -⟩
      · simp only at h2; rw [h2]
      · simp only at h2; rw [h2]; rfl
    have hnd : ∀ tk' s' hh bv g',
        (z.1.state : BobState t Bool (Tag t)) ≠ .done tk' s' hh bv g' := by
      intro tk' s' hh bv g' hsd
      rcases init_mem o ae prm hasOPK kind true (edOf enc .keysIdeal) none false false none uk tk
          (kd := kdC k) s.1 _ hzK with ⟨h1, -⟩ | ⟨r, -, -, hnone, hsome⟩
      · simp only at h1; rw [h1] at hsd; cases hsd
      · rcases hr1 : r.1 with _ | sess
        · have := hnone hr1; simp only at this; rw [this] at hsd; cases hsd
        · obtain ⟨σ, hz1⟩ := hsome sess hr1
          simp only at hz1; rw [hz1] at hsd; cases hsd
    refine ⟨fun p hp => ?_, fun ts' hts' tk' s' hh bv g' hsd hon hne => ?_⟩
    · rw [hG] at hp; exact f1 p hp
    · rw [hG]
      simp only [openNext, List.mem_append, List.mem_singleton] at hts'
      rcases hts' with hts' | rfl
      · exact f2 ts' hts' tk' s' hh bv g' hsd (by rw [← hdA]; exact hon) hne
      · exact absurd hsd (hnd tk' s' hh bv g')
  · intro e s sid hy
    obtain ⟨hJ, f1, f2⟩ := hy
    have hc : (revealNext prm (HGk6 o ae prm hasOPK kind enc uk tk k) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    have hmem : ∀ ts' ∈ (revealNext prm (HGk6 o ae prm hasOPK kind enc uk tk k) e sid).2.tSessions,
        ∃ ts ∈ e.tSessions, ts'.state = ts.state := by
      intro ts' hts'
      simp only [revealNext] at hts'
      rcases h : e.tSessions[sid]? with _ | ts
      · simp only [h] at hts'; exact ⟨ts', hts', rfl⟩
      · rcases hk : ts.key with _ | kk
        · simp only [h, hk] at hts'; exact ⟨ts', hts', rfl⟩
        · simp only [h, hk] at hts'
          rcases mem_set_or hts' with h' | h'
          · exact ⟨ts', h', rfl⟩
          · subst h'
            exact ⟨ts, List.mem_of_getElem? h, rfl⟩
    refine ⟨fun p hp => ?_, fun ts' hts' tk' s' hh bv g' hsd hon hne => ?_⟩
    · obtain ⟨u1, u2, u3, u4, h1, h2, h3⟩ := f1 p hp
      exact ⟨u1, u2, u3, u4, by rw [hc]; exact h1, h2, h3⟩
    · obtain ⟨ts, hts, hst⟩ := hmem ts' hts'
      refine f2 ts hts tk' s' hh bv g' (by rw [← hst]; exact hsd) hon fun u1 u2 u3 u4 h1 => ?_
      exact hne u1 u2 u3 u4 (by rw [hc]; exact h1)

/-- **Pathwise flag of the chain key.** The charged event sets the ghost flag. -/
theorem nq_won6 (x : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) × (PQState t
    × GameL t C))
    (hJ : JI6 o ae prm hasOPK kind enc uk tk k x) (hF : FG6 prm x)
    (hN : PQ.Token.NqP prm (envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdC k))) id id x.1)) :
        x.2.2.2 = true := by
  obtain ⟨uk', av, enc', g, hst, hg, ts₁, hts₁, tk', s', hh, bv, g', hsd, hgg, hne⟩ := hN
  simp only [envMap, List.mem_map] at hts₁
  obtain ⟨ts, hts, rfl⟩ := hts₁
  simp only [tsMap, id] at hsd
  rw [envMap_challenge_state] at hst
  have hka := (hJ.2.alice uk' av enc' g (Or.inr (by rw [envMap_challenge_state]; exact hst))
    hg).2
  have hon : tOn x.2.1.dhA g' = true := by
    have hd : x.2.1.dhA = some g.2.1 := hka
    simp only [tOn, hd, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [hgg]; exact hg, by rw [hgg]⟩
  refine hF.2 ts hts tk' s' hh bv g' hsd hon fun u1 u2 u3 u4 hs' => ?_
  have hst' : (x.1.challenge.state : AliceState t Msg (Tag t)) = .done uk' av enc' g := hst
  rw [hst'] at hs'
  rcases hs' with hs' | hs' <;> cases hs'
  exact hne

theorem ji6_init : JI6 o ae prm hasOPK kind enc uk tk k
    ((initE uk, (PQState.init t, ([], false))) :
      AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) × (PQState t × GameL
          t C)) := by
  refine ⟨hinv_init, ⟨⟨fun _ => rfl, fun dA hd => by cases hd⟩, ?_, ?_, ?_⟩⟩
  · intro uk' av enc' g h' _
    rcases h' with h' | h' <;> cases h'
  · intro uk' av enc' g h' _
    rcases h' with h' | h' <;> cases h'
  · intro ts hts
    simp [Flatten.initE, envMap] at hts

theorem fg6_init : FG6 prm ((initE uk, (PQState.init t, ([], false))) :
    AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) × (PQState t × GameL t C)) :=
  ⟨fun p hp => (by cases hp), fun ts hts => (by simp [Flatten.initE] at hts)⟩

theorem keyOf_F6 (dk : t.Key) (d : Option (GIn t))
    (e : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k))) :
    keyOf (envMap (H₂ := aeHooks o ae prm msg hasOPK kind .pq true dk uk tk) (aF6 dk) (bF6
        dk d) e) =
      keyOf e := by
  simp only [keyOf]
  erw [envMap_challenge_state]
  rcases (e.challenge.state : AliceState t Msg (Tag t)) with _ | _ | ⟨_, av, _, g⟩ <;> try rfl
  simp only [aF6, aliceOut]
  split_ifs <;> rfl

/-- **The charged mass is at most the INT-CTXT flag**, for fixed long-term inputs and keys: in the
world whose target attempt has the chain key `k`, the charged event has at most the probability
of the flag of `aeRed₆` for the game key `k`. -/
theorem nq_le_flag_pq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (dk : t.Key) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let w ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdC k)) uk tk ch
           po}[PQ.Token.NqP prm w.sPo.1] ≤
      Pr{let w ← run2 (compI (prm := prm) (AEAD.ctxtDecImpl ae k)
          (aeHooks o ae prm msg hasOPK kind .pq true dk uk tk) tk)
          ((initE uk, RedState.init), (([], false) : GameL t C))
          (fun x => ((Flatten.doneE x.1.1, x.1.2), x.2)) (fun x => Flatten.keyOf x.1.1) ch po}[
        w.sPo.2.2 = true] := by
  let x₀ : AKE.UAKE.Env (uakeSim prm (HGk6 o ae prm hasOPK kind enc uk tk k)) × (PQState t ×
      GameL t C) :=
    (initE uk, (PQState.init t, ([], false)))
  have hO := run2_dist (flatImpl (prm := prm) (HGk6 o ae prm hasOPK kind enc uk tk k) tk) _
    (JI6 o ae prm hasOPK kind enc uk tk k) (πF6 o ae prm msg hasOPK kind enc uk tk dk k)
    (fun q y hy z hz => ji6_step o ae prm hasOPK kind enc uk tk k valid shape good cipher h huk
      hlr hlr1 q y hy z hz)
    (fun q y hy => ja6_stepF o ae prm msg hasOPK kind enc uk tk dk k valid shape good cipher h
      huk hlr q y hy)
    (fun x => (Flatten.doneE x.1, x.2)) (fun x => ((Flatten.doneE x.1.1, x.1.2), x.2))
    (fun x => Flatten.keyOf x.1) (fun x => Flatten.keyOf x.1.1)
    (fun x hx => ⟨⟨hx.1.done, ⟨hx.2.tab, hx.2.alice, hx.2.fb, hx.2.bob⟩⟩, rfl⟩)
    (fun x => keyOf_F6 o ae prm msg hasOPK kind enc uk tk k dk _ x.1) ch po x₀
    (ji6_init o ae prm hasOPK kind enc uk tk k)
  have hA := run2_dist (flatImpl (prm := prm) (HGk6 o ae prm hasOPK kind enc uk tk k) tk) (flatImpl
      (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdC k)) tk)
    (fun _ => True) (fun y => (envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdC k))) id id y.1,
        y.2.1)) (fun _ _ _ _ _ => trivial)
    (fun q y _ => by rw [forget_ghost6 o ae prm hasOPK kind enc uk tk (kdC k) q y])
    (fun x => (Flatten.doneE x.1, x.2)) (fun x => (Flatten.doneE x.1, x.2))
    (fun x => Flatten.keyOf x.1) (fun x => Flatten.keyOf x.1) (fun _ _ => ⟨trivial, rfl⟩)
    (fun _ => rfl) ch po x₀ trivial
  have hinv := DH.Terminal.run2_mem_inv (flatImpl (prm := prm) (HGk6 o ae prm hasOPK kind enc
      uk tk k) tk)
    (fun y => JI6 o ae prm hasOPK kind enc uk tk k y ∧ FG6 prm y)
    (fun q y hy z hz => ⟨ji6_step o ae prm hasOPK kind enc uk tk k valid shape good cipher h huk
      hlr hlr1 q y hy.1 z hz, fg6_step o ae prm hasOPK kind enc uk tk k q y hy.1 hy.2 z hz⟩)
    (fun x => (Flatten.doneE x.1, x.2))
    (fun x hx => ⟨⟨hx.1.1.done, ⟨hx.1.2.tab, hx.1.2.alice, hx.1.2.fb, hx.1.2.bob⟩⟩, hx.2⟩)
    (fun x => Flatten.keyOf x.1) ch po x₀
    ⟨ji6_init o ae prm hasOPK kind enc uk tk k, fg6_init o ae prm hasOPK kind enc uk tk k⟩
  have e1 : πF6 o ae prm msg hasOPK kind enc uk tk dk k x₀ =
      ((initE uk, RedState.init), (([], false) : GameL t C)) := rfl
  have e2 : ((envMap (H₂ := (HK o ae prm hasOPK kind enc uk tk (kdC k))) id id x₀.1, x₀.2.1) :
      AKE.UAKE.Env (uakeSim prm (HK o ae prm hasOPK kind enc uk tk (kdC k))) × PQState t) = (initE
          uk, PQState.init t) := rfl
  rw [e1] at hO
  rw [e2] at hA
  unfold runH
  rw [← EvalDistEq.prEvent_eq hO, ← EvalDistEq.prEvent_eq hA, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun w hw hq => ?_
  exact nq_won6 o ae prm hasOPK kind enc uk tk k w.sPo (hinv w hw).2.1 (hinv w hw).2.2 hq

end ProjF6


section Unfold6

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- Both stages of `aeRed₆` for the post-quantum notion in the INT-CTXT game for the key `k`. -/
noncomputable abbrev runPQ6 (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  run2 (compI (prm := prm) (AEAD.ctxtDecImpl ae k)
    (aeHooks o ae prm msg hasOPK kind .pq true dk uk tk) tk)
    ((initE uk, RedState.init), (([], false) : GameL t C))
    (fun x => ((Flatten.doneE x.1.1, x.1.2), x.2)) (fun x => Flatten.keyOf x.1.1)
    (A.challenge uk none) A.post

/-- `aeRed₆` for the post-quantum notion under the INT-CTXT game for the key `k`. -/
theorem aeRed₆_run_pq (k : t.Key)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (simulateQ (ctxJ ae k) (aeRed₆ o ae prm msg hasOPK kind .pq A).run).run ([], false) = (do
      let dk ← ($ᵗ t.Key : ProbComp t.Key)
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let spk ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind ikB
      let w ← runPQ6 o ae prm msg hasOPK kind k dk ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σ, lr⟩ A
      pure ((), w.sPo.2)) := by
  unfold aeRed₆
  simp only [simulateQ_bind, StateT.run_bind]
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List ((t.Pub × t.Pub × t.PK) × C) × Bool),
      (simulateQ (ctxJ ae k) (liftM x : OracleComp (AESpec t Msg C) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left]
  refine bind_congr fun dk => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun spk => bind_congr fun σ => bind_congr fun lr => ?_
  rw [simRun_comp (prm := prm) (AEAD.ctxtDecImpl ae k) (aeHooks o ae prm msg hasOPK kind .pq true dk
    ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σ, lr⟩) ⟨ikA, ikB.1, msg⟩ ⟨ikB, spk, σ, lr⟩ rfl]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure]

end Unfold6


section Charged

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)

/-- **Deferral of the chain key of Alice's keys** for the charged event. -/
theorem defer_chain_pq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (uk : AliceLT t Msg)
    (tk : BobLT t) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) {St : Type}
    (ch : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) St)
    (po : St → Option t.Key → OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) Bool) :
    Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk ch po}[
        PQ.Token.NqP prm r.sPo.1] =
      Pr{let k ← ($ᵗ t.Key : ProbComp t.Key)
         let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (kdC k)) uk tk ch po}[
        PQ.Token.NqP prm r.sPo.1] := by
  let F : (H : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp)) →
      Run2 (AKE.UAKE.Env (uakeSim prm H) × PQState t) St → ProbComp Prop := fun _ r =>
    pure (PQ.Token.NqP prm r.sPo.1)
  have hF : ∀ (H₁ H₂ : Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp))
      (r : Run2 (AKE.UAKE.Env (uakeSim prm H₁) × PQState t) St),
      prEvent (F H₂ (Run2.map (Prod.map (envMap (H₂ := H₂) id id) id) r)) = prEvent (F H₁ r) := by
    intro H₁ H₂ r
    simp only [F, Run2.map, Prod.map]
    rw [PQ.Token.NqP_cast]
  have e1 : Pr{let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk
                  ch po}[PQ.Token.NqP prm r.sPo.1] = prEvent (runH (prm := prm)
        (HK o ae prm hasOPK kind enc uk tk (keysDist t)) uk tk ch po >>=
        F (HK o ae prm hasOPK kind enc uk tk (keysDist t))) := by
    simp only [F, map_eq_bind_pure_comp, Function.comp_def]
  rw [e1, ← PQ.Token.defer_gen o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (keysDist t) ch po F hF]
  have hk : keysDist t =ᵈ (($ᵗ t.Key : ProbComp t.Key) >>= fun k => kdC k) := by
    unfold keysDist kdC
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [DH.Forge.prEvent_congr_dist (EvalDistEq.bind hk fun _ => EvalDistEq.rfl), bind_assoc]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
  refine Experiments.pe_congr _ _ _ fun k => ?_
  rw [PQ.Token.defer_gen o ae prm hasOPK kind enc uk tk valid shape good cipher h huk hlr hlr1
    (kdC k) ch po F hF]

/-- **The charged mass of the world with ideal keys is at most the INT-CTXT win of `aeRed₆`.** -/
theorem nq_le_ctxt_pq (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let s ← uakeSetup o msg kind
       let r ← runH (prm := prm) (HK o ae prm hasOPK kind enc s.1 s.2 (keysDist t)) s.1 s.2
         (A.challenge s.1 none) A.post}[PQ.Token.NqP prm r.sPo.1] ≤
      Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₆ o ae prm msg hasOPK kind .pq A)}[b = true] := by
  refine (prEvent_bind_mono_of_support _ _ (fun s => ($ᵗ t.Key : ProbComp t.Key) >>= fun dk =>
    ($ᵗ t.Key : ProbComp t.Key) >>= fun k =>
      (fun w => w.sPo.2.2 = true) <$> runPQ6 o ae prm msg hasOPK kind k dk s.1 s.2 A)
    fun s hs => ?_).trans ?_
  · obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
    rw [defer_chain_pq o ae prm hasOPK kind enc valid shape good cipher h s.1 s.2 (h.ecValid _ hik)
      hlr hlr1 (A.challenge s.1 none) A.post, ← Experiments.pe_const ($ᵗ t.Key : ProbComp t.Key)]
    refine prEvent_bind_mono_of_support _ _ _ fun dk _ => ?_
    refine prEvent_bind_mono_of_support _ _ _ fun k _ => ?_
    exact nq_le_flag_pq o ae prm msg hasOPK kind enc s.1 s.2 k valid shape good cipher h
      (h.ecValid _ hik) hlr hlr1 dk (A.challenge s.1 none) A.post
  · apply le_of_eq
    unfold AEAD.INT_CTXT_D_Game uakeSetup
    simp only [map_bind, bind_assoc, pure_bind]
    simp only [aeRed₆_run_pq, bind_assoc, pure_bind, map_pure]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      pe_congr _ _ _ fun d => pe_congr _ _ _ fun e => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      pe_congr _ _ _ fun d => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => prEvent_bind_bind_swap _ _ _]
    rw [prEvent_bind_bind_swap]
    refine Experiments.pe_congr _ _ _ fun k => ?_
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      pe_congr _ _ _ fun d => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => pe_congr _ _ _ fun c =>
      prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => pe_congr _ _ _ fun b => prEvent_bind_bind_swap _ _ _]
    open Experiments in
    rw [pe_congr _ _ _ fun a => prEvent_bind_bind_swap _ _ _]
    rw [prEvent_bind_bind_swap]
    simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- **The terminal step of the indistinguishability bound**: in the slot-free world with ideal
keys, twice the score on a successful target attempt is within the INT-CTXT win of `aeRed₆` of the
mass of a successful target attempt. -/
theorem indist_terminal (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    2 * Pr{let s ← uakeSetup o msg kind
           let c ← ($ᵗ Bool)
           let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)
             s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r c = true] ≤
      Pr{let s ← uakeSetup o msg kind
         let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)
           s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2] +
        Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₆ o ae prm msg hasOPK kind .pq A)}[b = true] ∧
    Pr{let s ← uakeSetup o msg kind
       let c ← ($ᵗ Bool)
       let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)
         s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2] ≤
      2 * Pr{let s ← uakeSetup o msg kind
             let c ← ($ᵗ Bool)
             let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)
               s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r c = true] +
        Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₆ o ae prm msg hasOPK kind .pq A)}[b = true] := by
  have hN := nq_le_ctxt_pq o ae prm msg hasOPK kind enc valid shape good cipher h A
  have hP : ∀ s : AliceLT t Msg × BobLT t,
      Pr{let c ← ($ᵗ Bool)
         let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)
           s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2] =
      Pr{let r ← runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)
           s.1 s.2 (A.challenge s.1 none) A.post}[TFired r.sPo.2] := fun s =>
    Experiments.pe_const _ _
  have key := fun s (hs : s ∈ support (uakeSetup o msg kind)) => by
    obtain ⟨hik, hlr, hlr1⟩ := setup_mem o msg kind s hs
    exact PQ.Token.tok_ineq_pq o ae prm msg hasOPK kind enc s.1 s.2 valid shape good cipher h
      (h.ecValid _ hik) hlr hlr1 A
  constructor
  · have h1 := DH.Indist.pe_lin_le (uakeSetup o msg kind)
      (fun s => ($ᵗ Bool) >>= fun c => (fun r => TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r c
            = true) <$>
          runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1 s.2
            (A.challenge s.1 none) A.post)
      (fun s => ($ᵗ Bool) >>= fun _ => (fun r => TFired r.sPo.2) <$>
          runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1 s.2
            (A.challenge s.1 none) A.post)
      (fun s => (fun r => PQ.Token.NqP prm r.sPo.1) <$>
          runH (prm := prm) (HK o ae prm hasOPK kind enc s.1 s.2 (keysDist t)) s.1 s.2
            (A.challenge s.1 none) A.post) 2 1 1 (fun s hs => by
        rw [one_mul, one_mul]
        have := (key s hs).1
        rw [← hP s] at this
        exact this)
    rw [one_mul, one_mul] at h1
    exact h1.trans (add_le_add le_rfl hN)
  · have h2 := DH.Indist.pe_lin_le (uakeSetup o msg kind)
      (fun s => ($ᵗ Bool) >>= fun _ => (fun r => TFired r.sPo.2) <$>
          runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1 s.2
            (A.challenge s.1 none) A.post)
      (fun s => ($ᵗ Bool) >>= fun c => (fun r => TFired r.sPo.2 ∧
        F6 (tgP (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2)) kind s.2 r c
            = true) <$>
          runH (prm := prm) (HM o ae prm hasOPK kind true (edOf enc .keysIdeal) s.1 s.2) s.1 s.2
            (A.challenge s.1 none) A.post)
      (fun s => (fun r => PQ.Token.NqP prm r.sPo.1) <$>
          runH (prm := prm) (HK o ae prm hasOPK kind enc s.1 s.2 (keysDist t)) s.1 s.2
            (A.challenge s.1 none) A.post) 1 2 1 (fun s hs => by
        rw [one_mul, one_mul]
        have := (key s hs).2
        rw [← hP s] at this
        exact this)
    rw [one_mul, one_mul] at h2
    exact h2.trans (add_le_add le_rfl hN)

end Charged

end

end PQ.Terminal

end Protocols.Models.PQXDHGen.UAKE
