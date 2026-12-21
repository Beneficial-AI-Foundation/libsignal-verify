/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Games

/-!
# Maps between environments of `uakeSim`

The environment of `uakeSim prm H` stores Alice's state, with tags of type `τ`, and the states of
Bob's sessions, with handles of type `η` and tags of type `τ`. `envMap fA fB` maps an environment
of `uakeSim prm H₁` to one of `uakeSim prm H₂` by maps of the party states, and keeps the clock,
the transcripts, the keys and the reveal bits. The standard party maps change only the tags and
the handles: `mapA` for Alice and `mapB` for Bob. `mapR` and `mapI` map the state inside a step
result and an initialization result.

With the identity maps, `envMap id id` is the cast between the environments of two schemes whose
party states have the same types (`envMap_id_id`). `crMap` and `runMap` map a challenge result and
a run of `simRun`.

Scrubs replace a private half by a placeholder: `scrubBase` (Alice's base key), `scrubIk` and
`scrubSpk` (Bob's identity key and signed prekey), and the selected Kyber scrub `scrubSel d`,
which writes `d` into the last-resort pair (`scrubLr`) and, for a session whose handle is `true`,
into the session's pair and its view (`scrubSk`, `scrubViewSk`). The events that read only public
halves are unchanged by `envMap id (scrubSel d)` (`sessionKybers_scrubTo`, `predicted_scrubTo`,
`collCh_scrubTo`, `coll_scrubTo`, `sigBad_scrubTo`).

The events read by the experiments commute with these maps when the maps keep the data that the
events read: `sigBad`, `predicted`, `collCh` and `coll` read public data
(`sigBad_envMap`, `coll_envMap`, …), and `decapsErr` reads the Kyber pairs of the sessions, which
the maps `mapB` keep (`decapsErr_envMap`); a scrub of a private half does not keep it. The two
partner relations of `AKE.UAKE` commute with the maps when the partner relations correspond
(`authPartnered_envMap`, `revealedPartnered_envMap`), and so does `simOutcome`
(`simOutcome_runMap`).
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace EnvMap

variable {t : Types} {Msg C : Type}

/-- Map Alice's tag. -/
def mapA {τ₁ τ₂ : Type} (f : τ₁ → τ₂) : AliceState t Msg τ₁ → AliceState t Msg τ₂
  | .start uk => .start uk
  | .sent uk av enc g => .sent uk av enc (f g)
  | .done uk av enc g => .done uk av enc (f g)

/-- Map the handle and the tag of a session of Bob. -/
def mapB {η₁ τ₁ η₂ τ₂ : Type} (fη : η₁ → η₂) (fτ : τ₁ → τ₂) :
    BobState t η₁ τ₁ → BobState t η₂ τ₂
  | .dead => .dead
  | .awaiting tk s h => .awaiting tk s (fη h)
  | .done tk s h bv g => .done tk s (fη h) bv (fτ g)

/-- Map the state of a step result. -/
def mapR {S₁ S₂ W : Type} (f : S₁ → S₂) : AKE.UAKE.Party.StepResult S₁ W →
    AKE.UAKE.Party.StepResult S₂ W
  | .acceptAndSend st w d => .acceptAndSend (f st) w d
  | .complete st => .complete (f st)
  | .reject => .reject

/-- Map the state of an initialization result. -/
def mapI {S₁ S₂ W : Type} (f : S₁ → S₂) : AKE.UAKE.Party.InitResult S₁ W →
    AKE.UAKE.Party.InitResult S₂ W
  | .speakFirst st w => .speakFirst (f st) w
  | .waitForMsg st => .waitForMsg (f st)

theorem mapA_id {τ : Type} (st : AliceState t Msg τ) : mapA id st = st := by
  cases st <;> rfl

theorem mapB_id {η τ : Type} (st : BobState t η τ) : mapB id id st = st := by
  cases st <;> rfl

theorem mapR_id {S W : Type} (r : AKE.UAKE.Party.StepResult S W) : mapR id r = r := by
  cases r <;> rfl

theorem mapI_id {S W : Type} (r : AKE.UAKE.Party.InitResult S W) : mapI id r = r := by
  cases r <;> rfl

theorem aliceView_mapA {τ₁ τ₂ : Type} (f : τ₁ → τ₂) (st : AliceState t Msg τ₁) :
    aliceView (mapA f st) = aliceView st := by
  cases st <;> rfl

theorem bobPair_mapB {η₁ τ₁ η₂ τ₂ : Type} (fη : η₁ → η₂) (fτ : τ₁ → τ₂)
    (st : BobState t η₁ τ₁) : bobPair (mapB fη fτ st) = bobPair st := by
  cases st <;> rfl

section Scrubs

/-! Scrubs replace a private half by a placeholder and keep the public data. -/

/-- Alice's view with the private half of her base key replaced by `d`. -/
def scrubBase (d : t.Priv) (av : AView t) : AView t :=
  ⟨{ av.params with base := (av.params.base.1, d) }, av.keys, av.ct⟩

/-- Bob's long-term input with the private half of his identity key replaced by `d`. -/
def scrubIk (d : t.Priv) (tk : BobLT t) : BobLT t := { tk with ik := (tk.ik.1, d) }

/-- Bob's long-term input with the private half of his signed prekey replaced by `d`. -/
def scrubSpk (d : t.Priv) (tk : BobLT t) : BobLT t := { tk with spk := (tk.spk.1, d) }

/-- Bob's long-term input with the private half of his last-resort Kyber pair replaced by
`d`. -/
def scrubLr (d : t.SK) (tk : BobLT t) : BobLT t :=
  { tk with lr := tk.lr.map fun x => ((x.1.1, d), x.2) }

/-- A session of Bob with the private half of its Kyber pair replaced by `d`. -/
def scrubSk (d : t.SK) (s : BobSession t) : BobSession t := { s with pq := (s.pq.1, d) }

/-- Bob's view with the private half of its Kyber pair replaced by `d`. -/
def scrubViewSk (d : t.SK) (bv : BView t) : BView t :=
  ⟨{ bv.params with kyber := (bv.params.kyber.1, d) }, bv.keys⟩

/-- The selected Kyber scrub of a state of Bob with Boolean handles: `d` is written into the
last-resort pair of his long-term input, and, for a session whose handle is `true`, into the
session's pair and the pair of its view. -/
def scrubSel {τ : Type} (d : t.SK) : BobState t Bool τ → BobState t Bool τ
  | .dead => .dead
  | .awaiting tk s h => .awaiting (scrubLr d tk) (if h then scrubSk d s else s) h
  | .done tk s h bv g =>
      .done (scrubLr d tk) (if h then scrubSk d s else s) h (if h then scrubViewSk d bv else bv) g

theorem bobPair_scrubSel {τ : Type} (d : t.SK) (st : BobState t Bool τ) :
    (bobPair (scrubSel d st)).map Prod.fst = (bobPair st).map Prod.fst := by
  rcases st with _ | ⟨tk, s, h⟩ | ⟨tk, s, h, bv, g⟩ <;> [rfl; cases h; cases h] <;> rfl

theorem scrubLr_spk (d : t.SK) (tk : BobLT t) : (scrubLr d tk).spk = tk.spk := rfl

theorem scrubLr_lr_fst (d : t.SK) (tk : BobLT t) :
    (scrubLr d tk).lr.map (fun x => x.1.1) = tk.lr.map (fun x => x.1.1) := by
  rcases tk with ⟨ik, spk, σ, _ | x⟩ <;> rfl

end Scrubs

variable {η₁ τ₁ η₂ τ₂ : Type} {n₁ n₂ : Type → Type} [Monad n₁] [Monad n₂] [DecidableEq Msg]
  {prm : UParams t} {H₁ : Hooks t Msg C η₁ τ₁ n₁} {H₂ : Hooks t Msg C η₂ τ₂ n₂}

/-- Map one session of Bob. -/
def tsMap (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)
    (ts : AKE.UAKE.TSession (uakeSim prm H₁)) : AKE.UAKE.TSession (uakeSim prm H₂) :=
  ⟨fB ts.state, ts.transcript, ts.key, ts.revealed⟩

/-- Map the party states of an environment. -/
def envMap (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    AKE.UAKE.Env (uakeSim prm H₂) :=
  ⟨e.clock, ⟨fA e.challenge.state, e.challenge.transcript⟩, e.challengeDone,
    e.tSessions.map (tsMap fB)⟩

/-- Map a challenge result: its fields do not depend on the party states. -/
def crMap (cr : AKE.UAKE.ChallengeResult (uakeSim prm H₁)) :
    AKE.UAKE.ChallengeResult (uakeSim prm H₂) :=
  ⟨cr.K0, cr.challengeTr, cr.oracleTrs⟩

/-- Map a run of `simRun`. -/
def runMap (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (r : SimRun (uakeSim prm H₁)) :
    SimRun (uakeSim prm H₂) :=
  ⟨crMap r.cr, envMap fA fB r.envCh, r.tk, envMap fA fB r.envPo, r.b, r.guess⟩

theorem envMap_envMap {η₃ τ₃ : Type} {n₃ : Type → Type} [Monad n₃]
    {H₃ : Hooks t Msg C η₃ τ₃ n₃} (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (gA : AliceState t Msg τ₂ → AliceState t Msg τ₃)
    (gB : BobState t η₂ τ₂ → BobState t η₃ τ₃) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    envMap (H₂ := H₃) gA gB (envMap (H₂ := H₂) fA fB e) = envMap (gA ∘ fA) (gB ∘ fB) e := by
  simp only [envMap, List.map_map]
  rfl

/-- The cast between environments with the same party states is invertible. -/
theorem envMap_id_id {H₃ : Hooks t Msg C η₁ τ₁ n₂} (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    envMap (H₂ := H₁) id id (envMap (H₂ := H₃) id id e) = e := by
  rw [envMap_envMap]
  rcases e with ⟨c, ⟨st, tr⟩, d, ts⟩
  simp only [envMap, Function.comp_id]
  congr
  induction ts with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]; rfl

@[simp] theorem envMap_clock (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    (envMap (H₂ := H₂) fA fB e).clock = e.clock := rfl

@[simp] theorem envMap_challenge_transcript (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    (envMap (H₂ := H₂) fA fB e).challenge.transcript = e.challenge.transcript := rfl

@[simp] theorem envMap_challengeDone (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    (envMap (H₂ := H₂) fA fB e).challengeDone = e.challengeDone := rfl

theorem envMap_challenge_state (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    ((envMap (H₂ := H₂) fA fB e).challenge.state : AliceState t Msg τ₂) =
      fA e.challenge.state := rfl

theorem envMap_tSessions_getElem? (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) (i : ℕ) :
    (envMap (H₂ := H₂) fA fB e).tSessions[i]? = e.tSessions[i]?.map (tsMap fB) := by
  simp [envMap]

theorem envMap_done (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂)
    (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    envMap (H₂ := H₂) fA fB { e with challengeDone := true } =
      { envMap (H₂ := H₂) fA fB e with challengeDone := true } := rfl

section Events

variable (fη : η₁ → η₂) (fτ : τ₁ → τ₂) (gτ : τ₁ → τ₂)

theorem sessionKybers_envMap (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    sessionKybers (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e) = sessionKybers e := by
  simp only [sessionKybers, envMap, List.filterMap_map]
  congr 1
  funext ts
  simp only [Function.comp_apply, tsMap]
  erw [bobPair_mapB]

variable [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.Bytes]

omit [DecidableEq t.Bytes] in
theorem sigBad_envMap (kind : PrekeyKind) (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    sigBad kind tk (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e) = sigBad kind tk e := by
  simp only [sigBad, sessionKybers_envMap]
  erw [envMap_challenge_state, aliceView_mapA]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] in
theorem predicted_envMap (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    predicted (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e) = predicted e := by
  simp only [predicted, envMap_challenge_transcript]
  erw [envMap_challenge_state, aliceView_mapA]
  rcases aliceView (e.challenge.state : AliceState t Msg τ₁) with _ | av
  · rfl
  · rcases startTime e.challenge.transcript with _ | ta
    · rfl
    · simp only [envMap, List.any_map]
      congr 1
      funext ts
      simp only [Function.comp_apply, tsMap]
      erw [bobPair_mapB]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] in
theorem collCh_envMap (kind : PrekeyKind) (e : AKE.UAKE.Env (uakeSim prm H₁)) :
    collCh kind (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e) = collCh kind e := by
  simp only [collCh, sessionKybers_envMap, predicted_envMap]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] in
theorem coll_envMap (kind : PrekeyKind) (e e' : AKE.UAKE.Env (uakeSim prm H₁)) :
    coll kind (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e)
      (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e') = coll kind e e' := by
  simp only [coll, sessionKybers_envMap, predicted_envMap]

omit [DecidableEq t.Pub] in
theorem decapsErr_envMap (o : Ops t) (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (log : UAKELog t) :
    decapsErr o tk (envMap (H₂ := H₂) (mapA gτ) (mapB fη fτ) e) log = decapsErr o tk e log := by
  have hf : ((fun ts : AKE.UAKE.TSession (uakeSim prm H₂) => bobPair (ts.state : BobState t η₂ τ₂))
      ∘ tsMap (H₁ := H₁) (mapB fη fτ)) = fun ts => bobPair (ts.state : BobState t η₁ τ₁) := by
    funext ts
    exact bobPair_mapB fη fτ ts.state
  simp only [decapsErr, envMap, List.filterMap_map, hf]

section ScrubEvents

variable {τ : Type} {H₁' : Hooks t Msg C Bool τ n₁} {H₂' : Hooks t Msg C Bool τ n₂} (d : t.SK)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.Bytes] in
theorem sessionKybers_scrubTo (e : AKE.UAKE.Env (uakeSim prm H₁')) :
    sessionKybers (envMap (H₂ := H₂') id (scrubSel d) e) = sessionKybers e := by
  simp only [sessionKybers, envMap, List.filterMap_map]
  induction e.tSessions with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, Function.comp_apply, tsMap]
    have h := bobPair_scrubSel d (x.state : BobState t Bool τ)
    rcases h₁ : bobPair (scrubSel d (x.state : BobState t Bool τ)) with _ | p₁ <;>
      rcases h₂ : bobPair (x.state : BobState t Bool τ) with _ | p₂ <;> rw [h₁, h₂] at h
    · exact ih
    · cases h
    · cases h
    · simp only [Option.map_some, Option.some.injEq] at h
      simp only [Option.map_some, h, ih]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] in
theorem predicted_scrubTo (e : AKE.UAKE.Env (uakeSim prm H₁')) :
    predicted (envMap (H₂ := H₂') id (scrubSel d) e) = predicted e := by
  simp only [predicted, envMap_challenge_transcript]
  erw [envMap_challenge_state]
  dsimp only [id]
  rcases aliceView (e.challenge.state : AliceState t Msg τ) with _ | av
  · rfl
  · rcases startTime e.challenge.transcript with _ | ta
    · rfl
    · simp only [envMap, List.any_map]
      congr 1
      funext ts
      simp only [Function.comp_apply, tsMap]
      congr 1
      have h := bobPair_scrubSel d (ts.state : BobState t Bool τ)
      rcases h₁ : bobPair (scrubSel d (ts.state : BobState t Bool τ)) with _ | p₁ <;>
        rcases h₂ : bobPair (ts.state : BobState t Bool τ) with _ | p₂ <;> rw [h₁, h₂] at h <;>
        simp_all

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] in
theorem collCh_scrubTo (kind : PrekeyKind) (e : AKE.UAKE.Env (uakeSim prm H₁')) :
    collCh kind (envMap (H₂ := H₂') id (scrubSel d) e) = collCh kind e := by
  simp only [collCh, sessionKybers_scrubTo, predicted_scrubTo]

omit [DecidableEq t.Pub] [DecidableEq t.Bytes] in
theorem coll_scrubTo (kind : PrekeyKind) (e e' : AKE.UAKE.Env (uakeSim prm H₁')) :
    coll kind (envMap (H₂ := H₂') id (scrubSel d) e) (envMap (H₂ := H₂') id (scrubSel d) e') =
      coll kind e e' := by
  simp only [coll, sessionKybers_scrubTo, predicted_scrubTo]

omit [DecidableEq t.Bytes] in
theorem sigBad_scrubTo (kind : PrekeyKind) (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁')) :
    sigBad kind (scrubLr d tk) (envMap (H₂ := H₂') id (scrubSel d) e) = sigBad kind tk e := by
  simp only [sigBad, sessionKybers_scrubTo, scrubLr_spk]
  erw [envMap_challenge_state]
  dsimp only [id]
  rcases aliceView (e.challenge.state : AliceState t Msg τ) with _ | av
  · rfl
  · cases kind
    · rfl
    · simp only [kyberPublished]
      rcases tk with ⟨ik, spk, σ, _ | x⟩ <;> rfl

end ScrubEvents

end Events

section Partners

variable {fA : AliceState t Msg τ₁ → AliceState t Msg τ₂}
  {fB : BobState t η₁ τ₁ → BobState t η₂ τ₂}

theorem authPartnered_envMap (π₁ : AKE.UAKE.Partnering (uakeSim prm H₁))
    (π₂ : AKE.UAKE.Partnering (uakeSim prm H₂)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (hπ : ∀ ts ∈ e.tSessions,
      π₂.partner (fA e.challenge.state) (fB ts.state) ↔ π₁.partner e.challenge.state ts.state)
    (tr : AKE.UAKE.Transcript (UMsg t C)) :
    AKE.UAKE.authPartnered π₂ (envMap (H₂ := H₂) fA fB e).challenge.state tr
        (envMap (H₂ := H₂) fA fB e).tSessions ↔
      AKE.UAKE.authPartnered π₁ e.challenge.state tr e.tSessions := by
  simp only [AKE.UAKE.authPartnered, envMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hk, hp, ht⟩
    exact ⟨ts, hts, hk, (hπ ts hts).1 hp, ht⟩
  · rintro ⟨ts, hts, hk, hp, ht⟩
    exact ⟨tsMap fB ts, ⟨ts, hts, rfl⟩, hk, (hπ ts hts).2 hp, ht⟩

theorem revealedPartnered_envMap (π₁ : AKE.UAKE.Partnering (uakeSim prm H₁))
    (π₂ : AKE.UAKE.Partnering (uakeSim prm H₂)) (e : AKE.UAKE.Env (uakeSim prm H₁))
    (hπ : ∀ ts ∈ e.tSessions,
      π₂.partner (fA e.challenge.state) (fB ts.state) ↔ π₁.partner e.challenge.state ts.state) :
    AKE.UAKE.revealedPartnered π₂ (envMap (H₂ := H₂) fA fB e).challenge.state
        (envMap (H₂ := H₂) fA fB e).tSessions ↔
      AKE.UAKE.revealedPartnered π₁ e.challenge.state e.tSessions := by
  simp only [AKE.UAKE.revealedPartnered, envMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, hts, rfl⟩, hr, hp⟩
    exact ⟨ts, hts, hr, (hπ ts hts).1 hp⟩
  · rintro ⟨ts, hts, hr, hp⟩
    exact ⟨tsMap fB ts, ⟨ts, hts, rfl⟩, hr, (hπ ts hts).2 hp⟩

open Classical in
/-- `simOutcome` commutes with `runMap` when the partner relations correspond on the sessions of
both environments of the run. -/
theorem simOutcome_runMap (π₁ : AKE.UAKE.Partnering (uakeSim prm H₁))
    (π₂ : AKE.UAKE.Partnering (uakeSim prm H₂)) (r : SimRun (uakeSim prm H₁))
    (hCh : ∀ ts ∈ r.envCh.tSessions, π₂.partner (fA r.envCh.challenge.state) (fB ts.state) ↔
      π₁.partner r.envCh.challenge.state ts.state)
    (hPo : ∀ ts ∈ r.envPo.tSessions, π₂.partner (fA r.envPo.challenge.state) (fB ts.state) ↔
      π₁.partner r.envPo.challenge.state ts.state) (fc c : Bool) :
    simOutcome π₂ (runMap fA fB r) fc c = simOutcome π₁ r fc c := by
  have h₁ := revealedPartnered_envMap π₁ π₂ r.envPo hPo
  have h₂ := authPartnered_envMap π₁ π₂ r.envCh hCh r.cr.challengeTr
  simp [simOutcome, simForge, runMap, crMap, h₁, h₂]

end Partners

end EnvMap

end Protocols.Models.PQXDHGen.UAKE
