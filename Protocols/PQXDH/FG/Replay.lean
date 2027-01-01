/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.FG.Experiment

/-!
# Dropping replayed reduced-mode deliveries at the FG adversary boundary

In the code-side FG experiment, each user `u : Fin n_p` maintains a replay store `used u` of
`(kyber_pre_key_id, signed_pre_key_id, base_key)` triples accepted by `.reduced` responder
sessions of `u`. `fgDropReplays` lifts that store out of the scheme into an adversary wrapper:

* On `.send u sid (.create ssidDH ssidKEM htype)`: forwards the query and, if the returned
  status is `.running`, records `(u, sid) ↦ htype` in `openResp`.
* On `.send u sid (.deliver msg)`:
  - if `(u, sid)` was already locally rejected (`(u, sid) ∈ locallyRejected`), answers
    `(.none, .rejected)` locally without forwarding;
  - if `(u, sid)` is an open `.reduced` responder and `replayKey msg.wire` already lies in
    `used u`, removes `(u, sid)` from `openResp`, marks it in `locallyRejected`, and answers
    `(.none, .rejected)` locally without forwarding;
  - otherwise forwards the query, removes `(u, sid)` from `openResp`, and if `(u, sid)` was an
    open `.reduced` responder that returned `.accepted`, appends `replayKey msg.wire` to
    `used u`.

This file also provides observable-field projection helpers (`fgEraseObsSession`,
`fgEraseObsEnv`, `CleanObsOnly`) and proves with zero `sorry` that `cleanPQXDH` and
`cleanPQXDHQ` depend only on observable fields (neither inspects `.proto` or unaccepted
`.stexec`). `fgDropReplays_within` states that `fgDropReplays` preserves every query budget `β`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Models.PQXDHGen (Types Bundle Wire)
open Protocols.Models.PQXDHGen.FG (TripleKey SSBatchPub SSKeyPriv InitMsg RespMsg FGProtoSt
  FGSession FGEnv FGAdversary cleanPQXDH cleanPQXDHQ)

namespace Protocols.PQXDH.FG

noncomputable section

open scoped Protocols.PQXDH

/-- Local replay-tracking state maintained by `fgDropReplaysImpl`. -/
structure FGReplayState (n_p : ℕ) where
  /-- Responder sessions currently awaiting delivery, mapped to their handshake mode. -/
  openResp : List ((Fin n_p × ℕ) × AKE.FG.HandshakeType)
  /-- Responder sessions suppressed locally as replays so subsequent deliveries also reject. -/
  locallyRejected : List (Fin n_p × ℕ)
  /-- Per-user replay keys already accepted by a `.reduced` responder session. -/
  used : Fin n_p → List ReplayKey

/-- Remove all entries for session key `k` from an association list. -/
def removeKey {α β : Type} [DecidableEq α] (k : α) (l : List (α × β)) : List (α × β) :=
  l.filter fun p => decide (p.1 ≠ k)

/-- Oracle specification for FG adversaries at `codeTypes`. -/
abbrev FGSpec (n_p n_ss : ℕ) :=
  unifSpec +
    AKE.FG.oracleSpec (Fin n_p) (Fin n_ss) (InitMsg codeTypes n_p) (RespMsg codeTypes n_p)
      (Bundle codeTypes) (Wire codeTypes) codeTypes.Priv (SSKeyPriv codeTypes) (TripleKey codeTypes)

/-- Stateful query interceptor lifting the per-user reduced-mode replay store out of the scheme
into an adversary wrapper. -/
def fgDropReplaysImpl (n_p n_ss : ℕ) :
    QueryImpl (FGSpec n_p n_ss)
      (StateT (FGReplayState n_p) (OracleComp (FGSpec n_p n_ss))) :=
  fun q =>
    match q with
    | .inr (.send u sid (.create ssidDH ssidKEM htype)) => do
        let ans ← StateT.lift
          (query (spec := FGSpec n_p n_ss)
            (.inr (.send u sid (.create ssidDH ssidKEM htype))))
        if ans.2 == .running then
          modify fun st =>
            { st with openResp := ((u, sid), htype) :: removeKey (u, sid) st.openResp }
        pure ans
    | .inr (.send u sid (.deliver msg)) => do
        let st ← get
        if (u, sid) ∈ st.locallyRejected then
          pure (.none, .rejected)
        else
          let mode? := st.openResp.lookup (u, sid)
          if mode? == some .reduced && (replayKey msg.wire).any (· ∈ st.used u) then
            set { st with
              openResp := removeKey (u, sid) st.openResp
              locallyRejected := (u, sid) :: st.locallyRejected }
            pure (.none, .rejected)
          else do
            let ans ← StateT.lift
              (query (spec := FGSpec n_p n_ss) (.inr (.send u sid (.deliver msg))))
            modify fun st' =>
              { st' with
                openResp := removeKey (u, sid) st'.openResp
                used :=
                  if mode? == some .reduced && ans.2 == .accepted then
                    fun v => if v = u then st'.used v ++ (replayKey msg.wire).toList else st'.used v
                  else st'.used }
            pure ans
    | q => StateT.lift (query (spec := FGSpec n_p n_ss) q)

/-- Wrap an FG adversary to drop replayed `.reduced` responder deliveries locally. -/
def fgDropReplays {n_p n_ss : ℕ} (A : FGAdversary codeTypes n_p n_ss) :
    FGAdversary codeTypes n_p n_ss where
  run ltpks sspks :=
    (simulateQ (fgDropReplaysImpl n_p n_ss) (A.run ltpks sspks)).run' ⟨[], [], fun _ => []⟩

/-- `fgDropReplays` never increases any query count in `AKE.FG.Budget`. -/
theorem fgDropReplays_within {n_p n_ss : ℕ} (A : FGAdversary codeTypes n_p n_ss)
    (β : AKE.FG.Budget) (hβ : A.Within β) :
    (fgDropReplays A).Within β := by
  sorry

/-! ### Observable-field projections and clean-predicate invariance -/

/-- Erase the internal hook state (`proto`) and collapse non-accepted statuses (`.running` vs
`.rejected`) to `.running`, retaining all fields read by `cleanPQXDH`, `cleanPQXDHQ`, `sound`,
and `fresh`. -/
def fgEraseObsSession {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    (s : FGSession t DHNorm n_p n_ss η) : FGSession t DHNorm n_p n_ss Unit :=
  { s with
    stexec := if s.stexec == .accepted then .accepted else .running
    proto := .empty }

/-- Erase internal hook states and unaccepted statuses across an FG environment. -/
def fgEraseObsEnv {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    (e : FGEnv t DHNorm n_p n_ss η) : FGEnv t DHNorm n_p n_ss Unit :=
  { e with sessions := e.sessions.map fun p => (p.1, fgEraseObsSession p.2) }

/-- A polymorphic clean predicate depends only on observable session/environment fields when its
truth value is preserved under `fgEraseObsEnv` and `fgEraseObsSession`. -/
def CleanObsOnly {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    (clean : ∀ {η : Type},
      AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η) (FGSession t DHNorm n_p n_ss η)) :
    Prop :=
  ∀ {η : Type} (e : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (s : FGSession t DHNorm n_p n_ss η),
    clean e id s ↔ clean (fgEraseObsEnv e) id (fgEraseObsSession s)

private theorem fgEraseObs_cleanpeerE {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    (e : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (s : FGSession t DHNorm n_p n_ss η) :
    Protocols.Models.PQXDHGen.FG.cleanpeerE e id s ↔
      Protocols.Models.PQXDHGen.FG.cleanpeerE (fgEraseObsEnv e) id (fgEraseObsSession s) := by
  unfold Protocols.Models.PQXDHGen.FG.cleanpeerE fgEraseObsEnv fgEraseObsSession
  constructor
  · rintro (⟨hr, p, hp, hne, hpr, hcid, hsome⟩ | ⟨hr, p, hp, hne, hpr, hsid, hsome⟩)
    · left
      refine ⟨hr, (p.1, _), List.mem_map_of_mem hp, hne, hpr, hcid, hsome⟩
    · right
      refine ⟨hr, (p.1, _), List.mem_map_of_mem hp, hne, hpr, hsid, hsome⟩
  · rintro (⟨hr, q, hq, hne, hqr, hcid, hsome⟩ | ⟨hr, q, hq, hne, hqr, hsid, hsome⟩)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact Or.inl ⟨hr, p, hp, hne, hqr, hcid, hsome⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact Or.inr ⟨hr, p, hp, hne, hqr, hsid, hsome⟩

/-- `cleanPQXDH` depends only on observable fields (`CleanObsOnly`). -/
theorem cleanPQXDH_obsOnly {t : Types} {DHNorm : Type} {n_p n_ss : ℕ} :
    CleanObsOnly (fun {η} => (cleanPQXDH (t := t) (DHNorm := DHNorm) (n_p := n_p)
      (n_ss := n_ss) (η := η))) := by
  intro η e id s
  have hpeer := fgEraseObs_cleanpeerE e id s
  cases ht : s.type <;>
    simp only [cleanPQXDH, Protocols.Models.PQXDHGen.FG.cleanFull,
      Protocols.Models.PQXDHGen.FG.cleanReduced, Protocols.Models.PQXDHGen.FG.cleanLTSS,
      Protocols.Models.PQXDHGen.FG.cleanELT, Protocols.Models.PQXDHGen.FG.cleanESS,
      Protocols.Models.PQXDHGen.FG.cleanEE, Protocols.Models.PQXDHGen.FG.cleansigE,
      Protocols.Models.PQXDHGen.FG.noKemKeyConfusionReduced,
      Protocols.Models.PQXDHGen.FG.noKemKeyConfusionFull,
      Protocols.Models.PQXDHGen.FG.corrSSDH, Protocols.Models.PQXDHGen.FG.corrSSKEM,
      Protocols.Models.PQXDHGen.FG.isHonestSSKEM, hpeer, fgEraseObsEnv, fgEraseObsSession, ht]

/-- `cleanPQXDHQ` depends only on observable fields (`CleanObsOnly`). -/
theorem cleanPQXDHQ_obsOnly {t : Types} {DHNorm : Type} {n_p n_ss : ℕ} :
    CleanObsOnly (fun {η} => (cleanPQXDHQ (t := t) (DHNorm := DHNorm) (n_p := n_p)
      (n_ss := n_ss) (η := η))) := by
  intro η e id s
  have hpeer := fgEraseObs_cleanpeerE e id s
  cases ht : s.type <;>
    simp only [cleanPQXDHQ, Protocols.Models.PQXDHGen.FG.cleanQ_EE,
      Protocols.Models.PQXDHGen.FG.cleanQ_ESS, Protocols.Models.PQXDHGen.FG.corrSSKEM,
      hpeer, fgEraseObsEnv, fgEraseObsSession, ht]

end

end Protocols.PQXDH.FG
