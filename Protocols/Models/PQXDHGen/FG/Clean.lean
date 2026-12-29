/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Construction

/-!
# Clean predicates for PQXDH key indistinguishability

This file formalises the clean predicates of Fiedler and Günther (*Security Analysis of
Signal's PQXDH Handshake*, PKC 2025, Fig. 9), specialised to the absence of `RevealRand`
(`revrand ≡ false`) while retaining:

* Both initiator and responder branches in every predicate (even though the current
  headline theorems test initiator sessions via `TestScope.initiatorOnly`).
* Both dashed-box KEM key-confusion guards (`noKemKeyConfusionFull` in `cleansigE` and
  `noKemKeyConfusionReduced` in `cleanESS`).
* Global public-key corruption predicates (`corrSSDH`, `corrSSKEM`) over raw semi-static
  public keys stored in `π.sspks`, matching `corrssk_{sspk}` in Fiedler–Günther.
* Peer-specific honest semi-static KEM membership in `cleanQ_ESS`.

Every predicate is polymorphic in the hook handle type `η`, so the exact same `cleanPQXDH`
and `cleanPQXDHQ` definitions apply to the abstract model, threaded intermediate models, and
extracted-code experiments.
-/

namespace Protocols.Models.PQXDHGen.FG

variable {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}

/-- Whether a semi-static Diffie–Hellman public key `pk` was corrupted via `CorruptSSKey`
at any user and epoch (global by public key). -/
def corrSSDH (env : FGEnv t DHNorm n_p n_ss η) (pk : t.Pub) : Prop :=
  ∃ u s, (env.sspk u s).spkPub = pk ∧ env.corrSS u s .dh = true

/-- Whether a semi-static KEM public key `pk` was corrupted via `CorruptSSKey` at any user
and epoch (global by public key). -/
def corrSSKEM (env : FGEnv t DHNorm n_p n_ss η) (pk : t.PK) : Prop :=
  ∃ u s, (env.sspk u s).pqspkPub = pk ∧ env.corrSS u s .kem = true

/-- Whether `pk` belongs to the global set of honestly generated semi-static KEM public keys. -/
def isHonestSSKEM (env : FGEnv t DHNorm n_p n_ss η) (pk : t.PK) : Prop :=
  ∃ u s, (env.sspk u s).pqspkPub = pk

/-- Dashed-box KEM key-confusion guard in `cleanESS` (reduced mode): the received
semi-static KEM public key was honestly generated as a semi-static KEM key. -/
def noKemKeyConfusionReduced (env : FGEnv t DHNorm n_p n_ss η)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  π.type = .reduced → ∃ pk, π.sspks.bind Prod.snd = some pk ∧ isHonestSSKEM env pk

/-- Dashed-box KEM key-confusion guard in `cleansigE` (full mode): the received ephemeral
KEM public key is not in the global set of semi-static KEM public keys. -/
def noKemKeyConfusionFull (env : FGEnv t DHNorm n_p n_ss η)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  ∃ epk, π.epkB = some epk ∧ ¬ isHonestSSKEM env epk.2

/-- `cleanpeerE(π*)` (Fiedler–Günther Fig. 9, simplified for no `RevealRand`):
an initiator has a distinct responder sharing its nonempty `cid` (not required to have
accepted); a responder has a distinct initiator sharing its nonempty `sid`. -/
def cleanpeerE (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  (π.role = .initiator ∧ ∃ p ∈ env.sessions, p.1 ≠ id ∧
      p.2.role = .responder ∧ p.2.cid = π.cid ∧ π.cid.isSome) ∨
  (π.role = .responder ∧ ∃ p ∈ env.sessions, p.1 ≠ id ∧
      p.2.role = .initiator ∧ p.2.sid = π.sid ∧ π.sid.isSome)

/-- `cleansigE(π*)` (Fiedler–Günther Fig. 9, simplified for no `RevealRand`, retaining the
dashed-box `noKemKeyConfusionFull` guard). -/
def cleansigE (env : FGEnv t DHNorm n_p n_ss η)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  π.role = .initiator ∧ π.pcorr = false ∧ noKemKeyConfusionFull env π

/-- `cleanLTSS(π*)` (Fiedler–Günther Fig. 9): protects DH1 (`ik_A` and `spk_B`). -/
def cleanLTSS (env : FGEnv t DHNorm n_p n_ss η)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  (π.role = .initiator ∧ env.corrLT π.oid = false ∧
      (∃ spk, π.sspks.map Prod.fst = some spk ∧ ¬ corrSSDH env spk) ∧ π.pcorr = false) ∨
  (π.role = .responder ∧ (∃ u, π.pid = some u ∧ env.corrLT u = false) ∧
      (∃ spk, π.sspks.map Prod.fst = some spk ∧ ¬ corrSSDH env spk))

/-- `cleanELT(π*)` (Fiedler–Günther Fig. 9, simplified for no `RevealRand`): protects DH2
(`ek_A` and `ik_B`). -/
def cleanELT (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  (π.role = .initiator ∧ ∃ v, π.pid = some v ∧ env.corrLT v = false) ∨
  (π.role = .responder ∧ cleanpeerE env id π ∧ env.corrLT π.oid = false)

/-- `cleanESS(π*)` (Fiedler–Günther Fig. 9, simplified for no `RevealRand`, retaining the
dashed-box `noKemKeyConfusionReduced` guard): protects DH3 and reduced-mode KEM. -/
def cleanESS (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  (π.role = .initiator ∧
      (∃ spk, π.sspks.map Prod.fst = some spk ∧ ¬ corrSSDH env spk) ∧
      (∀ pk, π.sspks.bind Prod.snd = some pk → ¬ corrSSKEM env pk) ∧
      π.pcorr = false ∧ noKemKeyConfusionReduced env π) ∨
  (π.role = .responder ∧ cleanpeerE env id π ∧
      (∃ spk, π.sspks.map Prod.fst = some spk ∧ ¬ corrSSDH env spk) ∧
      (∀ pk, π.sspks.bind Prod.snd = some pk → ¬ corrSSKEM env pk))

/-- `cleanEE(π*)` (Fiedler–Günther Fig. 9, simplified for no `RevealRand`): protects DH4
and full-mode ephemeral KEM. -/
def cleanEE (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  cleanpeerE env id π ∨ cleansigE env π

/-- Classical clean predicate for reduced-mode sessions. -/
def cleanReduced (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  cleanLTSS env π ∨ cleanELT env id π ∨ cleanESS env id π

/-- Classical clean predicate for full-mode sessions. -/
def cleanFull (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  cleanReduced env id π ∨ cleanEE env id π

/-- Combined classical clean predicate `cleanPQXDH` (Fiedler–Günther Fig. 9). -/
def cleanPQXDH : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η)
    (FGSession t DHNorm n_p n_ss η) :=
  fun env id π =>
    match π.type with
    | .full => cleanFull env id π
    | .reduced => cleanReduced env id π

/-- Authentic-KEM clean predicate for full-mode sessions (`cleanQ_EE`). -/
def cleanQ_EE (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  cleanpeerE env id π

/-- Authentic-KEM clean predicate for reduced-mode sessions (`cleanQ_ESS`): in the initiator
branch, the received semi-static KEM key must belong to the intended peer `v` and remain
uncorrupted. -/
def cleanQ_ESS (env : FGEnv t DHNorm n_p n_ss η) (id : Fin n_p × ℕ)
    (π : FGSession t DHNorm n_p n_ss η) : Prop :=
  (π.role = .initiator ∧
      ∃ v s, π.pid = some v ∧ π.sspks.bind Prod.snd = some (env.sspk v s).pqspkPub ∧
        ¬ corrSSKEM env (env.sspk v s).pqspkPub) ∨
  (π.role = .responder ∧ cleanpeerE env id π ∧
      ∃ pk, π.sspks.bind Prod.snd = some pk ∧ ¬ corrSSKEM env pk)

/-- Combined authentic-KEM clean predicate `cleanPQXDHQ` (Fiedler–Günther Fig. 9). -/
def cleanPQXDHQ : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η)
    (FGSession t DHNorm n_p n_ss η) :=
  fun env id π =>
    match π.type with
    | .full => cleanQ_EE env id π
    | .reduced => cleanQ_ESS env id π

end Protocols.Models.PQXDHGen.FG
