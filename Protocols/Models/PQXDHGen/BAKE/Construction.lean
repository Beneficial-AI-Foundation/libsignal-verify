/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Experiment
import Protocols.Models.PQXDHGen.Security.Partnering

/-!
# PQXDH BAKE initiator construction with persistent store and lazy per-epoch last-resort keys

This file constructs the PQXDH BAKE model scheme `bakeInitiator` over a shared `BakeHooks` /
`bakeSim` skeleton, reusing `aliceStep` and `bobStep` from
`Protocols/Models/PQXDHGen/Construction.lean` and the original-key partnering relation `(AD, KM)`
from `Protocols/Models/PQXDHGen/Security/Partnering.lean`.

Key operational properties:
* **Setup (`bakeSetup`)** generates `ikA`, `ikB`, and epoch `0`'s signed EC prekey `spk_0` (with
  ID `alloc.allocSpk 0` and signature `Ans t t.Sig`), leaving `lastResort := none` (lazy).
* **Epoch rotation (`bakeRotate`)** allocates a fresh `spk_e` (fail-closed if `spkCap` is
  exhausted), retains all prior epochs live in `signedKeys` and `epochs`, and initializes the new
  epoch with `lastResort := none`.
* **Adaptive opening (`bakeOpen`)** accepts `(kind, hasOPK)`:
  - For `.oneTime`: allocates a fresh Kyber prekey ID and (when `hasOPK = true`) a fresh one-time
    EC prekey ID (fail-closed on capacity exhaustion), draws and signs the Kyber key, stores the
    entry with provenance `.oneTime epoch slot`, and publishes the bundle if signing succeeded.
  - For `.lastResort`: checks the current epoch's cached `lastResort` field. On the first call in
    an epoch, it allocates and signs one Kyber key (or caches capacity exhaustion `some none` or
    a signing error `.error e`), and subsequent `.lastResort` openings in the same epoch reuse
    that cached record without generating another Kyber key.
* **Shared-store responder step (`bakeRealHooks`)**: `bobKeys` checks `st.canAccept wire` and
  runs `bobStep` against `st.toStores o ik` (read-only); `bobDec` decrypts the initial message;
  only after inner decryption succeeds does `bobAcceptAndEnc` atomically apply `st.markAccepted`
  and encrypt Bob's confirmation.
* **Non-circular transcript extraction (`completedSessionTriples`, `completedOneTimeKyberIds`,
  `completedOneTimeECIds`)**: reads completed responder installations directly from session
  completion flags and transcripts rather than from `store.usedReplays`.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.BAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- Per-session responder state in `bakeSim`. Unlike single-session `UAKE.BobState`, key lookup
uses the persistent store in `BakeScheme.Store` rather than a session-local `BobSession`. -/
inductive BakeBobState (t : Types) (η τ : Type)
  | dead
  | awaiting (ik : EC t) (h : η)
  | done (ik : EC t) (h : η) (bv : BView t) (tag : τ)

/-- Hooks factoring out the message flow of PQXDH BAKE across the model, all ten reductions, and
the code-side experiment. -/
structure BakeHooks (t : Types) (Msg C S η τ : Type) (n : Type → Type) where
  /-- Generate Alice's long-term input, Bob's identity key pair, and the initial persistent
  store. -/
  setup : n (UAKE.AliceLT t Msg × EC t × S)
  /-- Rotate Bob's signed-prekey epoch, returning the new epoch index and updated store. -/
  rotateT : EC t → S → n (ℕ × S)
  /-- Open a new responder session with `(kind, hasOPK)`, returning `some (bundle, handle)` or
  `none` for a dead session, together with the updated store. -/
  openT : EC t → UAKE.PrekeyKind → Bool → S → n (Option (Bundle t × η) × S)
  /-- Read-only responder key derivation on wire `w` against persistent store `S`. -/
  bobKeys : EC t → η → Wire t → S → n (Option (BView t × τ))
  /-- Responder decryption of Alice's initial ciphertext (read-only on `S`). -/
  bobDec : τ → Keys t → t.Pub × t.Pub × t.PK → C → n (Option Msg)
  /-- Atomic check-and-mark of `S` followed by encryption of Bob's confirmation. Returns `none`
  if atomic marking fails, leaving the session uncompleted. -/
  bobAcceptAndEnc : τ → Wire t → Keys t → t.Pub × t.Pub × t.PK → Msg → S → n (Option (C × S))
  /-- Alice's key step on a bundle `B`. -/
  alice : UAKE.AliceLT t Msg → Bundle t → n (Option (AView t × Ans t (t.Bytes × t.CT) × τ))
  /-- Alice's encryption of her initial plaintext. -/
  aliceEnc : τ → Keys t → t.Pub × t.Pub × t.PK → Msg → n C
  /-- Alice's decryption of Bob's confirmation. -/
  aliceDec : τ → Keys t → t.Pub × t.Pub × t.PK → C → n (Option Msg)

variable {S η τ : Type} {n : Type → Type} [Monad n]

/-- Initiator party over `BakeHooks`: identical 3-message flow to `UAKE.initiator`. -/
def bakeU [DecidableEq Msg] (prm : UAKE.UParams t) (H : BakeHooks t Msg C S η τ n) :
    AKE.UAKE.Party n (UAKE.AliceLT t Msg) (UAKE.UMsg t C) (Option t.Key) where
  State := UAKE.AliceState t Msg τ
  init uk := pure (.waitForMsg (.start uk))
  step st w := match st, w with
    | .start uk, .bundle B => do
        match ← H.alice uk B with
        | none => pure .reject
        | some (av, enc, g) => do
            let c ← H.aliceEnc g av.keys (aliceAD av) uk.msg
            pure (.acceptAndSend (.sent uk av enc g) (.initial (UAKE.wireOf prm B av) c) false)
    | .sent uk av enc g, .confirmation c => do
        match ← H.aliceDec g av.keys (aliceAD av) c with
        | some m => pure (if m = uk.msg then .complete (.done uk av enc g) else .reject)
        | none => pure .reject
    | _, _ => pure .reject
  output st := match st with
    | .done _ av _ _ => pure (some (some av.keys.root))
    | _ => pure none

/-- The three-message BAKE scheme built from `BakeHooks`. -/
def bakeSim [DecidableEq Msg] (prm : UAKE.UParams t) (H : BakeHooks t Msg C S η τ n) :
    BakeScheme n t.Key (UAKE.AliceLT t Msg) (EC t) (UAKE.UMsg t C) where
  rounds := 3
  Store := S
  setup := H.setup
  U := bakeU prm H
  TState := BakeBobState t η τ
  rotateT := H.rotateT
  initT ik kind hasOPK st := do
    match ← H.openT ik kind hasOPK st with
    | (none, st') => pure (.waitForMsg .dead, st')
    | (some (B, h), st') => pure (.speakFirst (.awaiting ik h) (.bundle B), st')
  stepT stT w st := match stT, w with
    | .awaiting ik h, .initial wire c => do
        match ← H.bobKeys ik h wire st with
        | none => pure (.reject, st)
        | some (bv, g) =>
            match ← H.bobDec g bv.keys (bobAD bv) c with
            | none => pure (.reject, st)
            | some m =>
                match ← H.bobAcceptAndEnc g wire bv.keys (bobAD bv) m st with
                | none => pure (.reject, st)
                | some (c', st') =>
                    pure (.acceptAndSend (.done ik h bv g) (.confirmation c') true, st')
    | _, _ => pure (.reject, st)
  outputT stT := match stT with
    | .done _ _ bv _ => pure (some (some bv.keys.root))
    | _ => pure none

/-- Update the matching epoch record inside `epochs`. -/
def updateEpochRecord (epochs : List (EpochRecord t)) (ep : ℕ)
    (f : EpochRecord t → EpochRecord t) : List (EpochRecord t) :=
  epochs.map fun r => if r.epoch == ep then f r else r

/-- Model setup: draws `ikA`, `ikB`, and epoch `0`'s `spk_0`, signs `spk_0`, and installs
epoch `0` with `lastResort := none` (fail-closed if `alloc.spkCap = 0`). -/
def bakeSetup (o : Ops t) (alloc : IdAlloc t) (msg : Msg) :
    ProbComp (UAKE.AliceLT t Msg × EC t × ReceiverPrekeyStore t) := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  match alloc.allocSpk 0 with
  | none => pure (⟨ikA, ikB.1, msg⟩, ikB, ReceiverPrekeyStore.empty)
  | some spkId =>
      let ep0 : EpochRecord t := ⟨0, spkId, spk, σspk, none, 0⟩
      let entry0 : SignedPreKeyEntry t := ⟨0, spkId, spk, σspk⟩
      pure (⟨ikA, ikB.1, msg⟩, ikB,
        { currentEpoch := 0
          nextSpkIdx := 1
          nextKyberIdx := 0
          nextOpkIdx := 0
          epochs := [ep0]
          signedKeys := [entry0]
          kyberKeys := []
          oneTimeECKeys := []
          usedReplays := [] })

/-- Rotate to a fresh signed-prekey epoch, retaining all prior epochs live and initializing the new
epoch with `lastResort := none`. Fails closed without mutating `st` when `spkCap` is exhausted. -/
def bakeRotate (o : Ops t) (alloc : IdAlloc t) (ik : EC t) (st : ReceiverPrekeyStore t) :
    ProbComp (ℕ × ReceiverPrekeyStore t) := do
  match alloc.allocSpk st.nextSpkIdx with
  | none => pure (st.currentEpoch, st)
  | some spkId =>
      let spk ← o.ecKeys
      let σspk ← o.sign ik.2 (o.encodeEC spk.1)
      let newEp := st.nextSpkIdx
      let epRec : EpochRecord t := ⟨newEp, spkId, spk, σspk, none, 0⟩
      let entry : SignedPreKeyEntry t := ⟨newEp, spkId, spk, σspk⟩
      let st' : ReceiverPrekeyStore t :=
        { st with
          currentEpoch := newEp
          nextSpkIdx := st.nextSpkIdx + 1
          epochs := st.epochs ++ [epRec]
          signedKeys := st.signedKeys ++ [entry] }
      pure (newEp, st')

/-- Helper to draw and insert an optional one-time EC prekey when `hasOPK = true`, failing closed
if `alloc.keyCap` is exhausted. -/
def drawOptionalOPK (o : Ops t) (alloc : IdAlloc t) (ep slot : ℕ) (hasOPK : Bool)
    (st : ReceiverPrekeyStore t) :
    ProbComp (Option (Option (t.Id × EC t)) × ReceiverPrekeyStore t) :=
  if !hasOPK then pure (some none, st)
  else
    match alloc.allocOpk st.nextOpkIdx with
    | none => pure (none, st)
    | some oid => do
        let opk ← o.ecKeys
        let entry : OneTimeECEntry t := ⟨ep, slot, oid, opk, false⟩
        let st' : ReceiverPrekeyStore t :=
          { st with
            nextOpkIdx := st.nextOpkIdx + 1
            oneTimeECKeys := st.oneTimeECKeys ++ [entry] }
        pure (some (some (oid, opk)), st')

/-- Assemble a `Bundle t` from an epoch's signed prekey, a Kyber prekey, and an optional one-time
EC prekey. -/
def bakeBundle (ikPub : t.Pub) (epRec : EpochRecord t) (σspk : t.Sig)
    (kid : t.Id) (pqPub : t.PK) (σpq : t.Sig) (opk? : Option (t.Id × EC t)) : Bundle t :=
  ⟨ikPub, epRec.spk.1, epRec.spkId, σspk, pqPub, kid, σpq,
    opk?.map (fun p => p.2.1), opk?.map Prod.fst⟩

/-- Open a responder session with adaptive `(kind, hasOPK)` against the persistent store `st`,
using lazy per-epoch last-resort allocation and fail-closed capacity checks. -/
def bakeOpen (o : Ops t) (alloc : IdAlloc t) (ik : EC t)
    (kind : UAKE.PrekeyKind) (hasOPK : Bool) (st : ReceiverPrekeyStore t) :
    ProbComp (Option (Bundle t) × ReceiverPrekeyStore t) := do
  match st.currentEpochRecord with
  | none => pure (none, st)
  | some epRec =>
    match epRec.spkSig with
    | .error _ => pure (none, st)
    | .ok σspk =>
      match kind with
      | .oneTime =>
        match alloc.allocKyber st.nextKyberIdx with
        | none => pure (none, st)
        | some kid =>
          if hasOPK && (alloc.allocOpk st.nextOpkIdx).isNone then
            pure (none, st)
          else do
            let (opkRes, st1) ← drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK st
            match opkRes with
            | none => pure (none, st)
            | some opk? => do
                let pq ← o.pqKeys
                let σpqAns ← o.sign ik.2 (o.encodePQ pq.1)
                let kEntry : KyberPreKeyEntry t :=
                  ⟨kid, .oneTime epRec.epoch epRec.nextSlot, pq, σpqAns, false⟩
                let st2 : ReceiverPrekeyStore t :=
                  { st1 with
                    nextKyberIdx := st1.nextKyberIdx + 1
                    kyberKeys := st1.kyberKeys ++ [kEntry]
                    epochs := updateEpochRecord st1.epochs epRec.epoch fun r =>
                      { r with nextSlot := r.nextSlot + 1 } }
                match σpqAns with
                | .ok σpq =>
                    pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?), st2)
                | .error _ => pure (none, st2)
      | .lastResort =>
        match epRec.lastResort with
        | some none => pure (none, st)
        | some (some (_, _, .error _)) => pure (none, st)
        | some (some (kid, pq, .ok σpq)) => do
            let (opkRes, st1) ← drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK st
            match opkRes with
            | none => pure (none, st)
            | some opk? =>
                let st2 : ReceiverPrekeyStore t :=
                  { st1 with
                    epochs := updateEpochRecord st1.epochs epRec.epoch fun r =>
                      { r with nextSlot := r.nextSlot + 1 } }
                pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?), st2)
        | none =>
          match alloc.allocKyber st.nextKyberIdx with
          | none =>
              let st' : ReceiverPrekeyStore t :=
                { st with
                  epochs := updateEpochRecord st.epochs epRec.epoch fun r =>
                    { r with lastResort := some none } }
              pure (none, st')
          | some kid =>
            if hasOPK && (alloc.allocOpk st.nextOpkIdx).isNone then
              pure (none, st)
            else do
              let (opkRes, st1) ← drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK st
              match opkRes with
              | none => pure (none, st)
              | some opk? => do
                  let pq ← o.pqKeys
                  let σpqAns ← o.sign ik.2 (o.encodePQ pq.1)
                  let kEntry : KyberPreKeyEntry t :=
                    ⟨kid, .lastResort epRec.epoch, pq, σpqAns, false⟩
                  let st2 : ReceiverPrekeyStore t :=
                    { st1 with
                      nextKyberIdx := st1.nextKyberIdx + 1
                      kyberKeys := st1.kyberKeys ++ [kEntry]
                      epochs := updateEpochRecord st1.epochs epRec.epoch fun r =>
                        { r with
                          lastResort := some (some (kid, pq, σpqAns))
                          nextSlot := r.nextSlot + 1 } }
                  match σpqAns with
                  | .ok σpq =>
                      pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?), st2)
                  | .error _ => pure (none, st2)

/-- Bob's read-only key step against the persistent store `st`, checking `st.canAccept w` and
running `bobStep` on `st.toStores o ik` and `o.fresh`. -/
def bakeBobTry [DecidableEq t.Id] [DecidableEq t.Pub]
    (o : Ops t) (prm : UAKE.UParams t) (ik : EC t) (st : ReceiverPrekeyStore t) (w : Wire t) :
    Ans t (Option (BView t)) :=
  if st.canAccept w then
    (bobStep o prm.a prm.b (.ok true) (st.toStores o ik) w o.fresh).1
  else
    .error o.unknownKyber

/-- Hooks of the PQXDH BAKE model scheme. -/
def bakeRealHooks [DecidableEq t.Id] [DecidableEq t.Pub]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg) :
    BakeHooks t Msg C (ReceiverPrekeyStore t) Unit Unit ProbComp where
  setup := bakeSetup o alloc msg
  rotateT ik st := bakeRotate o alloc ik st
  openT ik kind hasOPK st := do
    let (b?, st') ← bakeOpen o alloc ik kind hasOPK st
    pure (b?.map fun B => (B, ()), st')
  bobKeys ik _ w st := pure (match bakeBobTry o prm ik st w with
    | .ok (some bv) => some (bv, ())
    | _ => none)
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobAcceptAndEnc _ w k ad m st :=
    match st.markAccepted w with
    | none => pure none
    | some st' => do
        let c' ← ae.encrypt k.pqr ad m
        pure (some (c', st'))
  alice uk B := do
    let (key, enc) ← o.aliceDraw B.kyber
    pure (match UAKE.aliceTry o prm uk B key enc with
      | .ok av => some (av, enc, ())
      | .error _ => none)
  aliceEnc _ k ad m := ae.encrypt k.chain ad m
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The PQXDH BAKE model scheme with persistent store, rotation epochs, and adaptive mixed
prekeys. -/
def bakeInitiator [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq Msg]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg) :
    BakeScheme ProbComp t.Key (UAKE.AliceLT t Msg) (EC t) (UAKE.UMsg t C) :=
  bakeSim prm (bakeRealHooks o ae prm alloc msg)

/-! ### Original-key partnering and tag partnering for BAKE -/

/-- Responder original-key identifier: associated data and recomputed key material. -/
def bakeBobSid (o : Ops t) :
    BakeBobState t Unit Unit → Option ((t.Pub × t.Pub × t.PK) × KM t)
  | .done _ _ bv _ => (bobCore o bv.params).toOption.map fun r => (bobAD bv, r.2)
  | _ => none

/-- Original-key partnering for `bakeInitiator`: Alice and a responder session are partners when
both completed with equal `(AD, KM)` identifiers. -/
def bakePartnering [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq Msg]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg) :
    BakePartnering (bakeInitiator o ae prm alloc msg) where
  partner sa sb := ∃ s, UAKE.aliceSid o sa = some s ∧ bakeBobSid o sb = some s

/-- Tag partnering for hook-based BAKE schemes (used in the reductions). -/
def bakeTagPartnering [DecidableEq Msg] (prm : UAKE.UParams t) (H : BakeHooks t Msg C S η τ n) :
    BakePartnering (bakeSim prm H) where
  partner sa sb := ∃ uk av enc ik h bv g,
    (sa : UAKE.AliceState t Msg τ) = .done uk av enc g ∧
    (sb : BakeBobState t η τ) = .done ik h bv g ∧ aliceAD av = bobAD bv

/-! ### Non-circular transcript extraction of completed responder installations -/

/-- Extract the wire message accepted by a responder session from its recorded transcript. -/
def acceptedWire (tr : AKE.UAKE.Transcript (UAKE.UMsg t C)) : Option (Wire t) :=
  tr.entries.findSome? fun
    | (.initial w _, _) => some w
    | _ => none

/-- Replay triples of all completed responder sessions, read directly from session completion
flags and transcripts (never from `store.usedReplays`). -/
def completedSessionTriples {m : Type → Type} {UK TK : Type}
    {proto : BakeScheme m t.Key UK TK (UAKE.UMsg t C)} (env : BakeEnv proto) :
    List (ReplayTriple t) :=
  env.tSessions.filterMap fun ts =>
    if ts.key.isSome then (acceptedWire ts.transcript).bind wireReplayTriple else none

/-- One-time Kyber prekey IDs used by completed responder sessions, classified using each entry's
immutable store provenance (`PrekeyOrigin.oneTime`). -/
def completedOneTimeKyberIds [DecidableEq t.Id] {m : Type → Type} {UK TK : Type}
    {proto : BakeScheme m t.Key UK TK (UAKE.UMsg t C)}
    (store : ReceiverPrekeyStore t) (env : BakeEnv proto) : List t.Id :=
  env.tSessions.filterMap fun ts =>
    if ts.key.isSome then
      match (acceptedWire ts.transcript).bind (fun w => w.payload.map Prod.fst) with
      | some kid =>
          if store.kyberKeys.any (fun k => k.id == kid && k.origin.kind == .oneTime) then
            some kid
          else none
      | none => none
    else none

/-- One-time EC prekey IDs consumed by completed responder sessions, read directly from completed
session transcripts. -/
def completedOneTimeECIds {m : Type → Type} {UK TK : Type}
    {proto : BakeScheme m t.Key UK TK (UAKE.UMsg t C)} (env : BakeEnv proto) : List t.Id :=
  env.tSessions.filterMap fun ts =>
    if ts.key.isSome then (acceptedWire ts.transcript).bind (·.oneId) else none

end

end Protocols.Models.PQXDHGen.BAKE
