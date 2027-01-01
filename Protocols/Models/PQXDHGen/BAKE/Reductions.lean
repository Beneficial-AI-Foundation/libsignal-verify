/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Construction
import Protocols.Models.PQXDHGen.Security.Reductions

/-!
# The ten named reductions for PQXDH BAKE

This file defines all ten reductions referenced in `Protocols/Models/PQXDHGen/BAKE/Security.lean`
and `Protocols/PQXDH/BAKE/Security.lean`, with zero elided definitions:

* `bakeSigRed`: immediate-stop joint unforgeability reduction (`SignatureAlg.JointAdversary`)
  tracking every signed serialized SPK and Kyber public key across all epochs and stopping as
  soon as Alice accepts a valid, previously unsigned encoding.
* `bakeOdhRed₅`, `bakeOdhRed₆`: `GenODH` reductions parameterized by an explicit epoch guess
  bound `epochs : ℕ`. They plant `bpub` at `targetEp`, route responder derivations by epoch index
  (`entry.epoch = targetEp` uses `.agreeB` slots and other epochs use `.lit` slots from their own
  private keys, so every derivation participates in the shared challenge refusal and prior-query
  log), gate Alice's challenge trigger on `epPub` (ensuring `targetEp` is published with `bpub`
  absent from earlier epochs), and mask signed-prekey public-key collisions (`bakeSpkCollCh` /
  `bakeSpkColl`).
* `bakeCcaRed₅`, `bakeCcaRed₆`: `GenINDCCA` reductions parameterized by an explicit Kyber slot
  guess bound `slots : ℕ`, counting fresh Kyber generation events (reusing a cached per-epoch
  last-resort key does not consume a generation slot) and routing decapsulation by resolved
  public key across all sessions and epochs.
* `bakePrfRed₅`, `bakePrfRed₆`, `bakePrfHitRed`: `GenPRF` reductions parameterized by `slots : ℕ`
  (and `freshIn` for `bakePrfHitRed`), logging non-matching target-key decapsulations in `hits`
  and queried inputs in `queried`.
* `bakeAeRed₅`, `bakeAeRed₆`: `AEAD.INT_CTXT_D` reductions keyed by Alice's post-quantum ratchet
  key (`bakeAeRed₅`, challenge stage) and chain key (`bakeAeRed₆`, both stages).

## Limits

* All ten reductions are classical; no quantum oracle access or running-time bound is claimed.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.BAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-! ### Shared responder prefix and simulation helpers -/

/-- Bob's persistent-store step up to `BParams`: checks `st.canAccept w`, runs `o.reuse` on
`o.fresh`, rejects pre-Kyber versions, and resolves keys from `st.toStores o ik`. -/
def bakeBobPrefix [DecidableEq t.Id] [DecidableEq t.Pub] (o : Ops t) (prm : UAKE.UParams t)
    (ik : EC t) (st : ReceiverPrekeyStore t) (w : Wire t) : Ans t (Option (BParams t)) := do
  if !st.canAccept w then throw o.unknownKyber
  let s := st.toStores o ik
  let reused ← (o.reuse w o.fresh).1
  if reused then return none
  if o.preKyber w.version then throw o.oldVersion
  let sp ← s.signed w.signedId
  let kid ← orError o.missingKyberId (w.payload.map Prod.fst)
  let kp ← s.kyber kid
  let ct ← orError o.missingCiphertext (w.payload.map Prod.snd)
  let op ← w.oneId.mapM s.one
  let ik' ← s.identity
  let self ← o.account ik'.1 prm.b w.identity prm.a
  pure (some ⟨ik', sp, op, kp, w.identity, w.base, ct, self⟩)

/-- One full two-stage simulation run of a BAKE scheme, retaining both environments. -/
structure BakeSimRun {m : Type → Type} {K UK TK W : Type} (proto : BakeScheme m K UK TK W) where
  /-- Challenge-stage result. -/
  cr : BakeChallengeResult proto
  /-- Environment at the end of the challenge stage. -/
  envCh : BakeEnv proto
  /-- Responder long-term key. -/
  tk : TK
  /-- Environment at the end of the key-distinguishing stage. -/
  envPo : BakeEnv proto
  /-- Challenge bit. -/
  b : Bool
  /-- Adversary's guess bit. -/
  guess : Bool

/-- Run setup, challenge stage, replacement key draw, and post-challenge stage of a BAKE scheme. -/
def bakeSimRun {m : Type → Type} [Monad m] {K UK TK W : Type} [SampleableType K]
    (lift : ProbCompLift m) {proto : BakeScheme m K UK TK W}
    (A : BakeAdversary proto) : m (BakeSimRun proto) := do
  let (uk, tk, st0) ← proto.setup
  let b ← lift.liftProbComp ($ᵗ Bool)
  let (cr, aSt, envCh, tk') ← bakeChallengeSession lift A uk tk st0
  let K1 ← if cr.K0.isNone then pure none else some <$> lift.liftProbComp ($ᵗ K)
  let Kb := if b then K1 else cr.K0
  let (guess, envPo) ← (simulateQ (bakeOracleImpl lift proto tk') (A.post aSt Kb)).run
    { envCh with challengeDone := true }
  pure ⟨cr, envCh, tk', envPo, b, guess⟩

/-- Run setup and the challenge stage only. -/
def bakeSimChallenge {m : Type → Type} [Monad m] {K UK TK W : Type} (lift : ProbCompLift m)
    {proto : BakeScheme m K UK TK W} (A : BakeAdversary proto) :
    m (BakeChallengeResult proto × BakeEnv proto × TK) := do
  let (uk, tk, st0) ← proto.setup
  let (cr, _, envCh, tk') ← bakeChallengeSession lift A uk tk st0
  pure (cr, envCh, tk')

open Classical in
/-- Whether Alice accepted without an authentication partner in `envCh`. -/
def bakeSimForge {m : Type → Type} {K UK TK W : Type} {proto : BakeScheme m K UK TK W}
    (π : BakePartnering proto) (cr : BakeChallengeResult proto) (envCh : BakeEnv proto) : Bool :=
  cr.K0.isSome && !decide (bakeAuthPartnered π envCh.challenge.state cr.challengeTr envCh.tSessions)

open Classical in
/-- Outcome of a BAKE run with `coin` replacing revealed/forged branches as requested. -/
def bakeSimOutcome {m : Type → Type} {K UK TK W : Type} {proto : BakeScheme m K UK TK W}
    (π : BakePartnering proto) (r : BakeSimRun proto) (forgeCoin coin : Bool) : Bool :=
  let rev := decide (bakeRevealedPartnered π r.envPo.challenge.state r.envPo.tSessions)
  if r.cr.K0.isNone then (if rev then coin else r.guess == r.b)
  else if bakeSimForge π r.cr r.envCh then (if forgeCoin then coin else true)
  else (if rev then coin else r.guess == r.b)

/-- Signed EC prekey public keys currently stored in `st`. -/
def bakeSignedPubs (st : ReceiverPrekeyStore t) : List t.Pub :=
  st.signedKeys.map fun e => e.pair.1

/-- Kyber prekey public keys currently stored in `st`. -/
def bakeKyberPubs (st : ReceiverPrekeyStore t) : List t.PK :=
  st.kyberKeys.map fun e => e.pair.1

/-- Alice's accepted bundle uses a signed prekey or Kyber prekey not present in `env.store`. -/
def bakeSigBad {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.Pub] [DecidableEq t.PK]
    [DecidableEq Msg] {prm : UAKE.UParams t}
    {H : BakeHooks t Msg C (ReceiverPrekeyStore t) η τ n}
    (env : BakeEnv (bakeSim prm H)) : Bool :=
  match UAKE.aliceView (env.challenge.state : UAKE.AliceState t Msg τ) with
  | none => false
  | some av =>
      !(decide (av.params.signed ∈ bakeSignedPubs env.store) &&
        decide (av.params.kyber ∈ bakeKyberPubs env.store))

/-- Shared state threaded by the hooks of the ten BAKE reductions. -/
structure BakeRedState (t : Types) where
  /-- Logged Alice record and pre-Alice responder key material. -/
  log : UAKE.UAKELog t
  /-- Serialized messages queried to the signing oracle (used by `bakeSigRed`). -/
  signedMsgs : List t.Bytes
  /-- First valid forged `(msg, sig)` observed by immediate-stop `bakeSigRed`. -/
  forged : Option (t.Bytes × Ans t t.Sig)
  /-- All signed EC public keys installed across epochs (used by `bakeOdhRed` and `bakeAeRed`). -/
  signedSpks : List t.Pub
  /-- Signed EC public key accepted by Alice (used to detect post-Alice SPK collisions). -/
  aliceSpk : Option t.Pub
  /-- Whether an epoch rotation after Alice's step generated her accepted SPK public key. -/
  spkCollAfterAlice : Bool
  /-- Whether `targetEp` was installed with `bpub` absent from earlier epochs. -/
  epPub : Bool
  /-- Number of fresh Kyber key generation events so far (excludes cached LR reuse). -/
  kyberGens : ℕ
  /-- Public keys of fresh Kyber key generations in chronological order. -/
  published : List t.PK
  /-- Whether a fresh Kyber generation after Alice's step collided with her Kyber public key. -/
  collAfterAlice : Bool
  /-- Challenge keys planted by ODH or AEAD hooks. -/
  chalKeys : Option (Keys t)
  /-- Key material of Alice's target attempt (used by DH AEAD hooks). -/
  chalKm : Option (KM t)
  /-- Challenge Kyber secret planted by `GenINDCCA`. -/
  chalSS : Option t.Bytes
  /-- Diffie-Hellman part of Alice's target attempt (used by PRF / KEM AEAD hooks). -/
  dhA : Option (UAKE.GIn t)
  /-- Random-function table for KEM AEAD hooks. -/
  table : List (UAKE.GIn t × Keys t)
  /-- Diffie-Hellman inputs queried to `GenPRF`. -/
  queried : List (UAKE.GIn t)
  /-- Decapsulation outputs under the target Kyber public key on non-matching steps. -/
  hits : List t.Bytes
  /-- Whether the guessed slot generated `pkS` with no earlier generation producing `pkS`. -/
  slotPub : Bool

/-- Initial reduction state. -/
def BakeRedState.init : BakeRedState t :=
  ⟨⟨none, []⟩, [], none, [], none, false, false, 0, [], false, none, none, none, none, [], [], [],
    false⟩

/-- Initial reduction state for `bakeOdhRed₅` and `bakeOdhRed₆` after epoch `0` is installed in
`st0`. -/
def BakeRedState.initOdh [DecidableEq t.Pub] (targetEp : ℕ) (bpub : t.Pub)
    (st0 : ReceiverPrekeyStore t) : BakeRedState t :=
  { BakeRedState.init with
    signedSpks := bakeSignedPubs st0
    epPub := decide (targetEp = 0) && decide (bpub ∈ bakeSignedPubs st0) }

/-- Update reduction state after installing epoch `ep` with signed EC prekey public key
`spkPub`. -/
def BakeRedState.afterSpkGen [DecidableEq t.Pub] (st : BakeRedState t)
    (targetEp : ℕ) (bpub : t.Pub) (ep : ℕ) (spkPub : t.Pub) : BakeRedState t :=
  let hitAlice := match st.aliceSpk with
    | some spkA => decide (spkPub = spkA)
    | none => false
  { st with
    signedSpks := st.signedSpks ++ [spkPub]
    spkCollAfterAlice := st.spkCollAfterAlice || hitAlice
    epPub := st.epPub ||
      (decide (ep = targetEp) && decide (spkPub = bpub) && decide (bpub ∉ st.signedSpks)) }

/-- Challenge-stage signed EC prekey public-key collision event: either two challenge-stage epochs
share a signed EC public key, or an epoch rotation after Alice's step hits her accepted signed
prekey public key. -/
def bakeSpkCollCh {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.Pub] [DecidableEq Msg]
    {prm : UAKE.UParams t} {H : BakeHooks t Msg C (ReceiverPrekeyStore t) η τ n}
    (envCh : BakeEnv (bakeSim prm H)) (st : BakeRedState t) : Bool :=
  !decide (bakeSignedPubs envCh.store).Nodup || st.spkCollAfterAlice

/-- Two-stage signed EC prekey public-key collision event. -/
def bakeSpkColl {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.Pub] [DecidableEq Msg]
    {prm : UAKE.UParams t} {H : BakeHooks t Msg C (ReceiverPrekeyStore t) η τ n}
    (envCh : BakeEnv (bakeSim prm H)) (st : BakeRedState t) : Bool :=
  !decide (bakeSignedPubs envCh.store).Nodup || st.spkCollAfterAlice

/-- Update reduction state after a fresh Kyber key generation event producing `pk`. -/
def BakeRedState.afterKyberGen [DecidableEq t.PK] (st : BakeRedState t)
    (slot : ℕ) (pkS pk : t.PK) : BakeRedState t :=
  let hitAlice := match st.log.alice with
    | some rec => decide (pk = rec.pk)
    | none => false
  { st with
    kyberGens := st.kyberGens + 1
    published := st.published ++ [pk]
    collAfterAlice := st.collAfterAlice || hitAlice
    slotPub := st.slotPub ||
      (decide (st.kyberGens = slot) && decide (pk = pkS) && decide (pkS ∉ st.published)) }

/-- Challenge-stage Kyber public-key collision event. -/
def bakeCollCh {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.PK] [DecidableEq Msg]
    {prm : UAKE.UParams t} {H : BakeHooks t Msg C (ReceiverPrekeyStore t) η τ n}
    (envCh : BakeEnv (bakeSim prm H)) (st : BakeRedState t) : Bool :=
  !decide (bakeKyberPubs envCh.store).Nodup || st.collAfterAlice

/-- Two-stage Kyber public-key collision event. -/
def bakeColl {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.PK] [DecidableEq Msg]
    {prm : UAKE.UParams t} {H : BakeHooks t Msg C (ReceiverPrekeyStore t) η τ n}
    (envCh : BakeEnv (bakeSim prm H)) (st : BakeRedState t) : Bool :=
  !decide (bakeKyberPubs envCh.store).Nodup || st.collAfterAlice

/-! ### Oracle query shorthands over `StateT (BakeRedState t)` -/

private def bSignQ (m : t.Bytes) :
    StateT (BakeRedState t) (OracleComp (UAKE.SigSpec t)) (Ans t t.Sig) :=
  liftM (query (m := OracleComp (UAKE.SigSpec t)) (spec := UAKE.SigSpec t) (Sum.inr (Sum.inl m)))

private def bAgreeQ (Y : t.Pub) :
    StateT (BakeRedState t) (OracleComp (UAKE.SigSpec t)) (Ans t t.Bytes) :=
  liftM (query (m := OracleComp (UAKE.SigSpec t)) (spec := UAKE.SigSpec t) (Sum.inr (Sum.inr Y)))

private def bOdhDeriveQ (T : UAKE.GTemplate t) :
    StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t)) (UAKE.GODHOut t) :=
  liftM (query (m := OracleComp (UAKE.GODHSpec t)) (spec := UAKE.GODHSpec t) (Sum.inr (Sum.inl T)))

private def bOdhChalQ (c : UAKE.GChallenge t) :
    StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t)) (Option (UAKE.GChalOut t)) :=
  liftM (query (m := OracleComp (UAKE.GODHSpec t)) (spec := UAKE.GODHSpec t) (Sum.inr (Sum.inr c)))

private def bCcaDecQ (ct : t.CT) :
    StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t)) (UAKE.GDecOut t) :=
  liftM (query (m := OracleComp (UAKE.GCCASpec t)) (spec := UAKE.GCCASpec t) (Sum.inr (Sum.inl ct)))

private def bCcaChalQ :
    StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t)) (Option (EC t × t.CT × t.Bytes)) :=
  liftM (query (m := OracleComp (UAKE.GCCASpec t)) (spec := UAKE.GCCASpec t) (Sum.inr (Sum.inr ())))

private def bPrfQ (x : UAKE.GIn t) :
    StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t)) (Option (Keys t)) :=
  liftM (query (m := OracleComp (UAKE.GPRFSpec t)) (spec := UAKE.GPRFSpec t) (Sum.inr x))

private def bAeEncQ (ad : t.Pub × t.Pub × t.PK) (m : Msg) :
    StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C)) C :=
  liftM (query (m := OracleComp (UAKE.AESpec t Msg C)) (spec := UAKE.AESpec t Msg C)
    (Sum.inr (Sum.inl (ad, m))))

private def bAeDecQ (ad : t.Pub × t.Pub × t.PK) (c : C) :
    StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C)) (Option Msg) :=
  liftM (query (m := OracleComp (UAKE.AESpec t Msg C)) (spec := UAKE.AESpec t Msg C)
    (Sum.inr (Sum.inr (ad, c))))

/-! ### Helper: generic Kyber-slot-planting openT for CCA and PRF reductions -/

/-- Shared `openT` implementation for guessing reductions (`bakeCcaRed` and `bakePrfRed`):
draws `(pkS, skS)` on fresh Kyber generation event `slot`, and draws from `o.pqKeys` otherwise;
reuses cached per-epoch last-resort keys without incrementing `kyberGens`. -/
private def plantedOpen {ι : Type} {spec : OracleSpec ι}
    [DecidableEq t.Id] [DecidableEq t.PK]
    (o : Ops t) (alloc : IdAlloc t) (pkS : t.PK) (skS : t.SK) (slot : ℕ)
    (ik : EC t) (kind : UAKE.PrekeyKind) (hasOPK : Bool) (store : ReceiverPrekeyStore t) :
    StateT (BakeRedState t) (OracleComp (unifSpec + spec))
      (Option (Bundle t × Unit) × ReceiverPrekeyStore t) := do
  match store.currentEpochRecord with
  | none => pure (none, store)
  | some epRec =>
    match epRec.spkSig with
    | .error _ => pure (none, store)
    | .ok σspk =>
      match kind with
      | .oneTime =>
        match alloc.allocKyber store.nextKyberIdx with
        | none => pure (none, store)
        | some kid =>
          if hasOPK && (alloc.allocOpk store.nextOpkIdx).isNone then
            pure (none, store)
          else do
            let (opkRes, st1) ←
              liftM (drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK store : ProbComp _)
            match opkRes with
            | none => pure (none, store)
            | some opk? => do
                let rst ← get
                let pq : PQ t ←
                  if rst.kyberGens = slot then pure (pkS, skS)
                  else liftM (o.pqKeys : ProbComp (PQ t))
                let σpqAns ← liftM (o.sign ik.2 (o.encodePQ pq.1) : ProbComp (Ans t t.Sig))
                modify fun s => s.afterKyberGen slot pkS pq.1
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
                    pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
                | .error _ => pure (none, st2)
      | .lastResort =>
        match epRec.lastResort with
        | some none => pure (none, store)
        | some (some (_, _, .error _)) => pure (none, store)
        | some (some (kid, pq, .ok σpq)) => do
            let (opkRes, st1) ←
              liftM (drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK store : ProbComp _)
            match opkRes with
            | none => pure (none, store)
            | some opk? =>
                let st2 : ReceiverPrekeyStore t :=
                  { st1 with
                    epochs := updateEpochRecord st1.epochs epRec.epoch fun r =>
                      { r with nextSlot := r.nextSlot + 1 } }
                pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
        | none =>
          match alloc.allocKyber store.nextKyberIdx with
          | none =>
              let st' : ReceiverPrekeyStore t :=
                { store with
                  epochs := updateEpochRecord store.epochs epRec.epoch fun r =>
                    { r with lastResort := some none } }
              pure (none, st')
          | some kid =>
            if hasOPK && (alloc.allocOpk store.nextOpkIdx).isNone then
              pure (none, store)
            else do
              let (opkRes, st1) ←
                liftM (drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK store : ProbComp _)
              match opkRes with
              | none => pure (none, store)
              | some opk? => do
                  let rst ← get
                  let pq : PQ t ←
                    if rst.kyberGens = slot then pure (pkS, skS)
                    else liftM (o.pqKeys : ProbComp (PQ t))
                  let σpqAns ← liftM (o.sign ik.2 (o.encodePQ pq.1) : ProbComp (Ans t t.Sig))
                  modify fun s => s.afterKyberGen slot pkS pq.1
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
                      pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
                  | .error _ => pure (none, st2)

/-! ### 1. Immediate-stop joint signature reduction `bakeSigRed` -/

/-- Hooks for the immediate-stop joint signature reduction `bakeSigRed`. Once `forged.isSome`,
subsequent hooks short-circuit without issuing additional signing or agreement queries. -/
def bakeSigHooks [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (notion : UAKE.Notion)
    (uk : UAKE.AliceLT t Msg) (ikB : EC t) (st0 : ReceiverPrekeyStore t) :
    BakeHooks t Msg C (ReceiverPrekeyStore t) Unit (KM t)
      (StateT (BakeRedState t) (OracleComp (UAKE.SigSpec t))) where
  setup := pure (uk, ikB, st0)
  rotateT _ store := do
    let rst ← get
    if rst.forged.isSome then pure (store.currentEpoch, store)
    else
      match alloc.allocSpk store.nextSpkIdx with
      | none => pure (store.currentEpoch, store)
      | some spkId => do
          let spk ← liftM (o.ecKeys : ProbComp (EC t))
          let enc := o.encodeEC spk.1
          let σspk ← bSignQ enc
          modify fun s => { s with signedMsgs := s.signedMsgs ++ [enc] }
          let newEp := store.nextSpkIdx
          let epRec : EpochRecord t := ⟨newEp, spkId, spk, σspk, none, 0⟩
          let entry : SignedPreKeyEntry t := ⟨newEp, spkId, spk, σspk⟩
          pure (newEp,
            { store with
              currentEpoch := newEp
              nextSpkIdx := store.nextSpkIdx + 1
              epochs := store.epochs ++ [epRec]
              signedKeys := store.signedKeys ++ [entry] })
  openT ik kind hasOPK store := do
    let rst ← get
    if rst.forged.isSome then pure (none, store)
    else
      match store.currentEpochRecord with
      | none => pure (none, store)
      | some epRec =>
        match epRec.spkSig with
        | .error _ => pure (none, store)
        | .ok σspk =>
          match kind with
          | .oneTime =>
            match alloc.allocKyber store.nextKyberIdx with
            | none => pure (none, store)
            | some kid =>
              if hasOPK && (alloc.allocOpk store.nextOpkIdx).isNone then
                pure (none, store)
              else do
                let (opkRes, st1) ←
                  liftM (drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK store :
                    ProbComp _)
                match opkRes with
                | none => pure (none, store)
                | some opk? => do
                    let pq ← liftM (o.pqKeys : ProbComp (PQ t))
                    let enc := o.encodePQ pq.1
                    let σpqAns ← bSignQ enc
                    modify fun s => { s with signedMsgs := s.signedMsgs ++ [enc] }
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
                        pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
                    | .error _ => pure (none, st2)
          | .lastResort =>
            match epRec.lastResort with
            | some none => pure (none, store)
            | some (some (_, _, .error _)) => pure (none, store)
            | some (some (kid, pq, .ok σpq)) => do
                let (opkRes, st1) ←
                  liftM (drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK store :
                    ProbComp _)
                match opkRes with
                | none => pure (none, store)
                | some opk? =>
                    let st2 : ReceiverPrekeyStore t :=
                      { st1 with
                        epochs := updateEpochRecord st1.epochs epRec.epoch fun r =>
                          { r with nextSlot := r.nextSlot + 1 } }
                    pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
            | none =>
              match alloc.allocKyber store.nextKyberIdx with
              | none =>
                  let st' : ReceiverPrekeyStore t :=
                    { store with
                      epochs := updateEpochRecord store.epochs epRec.epoch fun r =>
                        { r with lastResort := some none } }
                  pure (none, st')
              | some kid =>
                if hasOPK && (alloc.allocOpk store.nextOpkIdx).isNone then
                  pure (none, store)
                else do
                  let (opkRes, st1) ←
                    liftM (drawOptionalOPK o alloc epRec.epoch epRec.nextSlot hasOPK store :
                      ProbComp _)
                  match opkRes with
                  | none => pure (none, store)
                  | some opk? => do
                      let pq ← liftM (o.pqKeys : ProbComp (PQ t))
                      let enc := o.encodePQ pq.1
                      let σpqAns ← bSignQ enc
                      modify fun s => { s with signedMsgs := s.signedMsgs ++ [enc] }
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
                          pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
                      | .error _ => pure (none, st2)
  bobKeys ik _ w store := do
    let rst ← get
    if rst.forged.isSome then pure none
    else
      match bakeBobPrefix o prm ik store w with
      | .ok (some p) => do
          let o' := UAKE.loggedOps o (decide (notion = .kem)) rst.log p.kyber.1
          let d₂ ← bAgreeQ p.base
          match UAKE.bobCoreWith o' p d₂ with
          | .ok (keys, km) => pure (some (⟨p, keys⟩, km))
          | .error _ => pure none
      | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobAcceptAndEnc _ w k ad m store :=
    match store.markAccepted w with
    | none => pure none
    | some store' => do
        let c' ← liftM (ae.encrypt k.pqr ad m : ProbComp C)
        pure (some (c', store'))
  alice uk' B := do
    let rst ← get
    if rst.forged.isSome then pure none
    else do
      let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
      match UAKE.aliceAccept o prm uk' B key enc with
      | some (av, rec) => do
          let encSpk := o.encodeEC B.signed
          let encPq := o.encodePQ B.kyber
          let newForged : Option (t.Bytes × Ans t t.Sig) :=
            if encSpk ∉ rst.signedMsgs then some (encSpk, .ok B.signedSig)
            else if encPq ∉ rst.signedMsgs then some (encPq, .ok B.kyberSig)
            else none
          modify fun s =>
            { s with
              log := { s.log with alice := some rec }
              forged := s.forged.orElse fun _ => newForged }
          pure (some (av, enc, rec.km))
      | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m : ProbComp C)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- Immediate-stop joint signature reduction `bakeSigRed`. On a run with no forgery, it outputs
`(o.encodeEC spk0.1, σspk0)`, whose message was already queried to the signing oracle at setup,
so its forgery probability on any non-forging adversary (including an idle adversary) is `0`. -/
def bakeSigRed [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg} (notion : UAKE.Notion)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    SignatureAlg.JointAdversary (UAKE.sigOf o) o.agree where
  main pk := do
    let dummy ← (o.ecKeys : ProbComp (EC t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let spk0 ← (o.ecKeys : ProbComp (EC t))
    let enc0 := o.encodeEC spk0.1
    let σspk0 ← query (m := OracleComp (UAKE.SigSpec t)) (spec := UAKE.SigSpec t)
      (Sum.inr (Sum.inl enc0))
    let st0 : ReceiverPrekeyStore t :=
      match alloc.allocSpk 0 with
      | none => ReceiverPrekeyStore.empty
      | some spkId =>
          { currentEpoch := 0
            nextSpkIdx := 1
            nextKyberIdx := 0
            nextOpkIdx := 0
            epochs := [⟨0, spkId, spk0, σspk0, none, 0⟩]
            signedKeys := [⟨0, spkId, spk0, σspk0⟩]
            kyberKeys := []
            oneTimeECKeys := []
            usedReplays := [] }
    let uk : UAKE.AliceLT t Msg := ⟨ikA, pk, msg⟩
    let ikB : EC t := (pk, dummy.2)
    let H := bakeSigHooks o ae prm alloc notion uk ikB st0
    let (_, rst) ←
      (bakeSimChallenge (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.SigSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.SigSpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.SigSpec t))))
        A.reindex).run { BakeRedState.init with signedMsgs := [enc0] }
    pure (rst.forged.getD (enc0, σspk0))

/-! ### 2–3. Epoch-indexed `GenODH` reductions `bakeOdhRed₅` and `bakeOdhRed₆` -/

/-- Hooks for `bakeOdhRed₅` and `bakeOdhRed₆`. The game's public key `bpub` is planted at epoch
index `targetEp`. Responder derivations route by epoch index (`entry.epoch = targetEp` uses
`.agreeB` slots; other epochs use `.lit` slots computed with their own private keys), keeping every
derivation in the common challenge refusal and prior-query log. Alice's challenge trigger requires
`B.signed = bpub` and `rst.epPub` (the target epoch was published without an earlier SPK collision
on `bpub`), and every accepted SPK is logged in `aliceSpk` for post-Alice collision detection. -/
def bakeOdhHooks [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (bpub : t.Pub) (dummyPriv : t.Priv) (targetEp : ℕ)
    (uk : UAKE.AliceLT t Msg) (ikB : EC t) (st0 : ReceiverPrekeyStore t) :
    BakeHooks t Msg C (ReceiverPrekeyStore t) Unit Bool
      (StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t))) where
  setup := pure (uk, ikB, st0)
  rotateT ik store :=
    match alloc.allocSpk store.nextSpkIdx with
    | none => pure (store.currentEpoch, store)
    | some spkId => do
        let newEp := store.nextSpkIdx
        let spk : EC t ←
          if newEp = targetEp then pure (bpub, dummyPriv)
          else liftM (o.ecKeys : ProbComp (EC t))
        let σspk ← liftM (o.sign ik.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
        modify fun s => s.afterSpkGen targetEp bpub newEp spk.1
        let epRec : EpochRecord t := ⟨newEp, spkId, spk, σspk, none, 0⟩
        let entry : SignedPreKeyEntry t := ⟨newEp, spkId, spk, σspk⟩
        pure (newEp,
          { store with
            currentEpoch := newEp
            nextSpkIdx := store.nextSpkIdx + 1
            epochs := store.epochs ++ [epRec]
            signedKeys := store.signedKeys ++ [entry] })
  openT ik kind hasOPK store := do
    let (b?, store') ← liftM (bakeOpen o alloc ik kind hasOPK store : ProbComp _)
    pure (b?.map fun B => (B, ()), store')
  bobKeys ik _ w store :=
    match bakeBobPrefix o prm ik store w with
    | .ok (some p) =>
        if o.canonical p.base then
          match o.agree p.identity.2 p.base, p.one.mapM (fun k => o.agree k.2 p.base),
              o.decaps p.kyber.2 p.ct with
          | .ok d₂, .ok d₄, .ok ss =>
              let isTargetEp := match store.lookupSigned w.signedId with
                | some e => decide (e.epoch = targetEp)
                | none => false
              if isTargetEp then do
                match ← bOdhDeriveQ ⟨.agreeB p.remote, .lit d₂, .agreeB p.base, d₄.map .lit, ss⟩
                with
                | .err => pure none
                | .refused => do
                    let rst ← get
                    match rst.chalKeys with
                    | some k => pure (some (⟨p, k⟩, true))
                    | none => pure none
                | .ok k => pure (some (⟨p, k⟩, false))
              else
                match o.agree p.signed.2 p.remote, o.agree p.signed.2 p.base with
                | .ok d₁, .ok d₃ => do
                    match ← bOdhDeriveQ ⟨.lit d₁, .lit d₂, .lit d₃, d₄.map .lit, ss⟩ with
                    | .err => pure none
                    | .refused => do
                        let rst ← get
                        match rst.chalKeys with
                        | some k => pure (some (⟨p, k⟩, true))
                        | none => pure none
                    | .ok k => pure (some (⟨p, k⟩, false))
                | _, _ => pure none
          | _, _, _ => pure none
        else pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobAcceptAndEnc _ w k ad m store :=
    match store.markAccepted w with
    | none => pure none
    | some store' => do
        let c' ← liftM (ae.encrypt k.pqr ad m : ProbComp C)
        pure (some (c', store'))
  alice uk' B := do
    let rst ← get
    let real : StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t))
        (Option (AView t × Ans t (t.Bytes × t.CT) × Bool)) := do
      let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
      match UAKE.aliceTry o prm uk' B key enc with
      | .ok av => do
          modify fun s => { s with aliceSpk := some av.params.signed }
          pure (some (av, enc, true))
      | .error _ => pure none
    if UAKE.aliceEligible o prm uk' B && decide (B.signed = bpub) && rst.epPub then
      match o.agree uk'.ik.2 B.signed with
      | .ok d₁ => do
          match ← bOdhChalQ ⟨B.kyber, d₁, B.identity, B.one⟩ with
          | none => pure none
          | some r => do
              modify fun s => { s with chalKeys := some r.keys, aliceSpk := some B.signed }
              match UAKE.aliceTry { o with derive := fun _ _ _ _ _ => .ok r.keys } prm uk' B
                  (.ok (r.apub, uk'.ik.2)) (.ok (r.ss, r.ct)) with
              | .ok av => pure (some (av, .ok (r.ss, r.ct), true))
              | .error _ => pure none
      | .error _ => real
    else real
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m : ProbComp C)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- Helper initializing epoch `0` for `bakeOdhRed₅` / `bakeOdhRed₆`. -/
private def bakeOdhInit (o : Ops t) (alloc : IdAlloc t) (msg : Msg)
    (bpub : t.Pub) (targetEp : ℕ) :
    ProbComp (UAKE.AliceLT t Msg × EC t × t.Priv × ReceiverPrekeyStore t) := do
  let dummy ← o.ecKeys
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk0 : EC t ← if targetEp = 0 then pure (bpub, dummy.2) else o.ecKeys
  let σspk0 ← o.sign ikB.2 (o.encodeEC spk0.1)
  let st0 : ReceiverPrekeyStore t :=
    match alloc.allocSpk 0 with
    | none => ReceiverPrekeyStore.empty
    | some spkId =>
        { currentEpoch := 0
          nextSpkIdx := 1
          nextKyberIdx := 0
          nextOpkIdx := 0
          epochs := [⟨0, spkId, spk0, σspk0, none, 0⟩]
          signedKeys := [⟨0, spkId, spk0, σspk0⟩]
          kyberKeys := []
          oneTimeECKeys := []
          usedReplays := [] }
  pure (⟨ikA, ikB.1, msg⟩, ikB, dummy.2, st0)

/-- Challenge-stage `GenODH` reduction `bakeOdhRed₅`, guessing uniformly over `0 .. epochs - 1`.
Outputs a forgery only on gated runs (`rst.chalKeys.isSome`) with no signature bad event and no
challenge-stage signed-prekey collision. -/
def bakeOdhRed₅ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (epochs : ℕ) :
    UAKE.GenODHAdversary o where
  run bpub := do
    if epochs = 0 then pure false else do
    let targetEp ← ((fun i => i.val) <$> $[0..epochs - 1] : ProbComp ℕ)
    let (uk, ikB, dummyPriv, st0) ← (bakeOdhInit o alloc msg bpub targetEp : ProbComp _)
    let H := bakeOdhHooks o ae prm alloc bpub dummyPriv targetEp uk ikB st0
    let ((cr, envCh, _), rst) ←
      (bakeSimChallenge (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GODHSpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t))))
        A.reindex).run (BakeRedState.initOdh targetEp bpub st0)
    let G := rst.chalKeys.isSome
    pure (G && bakeSimForge (bakeTagPartnering prm H) cr envCh &&
      !(bakeSigBad envCh || bakeSpkCollCh envCh rst))

/-- Two-stage `GenODH` reduction `bakeOdhRed₆`, guessing uniformly over `0 .. epochs - 1`.
Outputs `false` when the target epoch gate did not fire, a fair coin on `bakeSigBad` or
`bakeSpkColl`, and the distinguishing outcome otherwise. -/
def bakeOdhRed₆ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (epochs : ℕ) :
    UAKE.GenODHAdversary o where
  run bpub := do
    if epochs = 0 then pure false else do
    let targetEp ← ((fun i => i.val) <$> $[0..epochs - 1] : ProbComp ℕ)
    let (uk, ikB, dummyPriv, st0) ← (bakeOdhInit o alloc msg bpub targetEp : ProbComp _)
    let H := bakeOdhHooks o ae prm alloc bpub dummyPriv targetEp uk ikB st0
    let (r, rst) ←
      (bakeSimRun (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GODHSpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GODHSpec t))))
        A.reindex).run (BakeRedState.initOdh targetEp bpub st0)
    let G := rst.chalKeys.isSome
    let coin ← ($ᵗ Bool : ProbComp Bool)
    pure (if !G then false
      else if bakeSigBad r.envCh || bakeSpkColl r.envCh rst then coin
      else bakeSimOutcome (bakeTagPartnering prm H) r true coin)

/-! ### 4–5. `GenINDCCA` reductions `bakeCcaRed₅` and `bakeCcaRed₆` -/

/-- Hooks for `bakeCcaRed₅` and `bakeCcaRed₆`. Fresh Kyber generation event `slot` plants
`(pkS, skS)`; responder decapsulation routes to `ccaDecQ` whenever the resolved Kyber public key
equals `pkS`. -/
def bakeCcaHooks [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (pkS : t.PK) (skS : t.SK) (slot : ℕ)
    (uk : UAKE.AliceLT t Msg) (ikB : EC t) (st0 : ReceiverPrekeyStore t) :
    BakeHooks t Msg C (ReceiverPrekeyStore t) Unit (KM t)
      (StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t))) where
  setup := pure (uk, ikB, st0)
  rotateT ik store := liftM (bakeRotate o alloc ik store : ProbComp _)
  openT ik kind hasOPK store := plantedOpen o alloc pkS skS slot ik kind hasOPK store
  bobKeys ik _ w store :=
    match bakeBobPrefix o prm ik store w with
    | .ok (some p) => do
        let rst ← get
        let ss? : Ans t t.Bytes ←
          if p.kyber.1 = pkS then do
            match ← bCcaDecQ p.ct with
            | .refused => pure (match rst.chalSS with
                | some k => .ok k
                | none => .error o.badBase)
            | .ans r => pure r
          else pure ((UAKE.loggedOps o true rst.log p.kyber.1).decaps p.kyber.2 p.ct)
        match bobCore { o with decaps := fun _ _ => ss? } p with
        | .ok (keys, km) => pure (some (⟨p, keys⟩, km))
        | .error _ => pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobAcceptAndEnc _ w k ad m store :=
    match store.markAccepted w with
    | none => pure none
    | some store' => do
        let c' ← liftM (ae.encrypt k.pqr ad m : ProbComp C)
        pure (some (c', store'))
  alice uk' B := do
    let rst ← get
    if UAKE.aliceEligible o prm uk' B && decide (B.kyber = pkS) && rst.slotPub then
      match ← bCcaChalQ with
      | some (a, ct, k) =>
          match UAKE.aliceTry o prm uk' B (.ok a) (.ok (k, ct)) with
          | .ok av =>
              match (aliceCore o av.params (.ok (k, ct))).1 with
              | .ok (_, _, km) => do
                  modify fun s =>
                    { s with
                      log := { s.log with alice := some ⟨pkS, ct, k, aliceAD av, km⟩ }
                      chalSS := some k }
                  pure (some (av, .ok (k, ct), km))
              | .error _ => pure none
          | .error _ => pure none
      | none => pure none
    else do
      let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
      match UAKE.aliceAccept o prm uk' B key enc with
      | some (av, rec) => do
          modify fun s => { s with log := { s.log with alice := some rec } }
          pure (some (av, enc, rec.km))
      | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m : ProbComp C)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- Challenge-stage `GenINDCCA` reduction `bakeCcaRed₅`, guessing uniformly over
`0 .. slots - 1`. -/
def bakeCcaRed₅ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (slots : ℕ) :
    UAKE.GenCCAAdversary o where
  run pkS := do
    if slots = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..slots - 1] : ProbComp ℕ)
    let skS := (← (o.pqKeys : ProbComp (PQ t))).2
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakeCcaHooks o ae prm alloc pkS skS slot uk ikB st0
    let ((cr, envCh, _), rst) ←
      (bakeSimChallenge (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GCCASpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t))))
        A.reindex).run BakeRedState.init
    let G := rst.chalSS.isSome
    pure (G && bakeSimForge (bakeTagPartnering prm H) cr envCh &&
      !(bakeSigBad envCh || bakeCollCh envCh rst))

/-- Two-stage `GenINDCCA` reduction `bakeCcaRed₆`, guessing uniformly over `0 .. slots - 1`. -/
def bakeCcaRed₆ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (slots : ℕ) :
    UAKE.GenCCAAdversary o where
  run pkS := do
    if slots = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..slots - 1] : ProbComp ℕ)
    let skS := (← (o.pqKeys : ProbComp (PQ t))).2
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakeCcaHooks o ae prm alloc pkS skS slot uk ikB st0
    let (r, rst) ←
      (bakeSimRun (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GCCASpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GCCASpec t))))
        A.reindex).run BakeRedState.init
    let G := rst.chalSS.isSome
    let coin ← ($ᵗ Bool : ProbComp Bool)
    pure (if !G then false
      else if bakeSigBad r.envCh || bakeColl r.envCh rst then coin
      else bakeSimOutcome (bakeTagPartnering prm H) r true coin)

/-! ### 6–8. `GenPRF` reductions `bakePrfRed₅`, `bakePrfRed₆`, and `bakePrfHitRed` -/

/-- Hooks for `bakePrfRed₅`, `bakePrfRed₆`, and `bakePrfHitRed`. -/
def bakePrfHooks [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (pkS : t.PK) (skS : t.SK) (slot : ℕ)
    (uk : UAKE.AliceLT t Msg) (ikB : EC t) (st0 : ReceiverPrekeyStore t) :
    BakeHooks t Msg C (ReceiverPrekeyStore t) Unit (UAKE.GIn t × Bool)
      (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))) where
  setup := pure (uk, ikB, st0)
  rotateT ik store := liftM (bakeRotate o alloc ik store : ProbComp _)
  openT ik kind hasOPK store := plantedOpen o alloc pkS skS slot ik kind hasOPK store
  bobKeys ik _ w store :=
    match bakeBobPrefix o prm ik store w with
    | .ok (some p) => do
        let rst ← get
        let tagRec : Option (UAKE.AliceRec t) := match rst.dhA, rst.log.alice with
          | some _, some rec => if p.kyber.1 = rec.pk ∧ p.ct = rec.ct then some rec else none
          | _, _ => none
        match tagRec with
        | some _ =>
            match UAKE.bobDH o p with
            | .ok dB => do
                modify fun s => { s with queried := s.queried ++ [dB] }
                match ← bPrfQ dB with
                | some ks => pure (some (⟨p, ks⟩, (dB, true)))
                | none => pure none
            | .error _ => pure none
        | none => do
            let ss? := (UAKE.loggedOps o true rst.log p.kyber.1).decaps p.kyber.2 p.ct
            if p.kyber.1 = pkS then
              match ss? with
              | .ok v => modify fun s => { s with hits := s.hits ++ [v] }
              | .error _ => pure ()
            match bobCore { o with decaps := fun _ _ => ss? } p with
            | .ok (keys, km) => pure (some (⟨p, keys⟩, (UAKE.dhPart km, false)))
            | .error _ => pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobAcceptAndEnc _ w k ad m store :=
    match store.markAccepted w with
    | none => pure none
    | some store' => do
        let c' ← liftM (ae.encrypt k.pqr ad m : ProbComp C)
        pure (some (c', store'))
  alice uk' B := do
    let rst ← get
    if UAKE.aliceEligible o prm uk' B && decide (B.kyber = pkS) && rst.slotPub then do
      let (key, enc) ← liftM (o.aliceDraw pkS : ProbComp _)
      match key, enc with
      | .ok a, .ok (ss, ct) =>
          match UAKE.aliceDH o uk' B a with
          | .ok dA => do
              modify fun s => { s with queried := s.queried ++ [dA] }
              match ← bPrfQ dA with
              | some ks =>
                  match UAKE.aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B
                      key enc with
                  | .ok av => do
                      modify fun s =>
                        { s with
                          log := { s.log with
                            alice := some ⟨pkS, ct, ss, aliceAD av,
                              (dA.1, dA.2.1, dA.2.2.1, dA.2.2.2, ss)⟩ }
                          dhA := some dA }
                      pure (some (av, enc, (dA, true)))
                  | .error _ => pure none
              | none => pure none
          | .error _ => pure none
      | _, _ => pure none
    else do
      let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
      match UAKE.aliceAccept o prm uk' B key enc with
      | some (av, rec) => do
          modify fun s => { s with log := { s.log with alice := some rec } }
          pure (some (av, enc, (UAKE.dhPart rec.km, false)))
      | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m : ProbComp C)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- Challenge-stage `GenPRF` reduction `bakePrfRed₅`, guessing uniformly over `0 .. slots - 1`. -/
def bakePrfRed₅ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (slots : ℕ) :
    UAKE.GenPRFAdversary o where
  run := do
    if slots = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..slots - 1] : ProbComp ℕ)
    let (pkS, skS) ← (o.pqKeys : ProbComp (PQ t))
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakePrfHooks o ae prm alloc pkS skS slot uk ikB st0
    let ((cr, envCh, _), rst) ←
      (bakeSimChallenge (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GPRFSpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))))
        A.reindex).run BakeRedState.init
    let G := rst.dhA.isSome
    pure (G && bakeSimForge (bakeTagPartnering prm H) cr envCh &&
      !(bakeSigBad envCh || bakeCollCh envCh rst))

/-- Two-stage `GenPRF` reduction `bakePrfRed₆`, guessing uniformly over `0 .. slots - 1`. -/
def bakePrfRed₆ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (slots : ℕ) :
    UAKE.GenPRFAdversary o where
  run := do
    if slots = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..slots - 1] : ProbComp ℕ)
    let (pkS, skS) ← (o.pqKeys : ProbComp (PQ t))
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakePrfHooks o ae prm alloc pkS skS slot uk ikB st0
    let (r, rst) ←
      (bakeSimRun (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GPRFSpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))))
        A.reindex).run BakeRedState.init
    let G := rst.dhA.isSome
    let coin ← ($ᵗ Bool : ProbComp Bool)
    pure (if !G then false
      else if bakeSigBad r.envCh || bakeColl r.envCh rst then coin
      else bakeSimOutcome (bakeTagPartnering prm H) r true coin)

open Classical in
/-- `GenPRF` hit reduction `bakePrfHitRed`, guessing uniformly over `0 .. slots - 1`. Skips its
final `prfQ` query and returns `false` when `slots = 0` or no target attempt occurred. -/
def bakePrfHitRed [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg}
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (slots : ℕ) :
    UAKE.GenPRFAdversary o where
  run := do
    if slots = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..slots - 1] : ProbComp ℕ)
    let (pkS, skS) ← (o.pqKeys : ProbComp (PQ t))
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakePrfHooks o ae prm alloc pkS skS slot uk ikB st0
    let (_, rst) ←
      (bakeSimRun (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.GPRFSpec t)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.GPRFSpec t))))
        A.reindex).run BakeRedState.init
    if !rst.dhA.isSome then pure false else do
    let x := freshIn rst.queried
    let y ← query (m := OracleComp (UAKE.GPRFSpec t)) (spec := UAKE.GPRFSpec t) (Sum.inr x)
    pure (match y with
      | some k => rst.hits.any fun v => decide (o.derive x.1 x.2.1 x.2.2.1 x.2.2.2 v = .ok k)
      | none => false)

/-! ### 9–10. `AEAD.INT_CTXT_D` reductions `bakeAeRed₅` and `bakeAeRed₆` -/

/-- Hooks for `bakeAeRed₅` (`chainRole = false`) and `bakeAeRed₆` (`chainRole = true`). -/
def bakeAeHooks [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (notion : UAKE.Notion) (chainRole : Bool)
    (dummyKey : t.Key) (uk : UAKE.AliceLT t Msg) (ikB : EC t) (st0 : ReceiverPrekeyStore t) :
    BakeHooks t Msg C (ReceiverPrekeyStore t) Unit Bool
      (StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C))) :=
  let hkeys : ProbComp (Keys t) := do
    let r ← $ᵗ t.Key
    let x ← $ᵗ t.Key
    pure (if chainRole then ⟨r, dummyKey, 0, x⟩ else ⟨r, x, 0, dummyKey⟩)
  { setup := pure (uk, ikB, st0)
    rotateT := fun ik store => do
      let (ep, store') ← liftM (bakeRotate o alloc ik store : ProbComp _)
      modify fun s => { s with signedSpks := bakeSignedPubs store' }
      pure (ep, store')
    openT := fun ik kind hasOPK store => do
      let (b?, store') ← liftM (bakeOpen o alloc ik kind hasOPK store : ProbComp _)
      modify fun s => { s with published := bakeKyberPubs store' }
      pure (b?.map fun B => (B, ()), store')
    bobKeys := fun ik _ w store =>
      match notion with
      | .dh =>
          match bakeBobTry o prm ik store w with
          | .ok (some bv) =>
              match bobCore o bv.params with
              | .ok (_, km) => do
                  let rst ← get
                  match rst.chalKeys with
                  | some ks =>
                      if rst.chalKm = some km then pure (some ({ bv with keys := ks }, true))
                      else pure (some (bv, false))
                  | none => pure (some (bv, false))
              | .error _ => pure none
          | _ => pure none
      | .kem => do
          let rst ← get
          let logged : StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C))
              (Option (BView t × Bool)) :=
            match bakeBobPrefix o prm ik store w with
            | .ok (some p) =>
                let o' := UAKE.loggedOps o true rst.log p.kyber.1
                match bobCore o' p with
                | .ok (keys, _) => pure (some (⟨p, keys⟩, false))
                | .error _ => pure none
            | _ => pure none
          match rst.dhA, rst.log.alice, bakeBobPrefix o prm ik store w with
          | some dA, some rec, .ok (some p) =>
              if p.kyber.1 = rec.pk ∧ p.ct = rec.ct then
                match UAKE.bobDH o p with
                | .ok dB =>
                    match rst.chalKeys with
                    | some ks =>
                        if dB = dA then pure (some (⟨p, ks⟩, true))
                        else
                          match rst.table.lookup dB with
                          | some k => pure (some (⟨p, k⟩, false))
                          | none => do
                              let k ← liftM (UAKE.keysDist t : ProbComp (Keys t))
                              modify fun s => { s with table := s.table ++ [(dB, k)] }
                              pure (some (⟨p, k⟩, false))
                    | none =>
                        match rst.table.lookup dB with
                        | some k => pure (some (⟨p, k⟩, false))
                        | none => do
                            let k ← liftM (UAKE.keysDist t : ProbComp (Keys t))
                            modify fun s => { s with table := s.table ++ [(dB, k)] }
                            pure (some (⟨p, k⟩, false))
                | .error _ => pure none
              else logged
          | _, _, _ => logged
    bobDec := fun g k ad c =>
      if chainRole && g then bAeDecQ ad c else pure (ae.decrypt k.chain ad c)
    bobAcceptAndEnc := fun g w k ad m store =>
      match store.markAccepted w with
      | none => pure none
      | some store' => do
          let c' ←
            if !chainRole && g then bAeEncQ ad m
            else liftM (ae.encrypt k.pqr ad m : ProbComp C)
          pure (some (c', store'))
    alice := fun uk' B => do
      let rst ← get
      match notion with
      | .dh =>
          if UAKE.aliceEligible o prm uk' B && decide (B.signed ∈ rst.signedSpks) then do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match UAKE.aliceTry o prm uk' B key enc with
            | .ok av =>
                match (aliceCore o av.params enc).1 with
                | .ok (_, _, km) => do
                    let ks ← liftM hkeys
                    modify fun s => { s with chalKm := some km, chalKeys := some ks }
                    pure (some ({ av with keys := ks }, enc, true))
                | .error _ => pure none
            | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match UAKE.aliceTry o prm uk' B key enc with
            | .ok av => pure (some (av, enc, false))
            | .error _ => pure none
      | .kem =>
          if UAKE.aliceEligible o prm uk' B && decide (B.kyber ∈ rst.published) then do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match UAKE.aliceAccept o prm uk' B key enc, key with
            | some (av, rec), .ok a =>
                match UAKE.aliceDH o uk' B a with
                | .ok dA => do
                    let ks ← liftM hkeys
                    modify fun s =>
                      { s with
                        dhA := some dA
                        chalKeys := some ks
                        log := { s.log with alice := some rec } }
                    pure (some ({ av with keys := ks }, enc, true))
                | .error _ => pure none
            | _, _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match UAKE.aliceAccept o prm uk' B key enc with
            | some (av, rec) => do
                modify fun s => { s with log := { s.log with alice := some rec } }
                pure (some (av, enc, false))
            | none => pure none
    aliceEnc := fun g k ad m =>
      if chainRole && g then bAeEncQ ad m else liftM (ae.encrypt k.chain ad m : ProbComp C)
    aliceDec := fun g k ad c =>
      if !chainRole && g then bAeDecQ ad c else pure (ae.decrypt k.pqr ad c) }

/-- Challenge-stage `AEAD.INT_CTXT_D` reduction `bakeAeRed₅`, keyed by Alice's post-quantum
ratchet key. -/
def bakeAeRed₅ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg} (notion : UAKE.Notion)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    AEAD.INT_CTXT_D_Adversary ae where
  run := do
    let dummyKey ← ($ᵗ t.Key : ProbComp t.Key)
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakeAeHooks o ae prm alloc notion false dummyKey uk ikB st0
    let _ ←
      (bakeSimChallenge (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.AESpec t Msg C)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C))))
        A.reindex).run { BakeRedState.init with signedSpks := bakeSignedPubs st0 }
    pure ()

/-- Two-stage `AEAD.INT_CTXT_D` reduction `bakeAeRed₆`, keyed by Alice's chain key. -/
def bakeAeRed₆ [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    {o : Ops t} {ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C}
    {prm : UAKE.UParams t} {alloc : IdAlloc t} {msg : Msg} (notion : UAKE.Notion)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    AEAD.INT_CTXT_D_Adversary ae where
  run := do
    let dummyKey ← ($ᵗ t.Key : ProbComp t.Key)
    let (uk, ikB, st0) ← (bakeSetup o alloc msg : ProbComp _)
    let H := bakeAeHooks o ae prm alloc notion true dummyKey uk ikB st0
    let _ ←
      (bakeSimRun (proto := bakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (UAKE.AESpec t Msg C)) _
        ProbCompLift.ofMonadLift (StateT (BakeRedState t) (OracleComp (UAKE.AESpec t Msg C))))
        A.reindex).run { BakeRedState.init with signedSpks := bakeSignedPubs st0 }
    pure ()

end

end Protocols.Models.PQXDHGen.BAKE
