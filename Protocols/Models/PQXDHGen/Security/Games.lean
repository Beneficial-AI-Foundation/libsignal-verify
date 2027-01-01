/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.Models.PQXDHGen.Security.Partnering
import Protocols.Models.PQXDHGen.Security.Premises

/-!
# The logged experiment and the bad events

`uakeLogged` is the scheme of the model over `StateT (UAKELog t) ProbComp`. It keeps two records:
- when Alice computes her keys, the record of her attempt (`AliceRec`);
- while she has no record, the key material that each session of Bob passed to the derivation.

With `ideal = true`, Bob's decapsulation of Alice's ciphertext under her Kyber key returns her
secret. This updates `decaps` in `o` and passes the updated record to the unchanged `bobStep`.
Both parties store their key material as their tag, and `loggedPartnering` compares the stored
associated data and key material.

`simRun` runs the steps of `PartneredExp` and returns the final environments of both stages.
`simOutcome` scores a run as `PartneredExp` does. `simRun`, `simChallenge` and `simOutcome` adapt
the experiment and finalization of `AKE.UAKE.PartneredExp` and `finalizePartnered`, which follow
`Exp` and `finalize` of Galois Inc.

There are four bad events:
- `sigBad`: Alice's accepted bundle has a signed prekey that is not Bob's, or a Kyber key that no
  session of Bob published by the end of the challenge stage;
- `coll`: for one-time keys, two sessions of the challenge stage publish the same Kyber key, or a
  session that opens after Alice's step holds her Kyber key;
- `preHit`: Alice's key material was evaluated by a session of Bob before she computed her keys;
- `decapsErr`: some key pair of Bob with Alice's Kyber public key does not decapsulate her
  ciphertext to her secret.

The good experiment replaces the outcome by a fair coin on the coin events of the notion: `sigBad`
or `preHit` for the Diffie-Hellman notion, and `sigBad` or `coll` for the post-quantum notion.
`decapsErr` is not a coin event. `badProb` is the probability of the union of the bad events of the
notion, including `decapsErr` for the post-quantum notion. The forgery and indistinguishability
experiments split the good experiment at a win without a partner.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- The record of Alice's accepted attempt: her Kyber key, ciphertext, secret, associated data
and key material. -/
structure AliceRec (t : Types) where
  /-- Alice's Kyber public key. -/
  pk : t.PK
  /-- Alice's Kyber ciphertext. -/
  ct : t.CT
  /-- Alice's Kyber secret. -/
  ss : t.Bytes
  /-- Alice's associated data. -/
  ad : t.Pub × t.Pub × t.PK
  /-- Alice's key material. -/
  km : KM t

/-- The log of the logged experiment: Alice's record, and the key material of Bob's sessions
while Alice has no record. -/
structure UAKELog (t : Types) where
  /-- Alice's record, set once she computes her keys. -/
  alice : Option (AliceRec t)
  /-- The key material of Bob's sessions while Alice has no record. -/
  pre : List (KM t)

/-- The notion of a bound: Diffie-Hellman or post-quantum. -/
inductive Notion
  | dh
  | pq
  deriving DecidableEq

/-- The operations `o` with the decapsulation on `(rec.pk, rec.ct)` for the Kyber public key
`pk` replaced by Alice's secret. -/
def substDecaps [DecidableEq t.PK] [DecidableEq t.CT] (o : Ops t) (rec : AliceRec t)
    (pk : t.PK) : Ops t :=
  { o with decaps := fun sk ct =>
      if pk = rec.pk ∧ ct = rec.ct then .ok rec.ss else o.decaps sk ct }

/-- The operations of a session with Kyber public key `pk`: with `ideal` and Alice's record,
`substDecaps`; otherwise `o`. -/
def loggedOps [DecidableEq t.PK] [DecidableEq t.CT] (o : Ops t) (ideal : Bool)
    (log : UAKELog t) (pk : t.PK) : Ops t :=
  match ideal, log.alice with
  | true, some rec => substDecaps o rec pk
  | _, _ => o

/-- Alice's accepted view and record for the draws `key` and `enc`, or `none`. -/
def aliceAccept [DecidableEq t.Pub] (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg)
    (B : Bundle t) (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) :
    Option (AView t × AliceRec t) :=
  match aliceTry o prm uk B key enc, enc with
  | .ok av, .ok (ss, ct) =>
      match (aliceCore o av.params enc).1 with
      | .ok (_, _, km) => some (av, ⟨av.params.kyber, ct, ss, aliceAD av, km⟩)
      | .error _ => none
  | _, _ => none

/-- Bob's view and key material on Alice's message, under `loggedOps`. -/
def loggedBob [DecidableEq t.PK] [DecidableEq t.CT] (o : Ops t) (prm : UParams t)
    (ideal : Bool) (log : UAKELog t) (tk : BobLT t) (s : BobSession t) (w : Wire t) :
    Option (BView t × KM t) :=
  let o' := loggedOps o ideal log s.pq.1
  match bobTry o' prm tk s w with
  | .ok (some bv) =>
      match bobCore o' bv.params with
      | .ok (_, km) => some (bv, km)
      | .error _ => none
  | _ => none

/-- The hooks of the logged experiment. -/
def loggedHooks [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (ideal : Bool) :
    Hooks t Msg C Unit (KM t) (StateT (UAKELog t) ProbComp) where
  setup := liftM (uakeSetup o msg kind)
  openT tk := liftM ((fun s? => s?.map fun s => (s, ())) <$> openDraw o hasOPK kind tk)
  bobKeys tk s _ w := do
    let log ← get
    match loggedBob o prm ideal log tk s w with
    | some (bv, km) => do
        if log.alice.isNone then set { log with pre := log.pre ++ [km] }
        pure (some (bv, km))
    | none => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk B := do
    let (key, enc) ← liftM (o.aliceDraw B.kyber)
    match aliceAccept o prm uk B key enc with
    | some (av, rec) => do
        modify fun log => { log with alice := some rec }
        pure (some (av, enc, rec.km))
    | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The logged scheme. -/
abbrev uakeLogged [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (ideal : Bool) :
    AKE.UAKE.Scheme (StateT (UAKELog t) ProbComp) t.Key (AliceLT t Msg) (BobLT t) (UMsg t C) :=
  uakeSim prm (loggedHooks o ae prm msg hasOPK kind ideal)

/-- Tag partnering: Alice and a session of Bob are partners when both are done with equal tags
and equal associated data. -/
def tagPartnering {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq Msg] (prm : UParams t)
    (H : Hooks t Msg C η τ n) : AKE.UAKE.Partnering (uakeSim prm H) where
  partner sa sb := ∃ uk av enc tk s h bv g,
    (sa : AliceState t Msg τ) = .done uk av enc g ∧
    (sb : BobState t η τ) = .done tk s h bv g ∧ aliceAD av = bobAD bv

/-- The partnering of the logged scheme: equal stored key material and associated data. -/
abbrev loggedPartnering [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (ideal : Bool) :
    AKE.UAKE.Partnering (uakeLogged o ae prm msg hasOPK kind ideal) :=
  tagPartnering prm (loggedHooks o ae prm msg hasOPK kind ideal)

/-- One run of the steps of `PartneredExp`: the challenge result, the environment after the
challenge stage, Bob's long-term input, the environment after the key-distinguishing stage,
the challenge bit and the guess. -/
structure SimRun {m : Type → Type} {K UK TK W : Type} (proto : AKE.UAKE.Scheme m K UK TK W) where
  /-- The challenge result. -/
  cr : AKE.UAKE.ChallengeResult proto
  /-- The environment after the challenge stage. -/
  envCh : AKE.UAKE.Env proto
  /-- Bob's long-term input. -/
  tk : TK
  /-- The environment after the key-distinguishing stage. -/
  envPo : AKE.UAKE.Env proto
  /-- The challenge bit. -/
  b : Bool
  /-- The adversary's guess. -/
  guess : Bool

/-- Runs setup, draws the challenge bit, runs the challenge stage, draws the replacement key, and
runs the key-distinguishing stage, keeping both environments. -/
def simRun {m : Type → Type} [Monad m] {K UK TK W : Type} [SampleableType K]
    (lift : ProbCompLift m) {proto : AKE.UAKE.Scheme m K UK TK W}
    (A : AKE.UAKE.Adversary proto) : m (SimRun proto) := do
  let (uk, tk) ← proto.setup
  let b ← lift.liftProbComp ($ᵗ Bool)
  let (cr, aSt, envCh, tk') ← AKE.UAKE.challengeSession lift A uk tk
  let K1 ← if cr.K0.isNone then pure none else some <$> lift.liftProbComp ($ᵗ K)
  let Kb := if b then K1 else cr.K0
  let (guess, envPo) ← (simulateQ (AKE.UAKE.oracleImpl lift proto tk') (A.post aSt Kb)).run
    { envCh with challengeDone := true }
  pure ⟨cr, envCh, tk', envPo, b, guess⟩

/-- Runs setup and the challenge stage only. -/
def simChallenge {m : Type → Type} [Monad m] {K UK TK W : Type} (lift : ProbCompLift m)
    {proto : AKE.UAKE.Scheme m K UK TK W} (A : AKE.UAKE.Adversary proto) :
    m (AKE.UAKE.ChallengeResult proto × AKE.UAKE.Env proto × TK) := do
  let (uk, tk) ← proto.setup
  let (cr, _, envCh, tk') ← AKE.UAKE.challengeSession lift A uk tk
  pure (cr, envCh, tk')

open Classical in
/-- Alice accepted with no partner that accepted no later. -/
def simForge {m : Type → Type} {K UK TK W : Type} {proto : AKE.UAKE.Scheme m K UK TK W}
    (π : AKE.UAKE.Partnering proto) (cr : AKE.UAKE.ChallengeResult proto)
    (envCh : AKE.UAKE.Env proto) : Bool :=
  cr.K0.isSome &&
    !decide (AKE.UAKE.authPartnered π envCh.challenge.state cr.challengeTr envCh.tSessions)

open Classical in
/-- The outcome of a run as in `PartneredExp`, with `coin` for every coin flip, and `coin`
in place of an outright win when `forgeCoin` holds. -/
def simOutcome {m : Type → Type} {K UK TK W : Type} {proto : AKE.UAKE.Scheme m K UK TK W}
    (π : AKE.UAKE.Partnering proto) (r : SimRun proto) (forgeCoin coin : Bool) : Bool :=
  let rev := decide (AKE.UAKE.revealedPartnered π r.envPo.challenge.state r.envPo.tSessions)
  if r.cr.K0.isNone then (if rev then coin else r.guess == r.b)
  else if simForge π r.cr r.envCh then (if forgeCoin then coin else true)
  else (if rev then coin else r.guess == r.b)

/-- The Kyber key pair of a live session of Bob. -/
def bobPair {η τ : Type} : BobState t η τ → Option (PQ t)
  | .dead => none
  | .awaiting _ s _ => some s.pq
  | .done _ s _ _ _ => some s.pq

/-- Alice's view once she has computed her keys. -/
def aliceView {τ : Type} : AliceState t Msg τ → Option (AView t)
  | .start _ => none
  | .sent _ av _ _ => some av
  | .done _ av _ _ => some av

/-- The clock of the first entry of a transcript. -/
def startTime {W : Type} (tr : AKE.UAKE.Transcript W) : Option ℕ :=
  tr.entries.head?.map Prod.snd

/-- The Kyber public keys of the live sessions of Bob. -/
def sessionKybers {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq Msg] {prm : UParams t}
    {H : Hooks t Msg C η τ n} (env : AKE.UAKE.Env (uakeSim prm H)) : List t.PK :=
  env.tSessions.filterMap fun ts => (bobPair (ts.state : BobState t η τ)).map Prod.fst

/-- Bob published `pk`: the last-resort key, or one of the keys `pks` of his sessions. -/
def kyberPublished [DecidableEq t.PK] (kind : PrekeyKind) (tk : BobLT t) (pks : List t.PK)
    (pk : t.PK) : Bool :=
  match kind with
  | .lastResort => tk.lr.any fun x => decide (x.1.1 = pk)
  | .oneTime => decide (pk ∈ pks)

/-- Alice's accepted bundle is not honest: its signed prekey is not Bob's, or Bob did not
publish its Kyber key by the time of `env`. -/
def sigBad {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.Pub] [DecidableEq t.PK]
    [DecidableEq Msg] {prm : UParams t} {H : Hooks t Msg C η τ n} (kind : PrekeyKind)
    (tk : BobLT t) (env : AKE.UAKE.Env (uakeSim prm H)) : Bool :=
  match aliceView (env.challenge.state : AliceState t Msg τ) with
  | none => false
  | some av => !(decide (av.params.signed = tk.spk.1) &&
      kyberPublished kind tk (sessionKybers env) av.params.kyber)

/-- A session of Bob that opened after Alice's accepted step holds her Kyber key. -/
def predicted {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.PK] [DecidableEq Msg]
    {prm : UParams t} {H : Hooks t Msg C η τ n} (env : AKE.UAKE.Env (uakeSim prm H)) : Bool :=
  match aliceView (env.challenge.state : AliceState t Msg τ),
      startTime env.challenge.transcript with
  | some av, some ta => env.tSessions.any fun ts =>
      ((bobPair (ts.state : BobState t η τ)).any fun pq => decide (pq.1 = av.params.kyber)) &&
      (startTime ts.transcript).any fun tb => decide (ta < tb)
  | _, _ => false

/-- The collision event of the challenge stage, for one-time keys. -/
def collCh {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.PK] [DecidableEq Msg]
    {prm : UParams t} {H : Hooks t Msg C η τ n} (kind : PrekeyKind)
    (envCh : AKE.UAKE.Env (uakeSim prm H)) : Bool :=
  decide (kind = .oneTime) && (!decide (sessionKybers envCh).Nodup || predicted envCh)

/-- The collision event over both stages, for one-time keys. -/
def coll {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.PK] [DecidableEq Msg]
    {prm : UParams t} {H : Hooks t Msg C η τ n} (kind : PrekeyKind)
    (envCh envPo : AKE.UAKE.Env (uakeSim prm H)) : Bool :=
  decide (kind = .oneTime) && (!decide (sessionKybers envCh).Nodup || predicted envPo)

/-- Alice's key material was evaluated by a session of Bob before she computed her keys. -/
def preHit [DecidableEq t.Bytes] (log : UAKELog t) : Bool :=
  match log.alice with
  | some rec => decide (rec.km ∈ log.pre)
  | none => false

/-- A key pair of Bob with Alice's Kyber public key does not decapsulate her ciphertext to her
secret. -/
def decapsErr {η τ : Type} {n : Type → Type} [Monad n] [DecidableEq t.PK] [DecidableEq t.Bytes]
    [DecidableEq Msg] {prm : UParams t} {H : Hooks t Msg C η τ n} (o : Ops t) (tk : BobLT t)
    (envPo : AKE.UAKE.Env (uakeSim prm H)) (log : UAKELog t) : Bool :=
  match log.alice with
  | none => false
  | some rec =>
      ((tk.lr.map Prod.fst).toList ++
          envPo.tSessions.filterMap fun ts => bobPair (ts.state : BobState t η τ)).any
        fun pq => decide (pq.1 = rec.pk) && (match o.decaps pq.2 rec.ct with
          | .ok ss => !decide (ss = rec.ss)
          | .error _ => true)

/-- The logged run of the notion: `ideal` is `true` for the post-quantum notion. -/
def loggedRun [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    ProbComp (SimRun (uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq))) × UAKELog t) :=
  (simRun (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
    (⟨A.State, A.challenge, A.post⟩ :
      AKE.UAKE.Adversary (uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq))))).run
    ⟨none, []⟩

/-- The good experiment: the outcome of the logged run, replaced by a fair coin on the coin
events of the notion. -/
def goodExp [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ProbComp Bool := do
  let (r, log) ← loggedRun o ae prm msg hasOPK kind notion A
  let coin ← $ᵗ Bool
  let bad := match notion with
    | .dh => sigBad kind r.tk r.envCh || preHit log
    | .pq => sigBad kind r.tk r.envCh || coll kind r.envCh r.envPo
  pure (if bad then coin
    else simOutcome (loggedPartnering o ae prm msg hasOPK kind (decide (notion = .pq)))
      r false coin)

/-- The indistinguishability experiment: the good experiment with a win without a partner also
replaced by the coin. -/
def indistGoodExp [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ProbComp Bool := do
  let (r, log) ← loggedRun o ae prm msg hasOPK kind notion A
  let coin ← $ᵗ Bool
  let bad := match notion with
    | .dh => sigBad kind r.tk r.envCh || preHit log
    | .pq => sigBad kind r.tk r.envCh || coll kind r.envCh r.envPo
  pure (if bad then coin
    else simOutcome (loggedPartnering o ae prm msg hasOPK kind (decide (notion = .pq)))
      r true coin)

/-- The forgery experiment: in the challenge stage of the logged run, Alice accepts with no
partner that accepted no later, and no coin event of the challenge stage holds. -/
def forgeGoodExp [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ProbComp Bool := do
  let ((cr, envCh, tk), log) ←
    (simChallenge (proto := uakeLogged o ae prm msg hasOPK kind (decide (notion = .pq)))
      (ProbCompLift.ofMonadLift (StateT (UAKELog t) ProbComp))
      ⟨A.State, A.challenge, A.post⟩).run ⟨none, []⟩
  pure (simForge (loggedPartnering o ae prm msg hasOPK kind (decide (notion = .pq))) cr envCh &&
    !(match notion with
      | .dh => sigBad kind tk envCh || preHit log
      | .pq => sigBad kind tk envCh || collCh kind envCh))

/-- The advantage in the good experiment. -/
def goodAdvantage [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  |(Pr{let b ← goodExp o ae prm msg hasOPK kind notion A}[b = true]).toReal - 1 / 2|

/-- The advantage in the indistinguishability experiment. -/
def indistGoodAdvantage [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  |(Pr{let b ← indistGoodExp o ae prm msg hasOPK kind notion A}[b = true]).toReal - 1 / 2|

/-- The forgery probability. -/
def forgeGoodProb [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  (Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind notion A}[b = true]).toReal

/-- The probability of the union of the bad events of the notion in the logged run. -/
def badProb [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  (Pr{let x ← loggedRun o ae prm msg hasOPK kind notion A}[(match notion with
    | .dh => sigBad kind x.1.tk x.1.envCh || preHit x.2
    | .pq => sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo ||
        decapsErr o x.1.tk x.1.envPo x.2) = true]).toReal

/-- The probability of `sigBad` in the logged run of the notion. -/
def sigBadProb [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  (Pr{let x ← loggedRun o ae prm msg hasOPK kind notion A}[
    sigBad kind x.1.tk x.1.envCh = true]).toReal

/-- The probability of `preHit` without `sigBad` in the Diffie-Hellman logged run. -/
def preHitProb [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  (Pr{let x ← loggedRun o ae prm msg hasOPK kind .dh A}[
    (preHit x.2 && !sigBad kind x.1.tk x.1.envCh) = true]).toReal

/-- The probability of `coll` in the post-quantum logged run. -/
def collProb [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  (Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A}[
    coll kind x.1.envCh x.1.envPo = true]).toReal

/-- The probability of `decapsErr` without `sigBad` or `coll` in the post-quantum logged
run. -/
def decapsErrProb [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : ℝ :=
  (Pr{let x ← loggedRun o ae prm msg hasOPK kind .pq A}[
    (decapsErr o x.1.tk x.1.envPo x.2 &&
      !(sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo)) = true]).toReal

/-- Preferred spelling for `Notion.pq`: the KEM-route bound (classical adversaries only). -/
@[match_pattern] abbrev Notion.kem : Notion := .pq

attribute [deprecated Notion.kem (since := "2026-12-29")] Notion.pq

end

end Protocols.Models.PQXDHGen.UAKE
