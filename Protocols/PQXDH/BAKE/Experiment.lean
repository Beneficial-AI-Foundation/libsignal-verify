/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Experiment
import Protocols.Models.PQXDHGen.BAKE.Construction

/-!
# Code-side BAKE experiment over extracted PQXDH caller steps

This file defines the code-side BAKE scheme `bakeCodeScheme`, its finite-capacity `U32` ID
allocator `codeIdAlloc`, its partnering relation `bakeCodePartnering`, its experiment
`bakeCodeExp` / `bakeCodeExpWithEnv`, its advantage `bakeCodeAdvantage`, and the fitting-message
predicate `SendsFittingBakeCodeMessages`.

`bakeCodeScheme` instantiates `Protocols.Models.PQXDHGen.BAKE.bakeSim` in the monad
`BakeCodeM Rand := StateT (BakeCodeShared Rand) (RustOracleComp unifSpec)` with threaded store
`BakeCodeStore`, which pairs the logical `ReceiverPrekeyStore codeTypes` with the extracted
prekey records built at generation time:

* Alice's generator state `gen : Rand` is initialized from `P.coins` at the start of
  `bakeCodeExpWithEnv` and updated to the state returned by `Protocols.PQXDH.aliceStep` on every
  returned path (including rejected steps), matching `uakeCode`.
* Bob's prekeys live in the persistent store `BakeCodeStore`. Signed prekeys and per-epoch
  records are generated at setup and on `rotateEpoch`, one-time EC and one-time Kyber prekeys are
  generated on `openT`, and each epoch's last-resort Kyber prekey is generated lazily on the
  first `openT .lastResort` in that epoch and reused for later `.lastResort` openings of the same
  epoch. Prior epochs stay live on rotation.
* `bakeCodeStores` serves `Protocols.PQXDH.bobStep` only live keys from `BakeCodeStore`:
  consumed one-time Kyber and one-time EC prekeys are absent from `lookupLiveKyber` /
  `lookupLiveOPK` and return the corresponding invalid-prekey error.
* Replay checking (`canAccept`) is read-only in `bobKeys` after `Protocols.PQXDH.bobStep`, and
  atomic check-and-mark (`markAccepted`) runs in `bobAcceptAndEnc` after `P.aead.decrypt`
  succeeds. Rejected steps leave `BakeCodeStore` unchanged.

## Production Rust differences

The persistent store models the atomic check-and-mark policy rather than extracting the
asynchronous orchestration of `message_decrypt_prekey`
(`rust/protocol/src/session_management.rs:207-291`). The main gaps between `bakeCodeScheme` and
production Rust are:

* **Non-transactional storage writes.** After decryption succeeds, production performs up to four
  sequential async store updates (`save_identity`, then conditionally `mark_kyber_pre_key_used`,
  then conditionally `remove_pre_key`, then `store_session`), rather than one atomic state
  transition.
* **Storage-backend concurrency.** Production exposes async trait methods without a global lock
  serializing concurrent `process_prekey` calls against one store.
* **`KyberPreKeyStore` policy: trait guidance, backend behaviour, and model.** The
  `KyberPreKeyStore` trait does not distinguish one-time from last-resort Kyber prekeys and
  enforces no deletion or replay policy. Its `mark_kyber_pre_key_used` doc comment states the
  intended policy: delete a one-time prekey once used, and keep a last-resort prekey but reject
  a repeated `(kyber_id, signed_id, base_key)` combination. Production calls
  `mark_kyber_pre_key_used` only when the processed message names a Kyber prekey, after
  `save_identity`. In the in-memory backend `InMemKyberPreKeyStore`, marking a key used removes
  no record from `kyber_pre_keys` and rejects a repeated triple for every Kyber ID through
  `base_keys_seen`, so on use it treats every Kyber prekey as last-resort. Replacement under a
  reused ID is covered below and in `Protocols/CONTRACTS.md`, section 25. `bakeCodeScheme` tracks
  key kinds explicitly and, in one atomic step on acceptance, marks a used one-time Kyber prekey
  consumed (later lookups fail, as after deletion) and logs the accepted triple for both kinds.
* **Client-side prekey-ID allocation.** libsignal allocates no prekey IDs; the store traits
  specify `save_*` as setting the entry for an ID (in-memory backends such as
  `InMemKyberPreKeyStore` overwrite existing entries on duplicate IDs via `HashMap::insert`),
  whereas `bakeCodeScheme` enforces injective finite-capacity allocation (`codeIdAlloc` fails
  closed once `2 ^ 32` signed or Kyber/one-time IDs are exhausted).
* **Fresh `SessionRecord` per step.** Every call to `Protocols.PQXDH.bobStep` runs on a fresh
  `SessionRecord`, omitting the 40-state session archive and session-promotion path.
* **Replay check timing.** Production leaves the Kyber replay check to the backend's
  `mark_kyber_pre_key_used` (the trait doc comment asks for it on last-resort prekeys), which
  runs after decryption and after `save_identity`. `bakeCodeScheme` checks `canAccept` read-only
  before inner decryption and records the triple atomically after decryption succeeds.
* **Independent last-resort rotation.** Production can rotate last-resort Kyber prekeys
  independently of signed EC prekeys, whereas `bakeCodeScheme` binds each lazy last-resort key
  to its signed-prekey epoch.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT)
open Protocols.Models.PQXDHGen.BAKE (IdAlloc PrekeyOrigin SignedPreKeyEntry KyberPreKeyEntry
  OneTimeECEntry EpochRecord ReceiverPrekeyStore BakeHooks BakeBobState BakeScheme BakeAdversary
  BakePartnering BakeEnv bakeSim bakeInitiator bakePartnering bakeBundle updateEpochRecord)

namespace Protocols.PQXDH.BAKE

noncomputable section

open scoped Protocols.PQXDH

/-- Explicit `DecidableEq` projection for `codeTypes.Id` (`U32`). -/
instance : DecidableEq codeTypes.Id := inferInstanceAs (DecidableEq U32)

/-- Inject `Fin (2 ^ 32)` into `codeTypes.Id` (`U32`) via `U32.ofNatCore`. -/
def u32Id : Fin (2 ^ 32) ↪ codeTypes.Id where
  toFun i := U32.ofNatCore i.val i.isLt
  inj' i j h := Fin.ext (by
    have hv := congrArg UScalar.val h
    simpa [U32.ofNatCore_val_eq] using hv)

/-- Finite-capacity `U32` ID allocator for `codeTypes` (`2 ^ 32` signed-prekey IDs and `2 ^ 32`
Kyber / one-time EC prekey IDs), failing closed on capacity exhaustion. -/
def codeIdAlloc : IdAlloc codeTypes where
  spkCap := 2 ^ 32
  keyCap := 2 ^ 32
  spkId := u32Id
  kyberId := u32Id
  opkId := u32Id

variable {Rand Msg C IdC IdK : Type}

/-- Shared generator state threaded across Alice's attempts in the code-side BAKE scheme. -/
structure BakeCodeShared (Rand : Type) where
  /-- Alice's current generator state. -/
  gen : Rand

/-- Extracted prekey record tables paired with `ReceiverPrekeyStore codeTypes`. -/
structure BakeCodeRecords where
  /-- Extracted signed-prekey records indexed by ID. -/
  signed : List (codeTypes.Id × state.signed_prekey.SignedPreKeyRecord)
  /-- Extracted Kyber-prekey records indexed by ID. -/
  kyber : List (codeTypes.Id × state.kyber_prekey.KyberPreKeyRecord)
  /-- Extracted one-time EC prekey records indexed by ID. -/
  one : List (codeTypes.Id × state.prekey.PreKeyRecord)

/-- Persistent responder store for the code-side BAKE scheme: the logical `ReceiverPrekeyStore`
together with the extracted prekey records built on generation. -/
structure BakeCodeStore where
  /-- Logical BAKE persistent store (epochs, live prekeys, replay table). -/
  store : ReceiverPrekeyStore codeTypes
  /-- Extracted prekey records backing `Protocols.PQXDH.bobStep`. -/
  records : BakeCodeRecords

/-- The monad of the code-side BAKE scheme: Alice's generator state over
`RustOracleComp unifSpec`. -/
abbrev BakeCodeM (Rand : Type) : Type → Type :=
  StateT (BakeCodeShared Rand) (RustOracleComp unifSpec)

/-- Lifting public randomness from `ProbComp` into `BakeCodeM Rand`. -/
def bakeCodeLift (Rand : Type) : ProbCompLift (BakeCodeM Rand) :=
  letI : MonadLiftT ProbComp (BakeCodeM Rand) :=
    instMonadLiftTOfMonadLift ProbComp (RustOracleComp unifSpec) _
  ProbCompLift.ofMonadLift (BakeCodeM Rand)

/-- Empty byte slice fallback used only when building an extracted record for a failed signing
result (never accepted by `openT`). -/
private def emptySigSlice : Slice U8 :=
  Slice.from [] (by simp)

/-- Extract the signature bytes from an `Ans`, falling back to `emptySigSlice` on error. -/
private def sigBytesOrEmpty : Ans codeTypes (Slice U8) → Slice U8
  | .ok σ => σ
  | .error _ => emptySigSlice

/-- Build `BobStores` from the persistent `BakeCodeStore`, serving only keys that are currently
live in `s.store` and present in `s.records`. -/
def bakeCodeStores (ik : EC codeTypes) (s : BakeCodeStore) : BobStores where
  identityKeyPair := .Ok (identityKeyPairOf ⟨ik.1, ik.2⟩)
  signedPreKey i :=
    match s.store.lookupSigned i, s.records.signed.find? fun p => p.1 == i with
    | some _, some (_, r) => .Ok r
    | _, _ => .Err .InvalidSignedPreKeyId
  kyberPreKey i :=
    match s.store.lookupLiveKyber i, s.records.kyber.find? fun p => p.1 == i with
    | some _, some (_, r) => .Ok r
    | _, _ => .Err .InvalidKyberPreKeyId
  preKey i :=
    match s.store.lookupLiveOPK i, s.records.one.find? fun p => p.1 == i with
    | some _, some (_, r) => .Ok r
    | _, _ => .Err .InvalidPreKeyId

/-- Conditionally generate and store an extracted one-time EC prekey for `(epoch, slot)`. -/
private def codeDrawOptionalOPK (P : Params Rand Msg C IdC IdK) (cc : CodeConsts)
    (epoch slot : ℕ) (hasOPK : Bool) (st : BakeCodeStore) :
    RustOracleComp unifSpec (Option (Option (codeTypes.Id × EC codeTypes)) × BakeCodeStore) := do
  let _ := cc
  if !hasOPK then
    pure (some none, st)
  else
    match codeIdAlloc.allocOpk st.store.nextOpkIdx with
    | none => pure (none, st)
    | some oid => do
        let opk ← codeGenKey P
        let opr ← liftResult (state.prekey.PreKeyRecord.new oid ⟨opk.1, opk.2⟩)
        let entry : OneTimeECEntry codeTypes := ⟨epoch, slot, oid, opk, false⟩
        let st' : BakeCodeStore :=
          { store :=
              { st.store with
                nextOpkIdx := st.store.nextOpkIdx + 1
                oneTimeECKeys := st.store.oneTimeECKeys ++ [entry] }
            records := { st.records with one := st.records.one ++ [(oid, opr)] } }
        pure (some (some (oid, opk)), st')

/-- Setup for `bakeCodeScheme`: generates Alice's and Bob's identity key pairs and epoch-0 signed
prekey using `codeGenKey P`, signs the signed prekey via `codeSignAns P`, and constructs the
initial `BakeCodeStore`. -/
def bakeCodeSetup (P : Params Rand Msg C IdC IdK) (msg : Msg) (cc : CodeConsts) :
    RustOracleComp unifSpec (AliceLT codeTypes Msg × EC codeTypes × BakeCodeStore) := do
  let ikA ← codeGenKey P
  let ikB ← codeGenKey P
  match codeIdAlloc.allocSpk 0 with
  | none =>
      pure (⟨ikA, ikB.1, msg⟩, ikB, ⟨ReceiverPrekeyStore.empty, ⟨[], [], []⟩⟩)
  | some sid => do
      let spk ← codeGenKey P
      let spkBytes ← encodeEC spk.1
      let σspk ← codeSignAns P ikB.2 spkBytes
      let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
        state.signedRecordInst sid cc.tsS ⟨spk.1, spk.2⟩ (sigBytesOrEmpty σspk))
      let ep0 : EpochRecord codeTypes := ⟨0, sid, spk, σspk, none, 0⟩
      let st0 : ReceiverPrekeyStore codeTypes :=
        { currentEpoch := 0
          nextSpkIdx := 1
          nextKyberIdx := 0
          nextOpkIdx := 0
          signedKeys := [⟨0, sid, spk, σspk⟩]
          kyberKeys := []
          oneTimeECKeys := []
          epochs := [ep0]
          usedReplays := [] }
      pure (⟨ikA, ikB.1, msg⟩, ikB, ⟨st0, ⟨[(sid, spr)], [], []⟩⟩)

/-- Rotate Bob's signed-prekey epoch in `BakeCodeStore`, failing closed on ID exhaustion and
retaining prior epochs live. -/
def bakeCodeRotate (P : Params Rand Msg C IdC IdK) (cc : CodeConsts) (ik : EC codeTypes)
    (st : BakeCodeStore) : RustOracleComp unifSpec (ℕ × BakeCodeStore) := do
  match codeIdAlloc.allocSpk st.store.nextSpkIdx with
  | none => pure (st.store.currentEpoch, st)
  | some sid => do
      let spk ← codeGenKey P
      let spkBytes ← encodeEC spk.1
      let σspk ← codeSignAns P ik.2 spkBytes
      let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
        state.signedRecordInst sid cc.tsS ⟨spk.1, spk.2⟩ (sigBytesOrEmpty σspk))
      let ep := st.store.currentEpoch + 1
      let epRec : EpochRecord codeTypes := ⟨ep, sid, spk, σspk, none, 0⟩
      let store' : ReceiverPrekeyStore codeTypes :=
        { st.store with
          currentEpoch := ep
          nextSpkIdx := st.store.nextSpkIdx + 1
          signedKeys := st.store.signedKeys ++ [⟨ep, sid, spk, σspk⟩]
          epochs := st.store.epochs ++ [epRec] }
      let records' : BakeCodeRecords :=
        { st.records with signed := st.records.signed ++ [(sid, spr)] }
      pure (ep, ⟨store', records'⟩)

/-- Open a responder prekey bundle for `(kind, hasOPK)` against `BakeCodeStore` with lazy
per-epoch last-resort allocation and fail-closed ID exhaustion. -/
def bakeCodeOpen (P : Params Rand Msg C IdC IdK) (cc : CodeConsts) (ik : EC codeTypes)
    (kind : PrekeyKind) (hasOPK : Bool) (st : BakeCodeStore) :
    RustOracleComp unifSpec (Option (Bundle codeTypes × Unit) × BakeCodeStore) := do
  match st.store.currentEpochRecord with
  | none => pure (none, st)
  | some epRec =>
    match epRec.spkSig with
    | .error _ => pure (none, st)
    | .ok σspk =>
      match kind with
      | .oneTime =>
        match codeIdAlloc.allocKyber st.store.nextKyberIdx with
        | none => pure (none, st)
        | some kid =>
          if hasOPK && (codeIdAlloc.allocOpk st.store.nextOpkIdx).isNone then
            pure (none, st)
          else do
            let (opkRes, st1) ← codeDrawOptionalOPK P cc epRec.epoch epRec.nextSlot hasOPK st
            match opkRes with
            | none => pure (none, st)
            | some opk? => do
                let kp ← (liftM P.pqKeygen : RustOracleComp unifSpec PQKeyPair)
                let pkBytes ← encodeKEM kp.public_key
                let σpqAns ← codeSignAns P ik.2 pkBytes
                let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                  state.kyberRecordInst kid cc.tsK ⟨kp.public_key, kp.secret_key⟩
                  (sigBytesOrEmpty σpqAns))
                let pq := pqRep kp
                let kEntry : KyberPreKeyEntry codeTypes :=
                  ⟨kid, .oneTime epRec.epoch epRec.nextSlot, pq, σpqAns, false⟩
                let st2 : BakeCodeStore :=
                  { store :=
                      { st1.store with
                        nextKyberIdx := st1.store.nextKyberIdx + 1
                        kyberKeys := st1.store.kyberKeys ++ [kEntry]
                        epochs := updateEpochRecord st1.store.epochs epRec.epoch fun r =>
                          { r with nextSlot := r.nextSlot + 1 } }
                    records :=
                      { st1.records with kyber := st1.records.kyber ++ [(kid, kpr)] } }
                match σpqAns with
                | .ok σpq =>
                    pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
                | .error _ => pure (none, st2)
      | .lastResort =>
        match epRec.lastResort with
        | some none => pure (none, st)
        | some (some (_, _, .error _)) => pure (none, st)
        | some (some (kid, pq, .ok σpq)) => do
            let (opkRes, st1) ← codeDrawOptionalOPK P cc epRec.epoch epRec.nextSlot hasOPK st
            match opkRes with
            | none => pure (none, st)
            | some opk? =>
                let st2 : BakeCodeStore :=
                  { st1 with
                    store :=
                      { st1.store with
                        epochs := updateEpochRecord st1.store.epochs epRec.epoch fun r =>
                          { r with nextSlot := r.nextSlot + 1 } } }
                pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
        | none =>
          match codeIdAlloc.allocKyber st.store.nextKyberIdx with
          | none =>
              let st' : BakeCodeStore :=
                { st with
                  store :=
                    { st.store with
                      epochs := updateEpochRecord st.store.epochs epRec.epoch fun r =>
                        { r with lastResort := some none } } }
              pure (none, st')
          | some kid =>
            if hasOPK && (codeIdAlloc.allocOpk st.store.nextOpkIdx).isNone then
              pure (none, st)
            else do
              let (opkRes, st1) ← codeDrawOptionalOPK P cc epRec.epoch epRec.nextSlot hasOPK st
              match opkRes with
              | none => pure (none, st)
              | some opk? => do
                  let kp ← (liftM P.pqKeygen : RustOracleComp unifSpec PQKeyPair)
                  let pkBytes ← encodeKEM kp.public_key
                  let σpqAns ← codeSignAns P ik.2 pkBytes
                  let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                    state.kyberRecordInst kid cc.tsK ⟨kp.public_key, kp.secret_key⟩
                    (sigBytesOrEmpty σpqAns))
                  let pq := pqRep kp
                  let kEntry : KyberPreKeyEntry codeTypes :=
                    ⟨kid, .lastResort epRec.epoch, pq, σpqAns, false⟩
                  let st2 : BakeCodeStore :=
                    { store :=
                        { st1.store with
                          nextKyberIdx := st1.store.nextKyberIdx + 1
                          kyberKeys := st1.store.kyberKeys ++ [kEntry]
                          epochs := updateEpochRecord st1.store.epochs epRec.epoch fun r =>
                            { r with
                              lastResort := some (some (kid, pq, σpqAns))
                              nextSlot := r.nextSlot + 1 } }
                      records :=
                        { st1.records with kyber := st1.records.kyber ++ [(kid, kpr)] } }
                  match σpqAns with
                  | .ok σpq =>
                      pure (some (bakeBundle ik.1 epRec σspk kid pq.1 σpq opk?, ()), st2)
                  | .error _ => pure (none, st2)

/-- Hooks of the code-side BAKE scheme `bakeCodeScheme`, running unmodified
`Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`. -/
def bakeCodeHooks [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (cc : CodeConsts) :
    BakeHooks codeTypes Msg C BakeCodeStore Unit Unit (BakeCodeM Rand) where
  setup := StateT.lift (bakeCodeSetup P msg cc)
  rotateT ik st := StateT.lift (bakeCodeRotate P cc ik st)
  openT ik kind hasOPK st := StateT.lift (bakeCodeOpen P cc ik kind hasOPK st)
  bobKeys ik _ w st := do
    let (res, _) ← StateT.lift (liftResult
      (Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints Rand) prm.a prm.b (.Ok true)
        (bakeCodeStores ik st) (wireFrom w) (codeOps P.withCodeKeygen).fresh))
    match res with
    | .ok (some bv) =>
        if st.store.canAccept w then pure (some (bobRep bv, ()))
        else pure none
    | _ => pure none
  bobDec _ k ad c := pure (P.aead.decrypt k.chain ad c)
  bobAcceptAndEnc _ w k ad m st :=
    match st.store.markAccepted w with
    | none => pure none
    | some store' => do
        let c' ← StateT.lift (liftM (P.aead.encrypt k.pqr ad m) : RustOracleComp unifSpec C)
        pure (some (c', { st with store := store' }))
  alice uk B := do
    let sh ← get
    let (res, r') ← StateT.lift (liftResult
      (Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
        (.Ok (decide (B.identity = uk.pin)))
        (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
        (.Ok none) (bundleFrom cc B) sh.gen))
    set { sh with gen := r' }
    match res with
    | .ok av => pure (some (aliceRep av, (codeEncaps P.cryptoRngInst B.kyber av.r₁).1, ()))
    | .error _ => pure none
  aliceEnc _ k ad m :=
    StateT.lift (liftM (P.aead.encrypt k.chain ad m) : RustOracleComp unifSpec C)
  aliceDec _ k ad c := pure (P.aead.decrypt k.pqr ad c)

/-- The code-side PQXDH BAKE scheme built from `bakeCodeHooks` via `bakeSim`. -/
def bakeCodeScheme [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (cc : CodeConsts) :
    BakeScheme (BakeCodeM Rand) Key (AliceLT codeTypes Msg) (EC codeTypes)
      (UMsg codeTypes C) :=
  bakeSim prm (bakeCodeHooks P prm msg cc)

/-- Partnering for `bakeCodeScheme`: identical `(AD, KM)` partnering to `bakePartnering` at
`codeOps P.withCodeKeygen` (both schemes share `UState = UAKE.AliceState codeTypes Msg Unit` and
`TState = BakeBobState codeTypes Unit Unit`). -/
def bakeCodePartnering [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts) :
    BakePartnering (bakeCodeScheme P prm msg cc) where
  partner sa sb :=
    (bakePartnering (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg).partner sa sb

/-- The code-side BAKE experiment returning both the winning bit and final experiment
environment. -/
def bakeCodeExpWithEnv [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    RustOracleComp unifSpec (Bool × BakeEnv (bakeCodeScheme P prm msg cc)) := do
  let R₀ ← (liftM P.coins : RustOracleComp unifSpec Rand)
  (Protocols.Models.PQXDHGen.BAKE.bakeExpWithEnv (bakeCodeLift Rand)
    (bakeCodePartnering P prm msg cc) A).run' ⟨R₀⟩

/-- The code-side BAKE experiment returning the winning bit. -/
def bakeCodeExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    RustOracleComp unifSpec Bool :=
  Prod.fst <$> bakeCodeExpWithEnv P prm msg cc A

/-- The adversary's advantage in the code-side BAKE experiment. -/
def bakeCodeAdvantage [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc)) : ℝ :=
  |(rustRuntime.evalDist (bakeCodeExp P prm msg cc A) {true}).toReal - 1 / 2|

open Classical in
/-- The BAKE adversary sends only messages satisfying `FitsInMemoryCode` in both stages. -/
def _root_.Protocols.Models.PQXDHGen.BAKE.BakeAdversary.SendsFittingBakeCodeMessages
    {m : Type → Type} {K UK TK C : Type}
    {proto : BakeScheme m K UK TK (UMsg codeTypes C)}
    (A : BakeAdversary proto) : Prop :=
  let bad : ℕ ⊕ Protocols.Models.PQXDHGen.BAKE.BakeOp (UMsg codeTypes C) → Prop := fun
    | .inr (.stepT _ w) => ¬ FitsInMemoryCode w
    | .inr (.stepChallenge w) => ¬ FitsInMemoryCode w
    | _ => False
  (∀ uk w, (A.challenge uk w).IsQueryBoundP bad 0) ∧ (∀ st k, (A.post st k).IsQueryBoundP bad 0)

end

end Protocols.PQXDH.BAKE
