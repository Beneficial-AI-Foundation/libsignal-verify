/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Construction
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Budget

/-!
# Persistent receiver prekey store, rotation epochs, and atomic check-and-mark

This file defines the persistent receiver prekey store for the mixed-prekey and epoch-rotation
PQXDH model (`Protocols.Models.PQXDHGen.BAKE`).

* `BakePhaseBudget` and `BakeBudget` define one unified two-stage query budget with a single
  `opens` counter covering both one-time and last-resort openings and a `rotates` counter for
  epoch rotations. `BakeBudget.ofUAKE` and `BakeBudget.toUAKE` translate between standard UAKE
  budgets and zero-rotation BAKE budgets.
* `PrekeyOrigin` records store-side provenance (`.oneTime epoch slot` vs. `.lastResort epoch`)
  without changing the wire signature format (matching production, where Kyber prekey signatures
  cover only the serialized public key).
* `IdAlloc` uses finite-capacity embeddings `Fin spkCap ↪ t.Id` and `Fin keyCap ↪ t.Id` so that
  finite ID types such as 32-bit integers are inhabited, paired with `IdAlloc.HasRoom` and
  fail-closed allocation helpers (`allocSpk`, `allocKyber`, `allocOpk`) that return `none` on
  capacity exhaustion.
* `EpochRecord`, `SignedPreKeyEntry`, `KyberPreKeyEntry`, and `OneTimeECEntry` store signatures
  as `Ans t t.Sig` so signing failures are represented cleanly and a failed last-resort generation
  is cached per epoch without creating extra generation events.
* `ReceiverPrekeyStore` threads all retained epochs, signed EC prekeys, live and consumed Kyber
  and one-time EC prekeys, and the replay set `usedReplays : List (ReplayTriple t)` recording
  the `(kyber_id, signed_id, base_key)` triple of every accepted message, for both Kyber prekey
  kinds.
* `canAccept` (read-only) and `markAccepted` (atomic update on responder acceptance) enforce
  at-most-once acceptance per replay triple and one-time key consumption while preserving
  last-resort availability. `markAccepted_preserves_valid`, `markAccepted_blocks_replay`, and
  `markAccepted_monotone_usedReplays` establish the local step invariants without deferred proofs.

## Limits

* The store models one atomic check-and-mark acceptance step rather than production's
  sequential asynchronous store writes (`save_identity`, then conditionally
  `mark_kyber_pre_key_used` and `remove_pre_key`, then `store_session`).
* The `KyberPreKeyStore` trait does not distinguish one-time from last-resort keys and enforces
  no policy. Its `mark_kyber_pre_key_used` doc comment asks backends to delete a used one-time
  prekey and to keep a last-resort prekey while rejecting a repeated
  `(kyber_id, signed_id, base_key)` triple. In the in-memory backend `InMemKyberPreKeyStore`,
  marking a key used removes no record from `kyber_pre_keys` and rejects a repeated triple for
  every Kyber ID through `base_keys_seen`. A later `save_kyber_pre_key` under the same ID
  replaces the record and leaves `base_keys_seen` unchanged (`Protocols/CONTRACTS.md`,
  section 25). The model follows the documented policy by key kind, marking a used one-time
  entry consumed (lookups then fail, as after deletion), and in addition logs the accepted
  triple for both kinds.
* Prior epochs remain live indefinitely on rotation; expiry policies and timestamps are not
  modelled.
-/

namespace Protocols.Models.PQXDHGen.BAKE

variable {t : Types}

/-- The query bounds of one stage of a BAKE adversary: a single `opens` counter covers both
one-time and last-resort openings, alongside `rotates` for epoch rotations. -/
structure BakePhaseBudget where
  /-- The number of `openT` queries across both prekey kinds and both OPK choices. -/
  opens : ℕ
  /-- The number of `rotateEpoch` queries. -/
  rotates : ℕ
  /-- The number of `stepT` queries. -/
  steps : ℕ
  /-- The number of `stepChallenge` queries. -/
  challenges : ℕ
  /-- The number of `revealT` queries. -/
  reveals : ℕ
  /-- The number of uniform-sampling queries. -/
  unif : ℕ

/-- The unified two-stage query bounds of a BAKE adversary. -/
structure BakeBudget where
  /-- The bounds of the challenge stage. -/
  ch : BakePhaseBudget
  /-- The bounds of the key-distinguishing stage. -/
  po : BakePhaseBudget

/-- The stage budget with every bound `0`. -/
def BakePhaseBudget.zero : BakePhaseBudget := ⟨0, 0, 0, 0, 0, 0⟩

/-- The BAKE budget with every bound `0`. -/
def BakeBudget.zero : BakeBudget := ⟨BakePhaseBudget.zero, BakePhaseBudget.zero⟩

/-- Componentwise order on BAKE stage budgets. -/
def BakePhaseBudget.Le (b b' : BakePhaseBudget) : Prop :=
  b.opens ≤ b'.opens ∧ b.rotates ≤ b'.rotates ∧ b.steps ≤ b'.steps ∧
    b.challenges ≤ b'.challenges ∧ b.reveals ≤ b'.reveals ∧ b.unif ≤ b'.unif

/-- Componentwise order on BAKE budgets. -/
def BakeBudget.Le (β β' : BakeBudget) : Prop := β.ch.Le β'.ch ∧ β.po.Le β'.po

/-- Lift a standard UAKE budget to a zero-rotation BAKE budget. -/
def BakeBudget.ofUAKE (β : AKE.UAKE.Budget) : BakeBudget :=
  ⟨⟨β.ch.opens, 0, β.ch.steps, β.ch.challenges, β.ch.reveals, β.ch.unif⟩,
   ⟨β.po.opens, 0, β.po.steps, β.po.challenges, β.po.reveals, β.po.unif⟩⟩

/-- Project a BAKE budget to a standard UAKE budget by forgetting `rotates`. -/
def BakeBudget.toUAKE (β : BakeBudget) : AKE.UAKE.Budget :=
  ⟨⟨β.ch.opens, β.ch.steps, β.ch.challenges, β.ch.reveals, β.ch.unif⟩,
   ⟨β.po.opens, β.po.steps, β.po.challenges, β.po.reveals, β.po.unif⟩⟩

/-- Projecting a lifted UAKE budget recovers the original budget definitionally. -/
@[simp] theorem BakeBudget.toUAKE_ofUAKE (β : AKE.UAKE.Budget) :
    (BakeBudget.ofUAKE β).toUAKE = β := rfl

/-- Store-side provenance tag for a Kyber prekey: either a one-time prekey allocated in `(epoch,
slot)` or the last-resort prekey of `epoch`. This metadata stays at the receiver and is not
authenticated by the wire signature. -/
inductive PrekeyOrigin
  | oneTime (epoch : ℕ) (slot : ℕ)
  | lastResort (epoch : ℕ)
  deriving DecidableEq, Repr

/-- The prekey kind corresponding to a provenance tag. -/
def PrekeyOrigin.kind : PrekeyOrigin → UAKE.PrekeyKind
  | .oneTime _ _ => .oneTime
  | .lastResort _ => .lastResort

/-- The rotation epoch in which a Kyber prekey was created. -/
def PrekeyOrigin.epoch : PrekeyOrigin → ℕ
  | .oneTime e _ => e
  | .lastResort e => e

/-- Finite-capacity injective prekey ID allocator. Separate tables (`spkId`, `kyberId`, `opkId`)
may reuse numeric IDs across tables while remaining injective within each table up to capacity. -/
structure IdAlloc (t : Types) where
  /-- Capacity for signed EC prekey epochs (`0 .. spkCap - 1`). -/
  spkCap : ℕ
  /-- Capacity for Kyber prekeys and one-time EC prekeys (`0 .. keyCap - 1`). -/
  keyCap : ℕ
  /-- Injective ID assignment for signed EC prekeys. -/
  spkId : Fin spkCap ↪ t.Id
  /-- Injective ID assignment for Kyber prekeys. -/
  kyberId : Fin keyCap ↪ t.Id
  /-- Injective ID assignment for one-time EC prekeys. -/
  opkId : Fin keyCap ↪ t.Id

/-- The allocator has enough capacity for the initial epoch, all rotations, and all openings
allowed by the budget `β`. -/
def IdAlloc.HasRoom {t : Types} (a : IdAlloc t) (β : BakeBudget) : Prop :=
  1 + β.ch.rotates + β.po.rotates ≤ a.spkCap ∧
  β.ch.opens + β.po.opens ≤ a.keyCap

/-- Fail-closed signed-prekey ID allocation: returns `none` when `idx ≥ a.spkCap`. -/
def IdAlloc.allocSpk {t : Types} (a : IdAlloc t) (idx : ℕ) : Option t.Id :=
  if h : idx < a.spkCap then some (a.spkId ⟨idx, h⟩) else none

/-- Fail-closed Kyber-prekey ID allocation: returns `none` when `idx ≥ a.keyCap`. -/
def IdAlloc.allocKyber {t : Types} (a : IdAlloc t) (idx : ℕ) : Option t.Id :=
  if h : idx < a.keyCap then some (a.kyberId ⟨idx, h⟩) else none

/-- Fail-closed one-time EC-prekey ID allocation: returns `none` when `idx ≥ a.keyCap`. -/
def IdAlloc.allocOpk {t : Types} (a : IdAlloc t) (idx : ℕ) : Option t.Id :=
  if h : idx < a.keyCap then some (a.opkId ⟨idx, h⟩) else none

/-- Stored signed EC prekey entry for a rotation epoch. -/
structure SignedPreKeyEntry (t : Types) where
  /-- Epoch index in which this signed prekey was created. -/
  epoch : ℕ
  /-- Prekey identifier. -/
  id : t.Id
  /-- Curve25519 key pair. -/
  pair : EC t
  /-- Signature answer returned by `Ops.sign`. -/
  sig : Ans t t.Sig

/-- Stored Kyber prekey entry with provenance tag, signature answer, and consumption flag. -/
structure KyberPreKeyEntry (t : Types) where
  /-- Prekey identifier. -/
  id : t.Id
  /-- Store-side provenance tag (one-time vs. last-resort and epoch). -/
  origin : PrekeyOrigin
  /-- Kyber key pair. -/
  pair : PQ t
  /-- Signature answer returned by `Ops.sign`. -/
  sig : Ans t t.Sig
  /-- Whether this entry has been consumed (set only for `.oneTime` entries). -/
  consumed : Bool := false

/-- Stored one-time EC prekey entry with consumption flag. -/
structure OneTimeECEntry (t : Types) where
  /-- Epoch index in which this one-time EC prekey was created. -/
  epoch : ℕ
  /-- Per-epoch opening slot index. -/
  slot : ℕ
  /-- Prekey identifier. -/
  id : t.Id
  /-- Curve25519 key pair. -/
  pair : EC t
  /-- Whether this entry has been consumed. -/
  consumed : Bool := false

/-- Per-epoch record held in `ReceiverPrekeyStore`. `lastResort` is allocated lazily on the first
`openT .lastResort` call in this epoch:
* `none`: no last-resort generation has been attempted in this epoch;
* `some none`: capacity was exhausted on the first attempt (cached fail-closed);
* `some (some (id, pq, sig))`: generated once (preserving any signing error in `Ans t t.Sig`),
  preventing repeated `openT .lastResort` calls from creating multiple generation events. -/
structure EpochRecord (t : Types) where
  /-- Epoch index. -/
  epoch : ℕ
  /-- Signed EC prekey ID for this epoch. -/
  spkId : t.Id
  /-- Signed EC prekey pair for this epoch. -/
  spk : EC t
  /-- Signature answer for this epoch's signed prekey. -/
  spkSig : Ans t t.Sig
  /-- Lazily cached last-resort Kyber prekey attempt for this epoch. -/
  lastResort : Option (Option (t.Id × PQ t × Ans t t.Sig)) := none
  /-- Next opening slot counter within this epoch. -/
  nextSlot : ℕ := 0

/-- Replay-protection triple `(kyber_id, signed_id, base_key)` matching libsignal's
`mark_kyber_pre_key_used` key. -/
abbrev ReplayTriple (t : Types) : Type := t.Id × t.Id × t.Pub

/-- Extract the replay triple from a wire message carrying a Kyber payload. -/
def wireReplayTriple {t : Types} (w : Wire t) : Option (ReplayTriple t) :=
  w.payload.map fun p => (p.1, w.signedId, w.base)

/-- Persistent receiver prekey store threaded across all responder sessions, epoch rotations, and
both stages of the BAKE experiment. -/
structure ReceiverPrekeyStore (t : Types) where
  /-- Active rotation epoch index. -/
  currentEpoch : ℕ
  /-- Next signed-prekey allocation index. -/
  nextSpkIdx : ℕ
  /-- Next Kyber-prekey allocation index. -/
  nextKyberIdx : ℕ
  /-- Next one-time EC-prekey allocation index. -/
  nextOpkIdx : ℕ
  /-- Retained epoch records (all prior epochs stay live). -/
  epochs : List (EpochRecord t)
  /-- All retained signed EC prekeys. -/
  signedKeys : List (SignedPreKeyEntry t)
  /-- All retained Kyber prekeys (live and consumed). -/
  kyberKeys : List (KyberPreKeyEntry t)
  /-- All retained one-time EC prekeys (live and consumed). -/
  oneTimeECKeys : List (OneTimeECEntry t)
  /-- Replay triples accepted so far across all completed responder sessions. -/
  usedReplays : List (ReplayTriple t)

/-- The empty initial prekey store before setup installs epoch `0`. -/
def ReceiverPrekeyStore.empty {t : Types} : ReceiverPrekeyStore t :=
  ⟨0, 0, 0, 0, [], [], [], [], []⟩

/-- Structural invariants of `ReceiverPrekeyStore`: unique IDs within each table, duplicate-free
replay history, and consumption set only on `.oneTime` Kyber prekeys. -/
def ReceiverPrekeyStore.Valid {t : Types} (st : ReceiverPrekeyStore t) : Prop :=
  (st.signedKeys.map (·.id)).Nodup ∧
  (st.kyberKeys.map (·.id)).Nodup ∧
  (st.oneTimeECKeys.map (·.id)).Nodup ∧
  st.usedReplays.Nodup ∧
  (∀ k ∈ st.kyberKeys, k.consumed = true → k.origin.kind = .oneTime)

/-- Look up the record for the currently active epoch. -/
def ReceiverPrekeyStore.currentEpochRecord {t : Types}
    (st : ReceiverPrekeyStore t) : Option (EpochRecord t) :=
  st.epochs.find? fun e => e.epoch == st.currentEpoch

/-- Look up a signed EC prekey by ID across all retained epochs. -/
def ReceiverPrekeyStore.lookupSigned [DecidableEq t.Id]
    (st : ReceiverPrekeyStore t) (id : t.Id) : Option (SignedPreKeyEntry t) :=
  st.signedKeys.find? fun e => e.id == id

/-- Look up a live (unconsumed) Kyber prekey by ID across all retained epochs. -/
def ReceiverPrekeyStore.lookupLiveKyber [DecidableEq t.Id]
    (st : ReceiverPrekeyStore t) (id : t.Id) : Option (KyberPreKeyEntry t) :=
  st.kyberKeys.find? fun e => e.id == id && !e.consumed

/-- Look up a live (unconsumed) one-time EC prekey by ID across all retained epochs. -/
def ReceiverPrekeyStore.lookupLiveOPK [DecidableEq t.Id]
    (st : ReceiverPrekeyStore t) (id : t.Id) : Option (OneTimeECEntry t) :=
  st.oneTimeECKeys.find? fun e => e.id == id && !e.consumed

/-- View the live entries of `st` as a `PQXDHGen.Stores` table for `bobStep`, serving all retained
signed prekeys and unconsumed Kyber / one-time EC prekeys independently by ID. -/
def ReceiverPrekeyStore.toStores [DecidableEq t.Id]
    (o : Ops t) (ik : EC t) (st : ReceiverPrekeyStore t) : Stores t where
  identity := .ok ik
  signed i := match st.lookupSigned i with
    | some e => .ok e.pair
    | none => .error o.unknownSigned
  kyber i := match st.lookupLiveKyber i with
    | some e => .ok e.pair
    | none => .error o.unknownKyber
  one i := match st.lookupLiveOPK i with
    | some e => .ok e.pair
    | none => .error o.unknownOne

/-- Read-only atomic admissibility check before responder acceptance:
1. the wire carries a Kyber payload yielding a replay triple `(kyber_id, signed_id, base_key)`;
2. the signed prekey exists;
3. the Kyber prekey exists and is unconsumed;
4. any requested one-time EC prekey exists and is unconsumed;
5. the replay triple has not already been recorded in `usedReplays`. -/
def ReceiverPrekeyStore.canAccept [DecidableEq t.Id] [DecidableEq t.Pub]
    (st : ReceiverPrekeyStore t) (w : Wire t) : Bool :=
  match wireReplayTriple w with
  | none => false
  | some triple =>
      (st.lookupSigned w.signedId).isSome &&
      (st.lookupLiveKyber triple.1).isSome &&
      (match w.oneId with | none => true | some oid => (st.lookupLiveOPK oid).isSome) &&
      !(triple ∈ st.usedReplays)

/-- Atomic check-and-mark transition executed only upon responder acceptance (after inner
decryption and authentication succeed): marks a `.oneTime` Kyber key consumed, marks any used
one-time EC key consumed, and records the replay triple in `usedReplays`. Returns `none` if
`canAccept` is false. -/
def ReceiverPrekeyStore.markAccepted [DecidableEq t.Id] [DecidableEq t.Pub]
    (st : ReceiverPrekeyStore t) (w : Wire t) : Option (ReceiverPrekeyStore t) :=
  if !st.canAccept w then none
  else
    match wireReplayTriple w with
    | none => none
    | some triple =>
        let kyberKeys' := st.kyberKeys.map fun k =>
          if k.id == triple.1 && k.origin.kind == .oneTime then { k with consumed := true } else k
        let opkKeys' := match w.oneId with
          | none => st.oneTimeECKeys
          | some oid => st.oneTimeECKeys.map fun e =>
              if e.id == oid then { e with consumed := true } else e
        some { st with
          kyberKeys := kyberKeys'
          oneTimeECKeys := opkKeys'
          usedReplays := triple :: st.usedReplays }

/-- Atomic acceptance preserves all store invariants (`Valid`). -/
theorem markAccepted_preserves_valid [DecidableEq t.Id] [DecidableEq t.Pub]
    {st st' : ReceiverPrekeyStore t} {w : Wire t}
    (hV : st.Valid) (hM : st.markAccepted w = some st') : st'.Valid := by
  unfold ReceiverPrekeyStore.markAccepted at hM
  split at hM
  · cases hM
  · rename_i hcan
    have hcan' : st.canAccept w = true := by simpa using hcan
    cases htr : wireReplayTriple w with
    | none => simp [htr] at hM
    | some triple =>
      simp only [htr, Option.some.injEq] at hM
      subst hM
      have hnotmem : triple ∉ st.usedReplays := by
        simp only [ReceiverPrekeyStore.canAccept, htr, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hcan'
        exact hcan'.2
      obtain ⟨hS, hK, hO, hR, hCons⟩ := hV
      refine ⟨hS, ?_, ?_, List.nodup_cons.mpr ⟨hnotmem, hR⟩, ?_⟩
      · have hmap : (st.kyberKeys.map (fun k =>
            if k.id == triple.1 && k.origin.kind == .oneTime then { k with consumed := true }
            else k)).map (·.id) = st.kyberKeys.map (·.id) := by
          rw [List.map_map]
          refine List.map_congr_left fun k _ => ?_
          dsimp only [Function.comp_apply]
          split_ifs <;> rfl
        rw [hmap]
        exact hK
      · cases w.oneId with
        | none => exact hO
        | some oid =>
          have hmap : (st.oneTimeECKeys.map (fun e =>
              if e.id == oid then { e with consumed := true } else e)).map (·.id) =
              st.oneTimeECKeys.map (·.id) := by
            rw [List.map_map]
            refine List.map_congr_left fun e _ => ?_
            dsimp only [Function.comp_apply]
            split_ifs <;> rfl
          rw [hmap]
          exact hO
      · intro k hk hkc
        simp only [List.mem_map] at hk
        obtain ⟨k0, hk0, rfl⟩ := hk
        by_cases hcond : (k0.id == triple.1 && k0.origin.kind == .oneTime) = true
        · simp only [hcond, ↓reduceIte] at hkc ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact hcond.2
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hkc ⊢
          exact hCons k0 hk0 hkc

/-- Any wire message carrying the same replay triple as an already-accepted wire is rejected by
`canAccept`. -/
theorem markAccepted_blocks_replay [DecidableEq t.Id] [DecidableEq t.Pub]
    {st st' : ReceiverPrekeyStore t} {w w' : Wire t}
    (hM : st.markAccepted w = some st')
    (hSame : wireReplayTriple w' = wireReplayTriple w) :
    st'.canAccept w' = false := by
  unfold ReceiverPrekeyStore.markAccepted at hM
  split at hM
  · cases hM
  · cases htr : wireReplayTriple w with
    | none => simp [htr] at hM
    | some triple =>
      simp only [htr, Option.some.injEq] at hM
      subst hM
      simp [ReceiverPrekeyStore.canAccept, hSame, htr]

/-- Every replay triple recorded before `markAccepted` remains recorded afterward. -/
theorem markAccepted_monotone_usedReplays [DecidableEq t.Id] [DecidableEq t.Pub]
    {st st' : ReceiverPrekeyStore t} {w : Wire t}
    (hM : st.markAccepted w = some st') :
    ∀ x ∈ st.usedReplays, x ∈ st'.usedReplays := by
  unfold ReceiverPrekeyStore.markAccepted at hM
  split at hM
  · cases hM
  · cases htr : wireReplayTriple w with
    | none => simp [htr] at hM
    | some triple =>
      simp only [htr, Option.some.injEq] at hM
      subst hM
      intro x hx
      exact List.mem_cons_of_mem triple hx

/-- After `markAccepted` accepts a wire using a `.oneTime` Kyber prekey `kid` in a valid store,
that Kyber prekey is no longer live (even for a wire with a fresh `base_key`). -/
theorem markAccepted_consumes_oneTime_kyber [DecidableEq t.Id] [DecidableEq t.Pub]
    {st st' : ReceiverPrekeyStore t} {w : Wire t} {triple : ReplayTriple t}
    {k : KyberPreKeyEntry t}
    (hV : st.Valid) (hM : st.markAccepted w = some st')
    (htr : wireReplayTriple w = some triple)
    (hkMem : k ∈ st.kyberKeys) (hkId : k.id = triple.1) (hkKind : k.origin.kind = .oneTime) :
    st'.lookupLiveKyber triple.1 = none := by
  unfold ReceiverPrekeyStore.markAccepted at hM
  split at hM
  · cases hM
  · simp only [htr, Option.some.injEq] at hM
    subst hM
    rw [ReceiverPrekeyStore.lookupLiveKyber, List.find?_eq_none]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨k0, hk0, rfl⟩ := he
    by_cases hid : k0.id = triple.1
    · have hEq : k0 = k := by
        have hNodup := hV.2.1
        exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hNodup)).mp hNodup
          _ hk0 _ hkMem (hid.trans hkId.symm)
      subst hEq
      simp [hkId, hkKind]
    · simp [hid]

/-- After `markAccepted` accepts a wire using a `.lastResort` Kyber prekey, that Kyber prekey
remains live in the updated store. -/
theorem markAccepted_preserves_lastResort_live [DecidableEq t.Id] [DecidableEq t.Pub]
    {st st' : ReceiverPrekeyStore t} {w : Wire t} {triple : ReplayTriple t}
    {k : KyberPreKeyEntry t}
    (hM : st.markAccepted w = some st')
    (htr : wireReplayTriple w = some triple)
    (hLive : st.lookupLiveKyber triple.1 = some k)
    (hkKind : k.origin.kind = .lastResort) :
    (st'.lookupLiveKyber triple.1).isSome = true := by
  unfold ReceiverPrekeyStore.markAccepted at hM
  split at hM
  · cases hM
  · simp only [htr, Option.some.injEq] at hM
    subst hM
    have hkMem : k ∈ st.kyberKeys := List.mem_of_find?_eq_some hLive
    have hkPred := List.find?_some hLive
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hkPred
    rw [ReceiverPrekeyStore.lookupLiveKyber]
    have hMem' : k ∈ st.kyberKeys.map (fun e =>
        if e.id == triple.1 && e.origin.kind == .oneTime then { e with consumed := true }
        else e) := by
      refine List.mem_map.mpr ⟨k, hkMem, ?_⟩
      simp [hkKind]
    exact List.find?_isSome.mpr ⟨k, hMem', by simp [hkPred.1, hkPred.2]⟩

end Protocols.Models.PQXDHGen.BAKE
