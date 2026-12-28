/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Threaded
import Protocols.Realization.StateRefinement
import Protocols.PQXDH.Security.Requirements
import Protocols.PQXDH.Security.Witness
import Protocols.PQXDH.Correctness.AccountCheck
import Protocols.PQXDH.InitiateBranches
import Protocols.PQXDH.AcceptBranches

/-!
# Refinement bridge, domain preservation, conversion identities, and partnering faithfulness

This file connects the code-side experiment `codeExp` to the intermediate `ProbComp` experiment
`threadedStoreExp` and establishes the own-code lemmas required for both security bounds and
`fullExp_noLostMass`:

* **Record & long-term key invariants:** `BobLTOk`, `RecordsBuilt`, `RecordsDecoded`, `RecordsOk`,
  `codeRecords_decoded`, and `codeStores_rep`.
* **Two-layer refinement bridge:** `HooksRefine`, `EnvOk`, `EnvRel`, `codeHooks_refine`,
  `oracleImpl_refinesS₂`, `partneredExp_refines`, and `codeExp_refines_threaded` (requiring no
  generator domain `Dom`).
* **Single-RNG domain preservation and prefix reachability:** `generate_preserves_dom`,
  `codeHooks_gen_dom`, `oracleImpl_prefix_ok`, `challengeSession_prefix_ok`, and
  `codeExp_gen_dom`.
* **Step-success extraction and hook witnesses:** `aliceStep_initiate_ok`, `bobStep_accept_ok`,
  `codeHooks_alice_witness`, and `codeHooks_bob_witness`.
* **Wire/bundle conversions and ID irrelevance:** `bundleRep_bundleFrom`, `wireRep_wireFrom`, and
  `aliceStep_bundle_ids_irrel`.
* **Partnering faithfulness:** `codePartnering_iff_kdfInput`, equating pullback partnering on
  reached code views with equal associated data and equal `InitiateKdfInput` / `AcceptKdfInput`.
* **No-fault step lemmas:** `aliceStep_noFault` and `bobStep_noFault`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT Hooks uakeSim
  AliceState BobState genPartnering storesOf trustOf aliceTry bobTry openDraw uakeSetup
  bundleOf wireOf)

namespace Protocols.PQXDH

noncomputable section

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-! ### Long-term key and prekey-record invariants -/

/-- Long-term key invariant established by `setup`, immutable across both stages, and required by
`openT`. -/
def BobLTOk (kind : PrekeyKind) (tk : BobLT codeTypes) : Prop :=
  state.ECKeyPairClamped ⟨tk.spk.1, tk.spk.2⟩ ∧
  (kind = .lastResort → ∀ pq σ, tk.lr = some (pq, σ) → PQKeyPairShape ⟨pq.1, pq.2⟩)

open libsignal_protocol.state in
/-- Exact extracted-constructor provenance of Bob's prekey records. -/
def RecordsBuilt (cc : CodeConsts) (prm : UParams codeTypes) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (σS : Slice U8) (h : BobRecords) :
    Prop :=
  state.signed_prekey.GenericSignedPreKey.new.default signedRecordInst
    (prm.idEC tk.spk.1) cc.tsS ⟨tk.spk.1, tk.spk.2⟩ σS = .ok h.1 ∧
  state.signed_prekey.GenericSignedPreKey.new.default kyberRecordInst
    (prm.idPQ s.pq.1) cc.tsK ⟨s.pq.1, s.pq.2⟩ s.pqSig = .ok h.2.1 ∧
  match s.opk, h.2.2 with
  | none, none => True
  | some k, some r => state.prekey.PreKeyRecord.new (prm.idEC k.1) ⟨k.1, k.2⟩ = .ok r
  | _, _ => False

open libsignal_protocol.state in
/-- Direct decoding equations for Bob's prekey records. -/
def RecordsDecoded (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (h : BobRecords) : Prop :=
  state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst h.1 =
    .ok (.Ok ⟨tk.spk.1, tk.spk.2⟩) ∧
  state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst h.2.1 =
    .ok (.Ok ⟨s.pq.1, s.pq.2⟩) ∧
  match s.opk, h.2.2 with
  | none, none => True
  | some k, some r => state.prekey.PreKeyRecord.key_pair r = .ok (.Ok ⟨k.1, k.2⟩)
  | _, _ => False

/-- Bob's handle invariant: the extracted records decode to the session's model stores. -/
def RecordsOk (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (h : BobRecords) : Prop :=
  storesRep (codeStores prm tk s h) = storesOf (codeOps P.withCodeKeygen) prm tk s

/-- Records built by the extracted constructors from clamped EC keys and Kyber1024-shaped keys
decode back to those exact key pairs. -/
theorem codeRecords_decoded (cc : CodeConsts) (prm : UParams codeTypes) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (σS : Slice U8) (h : BobRecords)
    (hspk : state.ECKeyPairClamped ⟨tk.spk.1, tk.spk.2⟩)
    (hopk : ∀ k ∈ s.opk, state.ECKeyPairClamped ⟨k.1, k.2⟩)
    (hpq : PQKeyPairShape ⟨s.pq.1, s.pq.2⟩)
    (hbuilt : RecordsBuilt cc prm tk s σS h) : RecordsDecoded tk s h := by
  sorry

open Classical in
/-- Decoded records satisfy `RecordsOk`: `storesRep (codeStores ...)` equals `storesOf`. -/
theorem codeStores_rep (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (tk : BobLT codeTypes) (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes)
    (h : BobRecords) (hdec : RecordsDecoded tk s h) : RecordsOk P prm tk s h := by
  obtain ⟨hds, hdk, hdo⟩ := hdec
  unfold RecordsOk storesRep storesOf
  congr 1
  · funext i
    by_cases hi : i = prm.idEC tk.spk.1
    · have hs : (codeStores prm tk s h).signedPreKey i = .Ok h.1 := by
        dsimp only [codeStores]
        split_ifs with h'
        · rfl
        · exact absurd hi h'
      have hr : (if i = prm.idEC tk.spk.1 then Except.ok tk.spk
          else Except.error (codeOps P.withCodeKeygen).unknownSigned) = Except.ok tk.spk := by
        simp [hi]
      erw [hs, hr]
      change Except.map ecRep (returnedOr (answerExcept <$>
        state.signed_prekey.GenericSignedPreKey.key_pair.default state.signedRecordInst h.1) _) =
        Except.ok tk.spk
      rw [Copy.returnedOr_map_of_eq_ok answerExcept hds]
      rfl
    · have hs : (codeStores prm tk s h).signedPreKey i = .Err .InvalidSignedPreKeyId := by
        dsimp only [codeStores]
        split_ifs with h'
        · exact absurd h' hi
        · rfl
      have hr : (if i = prm.idEC tk.spk.1 then Except.ok tk.spk
          else Except.error (codeOps P.withCodeKeygen).unknownSigned) =
          Except.error (codeOps P.withCodeKeygen).unknownSigned := by
        simp [hi]
      erw [hs, hr]
      rfl
  · funext i
    by_cases hi : i = prm.idPQ s.pq.1
    · have hs : (codeStores prm tk s h).kyberPreKey i = .Ok h.2.1 := by
        dsimp only [codeStores]
        split_ifs with h'
        · rfl
        · exact absurd hi h'
      have hr : (if i = prm.idPQ s.pq.1 then Except.ok s.pq
          else Except.error (codeOps P.withCodeKeygen).unknownKyber) = Except.ok s.pq := by
        simp [hi]
      erw [hs, hr]
      change Except.map pqRep (returnedOr (answerExcept <$>
        state.signed_prekey.GenericSignedPreKey.key_pair.default state.kyberRecordInst h.2.1) _) =
        Except.ok s.pq
      rw [Copy.returnedOr_map_of_eq_ok answerExcept hdk]
      rfl
    · have hs : (codeStores prm tk s h).kyberPreKey i = .Err .InvalidKyberPreKeyId := by
        dsimp only [codeStores]
        split_ifs with h'
        · exact absurd h' hi
        · rfl
      have hr : (if i = prm.idPQ s.pq.1 then Except.ok s.pq
          else Except.error (codeOps P.withCodeKeygen).unknownKyber) =
          Except.error (codeOps P.withCodeKeygen).unknownKyber := by
        simp [hi]
      erw [hs, hr]
      rfl
  · funext i
    cases hop : s.opk with
    | none =>
      cases hr : h.2.2 with
      | none =>
        have hs : (codeStores prm tk s h).preKey i = .Err .InvalidPreKeyId := by
          dsimp only [codeStores]; rw [hop, hr]
        erw [hs]; rfl
      | some r => simp [hop, hr] at hdo
    | some k =>
      cases hr : h.2.2 with
      | none => simp [hop, hr] at hdo
      | some r =>
        simp only [hop, hr] at hdo ⊢
        by_cases hi : i = prm.idEC k.1
        · have hs : (codeStores prm tk s h).preKey i = .Ok r := by
            dsimp only [codeStores]; rw [hop, hr]; dsimp only
            split_ifs with h'
            · rfl
            · exact absurd hi h'
          have hr' : (if i = prm.idEC k.1 then Except.ok k
              else Except.error (codeOps P.withCodeKeygen).unknownOne) = Except.ok k := by
            simp [hi]
          erw [hs, hr']
          change Except.map ecRep (returnedOr (answerExcept <$>
            state.prekey.PreKeyRecord.key_pair r) _) = Except.ok k
          rw [Copy.returnedOr_map_of_eq_ok answerExcept hdo]
          rfl
        · have hs : (codeStores prm tk s h).preKey i = .Err .InvalidPreKeyId := by
            dsimp only [codeStores]; rw [hop, hr]; dsimp only
            split_ifs with h'
            · exact absurd h' hi
            · rfl
          have hr' : (if i = prm.idEC k.1 then Except.ok k
              else Except.error (codeOps P.withCodeKeygen).unknownOne) =
              Except.error (codeOps P.withCodeKeygen).unknownOne := by
            simp [hi]
          erw [hs, hr']
          rfl

/-! ### Hook-by-hook and experiment refinement (`codeExp` → `threadedStoreExp`) -/

/-- Hook-by-hook stateful refinement between `codeHooks` and `storeHooks`. -/
structure HooksRefine [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) : Prop where
  setup : RefinesS Eq (codeHooks P prm msg hasOPK kind cc).setup
    (fun p q => p = q ∧ BobLTOk kind p.2) (storeHooks P prm msg hasOPK kind).setup
  openT : ∀ (tk : BobLT codeTypes) (σS : Slice U8),
    BobLTOk kind tk → tk.spkSig = .ok σS →
    RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).openT tk)
      (fun a b => Option.Rel (fun x y => x.1 = y.1 ∧ RecordsOk P prm tk x.1 x.2) a b)
      ((storeHooks P prm msg hasOPK kind).openT tk)
  bobKeys : ∀ tk s h w, RecordsOk P prm tk s h →
    RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).bobKeys tk s h w) Eq
      ((storeHooks P prm msg hasOPK kind).bobKeys tk s () w)
  bobDec : ∀ g k ad c, RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).bobDec g k ad c) Eq
    ((storeHooks P prm msg hasOPK kind).bobDec g k ad c)
  bobEnc : ∀ g k ad m, RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).bobEnc g k ad m) Eq
    ((storeHooks P prm msg hasOPK kind).bobEnc g k ad m)
  alice : ∀ uk B, RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).alice uk B) Eq
    ((storeHooks P prm msg hasOPK kind).alice uk B)
  aliceEnc : ∀ g k ad m, RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).aliceEnc g k ad m) Eq
    ((storeHooks P prm msg hasOPK kind).aliceEnc g k ad m)
  aliceDec : ∀ g k ad c, RefinesS Eq ((codeHooks P prm msg hasOPK kind cc).aliceDec g k ad c) Eq
    ((storeHooks P prm msg hasOPK kind).aliceDec g k ad c)

/-- Reachable-environment invariant on `uakeCode` sessions: every active or completed responder
session carries `tk` and records satisfying `RecordsOk`. -/
def EnvOk [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (tk : BobLT codeTypes) (ec : AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc)) : Prop :=
  ∀ t ∈ ec.tSessions, match t.state with
    | .dead => True
    | .awaiting tk' s h => tk' = tk ∧ RecordsOk P prm tk s h
    | .done tk' s h _ _ => tk' = tk ∧ RecordsOk P prm tk s h

/-- Two-side environment relation combining `EnvMap.envMap` with `EnvOk`. -/
def EnvRel [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (tk : BobLT codeTypes)
    (ec : AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc))
    (em : AKE.UAKE.Env (uakeSim prm (storeHooks P prm msg hasOPK kind))) : Prop :=
  Protocols.Models.PQXDHGen.UAKE.EnvMap.envMap
    (Protocols.Models.PQXDHGen.UAKE.EnvMap.mapA id)
    (Protocols.Models.PQXDHGen.UAKE.EnvMap.mapB (fun _ => ()) id) ec = em ∧
  EnvOk P prm msg hasOPK kind cc tk ec

/-- `codeHooks` refines `storeHooks` under `X25519SecretContract` and `hPQ` (no `Dom` needed). -/
theorem codeHooks_refine [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    HooksRefine P prm msg hasOPK kind cc := by
  sorry

/-- Per-query two-layer refinement of `AKE.UAKE.oracleImpl` from `uakeCode` to `storeHooks`. -/
theorem oracleImpl_refinesS₂ [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hH : HooksRefine P prm msg hasOPK kind cc) (tk : BobLT codeTypes) (hLT : BobLTOk kind tk) :
    ∀ q, RefinesS₂ (EnvRel P prm msg hasOPK kind cc tk) Eq
      (AKE.UAKE.oracleImpl (codeLift Rand) (uakeCode P prm msg hasOPK kind cc) tk q) Eq
      (AKE.UAKE.oracleImpl (ProbCompLift.ofMonadLift (StateT (CodeShared Rand) ProbComp))
        (uakeSim prm (storeHooks P prm msg hasOPK kind)) tk q) := by
  sorry

/-- `PartneredExp` over `uakeCode` refines `PartneredExp` over `storeHooks` on any initial `R₀`. -/
theorem partneredExp_refines [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hH : HooksRefine P prm msg hasOPK kind cc)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (R₀ : Rand) :
    Refines ((AKE.UAKE.PartneredExp (codeLift Rand)
        (codePartnering P prm msg hasOPK kind cc) A).run' ⟨R₀, []⟩) Eq
      ((AKE.UAKE.PartneredExp (ProbCompLift.ofMonadLift (StateT (CodeShared Rand) ProbComp))
        (storePartnering P prm msg hasOPK kind) A.reindex).run' ⟨R₀, []⟩) := by
  sorry

/-- Full-experiment refinement: `codeExp` refines `threadedStoreExp` along equality. -/
theorem codeExp_refines_threaded [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    Refines (codeExp P prm msg hasOPK kind cc A) Eq
      (threadedStoreExp P prm msg hasOPK kind cc A) := by
  sorry

/-! ### Domain preservation and prefix reachability -/

/-- Single-RNG domain preservation for Core's `KeyPair::generate`, using only the `CryptoRng`
view. -/
theorem generate_preserves_dom {R : Type} (rng : rand.rng.Rng R) (crng : rand_core_1.CryptoRng R)
    (Dom : R → Prop) (hRng : RngTotal crng.RngCoreInst Dom)
    (r r' : R) (kp : ECKeyPair) (hr : Dom r)
    (h : curve.KeyPair.generate rng crng r = .ok (kp, r')) : Dom r' := by
  have hgen : curve.KeyPair.generate rng crng r =
      libsignal_core.curve.KeyPair.readClampDerive crng r :=
    libsignal_core.curve.KeyPair.generate_eq_readClampDerive rng crng r
  rw [hgen] at h
  unfold libsignal_core.curve.KeyPair.readClampDerive at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨⟨r₁, s⟩, hfill, hrest⟩ := h
  obtain ⟨⟨r₁', s'⟩, hfill', hpost⟩ := exists_ok_of_spec
    ((hRng r hr).2.2 (Array.to_slice (Array.repeat 32#usize 0#u8)))
  rw [hfill] at hfill'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hfill'
  obtain ⟨rfl, -⟩ := hfill'
  simp only [uncurry_apply_pair, bind_eq_ok_iff] at hrest
  obtain ⟨c, -, sec, -, pk, -, a, -, b, -, hfinal⟩ := hrest
  simp only [Result.ok.injEq, Prod.mk.injEq] at hfinal
  obtain ⟨-, rfl⟩ := hfinal
  exact hpost.2

/-- Every hook of `codeHooks` preserves `Dom s.gen`. -/
theorem codeHooks_gen_dom [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    let H := codeHooks P prm msg hasOPK kind cc
    let Inv : CodeShared Rand → Prop := fun s => Dom s.gen
    StateT.PreservesInv H.setup Inv ∧ (∀ tk, StateT.PreservesInv (H.openT tk) Inv) ∧
    (∀ tk s h w, StateT.PreservesInv (H.bobKeys tk s h w) Inv) ∧
    (∀ g k ad c, StateT.PreservesInv (H.bobDec g k ad c) Inv) ∧
    (∀ g k ad m, StateT.PreservesInv (H.bobEnc g k ad m) Inv) ∧
    (∀ uk B, StateT.PreservesInv (H.alice uk B) Inv) ∧
    (∀ g k ad m, StateT.PreservesInv (H.aliceEnc g k ad m) Inv) ∧
    (∀ g k ad c, StateT.PreservesInv (H.aliceDec g k ad c) Inv) := by
  sorry

/-- Prefix-reachability across any oracle program in either stage (`challenge` or `post`). -/
theorem oracleImpl_prefix_ok [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (tk : BobLT codeTypes) (hLT : BobLTOk kind tk)
    {α : Type} (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C)) α) :
    PreservesInv₂ (fun env s => EnvOk P prm msg hasOPK kind cc tk env ∧ Dom s.gen)
      (simulateQ (AKE.UAKE.oracleImpl (codeLift Rand) (uakeCode P prm msg hasOPK kind cc) tk)
        oa) := by
  sorry

/-- Challenge stage preserves `EnvOk ∧ Dom s.gen` into `finalizePartnered` (`post`). -/
theorem challengeSession_prefix_ok [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (uk : AliceLT codeTypes Msg) (tk : BobLT codeTypes) (hLT : BobLTOk kind tk) :
    ∀ s : CodeShared Rand, Dom s.gen →
      ∀ p ∈ support ((AKE.UAKE.challengeSession (codeLift Rand) A uk tk).run s),
        EnvOk P prm msg hasOPK kind cc tk p.1.2.2.1 ∧ Dom p.2.gen := by
  sorry

/-- Full-experiment domain preservation across setup, `challenge`, and `post`. -/
theorem codeExp_gen_dom [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    ∀ R₀ ∈ support P.coins,
      ∀ p ∈ support ((AKE.UAKE.PartneredExp (codeLift Rand)
          (codePartnering P prm msg hasOPK kind cc) A).run ⟨R₀, []⟩),
        Dom p.2.gen := by
  sorry

/-! ### Step-success extraction and hook witnesses -/

/-- Direct `CallerM` bind inversion on `Protocols.PQXDH.aliceStep`. -/
theorem aliceStep_initiate_ok (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (cc : CodeConsts) (uk : AliceLT codeTypes Msg) (B : Bundle codeTypes)
    (R sA : Rand) (av : AliceView Rand)
    (hA : Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
      (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩)) (.Ok none)
      (bundleFrom cc B) R = .ok (.ok av, sA)) :
    pqxdh.pqxdh_initiate P.rngInst P.cryptoRngInst av.params av.r₁ = .ok (.Ok av.agreement, av.r') ∧
    curve.KeyPair.generate P.rngInst P.cryptoRngInst R = .ok (av.ekA, av.r₁) ∧
    av.params.their_kyber_pre_key = B.kyber := by
  sorry

/-- Direct `CallerM` bind inversion on `Protocols.PQXDH.bobStep`. -/
theorem bobStep_accept_ok (prm : UParams codeTypes) (S : BobStores) (w : Wire codeTypes)
    (rec rec' : state.session.SessionRecord) (bv : BobView)
    (hB : Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints Rand) prm.a prm.b (.Ok true)
      S (wireFrom w) rec = .ok (.ok (some bv), rec')) :
    pqxdh.pqxdh_accept bv.params = .ok (.Ok bv.keys) := by
  sorry

/-- Reachability witness for `codeHooks.alice`: a returned view comes from a successful
`Protocols.PQXDH.aliceStep` call. -/
theorem codeHooks_alice_witness [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (uk : AliceLT codeTypes Msg) (B : Bundle codeTypes) (σ σ' : CodeShared Rand)
    (avm : AView codeTypes) (enc : Ans codeTypes (Slice U8 × Slice U8)) (g : Option ReplayKey)
    (hmem : (some (avm, enc, g), σ') ∈
      support (((codeHooks P prm msg hasOPK kind cc).alice uk B).run σ)) :
    ∃ av : AliceView Rand,
      Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
        (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
        (.Ok none) (bundleFrom cc B) σ.gen = .ok (.ok av, σ'.gen) ∧
      avm = aliceRep av ∧ enc = (codeEncaps P.cryptoRngInst B.kyber av.r₁).1 ∧ g = none ∧
      σ'.used = σ.used := by
  dsimp only [codeHooks] at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  erw [MonadAttach.mem_support_bind] at hmem
  obtain ⟨⟨⟨res, r'⟩, σ₁⟩, h1, h2⟩ := hmem
  rw [StateT.run_lift] at h1
  erw [MonadAttach.mem_support_bind] at h1
  obtain ⟨⟨res', r''⟩, h1a, h1b⟩ := h1
  erw [MonadAttach.mem_support_pure] at h1b
  injection h1b with hres hσ₁
  injection hres with hreseq hr'eq
  subst hreseq hr'eq hσ₁
  rw [mem_support_liftResult] at h1a
  simp only [StateT.run_set, pure_bind] at h2
  cases res with
  | error e =>
    rw [StateT.run_pure] at h2
    erw [MonadAttach.mem_support_pure] at h2
    cases h2
  | ok av =>
    rw [StateT.run_pure] at h2
    erw [MonadAttach.mem_support_pure] at h2
    injection h2 with hval hst
    injection hval with hval
    injection hval with havm hrest
    injection hrest with henc hg
    subst hst
    exact ⟨av, h1a, havm, henc, hg, rfl⟩

/-- Reachability witness for `codeHooks.bobKeys`: a returned view comes from a successful
`Protocols.PQXDH.bobStep` call. -/
theorem codeHooks_bob_witness [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (tk : BobLT codeTypes) (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes)
    (h : BobRecords) (w : Wire codeTypes) (σ σ' : CodeShared Rand)
    (bvm : BView codeTypes) (g : Option ReplayKey)
    (hmem : (some (bvm, g), σ') ∈
      support (((codeHooks P prm msg hasOPK kind cc).bobKeys tk s h w).run σ)) :
    ∃ (bv : BobView) (rec' : state.session.SessionRecord),
      Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints Rand) prm.a prm.b (.Ok true)
        (codeStores prm tk s h) (wireFrom w) (codeOps P.withCodeKeygen).fresh =
        .ok (.ok (some bv), rec') ∧
      bvm = bobRep bv ∧ g = replayKey w ∧ σ' = σ := by
  dsimp only [codeHooks] at hmem
  rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
  obtain ⟨⟨⟨res, rec'⟩, σ₁⟩, h1, h2⟩ := hmem
  rw [StateT.run_lift, MonadAttach.mem_support_bind] at h1
  obtain ⟨⟨res', rec''⟩, h1a, h1b⟩ := h1
  rw [MonadAttach.mem_support_pure] at h1b
  injection h1b with hres hσ₁
  injection hres with hreseq hreceq
  subst hreseq hreceq hσ₁
  rw [mem_support_liftResult] at h1a
  cases res with
  | error e =>
    rw [StateT.run_pure, MonadAttach.mem_support_pure] at h2
    cases h2
  | ok opt =>
    cases opt with
    | none =>
      rw [StateT.run_pure, MonadAttach.mem_support_pure] at h2
      cases h2
    | some bv =>
      by_cases hk : kind = .lastResort
      · simp only [hk, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at h2
        split_ifs at h2 with hrep
        · rw [StateT.run_pure, MonadAttach.mem_support_pure] at h2
          cases h2
        · rw [StateT.run_pure, MonadAttach.mem_support_pure] at h2
          injection h2 with hval hst
          injection hval with hval
          injection hval with hbvm hg
          exact ⟨bv, rec', h1a, hbvm, hg, hst⟩
      · simp only [hk, ↓reduceIte] at h2
        rw [StateT.run_pure, MonadAttach.mem_support_pure] at h2
        injection h2 with hval hst
        injection hval with hval
        injection hval with hbvm hg
        exact ⟨bv, rec', h1a, hbvm, hg, hst⟩

/-! ### Wire and bundle conversion round trips and ID irrelevance -/

/-- `bundleRep` is a left inverse of `bundleFrom cc`. -/
theorem bundleRep_bundleFrom (cc : CodeConsts) (B : Bundle codeTypes) :
    bundleRep (bundleFrom cc B) = B := by
  cases B
  simp only [bundleRep, bundleFrom, alloc.vec.Vec.deref]
  congr 1 <;> exact Slice.ext _ _ (Slice.from_val _ _)

/-- `wireRep` is a left inverse of `wireFrom`. -/
theorem wireRep_wireFrom (w : Wire codeTypes) :
    wireRep (wireFrom w) = w := by
  rcases w with ⟨ver, oneId, signedId, pay, base, idn, tail⟩
  cases pay <;> rfl

/-- `Protocols.PQXDH.aliceStep` does not depend on the fixed registration and device IDs carried by
`CodeConsts`. -/
theorem aliceStep_bundle_ids_irrel (E : EntryPoints Rand) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (trusted : Answer Bool) (ikpA : Answer IdKeyPair)
    (stored : Answer (Option state.session.SessionRecord))
    (cc₁ cc₂ : CodeConsts) (B : Bundle codeTypes) (R : Rand) :
    Protocols.PQXDH.aliceStep E rng crng addrA addrB trusted ikpA stored
        (bundleFrom cc₁ B) R =
      Protocols.PQXDH.aliceStep E rng crng addrA addrB trusted ikpA stored
        (bundleFrom cc₂ B) R := by
  sorry

/-! ### Faithfulness of pullback partnering on reached code views -/

/-- On reached code views, pullback partnering `codePartnering` holds if and only if the two views
agree on associated data and share a serialized KDF input witnessed by `InitiateKdfInput` and
`AcceptKdfInput`. -/
theorem codePartnering_iff_kdfInput [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (uk : AliceLT codeTypes Msg) (B : Bundle codeTypes) (R sA : Rand) (hR : Dom R)
    (av : AliceView Rand)
    (hA : Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
      (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩)) (.Ok none)
      (bundleFrom cc B) R = .ok (.ok av, sA))
    (tk : BobLT codeTypes) (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes)
    (h : BobRecords) (S : BobStores)
    (w : Wire codeTypes) (rec rec' : state.session.SessionRecord) (bv : BobView)
    (hB : Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints Rand) prm.a prm.b (.Ok true)
      S (wireFrom w) rec = .ok (.ok (some bv), rec'))
    (gA gB : Option ReplayKey) :
    (codePartnering P prm msg hasOPK kind cc).partner
        (.done uk (aliceRep av) (codeEncaps P.cryptoRngInst B.kyber av.r₁).1 gA)
        (.done tk s h (bobRep bv) gB) ↔
      Protocols.Models.PQXDHGen.aliceAD (aliceRep av) =
        Protocols.Models.PQXDHGen.bobAD (bobRep bv) ∧
      ∃ km : Slice U8,
        InitiateKdfInput P.cryptoRngInst av.params av.r₁ km ∧ AcceptKdfInput bv.params km := by
  sorry

/-! ### No-fault step lemmas supporting `fullExp_noLostMass` -/

/-- Under total contracts, `SignatureContracts`, `UuidTryParseTotal`, fitting addresses, a fitting
bundle, and `Dom R`, `Protocols.PQXDH.aliceStep` terminates without faulting and preserves
`Dom`. -/
theorem aliceStep_noFault (P : Params Rand Msg C IdC IdK) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (addrA addrB : libsignal_core.address.ProtocolAddress)
    (hAddr : AddressFitsInMemory addrA ∧ AddressFitsInMemory addrB)
    (tr : Bool) (ikA : EC codeTypes) (B : Bundle codeTypes)
    (hFit : B.kyber.key_data.data.length < Usize.max) (R : Rand) (hR : Dom R) :
    ∃ (res : Except error.SignalProtocolError (AliceView Rand)) (r' : Rand),
      Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst addrA addrB
        (.Ok tr) (.Ok (identityKeyPairOf ⟨ikA.1, ikA.2⟩)) (.Ok none) (bundleFrom cc B) R =
        .ok (res, r') ∧
      Dom r' := by
  sorry

/-- Under total curve, decapsulation, HKDF, and UUID contracts, fitting addresses, and decoded
session records, `Protocols.PQXDH.bobStep` on a fresh session record terminates without
faulting. -/
theorem bobStep_noFault (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hSkFrom : LibcruxPrivateKeyTryFrom) (hCtFrom : LibcruxCiphertextTryFrom)
    (hDecL : LibcruxKyberDecapsTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (tk : BobLT codeTypes) (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes)
    (h : BobRecords) (hDec : RecordsDecoded tk s h) (w : Wire codeTypes) :
    ∃ (res : Except error.SignalProtocolError (Option BobView))
      (rec' : state.session.SessionRecord),
      Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints Rand) prm.a prm.b (.Ok true)
        (codeStores prm tk s h) (wireFrom w) (codeOps P.withCodeKeygen).fresh =
        .ok (res, rec') := by
  sorry

end

end Protocols.PQXDH
