/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Security
import Protocols.PQXDH.BAKE.Security
import Protocols.Models.PQXDHGen.Security.Fixtures
import ProtocolsTest.PQXDH.CodeSecurityFixtures

/-!
# Fixtures for the BAKE prekey store, rotation, and mixed-prekey statements

This file exercises the BAKE model and code-side definitions, premises, non-triviality bounds,
honest mixed-rotation and cross-epoch completion, adaptive branching across asymmetric prekey
modes, the full seven-case atomic check-and-mark replay suite, fixed-kind embedding, and
code-side total/fault premise joint satisfiability. Every named fixture theorem is proved with
zero `sorry` and zero `sorryAx` (checked in `ProtocolsTest/PQXDH/BAKEAxioms.lean`).

* **Group 1 (Finite-capacity accepting toy instance & non-trivial RHS < 1/2):** builds
  `bakeToyOps` (`Fin 8` curve keys, uniform `Fin 32` Kyber public keys, `Fin 4` keys, `δ = 0`,
  accepting signatures, and accepting/rejecting `bakeToyAE`) with finite-capacity `bakeToyAlloc`
  (`spkCap = 4`, `keyCap = 8`). Proves joint satisfiability of `DHReqs`, `KEMReqs`,
  `bakeToyAlloc.HasRoom`, `bakeIdleA.Within`, and `AEAD.PerfectlyCorrect bakeToyAE`, shows all
  ten concrete BAKE reductions have advantage `0` on `bakeIdleA`, and proves concrete
  `DH RHS = 1 / 4 < 1 / 2` and `KEM RHS = 3 / 16 < 1 / 2` at `opens = 2, rotates = 1, steps = 2`.
* **Group 2 (Honest mixed-rotation & cross-epoch completion):** exercises
  `openT .oneTime true → rotateEpoch → openT .lastResort false` and a cross-epoch wire combining
  epoch 0's signed prekey with epoch 1's last-resort Kyber prekey, proving key agreement `= 1`
  and `bakeAdvantage = 0 < 1 / 2`.
* **Group 3 (Adaptive asymmetric `(kind, hasOPK)` branching):** inspects a live bundle's Kyber
  public key to branch adaptively across both asymmetric modes `(.oneTime, false)` and
  `(.lastResort, true)`, with a post-challenge first `.lastResort` allocation on the odd branch.
* **Group 4 (Seven-case atomic check-and-mark replay suite):** proves all seven controls
  (duplicate triple with changed payload rejected, `.lastResort` fresh `base_key` accepted,
  `.oneTime` consumed blocks fresh `base_key`, rejected inner MAC preserves store for retry,
  double completion of one session rejected, cross-phase replay blocked, and ID capacity
  exhaustion fails closed).
* **Group 5 (Fixed-kind recovery & code-side total/fault joint satisfiability):** proves direct
  embedding equality on `UAKE.toyScheme` and `UAKE.idleA` without calling any deferred theorem,
  checks `embedFixed_within` and fixed-kind multiplier/collision identities, and builds separate
  joint-satisfiability witnesses for both total (`_extracted`) and unbundled (`_fault`) code-side
  BAKE statements.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT)
open Protocols.Models.PQXDHGen.BAKE
open Protocols.PQXDH
open Protocols.PQXDH.BAKE

namespace ProtocolsTest.PQXDH.BAKEFixtures

noncomputable section

open scoped Protocols.PQXDH

/-! ## Group 1: Finite-capacity accepting toy instance and concrete RHS < 1/2 -/

/-- Four-element symmetric key type for the finite-capacity BAKE toy instance (`|K|^3 = 64`). -/
structure BakeToyKey where
  /-- Key index in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- `BakeToyKey` is finite with cardinality `4`. -/
instance : Fintype BakeToyKey :=
  Fintype.ofEquiv (Fin 4)
    { toFun := BakeToyKey.mk
      invFun := BakeToyKey.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

private theorem card_bakeToyKey : Fintype.card BakeToyKey = 4 := by
  rw [Fintype.card_congr
    { toFun := BakeToyKey.val
      invFun := BakeToyKey.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }]
  exact Fintype.card_fin 4

/-- Uniform sampler for `BakeToyKey` drawn from `$[0..3]`. -/
instance : SampleableType BakeToyKey where
  selectElem := BakeToyKey.mk <$> $[0..3]
  evalDist_selectElem_eq_uniform := by
    intro _ _
    have : Nonempty BakeToyKey := ⟨⟨0⟩⟩
    apply MeasureTheory.Measure.ext_of_singleton
    intro x
    rw [ProbabilityTheory.uniformOn_univ_apply_singleton, card_bakeToyKey,
      ← prEvent_eq_evalDist_singleton, prEvent_map, ProbComp.prEvent_uniformFin]
    have hcard : (Finset.univ.filter fun i : Fin 4 => BakeToyKey.mk i = x).card = 1 := by
      cases x with
      | mk v =>
        have : (Finset.univ.filter fun i : Fin 4 => BakeToyKey.mk i = ⟨v⟩) = {v} := by
          ext i; simp
        rw [this, Finset.card_singleton]
    rw [hcard]
    norm_num

/-- Carrier types of the finite-capacity BAKE toy instance (`Fin 8` EC, `Fin 32` Kyber PK,
`BakeToyKey` of cardinality `4`, and `ℕ` prekey IDs). -/
abbrev bakeToyTypes : Types where
  Pub := Fin 8
  Priv := Fin 8
  PK := Fin 32
  SK := Fin 32
  Bytes := ℕ
  CT := Unit
  Sig := Unit
  Key := BakeToyKey
  Err := Unit
  Addr := Unit
  Id := ℕ
  Ver := Unit
  Record := Unit
  Tail := Unit

/-- Bob's fixed EC identity key pair in the toy instance. -/
def bakeToyIK : EC bakeToyTypes := (0, 0)

/-- Accepting BAKE toy operations: deterministic EC keygen `(0, 0)`, uniform Kyber keygen over
`Fin 32` (`εpk = 1/32`), uniform Alice base key over `Fin 8` (`εdh = 1/8`), injective disjoint
EC/PQ encodings, accepting signatures (`verify = true`), and exact `δ = 0` decapsulation. -/
def bakeToyOps : Ops bakeToyTypes where
  ecKeys := pure (0, 0)
  pqKeys := (fun p : Fin 32 => (p, p)) <$> $[0..31]
  agree x Y := .ok (x + Y).val
  canonical _ := true
  encodeEC X := X.val
  encodePQ pk := 8 + pk.val
  sign _ _ := pure (.ok ())
  verify _ _ _ := true
  aliceDraw _ :=
    (fun x : Fin 8 =>
      ((.ok (x, x) : Ans bakeToyTypes (EC bakeToyTypes)),
       (.ok (0, ()) : Ans bakeToyTypes (ℕ × Unit)))) <$> $[0..7]
  decaps _ _ := .ok 0
  derive _ _ _ _ _ := .ok ⟨⟨0⟩, ⟨0⟩, 0, ⟨0⟩⟩
  account _ _ _ _ := .ok false
  reuse _ r := (.ok false, r)
  fresh := ()
  preKyber _ := false
  untrusted _ := ()
  badSignature := ()
  badBase := ()
  oldVersion := ()
  missingKyberId := ()
  missingCiphertext := ()
  unknownSigned := ()
  unknownKyber := ()
  unknownOne := ()

/-- Toy AEAD with a genuine accepting ciphertext `(true, m)` and a genuine rejecting ciphertext
`(false, m)`. -/
def bakeToyAE :
    AEAD.Scheme ProbComp Bool BakeToyKey (Fin 8 × Fin 8 × Fin 32) (Bool × Bool) where
  encrypt _ _ m := pure (true, m)
  decrypt _ _ c := if c.1 then some c.2 else none

/-- Finite-capacity ID allocator for `bakeToyTypes` (`spkCap = 4`, `keyCap = 8`). -/
def bakeToyAlloc : IdAlloc bakeToyTypes where
  spkCap := 4
  keyCap := 8
  spkId := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  kyberId := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  opkId := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

/-- Public constants for `bakeToyTypes`. -/
def bakeToyPrm : UParams bakeToyTypes :=
  ⟨(), (), (), (), fun _ => 0, fun _ => 0⟩

/-- Valid EC key pairs have matching public and private halves. -/
def bakeToyValid : EC bakeToyTypes → Prop := fun k => k.1 = k.2

/-- Every natural-number byte string is good. -/
def bakeToyGood : ℕ → Prop := fun _ => True

/-- Toy Kyber secret encoding into `bakeToyTypes.Bytes`. -/
def bakeToyEnc : BakeToyKey → ℕ := fun _ => 0

/-- Explicit fresh-input witness avoiding every first coordinate in `L`. -/
def bakeToyFreshIn (L : List (Protocols.Models.PQXDHGen.UAKE.GIn bakeToyTypes)) :
    Protocols.Models.PQXDHGen.UAKE.GIn bakeToyTypes :=
  ((L.map Prod.fst).sum + 1, 0, 0, none)

/-- The concrete BAKE model scheme on `bakeToyOps`, `bakeToyAE`, `bakeToyPrm`, `bakeToyAlloc`. -/
abbrev bakeToyScheme :
    BakeScheme ProbComp BakeToyKey (AliceLT bakeToyTypes Bool) (EC bakeToyTypes)
      (UMsg bakeToyTypes (Bool × Bool)) :=
  bakeInitiator bakeToyOps bakeToyAE bakeToyPrm bakeToyAlloc true

/-- Partnering for `bakeToyScheme`. -/
abbrev bakeToyPartnering : BakePartnering bakeToyScheme :=
  bakePartnering bakeToyOps bakeToyAE bakeToyPrm bakeToyAlloc true

/-- Zero-query BAKE adversary that guesses `false`. -/
def bakeIdleA {m : Type → Type} {K UK TK W : Type} {proto : BakeScheme m K UK TK W} :
    BakeAdversary proto :=
  ⟨Unit, fun _ _ => pure (), fun _ _ => pure false⟩

/-- Non-triviality budget: `opens = 2, rotates = 1, steps = 2, challenges = 2` (post = 0). -/
def nonTrivBudget : BakeBudget :=
  ⟨⟨2, 1, 2, 2, 0, 0⟩, BakePhaseBudget.zero⟩

/-- `bakeIdleA` satisfies every BAKE budget. -/
theorem bakeIdleA_within {m : Type → Type} {K UK TK W : Type}
    {proto : BakeScheme m K UK TK W} (β : BakeBudget) :
    (bakeIdleA : BakeAdversary proto).Within β :=
  ⟨fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
   fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩

/-- Shared model requirements hold at `bakeToyOps`. -/
theorem bakeToy_modelReqs :
    Protocols.Models.PQXDHGen.UAKE.ModelReqs bakeToyOps bakeToyValid (fun _ => True)
      bakeToyGood (fun _ => True) where
  ecValid := by
    intro k hk
    simp only [bakeToyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hk
    subst hk
    rfl
  pqShape := fun _ _ => trivial
  aliceDrawValid := by
    intro _ _ z hz
    simp only [ExceptT.stM_eq, bakeToyOps, MonadAttach.support_map, ProbComp.support_uniformFin,
      Nat.reduceAdd, Set.image_univ, Set.mem_range] at hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨(x, x), 0, (), rfl, rfl, trivial, trivial⟩
  agreeSymm := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ha hb
    simp only [bakeToyValid] at ha hb
    subst ha hb
    exact ⟨(a + b).val, trivial, rfl, by simp [bakeToyOps, add_comm]⟩
  agreeGood := fun _ _ _ _ _ => trivial
  agreeErrorPublic := fun _ _ _ _ _ => iff_of_eq rfl
  deriveReturns := fun _ _ _ _ _ _ _ _ _ _ => ⟨⟨⟨0⟩, ⟨0⟩, 0, ⟨0⟩⟩, rfl, rfl⟩
  signReturns := by
    intro _ _ _ z hz
    simp only [ExceptT.stM_eq, bakeToyOps, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    exact ⟨(), hz⟩
  freshNoReuse := fun _ => rfl
  encodeSeparated := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk X hX
      simp only [bakeToyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact Fin.ext hX
    · intro k hk pk hpk
      simp only [bakeToyOps, ExceptT.stM_eq, MonadAttach.support_map, ProbComp.support_uniformFin,
        Nat.reduceAdd, Set.image_univ, Set.mem_range] at hk
      obtain ⟨p, rfl⟩ := hk
      exact Fin.ext (by simp [bakeToyOps] at hpk; omega)
    · intro k hk pk
      simp only [bakeToyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hk
      subst hk
      simp [bakeToyOps]
    · intro k hk X hX
      have hlt := X.isLt
      simp only [bakeToyOps] at hX
      omega

/-- Diffie-Hellman requirements hold at `bakeToyOps` with `εdh = 1 / 8`. -/
theorem bakeToy_dhReqs :
    Protocols.Models.PQXDHGen.UAKE.DHReqs bakeToyOps bakeToyValid (fun _ => True)
      bakeToyGood (fun _ => True) (1 / 8) where
  toModelReqs := bakeToy_modelReqs
  decapsGood := fun _ _ _ _ _ => trivial
  agreeUnpredictable := by
    intro pk b _ d
    classical
    have hc : (Finset.univ.filter fun x : Fin 8 =>
        ∃ a : EC bakeToyTypes, (Except.ok (x, x) : Ans bakeToyTypes (EC bakeToyTypes)) = .ok a ∧
          bakeToyOps.agree a.2 b.1 = .ok d).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Except.ok.injEq] at hx hy
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨a', rfl, ha'⟩ := hy
      simp only [bakeToyOps, Except.ok.injEq] at ha ha'
      exact add_right_cancel (Fin.ext (ha.trans ha'.symm))
    change (Pr{let z ← (fun x : Fin 8 =>
      ((.ok (x, x) : Ans bakeToyTypes (EC bakeToyTypes)),
       (.ok (0, ()) : Ans bakeToyTypes (ℕ × Unit)))) <$> $[0..7]}[∃ a, z.1 = .ok a ∧
        bakeToyOps.agree a.2 b.1 = .ok d]).toReal ≤ 1 / 8
    rw [prEvent_map, ProbComp.prEvent_uniformFin]
    dsimp only
    calc _ ≤ ((1 : ℝ≥0∞) / (((7 : ℕ) : ℝ≥0∞) + 1)).toReal := by
          apply ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity))
          gcongr
          exact_mod_cast hc
      _ = 1 / 8 := by norm_num

/-- KEM requirements hold at `bakeToyOps` with `εpk = 1 / 32`, `δ = 0`, and `bakeToyFreshIn`. -/
theorem bakeToy_kemReqs (β : AKE.UAKE.Budget) :
    Protocols.Models.PQXDHGen.UAKE.KEMReqs bakeToyOps bakeToyEnc bakeToyValid (fun _ => True)
      bakeToyGood (fun _ => True) (1 / 32) 0 β bakeToyFreshIn where
  toModelReqs := bakeToy_modelReqs
  pkUnpredictable := by
    intro pk
    classical
    have hc : (Finset.univ.filter fun p : Fin 32 => p = pk).card = 1 := by
      have : (Finset.univ.filter fun p : Fin 32 => p = pk) = {pk} := by
        ext p; simp
      rw [this, Finset.card_singleton]
    change (Pr{let k ← (fun p : Fin 32 => (p, p)) <$> $[0..31]}[k.1 = pk]).toReal ≤ 1 / 32
    rw [prEvent_map, ProbComp.prEvent_uniformFin]
    dsimp only
    rw [hc]
    norm_num
  kemDeltaCorrect := by
    rw [Protocols.Models.PQXDHGen.KemDeltaCorrect, Protocols.Models.PQXDHGen.kemOf_deltaCorrect_iff,
      (prEvent_eq_one_iff _ _).2]
    · simp
    intro b hb
    simp only [Protocols.Models.PQXDHGen.kemOK, bakeToyOps, ExceptT.stM_eq, bind_map_left,
      mem_support_bind_iff, ProbComp.support_uniformFin, Nat.reduceAdd, Set.mem_univ, true_and,
      MonadAttach.support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨_, _, rfl⟩ := hb
    rfl
  deltaNeTop := by simp
  encGood := fun _ => trivial
  freshInGood := by
    intro L _
    refine ⟨⟨trivial, trivial, trivial, fun _ _ => trivial⟩, fun h => ?_⟩
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) h)
    simp [bakeToyFreshIn] at this

/-- `bakeToyAE` is perfectly correct. -/
theorem bakeToyAE_perfectlyCorrect : AEAD.PerfectlyCorrect bakeToyAE := by
  intro msg ad
  rw [prEvent_eq_one_iff]
  intro b hb
  simpa [AEAD.CorrectExp, bakeToyAE] using hb

/-- **Group 1 joint satisfiability:** `DHReqs`, `KEMReqs`, `bakeToyAlloc.HasRoom`,
`bakeIdleA.Within`, and `AEAD.PerfectlyCorrect bakeToyAE` all hold simultaneously at
`nonTrivBudget` (`opens = 2, rotates = 1, steps = 2, challenges = 2`). -/
theorem bakeToy_jointSat_nonTriv :
    Protocols.Models.PQXDHGen.UAKE.DHReqs bakeToyOps bakeToyValid (fun _ => True)
      bakeToyGood (fun _ => True) (1 / 8) ∧
    Protocols.Models.PQXDHGen.UAKE.KEMReqs bakeToyOps bakeToyEnc bakeToyValid (fun _ => True)
      bakeToyGood (fun _ => True) (1 / 32) 0 nonTrivBudget.toUAKE bakeToyFreshIn ∧
    bakeToyAlloc.HasRoom nonTrivBudget ∧
    (bakeIdleA : BakeAdversary bakeToyScheme).Within nonTrivBudget ∧
    AEAD.PerfectlyCorrect bakeToyAE :=
  ⟨bakeToy_dhReqs, bakeToy_kemReqs _, ⟨by decide, by decide⟩, bakeIdleA_within _,
   bakeToyAE_perfectlyCorrect⟩

/-! ### Exact zero advantage of all ten concrete BAKE reductions on `bakeIdleA` -/

/-- Predicate selecting non-uniform (`Sum.inr`) queries in `unifSpec + spec`. -/
private def isInrQuery {ι : Type} : ℕ ⊕ ι → Prop
  | .inl _ => False
  | .inr _ => True

private instance {ι : Type} : DecidablePred (@isInrQuery ι) := fun
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

/-- A computation making zero `Sum.inr` queries produces the same output under any two
implementations of `spec` wrapped with `AEAD.withUnif`. -/
private theorem simulateQ_withUnif_eq_of_no_inr {ι σ α : Type} {spec : OracleSpec ι}
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (c : OracleComp (unifSpec + spec) α) (hc : c.IsQueryBoundP isInrQuery 0) (s : σ) :
    (simulateQ (AEAD.withUnif impl₁) c).run s = (simulateQ (AEAD.withUnif impl₂) c).run s := by
  induction c using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hc
    cases q with
    | inr r => simp [isInrQuery] at hc
    | inl u =>
      simp only [isInrQuery, not_false_eq_true, ↓reduceIte] at hc
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        AEAD.withUnif, QueryImpl.add_apply_inl, QueryImpl.liftTarget, PFunctor.Handler.liftTarget,
        HasQuery.toQueryImpl_apply, StateT.run_bind]
      change ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) u >>=
            fun a => pure (a, s)) >>=
          fun p => (simulateQ (AEAD.withUnif impl₁) (k p.1)).run p.2) =
        ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) u >>=
            fun a => pure (a, s)) >>=
          fun p => (simulateQ (AEAD.withUnif impl₂) (k p.1)).run p.2)
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun x => ih x (hc.2 x) s

/-- A computation making zero `Sum.inr` queries leaves the `StateT` state of `AEAD.withUnif`
unchanged on every execution in its support. -/
private theorem simulateQ_withUnif_preserves_of_no_inr {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (c : OracleComp (unifSpec + spec) α) (hc : c.IsQueryBoundP isInrQuery 0) (s : σ) :
    ∀ p ∈ support ((simulateQ (AEAD.withUnif impl) c).run s), p.2 = s := by
  induction c using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro p hp
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
      Set.mem_singleton_iff] at hp
    subst hp; rfl
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hc
    cases q with
    | inr r => simp [isInrQuery] at hc
    | inl u =>
      simp only [isInrQuery, not_false_eq_true, ↓reduceIte] at hc
      intro p hp
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        AEAD.withUnif, QueryImpl.add_apply_inl, QueryImpl.liftTarget, PFunctor.Handler.liftTarget,
        HasQuery.toQueryImpl_apply, StateT.run_bind] at hp
      change p ∈ support ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp) u >>=
          fun a => pure (a, s)) >>= fun q => (simulateQ (AEAD.withUnif impl) (k q.1)).run q.2) at hp
      simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hp
      obtain ⟨x, _, hx⟩ := hp
      exact ih x (hc.2 x) s p hx

/-- Lifting any `ProbComp` into `unifSpec + spec` makes zero `Sum.inr` queries. -/
private theorem isQueryBoundP_liftM_no_inr {ι α : Type} {spec : OracleSpec ι} (c : ProbComp α) :
    (liftM c : OracleComp (unifSpec + spec) α).IsQueryBoundP isInrQuery 0 := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    have hstep :
        (liftM ((liftM (OracleSpec.query (spec := unifSpec) q) : ProbComp _) >>= k) :
          OracleComp (unifSpec + spec) α) =
        (liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inl q)) :
          OracleComp (unifSpec + spec) _) >>= fun x => liftM (k x) :=
      liftM_bind _ _
    rw [hstep, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl not_false, ih⟩

/-- Binding two computations with zero `P`-queries yields zero `P`-queries. -/
private theorem isQueryBoundP_bind_zero {ι α β : Type} {spec : OracleSpec ι}
    {P : spec.Domain → Prop} [DecidablePred P]
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (hx : mx.IsQueryBoundP P 0) (hf : ∀ a, (f a).IsQueryBoundP P 0) :
    (mx >>= f).IsQueryBoundP P 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hx
    rw [bind_assoc, isQueryBoundP_query_bind_iff]
    by_cases hq : P q
    · simp only [hq, ↓reduceIte, not_true_eq_false, false_or, lt_self_iff_false] at hx
      exact hx.1.elim
    · simp only [hq, ↓reduceIte] at hx ⊢
      exact ⟨Or.inl not_false, fun u => ih u (hx.2 u)⟩

@[simp] private theorem bakeIdleA_reindex {m m' : Type → Type} {K UK TK TK' W : Type}
    {proto : BakeScheme m K UK TK W} {proto' : BakeScheme m' K UK TK' W} :
    (bakeIdleA (proto := proto)).reindex (proto' := proto') = bakeIdleA := rfl

/-- `bakeSimChallenge` against `bakeIdleA` reduces directly to `proto.setup`, `proto.U.init`,
and `proto.U.output`. -/
private theorem bakeSimChallenge_idle {m : Type → Type} [Monad m] [LawfulMonad m]
    {K UK TK W : Type} {proto : BakeScheme m K UK TK W} (lift : ProbCompLift m) :
    bakeSimChallenge (proto := proto) lift bakeIdleA =
      (do
        let (uk, tk, st0) ← proto.setup
        let u0 ← proto.U.init uk
        let (tr0, c0) := AKE.UAKE.recordOpt ⟨[]⟩ u0.opening 0
        let k0 ← proto.U.output u0.state
        pure (⟨k0.join, tr0, []⟩, ⟨c0, ⟨u0.state, tr0⟩, false, [], st0⟩, tk)) := by
  unfold bakeSimChallenge bakeChallengeSession
  simp only [bind_assoc]
  refine bind_congr fun ⟨uk, tk, st0⟩ => ?_
  refine bind_congr fun u0 => ?_
  simp only [bakeIdleA, simulateQ_pure, StateT.run_pure, pure_bind, List.map_nil]

/-- `bakeSimRun` against `bakeIdleA` reduces directly to `proto.setup`, uniform `b`,
`proto.U.init`, and `proto.U.output`. -/
private theorem bakeSimRun_idle {m : Type → Type} [Monad m] [LawfulMonad m]
    {K UK TK W : Type} [SampleableType K] {proto : BakeScheme m K UK TK W}
    (lift : ProbCompLift m) :
    bakeSimRun (proto := proto) lift bakeIdleA =
      (do
        let (uk, tk, st0) ← proto.setup
        let b ← lift.liftProbComp ($ᵗ Bool)
        let u0 ← proto.U.init uk
        let (tr0, c0) := AKE.UAKE.recordOpt ⟨[]⟩ u0.opening 0
        let k0 ← proto.U.output u0.state
        let _ ← if k0.join.isNone then pure none else some <$> lift.liftProbComp ($ᵗ K)
        let env : BakeEnv proto := ⟨c0, ⟨u0.state, tr0⟩, false, [], st0⟩
        let envPo : BakeEnv proto := { env with challengeDone := true }
        pure ⟨⟨k0.join, tr0, []⟩, env, tk, envPo, b, false⟩) := by
  unfold bakeSimRun bakeChallengeSession
  simp only [bind_assoc]
  refine bind_congr fun ⟨uk, tk, st0⟩ => ?_
  refine bind_congr fun b => ?_
  refine bind_congr fun u0 => ?_
  simp only [bakeIdleA, simulateQ_pure, StateT.run_pure, pure_bind, List.map_nil]

/-- Running a `ProbCompLift.ofMonadLift` call inside `StateT σ (OracleComp (unifSpec + spec))`
expands directly to `liftM` followed by threading the state unchanged. -/
private theorem stateT_run_ofLift {ι σ α : Type} {spec : OracleSpec ι}
    (x : ProbComp α) (s : σ) :
    (letI : MonadLiftT ProbComp (StateT σ (OracleComp (unifSpec + spec))) :=
      instMonadLiftTOfMonadLift ProbComp (OracleComp (unifSpec + spec)) _
    ((ProbCompLift.ofMonadLift (StateT σ (OracleComp (unifSpec + spec)))).liftProbComp x).run s) =
      (liftM x : OracleComp (unifSpec + spec) α) >>= fun a => pure (a, s) := by
  simp [ProbCompLift.ofMonadLift, MonadHom.ofLift, StateT.run_monadLift]

/-- Reduction 1 (`bakeSigRed`): on `bakeIdleA`, `bakeSigRed` outputs the already-signed epoch-0
signed prekey `(encodeEC spk0.1, σspk0)`, so its winning probability is `0` even with accepting
signatures (`verify = true`). -/
theorem bakeToy_sigRed_idle_zero (notion : Protocols.Models.PQXDHGen.UAKE.Notion) :
    (bakeSigRed (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm) (alloc := bakeToyAlloc)
      (msg := true) notion (bakeIdleA : BakeAdversary bakeToyScheme)).advantage = 0 := by
  rw [SignatureAlg.JointAdversary.advantage, prEvent_eq_zero_iff]
  intro res hres
  unfold SignatureAlg.jointUnforgeableExp Protocols.Models.PQXDHGen.UAKE.sigOf bakeSigRed at hres
  simp only [bakeIdleA_reindex] at hres
  rw [mem_support_bind_iff] at hres
  obtain ⟨⟨ikPub, ikPriv⟩, hik, hres⟩ := hres
  simp only [bakeToyOps, MonadAttach.support_pure, Set.mem_singleton_iff] at hik
  cases hik
  rw [mem_support_bind_iff] at hres
  obtain ⟨⟨⟨m, σ⟩, signed⟩, hsim, hres⟩ := hres
  simp only [bakeToyOps, liftM_pure, pure_bind, bind_assoc, BakeRedState.init,
    simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, id_map, SignatureAlg.jointImpl,
    QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, HasQuery.instOfMonadLift_query,
    StateT.run_modify] at hsim
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsim
  simp only [bakeToyOps, pure_bind, MonadAttach.support_pure, Set.mem_singleton_iff] at hres
  subst hres
  simp

/-- Reduction 2 (`bakeOdhRed₅`): on `bakeIdleA`, `bakeOdhRed₅` issues zero `GenODH` queries, so
both worlds have identical output distributions and advantage `0`. -/
theorem bakeToy_odhRed5_idle_zero (epochs : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genODHAdvantage bakeToyGood
      (bakeOdhRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) epochs) =
      0 := by
  have hq : ∀ bpub,
      ((bakeOdhRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme)
        epochs).run bpub).IsQueryBoundP isInrQuery 0 := by
    intro bpub
    unfold bakeOdhRed₅
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimChallenge_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun targetEp =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, dummyPriv, st0⟩ => ?_
      simp [bakeSim, bakeU, bakeOdhHooks, StateT.run_pure]
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenODHExp bakeToyOps bakeToyGood
        (bakeOdhRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) epochs)
        true =
      Protocols.Models.PQXDHGen.UAKE.GenODHExp bakeToyOps bakeToyGood
        (bakeOdhRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) epochs)
        false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenODHExp]
    refine bind_congr fun b => ?_
    rw [simulateQ_withUnif_eq_of_no_inr _ _ _ (hq b.1)]
  simp [Protocols.Models.PQXDHGen.UAKE.genODHAdvantage, heq]

/-- Reduction 3 (`bakeOdhRed₆`): on `bakeIdleA`, `bakeOdhRed₆` issues zero `GenODH` queries, so
both worlds have identical output distributions and advantage `0`. -/
theorem bakeToy_odhRed6_idle_zero (epochs : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genODHAdvantage bakeToyGood
      (bakeOdhRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) epochs) =
      0 := by
  have hq : ∀ bpub,
      ((bakeOdhRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme)
        epochs).run bpub).IsQueryBoundP isInrQuery 0 := by
    intro bpub
    unfold bakeOdhRed₆
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimRun_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun targetEp =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, dummyPriv, st0⟩ => ?_
      simp only [bakeSim, bakeU, bakeOdhHooks, StateT.run_bind, StateT.run_pure, stateT_run_ofLift,
        AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
        Option.join_none, Option.isNone_none, ↓reduceIte, pure_bind, bind_assoc]
      exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ => by simp
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenODHExp bakeToyOps bakeToyGood
        (bakeOdhRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) epochs)
        true =
      Protocols.Models.PQXDHGen.UAKE.GenODHExp bakeToyOps bakeToyGood
        (bakeOdhRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) epochs)
        false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenODHExp]
    refine bind_congr fun b => ?_
    rw [simulateQ_withUnif_eq_of_no_inr _ _ _ (hq b.1)]
  simp [Protocols.Models.PQXDHGen.UAKE.genODHAdvantage, heq]

/-- Reduction 4 (`bakeCcaRed₅`): on `bakeIdleA`, `bakeCcaRed₅` issues zero `GenINDCCA` queries
and has advantage `0`. -/
theorem bakeToy_ccaRed5_idle_zero (slots : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage bakeToyEnc
      (bakeCcaRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots) =
      0 := by
  have hq : ∀ pkS,
      ((bakeCcaRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme)
        slots).run pkS).IsQueryBoundP isInrQuery 0 := by
    intro pkS
    unfold bakeCcaRed₅
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimChallenge_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun slot =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun pq =>
          isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
      simp [bakeSim, bakeU, bakeCcaHooks, StateT.run_pure]
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp bakeToyOps bakeToyEnc
        (bakeCcaRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        true =
      Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp bakeToyOps bakeToyEnc
        (bakeCcaRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp, StateT.run']
    refine bind_congr fun pq => ?_
    congr 1
    exact simulateQ_withUnif_eq_of_no_inr _ _ _ (hq pq.1) _
  simp [Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage, heq]

/-- Reduction 5 (`bakeCcaRed₆`): on `bakeIdleA`, `bakeCcaRed₆` issues zero `GenINDCCA` queries
and has advantage `0`. -/
theorem bakeToy_ccaRed6_idle_zero (slots : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage bakeToyEnc
      (bakeCcaRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots) =
      0 := by
  have hq : ∀ pkS,
      ((bakeCcaRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme)
        slots).run pkS).IsQueryBoundP isInrQuery 0 := by
    intro pkS
    unfold bakeCcaRed₆
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimRun_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun slot =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun pq =>
          isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
      simp only [bakeSim, bakeU, bakeCcaHooks, StateT.run_bind, StateT.run_pure, stateT_run_ofLift,
        AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
        Option.join_none, Option.isNone_none, ↓reduceIte, pure_bind, bind_assoc]
      exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ => by simp
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp bakeToyOps bakeToyEnc
        (bakeCcaRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        true =
      Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp bakeToyOps bakeToyEnc
        (bakeCcaRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp, StateT.run']
    refine bind_congr fun pq => ?_
    congr 1
    exact simulateQ_withUnif_eq_of_no_inr _ _ _ (hq pq.1) _
  simp [Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage, heq]

/-- Reduction 6 (`bakePrfRed₅`): on `bakeIdleA`, `bakePrfRed₅` issues zero `GenPRF` queries and
has advantage `0`. -/
theorem bakeToy_prfRed5_idle_zero (slots : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage bakeToyGood bakeToyEnc
      (bakePrfRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots) =
      0 := by
  have hq :
      ((bakePrfRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme)
        slots).run).IsQueryBoundP isInrQuery 0 := by
    unfold bakePrfRed₅
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimChallenge_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun slot =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨pkS, skS⟩ =>
          isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
      simp [bakeSim, bakeU, bakePrfHooks, StateT.run_pure]
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenPRFExp bakeToyOps bakeToyGood bakeToyEnc
        (bakePrfRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        true =
      Protocols.Models.PQXDHGen.UAKE.GenPRFExp bakeToyOps bakeToyGood bakeToyEnc
        (bakePrfRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenPRFExp, StateT.run']
    refine bind_congr fun k => ?_
    congr 1
    exact simulateQ_withUnif_eq_of_no_inr _ _ _ hq _
  simp [Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage, heq]

/-- Reduction 7 (`bakePrfRed₆`): on `bakeIdleA`, `bakePrfRed₆` issues zero `GenPRF` queries and
has advantage `0`. -/
theorem bakeToy_prfRed6_idle_zero (slots : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage bakeToyGood bakeToyEnc
      (bakePrfRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots) =
      0 := by
  have hq :
      ((bakePrfRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme)
        slots).run).IsQueryBoundP isInrQuery 0 := by
    unfold bakePrfRed₆
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimRun_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun slot =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨pkS, skS⟩ =>
          isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
      simp only [bakeSim, bakeU, bakePrfHooks, StateT.run_bind, StateT.run_pure, stateT_run_ofLift,
        AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
        Option.join_none, Option.isNone_none, ↓reduceIte, pure_bind, bind_assoc]
      exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ => by simp
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenPRFExp bakeToyOps bakeToyGood bakeToyEnc
        (bakePrfRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        true =
      Protocols.Models.PQXDHGen.UAKE.GenPRFExp bakeToyOps bakeToyGood bakeToyEnc
        (bakePrfRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) (bakeIdleA : BakeAdversary bakeToyScheme) slots)
        false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenPRFExp, StateT.run']
    refine bind_congr fun k => ?_
    congr 1
    exact simulateQ_withUnif_eq_of_no_inr _ _ _ hq _
  simp [Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage, heq]

/-- Reduction 8 (`bakePrfHitRed`): on `bakeIdleA`, `rst.dhA = none`, so `bakePrfHitRed` skips its
final `GenPRF` query and has advantage `0`. -/
theorem bakeToy_prfHitRed_idle_zero (slots : ℕ) :
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage bakeToyGood bakeToyEnc
      (bakePrfHitRed (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) bakeToyFreshIn
        (bakeIdleA : BakeAdversary bakeToyScheme) slots) = 0 := by
  have hq :
      ((bakePrfHitRed (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) bakeToyFreshIn
        (bakeIdleA : BakeAdversary bakeToyScheme) slots).run).IsQueryBoundP isInrQuery 0 := by
    unfold bakePrfHitRed
    split_ifs
    · simp
    · simp only [bakeIdleA_reindex, bakeSimRun_idle]
      refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun slot =>
        isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨pkS, skS⟩ =>
          isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
      simp only [bakeSim, bakeU, bakePrfHooks, BakeRedState.init, StateT.run_bind,
        StateT.run_pure, stateT_run_ofLift, AKE.UAKE.Party.InitResult.state,
        AKE.UAKE.Party.InitResult.opening, Option.join_none, Option.isNone_none,
        Option.isSome_none, Bool.not_false, ↓reduceIte, pure_bind, bind_assoc]
      exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ => by simp
  have heq :
      Protocols.Models.PQXDHGen.UAKE.GenPRFExp bakeToyOps bakeToyGood bakeToyEnc
        (bakePrfHitRed (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) bakeToyFreshIn
          (bakeIdleA : BakeAdversary bakeToyScheme) slots) true =
      Protocols.Models.PQXDHGen.UAKE.GenPRFExp bakeToyOps bakeToyGood bakeToyEnc
        (bakePrfHitRed (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
          (alloc := bakeToyAlloc) (msg := true) bakeToyFreshIn
          (bakeIdleA : BakeAdversary bakeToyScheme) slots) false := by
    simp only [Protocols.Models.PQXDHGen.UAKE.GenPRFExp, StateT.run']
    refine bind_congr fun k => ?_
    congr 1
    exact simulateQ_withUnif_eq_of_no_inr _ _ _ hq _
  simp [Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage, heq]

/-- Reduction 9 (`bakeAeRed₅`): on `bakeIdleA`, `bakeAeRed₅` makes zero AEAD oracle calls, so its
`INT_CTXT_D` advantage is `0`. -/
theorem bakeToy_aeRed5_idle_zero (notion : Protocols.Models.PQXDHGen.UAKE.Notion) :
    AEAD.INT_CTXT_D_Advantage
      (bakeAeRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) notion
        (bakeIdleA : BakeAdversary bakeToyScheme)) = 0 := by
  have hq :
      ((bakeAeRed₅ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) notion
        (bakeIdleA : BakeAdversary bakeToyScheme)).run).IsQueryBoundP isInrQuery 0 := by
    unfold bakeAeRed₅
    simp only [bakeIdleA_reindex, bakeSimChallenge_idle]
    refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun dummy =>
      isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
    simp [bakeSim, bakeU, bakeAeHooks, StateT.run_pure]
  rw [AEAD.INT_CTXT_D_Advantage, AEAD.INT_CTXT_D_Game, ENNReal.toReal_eq_zero_iff]
  left
  rw [prEvent_eq_zero_iff]
  intro b hb
  simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨k, -, p, hp, rfl⟩ := hb
  have hst := simulateQ_withUnif_preserves_of_no_inr (AEAD.ctxtDecImpl bakeToyAE k) _ hq
    ([], false) p hp
  simp [hst]

/-- Reduction 10 (`bakeAeRed₆`): on `bakeIdleA`, `bakeAeRed₆` makes zero AEAD oracle calls, so
its `INT_CTXT_D` advantage is `0`. -/
theorem bakeToy_aeRed6_idle_zero (notion : Protocols.Models.PQXDHGen.UAKE.Notion) :
    AEAD.INT_CTXT_D_Advantage
      (bakeAeRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) notion
        (bakeIdleA : BakeAdversary bakeToyScheme)) = 0 := by
  have hq :
      ((bakeAeRed₆ (o := bakeToyOps) (ae := bakeToyAE) (prm := bakeToyPrm)
        (alloc := bakeToyAlloc) (msg := true) notion
        (bakeIdleA : BakeAdversary bakeToyScheme)).run).IsQueryBoundP isInrQuery 0 := by
    unfold bakeAeRed₆
    simp only [bakeIdleA_reindex, bakeSimRun_idle]
    refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun dummy =>
      isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun ⟨uk, ikB, st0⟩ => ?_
    simp only [bakeSim, bakeU, bakeAeHooks, StateT.run_bind, StateT.run_pure, stateT_run_ofLift,
      AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
      Option.join_none, Option.isNone_none, ↓reduceIte, pure_bind, bind_assoc]
    exact isQueryBoundP_bind_zero (isQueryBoundP_liftM_no_inr _) fun _ => by simp
  rw [AEAD.INT_CTXT_D_Advantage, AEAD.INT_CTXT_D_Game, ENNReal.toReal_eq_zero_iff]
  left
  rw [prEvent_eq_zero_iff]
  intro b hb
  simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨k, -, p, hp, rfl⟩ := hb
  have hst := simulateQ_withUnif_preserves_of_no_inr (AEAD.ctxtDecImpl bakeToyAE k) _ hq
    ([], false) p hp
  simp [hst]

/-- **Group 1 DH non-triviality (`RHS = 1 / 4 < 1 / 2`):** on the accepting finite-capacity toy
instance at `nonTrivBudget` (`opens = 2, rotates = 1, steps = 2`), the exact right-hand side of
`pqxdh_bake_secure_dh` evaluates to `1 / 4 < 1 / 2` (proved directly without calling any deferred
headline). -/
theorem bakeToy_dh_rhs_lt_half :
    let A : BakeAdversary bakeToyScheme := bakeIdleA
    let β := nonTrivBudget
    (bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * (1 / 8)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage bakeToyGood
            (bakeOdhRed₅ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage bakeToyGood
            (bakeOdhRed₆ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) < 1 / 2 := by
  dsimp only
  rw [bakeToy_sigRed_idle_zero, bakeToy_odhRed5_idle_zero, bakeToy_odhRed6_idle_zero,
    bakeToy_aeRed5_idle_zero, bakeToy_aeRed6_idle_zero]
  norm_num [nonTrivBudget]

/-- **Group 1 KEM non-triviality (`RHS = 3 / 16 < 1 / 2`):** on the accepting finite-capacity toy
instance at `nonTrivBudget` (`opens = 2, rotates = 1, steps = 2`), the exact right-hand side of
`pqxdh_bake_secure_kem` evaluates to `3 / 16 < 1 / 2` (proved directly without calling any
deferred headline). -/
theorem bakeToy_kem_rhs_lt_half :
    let A : BakeAdversary bakeToyScheme := bakeIdleA
    let β := nonTrivBudget
    (bakeSigRed .kem A).advantage.toReal + bakeCollTerm β (1 / 32)
      + (bakeMult β : ℝ) * (0 : ℝ≥0∞).toReal
      + (bakeMult β : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage bakeToyEnc
              (bakeCcaRed₅ A (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage bakeToyGood bakeToyEnc
              (bakePrfRed₅ A (bakeMult β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (bakeMult β : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage bakeToyEnc
              (bakeCcaRed₆ A (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage bakeToyGood bakeToyEnc
              (bakePrfRed₆ A (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage bakeToyGood bakeToyEnc
              (bakePrfHitRed bakeToyFreshIn A (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card bakeToyTypes.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) < 1 / 2 := by
  dsimp only
  rw [bakeToy_sigRed_idle_zero, bakeToy_ccaRed5_idle_zero, bakeToy_ccaRed6_idle_zero,
    bakeToy_prfRed5_idle_zero, bakeToy_prfRed6_idle_zero, bakeToy_prfHitRed_idle_zero,
    bakeToy_aeRed5_idle_zero, bakeToy_aeRed6_idle_zero]
  rw [card_bakeToyKey]
  norm_num [nonTrivBudget, BakePhaseBudget.zero, bakeCollTerm, bakeMult]

/-! ## Group 2: Honest mixed-rotation and cross-epoch completion -/

/-- Default fallback wire message for BAKE toy adversaries. -/
def bakeToyFallback : UMsg bakeToyTypes (Bool × Bool) :=
  .confirmation (false, false)

/-- Concrete honest adversary performing `openT .oneTime true`, `rotateEpoch`, and
`openT .lastResort false`, then completing a full three-message handshake on session `1`. -/
def mixedRotHonestA : BakeAdversary bakeToyScheme where
  State := Unit
  challenge _ _ := do
    let _ ← query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
      (Sum.inr (.openT .oneTime true))
    let _ ← query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
      (Sum.inr .rotateEpoch)
    let (sid1, b1?) ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT .lastResort false))
    let r1 ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepChallenge (b1?.getD bakeToyFallback)))
    let r2 ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepT sid1 (r1.elim id fun _ => bakeToyFallback)))
    let _ ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepChallenge (r2.elim id fun _ => bakeToyFallback)))
    pure ()
  post _ _ := pure false

/-- Concrete cross-epoch adversary combining epoch 0's signed prekey (`spk_0`) with epoch 1's
last-resort Kyber prekey (`lr_1`) into one cross-epoch bundle, and completing Alice and Bob. -/
def crossEpochHonestA : BakeAdversary bakeToyScheme where
  State := Unit
  challenge _ _ := do
    let (_, b0?) ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT .oneTime false))
    let _ ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr .rotateEpoch)
    let (sid1, b1?) ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT .lastResort false))
    let mixedMsg : UMsg bakeToyTypes (Bool × Bool) :=
      match b0?, b1? with
      | some (.bundle B0), some (.bundle B1) =>
          .bundle { B1 with
            signed := B0.signed
            signedId := B0.signedId
            signedSig := B0.signedSig }
      | _, _ => bakeToyFallback
    let r1 ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepChallenge mixedMsg))
    let r2 ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepT sid1 (r1.elim id fun _ => bakeToyFallback)))
    let _ ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepChallenge (r2.elim id fun _ => bakeToyFallback)))
    pure ()
  post _ _ := pure false

/-- Alice's long-term input in `bakeToyScheme`. -/
def bakeToyUK : AliceLT bakeToyTypes Bool := ⟨bakeToyIK, 0, true⟩

/-- Initial epoch-0 persistent store produced by `bakeSetup bakeToyOps bakeToyAlloc true`. -/
def bakeToyStore0 : ReceiverPrekeyStore bakeToyTypes where
  currentEpoch := 0
  nextSpkIdx := 1
  nextKyberIdx := 0
  nextOpkIdx := 0
  signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩]
  kyberKeys := []
  oneTimeECKeys := []
  epochs := [⟨0, 0, bakeToyIK, .ok (), none, 0⟩]
  usedReplays := []

/-- Concrete bundle helper on `bakeToyTypes`. -/
def bakeToyBundle (sid kid : ℕ) (pk : Fin 32) (opk? : Option (ℕ × Fin 8)) :
    Bundle bakeToyTypes :=
  ⟨0, 0, sid, (), pk, kid, (), opk?.map Prod.snd, opk?.map Prod.fst⟩

/-- Concrete Alice view for base key `x` and bundle parameters. -/
def bakeToyAV (x : Fin 8) (pk : Fin 32) (opk? : Option (Fin 8)) : AView bakeToyTypes :=
  ⟨⟨bakeToyIK, (x, x), 0, 0, opk?, 0, pk, false⟩, ⟨⟨0⟩, ⟨0⟩, 0, ⟨0⟩⟩, ()⟩

/-- Concrete Bob view for base key `x` and Kyber key `pk`. -/
def bakeToyBV (x : Fin 8) (pk : Fin 32) (opk? : Option (EC bakeToyTypes)) : BView bakeToyTypes :=
  ⟨⟨bakeToyIK, bakeToyIK, opk?, (pk, pk), 0, x, (), false⟩, ⟨⟨0⟩, ⟨0⟩, 0, ⟨0⟩⟩⟩

/-- Concrete wire message corresponding to `bakeToyBundle` and base key `x`. -/
def bakeToyWire (sid kid : ℕ) (x : Fin 8) (opkId? : Option ℕ) : Wire bakeToyTypes :=
  ⟨(), opkId?, sid, some (kid, ()), x, 0, ()⟩

private theorem bakeToy_setup :
    bakeToyScheme.setup = pure (bakeToyUK, bakeToyIK, bakeToyStore0) := by
  simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeSetup, bakeToyOps,
    bakeToyAlloc, IdAlloc.allocSpk, bakeToyUK, bakeToyIK, bakeToyStore0]
  rfl

private theorem bakeExp_setup_bind {K UK TK W α : Type}
    (proto : BakeScheme ProbComp K UK TK W) (x : UK × TK × proto.Store)
    (h : proto.setup = pure x) (f : UK × TK × proto.Store → ProbComp α) :
    @Bind.bind ProbComp Monad.toBind _ _ proto.setup f = f x := by
  rw [h]
  exact pure_bind x f

private theorem bakeExp_U_output_bind {K UK TK W α : Type}
    (proto : BakeScheme ProbComp K UK TK W) (st : proto.U.State) (k : Option (Option K))
    (hout : proto.U.output st = pure k) (f : Option (Option K) → ProbComp α) :
    @Bind.bind ProbComp Monad.toBind _ _ (proto.U.output st) f = f k := by
  rw [hout]
  exact pure_bind k f

private theorem bakeToy_U_init_bind {α : Type}
    (f : AKE.UAKE.Party.InitResult bakeToyScheme.U.State (UMsg bakeToyTypes (Bool × Bool)) →
      ProbComp α) :
    @Bind.bind ProbComp Monad.toBind _ _ (bakeToyScheme.U.init bakeToyUK) f =
      f (.waitForMsg (Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK)) :=
  pure_bind _ f

private theorem bakeExp_openT_bind {K UK TK W α : Type}
    (lift : ProbCompLift ProbComp) (proto : BakeScheme ProbComp K UK TK W) (tk : TK)
    (kind : PrekeyKind) (hasOPK : Bool) (env : BakeEnv proto)
    (k : (unifSpec + bakeOracleSpec K W).Range (Sum.inr (.openT kind hasOPK)) →
      OracleComp (unifSpec + bakeOracleSpec K W) α) :
    (simulateQ (bakeOracleImpl lift proto tk)
      ((query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.openT kind hasOPK))) >>= k)).run
        env =
    proto.initT tk kind hasOPK env.store >>= fun p =>
      let rc := AKE.UAKE.recordOpt ⟨[]⟩ p.1.opening env.clock
      let t0 : BakeTSession proto := ⟨p.1.state, rc.1, none, false⟩
      (simulateQ (bakeOracleImpl lift proto tk) (k (env.tSessions.length, p.1.opening))).run
        { env with clock := rc.2, tSessions := env.tSessions ++ [t0], store := p.2 } := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [add_apply_inr, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, bakeOracleImpl,
    QueryImpl.add_apply_inr, bakeOpImpl, StateT.run_bind, StateT.run_get,
    StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  refine bind_congr fun ⟨r, st'⟩ => ?_
  simp only [StateT.run_set, pure_bind]
  exact pure_bind _ _

private theorem bakeExp_rotateEpoch_bind {K UK TK W α : Type}
    (lift : ProbCompLift ProbComp) (proto : BakeScheme ProbComp K UK TK W) (tk : TK)
    (env : BakeEnv proto)
    (k : (unifSpec + bakeOracleSpec K W).Range (Sum.inr .rotateEpoch) →
      OracleComp (unifSpec + bakeOracleSpec K W) α) :
    (simulateQ (bakeOracleImpl lift proto tk)
      ((query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr .rotateEpoch)) >>= k)).run env =
    proto.rotateT tk env.store >>= fun p =>
      (simulateQ (bakeOracleImpl lift proto tk) (k p.1)).run { env with store := p.2 } := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [add_apply_inr, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, bakeOracleImpl,
    QueryImpl.add_apply_inr, bakeOpImpl, StateT.run_bind, StateT.run_get,
    StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  refine bind_congr fun ⟨ep, st'⟩ => ?_
  simp only [StateT.run_set, pure_bind]
  exact pure_bind _ _

private theorem bakeExp_stepChallenge_bind {K UK TK W α : Type}
    (lift : ProbCompLift ProbComp) (proto : BakeScheme ProbComp K UK TK W) (tk : TK)
    (w : W) (env : BakeEnv proto) (hnd : env.challengeDone = false)
    (k : (unifSpec + bakeOracleSpec K W).Range (Sum.inr (.stepChallenge w)) →
      OracleComp (unifSpec + bakeOracleSpec K W) α) :
    (simulateQ (bakeOracleImpl lift proto tk)
      ((query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.stepChallenge w))) >>= k)).run
        env =
    proto.U.step env.challenge.state w >>= fun
      | .reject => (simulateQ (bakeOracleImpl lift proto tk) (k (.inr ()))).run env
      | .acceptAndSend st' w' done =>
          let rc1 := AKE.UAKE.recordOne env.challenge.transcript w env.clock
          let rc2 := AKE.UAKE.recordOne rc1.1 w' rc1.2
          (simulateQ (bakeOracleImpl lift proto tk) (k (.inl w'))).run
            { env with clock := rc2.2, challenge := ⟨st', rc2.1⟩, challengeDone := done }
      | .complete st' =>
          let rc1 := AKE.UAKE.recordOne env.challenge.transcript w env.clock
          (simulateQ (bakeOracleImpl lift proto tk) (k (.inr ()))).run
            { env with clock := rc1.2, challenge := ⟨st', rc1.1⟩, challengeDone := true } := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [add_apply_inr, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, bakeOracleImpl,
    QueryImpl.add_apply_inr, bakeOpImpl, hnd, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  refine bind_congr fun res => ?_
  cases res with
  | reject => exact pure_bind _ _
  | acceptAndSend _ _ _ => exact pure_bind _ _
  | complete _ => exact pure_bind _ _

private theorem bakeExp_stepT_bind {K UK TK W α : Type}
    (lift : ProbCompLift ProbComp) (proto : BakeScheme ProbComp K UK TK W) (tk : TK)
    (sid : ℕ) (w : W) (env : BakeEnv proto) (t : BakeTSession proto)
    (hs : env.tSessions[sid]? = some t) (hk : t.key = none)
    (k : (unifSpec + bakeOracleSpec K W).Range (Sum.inr (.stepT sid w)) →
      OracleComp (unifSpec + bakeOracleSpec K W) α) :
    (simulateQ (bakeOracleImpl lift proto tk)
      ((query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.stepT sid w))) >>= k)).run env =
    proto.stepT t.state w env.store >>= fun
      | (.reject, st') =>
          (simulateQ (bakeOracleImpl lift proto tk) (k (.inr ()))).run { env with store := st' }
      | (.acceptAndSend stT' w' done, st') =>
          let rc1 := AKE.UAKE.recordOne t.transcript w env.clock
          let rc2 := AKE.UAKE.recordOne rc1.1 w' rc1.2
          (if done then proto.outputT stT' else pure none) >>= fun key =>
            let t' : BakeTSession proto := ⟨stT', rc2.1, key, t.revealed⟩
            (simulateQ (bakeOracleImpl lift proto tk) (k (.inl w'))).run
              { env with clock := rc2.2, tSessions := env.tSessions.set sid t', store := st' }
      | (.complete stT', st') =>
          let rc1 := AKE.UAKE.recordOne t.transcript w env.clock
          proto.outputT stT' >>= fun key =>
            let t' : BakeTSession proto := ⟨stT', rc1.1, key, t.revealed⟩
            (simulateQ (bakeOracleImpl lift proto tk) (k (.inr ()))).run
              { env with clock := rc1.2, tSessions := env.tSessions.set sid t', store := st' } := by
  rw [simulateQ_bind, StateT.run_bind]
  simp only [add_apply_inr, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, bakeOracleImpl,
    QueryImpl.add_apply_inr, bakeOpImpl, hs, hk, StateT.run_bind, StateT.run_get,
    StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
  refine bind_congr fun ⟨res, st'⟩ => ?_
  cases res with
  | reject => exact pure_bind _ _
  | acceptAndSend stT' w' done =>
      cases done
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind, bind_assoc]
        exact pure_bind _ _
      · simp only [↓reduceIte, StateT.run_monadLift, monadLift_self, StateT.run_bind,
          StateT.run_set, pure_bind, bind_assoc]
        refine bind_congr fun _ => ?_
        exact pure_bind _ _
  | complete stT' =>
      simp only [StateT.run_monadLift, monadLift_self, StateT.run_bind, StateT.run_set,
        pure_bind, bind_assoc]
      refine bind_congr fun _ => ?_
      exact pure_bind _ _

private theorem bakeExp_openT_bind_map {α : Type}
    (lift : ProbCompLift ProbComp) (kind : PrekeyKind) (hasOPK : Bool)
    (env : BakeEnv bakeToyScheme)
    (f : Fin 32 → AKE.UAKE.Party.InitResult (BakeBobState bakeToyTypes Unit Unit)
        (UMsg bakeToyTypes (Bool × Bool)) × ReceiverPrekeyStore bakeToyTypes)
    (hopen : bakeToyScheme.initT bakeToyIK kind hasOPK env.store = f <$> $[0..31])
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr (.openT kind hasOPK)) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT kind hasOPK))) >>= k)).run env =
    ($[0..31] : ProbComp (Fin 32)) >>= fun pk =>
      let p := f pk
      let rc := AKE.UAKE.recordOpt ⟨[]⟩ p.1.opening env.clock
      let t0 : BakeTSession bakeToyScheme := ⟨p.1.state, rc.1, none, false⟩
      (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
        (k (env.tSessions.length, p.1.opening))).run
        { env with clock := rc.2, tSessions := env.tSessions ++ [t0], store := p.2 } := by
  rw [bakeExp_openT_bind, hopen]
  exact bind_map_left f $[0..31] _

private theorem bakeExp_openT_bind_pure {α : Type}
    (lift : ProbCompLift ProbComp) (kind : PrekeyKind) (hasOPK : Bool)
    (env : BakeEnv bakeToyScheme)
    (p : AKE.UAKE.Party.InitResult (BakeBobState bakeToyTypes Unit Unit)
        (UMsg bakeToyTypes (Bool × Bool)) × ReceiverPrekeyStore bakeToyTypes)
    (hopen : bakeToyScheme.initT bakeToyIK kind hasOPK env.store = pure p)
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr (.openT kind hasOPK)) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT kind hasOPK))) >>= k)).run env =
    let rc := AKE.UAKE.recordOpt ⟨[]⟩ p.1.opening env.clock
    let t0 : BakeTSession bakeToyScheme := ⟨p.1.state, rc.1, none, false⟩
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      (k (env.tSessions.length, p.1.opening))).run
      { env with clock := rc.2, tSessions := env.tSessions ++ [t0], store := p.2 } := by
  rw [bakeExp_openT_bind, hopen]
  exact pure_bind _ _

private theorem bakeExp_rotateEpoch_bind_pure {α : Type}
    (lift : ProbCompLift ProbComp) (env : BakeEnv bakeToyScheme)
    (ep : ℕ) (st' : ReceiverPrekeyStore bakeToyTypes)
    (hrot : bakeToyScheme.rotateT bakeToyIK env.store = pure (ep, st'))
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr .rotateEpoch) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr .rotateEpoch)) >>= k)).run env =
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k ep)).run
      { env with store := st' } := by
  rw [bakeExp_rotateEpoch_bind, hrot]
  exact pure_bind _ _

private theorem bakeExp_stepChallenge_bind_map {α : Type}
    (lift : ProbCompLift ProbComp) (w : UMsg bakeToyTypes (Bool × Bool))
    (env : BakeEnv bakeToyScheme) (hnd : env.challengeDone = false)
    (f : Fin 8 → AKE.UAKE.Party.StepResult
        (Protocols.Models.PQXDHGen.UAKE.AliceState bakeToyTypes Bool Unit)
        (UMsg bakeToyTypes (Bool × Bool)))
    (hstep : bakeToyScheme.U.step env.challenge.state w = f <$> $[0..7])
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr (.stepChallenge w)) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepChallenge w))) >>= k)).run env =
    ($[0..7] : ProbComp (Fin 8)) >>= fun x =>
      match f x with
      | .reject => (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k (.inr ()))).run env
      | .acceptAndSend st' w' done =>
          let rc1 := AKE.UAKE.recordOne env.challenge.transcript w env.clock
          let rc2 := AKE.UAKE.recordOne rc1.1 w' rc1.2
          (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k (.inl w'))).run
            { env with clock := rc2.2, challenge := ⟨st', rc2.1⟩, challengeDone := done }
      | .complete st' =>
          let rc1 := AKE.UAKE.recordOne env.challenge.transcript w env.clock
          (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k (.inr ()))).run
            { env with clock := rc1.2, challenge := ⟨st', rc1.1⟩, challengeDone := true } := by
  rw [bakeExp_stepChallenge_bind _ _ _ _ _ hnd, hstep]
  exact (bind_map_left f $[0..7] _).trans (bind_congr fun x => by cases f x <;> rfl)

private theorem bakeExp_stepChallenge_bind_complete {α : Type}
    (lift : ProbCompLift ProbComp) (w : UMsg bakeToyTypes (Bool × Bool))
    (env : BakeEnv bakeToyScheme) (hnd : env.challengeDone = false)
    (st' : Protocols.Models.PQXDHGen.UAKE.AliceState bakeToyTypes Bool Unit)
    (hstep : bakeToyScheme.U.step env.challenge.state w = pure (.complete st'))
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr (.stepChallenge w)) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepChallenge w))) >>= k)).run env =
    let rc1 := AKE.UAKE.recordOne env.challenge.transcript w env.clock
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k (.inr ()))).run
      { env with clock := rc1.2, challenge := ⟨st', rc1.1⟩, challengeDone := true } := by
  rw [bakeExp_stepChallenge_bind _ _ _ _ _ hnd, hstep]
  exact pure_bind _ _

private theorem bakeExp_stepT_bind_acceptDone {α : Type}
    (lift : ProbCompLift ProbComp) (sid : ℕ) (w : UMsg bakeToyTypes (Bool × Bool))
    (env : BakeEnv bakeToyScheme) (t : BakeTSession bakeToyScheme)
    (hs : env.tSessions[sid]? = some t) (hk : t.key = none)
    (stT' : BakeBobState bakeToyTypes Unit Unit) (w' : UMsg bakeToyTypes (Bool × Bool))
    (st' : ReceiverPrekeyStore bakeToyTypes) (outKey : Option (Option BakeToyKey))
    (hstep : bakeToyScheme.stepT t.state w env.store = pure (.acceptAndSend stT' w' true, st'))
    (hout : bakeToyScheme.outputT stT' = pure outKey)
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr (.stepT sid w)) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepT sid w))) >>= k)).run env =
    let rc1 := AKE.UAKE.recordOne t.transcript w env.clock
    let rc2 := AKE.UAKE.recordOne rc1.1 w' rc1.2
    let t' : BakeTSession bakeToyScheme := ⟨stT', rc2.1, outKey, t.revealed⟩
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k (.inl w'))).run
      { env with clock := rc2.2, tSessions := env.tSessions.set sid t', store := st' } := by
  rw [bakeExp_stepT_bind _ _ _ _ _ _ _ hs hk, hstep]
  refine (pure_bind _ _).trans ?_
  simp only [↓reduceIte, hout]
  exact pure_bind _ _

private theorem bakeExp_stepT_bind_reject {α : Type}
    (lift : ProbCompLift ProbComp) (sid : ℕ) (w : UMsg bakeToyTypes (Bool × Bool))
    (env : BakeEnv bakeToyScheme) (t : BakeTSession bakeToyScheme)
    (hs : env.tSessions[sid]? = some t) (hk : t.key = none)
    (st' : ReceiverPrekeyStore bakeToyTypes)
    (hstep : bakeToyScheme.stepT t.state w env.store = pure (.reject, st'))
    (k : (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))).Range
        (Sum.inr (.stepT sid w)) →
      OracleComp (unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool))) α) :
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK)
      ((query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepT sid w))) >>= k)).run env =
    (simulateQ (bakeOracleImpl lift bakeToyScheme bakeToyIK) (k (.inr ()))).run
      { env with store := st' } := by
  rw [bakeExp_stepT_bind _ _ _ _ _ _ _ hs hk, hstep]
  exact pure_bind _ _

private theorem bakeToy_aliceTry (sid kid : ℕ) (pk : Fin 32) (opk? : Option (ℕ × Fin 8))
    (x : Fin 8) :
    Protocols.Models.PQXDHGen.UAKE.aliceTry bakeToyOps bakeToyPrm bakeToyUK
        (bakeToyBundle sid kid pk opk?) (.ok (x, x)) (.ok (0, ())) =
      .ok (bakeToyAV x pk (opk?.map Prod.snd)) := by
  cases opk? with
  | none => fin_cases x <;> rfl
  | some p => fin_cases x <;> rfl

private theorem bakeToy_U_step_bundle (sid kid : ℕ) (pk : Fin 32) (opk? : Option (ℕ × Fin 8)) :
    bakeToyScheme.U.step (Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK)
        (UMsg.bundle (bakeToyBundle sid kid pk opk?)) =
      (fun x : Fin 8 =>
        .acceptAndSend
          (Protocols.Models.PQXDHGen.UAKE.AliceState.sent bakeToyUK
            (bakeToyAV x pk (opk?.map Prod.snd)) (.ok (0, ())) ())
          (UMsg.initial (bakeToyWire sid kid x (opk?.map Prod.fst)) (true, true))
          false) <$> $[0..7] := by
  have hd : bakeToyOps.aliceDraw (bakeToyBundle sid kid pk opk?).kyber =
      (fun x : Fin 8 =>
        ((.ok (x, x) : Ans bakeToyTypes (EC bakeToyTypes)),
         (.ok (0, ()) : Ans bakeToyTypes (ℕ × Unit)))) <$> $[0..7] := rfl
  simp only [bakeToyScheme, bakeInitiator, bakeSim, bakeU, bakeRealHooks, bakeToyAE, hd, bind_assoc]
  rw [bind_map_left, map_eq_bind_pure_comp ProbComp]
  refine bind_congr fun x => ?_
  have htry := bakeToy_aliceTry sid kid pk opk? x
  have hwire : Protocols.Models.PQXDHGen.UAKE.wireOf bakeToyPrm
      (bakeToyBundle sid kid pk opk?) (bakeToyAV x pk (opk?.map Prod.snd)) =
      bakeToyWire sid kid x (opk?.map Prod.fst) := rfl
  simp [htry, hwire]
  rfl

private theorem bakeToy_U_step_confirmation (pk : Fin 32) (opk? : Option (Fin 8)) (x : Fin 8) :
    bakeToyScheme.U.step
        (Protocols.Models.PQXDHGen.UAKE.AliceState.sent bakeToyUK
          (bakeToyAV x pk opk?) (.ok (0, ())) ())
        (UMsg.confirmation (true, true)) =
      pure (.complete
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk opk?) (.ok (0, ())) ())) := rfl

private theorem bakeToy_bobTry_of_lookup (st : ReceiverPrekeyStore bakeToyTypes)
    (sid kid : ℕ) (pk : Fin 32) (x : Fin 8)
    (hS : (st.lookupSigned sid).map (·.pair) = some bakeToyIK)
    (hK : (st.lookupLiveKyber kid).map (·.pair) = some (pk, pk))
    (hcan : st.canAccept (bakeToyWire sid kid x none) = true) :
    bakeBobTry bakeToyOps bakeToyPrm bakeToyIK st (bakeToyWire sid kid x none) =
      .ok (some (bakeToyBV x pk none)) := by
  rw [bakeBobTry, hcan]
  cases hls : st.lookupSigned sid with
  | none => simp [hls] at hS
  | some sE =>
    cases hlk : st.lookupLiveKyber kid with
    | none => simp [hlk] at hK
    | some kE =>
      simp only [hls, Option.map_some, Option.some.injEq] at hS
      simp only [hlk, Option.map_some, Option.some.injEq] at hK
      simp only [↓reduceIte, Bool.false_eq_true, Option.map_some, Protocols.Models.PQXDHGen.bobStep,
        Protocols.Models.PQXDHGen.bobCore, Protocols.Models.PQXDHGen.orError, liftExcept,
        ReceiverPrekeyStore.toStores, bakeToyOps, bakeToyPrm, bakeToyWire, bakeToyIK, bakeToyBV,
        Option.mapM_none, Bind.bind, Pure.pure, StateT.bind, StateT.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bind, ExceptT.bindCont, ExceptT.pure, hls, hlk, hS, hK]
      fin_cases x <;> rfl

private theorem bakeToy_mixed_partner (x : Fin 8) (pk : Fin 32) :
    bakeToyPartnering.partner
      (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK (bakeToyAV x pk none)
        (.ok (0, ())) ())
      (BakeBobState.done bakeToyIK () (bakeToyBV x pk none) ()) := by
  refine ⟨((0, 0, pk), ((0 + 0 : Fin 8).val, (x + 0 : Fin 8).val, (x + 0 : Fin 8).val, none, 0)),
    ?_, ?_⟩
  · fin_cases x <;> rfl
  · fin_cases x <;> rfl

/-- Helper: `Pr{let b ← $ᵗ Bool}[decide (false = b) = true] = 1 / 2`. -/
private theorem prEvent_uniform_decide_false :
    Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[decide (false = b) = true] = 1 / 2 := by
  rw [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample]
  have hs : ({b : Bool | decide (false = b) = true} : Set Bool) = {false} := by
    ext b; cases b <;> simp
  rw [hs, ProbabilityTheory.uniformOn_univ_apply_singleton]
  simp

/-- Helper: binding any `ProbComp` before a constant `pure y` has the same distribution as
`pure y`. -/
private theorem evalDist_bind_const_pure {α β : Type} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (d : ProbComp α) (y : β) :
    𝒟[d >>= fun _ => (pure y : ProbComp β)] = 𝒟[(pure y : ProbComp β)] := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro z
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  exact prEvent_bind_eq_of_forall_eq d (by simp) _ _ (fun _ => rfl)

/-- Helper: `Pr{let b ← $ᵗ Bool; let _ ← d; pure (decide (false = b))}[z = true] = 1 / 2`. -/
private theorem prEvent_coin_ignore_tail {α : Type} (d : ProbComp α) :
    Pr{let z ← (do let b ← ($ᵗ Bool : ProbComp Bool); let _ ← d; pure (decide (false = b)))}[
      z = true] = 1 / 2 := by
  have heq :
      𝒟[do let b ← ($ᵗ Bool : ProbComp Bool); let _ ← d; pure (decide (false = b))] =
      𝒟[do let b ← ($ᵗ Bool : ProbComp Bool); pure (decide (false = b))] :=
    evalDist_bind_congr_of_support _ _ _ fun b _ => evalDist_bind_const_pure d (decide (false = b))
  rw [prEvent_eq_evalDist_singleton, heq, ← prEvent_eq_evalDist_singleton]
  simpa [bind_pure_comp, prEvent_map] using prEvent_uniform_decide_false

/-- Store resulting from `openT .oneTime true`, `rotateEpoch`, and `openT .lastResort false` on
`bakeToyStore0` with Kyber public keys `pk0` and `pk1`. -/
private def mixedRotStoreAfterOpen (pk0 pk1 : Fin 32) : ReceiverPrekeyStore bakeToyTypes where
  currentEpoch := 1
  nextSpkIdx := 2
  nextKyberIdx := 2
  nextOpkIdx := 1
  signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩]
  kyberKeys :=
    [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
     ⟨1, .lastResort 1, (pk1, pk1), .ok (), false⟩]
  oneTimeECKeys := [⟨0, 0, 0, bakeToyIK, false⟩]
  epochs :=
    [⟨0, 0, bakeToyIK, .ok (), none, 1⟩,
     ⟨1, 1, bakeToyIK, .ok (), some (some (1, (pk1, pk1), .ok ())), 1⟩]
  usedReplays := []

/-- **Group 2a (Honest mixed-rotation completion & agreement = 1, advantage = 0 < 1/2):**
running `openT .oneTime true → rotateEpoch → openT .lastResort false` completes both Alice and
Bob with matching root keys with probability `1`, retains both epochs in the store, and gives
exact advantage `0 < 1 / 2`. -/
theorem bakeToy_mixedRot_completes_and_agrees :
    (Pr{let z ← (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering
        mixedRotHonestA)}[
      z.2.store.currentEpoch = 1 ∧
      z.2.store.signedKeys.length = 2 ∧
      z.2.store.kyberKeys.length = 2 ∧
      z.2.store.oneTimeECKeys.length = 1 ∧
      (z.2.tSessions[1]?.bind (·.key.join)) = some ⟨0⟩ ∧
      bakeToyScheme.U.output z.2.challenge.state = pure (some (some ⟨0⟩))] = 1) ∧
    bakeAdvantage ProbCompRuntime.probComp bakeToyPartnering mixedRotHonestA = 0 := by
  have hStep :
      bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering mixedRotHonestA =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let pk0 ← ($[0..31] : ProbComp (Fin 32))
        let pk1 ← ($[0..31] : ProbComp (Fin 32))
        let x ← ($[0..7] : ProbComp (Fin 8))
        let _ ← ($ᵗ BakeToyKey : ProbComp BakeToyKey)
        let st1 := mixedRotStoreAfterOpen pk0 pk1
        let w := bakeToyWire 1 1 x none
        let st2 := { st1 with usedReplays := [(1, 1, x)] }
        let b0 := bakeToyBundle 0 0 pk0 (some (0, 0))
        let b1 := bakeToyBundle 1 1 pk1 none
        let s0 : BakeTSession bakeToyScheme :=
          ⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle b0, 0)]⟩, none, false⟩
        let s1 : BakeTSession bakeToyScheme :=
          ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
           ⟨[(UMsg.bundle b1, 1), (UMsg.initial w (true, true), 4),
             (UMsg.confirmation (true, true), 5)]⟩,
           some (some ⟨0⟩), false⟩
        let aSt := Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ()
        let envPo : BakeEnv bakeToyScheme :=
          ⟨7, ⟨aSt, ⟨[(UMsg.bundle b1, 2), (UMsg.initial w (true, true), 3),
            (UMsg.confirmation (true, true), 6)]⟩⟩, true, [s0, s1], st2⟩
        pure (decide (false = b), envPo)) := by
    have hbob : ∀ (pk0 pk1 : Fin 32) (x : Fin 8),
        bakeToyScheme.stepT (BakeBobState.awaiting bakeToyIK ())
          (UMsg.initial (bakeToyWire 1 1 x none) (true, true))
          (mixedRotStoreAfterOpen pk0 pk1) =
        pure (.acceptAndSend (BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) ())
          (UMsg.confirmation (true, true)) true,
          { mixedRotStoreAfterOpen pk0 pk1 with usedReplays := [(1, 1, x)] }) := by
      intro pk0 pk1 x
      have hcan : (mixedRotStoreAfterOpen pk0 pk1).canAccept (bakeToyWire 1 1 x none) = true := by
        simp [mixedRotStoreAfterOpen, ReceiverPrekeyStore.canAccept, wireReplayTriple,
          bakeToyWire, ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
      have hmark : (mixedRotStoreAfterOpen pk0 pk1).markAccepted (bakeToyWire 1 1 x none) =
          some { mixedRotStoreAfterOpen pk0 pk1 with usedReplays := [(1, 1, x)] } := by
        unfold ReceiverPrekeyStore.markAccepted
        rw [hcan]
        rfl
      have htry := bakeToy_bobTry_of_lookup (mixedRotStoreAfterOpen pk0 pk1) 1 1 pk1 x
        (by simp [mixedRotStoreAfterOpen, ReceiverPrekeyStore.lookupSigned])
        (by simp [mixedRotStoreAfterOpen, ReceiverPrekeyStore.lookupLiveKyber]) hcan
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeToyAE, htry, hmark]
    have hopen0 :
        bakeToyScheme.initT bakeToyIK .oneTime true bakeToyStore0 =
        (fun pk0 : Fin 32 =>
          (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
            (UMsg.bundle (bakeToyBundle 0 0 pk0 (some (0, 0)))),
           { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 1,
             signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
             kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
             oneTimeECKeys := [⟨0, 0, 0, bakeToyIK, false⟩],
             epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩],
             usedReplays := [] })) <$> $[0..31] := by
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
        bakeToyStore0, bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber, IdAlloc.allocOpk,
        ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
        bind_map_left, Functor.map_map]
      rfl
    have hrot : ∀ pk0 : Fin 32,
        bakeToyScheme.rotateT bakeToyIK
          { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 1,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [⟨0, 0, 0, bakeToyIK, false⟩],
            epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩], usedReplays := [] } =
        pure (1,
          { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 1, nextOpkIdx := 1,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [⟨0, 0, 0, bakeToyIK, false⟩],
            epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩, ⟨1, 1, bakeToyIK, .ok (), none, 0⟩],
            usedReplays := [] }) := by
      intro pk0
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeRotate, bakeToyAlloc,
        bakeToyOps, bakeToyIK, IdAlloc.allocSpk]
      rfl
    have hopen1 : ∀ pk0 : Fin 32,
        bakeToyScheme.initT bakeToyIK .lastResort false
          { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 1, nextOpkIdx := 1,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [⟨0, 0, 0, bakeToyIK, false⟩],
            epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩, ⟨1, 1, bakeToyIK, .ok (), none, 0⟩],
            usedReplays := [] } =
        (fun pk1 : Fin 32 =>
          (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
            (UMsg.bundle (bakeToyBundle 1 1 pk1 none)),
           mixedRotStoreAfterOpen pk0 pk1)) <$> $[0..31] := by
      intro pk0
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
        bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber,
        ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
        mixedRotStoreAfterOpen, bind_map_left, Functor.map_map]
      rfl
    unfold bakeExpWithEnv bakeChallengeSession bakeFinalizePartneredWithEnv
    rw [bakeExp_setup_bind bakeToyScheme _ bakeToy_setup]
    simp only [mixedRotHonestA, ProbCompRuntime.probComp, ProbCompLift.id,
      MonadHom.id_apply, pure_bind, bind_assoc]
    refine bind_congr fun b => ?_
    rw [bakeToy_U_init_bind]
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state]
    rw [bakeExp_openT_bind_map _ _ _ _ _ hopen0, bind_assoc]
    refine bind_congr fun pk0 => ?_
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      List.length_nil, List.nil_append]
    rw [bakeExp_rotateEpoch_bind_pure _ _ _ _ (hrot pk0),
      bakeExp_openT_bind_map _ _ _ _ _ (hopen1 pk0), bind_assoc]
    refine bind_congr fun pk1 => ?_
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      Option.getD_some, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [bakeExp_stepChallenge_bind_map _ _ _ rfl _ (bakeToy_U_step_bundle 1 1 pk1 none),
      bind_assoc]
    refine bind_congr fun x => ?_
    have hTo : bakeToyScheme.outputT (BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) ()) =
        pure (some (some ⟨0⟩)) := rfl
    have hUo : bakeToyScheme.U.output
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ()) =
        pure (some (some ⟨0⟩)) := rfl
    have hauth : bakeAuthPartnered bakeToyPartnering
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ())
        ⟨[(UMsg.bundle (bakeToyBundle 1 1 pk1 none), 2),
          (UMsg.initial (bakeToyWire 1 1 x none) (true, true), 3),
          (UMsg.confirmation (true, true), 6)]⟩
        [⟨BakeBobState.awaiting bakeToyIK (),
          ⟨[(UMsg.bundle (bakeToyBundle 0 0 pk0 (some (0, 0))), 0)]⟩, none, false⟩,
         ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
          ⟨[(UMsg.bundle (bakeToyBundle 1 1 pk1 none), 1),
            (UMsg.initial (bakeToyWire 1 1 x none) (true, true), 4),
            (UMsg.confirmation (true, true), 5)]⟩,
          some (some ⟨0⟩), false⟩] := by
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ⟨⟨0⟩, rfl⟩,
        bakeToy_mixed_partner x pk1, 6, 5, rfl, rfl, by decide⟩
    have hrev : ¬ bakeRevealedPartnered bakeToyPartnering
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ())
        [⟨BakeBobState.awaiting bakeToyIK (),
          ⟨[(UMsg.bundle (bakeToyBundle 0 0 pk0 (some (0, 0))), 0)]⟩, none, false⟩,
         ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
          ⟨[(UMsg.bundle (bakeToyBundle 1 1 pk1 none), 1),
            (UMsg.initial (bakeToyWire 1 1 x none) (true, true), 4),
            (UMsg.confirmation (true, true), 5)]⟩,
          some (some ⟨0⟩), false⟩] := by
      rintro ⟨ts, hts, hrv, _⟩
      rcases List.mem_cons.mp hts with rfl | hts'
      · cases hrv
      · rcases List.mem_singleton.mp hts' with rfl
        cases hrv
    dsimp only [Sum.elim_inl, id_eq]
    rw [bakeExp_stepT_bind_acceptDone _ _ _ _ _ rfl rfl _ _ _ _ (hbob pk0 pk1 x) hTo]
    dsimp only [List.set_cons_succ, List.set_cons_zero]
    rw [bakeExp_stepChallenge_bind_complete _ _ _ rfl _ (bakeToy_U_step_confirmation pk1 none x)]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [bakeExp_U_output_bind bakeToyScheme _ _ hUo]
    simp only [Option.join_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      AKE.UAKE.recordOpt, AKE.UAKE.recordOne, Option.map_none, List.nil_append, List.cons_append,
      Nat.zero_add, Nat.reduceAdd, Sum.elim_inl, id_eq, hauth, decide_true, Bool.not_true, hrev,
      decide_false]
    rw [bind_map_left (m := ProbComp)]
    refine bind_congr fun _ => ?_
    cases b <;> rfl
  constructor
  · rw [prEvent_eq_one_iff]
    intro z hz
    rw [hStep] at hz
    simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold bakeAdvantage BakeExp
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hStep]
    have hmap :
        (Prod.fst <$> (do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let pk0 ← ($[0..31] : ProbComp (Fin 32))
          let pk1 ← ($[0..31] : ProbComp (Fin 32))
          let x ← ($[0..7] : ProbComp (Fin 8))
          let _ ← ($ᵗ BakeToyKey : ProbComp BakeToyKey)
          let st1 := mixedRotStoreAfterOpen pk0 pk1
          let w := bakeToyWire 1 1 x none
          let st2 := { st1 with usedReplays := [(1, 1, x)] }
          let b0 := bakeToyBundle 0 0 pk0 (some (0, 0))
          let b1 := bakeToyBundle 1 1 pk1 none
          let s0 : BakeTSession bakeToyScheme :=
            ⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle b0, 0)]⟩, none, false⟩
          let s1 : BakeTSession bakeToyScheme :=
            ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
             ⟨[(UMsg.bundle b1, 1), (UMsg.initial w (true, true), 4),
               (UMsg.confirmation (true, true), 5)]⟩,
             some (some ⟨0⟩), false⟩
          let aSt := Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
            (bakeToyAV x pk1 none) (.ok (0, ())) ()
          let envPo : BakeEnv bakeToyScheme :=
            ⟨7, ⟨aSt, ⟨[(UMsg.bundle b1, 2), (UMsg.initial w (true, true), 3),
              (UMsg.confirmation (true, true), 6)]⟩⟩, true, [s0, s1], st2⟩
          pure (decide (false = b), envPo))) =
        (do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let _ ← (do
            let _ ← ($[0..31] : ProbComp (Fin 32))
            let _ ← ($[0..31] : ProbComp (Fin 32))
            let _ ← ($[0..7] : ProbComp (Fin 8))
            ($ᵗ BakeToyKey : ProbComp BakeToyKey))
          pure (decide (false = b))) := by
      simp only [map_bind, map_pure, bind_assoc]
    rw [hmap, prEvent_coin_ignore_tail]
    norm_num

/-- Store resulting from `openT .oneTime false`, `rotateEpoch`, and `openT .lastResort false` on
`bakeToyStore0` with Kyber public keys `pk0` and `pk1`. -/
private def crossEpochStoreAfterOpen (pk0 pk1 : Fin 32) : ReceiverPrekeyStore bakeToyTypes where
  currentEpoch := 1
  nextSpkIdx := 2
  nextKyberIdx := 2
  nextOpkIdx := 0
  signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩]
  kyberKeys :=
    [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
     ⟨1, .lastResort 1, (pk1, pk1), .ok (), false⟩]
  oneTimeECKeys := []
  epochs :=
    [⟨0, 0, bakeToyIK, .ok (), none, 1⟩,
     ⟨1, 1, bakeToyIK, .ok (), some (some (1, (pk1, pk1), .ok ())), 1⟩]
  usedReplays := []

/-- **Group 2b (Cross-epoch wire `spk_0` + `lr_1` acceptance, agreement = 1, advantage = 0):**
after rotating from epoch 0 to epoch 1, combining epoch 0's signed prekey (`signedId = 0`) with
epoch 1's last-resort Kyber prekey (`kyberId = 1`) succeeds with matching keys with probability
`1`, records replay triple `(1, 0, x)`, and has advantage `0`. -/
theorem bakeToy_crossEpoch_completes_and_agrees :
    (Pr{let z ← (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering
        crossEpochHonestA)}[
      z.2.store.currentEpoch = 1 ∧
      (z.2.tSessions[1]?.bind (·.key.join)) = some ⟨0⟩ ∧
      bakeToyScheme.U.output z.2.challenge.state = pure (some (some ⟨0⟩)) ∧
      (∃ x : Fin 8, z.2.store.usedReplays = [(1, 0, x)])] = 1) ∧
    bakeAdvantage ProbCompRuntime.probComp bakeToyPartnering crossEpochHonestA = 0 := by
  have hStep :
      bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering crossEpochHonestA =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let pk0 ← ($[0..31] : ProbComp (Fin 32))
        let pk1 ← ($[0..31] : ProbComp (Fin 32))
        let x ← ($[0..7] : ProbComp (Fin 8))
        let _ ← ($ᵗ BakeToyKey : ProbComp BakeToyKey)
        let st1 := crossEpochStoreAfterOpen pk0 pk1
        let w := bakeToyWire 0 1 x none
        let st2 := { st1 with usedReplays := [(1, 0, x)] }
        let b0 := bakeToyBundle 0 0 pk0 none
        let b1 := bakeToyBundle 1 1 pk1 none
        let bm := bakeToyBundle 0 1 pk1 none
        let s0 : BakeTSession bakeToyScheme :=
          ⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle b0, 0)]⟩, none, false⟩
        let s1 : BakeTSession bakeToyScheme :=
          ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
           ⟨[(UMsg.bundle b1, 1), (UMsg.initial w (true, true), 4),
             (UMsg.confirmation (true, true), 5)]⟩,
           some (some ⟨0⟩), false⟩
        let aSt := Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ()
        let envPo : BakeEnv bakeToyScheme :=
          ⟨7, ⟨aSt, ⟨[(UMsg.bundle bm, 2), (UMsg.initial w (true, true), 3),
            (UMsg.confirmation (true, true), 6)]⟩⟩, true, [s0, s1], st2⟩
        pure (decide (false = b), envPo)) := by
    have hbob : ∀ (pk0 pk1 : Fin 32) (x : Fin 8),
        bakeToyScheme.stepT (BakeBobState.awaiting bakeToyIK ())
          (UMsg.initial (bakeToyWire 0 1 x none) (true, true))
          (crossEpochStoreAfterOpen pk0 pk1) =
        pure (.acceptAndSend (BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) ())
          (UMsg.confirmation (true, true)) true,
          { crossEpochStoreAfterOpen pk0 pk1 with usedReplays := [(1, 0, x)] }) := by
      intro pk0 pk1 x
      have hcan : (crossEpochStoreAfterOpen pk0 pk1).canAccept (bakeToyWire 0 1 x none) = true := by
        simp [crossEpochStoreAfterOpen, ReceiverPrekeyStore.canAccept, wireReplayTriple,
          bakeToyWire, ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
      have hmark : (crossEpochStoreAfterOpen pk0 pk1).markAccepted (bakeToyWire 0 1 x none) =
          some { crossEpochStoreAfterOpen pk0 pk1 with usedReplays := [(1, 0, x)] } := by
        unfold ReceiverPrekeyStore.markAccepted
        rw [hcan]
        rfl
      have htry := bakeToy_bobTry_of_lookup (crossEpochStoreAfterOpen pk0 pk1) 0 1 pk1 x
        (by simp [crossEpochStoreAfterOpen, ReceiverPrekeyStore.lookupSigned])
        (by simp [crossEpochStoreAfterOpen, ReceiverPrekeyStore.lookupLiveKyber]) hcan
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeToyAE, htry, hmark]
    have hopen0 :
        bakeToyScheme.initT bakeToyIK .oneTime false bakeToyStore0 =
        (fun pk0 : Fin 32 =>
          (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
            (UMsg.bundle (bakeToyBundle 0 0 pk0 none)),
           { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
             signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
             kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
             oneTimeECKeys := [],
             epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩],
             usedReplays := [] })) <$> $[0..31] := by
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
        bakeToyStore0, bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber,
        ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
        bind_map_left, Functor.map_map]
      rfl
    have hrot : ∀ pk0 : Fin 32,
        bakeToyScheme.rotateT bakeToyIK
          { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [],
            epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩], usedReplays := [] } =
        pure (1,
          { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 1, nextOpkIdx := 0,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [],
            epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩, ⟨1, 1, bakeToyIK, .ok (), none, 0⟩],
            usedReplays := [] }) := by
      intro pk0
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeRotate, bakeToyAlloc,
        bakeToyOps, bakeToyIK, IdAlloc.allocSpk]
      rfl
    have hopen1 : ∀ pk0 : Fin 32,
        bakeToyScheme.initT bakeToyIK .lastResort false
          { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 1, nextOpkIdx := 0,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [],
            epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩, ⟨1, 1, bakeToyIK, .ok (), none, 0⟩],
            usedReplays := [] } =
        (fun pk1 : Fin 32 =>
          (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
            (UMsg.bundle (bakeToyBundle 1 1 pk1 none)),
           crossEpochStoreAfterOpen pk0 pk1)) <$> $[0..31] := by
      intro pk0
      simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
        bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber,
        ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
        crossEpochStoreAfterOpen, bind_map_left, Functor.map_map]
      rfl
    unfold bakeExpWithEnv bakeChallengeSession bakeFinalizePartneredWithEnv
    rw [bakeExp_setup_bind bakeToyScheme _ bakeToy_setup]
    simp only [crossEpochHonestA, ProbCompRuntime.probComp, ProbCompLift.id,
      MonadHom.id_apply, pure_bind, bind_assoc]
    refine bind_congr fun b => ?_
    rw [bakeToy_U_init_bind]
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state]
    rw [bakeExp_openT_bind_map _ _ _ _ _ hopen0, bind_assoc]
    refine bind_congr fun pk0 => ?_
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      List.length_nil, List.nil_append]
    rw [bakeExp_rotateEpoch_bind_pure _ _ _ _ (hrot pk0),
      bakeExp_openT_bind_map _ _ _ _ _ (hopen1 pk0), bind_assoc]
    refine bind_congr fun pk1 => ?_
    have hbm : ({ bakeToyBundle 1 1 pk1 none with
        signed := (bakeToyBundle 0 0 pk0 none).signed
        signedId := (bakeToyBundle 0 0 pk0 none).signedId
        signedSig := (bakeToyBundle 0 0 pk0 none).signedSig } : Bundle bakeToyTypes) =
        bakeToyBundle 0 1 pk1 none := rfl
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [hbm, bakeExp_stepChallenge_bind_map _ _ _ rfl _ (bakeToy_U_step_bundle 0 1 pk1 none),
      bind_assoc]
    refine bind_congr fun x => ?_
    have hTo : bakeToyScheme.outputT (BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) ()) =
        pure (some (some ⟨0⟩)) := rfl
    have hUo : bakeToyScheme.U.output
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ()) =
        pure (some (some ⟨0⟩)) := rfl
    have hauth : bakeAuthPartnered bakeToyPartnering
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ())
        ⟨[(UMsg.bundle (bakeToyBundle 0 1 pk1 none), 2),
          (UMsg.initial (bakeToyWire 0 1 x none) (true, true), 3),
          (UMsg.confirmation (true, true), 6)]⟩
        [⟨BakeBobState.awaiting bakeToyIK (),
          ⟨[(UMsg.bundle (bakeToyBundle 0 0 pk0 none), 0)]⟩, none, false⟩,
         ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
          ⟨[(UMsg.bundle (bakeToyBundle 1 1 pk1 none), 1),
            (UMsg.initial (bakeToyWire 0 1 x none) (true, true), 4),
            (UMsg.confirmation (true, true), 5)]⟩,
          some (some ⟨0⟩), false⟩] := by
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ⟨⟨0⟩, rfl⟩,
        bakeToy_mixed_partner x pk1, 6, 5, rfl, rfl, by decide⟩
    have hrev : ¬ bakeRevealedPartnered bakeToyPartnering
        (Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
          (bakeToyAV x pk1 none) (.ok (0, ())) ())
        [⟨BakeBobState.awaiting bakeToyIK (),
          ⟨[(UMsg.bundle (bakeToyBundle 0 0 pk0 none), 0)]⟩, none, false⟩,
         ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
          ⟨[(UMsg.bundle (bakeToyBundle 1 1 pk1 none), 1),
            (UMsg.initial (bakeToyWire 0 1 x none) (true, true), 4),
            (UMsg.confirmation (true, true), 5)]⟩,
          some (some ⟨0⟩), false⟩] := by
      rintro ⟨ts, hts, hrv, _⟩
      rcases List.mem_cons.mp hts with rfl | hts'
      · cases hrv
      · rcases List.mem_singleton.mp hts' with rfl
        cases hrv
    dsimp only [Sum.elim_inl, id_eq]
    rw [bakeExp_stepT_bind_acceptDone _ _ _ _ _ rfl rfl _ _ _ _ (hbob pk0 pk1 x) hTo]
    dsimp only [List.set_cons_succ, List.set_cons_zero]
    rw [bakeExp_stepChallenge_bind_complete _ _ _ rfl _ (bakeToy_U_step_confirmation pk1 none x)]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [bakeExp_U_output_bind bakeToyScheme _ _ hUo]
    simp only [Option.join_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      AKE.UAKE.recordOpt, AKE.UAKE.recordOne, Option.map_none, List.nil_append, List.cons_append,
      Nat.zero_add, Nat.reduceAdd, Sum.elim_inl, id_eq, hauth, decide_true, Bool.not_true, hrev,
      decide_false]
    rw [bind_map_left (m := ProbComp)]
    refine bind_congr fun _ => ?_
    cases b <;> rfl
  constructor
  · rw [prEvent_eq_one_iff]
    intro z hz
    rw [hStep] at hz
    simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, _, -, _, -, x, -, _, -, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl, ⟨x, rfl⟩⟩
  · unfold bakeAdvantage BakeExp
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hStep]
    have hmap :
        (Prod.fst <$> (do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let pk0 ← ($[0..31] : ProbComp (Fin 32))
          let pk1 ← ($[0..31] : ProbComp (Fin 32))
          let x ← ($[0..7] : ProbComp (Fin 8))
          let _ ← ($ᵗ BakeToyKey : ProbComp BakeToyKey)
          let st1 := crossEpochStoreAfterOpen pk0 pk1
          let w := bakeToyWire 0 1 x none
          let st2 := { st1 with usedReplays := [(1, 0, x)] }
          let b0 := bakeToyBundle 0 0 pk0 none
          let b1 := bakeToyBundle 1 1 pk1 none
          let bm := bakeToyBundle 0 1 pk1 none
          let s0 : BakeTSession bakeToyScheme :=
            ⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle b0, 0)]⟩, none, false⟩
          let s1 : BakeTSession bakeToyScheme :=
            ⟨BakeBobState.done bakeToyIK () (bakeToyBV x pk1 none) (),
             ⟨[(UMsg.bundle b1, 1), (UMsg.initial w (true, true), 4),
               (UMsg.confirmation (true, true), 5)]⟩,
             some (some ⟨0⟩), false⟩
          let aSt := Protocols.Models.PQXDHGen.UAKE.AliceState.done bakeToyUK
            (bakeToyAV x pk1 none) (.ok (0, ())) ()
          let envPo : BakeEnv bakeToyScheme :=
            ⟨7, ⟨aSt, ⟨[(UMsg.bundle bm, 2), (UMsg.initial w (true, true), 3),
              (UMsg.confirmation (true, true), 6)]⟩⟩, true, [s0, s1], st2⟩
          pure (decide (false = b), envPo))) =
        (do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let _ ← (do
            let _ ← ($[0..31] : ProbComp (Fin 32))
            let _ ← ($[0..31] : ProbComp (Fin 32))
            let _ ← ($[0..7] : ProbComp (Fin 8))
            ($ᵗ BakeToyKey : ProbComp BakeToyKey))
          pure (decide (false = b))) := by
      simp only [map_bind, map_pure, bind_assoc]
    rw [hmap, prEvent_coin_ignore_tail]
    norm_num

/-! ## Group 3: Adaptive asymmetric `(kind, hasOPK)` branching and post-challenge `.lastResort` -/

/-- Adaptive adversary inspecting the Kyber public key parity of its first `(.oneTime, false)`
bundle:
* even `pk.val`: rotates epoch and opens `(.lastResort, true)` in the challenge stage;
* odd `pk.val`: opens a second `(.oneTime, false)` in the challenge stage, and opens the first
  `(.lastResort, true)` key only in the post-challenge stage. -/
def adaptiveBranchA : BakeAdversary bakeToyScheme where
  State := Bool
  challenge _ _ := do
    let (_, b0?) ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT .oneTime false))
    let isEven := match b0? with
      | some (.bundle B) => B.kyber.val % 2 == 0
      | _ => false
    if isEven then do
      let _ ←
        query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
          (Sum.inr .rotateEpoch)
      let _ ←
        query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
          (Sum.inr (.openT .lastResort true))
      pure true
    else do
      let _ ←
        query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
          (Sum.inr (.openT .oneTime false))
      pure false
  post wasEven _ := do
    if !wasEven then do
      let _ ←
        query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
          (Sum.inr (.openT .lastResort true))
      pure false
    else pure false

/-- Budget of `adaptiveBranchA`: at most 2 challenge opens, 1 challenge rotation, and 1
post-challenge open. -/
def adaptiveBranchBudget : BakeBudget :=
  ⟨⟨2, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩⟩

/-- **Group 3a:** `adaptiveBranchA` satisfies `adaptiveBranchBudget` and `bakeToyAlloc.HasRoom`. -/
theorem bakeToy_adaptiveBranch_within :
    adaptiveBranchA.Within adaptiveBranchBudget ∧
    bakeToyAlloc.HasRoom adaptiveBranchBudget := by
  refine ⟨⟨fun _ _ => ?_, fun b _ => ?_⟩, ⟨by decide, by decide⟩⟩
  · simp only [adaptiveBranchA, adaptiveBranchBudget, BakeWithinPhase]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
        IsBakeOpenQuery, IsBakeRotateQuery, IsBakeStepQuery, IsBakeChallengeQuery,
        IsBakeRevealQuery, IsBakeUnifQuery, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, ?_⟩
      rintro ⟨sid, b0?⟩
      dsimp only
      split_ifs
      · simp [add_apply_inr, isQueryBoundP_query_bind_iff, IsBakeOpenQuery, IsBakeRotateQuery,
          IsBakeStepQuery, IsBakeChallengeQuery, IsBakeRevealQuery, IsBakeUnifQuery]
      · simp [IsBakeOpenQuery, IsBakeRotateQuery, IsBakeStepQuery, IsBakeChallengeQuery,
          IsBakeRevealQuery, IsBakeUnifQuery]
  · cases b
    · simp [adaptiveBranchA, adaptiveBranchBudget, BakeWithinPhase, add_apply_inr,
        IsBakeOpenQuery, IsBakeRotateQuery, IsBakeStepQuery, IsBakeChallengeQuery,
        IsBakeRevealQuery, IsBakeUnifQuery]
    · simp [adaptiveBranchA, adaptiveBranchBudget, BakeWithinPhase]

/-- **Group 3b:** both adaptive branches of `adaptiveBranchA` are reachable in
`support (bakeExpWithEnv ...)`:
1. The even branch reaches epoch 1 with both asymmetric modes `(.oneTime, false)` and
   `(.lastResort, true)` in the challenge stage;
2. The odd branch stays in epoch 0 and allocates its first `.lastResort` key in the
   post-challenge stage (with both `.oneTime` and `.lastResort` Kyber keys and 1 one-time EC key
   in the final store). -/
theorem bakeToy_adaptiveBranch_both_modes_reachable :
    (∃ z ∈ support (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering
        adaptiveBranchA),
      z.2.store.currentEpoch = 1 ∧
      z.2.store.kyberKeys.map (·.origin) = [.oneTime 0 0, .lastResort 1] ∧
      z.2.store.oneTimeECKeys.length = 1) ∧
    (∃ z ∈ support (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering
        adaptiveBranchA),
      z.2.store.currentEpoch = 0 ∧
      z.2.store.kyberKeys.map (·.origin) = [.oneTime 0 0, .oneTime 0 1, .lastResort 0] ∧
      z.2.store.oneTimeECKeys.length = 1) := by
  have hopen0 :
      bakeToyScheme.initT bakeToyIK .oneTime false bakeToyStore0 =
      (fun pk0 : Fin 32 =>
        (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
          (UMsg.bundle (bakeToyBundle 0 0 pk0 none)),
         { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
           signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
           kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
           oneTimeECKeys := [],
           epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩], usedReplays := [] })) <$> $[0..31] := by
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
      bakeToyStore0, bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber,
      ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
      bind_map_left, Functor.map_map]
    rfl
  have hrot : ∀ pk0 : Fin 32,
      bakeToyScheme.rotateT bakeToyIK
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩], usedReplays := [] } =
      pure (1,
        { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩, ⟨1, 1, bakeToyIK, .ok (), none, 0⟩],
          usedReplays := [] }) := by
    intro pk0
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeRotate, bakeToyAlloc,
      bakeToyOps, bakeToyIK, IdAlloc.allocSpk]
    rfl
  have hopenEven : ∀ pk0 : Fin 32,
      bakeToyScheme.initT bakeToyIK .lastResort true
        { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩, ⟨1, 1, bakeToyIK, .ok (), none, 0⟩],
          usedReplays := [] } =
      (fun pk1 : Fin 32 =>
        (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
          (UMsg.bundle (bakeToyBundle 1 1 pk1 (some (0, 0)))),
         { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 2, nextOpkIdx := 1,
           signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
           kyberKeys :=
             [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
              ⟨1, .lastResort 1, (pk1, pk1), .ok (), false⟩],
           oneTimeECKeys := [⟨1, 0, 0, bakeToyIK, false⟩],
           epochs :=
             [⟨0, 0, bakeToyIK, .ok (), none, 1⟩,
              ⟨1, 1, bakeToyIK, .ok (), some (some (1, (pk1, pk1), .ok ())), 1⟩],
           usedReplays := [] })) <$> $[0..31] := by
    intro pk0
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
      bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber, IdAlloc.allocOpk,
      ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
      bind_map_left, Functor.map_map]
    rfl
  have hopenOdd1 : ∀ pk0 : Fin 32,
      bakeToyScheme.initT bakeToyIK .oneTime false
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩], usedReplays := [] } =
      (fun pk1 : Fin 32 =>
        (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
          (UMsg.bundle (bakeToyBundle 0 1 pk1 none)),
         { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 2, nextOpkIdx := 0,
           signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
           kyberKeys :=
             [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
              ⟨1, .oneTime 0 1, (pk1, pk1), .ok (), false⟩],
           oneTimeECKeys := [],
           epochs := [⟨0, 0, bakeToyIK, .ok (), none, 2⟩], usedReplays := [] })) <$> $[0..31] := by
    intro pk0
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
      bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber,
      ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
      bind_map_left, Functor.map_map]
    rfl
  have hopenOdd2 : ∀ pk0 pk1 : Fin 32,
      bakeToyScheme.initT bakeToyIK .lastResort true
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 2, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys :=
            [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
             ⟨1, .oneTime 0 1, (pk1, pk1), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), none, 2⟩], usedReplays := [] } =
      (fun pk2 : Fin 32 =>
        (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
          (UMsg.bundle (bakeToyBundle 0 2 pk2 (some (0, 0)))),
         { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 3, nextOpkIdx := 1,
           signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
           kyberKeys :=
             [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
              ⟨1, .oneTime 0 1, (pk1, pk1), .ok (), false⟩,
              ⟨2, .lastResort 0, (pk2, pk2), .ok (), false⟩],
           oneTimeECKeys := [⟨0, 2, 0, bakeToyIK, false⟩],
           epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (2, (pk2, pk2), .ok ())), 3⟩],
           usedReplays := [] })) <$> $[0..31] := by
    intro pk0 pk1
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
      bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber, IdAlloc.allocOpk,
      ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
      bind_map_left, Functor.map_map]
    rfl
  have hUinit : bakeToyScheme.U.init bakeToyUK =
      pure (.waitForMsg (Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK)) := rfl
  have hUo : bakeToyScheme.U.output (Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK) =
      pure none := rfl
  let mkEvenEnv (pk0 pk1 : Fin 32) : BakeEnv bakeToyScheme :=
    ⟨2, ⟨Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK, ⟨[]⟩⟩, true,
      [⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle (bakeToyBundle 0 0 pk0 none), 0)]⟩,
          none, false⟩,
       ⟨BakeBobState.awaiting bakeToyIK (),
          ⟨[(UMsg.bundle (bakeToyBundle 1 1 pk1 (some (0, 0))), 1)]⟩, none, false⟩],
      { currentEpoch := 1, nextSpkIdx := 2, nextKyberIdx := 2, nextOpkIdx := 1,
        signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩, ⟨1, 1, bakeToyIK, .ok ()⟩],
        kyberKeys :=
          [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
           ⟨1, .lastResort 1, (pk1, pk1), .ok (), false⟩],
        oneTimeECKeys := [⟨1, 0, 0, bakeToyIK, false⟩],
        epochs :=
          [⟨0, 0, bakeToyIK, .ok (), none, 1⟩,
           ⟨1, 1, bakeToyIK, .ok (), some (some (1, (pk1, pk1), .ok ())), 1⟩],
        usedReplays := [] }⟩
  let mkOddEnv (pk0 pk1 pk2 : Fin 32) : BakeEnv bakeToyScheme :=
    ⟨3, ⟨Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK, ⟨[]⟩⟩, true,
      [⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle (bakeToyBundle 0 0 pk0 none), 0)]⟩,
          none, false⟩,
       ⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle (bakeToyBundle 0 1 pk1 none), 1)]⟩,
          none, false⟩,
       ⟨BakeBobState.awaiting bakeToyIK (),
          ⟨[(UMsg.bundle (bakeToyBundle 0 2 pk2 (some (0, 0))), 2)]⟩, none, false⟩],
      { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 3, nextOpkIdx := 1,
        signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
        kyberKeys :=
          [⟨0, .oneTime 0 0, (pk0, pk0), .ok (), false⟩,
           ⟨1, .oneTime 0 1, (pk1, pk1), .ok (), false⟩,
           ⟨2, .lastResort 0, (pk2, pk2), .ok (), false⟩],
        oneTimeECKeys := [⟨0, 2, 0, bakeToyIK, false⟩],
        epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (2, (pk2, pk2), .ok ())), 3⟩],
        usedReplays := [] }⟩
  have hExp :
      bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering adaptiveBranchA =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let pk0 ← ($[0..31] : ProbComp (Fin 32))
        if (pk0.val % 2 == 0) = true then
          let pk1 ← ($[0..31] : ProbComp (Fin 32))
          pure (decide (false = b), mkEvenEnv pk0 pk1)
        else
          let pk1 ← ($[0..31] : ProbComp (Fin 32))
          let pk2 ← ($[0..31] : ProbComp (Fin 32))
          pure (decide (false = b), mkOddEnv pk0 pk1 pk2)) := by
    unfold bakeExpWithEnv bakeChallengeSession bakeFinalizePartneredWithEnv
    rw [bakeExp_setup_bind bakeToyScheme _ bakeToy_setup]
    simp only [adaptiveBranchA, ProbCompRuntime.probComp, ProbCompLift.id,
      MonadHom.id_apply, pure_bind, bind_assoc]
    refine bind_congr fun b => ?_
    rw [bakeToy_U_init_bind]
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state]
    rw [bakeExp_openT_bind_map _ _ _ _ _ hopen0, bind_assoc]
    refine bind_congr fun pk0 => ?_
    dsimp only [bakeToyBundle, AKE.UAKE.Party.InitResult.opening,
      AKE.UAKE.Party.InitResult.state, List.length_nil, List.nil_append]
    split_ifs with hev
    · rw [bakeExp_rotateEpoch_bind_pure _ _ _ _ (hrot pk0),
        bakeExp_openT_bind_map _ _ _ _ _ (hopenEven pk0), bind_assoc]
      refine bind_congr fun pk1 => ?_
      simp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
        simulateQ_pure, StateT.run_pure, pure_bind, hUo, Option.join_none, Option.isNone_none,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, bakeRevealedPartnered, bakeToyPartnering,
        bakePartnering, Protocols.Models.PQXDHGen.UAKE.aliceSid, reduceCtorEq, false_and,
        exists_false]
      cases b <;> rfl
    · rw [bakeExp_openT_bind_map _ _ _ _ _ (hopenOdd1 pk0), bind_assoc]
      refine bind_congr fun pk1 => ?_
      simp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
        simulateQ_pure, StateT.run_pure, pure_bind, hUo, Option.join_none, Option.isNone_none,
        Bool.not_false, ↓reduceIte]
      rw [bakeExp_openT_bind_map _ _ _ _ _ (hopenOdd2 pk0 pk1), bind_assoc]
      refine bind_congr fun pk2 => ?_
      simp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
        simulateQ_pure, StateT.run_pure, pure_bind, bakeRevealedPartnered, bakeToyPartnering,
        bakePartnering, Protocols.Models.PQXDHGen.UAKE.aliceSid, reduceCtorEq, false_and,
        exists_false]
      cases b <;> rfl
  constructor
  · refine ⟨(true, mkEvenEnv 0 0), ?_, rfl, rfl, rfl⟩
    rw [hExp]
    rw [mem_support_bind_iff]
    refine ⟨false, by simp, ?_⟩
    rw [mem_support_bind_iff]
    refine ⟨(0 : Fin 32), by simp, ?_⟩
    simp only [show ((0 : Fin 32).val % 2 == 0) = true by decide, ↓reduceIte]
    rw [mem_support_bind_iff]
    exact ⟨(0 : Fin 32), by simp, by simp [MonadAttach.support_pure]⟩
  · refine ⟨(true, mkOddEnv 1 0 0), ?_, rfl, rfl, rfl⟩
    rw [hExp]
    rw [mem_support_bind_iff]
    refine ⟨false, by simp, ?_⟩
    rw [mem_support_bind_iff]
    refine ⟨(1 : Fin 32), by simp, ?_⟩
    simp only [show ((1 : Fin 32).val % 2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [mem_support_bind_iff]
    refine ⟨(0 : Fin 32), by simp, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨(0 : Fin 32), by simp, by simp [MonadAttach.support_pure]⟩

/-! ## Group 4: Complete seven-case atomic check-and-mark replay suite -/

/-- A store with one live `.oneTime` Kyber key (`kid = 0`) and one live `.lastResort` Kyber key
(`kid = 1`) under signed prekey `sid = 0`. -/
private def replayFixtureStore : ReceiverPrekeyStore bakeToyTypes where
  currentEpoch := 0
  nextSpkIdx := 1
  nextKyberIdx := 2
  nextOpkIdx := 0
  signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩]
  kyberKeys :=
    [⟨0, .oneTime 0 0, (0, 0), .ok (), false⟩,
     ⟨1, .lastResort 0, (1, 1), .ok (), false⟩]
  oneTimeECKeys := []
  epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (1, (1, 1), .ok ())), 2⟩]
  usedReplays := []

/-- **Group 4(i):** After accepting a last-resort wire, a second wire carrying the same
`(kyber_id, signed_id, base_key)` triple with a changed payload/ciphertext is rejected by both
`canAccept` and `markAccepted`. -/
theorem bakeToy_replay_i_dupTriple_changedPayload_rejected :
    let w₁ : Wire bakeToyTypes := bakeToyWire 0 1 2 none
    let w₂ : Wire bakeToyTypes := { w₁ with identity := 5 }
    ∃ st', replayFixtureStore.markAccepted w₁ = some st' ∧
      st'.canAccept w₂ = false ∧
      st'.markAccepted w₂ = none := by
  refine ⟨{ replayFixtureStore with usedReplays := [(1, 0, 2)] }, ?_, ?_, ?_⟩
  · have hcan : replayFixtureStore.canAccept (bakeToyWire 0 1 2 none) = true := by
      simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
        ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
    unfold ReceiverPrekeyStore.markAccepted
    rw [hcan]
    rfl
  · simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire]
  · simp [replayFixtureStore, ReceiverPrekeyStore.markAccepted, ReceiverPrekeyStore.canAccept,
      wireReplayTriple, bakeToyWire]

/-- **Group 4(ii):** After accepting a last-resort wire with `base_key = 2`, a second wire using
the same last-resort Kyber prekey with a fresh `base_key = 3` is accepted by `canAccept` and
`markAccepted`. -/
theorem bakeToy_replay_ii_lastResort_freshBase_accepted :
    let w₁ := bakeToyWire 0 1 2 none
    let w₂ := bakeToyWire 0 1 3 none
    ∃ st₁ st₂,
      replayFixtureStore.markAccepted w₁ = some st₁ ∧
      st₁.canAccept w₂ = true ∧
      st₁.markAccepted w₂ = some st₂ ∧
      st₂.usedReplays = [(1, 0, 3), (1, 0, 2)] := by
  refine ⟨{ replayFixtureStore with usedReplays := [(1, 0, 2)] },
    { replayFixtureStore with usedReplays := [(1, 0, 3), (1, 0, 2)] }, ?_, ?_, ?_, rfl⟩
  · have hcan : replayFixtureStore.canAccept (bakeToyWire 0 1 2 none) = true := by
      simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
        ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
    unfold ReceiverPrekeyStore.markAccepted
    rw [hcan]
    rfl
  · simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
      ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
  · have hcan : ({ replayFixtureStore with usedReplays := [(1, 0, 2)] }).canAccept
        (bakeToyWire 0 1 3 none) = true := by
      simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
        ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
    unfold ReceiverPrekeyStore.markAccepted
    rw [hcan]
    rfl

/-- **Group 4(iii):** Consuming a `.oneTime` Kyber prekey (`kid = 0`) blocks a later wire on the
same `kid = 0` even with a fresh `base_key = 3`. -/
theorem bakeToy_replay_iii_oneTime_consumed_blocks_freshBase :
    let w₁ := bakeToyWire 0 0 2 none
    let w₂ := bakeToyWire 0 0 3 none
    ∃ st₁,
      replayFixtureStore.markAccepted w₁ = some st₁ ∧
      st₁.lookupLiveKyber 0 = none ∧
      st₁.canAccept w₂ = false ∧
      st₁.markAccepted w₂ = none := by
  refine ⟨{ replayFixtureStore with
      kyberKeys :=
        [⟨0, .oneTime 0 0, (0, 0), .ok (), true⟩,
         ⟨1, .lastResort 0, (1, 1), .ok (), false⟩]
      usedReplays := [(0, 0, 2)] }, ?_, ?_, ?_, ?_⟩
  · have hcan : replayFixtureStore.canAccept (bakeToyWire 0 0 2 none) = true := by
      simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
        ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
    unfold ReceiverPrekeyStore.markAccepted
    rw [hcan]
    rfl
  · simp [ReceiverPrekeyStore.lookupLiveKyber]
  · simp [ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
      ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
  · simp [ReceiverPrekeyStore.markAccepted, ReceiverPrekeyStore.canAccept, wireReplayTriple,
      bakeToyWire, ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]

/-- **Group 4(iv):** A rejected inner AEAD decryption `(false, false)` returns `.reject` and
preserves `replayFixtureStore` untouched, so retrying the same wire with a valid ciphertext
`(true, true)` immediately succeeds. -/
theorem bakeToy_replay_iv_rejectedMAC_preserves_store_and_retry_succeeds :
    let w := bakeToyWire 0 1 2 none
    bakeToyScheme.stepT (BakeBobState.awaiting bakeToyIK ()) (UMsg.initial w (false, false))
        replayFixtureStore =
      pure (.reject, replayFixtureStore) ∧
    bakeToyScheme.stepT (BakeBobState.awaiting bakeToyIK ()) (UMsg.initial w (true, true))
        replayFixtureStore =
      pure (.acceptAndSend (BakeBobState.done bakeToyIK () (bakeToyBV 2 1 none) ())
        (UMsg.confirmation (true, true)) true,
        { replayFixtureStore with usedReplays := [(1, 0, 2)] }) := by
  have hcan : replayFixtureStore.canAccept (bakeToyWire 0 1 2 none) = true := by
    simp [replayFixtureStore, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
      ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
  have htry := bakeToy_bobTry_of_lookup replayFixtureStore 0 1 1 2
    (by simp [replayFixtureStore, ReceiverPrekeyStore.lookupSigned])
    (by simp [replayFixtureStore, ReceiverPrekeyStore.lookupLiveKyber]) hcan
  have hmark : replayFixtureStore.markAccepted (bakeToyWire 0 1 2 none) =
      some { replayFixtureStore with usedReplays := [(1, 0, 2)] } := by
    unfold ReceiverPrekeyStore.markAccepted
    rw [hcan]
    rfl
  constructor
  · simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeToyAE, htry]
  · simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeToyAE, htry, hmark]

/-- **Group 4(v):** Stepping an already-completed responder session a second time (even with a
fresh `base_key`) is rejected by `bakeOpImpl` without modifying the store or session list. -/
theorem bakeToy_replay_v_doubleCompletion_rejected :
    let stDone := { replayFixtureStore with usedReplays := [(1, 0, 2)] }
    let sDone : BakeTSession bakeToyScheme :=
      ⟨BakeBobState.done bakeToyIK () (bakeToyBV 2 1 none) (),
       ⟨[(UMsg.initial (bakeToyWire 0 1 2 none) (true, true), 0)]⟩,
       some (some ⟨0⟩), false⟩
    let env0 : BakeEnv bakeToyScheme :=
      ⟨1, ⟨Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK, ⟨[]⟩⟩, false,
       [sDone], stDone⟩
    (bakeOpImpl bakeToyScheme bakeToyIK
        (.stepT 0 (UMsg.initial (bakeToyWire 0 1 5 none) (true, true)))).run env0 =
      pure (.inr (), env0) := by
  rfl

/-- Cross-phase replay adversary: opens a `.lastResort` session in the challenge stage and
completes it on wire `(0, 0, 2)`, then opens a second `.lastResort` session in the post-challenge
stage and replays the exact same wire `(0, 0, 2)`. -/
def crossPhaseReplayA : BakeAdversary bakeToyScheme where
  State := Unit
  challenge _ _ := do
    let (sid0, _) ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT .lastResort false))
    let _ ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepT sid0 (UMsg.initial (bakeToyWire 0 0 2 none) (true, true))))
    pure ()
  post _ _ := do
    let (sid1, _) ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.openT .lastResort false))
    let _ ←
      query (spec := unifSpec + bakeOracleSpec BakeToyKey (UMsg bakeToyTypes (Bool × Bool)))
        (Sum.inr (.stepT sid1 (UMsg.initial (bakeToyWire 0 0 2 none) (true, true))))
    pure false

/-- **Group 4(vi):** Cross-phase replay is blocked: the challenge-stage completion installs
`(0, 0, 2)` into `store.usedReplays`, the post-challenge replay on a freshly opened `.lastResort`
session is rejected (`key = none`), and `completedSessionTriples` stays length 1 and `Nodup`. -/
theorem bakeToy_replay_vi_crossPhase_replay_blocked :
    ∀ z ∈ support (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering
        crossPhaseReplayA),
      z.2.tSessions.length = 2 ∧
      (z.2.tSessions[0]?.bind (·.key.join)) = some ⟨0⟩ ∧
      (z.2.tSessions[1]?.bind (·.key)) = none ∧
      completedSessionTriples z.2 = [(0, 0, 2)] ∧
      (completedSessionTriples z.2).Nodup := by
  have hopen0 :
      bakeToyScheme.initT bakeToyIK .lastResort false bakeToyStore0 =
      (fun pk0 : Fin 32 =>
        (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
          (UMsg.bundle (bakeToyBundle 0 0 pk0 none)),
         { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
           signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
           kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
           oneTimeECKeys := [],
           epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 1⟩],
           usedReplays := [] })) <$> $[0..31] := by
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
      bakeToyStore0, bakeToyAlloc, bakeToyOps, bakeToyIK, IdAlloc.allocKyber,
      ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle, bakeToyBundle,
      bind_map_left, Functor.map_map]
    rfl
  have hstep0 : ∀ pk0 : Fin 32,
      bakeToyScheme.stepT (BakeBobState.awaiting bakeToyIK ())
        (UMsg.initial (bakeToyWire 0 0 2 none) (true, true))
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 1⟩],
          usedReplays := [] } =
      pure (.acceptAndSend (BakeBobState.done bakeToyIK () (bakeToyBV 2 pk0 none) ())
        (UMsg.confirmation (true, true)) true,
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 1⟩],
          usedReplays := [(0, 0, 2)] }) := by
    intro pk0
    let st : ReceiverPrekeyStore bakeToyTypes :=
      { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
        signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
        kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
        oneTimeECKeys := [],
        epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 1⟩],
        usedReplays := [] }
    have hcan : st.canAccept (bakeToyWire 0 0 2 none) = true := by
      simp [st, ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire,
        ReceiverPrekeyStore.lookupSigned, ReceiverPrekeyStore.lookupLiveKyber]
    have htry := bakeToy_bobTry_of_lookup st 0 0 pk0 2
      (by simp [st, ReceiverPrekeyStore.lookupSigned])
      (by simp [st, ReceiverPrekeyStore.lookupLiveKyber]) hcan
    have hmark : st.markAccepted (bakeToyWire 0 0 2 none) =
        some { st with usedReplays := [(0, 0, 2)] } := by
      unfold ReceiverPrekeyStore.markAccepted
      rw [hcan]
      rfl
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeToyAE, htry, hmark, st]
  have hopen1 : ∀ pk0 : Fin 32,
      bakeToyScheme.initT bakeToyIK .lastResort false
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 1⟩],
          usedReplays := [(0, 0, 2)] } =
      pure (AKE.UAKE.Party.InitResult.speakFirst (BakeBobState.awaiting bakeToyIK ())
        (UMsg.bundle (bakeToyBundle 0 0 pk0 none)),
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 2⟩],
          usedReplays := [(0, 0, 2)] }) := by
    intro pk0
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeOpen, drawOptionalOPK,
      bakeToyIK, ReceiverPrekeyStore.currentEpochRecord, updateEpochRecord, bakeBundle,
      bakeToyBundle]
  have hstep1 : ∀ pk0 : Fin 32,
      bakeToyScheme.stepT (BakeBobState.awaiting bakeToyIK ())
        (UMsg.initial (bakeToyWire 0 0 2 none) (true, true))
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 2⟩],
          usedReplays := [(0, 0, 2)] } =
      pure (.reject,
        { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
          signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
          kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
          oneTimeECKeys := [],
          epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 2⟩],
          usedReplays := [(0, 0, 2)] }) := by
    intro pk0
    simp [bakeToyScheme, bakeInitiator, bakeSim, bakeRealHooks, bakeBobTry,
      ReceiverPrekeyStore.canAccept, wireReplayTriple, bakeToyWire]
  intro z hz
  have hUinit : bakeToyScheme.U.init bakeToyUK =
      pure (.waitForMsg (Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK)) := rfl
  have hUo : bakeToyScheme.U.output (Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK) =
      pure none := rfl
  have hTo : ∀ pk0 : Fin 32,
      bakeToyScheme.outputT (BakeBobState.done bakeToyIK () (bakeToyBV 2 pk0 none) ()) =
      pure (some (some ⟨0⟩)) := fun _ => rfl
  have hStep :
      bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift bakeToyPartnering crossPhaseReplayA =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let pk0 ← ($[0..31] : ProbComp (Fin 32))
        let b0 := bakeToyBundle 0 0 pk0 none
        let w := bakeToyWire 0 0 2 none
        let s0 : BakeTSession bakeToyScheme :=
          ⟨BakeBobState.done bakeToyIK () (bakeToyBV 2 pk0 none) (),
           ⟨[(UMsg.bundle b0, 0), (UMsg.initial w (true, true), 1),
             (UMsg.confirmation (true, true), 2)]⟩,
           some (some ⟨0⟩), false⟩
        let s1 : BakeTSession bakeToyScheme :=
          ⟨BakeBobState.awaiting bakeToyIK (), ⟨[(UMsg.bundle b0, 3)]⟩, none, false⟩
        let stFin : ReceiverPrekeyStore bakeToyTypes :=
          { currentEpoch := 0, nextSpkIdx := 1, nextKyberIdx := 1, nextOpkIdx := 0,
            signedKeys := [⟨0, 0, bakeToyIK, .ok ()⟩],
            kyberKeys := [⟨0, .lastResort 0, (pk0, pk0), .ok (), false⟩],
            oneTimeECKeys := [],
            epochs := [⟨0, 0, bakeToyIK, .ok (), some (some (0, (pk0, pk0), .ok ())), 2⟩],
            usedReplays := [(0, 0, 2)] }
        let envFin : BakeEnv bakeToyScheme :=
          ⟨4, ⟨Protocols.Models.PQXDHGen.UAKE.AliceState.start bakeToyUK, ⟨[]⟩⟩, true,
           [s0, s1], stFin⟩
        pure (decide (false = b), envFin)) := by
    unfold bakeExpWithEnv bakeChallengeSession bakeFinalizePartneredWithEnv
    rw [bakeExp_setup_bind bakeToyScheme _ bakeToy_setup]
    simp only [crossPhaseReplayA, ProbCompRuntime.probComp, ProbCompLift.id,
      MonadHom.id_apply, pure_bind, bind_assoc]
    refine bind_congr fun b => ?_
    rw [bakeToy_U_init_bind]
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state]
    rw [bakeExp_openT_bind_map _ _ _ _ _ hopen0, bind_assoc]
    refine bind_congr fun pk0 => ?_
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      List.length_nil, List.nil_append]
    rw [bakeExp_stepT_bind_acceptDone _ _ _ _ _ rfl rfl _ _ _ _ (hstep0 pk0) (hTo pk0)]
    simp only [List.set_cons_zero, simulateQ_pure, StateT.run_pure, pure_bind, hUo,
      Option.join_none, Option.isNone_none, ↓reduceIte]
    rw [bakeExp_openT_bind_pure _ _ _ _ _ (hopen1 pk0)]
    dsimp only [AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [bakeExp_stepT_bind_reject _ _ _ _ _ rfl rfl _ (hstep1 pk0)]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, bakeRevealedPartnered,
      bakeToyPartnering, bakePartnering, Protocols.Models.PQXDHGen.UAKE.aliceSid,
      reduceCtorEq, false_and, exists_false]
    cases b <;> rfl
  rw [hStep] at hz
  simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, -, _, -, rfl⟩ := hz
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  change ([(0, 0, 2)] : List (ℕ × ℕ × Fin 8)).Nodup
  simp

/-- Tiny finite-capacity allocator (`spkCap = 1`, `keyCap = 1`) for exhaustion testing. -/
def tinyAlloc : IdAlloc bakeToyTypes where
  spkCap := 1
  keyCap := 1
  spkId := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  kyberId := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  opkId := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

/-- **Group 4(vii):** ID capacity exhaustion fails closed:
1. `bakeRotate` at `nextSpkIdx = 1 = tinyAlloc.spkCap` leaves the store unchanged at epoch `0`;
2. `bakeOpen` for `.oneTime` at `nextKyberIdx = 1 = tinyAlloc.keyCap` returns `(none, st)`
   without mutating the store;
3. `bakeOpen` for `.lastResort` at `nextKyberIdx = 1 = tinyAlloc.keyCap` caches
   `lastResort := some none` and fails closed on both the first and any subsequent call. -/
theorem bakeToy_replay_vii_idCapacity_exhaustion_failsClosed :
    let stFull : ReceiverPrekeyStore bakeToyTypes :=
      { bakeToyStore0 with
        nextKyberIdx := 1
        kyberKeys := [⟨0, .oneTime 0 0, (0, 0), .ok (), false⟩]
        epochs := [⟨0, 0, bakeToyIK, .ok (), none, 1⟩] }
    let stCached : ReceiverPrekeyStore bakeToyTypes :=
      { stFull with epochs := [⟨0, 0, bakeToyIK, .ok (), some none, 1⟩] }
    bakeRotate bakeToyOps tinyAlloc bakeToyIK stFull = pure (0, stFull) ∧
    bakeOpen bakeToyOps tinyAlloc bakeToyIK .oneTime false stFull = pure (none, stFull) ∧
    bakeOpen bakeToyOps tinyAlloc bakeToyIK .lastResort false stFull = pure (none, stCached) ∧
    bakeOpen bakeToyOps tinyAlloc bakeToyIK .lastResort false stCached = pure (none, stCached) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [bakeRotate, tinyAlloc, IdAlloc.allocSpk, bakeToyStore0]
  · simp [bakeOpen, tinyAlloc, IdAlloc.allocKyber, ReceiverPrekeyStore.currentEpochRecord,
      bakeToyStore0]
  · simp [bakeOpen, tinyAlloc, IdAlloc.allocKyber, ReceiverPrekeyStore.currentEpochRecord,
      updateEpochRecord, bakeToyStore0]
  · simp [bakeOpen, ReceiverPrekeyStore.currentEpochRecord, bakeToyStore0]

/-! ## Group 5: Fixed-kind embedding, recovery coefficients, and code-side total/fault joint-sat -/

/-- **Group 5a (Direct 0-`sorryAx` fixed-kind embedding check):** on `UAKE.toyScheme` and
`UAKE.idleA`, `bakeAdvantage` on `BakeScheme.ofScheme` and `embedFixed` equals
`AKE.UAKE.partneredAdvantage` directly (both equal `0`), proved without invoking deferred
`bakeExp_ofScheme_embedFixed`. -/
theorem bakeToy_embedFixed_idle_eq (kind : PrekeyKind) (opk : Bool) :
    let π := Protocols.Models.PQXDHGen.UAKE.genPartnering
      (Protocols.Models.PQXDHGen.UAKE.toyOps true)
      Protocols.Models.PQXDHGen.UAKE.toyAE
      Protocols.Models.PQXDHGen.UAKE.toyPrm () false .oneTime
    bakeAdvantage ProbCompRuntime.probComp (BakePartnering.ofPartnering π)
        (embedFixed (old := Protocols.Models.PQXDHGen.UAKE.toyScheme)
          (bproto := BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme)
          kind opk Protocols.Models.PQXDHGen.UAKE.idleA) =
      AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp π
        (Protocols.Models.PQXDHGen.UAKE.idleA
          (proto := Protocols.Models.PQXDHGen.UAKE.toyScheme)) := by
  intro π
  have hL :
      bakeAdvantage ProbCompRuntime.probComp (BakePartnering.ofPartnering π)
          (embedFixed (old := Protocols.Models.PQXDHGen.UAKE.toyScheme)
            (bproto := BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme)
            kind opk Protocols.Models.PQXDHGen.UAKE.idleA) = 0 := by
    have hExp :
        BakeExp ProbCompRuntime.probComp.toProbCompLift (BakePartnering.ofPartnering π)
          (embedFixed (old := Protocols.Models.PQXDHGen.UAKE.toyScheme)
            (bproto := BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme)
            kind opk Protocols.Models.PQXDHGen.UAKE.idleA) =
        (do let b ← ($ᵗ Bool : ProbComp Bool); pure (decide (false = b))) := by
      have hsetup :
          (BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme).setup =
          pure (Protocols.Models.PQXDHGen.UAKE.toyUK,
            Protocols.Models.PQXDHGen.UAKE.toyTK, ()) := by
        simp [BakeScheme.ofScheme, Protocols.Models.PQXDHGen.UAKE.toy_setup]
      have hUinit :
          (BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme).U.init
            Protocols.Models.PQXDHGen.UAKE.toyUK =
          pure (.waitForMsg (Protocols.Models.PQXDHGen.UAKE.AliceState.start
            Protocols.Models.PQXDHGen.UAKE.toyUK)) := rfl
      have hUo :
          (BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme).U.output
            (Protocols.Models.PQXDHGen.UAKE.AliceState.start
              Protocols.Models.PQXDHGen.UAKE.toyUK) = pure none := rfl
      unfold BakeExp bakeExpWithEnv bakeChallengeSession bakeFinalizePartneredWithEnv
      rw [bakeExp_setup_bind _ _ hsetup]
      simp only [embedFixed, Protocols.Models.PQXDHGen.UAKE.idleA, simulateQ_pure,
        StateT.run_pure, ProbCompRuntime.probComp, ProbCompLift.id, MonadHom.id_apply,
        pure_bind, hUinit, hUo, Option.join_none, Option.isNone_none, ↓reduceIte,
        bakeRevealedPartnered, List.not_mem_nil, false_and, exists_false, decide_false,
        Bool.false_eq_true, map_bind, map_pure,
        AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening]
      refine bind_congr fun b => ?_
      cases b <;> rfl
    unfold bakeAdvantage
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hExp]
    have hhalf :
        Pr{let z ← (do let b ← ($ᵗ Bool : ProbComp Bool); pure (decide (false = b)))}[
          z = true] = 1 / 2 := by
      simpa using prEvent_coin_ignore_tail (pure ())
    rw [hhalf]
    norm_num
  have hR :
      AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp π
        (Protocols.Models.PQXDHGen.UAKE.idleA
          (proto := Protocols.Models.PQXDHGen.UAKE.toyScheme)) = 0 := by
    have hExp :
        AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift π
          (Protocols.Models.PQXDHGen.UAKE.idleA
            (proto := Protocols.Models.PQXDHGen.UAKE.toyScheme)) =
        (do let b ← ($ᵗ Bool : ProbComp Bool); pure (decide (false = b))) := by
      have hUinit : Protocols.Models.PQXDHGen.UAKE.toyScheme.U.init
          Protocols.Models.PQXDHGen.UAKE.toyUK =
          pure (.waitForMsg (Protocols.Models.PQXDHGen.UAKE.AliceState.start
            Protocols.Models.PQXDHGen.UAKE.toyUK)) := rfl
      unfold AKE.UAKE.PartneredExp AKE.UAKE.challengeSession AKE.UAKE.finalizePartnered
      simp only [Protocols.Models.PQXDHGen.UAKE.toy_setup, Protocols.Models.PQXDHGen.UAKE.idleA,
        ProbCompRuntime.probComp, ProbCompLift.id, MonadHom.id_apply, pure_bind, hUinit,
        simulateQ_pure, StateT.run_pure, AKE.UAKE.revealedPartnered, List.not_mem_nil,
        false_and, exists_false, decide_false, bind_assoc]
      refine bind_congr fun b => ?_
      cases b <;> rfl
    unfold AKE.UAKE.partneredAdvantage
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hExp]
    have hhalf :
        Pr{let z ← (do let b ← ($ᵗ Bool : ProbComp Bool); pure (decide (false = b)))}[
          z = true] = 1 / 2 := by
      simpa using prEvent_coin_ignore_tail (pure ())
    rw [hhalf]
    norm_num
  rw [hL, hR]

/-- **Group 5b (Fixed-kind budget embedding & coefficient recovery):** exercises proved 0-`sorry`
`embedFixed_within` on `UAKE.honestA` and verifies all three fixed-kind coefficient identities. -/
theorem bakeToy_embedFixed_within_and_coeffs (kind : PrekeyKind) (opk : Bool)
    (β : AKE.UAKE.Budget) (εpk : ℝ) :
    (embedFixed (old := Protocols.Models.PQXDHGen.UAKE.toyScheme)
      (bproto := BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme) kind opk
      (Protocols.Models.PQXDHGen.UAKE.honestA (UMsg.confirmation ()))).Within
        (BakeBudget.ofUAKE Protocols.Models.PQXDHGen.UAKE.honestBudget) ∧
    (embedFixed (old := Protocols.Models.PQXDHGen.UAKE.toyScheme)
      (bproto := BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme) kind opk
      (Protocols.Models.PQXDHGen.UAKE.honestA (UMsg.confirmation ()))).FixedKind kind ∧
    bakeEpochMult (BakeBudget.ofUAKE β) = 1 ∧
    bakeMult (BakeBudget.ofUAKE β) = Protocols.Models.PQXDHGen.UAKE.mult .oneTime β ∧
    bakeCollTerm (BakeBudget.ofUAKE β) εpk =
      Protocols.Models.PQXDHGen.UAKE.collTerm .oneTime β εpk := by
  have hw := embedFixed_within
    (old := Protocols.Models.PQXDHGen.UAKE.toyScheme)
    (bproto := BakeScheme.ofScheme Protocols.Models.PQXDHGen.UAKE.toyScheme) kind opk
    (Protocols.Models.PQXDHGen.UAKE.honestA (UMsg.confirmation ()))
    Protocols.Models.PQXDHGen.UAKE.honestBudget
    (Protocols.Models.PQXDHGen.UAKE.honestA_within _)
  exact ⟨hw.1, hw.2, rfl, rfl, rfl⟩

/-- Zero-query code-side BAKE adversary sends only fitting messages. -/
theorem bakeIdleA_fitting {m : Type → Type} {K UK TK C : Type}
    {proto : BakeScheme m K UK TK (UMsg codeTypes C)} :
    (bakeIdleA : BakeAdversary proto).SendsFittingBakeCodeMessages :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- Guarded mixed-rotation code-side adversary performing `openT .oneTime true`, `rotateEpoch`,
`openT .lastResort false`, and one guarded challenge/responder exchange while checking
`FitsInMemoryCode` on every delivered bundle. -/
def guardedBakeMixedA {m : Type → Type} {K UK TK C : Type}
    {proto : BakeScheme m K UK TK (UMsg codeTypes C)}
    (w₀ : UMsg codeTypes C) : BakeAdversary proto where
  State := Unit
  challenge _ _ := do
    let _ ← query (spec := unifSpec + bakeOracleSpec K (UMsg codeTypes C))
      (Sum.inr (.openT .oneTime true))
    let _ ← query (spec := unifSpec + bakeOracleSpec K (UMsg codeTypes C))
      (Sum.inr .rotateEpoch)
    let (sid, b?) ← query (spec := unifSpec + bakeOracleSpec K (UMsg codeTypes C))
      (Sum.inr (.openT .lastResort false))
    let m0 := match b? with
      | some (.bundle B) =>
          if B.kyber.key_data.data.length < Usize.max then .bundle B else w₀
      | some w => w
      | none => w₀
    let r1 ← query (spec := unifSpec + bakeOracleSpec K (UMsg codeTypes C))
      (Sum.inr (.stepChallenge m0))
    let m1 := match r1 with
      | .inl (.bundle B) =>
          if B.kyber.key_data.data.length < Usize.max then .bundle B else w₀
      | .inl w => w
      | .inr () => w₀
    let r2 ← query (spec := unifSpec + bakeOracleSpec K (UMsg codeTypes C))
      (Sum.inr (.stepT sid m1))
    let m2 := match r2 with
      | .inl (.bundle B) =>
          if B.kyber.key_data.data.length < Usize.max then .bundle B else w₀
      | .inl w => w
      | .inr () => w₀
    let _ ← query (spec := unifSpec + bakeOracleSpec K (UMsg codeTypes C))
      (Sum.inr (.stepChallenge m2))
    pure ()
  post _ _ := pure false

/-- Budget of `guardedBakeMixedA`: `opens = 2, rotates = 1, steps = 1, challenges = 2`. -/
def guardedBakeMixedBudget : BakeBudget :=
  ⟨⟨2, 1, 1, 2, 0, 0⟩, BakePhaseBudget.zero⟩

/-- `guardedBakeMixedA` satisfies `guardedBakeMixedBudget`. -/
theorem guardedBakeMixedA_within {m : Type → Type} {K UK TK C : Type}
    {proto : BakeScheme m K UK TK (UMsg codeTypes C)} (w₀ : UMsg codeTypes C) :
    (guardedBakeMixedA (proto := proto) w₀).Within guardedBakeMixedBudget := by
  refine ⟨fun _ _ => ?_, fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  simp only [guardedBakeMixedA, guardedBakeMixedBudget, BakeWithinPhase]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      IsBakeOpenQuery, IsBakeRotateQuery, IsBakeStepQuery, IsBakeChallengeQuery,
      IsBakeRevealQuery, IsBakeUnifQuery, not_true_eq_false, ↓reduceIte]
    refine ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun ⟨sid, b?⟩ => ?_⟩⟩⟩
    simp [add_apply_inr, bind_pure_comp, isQueryBoundP_query_bind_iff, IsBakeOpenQuery,
      IsBakeRotateQuery, IsBakeStepQuery, IsBakeChallengeQuery, IsBakeRevealQuery,
      IsBakeUnifQuery]

/-- `guardedBakeMixedA` sends only fitting code messages when `FitsInMemoryCode w₀`. -/
theorem guardedBakeMixedA_fitting {m : Type → Type} {K UK TK C : Type}
    {proto : BakeScheme m K UK TK (UMsg codeTypes C)} {w₀ : UMsg codeTypes C}
    (hw₀ : FitsInMemoryCode w₀) :
    (guardedBakeMixedA (proto := proto) w₀).SendsFittingBakeCodeMessages := by
  have hguardOpt : ∀ w? : Option (UMsg codeTypes C),
      FitsInMemoryCode (match w? with
        | some (.bundle B) =>
            if B.kyber.key_data.data.length < Usize.max then .bundle B else w₀
        | some w => w
        | none => w₀) := by
    intro w?
    cases w? with
    | none => exact hw₀
    | some w =>
      cases w with
      | bundle B =>
        dsimp only; split_ifs with h
        · exact h
        · exact hw₀
      | initial _ _ => trivial
      | confirmation _ => trivial
  refine ⟨fun _ _ => ?_, fun _ _ => trivial⟩
  simp only [guardedBakeMixedA, isQueryBoundP_query_bind_iff, add_apply_inr,
    HasQuery.instOfMonadLift_query, not_false_eq_true, ↓reduceIte]
  refine ⟨Or.inl trivial, fun _ =>
    ⟨Or.inl trivial, fun _ => ⟨Or.inl trivial, fun ⟨_, b?⟩ => ?_⟩⟩⟩
  dsimp only
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (not_not.mpr (hguardOpt b?)), fun r1 => ?_⟩
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (not_not.mpr ?_), fun r2 => ?_⟩
  · rcases r1 with (_ | _ | _) | _
    · dsimp only; split_ifs with h <;> assumption
    · trivial
    · trivial
    · exact hw₀
  · rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (not_not.mpr ?_), fun _ => trivial⟩
    rcases r2 with (_ | _ | _) | _
    · dsimp only; split_ifs with h <;> assumption
    · trivial
    · trivial
    · exact hw₀

private theorem codeIdAlloc_hasRoom_of_le (β : BakeBudget)
    (h1 : 1 + β.ch.rotates + β.po.rotates ≤ 2 ^ 32)
    (h2 : β.ch.opens + β.po.opens ≤ 2 ^ 32) :
    codeIdAlloc.HasRoom β :=
  ⟨h1, h2⟩

private theorem lt_two_pow_of_lt_16 {n k : ℕ} (h : n < 16) (hk : 4 ≤ k) : n < 2 ^ k := by
  have h1 : 16 ≤ 2 ^ 4 := by decide
  have h2 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact lt_of_lt_of_le h (le_trans h1 h2)

/-- **Group 5c (Code-side total / `_extracted` joint satisfiability):** builds every premise of
`pqxdh_bake_secure_dh_extracted` and `pqxdh_bake_secure_kem_extracted` simultaneously at both
`(toyP, bakeIdleA, BakeBudget.zero)` and `(toyP320, guardedBakeMixedA, guardedBakeMixedBudget)`. -/
theorem bakeCode_jointSat_total (d : libsignal_core.address.DeviceId)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := Protocols.PQXDH.Fixtures.toyPrm d
    let cc := Protocols.PQXDH.Fixtures.toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    (ExtractedContracts Protocols.PQXDH.Fixtures.toyP prm
        (max 1 BakeBudget.zero.ch.challenges) ∧
      ExtractedKEMContracts Protocols.PQXDH.Fixtures.toyP 1 1 ∧
      (bakeIdleA : BakeAdversary
        (bakeCodeScheme Protocols.PQXDH.Fixtures.toyP prm () cc)).SendsFittingBakeCodeMessages ∧
      (bakeIdleA : BakeAdversary
        (bakeCodeScheme Protocols.PQXDH.Fixtures.toyP prm () cc)).Within BakeBudget.zero ∧
      codeIdAlloc.HasRoom BakeBudget.zero ∧
      BakeBudget.zero.ch.steps + BakeBudget.zero.po.steps + 1 < 2 ^ 768) ∧
    (ExtractedContracts Protocols.PQXDH.Fixtures.toyP320 prm
        (max 1 guardedBakeMixedBudget.ch.challenges) ∧
      ExtractedKEMContracts Protocols.PQXDH.Fixtures.toyP320 1 1 ∧
      (guardedBakeMixedA (proto :=
        bakeCodeScheme Protocols.PQXDH.Fixtures.toyP320 prm () cc)
          w₀).SendsFittingBakeCodeMessages ∧
      (guardedBakeMixedA (proto :=
        bakeCodeScheme Protocols.PQXDH.Fixtures.toyP320 prm () cc)
          w₀).Within guardedBakeMixedBudget ∧
      codeIdAlloc.HasRoom guardedBakeMixedBudget ∧
      guardedBakeMixedBudget.ch.steps + guardedBakeMixedBudget.po.steps + 1 < 2 ^ 768) := by
  intro prm cc w₀
  refine ⟨⟨Protocols.PQXDH.Fixtures.extractedContracts_buf 160 _ (by decide) _ _
      (Protocols.PQXDH.Fixtures.toy_pqKeyShape 160) prm
      (Protocols.PQXDH.Fixtures.toyPrm_addrFits d)
      hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH hUuid,
    Protocols.PQXDH.Fixtures.toy_extractedKEMContracts 160 hCtRT,
    bakeIdleA_fitting,
    bakeIdleA_within _,
    codeIdAlloc_hasRoom_of_le _ (by decide) (by decide),
    lt_two_pow_of_lt_16 (by decide) (by decide)⟩,
   ⟨Protocols.PQXDH.Fixtures.extractedContracts_buf 320 _ (by decide) _ _
      (Protocols.PQXDH.Fixtures.toy_pqKeyShape 320) prm
      (Protocols.PQXDH.Fixtures.toyPrm_addrFits d)
      hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH hUuid,
    Protocols.PQXDH.Fixtures.toy_extractedKEMContracts 320 hCtRT,
    guardedBakeMixedA_fitting trivial,
    guardedBakeMixedA_within _,
    codeIdAlloc_hasRoom_of_le _ (by decide) (by decide),
    lt_two_pow_of_lt_16 (by decide) (by decide)⟩⟩

/-- **Group 5d (Code-side unbundled `_fault` joint satisfiability):** constructs every unbundled
non-external premise of `pqxdh_bake_secure_dh_fault` and `pqxdh_bake_secure_kem_fault` directly
(without `SendsFittingBakeCodeMessages`, `UuidTryParseTotal`, or `AddressFitsInMemory`) for
`guardedBakeMixedA` at `guardedBakeMixedBudget`. -/
theorem bakeCode_jointSat_fault (d : libsignal_core.address.DeviceId)
    (hCtRT : LibcruxCiphertextRoundTrip) :
    let prm := Protocols.PQXDH.Fixtures.toyPrm d
    let cc := Protocols.PQXDH.Fixtures.toyCC d
    let P := Protocols.PQXDH.Fixtures.toyP320
    let Dom : List U8 → Prop := fun _ => True
    let A : BakeAdversary (bakeCodeScheme P prm () cc) :=
      guardedBakeMixedA (.confirmation ())
    let β := guardedBakeMixedBudget
    RngTotal P.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom ∧
    (∀ r ∈ support P.coins, Dom r) ∧
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) ∧
    (∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ (1 : ℝ)) ∧
    LibcruxKyberDeltaCorrect P (1 : ℝ≥0) ∧
    A.Within β ∧
    codeIdAlloc.HasRoom β ∧
    β.ch.steps + β.po.steps + 1 < 2 ^ 768 ∧
    CoinsDrawsFresh P (max 1 β.ch.challenges) := by
  intro prm cc P Dom A β
  have hkem := Protocols.PQXDH.Fixtures.toy_extractedKEMContracts 320 hCtRT
  exact ⟨Protocols.PQXDH.Fixtures.rngTotal_buf,
    Protocols.PQXDH.Fixtures.rngTotal_buf,
    fun _ _ => trivial,
    Protocols.PQXDH.Fixtures.toy_pqKeyShape 320,
    hkem.pkMaxProb,
    hkem.deltaCorrect,
    guardedBakeMixedA_within _,
    codeIdAlloc_hasRoom_of_le _ (by decide) (by decide),
    lt_two_pow_of_lt_16 (by decide) (by decide),
    Protocols.PQXDH.Fixtures.coinsDrawsFresh_buf _ 320 (by decide) _ _⟩

end

end ProtocolsTest.PQXDH.BAKEFixtures
