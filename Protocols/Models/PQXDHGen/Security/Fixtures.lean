/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Reductions

/-!
# Fixtures for the UAKE bounds

**Budget premise.** `idleA` makes no oracle queries, and `honestA w₀` relays one session of Bob to
the challenge session: it makes one `openT`, one `stepT`, and two `stepChallenge` queries in its
challenge stage, and no queries in its key-distinguishing stage. `idleA` is within the zero budget.
`honestA` is within `honestBudget`, and, when Alice's long-term input type is nonempty, not within
the zero budget. Hence the budget premise of the bounds can hold and is not trivial.

**Toy instances.** The instances `toyOps v` have:
- curve25519 keys in `Fin 3`, with agreement `(x + Y).val`;
- a deterministic curve25519 key draw;
- a uniform base key of Alice;
- byte strings in `ℕ`;
- one key in `ToyKey`;
- signatures that verify exactly when `v` holds.

**Premises at both instances.** `toy_dhReqs` and `toy_pqReqs` show that, at both instances, the
requirements `DHReqs` and `PQReqs` of both bounds hold, with `εdh = 1/3`, `εpk = 1`, `δ = 0`, and
an explicit fresh-input function. Both reuse `toy_modelReqs` for the shared requirements.

**Accepting instance.** At `toyOps true` with the cipher `toyAE`, the challenge session of
`honestA` outputs a key with probability `1` (`toy_challenge_completes`).
`toy_honest_requirements` proves the additional key-agreement requirements of `honest_joint`:
valid signatures, canonical public keys, and the version and account parts of `Honest`. It also
proves, separately, that `toyAE` is perfectly correct. `honest_joint` takes no cipher
assumption.

**No-accept instance.** At `toyOps false` with the cipher `nullAE`, every primitive advantage of
the Diffie-Hellman bound is `0` for every adversary, and its right-hand side is less than `1/2`
when `β.ch.steps ≤ 1`. At this instance no run accepts. This shows only that the right-hand side
is not always at least `1/2`, not that it is small when Alice accepts.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- The adversary that makes no oracle queries and guesses `false`. -/
def idleA {m : Type → Type} {K UK TK W : Type} {proto : AKE.UAKE.Scheme m K UK TK W} :
    AKE.UAKE.Adversary proto := ⟨Unit, fun _ _ => pure (), fun _ _ => pure false⟩

/-- The adversary that opens one session of Bob, delivers its bundle to the challenge session,
delivers Alice's answer to the session, and delivers the session's answer to the challenge
session. It replaces any missing answer by `w₀` and guesses `false`. -/
def honestA {m : Type → Type} {K UK TK W : Type} {proto : AKE.UAKE.Scheme m K UK TK W}
    (w₀ : W) : AKE.UAKE.Adversary proto where
  State := Unit
  challenge _ _ := do
    let (sid, b?) ← query (spec := unifSpec + AKE.UAKE.oracleSpec K W) (Sum.inr .openT)
    let r₁ ← query (spec := unifSpec + AKE.UAKE.oracleSpec K W)
      (Sum.inr (.stepChallenge (b?.getD w₀)))
    let r₂ ← query (spec := unifSpec + AKE.UAKE.oracleSpec K W)
      (Sum.inr (.stepT sid (r₁.elim id fun _ => w₀)))
    let _ ← query (spec := unifSpec + AKE.UAKE.oracleSpec K W)
      (Sum.inr (.stepChallenge (r₂.elim id fun _ => w₀)))
    pure ()
  post _ _ := pure false

/-- The budget of `honestA`: one opening, one step and two challenge steps in the challenge
stage, and nothing else. -/
def honestBudget : AKE.UAKE.Budget := ⟨⟨1, 1, 2, 0, 0⟩, AKE.UAKE.PhaseBudget.zero⟩

/-- `idleA` is within the zero budget. -/
theorem idleA_within {m : Type → Type} {K UK TK W : Type}
    {proto : AKE.UAKE.Scheme m K UK TK W} :
    (idleA : AKE.UAKE.Adversary proto).Within AKE.UAKE.Budget.zero :=
  ⟨fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩,
    fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩

/-- `honestA` is within `honestBudget`. -/
theorem honestA_within {m : Type → Type} {K UK TK W : Type}
    {proto : AKE.UAKE.Scheme m K UK TK W} (w₀ : W) :
    (honestA w₀ : AKE.UAKE.Adversary proto).Within honestBudget := by
  refine ⟨fun uk w => ?_, fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  simp only [honestA, honestBudget, AKE.UAKE.WithinPhase, bind_pure_comp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      not_true_eq_false, Order.lt_one_iff, or_true, ↓reduceIte, tsub_self, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, Order.lt_one_iff, or_self, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, Order.lt_two_iff, zero_le, or_self, ↓reduceIte,
      true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, lt_self_iff_false, or_false, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, lt_self_iff_false, or_false, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]

/-- When Alice's long-term input type is nonempty, `honestA` is not within the zero budget. -/
theorem honestA_not_within_zero {m : Type → Type} {K UK TK W : Type} [Nonempty UK]
    {proto : AKE.UAKE.Scheme m K UK TK W} (w₀ : W) :
    ¬ (honestA w₀ : AKE.UAKE.Adversary proto).Within AKE.UAKE.Budget.zero := by
  intro h
  have := (h.1 (Classical.arbitrary UK) none).1
  simp [honestA, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero] at this

/-- The one-element key type of the toy instances. -/
structure ToyKey where
  deriving DecidableEq

/-- `ToyKey` is finite. -/
instance : Fintype ToyKey := ⟨{⟨⟩}, fun x => by cases x; exact Finset.mem_singleton_self _⟩

/-- The sampler of `ToyKey` returns its only element. -/
instance : SampleableType ToyKey where
  selectElem := pure ⟨⟩
  evalDist_selectElem_eq_uniform := by
    intro _ _
    have : Nonempty ToyKey := ⟨⟨⟩⟩
    apply MeasureTheory.Measure.ext_of_singleton
    intro x
    cases x
    rw [evalDist_pure, ProbabilityTheory.uniformOn_univ_apply_singleton,
      show Fintype.card ToyKey = 1 from rfl]
    simp

/-- The carriers of the toy instances. -/
abbrev toyTypes : Types where
  Pub := Fin 3
  Priv := Fin 3
  PK := Unit
  SK := Unit
  Bytes := ℕ
  CT := Unit
  Sig := Unit
  Key := ToyKey
  Err := Unit
  Addr := Unit
  Id := Unit
  Ver := Unit
  Record := Unit
  Tail := Unit

/-- The toy operations: the curve25519 key pair `(0, 0)`, the agreement `(x + Y).val`, a uniform
base key of Alice, a decapsulation and a derivation that always return, and signatures that
verify exactly when `v` holds. -/
def toyOps (v : Bool) : Ops toyTypes where
  ecKeys := pure (0, 0)
  pqKeys := pure ((), ())
  agree x Y := .ok (x + Y).val
  canonical _ := true
  encodeEC X := X.val
  encodePQ _ := 3
  sign _ _ := pure (.ok ())
  verify _ _ _ := v
  aliceDraw _ := (fun x : Fin 3 =>
    ((.ok (x, x) : Ans toyTypes (EC toyTypes)), (.ok (0, ()) : Ans toyTypes (ℕ × Unit)))) <$>
      $[0..2]
  decaps _ _ := .ok 0
  derive _ _ _ _ _ := .ok ⟨⟨⟩, ⟨⟩, 0, ⟨⟩⟩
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

/-- A cipher that always decrypts to the unit plaintext. -/
def toyAE : AEAD.Scheme ProbComp Unit ToyKey (Fin 3 × Fin 3 × Unit) Unit where
  encrypt _ _ _ := pure ()
  decrypt _ _ _ := some ()

/-- A cipher that never decrypts. -/
def nullAE : AEAD.Scheme ProbComp Unit ToyKey (Fin 3 × Fin 3 × Unit) Unit where
  encrypt _ _ _ := pure ()
  decrypt _ _ _ := none

/-- The toy public constants. -/
def toyPrm : UParams toyTypes := ⟨(), (), (), (), fun _ => (), fun _ => ()⟩

/-- A toy key pair is valid when its two halves are equal. -/
def toyValid : EC toyTypes → Prop := fun k => k.1 = k.2

/-- Every toy byte string is good. -/
def toyGood : ℕ → Prop := fun _ => True

/-- The toy encoding of a Kyber secret. -/
def toyEnc : ToyKey → ℕ := fun _ => 0

/-- A toy input outside the list `L`: its first slot exceeds the sum of the first slots of
`L`. -/
def toyFreshIn (L : List (GIn toyTypes)) : GIn toyTypes :=
  ((L.map Prod.fst).sum + 1, 0, 0, none)

/-- At `toyOps v`, the requirements shared by both UAKE bounds hold. -/
theorem toy_modelReqs (v : Bool) :
    ModelReqs (toyOps v) toyValid (fun _ => True) toyGood (fun _ => True) where
  ecValid := by
    intro k hk
    simp only [toyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hk
    subst hk
    rfl
  pqShape := by
    intro _ _
    trivial
  aliceDrawValid := by
    intro k _ z hz
    simp only [ExceptT.stM_eq, toyOps, MonadAttach.support_map, ProbComp.support_uniformFin,
      Nat.reduceAdd, Set.image_univ, Set.mem_range] at hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨(x, x), 0, (), rfl, rfl, trivial, trivial⟩
  agreeSymm := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ha hb
    simp only [toyValid] at ha hb
    subst ha hb
    exact ⟨(a + b).val, trivial, rfl, by simp [toyOps, add_comm]⟩
  agreeGood := by
    intro _ _ _ _ _
    trivial
  agreeErrorPublic := by
    intro x y Y _ _
    exact iff_of_eq rfl
  deriveReturns := by
    intro _ _ _ _ _ _ _ _ _ _
    exact ⟨⟨⟨⟩, ⟨⟩, 0, ⟨⟩⟩, rfl, rfl⟩
  signReturns := by
    intro _ _ _ z hz
    simp only [ExceptT.stM_eq, toyOps, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    exact ⟨(), hz⟩
  freshNoReuse := by
    intro _
    rfl
  encodeSeparated := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk X hX
      simp only [toyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact Fin.ext hX
    · intro _ _ _ _
      rfl
    · intro k hk pk
      simp only [toyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hk
      subst hk
      simp [toyOps]
    · intro _ _ X hX
      have := X.isLt
      simp only [toyOps] at hX
      omega

/-- At `toyOps v`, the requirements of the Diffie-Hellman bound hold with `εdh = 1/3`. -/
theorem toy_dhReqs (v : Bool) :
    DHReqs (toyOps v) toyValid (fun _ => True) toyGood (fun _ => True) (1 / 3) where
  toModelReqs := toy_modelReqs v
  decapsGood := by
    intro _ _ _ _ _
    trivial
  agreeUnpredictable := by
    intro pk b _ d
    classical
    have hc : (Finset.univ.filter fun x : Fin 3 =>
        ∃ a : EC toyTypes, (Except.ok (x, x) : Ans toyTypes (EC toyTypes)) = .ok a ∧
          (toyOps v).agree a.2 b.1 = .ok d).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Except.ok.injEq] at hx hy
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨a', rfl, ha'⟩ := hy
      simp only [toyOps, Except.ok.injEq] at ha ha'
      exact add_right_cancel (Fin.ext (ha.trans ha'.symm))
    change (Pr{let z ← (fun x : Fin 3 => ((.ok (x, x) : Ans toyTypes (EC toyTypes)),
      (.ok (0, ()) : Ans toyTypes (ℕ × Unit)))) <$> $[0..2]}[∃ a, z.1 = .ok a ∧
        (toyOps v).agree a.2 b.1 = .ok d]).toReal ≤ 1 / 3
    rw [prEvent_map, ProbComp.prEvent_uniformFin]
    dsimp only
    calc _ ≤ ((1 : ℝ≥0∞) / (((2 : ℕ) : ℝ≥0∞) + 1)).toReal := by
          apply ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity))
          gcongr
          exact_mod_cast hc
      _ = 1 / 3 := by norm_num

/-- At `toyOps v`, the requirements of the post-quantum bound hold for every budget `β`, with
`εpk = 1`, `δ = 0` and the fresh-input function `toyFreshIn`. -/
theorem toy_pqReqs (v : Bool) (β : AKE.UAKE.Budget) :
    PQReqs (toyOps v) toyEnc toyValid (fun _ => True) toyGood (fun _ => True) 1 0 β
      toyFreshIn where
  toModelReqs := toy_modelReqs v
  pkUnpredictable := by
    intro pk
    simp
  kemDeltaCorrect := by
    rw [KemDeltaCorrect, kemOf_deltaCorrect_iff, (prEvent_eq_one_iff _ _).2]
    · simp
    intro b hb
    simpa [kemOK, toyOps] using hb
  deltaNeTop := by
    simp
  encGood := by
    intro _
    trivial
  freshInGood := by
    intro L _
    refine ⟨⟨trivial, trivial, trivial, fun _ _ => trivial⟩, fun h => ?_⟩
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) h)
    simp [toyFreshIn] at this

/-- At the accepting instance, the additional key-agreement requirements of `honest_joint` hold:
signatures verify, public keys are canonical, the version is not the pre-Kyber version, and both
account checks return. Separately, the wrapper cipher `toyAE` is perfectly correct.
`honest_joint` takes no such cipher assumption. -/
theorem toy_honest_requirements :
    SignValid (toyOps true) toyValid ∧ PubCanonical (toyOps true) toyValid ∧
    (toyOps true).preKyber toyPrm.version = false ∧
    (∃ b, (toyOps true).account 0 toyPrm.a 0 toyPrm.b = .ok b) ∧
    (∃ b, (toyOps true).account 0 toyPrm.b 0 toyPrm.a = .ok b) ∧
    AEAD.PerfectlyCorrect toyAE := by
  refine ⟨?_, fun _ _ => rfl, rfl, ⟨false, rfl⟩, ⟨false, rfl⟩, ?_⟩
  · intro _ _ _ z hz
    simp only [toyOps, ExceptT.stM_eq, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    exact ⟨(), hz, rfl⟩
  · intro msg ad
    rw [prEvent_eq_one_iff]
    intro b hb
    simpa [AEAD.CorrectExp, toyAE] using hb

/-- The scheme at the accepting toy instance, with one-time Kyber keys and no one-time
prekey. -/
abbrev toyScheme :
    AKE.UAKE.Scheme ProbComp ToyKey (AliceLT toyTypes Unit) (BobLT toyTypes)
      (UMsg toyTypes Unit) :=
  uakeInitiator (toyOps true) toyAE toyPrm () false .oneTime

/-- Alice's long-term input at the toy instance. -/
def toyUK : AliceLT toyTypes Unit := ⟨(0, 0), 0, ()⟩
/-- Bob's long-term input at the toy instance. -/
def toyTK : BobLT toyTypes := ⟨(0, 0), (0, 0), .ok (), none⟩
/-- The keys of a session of Bob at the toy instance. -/
def toySession : BobSession toyTypes := ⟨none, ((), ()), ()⟩
/-- The bundle of that session. -/
def toyBundle : Bundle toyTypes := bundleOf toyPrm toyTK () toySession
/-- Alice's view for the base key `(x, x)`. -/
def toyAV (x : Fin 3) : AView toyTypes :=
  ⟨⟨(0, 0), (x, x), 0, 0, none, 0, (), false⟩, ⟨⟨⟩, ⟨⟩, 0, ⟨⟩⟩, ()⟩
/-- Bob's view for Alice's base key `x`. -/
def toyBV (x : Fin 3) : BView toyTypes :=
  ⟨⟨(0, 0), (0, 0), none, ((), ()), 0, x, (), false⟩, ⟨⟨⟩, ⟨⟩, 0, ⟨⟩⟩⟩

/-- The toy setup is deterministic. -/
theorem toy_setup : toyScheme.setup = pure (toyUK, toyTK) := rfl

/-- A session of Bob at the toy instance publishes `toyBundle`. -/
theorem toy_T_init :
    toyScheme.T.init toyTK =
      pure (.speakFirst (BobState.awaiting toyTK toySession ()) (UMsg.bundle toyBundle)) := rfl

/-- On `toyBundle`, Alice's step with the base key `(x, x)` returns `toyAV x`. -/
private theorem toy_aliceTry (x : Fin 3) :
    aliceTry (toyOps true) toyPrm toyUK toyBundle (.ok (x, x)) (.ok (0, ())) = .ok (toyAV x) := by
  fin_cases x <;> rfl

/-- On `toyBundle`, Alice accepts for every base key that she draws. -/
theorem toy_U_bundle :
    ∀ r ∈ support (toyScheme.U.step (AliceState.start toyUK) (UMsg.bundle toyBundle)),
      ∃ x : Fin 3, r = .acceptAndSend (AliceState.sent toyUK (toyAV x) (.ok (0, ())) ())
        (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) ()) false := by
  intro r hr
  have hd : (toyOps true).aliceDraw toyBundle.kyber = (fun x : Fin 3 =>
      ((.ok (x, x) : Ans toyTypes (EC toyTypes)), (.ok (0, ()) : Ans toyTypes (ℕ × Unit)))) <$>
        $[0..2] := rfl
  simp only [toyScheme, uakeInitiator, uakeSim, toyAE, realHooks, ExceptT.stM_eq, initiator,
    ↓dreduceIte, hd, bind_pure_comp, Functor.map_map, map_pure, bind_map_left,
    MonadAttach.support_bind, ProbComp.support_uniformFin, Nat.reduceAdd, Set.mem_univ,
    Set.iUnion_true] at hr
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hr
  rw [toy_aliceTry] at hx
  simp only [MonadAttach.support_pure] at hx
  exact ⟨x, hx⟩

/-- Bob's step on Alice's message for the base key `x` returns `toyBV x`. -/
private theorem toy_bobTry (x : Fin 3) :
    bobTry (toyOps true) toyPrm toyTK toySession (wireOf toyPrm toyBundle (toyAV x)) =
      .ok (some (toyBV x)) := by
  simp only [ExceptT.stM_eq, bobTry, bobStep, toyOps, wireOf, toyPrm, toyBundle, bundleOf, toyTK,
    toySession, Option.map_none, toyAV, Bool.false_eq_true, ↓reduceIte, storesOf, orError,
    Option.map_some, Option.mapM_none, bobCore, add_zero, Except.pure_apply, Except.bind_ok,
    bind_pure_comp, pure_bind, ExceptT.bind_throw, ExceptT.run_bind, toyBV]
  fin_cases x <;> rfl

/-- On Alice's message, the session completes and sends a confirmation. -/
theorem toy_T_initial (x : Fin 3) :
    toyScheme.T.step (BobState.awaiting toyTK toySession ())
        (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) ()) =
      pure (.acceptAndSend (BobState.done toyTK toySession () (toyBV x) ())
        (UMsg.confirmation ()) true) := by
  simp only [toyScheme, uakeInitiator, uakeSim, toyAE, realHooks, ExceptT.stM_eq, recipient,
    toy_bobTry, bind_pure_comp, map_pure, pure_bind]

/-- On the confirmation, Alice completes. -/
theorem toy_U_confirmation (x : Fin 3) :
    toyScheme.U.step (AliceState.sent toyUK (toyAV x) (.ok (0, ())) ()) (UMsg.confirmation ()) =
      pure (.complete (AliceState.done toyUK (toyAV x) (.ok (0, ())) ())) := rfl

/-- At the accepting toy instance, the challenge session of `honestA` outputs a key with
probability `1`. -/
theorem toy_challenge_completes :
    Pr{let z ← (do
        let (uk, tk) ← toyScheme.setup
        AKE.UAKE.challengeSession (proto := toyScheme) ProbCompRuntime.probComp.toProbCompLift
          (honestA (UMsg.confirmation ())) uk tk)}[z.1.K0.isSome = true] = 1 := by
  have hU : toyScheme.U.init toyUK = pure (.waitForMsg (AliceState.start toyUK)) := rfl
  have hstep : toyScheme.U.step (AliceState.start toyUK) (UMsg.bundle toyBundle) =
      (fun x : Fin 3 => .acceptAndSend (AliceState.sent toyUK (toyAV x) (.ok (0, ())) ())
        (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) ()) false) <$> $[0..2] := by
    have hd : (toyOps true).aliceDraw toyBundle.kyber = (fun x : Fin 3 =>
        ((.ok (x, x) : Ans toyTypes (EC toyTypes)), (.ok (0, ()) : Ans toyTypes (ℕ × Unit)))) <$>
          $[0..2] := rfl
    simp only [toyScheme, uakeInitiator, uakeSim, toyAE, realHooks, initiator, hd,
      bind_pure_comp, Functor.map_map, map_pure, bind_map_left]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun x => ?_
    fin_cases x <;> rfl
  rw [prEvent_eq_one_iff]
  intro z hz
  rw [toy_setup, pure_bind] at hz
  simp only [AKE.UAKE.challengeSession, hU, pure_bind] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨st, env⟩, henv, hz⟩ := hz
  change ((), env) ∈ support ((simulateQ (AKE.UAKE.oracleImpl _ toyScheme toyTK)
    (do
      let (sid, b?) ← liftM ((unifSpec + AKE.UAKE.oracleSpec ToyKey (UMsg toyTypes Unit)).query
        (Sum.inr .openT))
      let r₁ ← liftM ((unifSpec + AKE.UAKE.oracleSpec ToyKey (UMsg toyTypes Unit)).query
        (Sum.inr (.stepChallenge (b?.getD (UMsg.confirmation ())))))
      let r₂ ← liftM ((unifSpec + AKE.UAKE.oracleSpec ToyKey (UMsg toyTypes Unit)).query
        (Sum.inr (.stepT sid (r₁.elim id fun _ => UMsg.confirmation ()))))
      let _ ← liftM ((unifSpec + AKE.UAKE.oracleSpec ToyKey (UMsg toyTypes Unit)).query
        (Sum.inr (.stepChallenge (r₂.elim id fun _ => UMsg.confirmation ()))))
      pure () : OracleComp (unifSpec + AKE.UAKE.oracleSpec ToyKey (UMsg toyTypes Unit)) Unit)).run
    _) at henv
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at henv
  obtain ⟨⟨r0, env1⟩, h1, henv⟩ := henv
  simp only [add_apply_inr, AKE.UAKE.oracleImpl, HasQuery.toQueryImpl_apply,
    HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, QueryImpl.add_apply_inr, AKE.UAKE.opImpl, toy_T_init, liftM_pure,
    AKE.UAKE.Party.InitResult.opening, AKE.UAKE.Party.InitResult.state, pure_bind, map_bind,
    id_map, StateT.run_bind, StateT.run_get, StateT.run_set, List.length_nil, List.nil_append,
    MonadAttach.mem_support] at h1
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) h1
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at henv
  obtain ⟨⟨r1, env2⟩, h2, henv⟩ := henv
  simp only [Option.getD_some, add_apply_inr, AKE.UAKE.oracleImpl, HasQuery.toQueryImpl_apply,
    HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, QueryImpl.add_apply_inr, AKE.UAKE.opImpl, map_bind, id_map,
    StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte, hstep,
    liftM_map, bind_map_left, StateT.run_monadLift, monadLift_self, MonadAttach.support_bind,
    ProbComp.support_uniformFin, Nat.reduceAdd, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
    MonadAttach.mem_support] at h2
  obtain ⟨p, ⟨x, hx⟩, q, hq, h2⟩ := h2
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) hx
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) hq
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) h2
  obtain ⟨⟨r2, env3⟩, h3, henv⟩ := henv
  have hTo : toyScheme.T.output (BobState.done toyTK toySession () (toyBV x) ()) =
      pure (some (some ⟨⟩)) := rfl
  simp only [Sum.elim_inl, id_eq, add_apply_inr, AKE.UAKE.oracleImpl,
    HasQuery.toQueryImpl_apply, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inr, AKE.UAKE.opImpl,
    pure_bind, map_bind, id_map, StateT.run_bind, StateT.run_get, List.length_cons,
    List.length_nil, zero_add, Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero,
    toy_T_initial, liftM_pure, List.set_cons_zero, ↓reduceIte, hTo, StateT.run_set] at h3
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) h3
  obtain ⟨⟨r3, env4⟩, h4, henv⟩ := henv
  simp only [Sum.elim_inl, id_eq, add_apply_inr, AKE.UAKE.oracleImpl,
    HasQuery.toQueryImpl_apply, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.add_apply_inr, AKE.UAKE.opImpl,
    map_bind, id_map, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true,
    ↓reduceIte, StateT.run_monadLift, monadLift_self, bind_pure_comp, bind_map_left,
    MonadAttach.support_bind, MonadAttach.mem_support] at h4
  obtain ⟨a, ha, h4⟩ := Set.mem_iUnion₂.1 h4
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) ha
  simp only [↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
    MonadAttach.mem_support] at h4
  cases LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) h4
  simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq, true_and] at henv
  subst henv
  have hUo : toyScheme.U.output (AliceState.done toyUK (toyAV x) (.ok (0, ())) ()) =
      pure (some (some ⟨⟩)) := rfl
  simp only [hUo, pure_bind, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rfl

/-- At `toyOps false`, every joint unforgeability adversary has advantage `0`: no signature
verifies. -/
theorem nullToy_sig_zero
    (B : SignatureAlg.JointAdversary (sigOf (toyOps false)) (toyOps false).agree) :
    B.advantage = 0 := by
  rw [SignatureAlg.JointAdversary.advantage, prEvent_eq_zero_iff]
  intro b hb
  simp only [SignatureAlg.jointUnforgeableExp, sigOf, mem_support_bind_iff,
    MonadAttach.support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨_, _, ⟨⟨m, σ⟩, signed⟩, _, ok, hok, rfl⟩ := hb
  subst hok
  cases σ <;> simp [toyOps]

/-- At every toy instance, every `GenODH` adversary has advantage `0`: the derived keys and
`keysDist` both return the only keys. -/
theorem toy_odh_zero (v : Bool) (good : ℕ → Prop) (B : GenODHAdversary (toyOps v)) :
    genODHAdvantage (toyOps v) good B = 0 := by
  have hk : keysDist toyTypes = pure ⟨⟨⟩, ⟨⟩, 0, ⟨⟩⟩ := rfl
  have h : ∀ b, godhImpl (toyOps v) good b true = godhImpl (toyOps v) good b false := by
    intro b
    simp [godhImpl, toyOps, hk]
  simp only [genODHAdvantage, GenODHExp, h, sub_self, abs_zero]

/-- Against `nullAE`, every INT-CTXT adversary with a decryption oracle has advantage `0`: no
decryption succeeds. -/
theorem nullToy_ae_zero (B : AEAD.INT_CTXT_D_Adversary nullAE) :
    AEAD.INT_CTXT_D_Advantage nullAE B = 0 := by
  rw [AEAD.INT_CTXT_D_Advantage, AEAD.INT_CTXT_D_Game, ENNReal.toReal_eq_zero_iff]
  left
  rw [prEvent_eq_zero_iff]
  intro b hb
  simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨k, -, ⟨_, msgs, won⟩, hz, rfl⟩ := hb
  have hinv := OracleComp.simulateQ_run_preservesInv
    (AEAD.withUnif (AEAD.ctxtDecImpl nullAE k)) (fun s => s.2 = false) ?_ B.run ([], false) rfl
    _ hz
  · simpa using hinv
  · refine QueryImpl.PreservesInv.add ?_ (QueryImpl.PreservesInv.add ?_ ?_)
    · intro q σ0 h z hz
      have hz' : ∃ y, (y, σ0) = z := by simpa [QueryImpl.liftTarget] using hz
      obtain ⟨y, rfl⟩ := hz'
      exact h
    · intro q σ0 h z hz
      simp_all [AEAD.ctxtDecImpl, nullAE]
    · intro q σ0 h z hz
      simp_all [AEAD.ctxtDecImpl, nullAE]

/-- At `toyOps false` with the cipher `nullAE`, the right-hand side of the Diffie-Hellman bound
`uakeInitiator_secure_dh`, with `εdh = 1/3` and `good = toyGood`, is less than `1/2` for every
adversary and every budget with `β.ch.steps ≤ 1`. By `toy_dhReqs`, the premises of that bound
hold at this instance. At this instance no run accepts: every signature check of Alice fails,
so the challenge session never outputs a key. This shows only that the right-hand side is not
at least `1/2` for every instance and adversary. It says nothing about an instance where Alice
accepts. -/
theorem nullToy_dh_rhs_lt_half (prm : UParams toyTypes) (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator (toyOps false) nullAE prm () hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : β.ch.steps ≤ 1) :
    (sigRed (toyOps false) nullAE prm () hasOPK kind .dh A).advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 3)
      + genODHAdvantage (toyOps false) toyGood
          (odhRed₅ (toyOps false) nullAE prm () hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage nullAE (aeRed₅ (toyOps false) nullAE prm () hasOPK kind .dh A)
      + genODHAdvantage (toyOps false) toyGood
          (odhRed₆ (toyOps false) nullAE prm () hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage nullAE (aeRed₆ (toyOps false) nullAE prm () hasOPK kind .dh A)
      < 1 / 2 := by
  rw [nullToy_sig_zero, toy_odh_zero, toy_odh_zero, nullToy_ae_zero, nullToy_ae_zero]
  have h1 : (β.ch.steps : ℝ) ≤ 1 := by exact_mod_cast hβ
  simp only [ENNReal.toReal_zero, zero_add, add_zero]
  linarith

end

end Protocols.Models.PQXDHGen.UAKE
