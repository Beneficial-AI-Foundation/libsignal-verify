/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Honest
import Protocols.Models.PQXDHGen.UAKE
import Protocols.Realization.FaultRefinement

/-!
# Fixtures for the PQXDH model with fallible primitives

The primitive requirements in `Protocols/Models/PQXDHGen/` are predicates with parameters. The
correctness theorems take these requirements as hypotheses. A set of premises that no
implementation meets would make a theorem vacuous, and a conclusion that every implementation meets
would make it trivial. These fixtures run the model on small implementations, with `Bool` and
`Unit` as carrier types. They show that all the premises of `honest_completion` and `honest_joint`
hold together on one implementation, that the agreement requirement and the Kyber `δ`-correctness
requirement can fail, and that both conclusions can fail.

`toyOps` is an implementation in which every operation returns its only value. On it the honest
run returns both views with the same keys (`toy_progress`). Two changes of one operation break one
requirement each. `badAgreement` makes every Diffie-Hellman agreement an error. Then the honest run
returns nothing, so neither completion nor the joint event holds, and the agreement requirement
fails (`badAgreement_completion`, `badAgreement_joint`, `badAgreement_symm`). `badKem` makes Bob's
decapsulation return another secret than Alice's. Then Kyber `δ`-correctness with `δ = 0` fails,
the honest run still completes, and the two views do not hold the same keys (`badKem_delta`,
`badKem_completes`, `badKem_joint`). These three fixtures separate agreement of the Kyber secrets,
completion of the protocol and the joint event.

`toy_exit_tags` and `toy_returned_state` evaluate Alice's step on the toy operations at the four
points where it can stop, and check the tag `AliceExit` that the step returns. `toy_returned_state`
shows that the relation `ExitRel` of `Protocols/Realization/FaultRefinement.lean` accepts the state
of the draw that the step reached and rejects the state of the draw before it.

`correlatedOps` draws Alice's base key pair and her encapsulation from one bit, so they are equal.
`productOps` draws them independently from the distributions `keyDist` and `encDist`. The eight
requirements of `code_requirements`, Kyber `δ`-correctness and the derivation specification hold
for `correlatedOps` (`correlated_requirements`), and `toyInputs` are honest for it
(`correlated_honest`), but its draw is not the product of any two distributions
(`correlated_ne_product`).
So the requirements do not imply `AliceDrawSplits`, and it must be assumed where it is needed.
`productOps` meets it (`product_splits`). `toy_uake_steps` runs the two parties of `uakeInitiator`
on the toy operations, Alice on Bob's bundle and Bob on the message that she sent.

The last fixtures are about `Refines` for the code that may fault. A returned value that
differs from the model's is not a refinement (`wrong_return`). A panic is related to every value
of the model (`panic_refines`). Non-termination has no successful output, while the model's event
has probability `1`, and the fault has probability `1` (`divergence_gap`); it also satisfies the
premise of `refines_event`, so the fault term of that statement is necessary
(`divergence_requires_fault_term`). The graph relation of `refines_draw` accepts the model's map
and rejects another one on a point mass (`draw_checks_graph`); a fair coin does not refine the
point mass at `true` along equality (`coin_not_const`), and the conclusion of `refines_draw` holds
for the map that repeats the coin (`coin_refines_pair`). The two premises of `refines_bind` hold
together, and a wrong continuation of the model fails (`bind_checks_continuation`). None of the
fixtures uses a theorem whose proof is deferred.
-/

open OracleSpec OracleComp AKE AKE.UAKE ENNReal
open OracleComp.ProgramLogic.Relational
open Protocols.Realization

namespace Protocols.Models.PQXDHGen.Fixtures

noncomputable section

/-- The carrier types of the toy model: `Pub`, `Priv`, `Bytes`, `CT`, `Key` and `Err` are `Bool`,
and every other carrier is `Unit`. -/
abbrev toyTypes : Types where
  Pub := Bool
  Priv := Bool
  PK := Unit
  SK := Unit
  Bytes := Bool
  CT := Bool
  Sig := Unit
  Key := Bool
  Err := Bool
  Addr := Unit
  Id := Unit
  Ver := Unit
  Record := Unit
  Tail := Unit

/-- The toy operations. Every draw returns its only value, an agreement returns `false`, the
decapsulation returns the ciphertext, and the derivation returns the Kyber secret as all three
keys, with chain index `0`. The checks pass, and every error is `false`. -/
def toyOps : Ops toyTypes where
  ecKeys := pure (false, false)
  pqKeys := pure ((), ())
  agree _ _ := .ok false
  canonical _ := true
  encodeEC _ := false
  encodePQ _ := false
  sign _ _ := pure (.ok ())
  verify _ _ _ := true
  aliceDraw _ := pure (.ok (false, false), .ok (false, false))
  decaps _ ct := .ok ct
  derive _ _ _ _ s := .ok ⟨s, s, 0, s⟩
  account _ _ _ _ := .ok false
  reuse _ r := (.ok false, r)
  fresh := ()
  preKyber _ := false
  untrusted _ := false
  badSignature := false
  badBase := false
  oldVersion := false
  missingKyberId := false
  missingCiphertext := false
  unknownSigned := false
  unknownKyber := false
  unknownOne := false

/-- The inputs of the honest run on the toy operations: every key pair is `(false, false)`, there
is no one-time prekey, and every other field is `()`. -/
def toyInputs : Inputs toyTypes :=
  ⟨(false, false), (false, false), (false, false), none, (), (), (), (), (), (), ()⟩

/-- The toy operations with an agreement that always returns the error `false`. -/
def badAgreement : Ops toyTypes := { toyOps with agree := fun _ _ => .error false }

/-- The toy operations with a decapsulation that returns `true` whatever the ciphertext. -/
def badKem : Ops toyTypes := { toyOps with decaps := fun _ _ => .ok true }

/-- Bob's honest stores on the toy inputs, for any operations whose errors for an unknown ID are
`false`: the stores answer with the key pairs under the only ID, and with the error `false` for a
one-time prekey. -/
theorem stores_toy (o : Ops toyTypes) (h1 : o.unknownSigned = false) (h2 : o.unknownKyber = false)
    (h3 : o.unknownOne = false) (pq : PQ toyTypes) :
    honestStores o toyInputs pq =
      ⟨.ok (false, false), fun _ => .ok (false, false), fun _ => .ok pq,
        fun _ => .error false⟩ := by
  unfold honestStores
  simp only [toyInputs, orError, h1, h2, h3, Stores.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp

/-- The honest run on the toy operations returns the two views, with all keys `false`. -/
theorem honestRun_toy :
    honestRun toyOps toyInputs = pure (some
      (⟨⟨(false, false), (false, false), false, false, none, false, (), false⟩,
        ⟨false, false, 0, false⟩, false⟩,
       ⟨⟨(false, false), (false, false), none, ((), ()), false, false, false, false⟩,
        ⟨false, false, 0, false⟩⟩)) := by
  unfold honestRun
  simp only [toyOps, pure_bind]
  rw [stores_toy _ rfl rfl rfl]
  rfl

/-- The honest run on the toy operations with a decapsulation that returns `true` returns the two
views, and Bob's keys are all `true` where Alice's are all `false`. -/
theorem honestRun_badKem :
    honestRun badKem toyInputs = pure (some
      (⟨⟨(false, false), (false, false), false, false, none, false, (), false⟩,
        ⟨false, false, 0, false⟩, false⟩,
       ⟨⟨(false, false), (false, false), none, ((), ()), false, false, false, false⟩,
        ⟨true, true, 0, true⟩⟩)) := by
  unfold honestRun
  simp only [badKem, toyOps, pure_bind]
  rw [stores_toy _ rfl rfl rfl]
  rfl

/-- The honest run on the toy operations with an agreement that returns an error returns
nothing. -/
theorem honestRun_badAgreement : honestRun badAgreement toyInputs = pure none := by
  unfold honestRun
  simp only [badAgreement, toyOps, pure_bind]
  rfl

/-- On the toy operations the honest run returns both views, with the same keys and chain index
`0`, with probability `1`. -/
theorem toy_progress : Pr{let x ← honestRun toyOps toyInputs}[joint x] = 1 := by
  rw [honestRun_toy, prEvent_eq_one_iff]
  intro x hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨rfl, rfl⟩

/-- With an agreement that returns an error, the honest run returns nothing: completion has
probability `0`. -/
theorem badAgreement_completion :
    Pr{let x ← honestRun badAgreement toyInputs}[x.isSome = true] = 0 := by
  rw [honestRun_badAgreement, prEvent_eq_zero_iff]
  intro x hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  simp

/-- With an agreement that returns an error, the joint event has probability `0`. -/
theorem badAgreement_joint :
    Pr{let x ← honestRun badAgreement toyInputs}[joint x] = 0 := by
  rw [honestRun_badAgreement, prEvent_eq_zero_iff]
  intro x hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact fun h => h

/-- An agreement that returns an error does not satisfy the agreement requirement, even when every
key pair is valid and every value is good. -/
theorem badAgreement_symm : ¬ AgreeSymm badAgreement (fun _ => True) (fun _ => True) := by
  intro h
  obtain ⟨d, -, h1, -⟩ := h (false, false) (false, false) trivial trivial
  simp [badAgreement] at h1

/-- With a decapsulation that returns the wrong secret, Kyber `δ`-correctness with `δ = 0` fails. -/
theorem badKem_delta : ¬ KemDeltaCorrect badKem 0 := by
  intro h
  have h0 : Pr{let b ← kemOK badKem}[b = true] = 0 := by
    rw [prEvent_eq_zero_iff]
    intro b hb
    have hb' : b = false := by simpa [kemOK, badKem, toyOps] using hb
    simp [hb']
  rw [KemDeltaCorrect, h0] at h
  simp at h

/-- With a decapsulation that returns the wrong secret, the honest run still returns both views:
completion has probability `1`. -/
theorem badKem_completes :
    Pr{let x ← honestRun badKem toyInputs}[x.isSome = true] = 1 := by
  rw [honestRun_badKem, prEvent_eq_one_iff]
  intro x hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  rfl

/-- With a decapsulation that returns the wrong secret, the two views do not hold the same keys:
the joint event has probability `0`. -/
theorem badKem_joint : Pr{let x ← honestRun badKem toyInputs}[joint x] = 0 := by
  rw [honestRun_badKem, prEvent_eq_zero_iff]
  intro x hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  rintro ⟨h, -⟩
  simp at h

/-- Alice's step on the toy operations stops at the point that the tag records. A store error
before the draws gives `start`, a failed generation or identity answer gives `generated`, and a
failed encapsulation gives `encapsulated`. -/
theorem toy_exit_tags :
    let step := fun (ik : Ans toyTypes (EC toyTypes))
        (stored : Ans toyTypes (Option toyTypes.Record)) (key : Ans toyTypes (EC toyTypes))
        (enc : Ans toyTypes (toyTypes.Bytes × toyTypes.CT)) =>
      aliceStep toyOps () () (.ok true) ik stored
        (⟨false, false, (), (), (), (), (), none, none⟩ : Bundle toyTypes) key enc
    step (.ok (false, false)) (.error true) (.ok (false, false)) (.ok (false, false)) =
        (.error true, .start) ∧
      step (.error true) (.ok none) (.ok (false, false)) (.error false) =
        (.error true, .generated) ∧
      step (.ok (false, false)) (.ok none) (.error true) (.error false) =
        (.error true, .generated) ∧
      step (.ok (false, false)) (.ok none) (.ok (false, false)) (.error true) =
        (.error true, .encapsulated) := by
  intro step
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- The relation of the refinement statement on Alice's step accepts the code's state that
matches the tag of the model's step, and rejects the state of the earlier draw. Here the
model's result is the second equation of `toy_exit_tags`, whose tag is `generated`. -/
theorem toy_returned_state :
    let w := aliceStep toyOps () () (.ok true) (.error true) (.ok none)
      (⟨false, false, (), (), (), (), (), none, none⟩ : Bundle toyTypes) (.ok (false, false))
      (.error false)
    let st : AliceExit → Nat := fun
      | .start => 0
      | .generated => 1
      | .encapsulated => 2
    ¬ ExitRel id st (.error true, 0) w ∧ ExitRel id st (.error true, 1) w := by
  intro w st
  refine ⟨?_, ?_⟩
  · rintro ⟨-, h⟩
    exact absurd h (by decide)
  · exact ⟨rfl, rfl⟩

/-- A fair coin. -/
def bit : ProbComp Bool := $ᵗ Bool

/-- The distribution of a curve25519 key pair that repeats a fair bit. -/
def keyDist : ProbComp (EC toyTypes) := (fun b => (b, b)) <$> bit

/-- The distribution of an encapsulation that repeats a fair bit. -/
def encDist : Unit → ProbComp (Bool × Bool) := fun _ => (fun b => (b, b)) <$> bit

/-- The toy operations with a draw that returns one bit as the base key pair and as both parts of
the encapsulation. -/
def correlatedOps : Ops toyTypes :=
  { toyOps with aliceDraw := fun _ => do
      let b ← bit
      pure (.ok (b, b), .ok (b, b)) }

/-- The toy operations with a draw of the base key pair and the encapsulation from independent
distributions. -/
def productOps : Ops toyTypes :=
  { toyOps with aliceDraw := fun pk => do
      let k ← keyDist
      let sc ← encDist pk
      pure (.ok k, .ok sc) }

/-- The operations `correlatedOps` meet the eight requirements of `code_requirements` with every
predicate constantly true, Kyber `δ`-correctness with `δ = 0` and the derivation specification. -/
theorem correlated_requirements :
    PqKeysShape correlatedOps (fun _ => True) ∧
    AliceDrawValid correlatedOps (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) ∧
    SignValid correlatedOps (fun _ => True) ∧
    AgreeSymm correlatedOps (fun _ => True) (fun _ => True) ∧
    PubCanonical correlatedOps (fun _ => True) ∧
    DecapsReturns correlatedOps (fun _ => True) (fun _ => True) (fun _ => True) ∧
    DeriveReturns correlatedOps (fun _ => True) ∧
    FreshNoReuse correlatedOps ∧
    KemDeltaCorrect correlatedOps 0 ∧
    DeriveSpec correlatedOps (κ := Bool) id (fun _ _ _ _ s => (s, s, s)) := by
  refine ⟨fun _ _ => trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ z hz
    simp only [correlatedOps, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨b, -, rfl⟩ := hz
    exact ⟨(b, b), (b, b).1, (b, b).1, rfl, trivial, trivial, trivial⟩
  · intro k _ m z hz
    simp only [correlatedOps, toyOps, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨(), rfl, rfl⟩
  · intro x y _ _
    exact ⟨false, trivial, rfl, rfl⟩
  · intro k _
    rfl
  · intro k ct _ _
    exact ⟨ct, rfl, trivial⟩
  · intro d₁ d₂ d₃ d₄ ss _ _ _ _ _
    exact ⟨⟨ss, ss, 0, ss⟩, rfl, rfl⟩
  · intro m
    rfl
  · have h : Pr{let b ← kemOK correlatedOps}[b = true] = 1 := by
      rw [prEvent_eq_one_iff]
      intro b hb
      simpa [kemOK, correlatedOps, toyOps, bit] using hb
    rw [KemDeltaCorrect, h]
    simp
  · intro d₁ d₂ d₃ d₄ ss
    rfl

/-- The inputs `toyInputs` are honest for `correlatedOps`, with every key pair valid. -/
theorem correlated_honest : Honest correlatedOps (fun _ => True) toyInputs :=
  ⟨trivial, trivial, trivial, fun _ h => absurd h (by simp [toyInputs]), rfl,
    ⟨false, rfl⟩, ⟨false, rfl⟩⟩

/-- No pair of distributions, one for the base key pair and one for the encapsulation, has the draw
of `correlatedOps` as its product. -/
theorem correlated_ne_product :
    ∀ (kl : ProbComp (EC toyTypes)) (el : Unit → ProbComp (Bool × Bool)),
      ¬ AliceDrawSplits correlatedOps kl el := by
  intro kl el h
  have hk : ((), ()) ∈ support correlatedOps.pqKeys := by
    simp [correlatedOps, toyOps, Set.mem_singleton_iff]
  have hs := support_eq_of_evalDistEq (h _ hk)
  have hT : ((Except.ok (true, true), Except.ok (true, true)) :
      Except Bool (Bool × Bool) × Except Bool (Bool × Bool)) ∈
      support (correlatedOps.aliceDraw ((), ()).1) := by
    simp [correlatedOps, bit]
  have hF : ((Except.ok (false, false), Except.ok (false, false)) :
      Except Bool (Bool × Bool) × Except Bool (Bool × Bool)) ∈
      support (correlatedOps.aliceDraw ((), ()).1) := by
    simp [correlatedOps, bit]
  rw [hs] at hT hF
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Prod.mk.injEq, Except.ok.injEq] at hT hF
  obtain ⟨ek₁, hek₁, sc₁, hsc₁, h1, h2⟩ := hT
  obtain ⟨ek₂, hek₂, sc₂, hsc₂, h3, h4⟩ := hF
  subst h1 h4
  have hM : ((Except.ok (true, true), Except.ok (false, false)) :
      Except Bool (Bool × Bool) × Except Bool (Bool × Bool)) ∈
      support (correlatedOps.aliceDraw ((), ()).1) := by
    rw [hs]
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      Prod.mk.injEq, Except.ok.injEq]
    exact ⟨(true, true), hek₁, (false, false), hsc₂, rfl, rfl⟩
  simp [correlatedOps, bit] at hM

/-- The product draw of `productOps` is the product of `keyDist` and `encDist`. -/
theorem product_splits : AliceDrawSplits productOps keyDist encDist := by
  intro k _
  exact EvalDistEq.refl _

/-- Both parties of `uakeInitiator` on the toy operations take their steps: Alice accepts Bob's
bundle and sends her message, and Bob accepts that message and answers with a confirmation. -/
theorem toy_uake_steps :
    let ae : AEAD.Scheme ProbComp Unit toyTypes.Key (toyTypes.Pub × toyTypes.Pub × toyTypes.PK)
        Unit :=
      { encrypt := fun _ _ m => pure m
        decrypt := fun _ _ c => some c }
    let u := uakeInitiator toyOps ae (fun _ => ()) (fun _ => ()) () false
      KyberPrekeyKind.lastResort
    let bu : Protocols.Models.PQXDH.PreKeyBundle toyTypes.Pub toyTypes.PK toyTypes.Sig Unit Unit :=
      ⟨false, (false, ()), (), ((), ()), (), none⟩
    let p : LiveBob toyTypes := ⟨(false, false), (false, false), none, ((), ())⟩
    ∃ sa im sb reply,
      u.U.step (AState.start (false, false) false ()) (Protocols.Models.PQXDH.Message.bundle bu) =
        pure (Party.StepResult.acceptAndSend sa (Protocols.Models.PQXDH.Message.initial im)
          false) ∧
      u.T.step (BState.awaiting p) (Protocols.Models.PQXDH.Message.initial im) =
        pure (Party.StepResult.acceptAndSend sb
          (Protocols.Models.PQXDH.Message.confirmation reply) true) := by
  exact ⟨_, _, _, _, rfl, rfl⟩

/-- A returned value that differs from the model's value is not a refinement. -/
theorem wrong_return :
    ¬ Refines (pure false : RustOracleComp unifSpec Bool) Eq (pure true : ProbComp Bool) := by
  intro h
  unfold Refines at h
  rw [ExceptT.run_pure] at h
  have h' := (couplingPost_pure_pure_iff _ _ _).1 (relTriple_iff_relWP.1 h)
  simp at h'

/-- A panic is related to every value of the model: the relation puts no condition on the model
where the code faults. -/
theorem panic_refines (e : Aeneas.Std.Error) :
    Refines (throw (.panic e) : RustOracleComp unifSpec Bool) Eq (pure true : ProbComp Bool) := by
  unfold Refines
  rw [ExceptT.run_throw]
  exact relTriple_pure_pure trivial

/-- A computation that does not terminate has no successful output, and the model's event has
probability `1`. The fault has probability `1`, so the lower bound of the model does not transfer
to the code without the fault term. -/
theorem divergence_gap :
    let x : RustOracleComp unifSpec Bool := RustOracleComp.div
    rustRuntime.evalDist x {true} = 0 ∧
      Pr{let b ← (pure true : ProbComp Bool)}[b = true] = 1 ∧ rustRuntime.prFail x = 1 := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have h := probOutput_rustRuntime_liftResult_div (α := Bool) true
    rwa [liftResult_div] at h
  · simp
  · rw [probFailure_rustRuntime]
    simp [x, RustOracleComp.div, Except.toBool]

/-- A value that the code can return is related, by the relation of the refinement, to a value
that the model can return. -/
private theorem refines_support {α β : Type} {x : RustOracleComp unifSpec α} {R : α → β → Prop}
    {y : ProbComp β} (h : Refines x R y) {a : α} (ha : Except.ok a ∈ support x.run) :
    ∃ b ∈ support y, R a b := by
  have hle := prEvent_le_of_relTriple h (p := fun v => v = .ok a) (q := fun b => R a b)
    (by rintro v b hvb rfl; exact hvb)
  have hpos : 0 < Pr{let v ← x.run}[v = .ok a] := (prEvent_pos_iff _ _).2 ⟨_, ha, rfl⟩
  exact (prEvent_pos_iff _ _).1 (lt_of_lt_of_le hpos hle)

/-- The relation of `refines_draw`, the graph of a map, accepts the map that the model applies and
rejects another map, on the same draw. The draw here returns one value, `false`, with probability
`1`: the model that negates it is related to it, and the model that returns it unchanged is not.
This does not test a draw with more than one value. -/
theorem draw_checks_graph :
    let x : ProbComp Bool := pure false
    let graph := fun (a b : Bool) => b = !a
    Refines (liftM x) graph (Bool.not <$> x) ∧
      ¬ Refines (liftM x) graph (id <$> x) := by
  intro x graph
  have hrun : (liftM x : RustOracleComp unifSpec Bool).run = pure (.ok false) := by
    simp [x]
  refine ⟨?_, ?_⟩
  · unfold Refines
    rw [hrun]
    simp only [x, map_pure]
    exact relTriple_pure_pure rfl
  · intro h
    unfold Refines at h
    rw [hrun] at h
    simp only [x, map_pure, id] at h
    have h' := (couplingPost_pure_pure_iff _ _ _).1 (relTriple_iff_relWP.1 h)
    simp [graph] at h'

/-- A fair coin, lifted into the code, does not refine the model that always returns `true` along
equality: the code returns `false` with probability `1/2`, and the model never does. So
`Refines` along equality fails for this pair; the fixture shows nothing about other pairs. -/
theorem coin_not_const :
    ¬ Refines (liftM bit : RustOracleComp unifSpec Bool) (fun a b => b = a)
      (pure true : ProbComp Bool) := by
  intro h
  have hf : Except.ok false ∈ support (liftM bit : RustOracleComp unifSpec Bool).run := by
    simp [bit]
  obtain ⟨b, hb, hfb⟩ := refines_support h hf
  obtain rfl : b = true := by simpa using hb
  simp at hfb

/-- The conclusion of `refines_draw` for a fair coin and the map that repeats it, proved directly
from the coupling of the coin with itself. This is one instance of that statement, not the
statement for every draw and every map. -/
theorem coin_refines_pair :
    Refines (liftM bit : RustOracleComp unifSpec Bool) (fun a b => b = (a, a))
      ((fun b => (b, b)) <$> bit) := by
  unfold Refines
  simp only [ExceptT.run_liftM]
  exact relTriple_map (relTriple_refl_of_mem_support bit fun _ _ => rfl)

/-- The two premises of `refines_bind` hold together on one computation and one continuation of
the code, both along equality: the computation returns `false`, and the continuation negates its
input. The bind of the code then refines the bind of the model, and it does not refine a model
whose continuation returns its input unchanged. The computations here return one value each and
do not fault. -/
theorem bind_checks_continuation :
    let x : RustOracleComp unifSpec Bool := pure false
    let y : ProbComp Bool := pure false
    let k := fun b : Bool => (pure (!b) : RustOracleComp unifSpec Bool)
    let l := fun b : Bool => (pure (!b) : ProbComp Bool)
    Refines x Eq y ∧
      (∀ a b : Bool, a = b → Refines (k a) Eq (l b)) ∧
      Refines (x >>= k) Eq (y >>= l) ∧
      ¬ Refines (x >>= k) Eq (y >>= fun b => pure b) := by
  intro x y k l
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Refines
    rw [ExceptT.run_pure]
    exact relTriple_pure_pure rfl
  · rintro a b rfl
    unfold Refines
    rw [ExceptT.run_pure]
    exact relTriple_pure_pure rfl
  · unfold Refines
    simp only [x, y, k, l, pure_bind, ExceptT.run_pure]
    exact relTriple_pure_pure rfl
  · intro h
    unfold Refines at h
    simp only [x, y, k, pure_bind, ExceptT.run_pure] at h
    have h' := (couplingPost_pure_pure_iff _ _ _).1 (relTriple_iff_relWP.1 h)
    simp at h'

/-- The premise of `refines_event` holds for a computation that does not terminate and the model
that returns `true`: the fault is related to every value. The lower bound of the model does not
transfer to the code without the fault term: the model's event has probability `1` and the code's
has probability `0`. So the fault term of the second inequality of `refines_event` is needed, on a
computation that satisfies its premise. -/
theorem divergence_requires_fault_term :
    let x : RustOracleComp unifSpec Bool := RustOracleComp.div
    letI : MeasurableSpace Bool := ⊤
    Refines x Eq (pure true : ProbComp Bool) ∧
      ¬ (Pr{let b ← (pure true : ProbComp Bool)}[b = true] ≤ Pr{let b ← x}[b = true]) := by
  intro x
  refine ⟨?_, ?_⟩
  · unfold Refines
    simp only [x, RustOracleComp.div, ExceptT.run_throw]
    exact relTriple_pure_pure trivial
  · intro h
    rw [← rustRuntime_evalDist_true, divergence_gap.1] at h
    simp at h

end

end Protocols.Models.PQXDHGen.Fixtures

/-! ## Dependencies of the fixtures

No fixture depends on a stub or on a theorem whose proof is deferred. The closures are the
standard logical constants only. -/

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.stores_toy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.stores_toy

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.honestRun_toy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.honestRun_toy

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.honestRun_badKem' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.honestRun_badKem

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.honestRun_badAgreement' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.honestRun_badAgreement

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.toy_progress' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.toy_progress

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.badAgreement_completion' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.badAgreement_completion

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.badAgreement_joint' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.badAgreement_joint

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.badAgreement_symm' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.badAgreement_symm

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.badKem_delta' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.badKem_delta

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.badKem_completes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.badKem_completes

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.badKem_joint' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.badKem_joint

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.toy_exit_tags' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.toy_exit_tags

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.toy_returned_state' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.toy_returned_state

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.correlated_requirements' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.correlated_requirements

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.correlated_honest' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.correlated_honest

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.correlated_ne_product' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.correlated_ne_product

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.product_splits' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.product_splits

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.toy_uake_steps' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.toy_uake_steps

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.wrong_return' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.wrong_return

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.panic_refines' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.panic_refines

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.divergence_gap' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.divergence_gap

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.draw_checks_graph' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.draw_checks_graph

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.coin_not_const' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.coin_not_const

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.coin_refines_pair' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.coin_refines_pair

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.bind_checks_continuation' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.bind_checks_continuation

/--
info: 'Protocols.Models.PQXDHGen.Fixtures.divergence_requires_fault_term' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Fixtures.divergence_requires_fault_term
