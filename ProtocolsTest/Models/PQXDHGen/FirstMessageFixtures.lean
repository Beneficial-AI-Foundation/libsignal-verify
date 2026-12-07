/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness.FirstMessage
import ProtocolsTest.Models.PQXDHGen.Fixtures

/-!
# Fixtures for the first message of the PQXDH model with fallible primitives

The delivery theorem `pqxdh_correct` of `Protocols/Models/PQXDHGen/Correctness.lean` takes the
correctness of an AEAD scheme and the primitive requirements of the model as hypotheses. These
fixtures run the first message on the toy operations of
`ProtocolsTest/Models/PQXDHGen/Fixtures.lean`. They show that the correctness of the scheme is
needed, that the delivery event can hold and can fail, and that the sender's run does not depend on
Bob's step.

`toyMessageAE read` is a scheme on `Bool` plaintexts. Its encryption returns the plaintext as the
ciphertext, and its decryption applies `read` to the ciphertext. With `read = some` the scheme is
perfectly correct (`toyMessage_correct`), and on the toy operations the first message is delivered
with probability `1` (`toyMessage_success`). With a `read` that always returns `none`, the scheme
is not perfectly correct, and the delivery event has probability `0` (`abortMessage_fails`). With a
`read` that always returns `some false`, the scheme is not perfectly correct, and the delivery of
`true` has probability `0` (`wrongMessage_fails`).

`keyedAE` is a scheme whose ciphertext records the key, the associated data and the plaintext.
Its decryption returns the plaintext if the recorded key and associated data are the ones that it
is given, and `none` otherwise. `badKem` of `Fixtures.lean` makes Bob's decapsulation return
another secret than Alice's, so the two views hold different keys. With `keyedAE`, every result of
the run is then an outcome in which Bob's decryption returned `none` (`badKem_ownKey`). This
fixture tests the result of the decryption itself. The delivery event would already be false on
this run because the keys differ, even if the decryption returned a message under a wrong key.
`firstMessage_ownAD` tests the last step alone, on two concrete views that hold the same keys and
whose first components of associated data differ. Bob's decryption returns `none`.

`failKem` makes Bob's decapsulation return an error. On it the honest run returns nothing, while
the sender's run still returns a view and a ciphertext with probability `1`
(`firstMessageSent_failKem`). So the sender's run does not depend on how far Bob's step goes.
With `badAgreement` of `Fixtures.lean`, Alice's step fails, and the sender's run returns a view
with probability `0` (`firstMessageSent_badAgreement`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.Fixtures

noncomputable section

/-- A scheme on `Bool` plaintexts, keys and ciphertexts whose encryption returns the plaintext as
the ciphertext and whose decryption applies `read` to the ciphertext. The associated data is
ignored. -/
def toyMessageAE (read : Bool → Option Bool) :
    AEAD.Scheme ProbComp Bool Bool (Bool × Bool × Unit) Bool where
  encrypt _ _ m := pure m
  decrypt _ _ c := read c

/-- A scheme whose ciphertext is the triple of the key, the associated data and the plaintext.
Decryption returns the plaintext if the key and the associated data of the ciphertext are the ones
given, and `none` otherwise. -/
def keyedAE : AEAD.Scheme ProbComp Bool Bool (Bool × Bool × Unit)
    (Bool × (Bool × Bool × Unit) × Bool) where
  encrypt k ad m := pure (k, ad, m)
  decrypt k ad c := if c.1 = k ∧ c.2.1 = ad then some c.2.2 else none

/-- The toy operations with a decapsulation that always returns the error `false`. -/
def failKem : Ops toyTypes := { toyOps with decaps := fun _ _ => .error false }

/-- The scheme `toyMessageAE some` is perfectly correct. -/
theorem toyMessage_correct :
    AEAD.PerfectlyCorrect (toyMessageAE some) := by
  rw [AEAD.perfectlyCorrect_iff]
  intro k ad m c hc
  rw [toyMessageAE, support_pure, Set.mem_singleton_iff] at hc
  subst hc
  rfl

/-- On the toy operations and the scheme `toyMessageAE some`, the first message is delivered with
probability `1`. -/
theorem toyMessage_success (m : Bool) :
    Pr{let x ← honestFirstMessageRun toyOps (toyMessageAE some) Keys.chain toyInputs m}[
      firstMessageDelivered m x] = 1 := by
  rw [honestFirstMessageRun, honestRun_toy, prEvent_eq_one_iff]
  intro x hx
  simp only [pure_bind, firstMessage, toyMessageAE, bind_pure_comp, support_map, support_pure,
    Set.mem_singleton_iff, Set.image_singleton] at hx
  subst hx
  exact ⟨rfl, rfl, rfl⟩

/-- A scheme whose decryption always returns `none` is not perfectly correct, and the delivery of
`true` has probability `0`. -/
theorem abortMessage_fails :
    ¬ AEAD.PerfectlyCorrect (toyMessageAE (fun _ => none)) ∧
    Pr{let x ← honestFirstMessageRun toyOps (toyMessageAE (fun _ => none)) Keys.chain
        toyInputs true}[firstMessageDelivered true x] = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [AEAD.perfectlyCorrect_iff] at h
    have h1 := h false (false, false, ()) true true (by simp [toyMessageAE])
    simp [toyMessageAE] at h1
  · rw [honestFirstMessageRun, honestRun_toy, prEvent_eq_zero_iff]
    intro x hx
    simp only [pure_bind, firstMessage, toyMessageAE, bind_pure_comp, support_map, support_pure,
      Set.mem_singleton_iff, Set.image_singleton] at hx
    subst hx
    exact fun h => h

/-- A scheme whose decryption always returns `some false` is not perfectly correct, and the
delivery of `true` has probability `0`. -/
theorem wrongMessage_fails :
    ¬ AEAD.PerfectlyCorrect (toyMessageAE (fun _ => some false)) ∧
    Pr{let x ← honestFirstMessageRun toyOps (toyMessageAE (fun _ => some false)) Keys.chain
        toyInputs true}[firstMessageDelivered true x] = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [AEAD.perfectlyCorrect_iff] at h
    have h1 := h false (false, false, ()) true true (by simp [toyMessageAE])
    simp [toyMessageAE] at h1
  · rw [honestFirstMessageRun, honestRun_toy, prEvent_eq_zero_iff]
    intro x hx
    simp only [pure_bind, firstMessage, toyMessageAE, bind_pure_comp, support_map, support_pure,
      Set.mem_singleton_iff, Set.image_singleton] at hx
    subst hx
    exact fun h => absurd h.1 (by simp)

/-- On `badKem` and the scheme `keyedAE`, every result of the run is a pair of Alice's view and
`none`: Bob's decryption with his own key returns no message. -/
theorem badKem_ownKey (m : Bool) :
    ∀ x ∈ support (honestFirstMessageRun badKem keyedAE Keys.chain toyInputs m),
      ∃ a, x = some (a, none) := by
  intro x hx
  rw [honestFirstMessageRun, honestRun_badKem] at hx
  simp only [pure_bind, firstMessage, keyedAE, bind_pure_comp, support_map, support_pure,
    Set.mem_singleton_iff, Set.image_singleton] at hx
  simp only [Bool.false_eq_true, false_and, ite_false, Option.map_none] at hx
  exact ⟨_, hx⟩

/-- On two views that hold the same keys and whose first components of associated data differ, the
scheme `keyedAE` returns Alice's view and no message from Bob. -/
theorem firstMessage_ownAD (m : Bool) :
    let a : AView toyTypes :=
      ⟨⟨(false, false), (false, false), false, false, none, false, (), false⟩,
        ⟨false, false, 0, false⟩, false⟩
    let b : BView toyTypes :=
      ⟨⟨(false, false), (false, false), none, ((), ()), true, false, false, false⟩,
        ⟨false, false, 0, false⟩⟩
    a.keys = b.keys ∧ aliceAD a ≠ bobAD b ∧
      firstMessage keyedAE Keys.chain m a b = pure (a, none) := by
  intro a b
  refine ⟨rfl, ?_, ?_⟩
  · exact Classical.byContradiction fun h => h (by simp [aliceAD, bobAD, a, b])
  · simp [firstMessage, keyedAE, aliceAD, bobAD, a, b]

/-- With a decapsulation that returns an error, the sender's run returns a view and a ciphertext
with probability `1`, while the honest run returns `none`. -/
theorem firstMessageSent_failKem (m : Bool) :
    Pr{let x ← honestFirstMessageSendRun failKem keyedAE Keys.chain toyInputs m}[
      x.isSome = true] = 1 ∧ honestRun failKem toyInputs = pure none := by
  refine ⟨?_, ?_⟩
  · have hrun : ∃ y, honestFirstMessageSendRun failKem keyedAE Keys.chain toyInputs m =
        pure (some y) := by
      unfold honestFirstMessageSendRun aliceStepDraw
      simp only [failKem, toyOps, keyedAE, pure_bind]
      exact ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := hrun
    rw [hy, prEvent_eq_one_iff]
    intro x hx
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    rfl
  · unfold honestRun
    simp only [failKem, toyOps, pure_bind]
    rw [stores_toy _ rfl rfl rfl]
    rfl

/-- With an agreement that always returns an error, the sender's run returns a view and a
ciphertext with probability `0`. -/
theorem firstMessageSent_badAgreement (m : Bool) :
    Pr{let x ← honestFirstMessageSendRun badAgreement keyedAE Keys.chain toyInputs m}[
      x.isSome = true] = 0 := by
  have hrun : honestFirstMessageSendRun badAgreement keyedAE Keys.chain toyInputs m =
      pure none := by
    unfold honestFirstMessageSendRun aliceStepDraw
    simp only [badAgreement, toyOps, pure_bind]
    rfl
  rw [hrun, prEvent_eq_zero_iff]
  intro x hx
  rw [support_pure, Set.mem_singleton_iff] at hx
  subst hx
  simp

end

end Protocols.Models.PQXDHGen.Fixtures

/-! ## Dependencies of the fixtures

The closures of the eight fixtures are the standard logical constants only. -/

open Protocols.AxiomSets

guard_axioms Protocols.Models.PQXDHGen.Fixtures.toyMessage_correct = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.toyMessage_success = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.abortMessage_fails = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.wrongMessage_fails = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.badKem_ownKey = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.firstMessage_ownAD = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.firstMessageSent_failKem = standardAxioms
guard_axioms Protocols.Models.PQXDHGen.Fixtures.firstMessageSent_badAgreement = standardAxioms
