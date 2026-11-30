/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerModel
import Protocols.Realization.FaultRefinement

/-!
# The callers' steps refine the PQXDH model with fallible primitives

`Protocols/PQXDH/CallerSteps.lean` runs the synchronous steps of the two callers on the extracted
code, with the answers of the stores as data. `Protocols/PQXDH/CallerModel.lean` reads the extracted
code as an instance `codeOps P` of the model of `Protocols/Models/PQXDHGen/`. This file states that
the steps of the code refine the steps of the model, and draws the consequences for the honest run.

`aliceStep_refines` and `bobStep_refines` are statements for every input: no premise says that a
key pair, a message or an answer of a store is honest. In `aliceStep_refines`, the model's step
takes the results of Alice's two draws, which are the code's own draws `codeAliceDraw P pk R` on
her generator state `R`. Whenever the code's step returns a value, the model's step returns the
related value: the error or view mapped by `aliceRep`, and the code's generator state is
`stateAt P pk R` applied to the model's exit tag. A returned view also has Alice's base key pair
twice, in `ekA` and in the
parameter record, and the generator states `r₁` and `r'` of the view are the states that Alice's
draws returned. `aliceStep_refines_dist` is the statement on the distribution: with the generator
state drawn from `P.coins`, the code's step refines the model's step that draws with
`Ops.aliceDraw`. `bobStep_refines` relates the outcome of Bob's step, with its record, to the
model's step on the representation of his stores and his message.

`callerRun_refines` says that the honest run of the code refines the honest run of the model on the
representation of its inputs. `callerRun_noFault` says that under the contracts of the extracted
code and honest inputs, the run neither panics nor fails to terminate. The two statements over the
honest draws, `callerCompletion_extracted` and `callerJointKeyAgreement_extracted`, say that both
callers' runs return keys with probability `1`, and that the two joint key records agree with
probability at least `1 - δ`, where `δ` bounds the correctness error of the extracted Kyber
operations (`KyberDeltaCorrectAfterGenerate`). A rejection, a protocol error, a panic or
non-termination in any step before the observed calls counts as a failure. The proofs of
`callerRun_noFault`, `callerCompletion_extracted` and `callerJointKeyAgreement_extracted` are
complete. The proofs of the other four statements are deferred. `pqxdh_correct_extracted` combines
`callerCompletion_extracted` and `callerJointKeyAgreement_extracted`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- **Alice's step refines the model's step, on every input.** On the answers of her stores and the
generator state `R`, whenever the code's step returns a value, it is the model's step on the
representations of the answers, the bundle and the results of the code's own draws on `R`, and the
code's generator state is `stateAt P pk R` applied to the model's exit tag. A returned view holds
Alice's base key pair in
`ekA` and in the parameter record, the state that key generation returned in `r₁`, and the state
that the step returned in `r'`. Proof deferred. -/
theorem aliceStep_refines (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) :
    let x := aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
      addrA addrB trusted ikpA stored B R
    let pk := B.kyber_pre_key.public_key
    let z := codeAliceDraw P pk R
    FaultsOr x (ExitRel aliceRep (stateAt P pk R))
      (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B) z.1 z.2) ∧
    ∀ a s, x = .ok (.ok a, s) →
      a.ekA = a.params.our_ephemeral_key_pair ∧
      a.r₁ = stateAt P pk R .generated ∧ a.r' = s := by
  sorry

/-- **Alice's step refines the model's step on the distribution of her draws.** With the generator
state drawn from `P.coins`, the code's step on the answers of her stores refines the model's
`aliceStepDraw`, which draws with `Ops.aliceDraw` on the Kyber key of the bundle. The relation maps
the code's returned view or error by `aliceRep`. Proof deferred. -/
theorem aliceStep_refines_dist (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) :
    Refines
      (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB trusted ikpA stored B r))
      (fun v w => v.1.map aliceRep = w)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)) := by
  sorry

/-- **Bob's step refines the model's step, on every input.** On the answers of his stores, Alice's
message and his session record, whenever the code's step returns a value, the model's step on the
representations returns the related value: the error or the view, mapped by `bobRep`, with the same
session record. Proof deferred. -/
theorem bobStep_refines (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    FaultsOr (bobStep (EntryPoints.extracted : EntryPoints Rand)
        addrA addrB trusted S m record)
      (fun v w => (v.1.map (Option.map bobRep), v.2) = w)
      (Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (answerExcept trusted)
        (storesRep S) (wireRep m) record) := by
  sorry

/-- **The honest run of the callers refines the honest run of the model.** On the extracted entry
points and the representation of the inputs `c`, the run `callerRun` refines the model's
`honestRun`, with its returned pair of views mapped by `aliceRep` and `bobRep`. Proof deferred. -/
theorem callerRun_refines (P : Params Rand Msg C IdC IdK) (c : CallerInputs) :
    Refines (callerRun P EntryPoints.extracted c)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
  sorry

/-- `signBytes` never stops with a fault under the signing contract `SignTotal`, when both views of
the generator are total on `Dom` and the states that `P.coins` can draw are in `Dom`: on such a
state the signing call returns, and its result is returned. -/
private theorem signBytes_noError (P : Params Rand Msg C IdC IdK) (hST : SignTotal)
    (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (sk : ECPriv) (m : Slice U8) :
    ∀ e, Except.error e ∉ support (signBytes P sk m).run := by
  unfold signBytes
  refine noError_bind _ _ (noError_liftM _) ?_
  intro r hr
  have hrc : r ∈ support P.coins := by simpa [ExceptT.support_liftM] using hr
  obtain ⟨⟨res, r'⟩, hsig, -⟩ :=
    exists_ok_of_spec (hST P.cryptoRngInst P.rngInst Dom hRng hSigRng sk m r (hCoins r hrc))
  refine noError_bind _ _ (noError_liftResult _ _ hsig) ?_
  intro p hp
  obtain ⟨res', r''⟩ := p
  exact noError_pure _

/-- A possible result of `signBytes` is the first component of the pair that the signing call
returns on a state that `P.coins` can draw. It holds for either constructor of the result. -/
private theorem signBytes_support (P : Params Rand Msg C IdC IdK) (sk : ECPriv) (m : Slice U8)
    (res : core.result.Result (Slice U8) libsignal_core.curve.CurveError)
    (h : res ∈ support (signBytes P sk m)) :
    ∃ r ∈ support P.coins, ∃ r',
      curve.PrivateKey.calculate_signature P.cryptoRngInst P.rngInst sk m r = .ok (res, r') := by
  unfold signBytes at h
  rw [mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨⟨res', r'⟩, hp, h⟩ := h
  have hrc : r ∈ support P.coins := by simpa [ExceptT.support_liftM] using hr
  have hsig := (mem_support_liftResult _ _).mp hp
  simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at h
  subst h
  exact ⟨r, hrc, r', hsig⟩

/-- **The honest run of the callers does not fault.** Under the contracts of the extracted code,
valid curve25519 key pairs in `c`, Kyber1024-shaped pairs from `P.pqKeygen`, a message version other
than the pre-Kyber one, and an account check that returns on the two calls of the run, the run
`callerRun` on the extracted entry points neither panics nor fails to terminate. -/
theorem callerRun_noFault (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    rustRuntime.prFail (callerRun P EntryPoints.extracted c) = 0 := by
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerRun callerRunWith
  simp only [signedKyberPrekey, bind_assoc, pure_bind]
  obtain ⟨s₀, hs₀, -⟩ :=
    exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec c.spkB.public_key)
  refine noError_bind _ _ (noError_liftResult _ s₀ hs₀) ?_
  intro spkBytes hspkBytes
  have hser₁ : libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok spkBytes :=
    (mem_support_liftResult _ _).mp hspkBytes
  refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
  intro sig₁ hsig₁
  cases sig₁ with
  | Err e' => exact noError_pure _
  | Ok σ₁ =>
    obtain ⟨q₁, -, q₁', hcalc₁⟩ := signBytes_support P _ _ _ hsig₁
    refine noError_bind _ _ (noError_liftM _) ?_
    intro kp hkp
    have hpq := hPQ kp (by simpa [ExceptT.support_liftM] using hkp)
    have hlen : kp.public_key.key_data.data.length < Usize.max := by
      obtain ⟨-, -, hl, -⟩ := hpq
      rw [hl]
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;>
        scalar_tac
    obtain ⟨kbytes₀, hkb₀, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key hlen)
    refine noError_bind _ _ (noError_liftResult _ kbytes₀ hkb₀) ?_
    intro kbytes hkbytes
    have hser₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key =
        .ok kbytes := (mem_support_liftResult _ _).mp hkbytes
    refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
    intro sig₂ hsig₂
    cases sig₂ with
    | Err e' => exact noError_pure _
    | Ok σ₂ =>
      obtain ⟨q₂, -, q₂', hcalc₂⟩ := signBytes_support P _ _ _ hsig₂
      refine noError_bind _ _ (noError_liftM _) ?_
      intro R hR
      have hRd : Dom R := hCoins R (by simpa [ExceptT.support_liftM] using hR)
      obtain ⟨a, fresh, b, -, -, hAlice, -, -, -, hfresh, hBob, -, -⟩ :=
        callerSteps_joint_ok hC hSV hG H hH P.rngInst P.cryptoRngInst Dom hRng hSigRng c kp σ₁ σ₂ R
          hikA hikB hspkB hopkB hpq ⟨spkBytes, q₁, q₁', hser₁, hcalc₁⟩
          ⟨kbytes, q₂, q₂', hser₂, hcalc₂⟩ hv hRd hAcctA hAcctB
      rw [hAlice]
      simp only [liftResult_ok, pure_bind]
      rw [hfresh]
      simp only [liftResult_ok, pure_bind]
      rw [hBob]
      simp only [liftResult_ok, pure_bind]
      exact noError_pure _

/-- The model's inputs for honest caller inputs are honest. -/
private theorem inputsRep_honest (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    Protocols.Models.PQXDHGen.Honest (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (inputsRep c) := by
  obtain ⟨b₁, h₁⟩ := hAcctA
  obtain ⟨b₂, h₂⟩ := hAcctB
  refine ⟨hikA, hikB, hspkB, ?_, ?_, ⟨b₁, ?_⟩, ⟨b₂, ?_⟩⟩
  · intro k hk
    have hk' : c.opkB.map ecRep = some k := hk
    obtain ⟨kp, hkp, hkeq⟩ := Option.map_eq_some_iff.mp hk'
    subst hkeq
    exact hopkB kp hkp
  · simpa [codeOps, inputsRep] using hv
  · change returnedOr (Except.ok <$> identity_key.IdentityKey.is_same_account
      (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB) _ = _
    rw [h₁, show (Result.ok b₁ : Result Bool) = pure b₁ from rfl, map_pure]
    simp [returnedOr, pure]
  · change returnedOr (Except.ok <$> identity_key.IdentityKey.is_same_account
      (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA) c.addrA) _ = _
    rw [h₂, show (Result.ok b₂ : Result Bool) = pure b₂ from rfl, map_pure]
    simp [returnedOr, pure]

/-- The model's keys of two handshakes are equal exactly when their joint key records are. -/
private theorem keyRep_eq_iff (k₁ k₂ : HandshakeKeys) :
    keyRep k₁ = keyRep k₂ ↔
      JointKeys.ofHandshakeKeys k₁ = JointKeys.ofHandshakeKeys k₂ := by
  constructor
  · intro h
    have h1 := congrArg Protocols.Models.PQXDHGen.Keys.root h
    have h2 := congrArg Protocols.Models.PQXDHGen.Keys.chain h
    have h3 := congrArg Protocols.Models.PQXDHGen.Keys.index h
    have h4 := congrArg Protocols.Models.PQXDHGen.Keys.pqr h
    simp only [keyRep] at h1 h2 h3 h4
    revert h1 h2 h3 h4
    generalize JointKeys.ofHandshakeKeys k₁ = j₁
    generalize JointKeys.ofHandshakeKeys k₂ = j₂
    cases j₁
    cases j₂
    intro h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    rw [h1, h2, h4, UScalar.eq_of_val_eq h3]
  · intro h
    simp only [keyRep, h]

/-- The model's chain index of a handshake is `0` exactly when that of its joint key record is. -/
private theorem keyRep_index_eq_zero_iff (k : HandshakeKeys) :
    (keyRep k).index = 0 ↔ (JointKeys.ofHandshakeKeys k).chainIndex = 0#u32 := by
  simp only [keyRep]
  constructor
  · intro h
    exact UScalar.eq_of_val_eq (by simpa using h)
  · intro h
    rw [h]
    rfl

/-- The code's joint event and the model's `joint` agree on related values of the run. -/
private theorem callerJoint_iff_joint (v : Option (AliceView Rand × BobView)) :
    (match v with
      | some (a, b) =>
          decide (JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
            (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
      | none => false) = true ↔
    Protocols.Models.PQXDHGen.joint (v.map fun ab => (aliceRep ab.1, bobRep ab.2)) := by
  rcases v with _ | ⟨a, b⟩
  · simp [Protocols.Models.PQXDHGen.joint]
  · simp only [Option.map_some, Protocols.Models.PQXDHGen.joint, decide_eq_true_eq, aliceRep,
      bobRep, keyRep_eq_iff, keyRep_index_eq_zero_iff]

/-- **Completion at the level of the callers.** In the honest run `callerRun` on the extracted
entry points, both callers' runs return keys with probability `1`. The hypotheses are the core
contracts, the HKDF contract for some MAC interface `H`, the signing and signature-completeness
contracts, the contract `GenerateTotal` on Core's key generation, valid curve25519 key pairs in
`c`, Kyber1024-shaped pairs from `P.pqKeygen`, a message version other than the pre-Kyber one,
both views of the generator total on a domain that contains every state drawn from `P.coins`, and
that the account check returns on the two calls of the run. -/
theorem callerCompletion_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    rustRuntime.evalDist (callerCompletionExp P EntryPoints.extracted c) {true} = 1 := by
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, hDec, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_completion (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) hDec
  have hF := callerRun_noFault P c hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA hikB
    hspkB hopkB hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c) (fun v => v.isSome = true)
    (fun w => w.isSome = true) (by rintro v w rfl; cases v <;> simp)).2
  rw [hM, hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerCompletionExp
  rw [bind_pure_comp, prEvent_map]
  exact le_antisymm (prEvent_le_one _) hT

/-- **Joint key-record agreement at the level of the callers.** In the honest run `callerRun` on
the extracted entry points, both callers' runs return keys, the two joint key records agree on the
root key, the chain key with its index and the post-quantum ratchet key, and the chain index is
`0`, with probability at least `1 - δ`. Here `δ` is the bound of
`KyberDeltaCorrectAfterGenerate P δ` on the correctness error of the extracted Kyber operations,
with encapsulation on the state that Alice's key generation returns. The other hypotheses are those
of `callerCompletion_extracted`. -/
theorem callerJointKeyAgreement_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c) {true} := by
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, -, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_joint (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) δ (code_same_delta P δ hδ)
  have hF := callerRun_noFault P c hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA hikB
    hspkB hopkB hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c) _ Protocols.Models.PQXDHGen.joint
    (by rintro v w rfl; exact callerJoint_iff_joint v)).2
  rw [hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerJointKeyExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

/-- **Correctness of PQXDH on the extracted callers' steps.** Assume the core contracts, the HKDF
contract for a MAC interface `H`, the signing and signature-completeness contracts, and
`GenerateTotal` for Core's key generation. Suppose the curve25519 key pairs in `c` are valid,
`P.pqKeygen` draws Kyber1024-shaped pairs, and the message version differs from the pre-Kyber one.
Assume both views of the generator are total on a domain containing every state drawn from
`P.coins`. Suppose the account check returns on Alice's call and on Bob's call, and that
`KyberDeltaCorrectAfterGenerate P δ` holds. Under these hypotheses, both callers return keys with
probability `1` in one honest run of the synchronous steps on the extracted entry points. With
probability at least `1 - δ`, where `δ` is the bound of `KyberDeltaCorrectAfterGenerate P δ`, their
joint key records agree and the chain index is `0`.
The run gives the steps the honest store answers as data and builds Bob's message from the bundle
and Alice's view. The experiment ends at the returned views and covers neither delivery nor
persistence. This combines `callerCompletion_extracted` and `callerJointKeyAgreement_extracted`.
The code result is meant to follow from `Protocols.Models.PQXDHGen.pqxdh_correct` through
`callerRun_refines`, `callerRun_noFault`, `code_requirements`, `code_derive_spec` and
`code_same_delta`. -/
theorem pqxdh_correct_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerCompletionExp P EntryPoints.extracted c) {true} = 1 ∧
      1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c) {true} :=
  ⟨callerCompletion_extracted P c hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA hikB hspkB
      hopkB hv hAcctA hAcctB,
    callerJointKeyAgreement_extracted P c hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA hikB
      hspkB hopkB hv hAcctA hAcctB δ hδ⟩

end Protocols.PQXDH
