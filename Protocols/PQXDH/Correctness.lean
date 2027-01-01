/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Batteries.Tactic.OpenPrivate
import Protocols.PQXDH.Correctness.AccountCheck
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.PQXDH.Correctness.Refinement
import Protocols.PQXDH.Correctness.SessionSetup
import Protocols.PQXDH.MessageCipher
import Protocols.PQXDH.Security.Contracts
import Protocols.PQXDH.Torsion
import Protocols.PQXDH.XEdDSA

/-!
# Correctness of PQXDH on the extracted callers' steps

This file states the correctness theorems of the callers' steps on the extracted code.
`callerReturnsKeys_extracted` says that both callers' runs return keys with probability `1`.
`callerJointKeyAgreement_extracted` says that the two joint key records agree with probability at
least `1 - δ`, where `δ` bounds the correctness error of the extracted Kyber operations
(`KyberDeltaCorrectAfterGenerate`). `pqxdh_keyAgreement_correct_extracted` combines the two.
`pqxdh_correct_extracted_of_aead` says that, with any perfectly correct `P.aead`, Bob decrypts
Alice's first message to the plaintext, the two joint key records agree and the chain index is `0`,
with probability at least `1 - δ`. `pqxdh_correct_extracted` specializes this statement to the
scoped message cipher `MessageCipher.libsignalMessageCipher` under contracts at the extraction
boundary — upstream `x25519-dalek`, `libcrux-ml-kem`, and `uuid`, libsignal's opaque
`signal_crypto::aes_cbc` wrappers (Aeneas does not translate `cbc::Decryptor`), and the opaque
translation-patch adapters `curve25519::sha512_parts`, `crypto::hmac_sha256_parts`, and
`crypto::hkdf_sha256` (left opaque due to Charon generic-associated-type limits) — replacing
signing, signature checking, Kyber error after key generation, and message-cipher correctness via
own-code theorems (with proofs of `signTotal_of_contracts`, `signVerify_of_contracts`, and
`libsignalMessageCipher_perfectlyCorrect` deferred); `libsignalMessageCipher` invokes
`compute_mac` on `IK_A`, `IK_B` (serialized inside `compute_mac`) and `version || raw_ciphertext`
for round-trip correctness only while `SignalMessage.new` protobuf encoding remains parked.
`sessionSetup_returnsSessions` says that,
under the contracts of the extracted code, honest inputs with clamped signed and one-time prekeys,
and `InitialStateContract`, both start steps of the Double Ratchet set-up return a session with
probability `1`.

The helper theorems take the contracts `AgreementDerived`, `DerivedCanonical`,
`KyberEncapsBackend` and `KyberDecaps`, together with the premise that the account check returns on
both calls of the run. The three main theorems `pqxdh_keyAgreement_correct_extracted`,
`pqxdh_correct_extracted` and `sessionSetup_returnsSessions` instead take the two contracts on
x25519-dalek (`X25519SecretContract` and `X25519AgreementContract`), the six contracts on
`libcrux-ml-kem` 0.0.10 (`Protocols/PQXDH/Contracts.lean`), `UuidTryParseTotal`, and
`AddressFitsInMemory` for both addresses. Their proofs derive `AgreementDerived` using
`agreementDerived_of_contracts` (`Protocols/PQXDH/Agreement.lean`), `DerivedCanonical` using
`derivedCanonical_of_contracts` (`Protocols/PQXDH/Torsion.lean`, which uses upstream
`dalek-cryptography/curve25519-dalek` for `to_edwards` and `is_torsion_free`) and `GenerateTotal`
using `generateTotal_of_contracts` (`Protocols/PQXDH/KeyGen.lean`, which uses upstream
`clamp_integer_spec` through `clampIntegerContract`). They derive
`KyberEncapsBackend` and `KyberDecaps` using `kyberEncapsBackend_of_libcrux` and
`kyberDecaps_of_libcrux` (`Protocols/PQXDH/Correctness/KyberWrappers.lean`), and derive the return
of the account check using `isSameAccount_returns`
(`Protocols/PQXDH/Correctness/AccountCheck.lean`). None of the three takes `CoreContracts`, and
`str::to_owned` needs no premise.

The proofs transfer the statements of the model of `Protocols/Models/PQXDHGen/` through the
refinement in `Protocols/PQXDH/Correctness/Refinement.lean`. That file also states
`callerFirstMessageSent_extracted` and `callerRun_ad`. The proof that the delivery run refines the
model's uses the private lemma `refines_pure` of that file, through `open private`. The set-up
equations, `sessionSetupExp` and `InitialStateContract` are in
`Protocols/PQXDH/Correctness/SessionSetup.lean`.

`pqxdh_keyAgreement_correct_extracted` and `pqxdh_correct_extracted_of_aead` are stated over
`CorrectnessCodeSetting` and `KeyAgreementContracts`; `pqxdh_correct_extracted` is stated over
`LibsignalCorrectnessSetting` and `Contracts`. Scope limits of `pqxdh_correct_extracted`:
* `MessageCipher.libsignalMessageCipher` does not run `SignalMessage.new`; `compute_mac` hashes
  the serialized identity keys `IK_A` and `IK_B` in order followed by the message bytes
  `version || raw_ciphertext` (omitting Bob's Kyber prekey `PK_B`, ratchet key, counters,
  `pq_ratchet`, and addresses) while protobuf `SignalMessage` framing stays parked behind opaque
  build-generated `encoded_len`.
* Message key splitting (`32 / 32 / 16`) is transcribed in Lean over `crypto.hkdf_sha256` with no
  salt on the cipher key (whereas production passes `HMAC-SHA256(chain_key, 0x01)` after
  `RootKey::create_chain` and uses the SPQR message key as salt).
* `pqxdh_correct_extracted` establishes round-trip correctness only: never use
  `libsignalMessageCipher` to instantiate `P.aead` in `INT-CTXT`, `IND-CPA`, UAKE, or
  key-indistinguishability bounds.
* Receive-side `spqr::recv` on unauthenticated `pq_ratchet` bytes before MAC checking is outside
  scope.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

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

open libsignal_protocol.state in
/-- **Both callers return keys, with records in Bob's stores.** In the honest run `callerRun` on the
extracted entry points, both callers' runs return keys with probability `1`, for all timestamps
`tsS` and `tsK`.

The code hypotheses are `AgreementDerived`, `DerivedCanonical`, `KyberEncapsBackend`,
`KyberDecaps`, the HKDF contract for some MAC interface `H`, the signing and
signature-completeness contracts, and `GenerateTotal` on Core's key generation. The input and
generator hypotheses are valid curve25519 key pairs in `c` whose signed and one-time prekeys have
clamped private keys, Kyber1024-shaped pairs from `P.pqKeygen`, a message version other than the
pre-Kyber one, and both views of the generator total on a domain containing every state drawn from
`P.coins`. The theorem also assumes that the account check returns on both calls of the run. -/
theorem callerReturnsKeys_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 := by
  obtain ⟨hPQs, hDraw, hSign, hSymm, hCan, hDecR, hDer, hFresh⟩ :=
    code_requirements P hAgree hCanon hEncB hDecB hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_returnsKeys (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hSymm hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) hDecR
  have hF := callerRun_noFault P c tsS tsK hAgree hCanon hEncB hDecB hST hSV hG H hH hPQ Dom hRng
    hSigRng hCoins hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC)
    (fun v => v.isSome = true) (fun w => w.isSome = true)
    (by rintro v w rfl; cases v <;> simp)).2
  rw [hM, hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerReturnsKeysExp
  rw [bind_pure_comp, prEvent_map]
  exact le_antisymm (prEvent_le_one _) hT

open libsignal_protocol.state in
/-- **Joint key-record agreement at the level of the callers, with records in Bob's stores.** Under
the hypotheses of `callerReturnsKeys_extracted` and the bound `δ` on the Kyber correctness error
after key generation, for all timestamps `tsS` and `tsK`, in the honest run `callerRun` on the
extracted entry points both callers' runs return keys, the two joint key records agree and the chain
index is `0`, with probability at least `1 - δ`. -/
theorem callerJointKeyAgreement_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤
      rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := by
  obtain ⟨hPQs, hDraw, hSign, hSymm, hCan, -, hDer, hFresh⟩ :=
    code_requirements P hAgree hCanon hEncB hDecB hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_joint (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hSymm hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) δ (code_same_delta P δ hδ)
  have hF := callerRun_noFault P c tsS tsK hAgree hCanon hEncB hDecB hST hSV hG H hH hPQ Dom hRng
    hSigRng hCoins hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC) _
    Protocols.Models.PQXDHGen.joint (by rintro v w rfl; exact callerJoint_iff_joint v)).2
  rw [hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerJointKeyExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

open libsignal_protocol.state in
/-- Code-side setting of one honest extracted PQXDH caller run: caller parameters, fixed honest
inputs, and timestamps for Bob's signed and Kyber prekey records. -/
structure CorrectnessCodeSetting where
  /-- Caller random-number-generator state type. -/
  Rand : Type
  /-- First-message plaintext type. -/
  Msg : Type
  /-- First-message ciphertext type. -/
  C : Type
  /-- Curve prekey ID type of `Params`. -/
  IdC : Type
  /-- Kyber prekey ID type of `Params`. -/
  IdK : Type
  /-- Caller generator, KEM key generator, and AEAD parameters. -/
  params : Params Rand Msg C IdC IdK
  /-- Fixed honest caller inputs (`ikA`, `ikB`, `spkB`, optional `opkB`, addresses, IDs). -/
  inputs : CallerInputs
  /-- Timestamp stored in Bob's signed EC prekey record. -/
  tsS : timestamp.Timestamp
  /-- Timestamp stored in Bob's signed Kyber prekey record. -/
  tsK : timestamp.Timestamp

open libsignal_protocol.state in
/-- Honest-input validity, clamping, version, and address-size premises for `c : CallerInputs`. -/
structure HonestCallerInputs (c : CallerInputs) : Prop where
  ikAValid : ECKeyPairValid c.ikA
  ikBValid : ECKeyPairValid c.ikB
  spkBValid : ECKeyPairValid c.spkB
  opkBValid : ∀ kp ∈ c.opkB, ECKeyPairValid kp
  spkBClamped : ECKeyPairClamped c.spkB
  opkBClamped : ∀ kp ∈ c.opkB, ECKeyPairClamped kp
  versionValid : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION
  addrAFits : AddressFitsInMemory c.addrA
  addrBFits : AddressFitsInMemory c.addrB

/-- Code-side extraction, signature, generator, honest-input, and Kyber-correctness contracts for
`pqxdh_keyAgreement_correct_extracted` and `pqxdh_correct_extracted_of_aead`, with KEM
decapsulation-error upper bound `δ_kem`. -/
structure CorrectnessCodeSetting.KeyAgreementContracts (C : CorrectnessCodeSetting)
    (δ_kem : ℝ≥0∞) : Prop where
  x25519Secret : X25519SecretContract
  x25519Agreement : X25519AgreementContract
  signTotal : SignTotal
  signVerify : SignVerify
  hkdf : ∃ H : crypto.HmacSha256, crypto.HkdfSha256Contract H
  pkFrom : LibcruxPublicKeyTryFrom
  skFrom : LibcruxPrivateKeyTryFrom
  ctFrom : LibcruxCiphertextTryFrom
  ctRef : LibcruxCiphertextAsRef
  encapsTotal : LibcruxKyberEncapsTotal
  decapsTotal : LibcruxKyberDecapsTotal
  uuid : UuidTryParseTotal
  pqKeyShape : ∀ kp ∈ support C.params.pqKeygen, PQKeyPairShape kp
  rng : ∃ Dom : C.Rand → Prop,
    RngTotal C.params.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal C.params.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support C.params.coins, Dom r
  honest : HonestCallerInputs C.inputs
  kyberDeltaCorrect : KyberDeltaCorrectAfterGenerate C.params δ_kem

/-- Probability that one honest extracted caller run returns both views (`Pr[returnsKeys]`). -/
noncomputable def CorrectnessCodeSetting.returnsKeysProb (C : CorrectnessCodeSetting) : ℝ≥0∞ :=
  rustRuntime.evalDist (callerReturnsKeysExp C.params EntryPoints.extracted C.inputs C.tsS C.tsK)
    {true}

/-- Probability that one honest extracted caller run returns matching joint key records with chain
index `0` (`Pr[jointAgreement]`). -/
noncomputable def CorrectnessCodeSetting.jointAgreementProb (C : CorrectnessCodeSetting) : ℝ≥0∞ :=
  rustRuntime.evalDist (callerJointKeyExp C.params EntryPoints.extracted C.inputs C.tsS C.tsK)
    {true}

/-- Probability that one honest extracted caller run delivers plaintext `m` to Bob with matching
joint key records and chain index `0` (`Pr[firstMessageDelivered m]`). -/
noncomputable def CorrectnessCodeSetting.firstMessageDeliveredProb (C : CorrectnessCodeSetting)
    [DecidableEq C.Msg] (m : C.Msg) : ℝ≥0∞ :=
  rustRuntime.evalDist
    (callerFirstMessageExp C.params EntryPoints.extracted C.inputs C.tsS C.tsK m) {true}

/-- Honest key-agreement correctness on the Lean extraction of libsignal's Rust PQXDH initiator
and responder functions (`callerReturnsKeysExp`, `callerJointKeyExp`; Signal PQXDH spec):
  `Pr[returnsKeys] = 1`  and  `1 - δ_kem ≤ Pr[jointAgreement]`
Here `returnsKeys` means both extracted calls return keys (with prekey records in Bob's stores),
`jointAgreement` means both sides' `(root, chain, pqr)` keys agree with chain index `0`, and
`δ_kem` upper-bounds the extracted Kyber correctness error (via `KyberDeltaCorrectAfterGenerate`
inside `h`). `h` bundles outside-crate contracts (`x25519-dalek`, `libcrux-ml-kem`, `uuid`),
opaque HKDF and libsignal signing assumptions, and RNG/honest-input/address-size conditions. Single
honest run with no adversary (proved without `sorry`); see the module docstring for full details. -/
theorem pqxdh_keyAgreement_correct_extracted
    (C : CorrectnessCodeSetting) {δ_kem : ℝ≥0∞} (h : C.KeyAgreementContracts δ_kem) :
    C.returnsKeysProb = 1 ∧ 1 - δ_kem ≤ C.jointAgreementProb := by
  obtain ⟨H, hH⟩ := h.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := h.rng
  have hAgree := agreementDerived_of_contracts h.x25519Secret h.x25519Agreement
  have hCanon := derivedCanonical_of_contracts h.x25519Secret
  have hG : GenerateTotal := generateTotal_of_contracts h.x25519Secret
  have hEncB : KyberEncapsBackend := kyberEncapsBackend_of_libcrux h.pkFrom h.encapsTotal h.ctRef
  have hDecB : KyberDecaps := kyberDecaps_of_libcrux h.skFrom h.ctFrom h.decapsTotal
  have hAcctA := isSameAccount_returns h.uuid (identityKeyOf C.inputs.ikA) C.inputs.addrA
    (identityKeyOf C.inputs.ikB) C.inputs.addrB h.honest.addrAFits h.honest.addrBFits
  have hAcctB := isSameAccount_returns h.uuid (identityKeyOf C.inputs.ikB) C.inputs.addrB
    (identityKeyOf C.inputs.ikA) C.inputs.addrA h.honest.addrBFits h.honest.addrAFits
  exact ⟨callerReturnsKeys_extracted C.params C.inputs C.tsS C.tsK hAgree hCanon hEncB hDecB
      h.signTotal h.signVerify hG H hH h.pqKeyShape Dom hRng hSigRng hCoins h.honest.ikAValid
      h.honest.ikBValid h.honest.spkBValid h.honest.opkBValid h.honest.spkBClamped
      h.honest.opkBClamped h.honest.versionValid hAcctA hAcctB,
    callerJointKeyAgreement_extracted C.params C.inputs C.tsS C.tsK hAgree hCanon hEncB hDecB
      h.signTotal h.signVerify hG H hH h.pqKeyShape Dom hRng hSigRng hCoins h.honest.ikAValid
      h.honest.ikBValid h.honest.spkBValid h.honest.opkBValid h.honest.spkBClamped
      h.honest.opkBClamped h.honest.versionValid hAcctA hAcctB δ_kem h.kyberDeltaCorrect⟩

section

open private refines_pure from Protocols.PQXDH.Correctness.Refinement

open libsignal_protocol.state in
/-- The delivery run of the first message refines the model's. After the honest run, whose views are
related by `callerRun_refines`, Alice's encryption is the same draw on both sides, under the
corresponding keys and associated data, and Bob's decryption is the same on both sides, so a
decryption that returns `none` leaves Alice's view with `none` even when the keys differ. -/
private theorem callerFirstMessageRun_refines (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerFirstMessageRun P EntryPoints.extracted c tsS tsK m)
      (fun v w => v.map (fun x => (aliceRep x.1, x.2.map fun y => (bobRep y.1, y.2))) = w)
      (Protocols.Models.PQXDHGen.honestFirstMessageRun (codeOps P) P.aead
        Protocols.Models.PQXDHGen.Keys.chain (inputsRep c) m) := by
  unfold callerFirstMessageRun Protocols.Models.PQXDHGen.honestFirstMessageRun
  refine refines_bind _ _ _ _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC) ?_
  intro v w hvw
  rcases v with _ | ⟨a, b⟩
  · subst hvw
    exact refines_pure _ _ _ rfl
  · subst hvw
    dsimp only [Option.map_some]
    unfold Protocols.Models.PQXDHGen.firstMessage
    simp only [map_bind, map_pure]
    have h := refines_draw (P.aead.encrypt
      (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice
      (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) m) id
    rw [id_map] at h
    refine refines_bind _ _ _ _ _ _ h ?_
    intro body body' hb
    subst hb
    refine refines_pure _ _ _ ?_
    simp only [Option.map_some, Option.map_map]
    rfl

end

open libsignal_protocol.state in
/-- The delivery run of the first message does not fault under the hypotheses of
`callerRun_noFault`: the honest run does not, and the encryption is a lifted draw. -/
private theorem callerFirstMessageRun_noFault (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
    rustRuntime.prFail (callerFirstMessageRun P EntryPoints.extracted c tsS tsK m) = 0 := by
  have hnoErr : ∀ e, Except.error e ∉
      support (callerRun P EntryPoints.extracted c tsS tsK).run := by
    have hF := callerRun_noFault P c tsS tsK hAgree hCanon hEncB hDecB hST hSV hG H hH hPQ Dom
      hRng hSigRng hCoins hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
    let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    change rustRuntime.prFail _ = 0 at hF
    rw [probFailure_rustRuntime, prEvent_eq_zero_iff] at hF
    intro e he
    exact hF _ he (by simp [Except.toBool])
  let : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerFirstMessageRun
  refine noError_bind _ _ hnoErr ?_
  intro v _
  rcases v with _ | ⟨a, b⟩
  · exact noError_pure _
  · refine noError_bind _ _ (noError_liftM _) ?_
    intro body _
    exact noError_pure _

open libsignal_protocol.state in
/-- The delivery event of the code and the model's `firstMessageDelivered` agree on related
values of the run. -/
private theorem callerFirstMessageRun_delivered_iff [DecidableEq Msg] (m : Msg)
    (v : Option (AliceView Rand × Option (BobView × Msg))) :
    (match v with
      | some (a, some (b, m')) =>
        decide (m' = m ∧
          JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
          (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
      | _ => false) = true ↔
    Protocols.Models.PQXDHGen.firstMessageDelivered m
      (v.map (fun x => (aliceRep x.1, x.2.map fun y => (bobRep y.1, y.2)))) := by
  rcases v with _ | ⟨a, _ | ⟨b, m'⟩⟩
  · simp [Protocols.Models.PQXDHGen.firstMessageDelivered]
  · simp [Protocols.Models.PQXDHGen.firstMessageDelivered]
  · simp only [Option.map_some, Protocols.Models.PQXDHGen.firstMessageDelivered,
      decide_eq_true_eq, aliceRep, bobRep, keyRep_eq_iff, keyRep_index_eq_zero_iff]

/-- Honest first-message correctness on the Lean extraction of libsignal's Rust PQXDH functions
parameterised by any perfectly correct AEAD `C.params.aead` (`callerFirstMessageExp`):
  `1 - δ_kem ≤ Pr[firstMessageDelivered m]`
Here `firstMessageDelivered m` holds when Bob decrypts Alice's first message to `m` and both
sides' `(root, chain, pqr)` keys agree with chain index `0`. `δ_kem` upper-bounds the extracted
Kyber correctness error (via `KyberDeltaCorrectAfterGenerate` inside `h`). `h` bundles the
key-agreement contracts and `hAead` assumes `AEAD.PerfectlyCorrect C.params.aead`. Covers a
single honest run with no adversary (proved without `sorry`); see the module docstring. -/
theorem pqxdh_correct_extracted_of_aead
    (C : CorrectnessCodeSetting) [DecidableEq C.Msg] {δ_kem : ℝ≥0∞}
    (h : C.KeyAgreementContracts δ_kem) (hAead : AEAD.PerfectlyCorrect C.params.aead)
    (m : C.Msg) :
    1 - δ_kem ≤ C.firstMessageDeliveredProb m := by
  obtain ⟨H, hH⟩ := h.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := h.rng
  have hAgree := agreementDerived_of_contracts h.x25519Secret h.x25519Agreement
  have hCanon := derivedCanonical_of_contracts h.x25519Secret
  have hG : GenerateTotal := generateTotal_of_contracts h.x25519Secret
  have hEncB : KyberEncapsBackend := kyberEncapsBackend_of_libcrux h.pkFrom h.encapsTotal h.ctRef
  have hDecB : KyberDecaps := kyberDecaps_of_libcrux h.skFrom h.ctFrom h.decapsTotal
  have hAcctA := isSameAccount_returns h.uuid (identityKeyOf C.inputs.ikA) C.inputs.addrA
    (identityKeyOf C.inputs.ikB) C.inputs.addrB h.honest.addrAFits h.honest.addrBFits
  have hAcctB := isSameAccount_returns h.uuid (identityKeyOf C.inputs.ikB) C.inputs.addrB
    (identityKeyOf C.inputs.ikA) C.inputs.addrA h.honest.addrBFits h.honest.addrAFits
  obtain ⟨hPQs, hDraw, hSign, hSymm, hCan, -, hDer, hFresh⟩ :=
    code_requirements C.params hAgree hCanon hEncB hDecB h.signTotal h.signVerify hG H hH
      h.pqKeyShape Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.pqxdh_correct
    { t := codeTypes, ops := codeOps C.params, inputs := inputsRep C.inputs,
      validEC := _, validPQ := _, goodBytes := _, validCT := _,
      Msg := C.Msg, Key := Key, Cipher := C.C, aead := C.params.aead,
      keyOf := Protocols.Models.PQXDHGen.Keys.chain }
    ⟨hPQs, hDraw, hSign, hSymm, hCan, hDer, hFresh,
      inputsRep_honest C.params C.inputs h.honest.ikAValid h.honest.ikBValid h.honest.spkBValid
        h.honest.opkBValid h.honest.versionValid hAcctA hAcctB,
      hAead, code_same_delta C.params δ_kem h.kyberDeltaCorrect⟩ m
  have hF := callerFirstMessageRun_noFault C.params C.inputs C.tsS C.tsK m hAgree hCanon hEncB
    hDecB h.signTotal h.signVerify hG H hH h.pqKeyShape Dom hRng hSigRng hCoins h.honest.ikAValid
    h.honest.ikBValid h.honest.spkBValid h.honest.opkBValid h.honest.spkBClamped
    h.honest.opkBClamped h.honest.versionValid hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView C.Rand × Option (BobView × C.Msg))) := ⊤
  have hT := (refines_event _ _ _ (callerFirstMessageRun_refines C.params C.inputs C.tsS C.tsK m
    h.pqKeyShape h.honest.spkBClamped h.honest.opkBClamped) _
    (Protocols.Models.PQXDHGen.firstMessageDelivered m)
    (by rintro v w rfl; exact callerFirstMessageRun_delivered_iff m v)).2
  rw [hF, add_zero] at hT
  rw [CorrectnessCodeSetting.firstMessageDeliveredProb, rustRuntime_evalDist_true]
  unfold callerFirstMessageExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

open libsignal_protocol.state in
/-- Code-side setting of extracted first-message correctness specialised to
`MessageCipher.libsignalMessageCipher` for metadata `cipherMeta` and maximum length `maxLen`. -/
structure LibsignalCorrectnessSetting where
  /-- Caller random-number-generator state type. -/
  Rand : Type
  /-- Curve prekey ID type of `Params`. -/
  IdC : Type
  /-- Kyber prekey ID type of `Params`. -/
  IdK : Type
  /-- Cipher metadata passed to `MessageCipher.libsignalMessageCipher`. -/
  cipherMeta : MessageCipher.CipherMeta
  /-- Upper bound on plaintext byte length. -/
  maxLen : ℕ
  /-- Base caller parameters (its `aead` field is replaced by `libsignalMessageCipher`). -/
  params : Params Rand (MessageCipher.CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK
  /-- Fixed honest caller inputs. -/
  inputs : CallerInputs
  /-- Timestamp stored in Bob's signed EC prekey record. -/
  tsS : timestamp.Timestamp
  /-- Timestamp stored in Bob's signed Kyber prekey record. -/
  tsK : timestamp.Timestamp

/-- Project `LibsignalCorrectnessSetting` to `CorrectnessCodeSetting` with `aead` set to
`MessageCipher.libsignalMessageCipher C.cipherMeta C.maxLen`. -/
noncomputable def LibsignalCorrectnessSetting.toCodeSetting (C : LibsignalCorrectnessSetting) :
    CorrectnessCodeSetting where
  Rand := C.Rand
  Msg := MessageCipher.CipherMsg C.maxLen
  C := Option protocol.SignalMessage
  IdC := C.IdC
  IdK := C.IdK
  params := { C.params with aead := MessageCipher.libsignalMessageCipher C.cipherMeta C.maxLen }
  inputs := C.inputs
  tsS := C.tsS
  tsK := C.tsK

/-- Extraction-boundary contracts, cipher-domain premises, honest inputs, and Kyber-correctness
contract (`LibcruxKyberDeltaCorrect` with upper bound `δ_kem`) for `pqxdh_correct_extracted`. -/
structure LibsignalCorrectnessSetting.Contracts (C : LibsignalCorrectnessSetting)
    (δ_kem : NNReal) : Prop where
  x25519Secret : X25519SecretContract
  x25519Agreement : X25519AgreementContract
  sha512 : Sha512PartsTotal
  crypto : ∃ H : crypto.HmacSha256,
    crypto.HkdfSha256RfcContract H ∧ MessageCipher.HmacSha256PartsContract H
  aesCbc : MessageCipher.Aes256CbcContract
  cipherDomain : MessageCipher.CipherDomain C.cipherMeta C.maxLen
  pkFrom : LibcruxPublicKeyTryFrom
  skFrom : LibcruxPrivateKeyTryFrom
  ctFrom : LibcruxCiphertextTryFrom
  ctRef : LibcruxCiphertextAsRef
  ctRoundTrip : LibcruxCiphertextRoundTrip
  encapsTotal : LibcruxKyberEncapsTotal
  decapsTotal : LibcruxKyberDecapsTotal
  uuid : UuidTryParseTotal
  pqKeyShape : ∀ kp ∈ support C.params.pqKeygen, PQKeyPairShape kp
  rng : ∃ Dom : C.Rand → Prop,
    RngTotal C.params.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal C.params.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support C.params.coins, Dom r
  drawsUniform : CoinsDrawsUniform C.params
  honest : HonestCallerInputs C.inputs
  deltaCorrect : LibcruxKyberDeltaCorrect C.params δ_kem

/-- Probability that one honest extracted run with `libsignalMessageCipher` delivers plaintext `m`
with matching joint key records and chain index `0` (`Pr[firstMessageDelivered m]`). -/
noncomputable def LibsignalCorrectnessSetting.firstMessageDeliveredProb
    (C : LibsignalCorrectnessSetting) (m : MessageCipher.CipherMsg C.maxLen) : ℝ≥0∞ :=
  @CorrectnessCodeSetting.firstMessageDeliveredProb C.toCodeSetting
    (inferInstanceAs (DecidableEq (MessageCipher.CipherMsg C.maxLen))) m

/-- Specialises `pqxdh_correct_extracted_of_aead` to `MessageCipher.libsignalMessageCipher` for
plaintexts `m` of length `≤ C.maxLen` (round-trip correctness only; Signal PQXDH spec):
  `1 - δ_kem ≤ Pr[firstMessageDelivered m]`
Here `firstMessageDelivered m` holds when Bob's `libsignalMessageCipher` decryption recovers `m`
and both sides' `(root, chain, pqr)` keys agree with chain index `0`; `δ_kem : NNReal` upper-bounds
the extracted Kyber decapsulation error (via `LibcruxKyberDeltaCorrect` in `h`). `h` assumes
extraction-boundary contracts (external crates, opaque adapters, RNG uniformity, honest inputs,
cipher domain); three own-code helper lemmas in its proof retain deferred `sorry`s. The cipher uses
AES-256-CBC plus HMAC-SHA256 over `IK_A`, `IK_B`, `version`, and ciphertext without `SignalMessage`
framing or HKDF salt (correctness only, never for security bounds); see the module docstring. -/
theorem pqxdh_correct_extracted
    (C : LibsignalCorrectnessSetting) {δ_kem : NNReal} (h : C.Contracts δ_kem)
    (m : MessageCipher.CipherMsg C.maxLen) :
    1 - (δ_kem : ℝ≥0∞) ≤ C.firstMessageDeliveredProb m := by
  obtain ⟨H, hH, hHmac⟩ := h.crypto
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := h.rng
  have hST : SignTotal := signTotal_of_contracts h.x25519Secret h.sha512
  have hSV : SignVerify := signVerify_of_contracts h.x25519Secret
  have hH96 : crypto.HkdfSha256Contract H := crypto.hkdfSha256Contract_of_rfc hH
  have hAead : AEAD.PerfectlyCorrect (MessageCipher.libsignalMessageCipher C.cipherMeta C.maxLen) :=
    MessageCipher.libsignalMessageCipher_perfectlyCorrect C.cipherMeta C.maxLen h.cipherDomain H hH
      h.aesCbc hHmac
  have hδGen : KyberDeltaCorrectAfterGenerate
      { C.params with aead := MessageCipher.libsignalMessageCipher C.cipherMeta C.maxLen }
      (δ_kem : ℝ≥0∞) :=
    MessageCipher.kyberDeltaAfterGenerate_with_aead C.params _ (δ_kem : ℝ≥0∞)
      (MessageCipher.kyberDeltaAfterGenerate_of_libcrux C.params
        h.x25519Secret h.encapsTotal h.ctRef h.ctRoundTrip Dom hRng hCoins h.drawsUniform δ_kem
        h.deltaCorrect)
  exact @pqxdh_correct_extracted_of_aead C.toCodeSetting
    (inferInstanceAs (DecidableEq (MessageCipher.CipherMsg C.maxLen))) (δ_kem : ℝ≥0∞)
    { x25519Secret := h.x25519Secret
      x25519Agreement := h.x25519Agreement
      signTotal := hST
      signVerify := hSV
      hkdf := ⟨H, hH96⟩
      pkFrom := h.pkFrom
      skFrom := h.skFrom
      ctFrom := h.ctFrom
      ctRef := h.ctRef
      encapsTotal := h.encapsTotal
      decapsTotal := h.decapsTotal
      uuid := h.uuid
      pqKeyShape := h.pqKeyShape
      rng := ⟨Dom, hRng, hSigRng, hCoins⟩
      honest := h.honest
      kyberDeltaCorrect := hδGen } hAead m

end Protocols.PQXDH

/-!
The following section was moved verbatim from `Protocols/PQXDH/SessionSetup.lean`.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/

namespace Protocols.PQXDH

open libsignal_protocol.state

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-- Encapsulation on a 1568-byte key from a state in `Dom` returns a state in `Dom`. -/
private theorem encapsulate_dom (hE : KyberEncapsBackend) {R : Type}
    (crng : rand_core_1.CryptoRng R) (Dom : R → Prop) (hRng : RngTotal crng.RngCoreInst Dom)
    (pk : PQPub) (r r' : R)
    (res : core.result.Result (Slice U8 × Slice U8) error.SignalProtocolError)
    (hpk : pk.key_data.data.length = 1568) (hr : Dom r)
    (h : kem.KeyPublic.encapsulate crng pk r = .ok (res, r')) : Dom r' := by
  obtain ⟨⟨res0, r1⟩, hb, hpost⟩ := exists_ok_of_spec (hE crng Dom hRng pk.key_data r hpk hr)
  simp only [WP.uncurry'] at hpost
  obtain ⟨⟨ss, ct0, rfl, -, hct0⟩, hd⟩ := hpost
  have hlt : ct0.length < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac
  obtain ⟨ct, hser, -⟩ :=
    exists_ok_of_spec (kem.Ciphertext.serialize_spec { key_type := pk.key_type, data := ct0 } hlt)
  unfold kem.KeyPublic.encapsulate at h
  simp only [hb, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    uncurry_apply_pair, hser, Result.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact hd

/-- A signature through `signBytes` is an `Ok` value computed by the extracted
`calculate_signature` on a state of `Dom`. If a bound `ε` holds after every such signature, it
holds after `signBytes`. -/
private theorem le_prEvent_signBytes_bind {γ : Type} (P : Params Rand Msg C IdC IdK)
    (hST : SignTotal) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (sk : ECPriv) (m : Slice U8)
    (k : core.result.Result (Slice U8) libsignal_core.curve.CurveError →
      RustOracleComp unifSpec γ)
    (q : γ → Prop) (ε : ℝ≥0∞)
    (h : ∀ σ r r', Dom r →
      curve.PrivateKey.calculate_signature P.cryptoRngInst P.rngInst sk m r = .ok (.Ok σ, r') →
        ε ≤ Pr{let y ← k (.Ok σ)}[q y]) :
    ε ≤ Pr{let y ← signBytes P sk m >>= k}[q y] := by
  unfold signBytes
  simp only [bind_assoc]
  refine le_prEvent_bind_of_forall_le_of_support _ (prEvent_true_liftM _) _ _ fun r hr => ?_
  rw [ExceptT.support_liftM] at hr
  obtain ⟨⟨res, r'⟩, hsig, hpost⟩ := exists_ok_of_spec
    (hST P.cryptoRngInst P.rngInst Dom hRng hSigRng sk m r (hCoins r hr))
  simp only [WP.uncurry'] at hpost
  obtain ⟨⟨σ, rfl, -⟩, -⟩ := hpost
  simp only [hsig, liftResult_ok, pure_bind]
  exact h σ r r' (hCoins r hr) hsig

/-- **Both session set-ups return sessions.** `sessionSetupExp` returns `true` with probability `1`.
The premises are those of `pqxdh_keyAgreement_correct_extracted` with three changes: the RFC 5869
contract `HkdfSha256RfcContract H` replaces the 96-byte HKDF contract, the Kyber bound `δ` is
dropped, and the assumption `InitialStateContract` on `spqr::initial_state` is added. The proof
derives `AgreementDerived`, `DerivedCanonical`, `GenerateTotal`, `KyberEncapsBackend`, `KyberDecaps`
and the return of the account check as `pqxdh_keyAgreement_correct_extracted` does. -/
theorem sessionSetup_returnsSessions (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hInit : InitialStateContract) :
    rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c tsS tsK) {true} = 1 := by
  have hAgree := agreementDerived_of_contracts hX hXA
  have hCanon := derivedCanonical_of_contracts hX
  have hG : GenerateTotal := generateTotal_of_contracts hX
  have hEncB : KyberEncapsBackend := kyberEncapsBackend_of_libcrux hPkFrom hEnc hCtRef
  have hDecB : KyberDecaps := kyberDecaps_of_libcrux hSkFrom hCtFrom hDec
  have hAcctA := isSameAccount_returns hUuid (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB)
    c.addrB hAddrA hAddrB
  have hAcctB := isSameAccount_returns hUuid (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA)
    c.addrA hAddrB hAddrA
  have hH' := crypto.hkdfSha256Contract_of_rfc hH
  rw [rustRuntime_evalDist_true]
  refine le_antisymm (prEvent_le_one _) ?_
  unfold sessionSetupExp callerRunWith
  simp only [signedKyberPrekey, bind_assoc, pure_bind]
  obtain ⟨s₀, hs₀, -⟩ :=
    exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec c.spkB.public_key)
  simp only [encodeEC, hs₀, liftResult_ok, pure_bind]
  refine le_prEvent_signBytes_bind P hST Dom hRng hSigRng hCoins _ _ _ _ _
    fun σ₁ q₁ q₁' hq₁ hcalc₁ => ?_
  simp only [bind_assoc]
  refine le_prEvent_bind_of_forall_le_of_support _ (prEvent_true_liftM _) _ _ fun kp hkp => ?_
  rw [ExceptT.support_liftM] at hkp
  have hpq := hPQ kp hkp
  have hlen : kp.public_key.key_data.data.length < Usize.max := by
    obtain ⟨-, -, hl, -⟩ := hpq
    rw [hl]
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac
  obtain ⟨kbytes, hkb, -⟩ := exists_ok_of_spec
    (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key hlen)
  simp only [encodeKEM, hkb, liftResult_ok, pure_bind]
  refine le_prEvent_signBytes_bind P hST Dom hRng hSigRng hCoins _ _ _ _ _
    fun σ₂ q₂ q₂' hq₂ hcalc₂ => ?_
  simp only [bind_assoc]
  refine le_prEvent_bind_of_forall_le_of_support _ (prEvent_true_liftM _) _ _ fun R hR => ?_
  rw [ExceptT.support_liftM] at hR
  have hRd : Dom R := hCoins R hR
  obtain ⟨a, fresh, b, ss, ss', spr, kpr, opr, hnewS, hnewK, hnewO, hAlice, hgen, henc, -, hfresh,
      hBob, -, -⟩ :=
    callerSteps_joint_ok hAgree hCanon hEncB hDecB hSV hG H hH' P.rngInst P.cryptoRngInst Dom hRng
      hSigRng c tsS tsK kp σ₁ σ₂ R hikA hikB hspkB hopkB hspkC hopkC hpq ⟨s₀, q₁, q₁', hs₀, hcalc₁⟩
      ⟨kbytes, q₂, q₂', hkb, hcalc₂⟩ hv hRd hAcctA hAcctB
  simp only [hAlice, liftResult_ok, pure_bind, hnewS, hnewK, hnewO, hfresh, hBob]
  obtain ⟨hekA, hr₁⟩ : ECKeyPairValid a.ekA ∧ Dom a.r₁ := by
    have h := hG P.rngInst P.cryptoRngInst Dom hRng hSigRng R hRd
    rw [hgen] at h
    simpa [WP.uncurry'] using h
  obtain ⟨ss2, ct2, ss2', r2, hkA, hkB, henc2, -, hinit0, hacc0, -, -⟩ :=
    honest_run_ok hAgree hCanon hEncB hDecB H hH' P.rngInst P.cryptoRngInst Dom hRng c.ikA c.ikB
      c.spkB a.ekA c.opkB kp a.r₁ hikA hikB hspkB hekA hopkB hpq hr₁
  rw [henc] at henc2
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at henc2
  obtain ⟨⟨-, rfl⟩, rfl⟩ := henc2
  have hr' : Dom a.r' :=
    encapsulate_dom hEncB P.cryptoRngInst Dom hRng kp.public_key a.r₁ a.r' _
      hpq.2.2.1 hr₁ henc
  obtain ⟨⟨kp2, r3⟩, hg2, hpost2⟩ :=
    exists_ok_of_spec (hG P.rngInst P.cryptoRngInst Dom hRng hSigRng a.r' hr')
  simp only [WP.uncurry'] at hpost2
  obtain ⟨hkp2, -⟩ := hpost2
  obtain ⟨sag, hsag, hag, -⟩ := hAgree kp2.private_key c.spkB.private_key
    kp2.public_key c.spkB.public_key hkp2 hspkB
  obtain ⟨bA, hbA⟩ := hAcctA
  obtain ⟨bB, hbB⟩ := hAcctB
  have hinit := (pqxdh.pqxdh_initiate_self_session P.rngInst P.cryptoRngInst
    { our_identity_key_pair := identityKeyPairOf c.ikA, our_ephemeral_key_pair := a.ekA
      their_identity_key := identityKeyOf c.ikB, their_signed_pre_key := c.spkB.public_key
      their_one_time_pre_key := c.opkB.map (·.public_key)
      their_ratchet_key := c.spkB.public_key, their_kyber_pre_key := kp.public_key
      self_session := false } bA a.r₁).trans hinit0
  have hacc := (pqxdh.pqxdh_accept_self_session
    { our_identity_key_pair := identityKeyPairOf c.ikB, our_signed_pre_key_pair := c.spkB
      our_one_time_pre_key_pair := c.opkB, our_kyber_pre_key_pair := kp
      their_identity_key := identityKeyOf c.ikA, their_ephemeral_key := a.ekA.public_key
      their_kyber_ciphertext := a.agreement.kyber_ciphertext, self_session := false } bB).trans
    hacc0
  obtain ⟨st, hst⟩ := ratchet.initialize_initiator_session_ok P.rngInst P.cryptoRngInst H hH
    (fun p h1 h2 => hInit p h1 h2)
    { our_identity_key_pair := identityKeyPairOf c.ikA, our_ephemeral_key_pair := a.ekA
      their_identity_key := identityKeyOf c.ikB, their_signed_pre_key := c.spkB.public_key
      their_one_time_pre_key := c.opkB.map (·.public_key)
      their_ratchet_key := c.spkB.public_key, their_kyber_pre_key := kp.public_key
      self_session := bA } hkA.root_key hkA.chain_key hkA.pqr_key a.agreement.kyber_ciphertext
    a.r' r3 kp2 sag hg2 hag hsag
  obtain ⟨st', hst'⟩ := ratchet.initialize_recipient_session_ok (fun p h1 h2 => hInit p h1 h2)
    { our_identity_key_pair := identityKeyPairOf c.ikB, our_signed_pre_key_pair := c.spkB
      our_one_time_pre_key_pair := c.opkB, our_kyber_pre_key_pair := kp
      their_identity_key := identityKeyOf c.ikA, their_ephemeral_key := a.ekA.public_key
      their_kyber_ciphertext := a.agreement.kyber_ciphertext, self_session := bB }
    c.spkB hkB.root_key hkB.chain_key hkB.pqr_key
  have hstartA : session_core.start_initiator_session P.rngInst P.cryptoRngInst c.addrA c.addrB
      (identityKeyOf c.ikB) (identityKeyPairOf c.ikA) a.ekA c.spkB.public_key kp.public_key
      (honestBundle c kp σ₁ σ₂) a.r₁ = .ok (.Ok st, r3) := by
    rw [session_core.start_initiator_session_eq]
    have hbA' : identity_key.IdentityKey.is_same_account (identityKeyPairOf c.ikA).identity_key
        c.addrA (identityKeyOf c.ikB) c.addrB = .ok bA := hbA
    dsimp only at hinit
    simp only [hbA', bind_ok, honestBundle, hinit]
    simpa using hst
  have hstartB : session_core.start_responder_session
      (honestMessage c (honestBundle c kp σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext) c.addrA
      c.addrB (identityKeyPairOf c.ikB) c.spkB c.opkB kp a.agreement.kyber_ciphertext =
      .ok (.Ok st') := by
    rw [session_core.start_responder_session_eq]
    have hbB' : identity_key.IdentityKey.is_same_account (identityKeyPairOf c.ikB).identity_key
        c.addrB (identityKeyOf c.ikA) c.addrA = .ok bB := hbB
    dsimp only at hacc
    simp only [honestMessage, hbB', bind_ok, hacc]
    simpa using hst'
  simp [hstartA, hstartB, liftResult_ok]

end

end Protocols.PQXDH
