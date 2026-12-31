/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness
import Protocols.PQXDH.Correctness

/-!
# Faithfulness checks for the restated Correctness headlines

All five Correctness headlines (two on the abstract model, three on the extracted code) are stated
over a setting record, assumption or contract records, and named probability terms. This file
checks that each of them says exactly what its earlier statement over explicit binders said. For
each headline `<name>`:

* `<name>_toLegacy` derives the earlier statement, word for word, from the statement of `<name>`
  taken as a hypothesis; `<name>_fromLegacy` derives the statement of `<name>` from the statement of
  `<name>_legacyForm` taken as a hypothesis. Neither uses `<name>` itself, and `example`s check by
  `rfl` that their types are exactly `type_of% @<name> → type_of% @<name>_legacyForm` and the
  converse.
* `<name>_legacyForm` repeats the earlier signature word for word and is obtained by applying
  `<name>_toLegacy` to `<name>`.
* The `*_unfold` lemmas show by `rfl` that every named probability term (`returnsKeysProb`,
  `jointAgreementProb`, `firstMessageDeliveredProb`) unfolds to the earlier expression.
* `#print axioms` guards: `<name>_toLegacy` and `<name>_fromLegacy` use no `sorryAx` and no
  `RustAx.subtle`, and `<name>_legacyForm` has exactly the axioms of `<name>`.
-/

/-! ## Abstract model -/

namespace Protocols.Models.PQXDHGen.Faithfulness

open OracleSpec OracleComp ENNReal

section Unfold

variable {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- The `CorrectnessSetting` assembled from the earlier explicit binders. -/
abbrev legacyCorrectnessSetting : CorrectnessSetting :=
  { t := t, ops := o, inputs := c, validEC := valid, validPQ := shape, goodBytes := good,
    validCT := cipher }

/-- The `FirstMessageSetting` assembled from the earlier explicit binders. -/
abbrev legacyFirstMessageSetting {Msg κ C : Type} [DecidableEq Msg] [SampleableType κ]
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C) (key : Keys t → κ) :
    FirstMessageSetting :=
  { toCorrectnessSetting := legacyCorrectnessSetting o c valid shape good cipher,
    Msg := Msg, Key := κ, Cipher := C, aead := ae, keyOf := key }

theorem returnsKeysProb_unfold :
    (legacyCorrectnessSetting o c valid shape good cipher).returnsKeysProb =
      Pr{let x ← honestRun o c}[x.isSome = true] := rfl

theorem jointAgreementProb_unfold :
    (legacyCorrectnessSetting o c valid shape good cipher).jointAgreementProb =
      Pr{let x ← honestRun o c}[joint x] := rfl

theorem firstMessageDeliveredProb_unfold {Msg κ C : Type} [DecidableEq Msg] [SampleableType κ]
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C) (key : Keys t → κ) (m : Msg) :
    (legacyFirstMessageSetting o c valid shape good cipher ae key).firstMessageDeliveredProb m =
      Pr{let x ← honestFirstMessageRun o ae key c m}[firstMessageDelivered m x] := rfl

end Unfold

/-- The earlier statement of `pqxdh_keyAgreement_correct`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_keyAgreement_correct_toLegacy (hNew : type_of% @pqxdh_keyAgreement_correct)
    {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop)
    (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1 ∧
      1 - δ ≤ Pr{let x ← honestRun o c}[joint x] :=
  hNew (legacyCorrectnessSetting o c valid shape good cipher)
    ⟨hPQ, hDraw, hSign, hAgree, hCanonical, hDerive, hFresh, hc, hDec, hδ⟩

section
variable {t : Types}

/-- The earlier statement of `pqxdh_keyAgreement_correct`, word for word, obtained from the
headline. -/
theorem pqxdh_keyAgreement_correct_legacyForm (o : Ops t) (c : Inputs t) (valid : EC t → Prop)
    (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1 ∧
      1 - δ ≤ Pr{let x ← honestRun o c}[joint x] :=
  pqxdh_keyAgreement_correct_toLegacy @pqxdh_keyAgreement_correct o c valid shape good cipher hPQ
      hDraw hSign hAgree hCanonical hDerive hFresh hc hDec δ hδ

end

/-- The new statement of `pqxdh_keyAgreement_correct`, derived from the earlier one. -/
theorem pqxdh_keyAgreement_correct_fromLegacy
    (hLegacy : type_of% @pqxdh_keyAgreement_correct_legacyForm)
    (S : CorrectnessSetting) {δ_kem : ℝ≥0∞} (h : KeyAgreementAssumptions S δ_kem) :
    S.returnsKeysProb = 1 ∧ 1 - δ_kem ≤ S.jointAgreementProb :=
  @hLegacy S.t S.ops S.inputs S.validEC S.validPQ S.goodBytes S.validCT
    h.pqShape h.aliceDrawValid h.signValid h.agreeSymm h.pubCanonical h.deriveReturns
    h.freshNoReuse h.honestInputs h.decapsReturns δ_kem h.kemDeltaCorrect

example : type_of% @pqxdh_keyAgreement_correct_toLegacy =
    (type_of% @pqxdh_keyAgreement_correct →
      type_of% @pqxdh_keyAgreement_correct_legacyForm) := rfl

example : type_of% @pqxdh_keyAgreement_correct_fromLegacy =
    (type_of% @pqxdh_keyAgreement_correct_legacyForm →
      type_of% @pqxdh_keyAgreement_correct) := rfl

/-- The earlier statement of `pqxdh_correct`, word for word, derived from the new statement taken as
the hypothesis `hNew`. -/
theorem pqxdh_correct_toLegacy (hNew : type_of% @pqxdh_correct)
    {t : Types} {Msg κ C : Type} [DecidableEq Msg] [SampleableType κ] (o : Ops t) (c : Inputs t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (hAead : AEAD.PerfectlyCorrect ae) (key : Keys t → κ) (m : Msg)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    1 - δ ≤ Pr{let x ← honestFirstMessageRun o ae key c m}[firstMessageDelivered m x] :=
  hNew (legacyFirstMessageSetting o c valid shape good cipher ae key)
    ⟨hPQ, hDraw, hSign, hAgree, hCanonical, hDerive, hFresh, hc, hAead, hδ⟩ m

section
variable {t : Types} {Msg κ C : Type}

/-- The earlier statement of `pqxdh_correct`, word for word, obtained from the headline. -/
theorem pqxdh_correct_legacyForm [DecidableEq Msg] [SampleableType κ] (o : Ops t) (c : Inputs t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (hAead : AEAD.PerfectlyCorrect ae) (key : Keys t → κ) (m : Msg)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    1 - δ ≤ Pr{let x ← honestFirstMessageRun o ae key c m}[firstMessageDelivered m x] :=
  pqxdh_correct_toLegacy @pqxdh_correct o c valid shape good cipher hPQ hDraw hSign hAgree
      hCanonical hDerive hFresh hc ae hAead key m δ hδ

end

/-- The new statement of `pqxdh_correct`, derived from the earlier one. -/
theorem pqxdh_correct_fromLegacy (hLegacy : type_of% @pqxdh_correct_legacyForm)
    (S : FirstMessageSetting) {δ_kem : ℝ≥0∞} (h : FirstMessageAssumptions S δ_kem) (m : S.Msg) :
    1 - δ_kem ≤ S.firstMessageDeliveredProb m :=
  @hLegacy S.t S.Msg S.Key S.Cipher S.decMsg S.sampleKey S.ops S.inputs S.validEC
    S.validPQ S.goodBytes S.validCT h.pqShape h.aliceDrawValid h.signValid h.agreeSymm
    h.pubCanonical h.deriveReturns h.freshNoReuse h.honestInputs S.aead h.aeadCorrect
    S.keyOf m δ_kem h.kemDeltaCorrect

example : type_of% @pqxdh_correct_toLegacy =
    (type_of% @pqxdh_correct →
      type_of% @pqxdh_correct_legacyForm) := rfl

example : type_of% @pqxdh_correct_fromLegacy =
    (type_of% @pqxdh_correct_legacyForm →
      type_of% @pqxdh_correct) := rfl

end Protocols.Models.PQXDHGen.Faithfulness

/-! ## Extracted code -/

namespace Protocols.PQXDH.Faithfulness

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

section Unfold

open libsignal_protocol.state in
/-- The `CorrectnessCodeSetting` assembled from the earlier explicit binders. -/
abbrev legacyCorrectnessCodeSetting {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) :
    CorrectnessCodeSetting :=
  { Rand := Rand, Msg := Msg, C := C, IdC := IdC, IdK := IdK, params := P, inputs := c,
    tsS := tsS, tsK := tsK }

open libsignal_protocol.state in
/-- The `LibsignalCorrectnessSetting` assembled from the earlier explicit binders. -/
abbrev legacyLibsignalCorrectnessSetting {Rand IdC IdK : Type}
    (md : MessageCipher.CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (MessageCipher.CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) :
    LibsignalCorrectnessSetting :=
  { Rand := Rand, IdC := IdC, IdK := IdK, cipherMeta := md, maxLen := maxLen, params := P₀,
    inputs := c, tsS := tsS, tsK := tsK }

open libsignal_protocol.state in
theorem returnsKeysProb_unfold {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) :
    (legacyCorrectnessCodeSetting P c tsS tsK).returnsKeysProb =
      rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} := rfl

open libsignal_protocol.state in
theorem jointAgreementProb_unfold {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) :
    (legacyCorrectnessCodeSetting P c tsS tsK).jointAgreementProb =
      rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := rfl

open libsignal_protocol.state in
theorem firstMessageDeliveredProb_unfold {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg) :
    (legacyCorrectnessCodeSetting P c tsS tsK).firstMessageDeliveredProb m =
      rustRuntime.evalDist (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} :=
  rfl

open libsignal_protocol.state in
theorem libsignalFirstMessageDeliveredProb_unfold {Rand IdC IdK : Type}
    (md : MessageCipher.CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (MessageCipher.CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : MessageCipher.CipherMsg maxLen) :
    (legacyLibsignalCorrectnessSetting md maxLen P₀ c tsS tsK).firstMessageDeliveredProb m =
      rustRuntime.evalDist
        (callerFirstMessageExp { P₀ with aead := MessageCipher.libsignalMessageCipher md maxLen }
          EntryPoints.extracted c tsS tsK m) {true} := rfl

end Unfold

/-! The statements of the code correctness headlines and of their earlier forms mention concrete
extracted types and functions. `#print axioms` on the conversions below lists those opaque
extraction declarations in addition to `propext`, `Classical.choice`, and `Quot.sound`, with
neither `sorryAx` nor `RustAx.subtle`. -/

open libsignal_protocol.state in
/-- The earlier statement of `pqxdh_keyAgreement_correct_extracted`, word for word, derived from the
new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_keyAgreement_correct_extracted_toLegacy
    (hNew : type_of% @pqxdh_keyAgreement_correct_extracted)
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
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
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} :=
  hNew (legacyCorrectnessCodeSetting P c tsS tsK)
    ⟨hX, hXA, hST, hSV, ⟨H, hH⟩, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEnc, hDec,
      hUuid, hPQ, ⟨Dom, hRng, hSigRng, hCoins⟩,
      ⟨hikA, hikB, hspkB, hopkB, hspkC, hopkC, hv, hAddrA, hAddrB⟩, hδ⟩

section
variable {Rand Msg C IdC IdK : Type}

open libsignal_protocol.state in
/-- The earlier statement of `pqxdh_keyAgreement_correct_extracted`, word for word, obtained from
the headline. -/
theorem pqxdh_keyAgreement_correct_extracted_legacyForm (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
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
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} :=
  pqxdh_keyAgreement_correct_extracted_toLegacy @pqxdh_keyAgreement_correct_extracted P c tsS tsK hX
      hXA hST hSV H hH hPkFrom hSkFrom hCtFrom hCtRef hEnc hDec hUuid hPQ Dom hRng hSigRng hCoins
      hikA hikB hspkB hopkB hspkC hopkC hv hAddrA hAddrB δ hδ

end

open libsignal_protocol.state in
/-- The new statement of `pqxdh_keyAgreement_correct_extracted`, derived from the earlier one. -/
theorem pqxdh_keyAgreement_correct_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_keyAgreement_correct_extracted_legacyForm)
    (C : CorrectnessCodeSetting) {δ_kem : ℝ≥0∞} (h : C.KeyAgreementContracts δ_kem) :
    C.returnsKeysProb = 1 ∧ 1 - δ_kem ≤ C.jointAgreementProb :=
by
  obtain ⟨H, hH⟩ := h.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := h.rng
  exact @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.params C.inputs C.tsS C.tsK
    h.x25519Secret h.x25519Agreement h.signTotal h.signVerify H hH h.pkFrom
    h.skFrom h.ctFrom h.ctRef h.encapsTotal h.decapsTotal h.uuid h.pqKeyShape
    Dom hRng hSigRng hCoins h.honest.ikAValid h.honest.ikBValid h.honest.spkBValid
    h.honest.opkBValid h.honest.spkBClamped h.honest.opkBClamped
    h.honest.versionValid h.honest.addrAFits h.honest.addrBFits δ_kem
    h.kyberDeltaCorrect

example : type_of% @pqxdh_keyAgreement_correct_extracted_toLegacy =
    (type_of% @pqxdh_keyAgreement_correct_extracted →
      type_of% @pqxdh_keyAgreement_correct_extracted_legacyForm) := rfl

example : type_of% @pqxdh_keyAgreement_correct_extracted_fromLegacy =
    (type_of% @pqxdh_keyAgreement_correct_extracted_legacyForm →
      type_of% @pqxdh_keyAgreement_correct_extracted) := rfl

open libsignal_protocol.state in
/-- The earlier statement of `pqxdh_correct_extracted_of_aead`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_correct_extracted_of_aead_toLegacy (hNew : type_of% @pqxdh_correct_extracted_of_aead)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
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
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} :=
  hNew (legacyCorrectnessCodeSetting P c tsS tsK)
    ⟨hX, hXA, hST, hSV, ⟨H, hH⟩, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEnc, hDec,
      hUuid, hPQ, ⟨Dom, hRng, hSigRng, hCoins⟩,
      ⟨hikA, hikB, hspkB, hopkB, hspkC, hopkC, hv, hAddrA, hAddrB⟩, hδ⟩ hAead m

section
variable {Rand Msg C IdC IdK : Type}

open libsignal_protocol.state in
/-- The earlier statement of `pqxdh_correct_extracted_of_aead`, word for word, obtained from the
headline. -/
theorem pqxdh_correct_extracted_of_aead_legacyForm [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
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
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} :=
  pqxdh_correct_extracted_of_aead_toLegacy @pqxdh_correct_extracted_of_aead P c tsS tsK m hX hXA hST
      hSV H hH hPkFrom hSkFrom hCtFrom hCtRef hEnc hDec hUuid hPQ Dom hRng hSigRng hCoins hikA hikB
      hspkB hopkB hspkC hopkC hv hAddrA hAddrB hAead δ hδ

end

open libsignal_protocol.state in
/-- The new statement of `pqxdh_correct_extracted_of_aead`, derived from the earlier one. -/
theorem pqxdh_correct_extracted_of_aead_fromLegacy
    (hLegacy : type_of% @pqxdh_correct_extracted_of_aead_legacyForm)
    (C : CorrectnessCodeSetting) [DecidableEq C.Msg] {δ_kem : ℝ≥0∞}
    (h : C.KeyAgreementContracts δ_kem) (hAead : AEAD.PerfectlyCorrect C.params.aead)
    (m : C.Msg) :
    1 - δ_kem ≤ C.firstMessageDeliveredProb m :=
by
  obtain ⟨H, hH⟩ := h.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := h.rng
  exact @hLegacy C.Rand C.Msg C.C C.IdC C.IdK _ C.params C.inputs C.tsS C.tsK m
    h.x25519Secret h.x25519Agreement h.signTotal h.signVerify H hH h.pkFrom
    h.skFrom h.ctFrom h.ctRef h.encapsTotal h.decapsTotal h.uuid h.pqKeyShape
    Dom hRng hSigRng hCoins h.honest.ikAValid h.honest.ikBValid
    h.honest.spkBValid h.honest.opkBValid h.honest.spkBClamped
    h.honest.opkBClamped h.honest.versionValid h.honest.addrAFits
    h.honest.addrBFits hAead δ_kem h.kyberDeltaCorrect

example : type_of% @pqxdh_correct_extracted_of_aead_toLegacy =
    (type_of% @pqxdh_correct_extracted_of_aead →
      type_of% @pqxdh_correct_extracted_of_aead_legacyForm) := rfl

example : type_of% @pqxdh_correct_extracted_of_aead_fromLegacy =
    (type_of% @pqxdh_correct_extracted_of_aead_legacyForm →
      type_of% @pqxdh_correct_extracted_of_aead) := rfl

open libsignal_protocol.state in
/-- The earlier statement of `pqxdh_correct_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_correct_extracted_toLegacy (hNew : type_of% @pqxdh_correct_extracted)
    {Rand IdC IdK : Type}
    (md : MessageCipher.CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (MessageCipher.CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : MessageCipher.CipherMsg maxLen)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hSha : Sha512PartsTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hAes : MessageCipher.Aes256CbcContract)
    (hHmac : MessageCipher.HmacSha256PartsContract H)
    (hDom : MessageCipher.CipherDomain md maxLen)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P₀.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P₀.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P₀.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P₀.coins, Dom r)
    (hDraws : CoinsDrawsUniform P₀)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (δ : NNReal) (hδ : LibcruxKyberDeltaCorrect P₀ δ) :
    1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist
      (callerFirstMessageExp { P₀ with aead := MessageCipher.libsignalMessageCipher md maxLen }
        EntryPoints.extracted c tsS tsK m) {true} :=
  hNew (legacyLibsignalCorrectnessSetting md maxLen P₀ c tsS tsK)
    ⟨hX, hXA, hSha, ⟨H, hH, hHmac⟩, hAes, hDom, hPkFrom, hSkFrom, hCtFrom, hCtRef,
      hCtRT, hEnc, hDec, hUuid, hPQ, ⟨Dom, hRng, hSigRng, hCoins⟩, hDraws,
      ⟨hikA, hikB, hspkB, hopkB, hspkC, hopkC, hv, hAddrA, hAddrB⟩, hδ⟩ m

section
variable {Rand Msg C IdC IdK : Type}

open libsignal_protocol.state in
/-- The earlier statement of `pqxdh_correct_extracted`, word for word, obtained from the headline.
-/
theorem pqxdh_correct_extracted_legacyForm
    (md : MessageCipher.CipherMeta) (maxLen : ℕ)
    (P₀ : Params Rand (MessageCipher.CipherMsg maxLen) (Option protocol.SignalMessage) IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : MessageCipher.CipherMsg maxLen)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hSha : Sha512PartsTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hAes : MessageCipher.Aes256CbcContract)
    (hHmac : MessageCipher.HmacSha256PartsContract H)
    (hDom : MessageCipher.CipherDomain md maxLen)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P₀.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P₀.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P₀.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P₀.coins, Dom r)
    (hDraws : CoinsDrawsUniform P₀)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (δ : NNReal) (hδ : LibcruxKyberDeltaCorrect P₀ δ) :
    1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist
      (callerFirstMessageExp { P₀ with aead := MessageCipher.libsignalMessageCipher md maxLen }
        EntryPoints.extracted c tsS tsK m) {true} :=
  pqxdh_correct_extracted_toLegacy @pqxdh_correct_extracted md maxLen P₀ c tsS tsK m hX hXA hSha H
      hH hAes hHmac hDom hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEnc hDec hUuid hPQ Dom hRng hSigRng
      hCoins hDraws hikA hikB hspkB hopkB hspkC hopkC hv hAddrA hAddrB δ hδ

end

open libsignal_protocol.state in
/-- The new statement of `pqxdh_correct_extracted`, derived from the earlier one. -/
theorem pqxdh_correct_extracted_fromLegacy (hLegacy : type_of% @pqxdh_correct_extracted_legacyForm)
    (C : LibsignalCorrectnessSetting) {δ_kem : NNReal} (h : C.Contracts δ_kem)
    (m : MessageCipher.CipherMsg C.maxLen) :
    1 - (δ_kem : ℝ≥0∞) ≤ C.firstMessageDeliveredProb m :=
by
  obtain ⟨H, hH, hHmac⟩ := h.crypto
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := h.rng
  exact @hLegacy C.Rand C.IdC C.IdK C.cipherMeta C.maxLen C.params C.inputs
    C.tsS C.tsK m h.x25519Secret h.x25519Agreement h.sha512 H hH h.aesCbc hHmac
    h.cipherDomain h.pkFrom h.skFrom h.ctFrom h.ctRef h.ctRoundTrip h.encapsTotal
    h.decapsTotal h.uuid h.pqKeyShape Dom hRng hSigRng hCoins h.drawsUniform
    h.honest.ikAValid h.honest.ikBValid h.honest.spkBValid h.honest.opkBValid
    h.honest.spkBClamped h.honest.opkBClamped h.honest.versionValid
    h.honest.addrAFits h.honest.addrBFits δ_kem h.deltaCorrect

example : type_of% @pqxdh_correct_extracted_toLegacy =
    (type_of% @pqxdh_correct_extracted →
      type_of% @pqxdh_correct_extracted_legacyForm) := rfl

example : type_of% @pqxdh_correct_extracted_fromLegacy =
    (type_of% @pqxdh_correct_extracted_legacyForm →
      type_of% @pqxdh_correct_extracted) := rfl

end Protocols.PQXDH.Faithfulness

/-! ## Axiom guards -/

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_keyAgreement_correct_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_keyAgreement_correct_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_keyAgreement_correct_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_keyAgreement_correct_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_keyAgreement_correct_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_keyAgreement_correct_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_correct_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_correct_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_correct_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_correct_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_correct_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_correct_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_keyAgreement_correct_extracted_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_keyAgreement_correct_extracted_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_keyAgreement_correct_extracted_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_keyAgreement_correct_extracted_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_keyAgreement_correct_extracted_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_keyAgreement_correct_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_of_aead_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_of_aead_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_of_aead_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_of_aead_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_of_aead_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_of_aead_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 aes_cbc.aes_256_cbc_decrypt,
 aes_cbc.aes_256_cbc_encrypt,
 crypto.hkdf_sha256,
 crypto.hmac_sha256_parts,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U8.Insts.CoreConvertFromDeviceId.from,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_correct_extracted_fromLegacy
