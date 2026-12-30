/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import ProtocolsTest.Models.PQXDH.SharedHopsFixtures
import ProtocolsTest.Models.PQXDHGen.KemRenameFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures

/-!
# Axiom checks for UAKE scores, honest relay, legacy signature hop, and KEM rename

This file locks the axiom closures of every new headline theorem and every fixture theorem in the
UAKE family, separating closed zero-`sorryAx` results from deferred lemmas and proved corollaries
that transitively inherit `sorryAx`:

1. **Closed zero-`sorryAx` headlines** (standard axioms only): the 12 UAKE score/bias identities
   in `AKE/UAKE/Scores.lean`, all 11 AEAD score/monadic-game theorems in `AEAD/Scores.lean`,
   `AKE.UAKE.honestRelay_within`, the 4 structural honest-relay lemmas in
   `PQXDHGen/Security/HonestRelay.lean`, `Protocols.Models.PQXDH.sigForgeProb_le_sig`, and all 6
   renamed `PQXDHGen` KEM theorems.
2. **Deferred lemmas and proved corollaries transitively inheriting deferred `sorryAx`** (tracked
   explicitly via `#guard_msgs`):
   - `AKE.UAKE.sessionAdvantage_le_max_signed_flip` (deferred) and its proved corollaries
     `advantage_le_max_signed_flip` and `partneredAdvantage_le_max_signed_flip` (which have proof
     bodies over it and therefore inherit `sorryAx`);
   - `challengeSession_honestRelay_eq_runHonest`, `honestRelay_isPingPong`,
     `honestRelay_advantage_eq_zero`, and `uakeInitiator_honestRelay_partneredAdvantage_eq_zero`
     (deferred), together with the proved corollaries
     `honestRelay_reproduces_{agreementExp,honestCompletionExp,correctExp}` and
     `uakeInitiator_honestRelay_eq_runHonest` (inheriting `sorryAx` from
     `challengeSession_honestRelay_eq_runHonest`);
   - `Protocols.Models.PQXDH.sigAdversary_within` (deferred) and its proved corollary
     `sigForgeProb_le_sig_within` (inheriting `sorryAx` from `sigAdversary_within`).
3. **Fixture theorems**: every fixture theorem in `ScoreFixtures`, `HonestRelayFixtures`,
   `SharedHopsFixtures`, and `KemRenameFixtures` depends on standard axioms only (zero `sorryAx`).
-/

open ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE

/-! ## UAKE score and advantage theorems -/

/--
info: 'AKE.UAKE.prWin_add_prLoss_add_prFail' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.prWin_add_prLoss_add_prFail

/--
info: 'AKE.UAKE.prWin_toReal_add_prLoss_toReal_add_prFail_toReal' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.prWin_toReal_add_prLoss_toReal_add_prFail_toReal

/--
info: 'AKE.UAKE.abs_boolBias_sub_two_mul_absDiff_half_le_prFail' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.abs_boolBias_sub_two_mul_absDiff_half_le_prFail

/--
info: 'AKE.UAKE.boolBias_toReal_eq_two_mul_absDiff_half' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.boolBias_toReal_eq_two_mul_absDiff_half

/--
info: 'AKE.UAKE.signedAdvantage_le_advantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.signedAdvantage_le_advantage

/--
info: 'AKE.UAKE.signedPartneredAdvantage_le_partneredAdvantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.signedPartneredAdvantage_le_partneredAdvantage

/--
info: 'AKE.UAKE.signedSessionAdvantage_le_sessionAdvantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.signedSessionAdvantage_le_sessionAdvantage

/--
info: 'AKE.UAKE.Adversary.Within.flip' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.Adversary.Within.flip

/--
info: 'AKE.UAKE.boolBiasAdvantage_eq_two_mul_advantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.boolBiasAdvantage_eq_two_mul_advantage

/--
info: 'AKE.UAKE.partneredBoolBiasAdvantage_eq_two_mul_partneredAdvantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.partneredBoolBiasAdvantage_eq_two_mul_partneredAdvantage

/--
info: 'AKE.UAKE.sessionBoolBiasAdvantage_eq_two_mul_sessionAdvantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.sessionBoolBiasAdvantage_eq_two_mul_sessionAdvantage

/--
info: 'AKE.UAKE.distAdvantage_eq_boolBiasAdvantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.distAdvantage_eq_boolBiasAdvantage

/-! ### Signed-flip reduction (deferred lemma and proved corollaries inheriting its `sorryAx`) -/

/--
info: 'AKE.UAKE.sessionAdvantage_le_max_signed_flip' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.sessionAdvantage_le_max_signed_flip

-- Proved corollaries in `Scores.lean` whose proof bodies call `sessionAdvantage_le_max_signed_flip`
-- and therefore transitively inherit `sorryAx`.
/--
info: 'AKE.UAKE.advantage_le_max_signed_flip' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.advantage_le_max_signed_flip

/--
info: 'AKE.UAKE.partneredAdvantage_le_max_signed_flip' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.partneredAdvantage_le_max_signed_flip

/-! ## AEAD score and monadic game theorems -/

/--
info: 'AEAD.IND_CPA_BoolBiasAdvantage_eq_two_mul_IND_CPA_Advantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_BoolBiasAdvantage_eq_two_mul_IND_CPA_Advantage

/--
info: 'AEAD.IND_CPA_DistAdvantage_eq_two_mul_IND_CPA_Advantage' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_DistAdvantage_eq_two_mul_IND_CPA_Advantage

/--
info: 'AEAD.IND_CPA_Advantage_eq_max_signed_flip' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_Advantage_eq_max_signed_flip

/--
info: 'AEAD.IND_CPA_BoolBiasAdvantageM_eq_two_mul' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_BoolBiasAdvantageM_eq_two_mul

/--
info: 'AEAD.IND_CPA_GameM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_GameM_probComp

/--
info: 'AEAD.IND_CPA_AdvantageM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_AdvantageM_probComp

/--
info: 'AEAD.IND_CPA_BoolBiasAdvantageM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.IND_CPA_BoolBiasAdvantageM_probComp

/--
info: 'AEAD.INT_CTXT_GameM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.INT_CTXT_GameM_probComp

/--
info: 'AEAD.INT_CTXT_AdvantageM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.INT_CTXT_AdvantageM_probComp

/--
info: 'AEAD.INT_CTXT_D_GameM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.INT_CTXT_D_GameM_probComp

/--
info: 'AEAD.INT_CTXT_D_AdvantageM_probComp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AEAD.INT_CTXT_D_AdvantageM_probComp

/-! ## Generic and PQXDHGen honest-relay theorems -/

/--
info: 'AKE.UAKE.honestRelay_within' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.honestRelay_within

/-! ### Generic honest-relay deferred lemmas and proved corollaries inheriting `sorryAx` -/

-- Directly deferred: `challengeSession_honestRelay_eq_runHonest`, `honestRelay_isPingPong`,
-- `honestRelay_advantage_eq_zero`. Proved corollaries transitively inheriting `sorryAx` from
-- `challengeSession_honestRelay_eq_runHonest`: the three `honestRelay_reproduces_*` theorems.
/--
info: 'AKE.UAKE.challengeSession_honestRelay_eq_runHonest' depends on axioms:
 [propext, sorryAx]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.challengeSession_honestRelay_eq_runHonest

/--
info: 'AKE.UAKE.honestRelay_reproduces_agreementExp' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.honestRelay_reproduces_agreementExp

/--
info: 'AKE.UAKE.honestRelay_reproduces_honestCompletionExp' depends on axioms:
 [propext, sorryAx, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.honestRelay_reproduces_honestCompletionExp

/--
info: 'AKE.UAKE.honestRelay_reproduces_correctExp' depends on axioms:
 [propext, sorryAx, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.honestRelay_reproduces_correctExp

/--
info: 'AKE.UAKE.honestRelay_isPingPong' depends on axioms: [propext, sorryAx]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.honestRelay_isPingPong

/--
info: 'AKE.UAKE.honestRelay_advantage_eq_zero' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.honestRelay_advantage_eq_zero

/--
info: 'Protocols.Models.PQXDHGen.UAKE.initiator_outputsOnlyAtCompletion' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.initiator_outputsOnlyAtCompletion

/--
info: 'Protocols.Models.PQXDHGen.UAKE.recipient_outputsOnlyAtCompletion' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.recipient_outputsOnlyAtCompletion

/--
info: 'Protocols.Models.PQXDHGen.UAKE.uakeInitiator_atMostOneOpens' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.uakeInitiator_atMostOneOpens

/--
info: 'Protocols.Models.PQXDHGen.UAKE.uakeInitiator_tSpeaksLastHonest' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.uakeInitiator_tSpeaksLastHonest

-- `uakeInitiator_honestRelay_eq_runHonest` is a proved corollary inheriting `sorryAx` from
-- `challengeSession_honestRelay_eq_runHonest`;
-- `uakeInitiator_honestRelay_partneredAdvantage_eq_zero` is directly deferred.
/--
info: 'Protocols.Models.PQXDHGen.UAKE.uakeInitiator_honestRelay_eq_runHonest' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.uakeInitiator_honestRelay_eq_runHonest

/--
info: 'Protocols.Models.PQXDHGen.UAKE.uakeInitiator_honestRelay_partneredAdvantage_eq_zero' depends
 on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.uakeInitiator_honestRelay_partneredAdvantage_eq_zero

/-! ## Legacy signature hop replacement and KEM rename headlines -/

/--
info: 'Protocols.Models.PQXDH.sigForgeProb_le_sig' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.sigForgeProb_le_sig

-- `sigAdversary_within` is directly deferred; `sigForgeProb_le_sig_within` is a proved corollary
-- transitively inheriting `sorryAx` from `sigAdversary_within`.
/--
info: 'Protocols.Models.PQXDH.sigAdversary_within' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.sigAdversary_within

/--
info: 'Protocols.Models.PQXDH.sigForgeProb_le_sig_within' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.sigForgeProb_le_sig_within

/--
info: 'Protocols.Models.PQXDHGen.pqxdh_secure_kem' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.pqxdh_secure_kem

/--
info: 'Protocols.Models.PQXDHGen.UAKE.uakeInitiator_secure_kem' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.uakeInitiator_secure_kem

/--
info: 'Protocols.Models.PQXDHGen.UAKE.badProb_kem_le' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.badProb_kem_le

/--
info: 'Protocols.Models.PQXDHGen.UAKE.forgeGood_le_kem' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.forgeGood_le_kem

/--
info: 'Protocols.Models.PQXDHGen.UAKE.indistGood_le_kem' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.indistGood_le_kem

/--
info: 'Protocols.Models.PQXDHGen.UAKE.toy_kemReqs' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.toy_kemReqs

/-! ## Fixture theorems (all zero `sorryAx`) -/

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.allFaultUAKE_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.allFaultUAKE_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.halfFaultForgeUAKE_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.halfFaultForgeUAKE_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.halfFaultCoinUAKE_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.halfFaultCoinUAKE_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.totalCoinUAKE_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.totalCoinUAKE_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.allFaultAEAD_cpa_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.allFaultAEAD_cpa_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.allFaultAEAD_ctxt_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.allFaultAEAD_ctxt_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.allFaultAEAD_ctxtD_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.allFaultAEAD_ctxtD_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.halfFaultLeakAEAD_cpa_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.halfFaultLeakAEAD_cpa_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.halfFaultLeakAEAD_ctxt_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.halfFaultLeakAEAD_ctxt_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.halfFaultLeakAEAD_ctxtD_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.halfFaultLeakAEAD_ctxtD_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.otpAEAD_scores'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.otpAEAD_scores

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures.forgeryFlipUAKE_strict'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScoreFixtures.forgeryFlipUAKE_strict

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.threeRoundToy_wellFormed'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.threeRoundToy_wellFormed

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.threeRoundToy_atMostOneOpens'
 depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.threeRoundToy_atMostOneOpens

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.threeRoundToy_tSpeaksLastHonest'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.threeRoundToy_tSpeaksLastHonest

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.threeRoundToy_honest_exps_eq_one'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.threeRoundToy_honest_exps_eq_one

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.threeRoundToy_relayRun_eq_runHonest'
 depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.threeRoundToy_relayRun_eq_runHonest

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.threeRoundToy_honestRelay_pingPong_and_zero_advantage'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.threeRoundToy_honestRelay_pingPong_and_zero_advantage

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.toyScheme_fuel_zero_regression'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.toyScheme_fuel_zero_regression

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.rejectingToy_relayRun_eq_runHonest'
 depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.rejectingToy_relayRun_eq_runHonest

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.finishingToy_relayRun_eq_runHonest'
 depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.finishingToy_relayRun_eq_runHonest

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.toyScheme_honestRelay_within'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.toyScheme_honestRelay_within

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.toyScheme_honestRelay_completes'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.toyScheme_honestRelay_completes

/--
info: 'ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures.toyScheme_honestRelay_partneredAdvantage_zero'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HonestRelayFixtures.toyScheme_honestRelay_partneredAdvantage_zero

/--
info: 'ProtocolsTest.Models.PQXDH.SharedHopsFixtures.old_sigForgeProb_le_sig_from_new'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDH.SharedHopsFixtures.old_sigForgeProb_le_sig_from_new

/--
info: 'ProtocolsTest.Models.PQXDH.SharedHopsFixtures.toyLegacy_verifyDet'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDH.SharedHopsFixtures.toyLegacy_verifyDet

/--
info: 'ProtocolsTest.Models.PQXDH.SharedHopsFixtures.toyLegacy_rhs_lt_half'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDH.SharedHopsFixtures.toyLegacy_rhs_lt_half

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_pqxdh_secure_pq'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_pqxdh_secure_pq

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_uakeInitiator_secure_pq'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_uakeInitiator_secure_pq

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_badProb_pq_le'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_badProb_pq_le

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_forgeGood_le_pq'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_forgeGood_le_pq

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_indistGood_le_pq'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_indistGood_le_pq

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_toy_pqReqs'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.derive_old_toy_pqReqs

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.kemReqs_pqReqs_compat'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.kemReqs_pqReqs_compat

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.kemReqs_record_literal'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.kemReqs_record_literal

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.notion_kem_pq_compat'
 does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.notion_kem_pq_compat

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.toy_kem_rhs_eq_zero_lt_half'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.toy_kem_rhs_eq_zero_lt_half

/--
info: 'ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.toy_kem_rhs_lt_half'
 depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProtocolsTest.Models.PQXDHGen.KemRenameFixtures.toy_kem_rhs_lt_half
