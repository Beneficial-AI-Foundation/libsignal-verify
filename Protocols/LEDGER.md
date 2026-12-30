# Ledger

The admitted lemmas, stubs, contracts and pins of the `Protocols` library. CI checks the pins and
the admission counts of the State table. The command is at the end.

## State

| Item | Value |
| --- | --- |
| Date | 2026-12-30 |
| Lean | v4.36.0 |
| Mathlib | fc4f59e5 (v4.36.0) |
| VCVio | 8781becf |
| Aeneas | 8f6243d3ebd35d22a4d06eadd46f1eea34b089c5 |
| EllipticCurve | 17946d26 |
| curve25519-dalek | 0040d7b0 |
| `sorry` or `sorryAx` under `Protocols/` | 100 |
| `sorry` or `sorryAx` under `ProtocolsTest/` | 0 |
| `sorry` or `sorryAx` under `rust/Libsignal/` | 6 |
| `axiom`, `native_decide`, `set_option` under `Protocols/` and `ProtocolsTest/` | 4 |

*(All 4 entries in the final row are `set_option maxHeartbeats ... in` directives in
`ProtocolsTest/PQXDH/FGFixtures.lean`; there are `0` `axiom` and `0` `native_decide` occurrences
under `Protocols/` and `ProtocolsTest/`.)*

## Axiom closures

This ledger does not record axiom closures. A `#guard_msgs` check on `#print axioms`, or a
`guard_axioms` check against a named set of `ProtocolsTest/AxiomSets.lean`, freezes each closure,
and `lake build` fails when one changes. The checks do not restate the statements: the
`Correctness.lean` and `Security.lean` files of each protocol folder hold the headline statements.
The checks are in:

- `ProtocolsTest/Models/PQXDH/Axioms.lean`: the four endpoint theorems of the abstract model, the
  perfect correctness and the well-formedness of the initiator and of the recipient;
- `ProtocolsTest/Models/PQXDHGen/CorrectnessAxioms.lean`: the three headline correctness statements
  of the model with fallible primitives, `pqxdh_keyAgreement_correct`, `honest_firstMessageSent` and
  `pqxdh_correct`, and `honestRun_ad`, each of whose closures is the three standard axioms;
- `ProtocolsTest/PQXDH/CorrectnessAxioms.lean`: the five headline correctness statements of
  `Protocols/PQXDH/Correctness.lean`; the statements and definitions whose closures the sections
  "Prekey records in Bob's stores" and "The first message on the extracted callers' steps" below
  describe; Alice's step `aliceStep_ok`, whose closure is `aliceStepAxioms`; and the proofs of
  `KyberEncapsBadLength`, `KyberEncapsBackend` and `KyberDecaps` from the contracts on
  `libcrux-ml-kem` (`kyberEncapsBadLength_of_libcrux`, `kyberEncapsBackend_of_libcrux`,
  `kyberDecaps_of_libcrux`); the return of the account check, `isSameAccount_returns`; and the proofs
  of the curve25519 contracts from the two contracts on x25519-dalek and upstream
  `dalek-cryptography/curve25519-dalek`, `clampIntegerContract`, `agreementDerived_of_contracts`,
  `agreementTotal_of_contracts`, `torsionFreeTotal` and `derivedCanonical_of_contracts`. Each check is
  against a named set of `ProtocolsTest/AxiomSets.lean`, except those of `storesRep`,
  `honestRecordWitness`, the three Kyber proofs, the account check and the five curve25519 proofs,
  which are `#guard_msgs` checks;
- `ProtocolsTest/PQXDH/FullAxioms.lean`: the statements of the Full realization on the core entry
  points whose closures `Protocols/CONTRACTS.md` describes (section 9), `coreReturnsKeys_extracted`,
  `jointKeyAgreement_extracted`, the two wrapper agreement statements and `fullExp_noLostMass`, and the
  definitions `CoreContracts`, `SignatureContracts`, `PartialContracts`, `GenerateTotal` and
  `KyberDeltaCorrectAfterGenerate`;
- `rust/Libsignal/Specs/Core/Curve.lean`: the serialization of a curve25519 public key, the equation
  on `PrivateKey::public_key`, and the equation on `KeyPair::generate` with its right-hand side
  `readClampDerive`;
- `rust/Libsignal/Specs/Protocol/Kem.lean`: the serialization and the clone of a Kyber key and the
  serialization and deserialization of a Kyber ciphertext;
- `rust/Libsignal/Specs/Protocol/Pqxdh.lean`: the extracted `pqxdh_initiate` and `pqxdh_accept`;
- `rust/Libsignal/Specs/Protocol/SessionCore.lean`: the specifications of the items of
  `session_core.rs`, among them `start_initiator_session_eq` and `start_responder_session_eq`;
- `rust/Libsignal/Specs/Protocol/Ratchet.lean`: `spqr_chain_params_ok`,
  `initialize_recipient_session_ok` and `initialize_initiator_session_ok`;
- `rust/Libsignal/Specs/Protocol/Ratchet/Keys.lean`: `RootKey.create_chain_ok`;
- `rust/Libsignal/Specs/Protocol/State.lean`: the three round trips of the prekey records
  (`signedPreKeyRecord_key_pair_new`, `kyberPreKeyRecord_key_pair_new` and
  `preKeyRecord_key_pair_new`), the record instances `signedRecordInst` and `kyberRecordInst`, and
  `ECKeyPairClamped`;
- `rust/Libsignal/Specs/Protocol/State/Session.lean`: the specifications of the items of
  `state/session.rs`, among them `SessionState.new_ok`, `add_receiver_chain_ok` and
  `set_sender_chain_ok`;
- `rust/Libsignal/Specs/Subtle.lean`: the model of `ConstantTimeEq` for `i32` with its two lemmas,
  and the comparison of byte slices, `Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice`;
- `ProtocolsTest/PQXDH/FaultFixtures.lean`: the three fault fixtures `alwaysPanic_fails`,
  `alwaysError_fails` and `alwaysDiverge_fails`. The file has no summary, and its checks are at its end;
- `ProtocolsTest/PQXDH/CallerFaultFixtures.lean`: every theorem of the file that is not private,
  among them the fault fixtures of the callers' steps and of the set-up, the fixtures on the exact
  errors of the two steps, `rngTotal_witness`, and the fixtures of the step statements, of the
  code's instance and of the set-up; and the four definitions `unitCore`, `constantMac`,
  `fixturePQ` and `drawFaultParams`. The file has no summary, and its checks are at its end;
- `ProtocolsTest/PQXDH/RecordFixtures.lean`: the three fixtures on Bob's step with prekey records,
  `bobStep_signed31`, `bobStep_kyberBadTag` and `exists_valid_clamped`. The file has no summary, and
  its checks are at its end;
- `ProtocolsTest/PQXDH/SecurityAxioms.lean`: the four headline security theorems and the two ε-form
  corollaries. `Protocols.Models.PQXDHGen.pqxdh_secure_dh` and
  `Protocols.Models.PQXDHGen.pqxdh_secure_kem` (with `@[deprecated]` alias `pqxdh_secure_pq`) have
  closures consisting of the three standard axioms only. `Protocols.PQXDH.pqxdh_secure_dh_extracted`,
  `Protocols.PQXDH.pqxdh_secure_kem_extracted`, `Protocols.PQXDH.pqxdh_secure_dh_eps_extracted`, and
  `Protocols.PQXDH.pqxdh_secure_kem_eps_extracted` have closures that also contain `sorryAx` from
  the deferred lemmas below. The statements themselves are not restated;
- `ProtocolsTest/PQXDH/X25519Vectors.lean`: the RFC 7748 test vectors on the extracted curve25519
  code, `toVector_literals`, `clamp_vector₁`, `clamp_vector₂`, `clamp_integer_vectors`,
  `X25519_vectors`, `alice_rfc7748`, `calculate_agreement_zero` and `is_torsion_free_vectors`. The
  file has no summary, and each check follows its theorem;
- `ProtocolsTest/Models/PQXDHGen/Fixtures.lean`: every theorem of the file that is not private, the
  fixtures of the model with fallible primitives and of the lift of
  `Protocols/Realization/FaultRefinement.lean`. The file has no summary, and its checks are at its
  end;
- `ProtocolsTest/ToVCVio/CryptoFoundations/AEADAxioms.lean`: the twelve lemmas listed under "AEAD lemmas"
  below, and `AEAD.perfectlyCorrect_iff`, whose closure is the three standard axioms;
- `ProtocolsTest/Models/PQXDHGen/FirstMessageFixtures.lean`: the eight fixtures of the first message of
  the model with fallible primitives. The file has no summary, and its checks are at its end;
- `ProtocolsTest/PQXDH/FirstMessageFixtures.lean`: the four fixtures of the first message on the
  extracted callers' steps, `callerFirstMessage_abort`, `callerFirstMessage_neverAgrees`,
  `callerFirstMessageSent_acceptDiv` and `callerFirstMessageSent_neverAgrees`. The file has no
  summary, and its checks are at its end;
- `ProtocolsTest/PQXDH/PremiseFixtures.lean`: every theorem and definition of the file that is not
  private, the fixtures of `AddressFitsInMemory` and of the extracted Kyber1024 wrappers and the
  generators `divergingRng` and `counterRng`. Its examples on `str::to_owned` and on address names
  have no names and no checks. The file has no summary, and its checks are at its end;
- `ProtocolsTest/PQXDH/C2Axioms.lean` and `ProtocolsTest/PQXDH/C2Fixtures.lean`: `#guard_msgs`
  checks for `Sha512PartsTotal`, `Protocols/PQXDH/XEdDSA.lean`, `Protocols/PQXDH/KemKeyGen.lean`,
  `Protocols/PQXDH/Security/PromotionFacts.lean`, the restated `_total` and `_extracted` headlines,
  and all named fixtures (`0 sorryAx` on every fixture theorem);
- `ProtocolsTest/PQXDH/AEADAxioms.lean` and `ProtocolsTest/PQXDH/AEADFixtures.lean`: `#guard_msgs`
  checks for `Protocols/PQXDH/MessageCipher/Contracts.lean`, `Protocols/PQXDH/MessageCipher.lean`,
  and all named fixtures (`0 sorryAx` on every fixture theorem and on
  `kyberDeltaAfterGenerate_of_libcrux`). In `ProtocolsTest/PQXDH/CorrectnessAxioms.lean`,
  `pqxdh_correct_extracted_of_aead` preserves the generic `0`-`sorryAx` theorem at exact closure
  `subtleRecordCallerStepsAxioms`, while the specialized `pqxdh_correct_extracted` over
  `libsignalMessageCipher` inherits `sorryAx` from three deferred lemmas: `signTotal_of_contracts`,
  `signVerify_of_contracts` (`Protocols/PQXDH/XEdDSA.lean`), and
  `libsignalMessageCipher_perfectlyCorrect` (`Protocols/PQXDH/MessageCipher.lean`);
- `ProtocolsTest/PQXDH/RNDAxioms.lean` and `ProtocolsTest/PQXDH/RNDFixtures.lean`: `#guard_msgs`
  checks for the proved core lemmas of `Protocols/Realization/ChoiceProbComp.lean`, all 14 named
  choice-mode RNG fixtures (`0 sorryAx` on every proved theorem and fixture), and the four deferred
  choice-mode lemmas;
- `ProtocolsTest/ToVCVio/CryptoFoundations/AKE/UAKE/UAKEAxioms.lean`: `#guard_msgs` checks for
  `AKE/UAKE/Scores.lean`, `AEAD/Scores.lean`, `AKE/UAKE/HonestRelay.lean`,
  `PQXDHGen/Security/HonestRelay.lean`, `SharedHops.lean`, the `KEMReqs`/`Notion.kem`/`pqxdh_secure_kem`
  rename, and all 38 named fixtures in `ScoreFixtures`, `HonestRelayFixtures`, `SharedHopsFixtures`,
  and `KemRenameFixtures` (`0 sorryAx` on every fixture and on every headline that reaches no
  deferred lemma; corollaries with proof bodies over deferred lemmas record their inherited
  `sorryAx`);
- `ProtocolsTest/PQXDH/BAKEAxioms.lean` and `ProtocolsTest/PQXDH/BAKEFixtures.lean`: `#guard_msgs`
  checks for the proved store/embedding lemmas (`0 sorryAx`), all BAKE model and code-side headlines,
  and all named BAKE fixtures (`0 sorryAx`);
- `ProtocolsTest/PQXDH/FGAxioms.lean` and `ProtocolsTest/PQXDH/FGFixtures.lean`: `#guard_msgs`
  checks for `KEMBinding` Theorems 3.6–3.8 (`0 sorryAx`), `keyToSlice_injective` and
  `code_aliceDrawSuccess` (`0 sorryAx`), all 17 named multi-session fixtures (`0 sorryAx`), and the
  model and code-side multi-session headlines;
- `ProtocolsTest/Libsignal/StepFixtures.lean`: `#guard_msgs` checks on 20 named fixtures (`0 sorryAx`)
  exercising all 32 migrated total-WP `@[step]` theorems across 27 proof files and 15 spec summaries
  under `rust/Libsignal/Specs/`;
- `rust/Libsignal/Specs/Protocol/State/Session/SessionRecord.lean` and
  `rust/Libsignal/Specs/Protocol/Protocol.lean`: `recall` and `#guard_msgs` checks for the session
  promotion and `SignalMessage` MAC specifications, alongside updated `Specs/Protocol/SessionCore.lean`
  and the 14 other spec summaries carrying migrated `@[step]` theorems.

The `sorryAx` in the closures of the Full realization, message-cipher, choice-mode RNG, UAKE,
multi-epoch prekey store (BAKE), and multi-session (FG) statements comes from the 106 deferred
proofs listed under "Admitted lemmas" below (`100` under `Protocols/`, `6` under `rust/Libsignal/`).
The two clamping
invariants and the eight statements of `Protocols.PQXDH` on the callers' steps with prekey records
are proved, and their closures have no `sorryAx`; see "Prekey records in Bob's stores"
below. The statements `honestRun_ad`, `honest_firstMessageSent` and `pqxdh_correct` of the model with
fallible primitives and `AEAD.perfectlyCorrect_iff` are proved, and none of their closures has `sorryAx`.
The statements `callerFirstMessageSent_extracted` and `pqxdh_correct_extracted_of_aead` on the
first message on the extracted callers' steps are proved too, and their closures have no `sorryAx`;
see "The first message on the extracted callers' steps" below. No fixture that an axiom check covers
has `sorryAx` in its closure. The eight fixtures of
`ProtocolsTest/Models/PQXDHGen/FirstMessageFixtures.lean` have the closure `standardAxioms`. The four
fixtures of `ProtocolsTest/PQXDH/FirstMessageFixtures.lean` have the closures of
`recordCallerRunAxioms` and `callerSendRunAxioms`.

## AEAD lemmas

The four integrity lemmas of `Protocols/ToVCVio/CryptoFoundations/AEAD.lean`, repaired and proved
(#31, #32, #33), with the two advantage equalities and the six query-bound lemmas of their reductions.
No PQXDH theorem uses them: the PQXDH security statements use `INT_CTXT_D_Advantage` directly.

The twelve lemmas are `AEAD.INT_CTXT_Advantage_le_INT_CTXT_VF_Advantage`,
`INT_CTXT_VF_Advantage_le_mul_INT_CTXT_Advantage`, `INT_CTXT_Advantage_le_INT_CTXT_D_Advantage`,
`INT_CTXT_D_Advantage_le_mul_INT_CTXT_Advantage`, `INT_CTXT_VF_Advantage_ctxtToVf`,
`INT_CTXT_D_Advantage_ctxtToDec`, `ctxtToVf_encBound`, `ctxtToVf_vfBound`, `ctxtToDec_encBound`,
`ctxtToDec_decBound`, `vfToCtxt_encBound` and `decToCtxt_encBound`. The closure of each is `propext`,
`Classical.choice`, `Quot.sound`. `ProtocolsTest/ToVCVio/CryptoFoundations/AEADAxioms.lean` freezes these
closures. The same file freezes the closure of `AEAD.perfectlyCorrect_iff`, which is proved and
holds the same three axioms.

## Admitted lemmas

The 106 statements listed under "Security placeholders" and "Additional deferred statements" below
(`100` under `Protocols/`, `0` under `ProtocolsTest/`, `6` under `rust/Libsignal/`) are the only
admitted declarations: each is stated and its proof is deferred. The issue trackers of
Beneficial-AI-Foundation/PQXDH-model and of this repository track the gaps inherited from
PQXDH-model; those in the statements themselves carry the label `deferred-fix` here.

## Security placeholders

The code-side security statements are stated, and the proofs of the 40 lemmas below are deferred. The
headline theorems `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted` in
`Protocols/PQXDH/Security.lean` restate the corollaries `uakeInitiator_secure_dh_total` and
`uakeInitiator_secure_kem_total` of `Protocols/PQXDH/Security/Full.lean` with their premises bundled
in `ExtractedContracts` and `ExtractedKEMContracts` (`Protocols/PQXDH/Security/Premises.lean`), using
the multi-draw generator contract `CoinsDrawsFresh P (max 1 β.ch.challenges)`
(`Protocols/PQXDH/Security/Contracts.lean`). Two ε-form corollaries in
`Protocols/PQXDH/Security.lean`, `pqxdh_secure_dh_eps_extracted` and
`pqxdh_secure_kem_eps_extracted`, derive constant-`ε` bounds from the two headlines under
all-adversary premises (`∀ B`). The `_total` corollaries combine the fault forms
`uakeInitiator_secure_dh` and `uakeInitiator_secure_kem` with `fullExp_noLostMass`. The fault forms
are proved from the frozen model theorems `Protocols.Models.PQXDHGen.pqxdh_secure_dh` and
`Protocols.Models.PQXDHGen.pqxdh_secure_pq` at `codeOps P.withCodeKeygen`, from
`Protocols/PQXDH/Security/GenFreshZero.lean`, and from the lemmas below. In `GenFreshZero.lean`, the
two general zero lemmas `genFresh_one_draw_eq_zero` and `genFreshAdvantage_eq_zero_of_fresh` are
proved without `sorry` and their closures are free of `sorryAx`. The corollary
`genFreshAdvantage_genRed_eq_zero`, which drops the generator advantage term under `CoinsDrawsFresh`,
applies the second lemma to `genRed` through the query bound `genRed_within`, whose proof is
deferred, so its closure contains `sorryAx`. In
`Protocols/PQXDH/Security/Requirements.lean`, the fresh-input witness `codeFreshIn` is computable and
`codeFreshIn_good` is proved without `sorry`. The closures of the nine code-side security statements
(the two fault forms, `fullExp_noLostMass`, the two `_total` corollaries, the two bundled headlines,
and the two ε-form corollaries) still contain `sorryAx` from the remaining deferred lemmas below.
The module docstrings of `Security.lean` and `Security/Full.lean` list the premises and the scope
limits, and `Protocols/CONTRACTS.md` reviews the contracts. In
`ProtocolsTest/PQXDH/CodeSecurityFixtures.lean`, every mandatory named fixture theorem (including
`eps_one_premises`, `jointSat_dh_eps`, and `jointSat_kem_eps`) has an individual `#guard_msgs` axiom
check showing a closure free of `sorryAx`. The unnamed `example`s are interface checks (relating
each bundled headline to its `_total` form and to its earlier statement, restating the two model
theorems with explicit setting arguments, and applying both ε-form corollaries at `ε = 1`). Those
examples that apply a code-side headline or corollary inherit the deferred proofs behind it and are
not independent proofs of the inequalities.

| File | Deferred lemmas | Content |
| --- | --- | --- |
| `Protocols/Realization/StateRefinement.lean` | `simulateQ_refinesS`, `simulateQ_refinesS₂` | refinement of an oracle simulation over one or two state layers |
| `Protocols/PQXDH/Curve25519Facts.lean` | `x25519_clamped_zero_iff`, `x25519_clamped_fibre_le_64` | X25519: whether the output is the zero encoding does not depend on the scalar, and for a fixed derived public key at most 64 scalars give each output |
| `Protocols/PQXDH/Security/Experiment.lean` | `codeOpImpl_used_prefix`, `codeExp_post_used_persists` | the used-key record of the code-side experiment only grows |
| `Protocols/PQXDH/Security/Requirements.lean` | `code_ecValid`, `code_agreeGood`, `code_agreeErrorPublic`, `code_encodeSeparated`, `code_decapsGood`, `code_aliceAgreeUnpredictable`, `kyberDeltaAfterGenerate_of_contracts` | the requirements of the model theorems at `codeOps P.withCodeKeygen` |
| `Protocols/PQXDH/Security/Replay.lean` | `dropReplays_within` | the replay wrapper keeps the adversary's budget |
| `Protocols/PQXDH/Security/Threaded.lean` | `storeOpImpl_used_prefix`, `threadedStoreExp_post_used_persists`, `threadedStoreExp_eq_dropReplays` | the intermediate game with Alice's threaded generator, and its equality with the replay-wrapped game |
| `Protocols/PQXDH/Security/GenFresh.lean` | `genRed_eq_threaded`, `genRed_eq_fresh`, `genRed_within` | the generator-freshness reduction in its two worlds, and its budget |
| `Protocols/PQXDH/Security/Bridge.lean` | `codeRecords_decoded`, `codeHooks_refine`, `oracleImpl_refinesS₂`, `partneredExp_refines`, `codeExp_refines_threaded`, `codeHooks_gen_dom`, `oracleImpl_prefix_ok`, `challengeSession_prefix_ok`, `codeExp_gen_dom`, `aliceStep_initiate_ok`, `bobStep_accept_ok`, `aliceStep_bundle_ids_irrel`, `codePartnering_iff_kdfInput`, `aliceStep_noFault`, `bobStep_noFault` | the refinement bridge from the code-side experiment to the intermediate game, the callers' steps inside it, and partnering faithfulness |
| `Protocols/PQXDH/Security/PromotionFacts.lean` | `reuse_matching_session_identity_mismatch`, `bobStep_rejects_identity_substituted_promotion`, `reuse_matching_session_outer_fields_irrel`, `bobStep_promoted_short_circuit`, `bobStep_stored_session_reuse` | session promotion in `reuse_matching_session` and `bobStep` on arbitrary records; no headline uses them |
| `Protocols/PQXDH/Security/Full.lean` | `fullExp_noLostMass` | the code-side experiment faults with probability 0 under the total contracts |

All names above are in the namespace `Protocols.PQXDH`, except the two of `StateRefinement.lean`,
which are in `Protocols.Realization`.

### Additional deferred statements

The 65 further deferred lemmas below cover XEdDSA signing/verification, session promotion, the
`SignalMessage` message cipher, choice-mode `OsRng` schedules, UAKE score/honest-relay/signature
query bounds, multi-epoch prekey rotation (BAKE), and multi-session key indistinguishability (FG).
(Together with the 40 inherited entries and `bobStep_stored_session_reuse` above, the total is 106:
100 under `Protocols/` and 6 under `rust/Libsignal/`.)

| File | Deferred lemmas | Content |
| --- | --- | --- |
| `Protocols/PQXDH/XEdDSA.lean` | `curve25519_signVerify_clamped`, `signTotal_of_contracts`, `verifyTotal_of_contracts`, `signVerify_of_contracts` | XEdDSA totality and sign/verify completeness on extracted libsignal-core bodies under `Sha512PartsTotal`, `X25519SecretContract`, and upstream `curve25519-dalek` |
| `rust/Libsignal/Proofs/Protocol/State/Session/SessionRecord/PromoteMatchingSession.lean` | `find_previous_session_spec`, `promote_old_session_spec`, `promote_matching_session_spec` | session-record search and promotion specifications under Rust `alloc` contracts (`VecRemoveContract`, `VecPopContract`) and path-guarded factual trace premises (not contracts) on executed `prost::Message.{decode,encode_to_vec}.external` calls (`promote_matching_session_current_hit_spec` is proved with `0 sorryAx` and zero `prost`/`alloc` premises) |
| `rust/Libsignal/Proofs/Protocol/SessionCore/ReuseMatchingSession.lean` | `reuse_matching_session_spec` | matching-session reuse specification combining `promote_matching_session_spec` with key comparison |
| `rust/Libsignal/Proofs/Protocol/Protocol/SignalMessage.lean` | `compute_mac_spec`, `verify_mac_of_compute_mac` | `SignalMessage` MAC computation and verification round-trip under `HmacSha256PartsContract` |
| `Protocols/PQXDH/MessageCipher.lean` | `libsignalMessageCipher_perfectlyCorrect` | single-message round-trip correctness of `libsignalMessageCipher` under `HkdfSha256RfcContract`, `Aes256CbcContract`, and `HmacSha256PartsContract` |
| `Protocols/Realization/ChoiceProbComp.lean` | `choiceProbOutput_bind` | unrestricted fuel-free bind law for `choiceProbOutput` over `ITree (RustEffect ⊕ₑ ChoiceEffect)` |
| `Protocols/PQXDH/Security/ChoiceDraws.lean` | `osRng_choiceDrawsFresh`, `osRng_choiceDrawSchedule_prFail`, `osRng_choiceDrawSchedule_prFail_le` | choice-mode schedule uniformity, zero-fault ideal bound, and call-count fault bound for `OsRng.unwrap_err()` |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Scores.lean` | `sessionAdvantage_le_max_signed_flip` | Dodis–Fiore (2017) Def. 8 signed-advantage flip upper bound on `SessionExp` (the corollaries `advantage_le_max_signed_flip` and `partneredAdvantage_le_max_signed_flip` have proof bodies without `sorry` but inherit its `sorryAx`) |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/HonestRelay.lean` | `challengeSession_honestRelay_eq_runHonest`, `honestRelay_isPingPong`, `honestRelay_advantage_eq_zero` | benign honest-relay equivalence to `Party.runHonest`, ping-pong transcript invariant under `TSpeaksLastHonest`, and zero advantage on `ProbComp` |
| `Protocols/Models/PQXDHGen/Security/HonestRelay.lean` | `uakeInitiator_honestRelay_partneredAdvantage_eq_zero` | zero partnered advantage of `honestRelay (uakeInitiator ...) 4` under `ModelReqs` and `KemDeltaCorrect o 0` |
| `Protocols/Models/PQXDH/UAKE/SecurityLemmas/SharedHops.lean` | `sigAdversary_within` | oracle-query bound for `SigReduction.sigAdversary` under `A.Within β` |
| `Protocols/Models/PQXDHGen/BAKE/Experiment.lean` | `bakeExp_ofScheme_embedFixed` | coupling `BakeExp` on `BakeScheme.ofScheme proto` with `AKE.UAKE.PartneredExp` |
| `Protocols/Models/PQXDHGen/BAKE/Security.lean` | `pqxdh_bake_secure_dh`, `pqxdh_bake_secure_kem`, `pqxdh_bake_recovers_fixed_kem_lastResort`, `bakeExp_replay_installs_at_most_once`, `bakeExp_store_valid` | persistent-store DH and KEM multi-epoch bounds, fixed last-resort recovery, replay-at-most-once bound, and store invariant preservation (the corollaries `pqxdh_bake_recovers_fixed_dh` and `pqxdh_bake_recovers_fixed_kem_oneTime` have proof bodies without `sorry` but inherit `sorryAx` from `pqxdh_bake_secure_dh` and `pqxdh_bake_secure_kem`) |
| `Protocols/PQXDH/BAKE/Security.lean` | `bakeCodeExp_noLostMass`, `pqxdh_bake_secure_dh_fault`, `pqxdh_bake_secure_kem_fault`, `bakeCodeExp_replay_installs_at_most_once`, `pqxdh_bake_recovers_fixed_kem_lastResort_extracted` | code-side zero-lost-mass, fault-form DH and KEM multi-epoch bounds, code-side replay bound, and extracted fixed last-resort recovery (the corollaries `pqxdh_bake_secure_{dh,kem}_extracted` and the fixed DH/one-time extracted recoveries have proof bodies without `sorry` but inherit `sorryAx` from the fault bounds and `bakeCodeExp_noLostMass`) |
| `Protocols/Models/PQXDHGen/FG/Security.lean` | `pqxdh_fg_secure_kem`, `pqxdh_fg_secure_classic` | multi-session key-indistinguishability bounds (KEM and classical branches; the `*_leakPlusR` upgrades have proof bodies without `sorry` but inherit `sorryAx` from `pqxdh_fg_secure_kem` and `pqxdh_fg_secure_classic`) |
| `Protocols/Models/PQXDHGen/FG/Reductions.lean` | `fgCcaRed52_ESS_within`, `fgPrfRed52_ESS_within`, `fgCcaRed52_EE_within`, `fgPrfRed52_EE_within`, `fgSigRed_LTSS_within`, `fgOdh2Red_LTSS_within`, `fgOdhRed_ELT_within`, `fgSigRed_ESS_full_within`, `fgOdhRed_ESS_full_within`, `fgSigRed_ESS_red_within`, `fgOdhRed_ESS_red_within`, `fgCcaRed_ESS_red_within`, `fgPrfRed_ESS_red_within`, `fgOdhRed_EE_peer_within`, `fgCcaRed_EE_peer_within`, `fgPrfRed_EE_peer_within`, `fgSigRed_EE_sig_within`, `fgCcaRed_EE_sig_within`, `fgPrfRed_EE_sig_within` | oracle-query bounds for all 19 named multi-session reductions |
| `Protocols/PQXDH/FG/Requirements.lean` | `x25519_clamped_agree_equiv_iff`, `code_dhNorm_spec`, `code_ecPubUnpredictable` | Curve25519 agreement-equivalence normalization and ephemeral public-key unpredictability (`1 / 2^250`) |
| `Protocols/PQXDH/FG/Replay.lean` | `fgDropReplays_within` | query-budget preservation for the multi-session replay wrapper |
| `Protocols/PQXDH/FG/Threaded.lean` | `fgThreadedStoreExp_eq_dropReplays` | equivalence of the threaded multi-session store experiment and replay-wrapped experiment |
| `Protocols/PQXDH/FG/GenFresh.lean` | `fgGenRed_eq_threaded`, `fgGenRed_eq_fresh`, `fgGenRed_within` | multi-session generator-freshness reduction world equalities and query bound |
| `Protocols/PQXDH/FG/Bridge.lean` | `fgCodeHooks_refine`, `fgCodeExp_refines_threaded`, `fgCodeExp_gen_dom`, `fgCodeExp_noLostMass` | state refinement from code-side multi-session execution to the threaded experiment and zero lost mass |

### Recorded scope limits and parked items

- **Concrete running-time cost bounds (`CostModel`):** parked at VCVio `8781becf`. `CostModel.queryCost` charges only oracle-query edges and assigns cost `0` to pure Lean terms (`codeOps`, all reductions, and pure key-recovery adversaries such as `invertA`). Consequently, `pqxdh_secure_{dh,kem}_extracted` and their `_eps_extracted` corollaries stay unchanged with their existing resource-model caveats, and all `*_within` lemmas remain oracle-query bounds rather than running-time bounds.
- **SPQR `initial_state` (`InitialStateContract`):** parked awaiting Lake dependency integration and nominal namespace bridging against `SPQR-verify`.
- **`kem::kyber1024::Parameters::generate`:** remains an unextracted libsignal wrapper (`rust/protocol/src/kem/kyber1024.rs:23-29`, `rust/Libsignal/Translated/Protocol/FunsExternal.lean:1573-1576`). `Protocols/PQXDH/KemKeyGen.lean` proves assumption-free packaging lemmas (`kemKeyPairGenerate_eq_of_params`, `kemKeyPairGenerate_shape_of_params`) only; `ExtractedContracts.pqKeyShape` stays unchanged.
- **`SignalMessage::new` protobuf framing and `MessageKeys` HKDF split:** `prost-build` generates `proto::wire::SignalMessage`'s `prost::Message` methods at build time, leaving `proto.wire.SignalMessage.Insts.ProstMessageMessage.encoded_len` opaque just like `proto::storage::SessionStructure` below. `SignalMessage.new_spec` is parked; `libsignalMessageCipher` constructs `version_byte || raw_ciphertext` directly via extracted `SignalMessage.{compute_mac, verify_mac_with_addresses, body}` and `aes_256_cbc_{encrypt, decrypt}`, and `deriveMessageKeys` transcribes the 32/32/16 HKDF split over extracted `crypto.hkdf_sha256` (using contracts on the opaque `signal_crypto::aes_cbc` wrappers and translation-patch adapters, with no contract on `MessageKeys::derive_keys` or `SignalMessage::new`). Only single-message round-trip correctness (`AEAD.PerfectlyCorrect`) is stated; `SignalMessage.compute_mac` does not bind `PQPK_B` or outer `PreKeySignalMessage` headers, deterministic HKDF-derived IVs exclude multi-query `IND-CPA`, and no confidentiality or ciphertext-integrity claim is made.
- **Choice-mode `OsRng` counterpart:** `main`'s extraction remains on `-no-choice-models` (`CoinsDrawsFresh`); `Protocols/Realization/ChoiceProbComp.lean` and `Protocols/PQXDH/Security/ChoiceDraws.lean` state the choice-mode counterpart over `rand_core.RngCore`.
- **Classical reductions only:** `pqxdh_secure_kem`, `pqxdh_bake_secure_kem`, and `pqxdh_fg_secure_kem` (and their extracted corollaries) quantify over classical `OracleComp` adversaries. All three omit DH-hardness terms; `pqxdh_secure_kem` and `pqxdh_bake_secure_kem` retain the classical joint signature term (`sigRed .kem`, `bakeSigRed .kem`), while only `pqxdh_fg_secure_kem` omits both. No quantum-oracle bound is claimed.
- **BAKE and FG model deviations from production:** `Protocols/CONTRACTS.md` records the explicit scope limits of BAKE (single-identity instance, finite-capacity sequential IDs, lazy per-epoch last-resort keys, no key expiry/compromise, explicit replay table rather than `SessionRecord` reuse, 3-message confirmation wrapper) and FG (initiator-only `Test`, full 96-byte `TripleKey` without synthetic confirmation wrapper, no `RevealRand`, coupled full/reduced delivery guard, average-case KEM correctness, collapsed `.rejected` status, no Double Ratchet/SPQR/wire parser/deniability).
- **Total-WP `@[step]` migration:** 32 theorems across 27 proof files under `rust/Libsignal/Proofs/` and 15 spec summaries under `rust/Libsignal/Specs/` now carry total `Aeneas.Std.WP.spec` `@[step]` companions alongside the untouched original theorems (`0 sorry`, `0 sorryAx`).

## Prekey records in Bob's stores

The callers' steps and the honest run in `Protocols.PQXDH` take Bob's stores as prekey records. Bob's
stores return his signed, Kyber and one-time prekey records (`BobStores`), Bob's step decodes each record
with the extracted `key_pair`, and the honest run builds the records with the extracted constructors, on
the timestamps `tsS` and `tsK` of the two signed records. The records are in
`Protocols/PQXDH/Correctness/CallerSteps.lean`
(`BobStores`, `honestBobStores`, `bobStep`, `bobSteps`, `callerRunWith`, `callerRun`,
`callerReturnsKeysExp`, `callerJointKeyExp`, `bobStep_ok`, `honestRecordWitness` and
`callerSteps_joint_ok`), `Protocols/PQXDH/Correctness/CallerModel.lean` (`storesRep`),
`Protocols/PQXDH/Correctness/Refinement.lean` (`bobStep_refines`, `callerRun_refines` and
`callerRun_noFault`) and `Protocols/PQXDH/Correctness.lean` (`callerReturnsKeys_extracted`,
`callerJointKeyAgreement_extracted` and `pqxdh_keyAgreement_correct_extracted`). The set-up of
`Protocols/PQXDH/Correctness/SessionSetup.lean` runs on the same callers. The statements on the honest run take the timestamps and the two clamping premises below. The
responder's start in `sessionSetupExp` runs on Bob's input pairs, which agree with the pairs that his step
decoded from his records when the private keys of his signed and one-time prekeys are clamped and his Kyber
pair has the Kyber1024 shape; `callerSteps_setup_eq` takes the three records and the three decoder
equations, and `honestRecordWitness` supplies them under those two conditions.

All of them are proved: the two clamping invariants `generate_clamped` and `deserialize_clamped`
(`Protocols/PQXDH/KeyGen.lean`), the statements of the files above, and the three fixtures of
`ProtocolsTest/PQXDH/RecordFixtures.lean`. The axiom closures of the statements are frozen in
`ProtocolsTest/PQXDH/CorrectnessAxioms.lean`, and those of the fixtures in
`ProtocolsTest/PQXDH/RecordFixtures.lean`, each against a named set of
`ProtocolsTest/AxiomSets.lean`: `generateClampedAxioms` for `generate_clamped` and
`exists_valid_clamped`, `deserializeClampedAxioms` for `deserialize_clamped`, `recordBobStepAxioms` for
`bobStep_ok`, `bobStep`, `bobSteps` and the fixtures on Bob's step, `recordCallerRunAxioms` for the runs and
experiments, `recordSetupEqAxioms` for `callerSteps_setup_eq` and `callerSteps_setup_eq_all`,
`subtleRecordSessionSetupAxioms` for `sessionSetup_returnsSessions`, `standardNonZeroAxioms` for
`BobStores` and `honestBobStores`, `subtleRecordCallerStepsAxioms` for
`pqxdh_keyAgreement_correct_extracted` and `pqxdh_correct_extracted_of_aead`, and
`recordCallerStepsAxioms` for the other statements. The closures of `storesRep` and of
`honestRecordWitness` have eight leaves in common and are frozen by a `#guard_msgs` check on
`#print axioms`. No closure has `sorryAx` except that of the specialized `pqxdh_correct_extracted`,
frozen by `#guard_msgs` in `ProtocolsTest/PQXDH/CorrectnessAxioms.lean`.
Compared with the statements before the records, the closures add the two dictionary leaves below.
`curve25519_dalek.scalar.clamp_integer` is no longer an axiom: it is bound to upstream
`dalek-cryptography/curve25519-dalek`'s extracted Lean definition.

The other statements on the honest correctness of the model with
fallible primitives are proved in `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean` and
`Protocols/Models/PQXDHGen/Correctness.lean`; those on the lift of a
computation of extracted code that may fault to a model, in
`Protocols/Realization/FaultRefinement.lean`; the one on the honest run of the callers' steps, in
`Protocols/PQXDH/Correctness/CallerSteps.lean`; those on the instance of the model on the extracted
code, in `Protocols/PQXDH/Correctness/CallerModel.lean`; those on the refinement of the model by the
steps and by the honest run of the two callers, and on that run's absence of faults, in
`Protocols/PQXDH/Correctness/Refinement.lean`; those on that run's return of keys and its joint
key-record agreement, in `Protocols/PQXDH/Correctness.lean`; those on the session set-up that
follows the handshake, in `Protocols/PQXDH/Correctness/SessionSetup.lean` and
`Protocols/PQXDH/Correctness.lean`; and the two equations on the start
steps, in `rust/Libsignal/Proofs/Protocol/SessionCore/StartInitiatorSession.lean` and
`StartResponderSession.lean`.

The statements of the callers' steps take their hypotheses on the extracted code from the contracts
below: `AgreementDerived`, `DerivedCanonical`, `KyberEncapsBackend` and `KyberDecaps` as separate
premises, not the bundle `CoreContracts`, and the premise that the account check returns on the two
calls of the run. The three statements `pqxdh_keyAgreement_correct_extracted`,
`pqxdh_correct_extracted` and `sessionSetup_returnsSessions` replace `KyberEncapsBackend`,
`KyberDecaps` and the account-check premise with the six contracts on `libcrux-ml-kem`,
`UuidTryParseTotal` and `AddressFitsInMemory` for both addresses. Their proofs derive the replaced
premises using `kyberEncapsBackend_of_libcrux` and `kyberDecaps_of_libcrux`
(`Protocols/PQXDH/Correctness/KyberWrappers.lean`) and `isSameAccount_returns`
(`Protocols/PQXDH/Correctness/AccountCheck.lean`). `isSameAccount_returns` depends on upstream's
`RustAx.subtle` through its `subtle` specifications (section "Upstream
`dalek-cryptography/curve25519-dalek` trust and recorded scope gaps"). The three statements and
`callerFirstMessageSent_extracted` also replace `AgreementDerived`,
`DerivedCanonical` and `GenerateTotal` (the sender only the first and the last) with the two
contracts on x25519-dalek (`X25519SecretContract` and `X25519AgreementContract`), deriving them
using `agreementDerived_of_contracts` (`Protocols/PQXDH/Agreement.lean`),
`derivedCanonical_of_contracts` (`Protocols/PQXDH/Torsion.lean`) and `generateTotal_of_contracts`
(`Protocols/PQXDH/KeyGen.lean`) together with upstream `dalek-cryptography/curve25519-dalek`'s
theorems on `clamp_integer`, `to_edwards` and `is_torsion_free`. Because the proofs invoke
upstream's `subtle` specifications (`Bool.Insts.CoreConvertFromChoice.from_spec`,
`Slice.Insts.SubtleConstantTimeEq.ct_eq`, and `is_torsion_free_spec`), upstream's `RustAx.subtle`
axiom enters their closures (`subtleCallerStepsAxioms`, `subtleRecordCallerStepsAxioms`,
`subtleRecordSessionSetupAxioms`), while the four `curve25519_dalek.*` leaves are no longer axioms.
`sessionSetup_returnsSessions` also takes `InitialStateContract`. The statements on the honest run
with prekey records also take `hspkC` and `hopkC`: the private keys of Bob's signed prekey and of his
one-time prekey are clamped. A stored record whose private bytes are not clamped, which libsignal accepts and
clamps when it decodes it, is outside these statements.

## The first message on the extracted callers' steps

The statements on the first message are proved. On the model with fallible primitives they are the
equivalence of perfect correctness of an AEAD scheme with decryption inverting every ciphertext that
encryption returns, the pinning of the associated data of the two views of the honest run, the return
of Alice's view and a ciphertext by the sender's run with probability `1`, the delivery of the first
message with probability at least `1 - δ`, and the eight fixtures in the namespace
`Protocols.Models.PQXDHGen.Fixtures`. On the extracted callers' steps they are the two statements and
four fixtures below, and the statement `Protocols.PQXDH.callerRun_ad` on the associated
data of the honest run.

`Protocols.PQXDH.callerFirstMessageSendRun` runs the honest run of
`Protocols/PQXDH/Correctness/CallerSteps.lean`
up to Alice's view and then encrypts the first message with `P.aead` under Alice's key of
`syntheticAeadRoles` and her associated data.
`Protocols.PQXDH.callerFirstMessageRun` runs the honest run with prekey records in
Bob's stores, encrypts the first message in the same way, and decrypts it under the initiator-message
chain key `(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice` of Bob's own joint key
record and his associated data. The closures of the sender's statement
`callerFirstMessageSent_extracted` and of `callerRun_ad`, and those of the generic delivery
statement `pqxdh_correct_extracted_of_aead`, its specialized counterpart `pqxdh_correct_extracted`,
its run and its event, are checked in `ProtocolsTest/PQXDH/CorrectnessAxioms.lean`. Each check is
against a named set of `ProtocolsTest/AxiomSets.lean`, except the specialized
`pqxdh_correct_extracted`, which is frozen by `#guard_msgs in #print axioms`. The four
fixtures are in `ProtocolsTest/PQXDH/FirstMessageFixtures.lean`.

| Statement | File | Content | Closure |
| --- | --- | --- | --- |
| `Protocols.PQXDH.callerFirstMessageSent_extracted` | `Protocols/PQXDH/Correctness/Refinement.lean` | on the extracted entry points, under the premises of Alice's path, the sender's run returns Alice's view and a ciphertext with probability `1` | `subtleCallerStepsAxioms` |
| `Protocols.PQXDH.pqxdh_correct_extracted_of_aead` | `Protocols/PQXDH/Correctness.lean` | on the extracted entry points with prekey records in Bob's stores, with a perfectly correct `P.aead`, Bob decrypts the first message to the plaintext, the two joint key records agree and the chain index is `0`, with probability at least `1 - δ` | `subtleRecordCallerStepsAxioms` |
| `Protocols.PQXDH.pqxdh_correct_extracted` | `Protocols/PQXDH/Correctness.lean` | specialization of `pqxdh_correct_extracted_of_aead` to `libsignalMessageCipher md maxLen`, under `Sha512PartsTotal`, `HkdfSha256RfcContract`, `Aes256CbcContract`, `HmacSha256PartsContract`, and `CipherDomain` | `#guard_msgs` in `CorrectnessAxioms.lean` (`sorryAx` from `signTotal_of_contracts`, `signVerify_of_contracts`, `libsignalMessageCipher_perfectlyCorrect`) |
| `Protocols.PQXDH.callerRun_ad` | `Protocols/PQXDH/Correctness/Refinement.lean` | on every pair of views that the honest run with prekey records returns, Alice's associated data and Bob's are the same triple, and its first two coordinates are the identity public keys of `c.ikA` and `c.ikB` | `recordCallerStepsAxioms` |
| `Protocols.PQXDH.callerFirstMessage_abort` | `ProtocolsTest/PQXDH/FirstMessageFixtures.lean` | with a decryption that always returns `none`, delivery has probability `0` | `recordCallerRunAxioms` |
| `Protocols.PQXDH.callerFirstMessage_neverAgrees` | `ProtocolsTest/PQXDH/FirstMessageFixtures.lean` | with entry points whose initiator never returns an agreement, delivery has probability `0` | `recordCallerRunAxioms` |
| `Protocols.PQXDH.callerFirstMessageSent_acceptDiv` | `ProtocolsTest/PQXDH/FirstMessageFixtures.lean` | a responder entry point that does not terminate leaves the sender's run unchanged | `callerSendRunAxioms` |
| `Protocols.PQXDH.callerFirstMessageSent_neverAgrees` | `ProtocolsTest/PQXDH/FirstMessageFixtures.lean` | with entry points whose initiator never returns an agreement, the sender's run returns a view with probability `0` | `callerSendRunAxioms` |

The sender's statement takes the hypotheses of Alice's path only: it takes no message version, no
account check on Bob's call, no hypothesis on Bob's stores and no contract on decapsulation. Its
proof uses `code_alice_requirements`, which gives the five requirements of the instance that Alice's
path needs, `callerAliceSteps_ok`, which gives Alice's view in one honest run, and
`honest_initiate_ok`, which gives her entry point's result without the decapsulation or
`pqxdh_accept`. The closure of the sender's proof is that of `subtleCallerStepsAxioms` (`callerStepsAxioms` plus
upstream's `RustAx.subtle`), with the leaves of
Bob's session search, because the instance `codeOps P` that the proof passes to the model has Bob's
check of an existing session and the fresh record among its fields. The sender's run calls no step
of Bob. The closures of `honest_initiate_ok` and `callerAliceSteps_ok` are their own sets,
`honestInitiateAxioms` and `callerAliceStepsAxioms`, and each is the closure of its statement. The
leaves of the Kyber1024 decapsulation (libcrux's `decapsulate` and the conversions of the private
key and the ciphertext) are in the second one only, through `EntryPoints.extracted`, whose
responder entry point is `pqxdh_accept`, and Alice's run does not call it.

The delivery statement takes the hypotheses of `pqxdh_keyAgreement_correct_extracted` and a perfectly
correct `P.aead`. Bob decrypts under his own joint key record, and the
code's decryption is the model's: a decryption that returns `none` leaves Alice's view with `none`,
even when the two joint key records differ.

## Temporary stubs

None remain. The two wrapper agreement statements, `Protocols.PQXDH.wrapperAgreement_uakeInitiator`
and `Protocols.PQXDH.wrapperAgreement_uakeRecipient`, are proved in `Protocols/PQXDH/Correctness/Full.lean`.

## Contracts, policies and modelling choices of the Full realization

These are the contracts, policies, modelling choices and limits behind the statements of the Full realization and
of the extracted callers' steps. No statement takes all of them. The contracts, the policies and the proposed
assumption are named propositions, which the theorems that need them take as hypotheses, directly or inside a
bundle. A contract describes an opaque leaf of the extraction, or an extracted function whose body calls opaque
leaves, and is trusted. A policy describes what the calling application supplies. A modelling choice describes
something outside the extracted code. Most of the contracts, and all the fault-or-value forms, are defined in
`Protocols/PQXDH/Contracts.lean`, and `PartialContracts` bundles those forms. `HkdfSha256RfcContract` and
`HkdfSha256Contract` are defined in `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`, `KyberBridge` in
`Protocols/PQXDH/Security/Defs.lean`, `CoinsDrawsFresh`, `CoinsDrawsUniform`, and
`LibcruxKyberDeltaCorrect` in `Protocols/PQXDH/Security/Contracts.lean`, `ExtractedContracts` and
`ExtractedKEMContracts` in `Protocols/PQXDH/Security/Premises.lean`, and `KyberDeltaCorrect` and
`KyberDeltaCorrectAfterGenerate` in `Protocols/PQXDH/Kem.lean`.

| Item | Kind | Describes | Discharged by |
| --- | --- | --- | --- |
| `AgreementDerived`, `AgreementTotal` | contract | `calculate_agreement`, extracted with its body: commutation and success on derived keys; 32 bytes or `InvalidKeyAgreement`. Proved from `X25519SecretContract` and `X25519AgreementContract` (`agreementDerived_of_contracts`, `agreementTotal_of_contracts`, `Protocols/PQXDH/Agreement.lean`, using `clampIntegerContract` for `AgreementTotal`); the theorems on the callers' steps `callerSteps_joint_ok` and `callerAliceSteps_ok` and the component theorems `callerReturnsKeys_extracted` and `callerJointKeyAgreement_extracted` take `AgreementDerived` and not `AgreementTotal`; the four theorems of `Protocols/PQXDH/Correctness/Full.lean`, the lemmas `uakeInitiator_agreement_le` and `uakeRecipient_agreement_le`, the security statements of `Protocols/PQXDH/Security/Full.lean` take the two contracts on x25519-dalek in place of both; the three main correctness theorems and `callerFirstMessageSent_extracted` take the two contracts on x25519-dalek in place of `AgreementDerived` | the two contracts on x25519-dalek (and upstream `dalek-cryptography/curve25519-dalek` for `clamp_integer`) |
| `TorsionFreeTotal`, `DerivedCanonical` | contract | `is_torsion_free`, extracted with its body; derived keys pass `is_canonical`. `TorsionFreeTotal` is proved unconditionally (`torsionFreeTotal`, `Protocols/PQXDH/Torsion.lean`) from upstream `dalek-cryptography/curve25519-dalek`'s `to_edwards_spec` and `is_torsion_free_spec` on `64bit-tables`, and `DerivedCanonical` is proved from `X25519SecretContract` alone (`derivedCanonical_of_contracts`) | upstream `dalek-cryptography/curve25519-dalek` (and `X25519SecretContract` for `DerivedCanonical`) |
| `SignTotal`, `SignVerify`, `VerifyTotal` | contract | XEdDSA signing and verification on the single identity key | upstream `dalek-cryptography/curve25519-dalek` plus XEdDSA extraction and proofs |
| `KyberEncapsBadLength`, `KyberEncapsBackend`, `KyberDecaps` | contract | libsignal's Kyber1024 wrappers `encapsulate` and `decapsulate`, which have extracted bodies: length branches, backend panic freedom and termination (libcrux's unbounded sampling loop). Proved from the six contracts on `libcrux-ml-kem` (`kyberEncapsBadLength_of_libcrux`, `kyberEncapsBackend_of_libcrux`, `kyberDecaps_of_libcrux`, `Protocols/PQXDH/Correctness/KyberWrappers.lean`); the statements listed in the row of `AgreementDerived` as taking `CoreContracts` still take all three as its fields; the security statements of `Protocols/PQXDH/Security/Full.lean` take the contracts on `libcrux-ml-kem` directly | the contracts on `libcrux-ml-kem` |
| `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal` | contract | `libcrux-ml-kem` 0.0.10: the three `try_from` conversions return a value exactly on inputs of the right length and the error `TryFromSliceError` otherwise, `as_ref` of a ciphertext returns 1568 bytes, and `kyber1024::encapsulate` and `decapsulate` return. Hypotheses of `pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted` and `sessionSetup_returnsSessions` | a model or an extraction of the conversions; for the two functions, a model of libcrux's Kyber-1024 with a proof of termination |
| `LibcruxCiphertextRoundTrip` | contract | `try_from` and `as_ref` of `MlKemCiphertext::<1568>` are inverses of each other. Used by `decapsulate_of_exported`, `kyberDeltaAfterGenerate_of_contracts`, `kyberDeltaAfterGenerate_of_libcrux`, the specialized first-message correctness statement `pqxdh_correct_extracted`, and the KEM-route code-side security bounds (`ExtractedKEMContracts.ctRoundTrip`); `pqxdh_keyAgreement_correct_extracted` and `sessionSetup_returnsSessions` do not take it | a model or an extraction of the two conversions |
| `UuidTryParseTotal` | contract | `Uuid::try_parse` of `uuid` 1.23.4 returns a UUID or an error on every string. Hypothesis of the three statements above. Together with `AddressFitsInMemory`, `isSameAccount_returns` proves that the account check returns | an extraction of `uuid`'s parser, or a model of it with a proof that it returns |
| `RngTotal` | contract | totality of the caller's generator on a domain containing the drawn states | the caller's choice of generator |
| `HkdfSha256RfcContract` | contract | `crypto.hkdf_sha256` computes RFC 5869 from the MAC interface `H`, for every optional salt and every output of at most 255 · 32 bytes, on input lengths that keep every SHA-256 input of the call below 2^61 bytes (`HkdfSha256Domain`) | a verified HMAC-SHA256 and HKDF, or an extraction of `hkdf`, `hmac` and `sha2`, with a proof that it meets the contract |
| `HkdfSha256Contract` | contract | the case of `HkdfSha256RfcContract` with no salt and 96 bytes of output, on the same input lengths. Proved from `HkdfSha256RfcContract` (`hkdfSha256Contract_of_rfc`); the statements that take it still take it as a hypothesis | `HkdfSha256RfcContract` |
| `GenerateTotal` | contract | Core's `KeyPair::generate`, the call that draws Alice's ephemeral key in `initiate`: on a state in the domain of a total generator it returns a valid pair and a state in the domain. Only the total form exists; `PartialContracts` has no fault-or-value form. `generate` is extracted with its body; the outside x25519-dalek items that it calls have no body, while `clamp_integer` is bound to upstream `dalek-cryptography/curve25519-dalek`. Proved from `X25519SecretContract` (`generateTotal_of_contracts`, using `clampIntegerContract`), with its premise `RngTotal` of the `CryptoRng` view. both `wrapperAgreement_*` still take it as a hypothesis; the security statements of `Protocols/PQXDH/Security/Full.lean` take `X25519SecretContract` in its place; the four extracted correctness statements (`pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted`, `sessionSetup_returnsSessions` and `callerFirstMessageSent_extracted`) take `X25519SecretContract` in its place | `X25519SecretContract` (and upstream `clamp_integer_spec`) |
| `ClampIntegerContract` | proved proposition | curve25519-dalek's `clamp_integer`, which `KeyPair::generate`, `PrivateKey::public_key` and `PrivateKey::calculate_agreement` call: on every 32-byte array `b` it returns the 32 little-endian bytes of RFC 7748's `decodeScalar25519` of `b` (RFC 7748 §5). No longer a hypothesis: proved unconditionally as `clampIntegerContract` (`Protocols/PQXDH/Contracts.lean`) from upstream `Curve25519Dalek.scalar.clamp_integer_spec`, using only Lean's three standard axioms | discharged by upstream `dalek-cryptography/curve25519-dalek` (`clamp_integer_spec`) |
| `X25519SecretContract` | contract | x25519-dalek's `StaticSecret::from` keeps its bytes `x`, which `StaticSecret::to_bytes` returns, and the public key that `PublicKey::from(&StaticSecret)` derives from it has the bytes `X25519(x, 9)` (`PublicKey::as_bytes`; RFC 7748 §6.1). Hypothesis of the four extracted correctness statements | an extraction or a verification of x25519-dalek, which `dalek-cryptography/curve25519-dalek` does not translate to Lean |
| `X25519AgreementContract` | contract | x25519-dalek's `PublicKey::from([u8; 32])` keeps its bytes `b`, and `StaticSecret::diffie_hellman` of a secret with bytes `x` and that key returns a shared secret with the bytes `X25519(x, b)` (`SharedSecret::as_bytes`; RFC 7748 §5 and §6.1). Hypothesis of the four extracted correctness statements | an extraction or a verification of x25519-dalek |
| `InitialStateContract` | proposed assumption | `spqr::initial_state`, which has no body in the extraction and which both set-up calls reach: for every parameter record of version `V1` whose authentication key has at most `Usize.max − 32` bytes, the call returns, and its result is an `Ok`. An outer return with an inner `Err` does not satisfy it. It is defined in `Protocols/PQXDH/Correctness/SessionSetup.lean` and is a hypothesis of `sessionSetup_returnsSessions` in `Protocols/PQXDH/Correctness.lean`, and no axiom states it | SPQR-verify's theorem `initial_state_spec_v1` (#102), with the source, types and toolchain of the extraction matched to it |
| `KyberBridge` | contract | extracted Kyber calls fault or return the outputs of an abstract KEM `K` (retained in `Defs.lean` from an earlier formulation; not a premise of the restated KEM-route security bounds) | a model of libcrux |
| `CoinsDrawsFresh`, `CoinsDrawsUniform` | contract | idealization of Alice's OS generator (`rand_core::RngCore`) as independent uniform 32-byte draws across up to `q` threaded attempts (`CoinsDrawsFresh`, bundled in `ExtractedContracts.drawsFresh`) and on one draw (`CoinsDrawsUniform`, implied via `coinsDrawsUniform_of_fresh`). `CoinsDrawsFresh` states exact equality of the threaded and the ideal uniform schedule distributions, which gives `genFreshAdvantage = 0`; `CoinsDrawsUniform` states exact uniformity of one draw, which gives only the one-draw transfers | no PRG or statistical-distance assumption discharges them: such an assumption permits unequal distributions and would need a separately proved non-zero advantage term in the bounds; for `OsRng`, exact uniformity is an idealization of the OS entropy source outside Lean (`Protocols/CONTRACTS.md`, section 18) |
| `LibcruxKyberDeltaCorrect` | contract | decryption-failure bound `δ` for `libcrux-ml-kem` Kyber-1024 on `P.pqKeygen` and uniform 32-byte encapsulation randomness (bundled in `ExtractedKEMContracts.deltaCorrect`) | published Kyber analysis with a model of libcrux |
| `KyberDeltaCorrect` | contract | correctness error of the extracted Kyber operations at most `δ`, with encapsulation on a state from `P.coins` (core statement) | published Kyber analysis with a model of libcrux |
| `KyberDeltaCorrectAfterGenerate` | contract | the same bound with encapsulation on the state that Alice's `generate` returns, as in the wrapper; faults of `generate` count as failures; assumes no distribution of that state beyond the distribution of `P.coins` (wrapper statements) | published Kyber analysis with a model of libcrux |
| `ECKeyPairValid` on `P.ecKeygen` | policy | key pairs from the ideal generator have derived public halves | a correspondence with production key generation |
| `PQKeyPairShape` on `P.pqKeygen` | policy | Kyber pairs have the Kyber1024 type and lengths | a correspondence with production key generation |
| `AddressFitsInMemory` on `c.addrA` and `c.addrB` | policy | the name of each protocol address has at most `Usize.max` UTF-8 bytes, which every Rust `String` satisfies (`Protocols/PQXDH/Defs.lean`). Hypothesis of the three statements above | none needed |
| `Adversary.SendsFittingMessages`, `Adversary.SendsFittingCodeMessages` | policy | no message carries a Kyber key of `usize::MAX` bytes, which Rust cannot allocate. `SendsFittingCodeMessages` checks only the Kyber public-key data of each bundle, with byte length strictly less than `Usize.max`, leaving room for the 1-byte tag that `serialize` adds; it is the premise of the restated no-fault code-side security bounds | none needed |
| `P.coins` | modelling choice | an ideal draw of the generator state. Alice draws her initial generator state from it once per session. Each call to `signBytes` draws again: `setup` draws twice, for the signed prekey and for the last-resort Kyber prekey, unless an earlier step faults; a one-time session of Bob draws once more to sign its Kyber prekey when the signed-prekey signature is `Ok` and encoding the Kyber key does not fault; a last-resort session draws nothing for signing. The correctness statements hold for every distribution `P.coins`. The Kyber bound is stated for a state drawn from it independently of Bob's keys. So the statements cover one session of that kind. They say nothing about a generator that lives across sessions, or about several sessions together. libsignal's language bridge builds a new `OsRng` in each call (`rust/bridge/shared/src/protocol.rs:1011`). `OsRng` has no state in Rust and reads the operating system's generator. A Rust caller of `process_prekey_bundle` can instead pass a generator that lives across calls. No statement relates the draws from `P.coins` to either | a correspondence with a caller's generator across sessions, in the Full-side security experiment (#84) |
| `P.ecKeygen`, `P.pqKeygen` | modelling choice | ideal key draws in place of `KeyPair::generate` on the caller's generator; their distribution is related neither to production's clamped generation nor to the abstract uniform exponent (see "Full EC key generation and abstract-generator relation" below). Alice's ephemeral key in `initiate` is the exception: it comes from Core's `generate` on her generator state, and the core statements still draw it from `P.ecKeygen` | a correspondence with production key generation |
| Last-resort Kyber prekey, `RecipientIdentity.lrpqpkB` | modelling choice | Bob draws one last-resort Kyber prekey from `P.pqKeygen` and signs it once in `setup`; sessions of the last-resort kind use it. The PQXDH specification (Kret and Schmidt, "The PQXDH Key Agreement Protocol", revision of 23 January 2024, §2.5) has Bob change this key periodically; the model never changes it. The store's replay check for it (`rust/protocol/src/storage/traits.rs:129-133`) is not modelled | a correspondence with production's prekey store (#135) |
| Kind of Kyber prekey, `KyberPrekeyKind` | modelling choice | a statement parameter chosen once for all of Bob's sessions: one-time or last-resort. Runs in which some sessions use one kind and others the other kind are not covered | a restatement over mixed runs (#135) |
| No corruption oracle for long-term or prekey secrets | limit | the UAKE game has no oracle that exposes a long-term or prekey secret (`UAKE/Defs.lean`, the `Op` type). So no statement can show the weaker forward secrecy of runs without one-time prekeys (the specification, §4.6 and §4.7). The model of Fiedler and Günther ("Security Analysis of Signal's PQXDH Handshake", PKC 2025, §4.2) has such an oracle, `CorruptSSKey` | a game with a corruption oracle (#134) |
| `syntheticAeadRoles`, `P.aead` | modelling choice | the synthetic UAKE/AEAD wrapper and its key roles; production has no such ciphertexts | a correspondence with production's first message |

## Own code without a Lean body

The honest run and the specialized first-message correctness statement `pqxdh_correct_extracted`
reach five functions of libsignal's own Rust that have no Lean body: three helpers that translation
patches add around calls to outside crates — `crypto::hkdf_sha256` (one call to the `hkdf` crate),
`curve25519::sha512_parts` of libsignal-core (an `update` loop and `finalize` over `sha2`), and
`crypto::hmac_sha256_parts` of libsignal-protocol (an `update` loop and `finalize` over `hmac` and
`sha2`) — plus Signal's two `signal_crypto::aes_cbc` wrappers (`aes_256_cbc_encrypt` and
`aes_256_cbc_decrypt` in `rust/crypto/src/aes_cbc.rs`, which choose CBC mode, PKCS#7 padding, and
length checks over `aes` and `cbc` and stay opaque because extraction does not translate
`cbc::Decryptor`).
The XEdDSA signer and verifier, `PrivateKey::calculate_signature` and
`PublicKey::verify_signature_for_multipart_message` with `curve25519::PrivateKey::{calculate_signature,
verify_signature}`, are extracted with their bodies: the patch `core-curve_curve25519-sha512_parts`
replaces each of their three SHA-512 states by a call to `sha512_parts`, and the curve25519-dalek
items their bodies call are bound to upstream's translated definitions on the `«64bit-tables»`
configuration (section "Upstream `dalek-cryptography/curve25519-dalek` trust" below), so the
verifier's closure is the three standard axioms and `sha512_parts`, and the signer's adds the
x25519-dalek items that `curve25519::PrivateKey::from` and its own call of `StaticSecret::to_bytes`
reach, which `X25519SecretContract` covers. `PrivateKey::calculate_agreement`,
`PublicKey::is_torsion_free` and `kem::KeyPair::generate` are extracted with their bodies too; the
first two call items of x25519-dalek (under the two contracts on x25519-dalek) and upstream
`dalek-cryptography/curve25519-dalek`, and `KeyPair::generate` calls the Kyber-1024 key generation of
`kyber1024::Parameters`, which stays opaque (one call into `libcrux-ml-kem`). `encapsulate` and
`decapsulate` of `kem::kyber1024::Parameters` have extracted bodies. These call the `libcrux-ml-kem`
primitive, whose three types and six functions are axioms in the closures. The contracts above state
everything that the statements assume about the signer, the verifier, `hkdf_sha256` and the two Kyber
wrappers, and no proof covers SHA-512, HKDF or the `libcrux-ml-kem` functions. A proof of
`SignTotal`, `VerifyTotal` or `SignVerify` from the extracted bodies needs a contract on SHA-512 and
upstream's curve25519-dalek specifications. `SignVerify` assumes that if `PrivateKey::public_key`
derives `pk` from `sk` and `PrivateKey::calculate_signature` returns a signature on a message under
`sk`, then `PublicKey::verify_signature` (which calls `verify_signature_for_multipart_message`)
returns `true` for `pk`, that message and that signature.

Five further functions of libsignal's own code appear in the printed closures of the statements on
the extracted code with no contract: the `prost::Message` methods of
`proto::storage::SessionStructure` (`clear`, `encode_raw`, `encoded_len` and `merge_field`),
generated at build time by `prost-build` from `rust/protocol/src/proto/storage.proto`, and the
default trait method `GenericSignedPreKey::deserialize` of libsignal-protocol. No hypothesis speaks
of any of those five functions, so no statement assumes anything about what they return. The four
`SessionStructure` methods appear because extracted definitions that the statements mention pass the
`prost::Message` instance that holds them as fields. `GenericSignedPreKey::deserialize` appears only
through the dictionaries of the prekey records, and no step or run calls it (see below). The two
`KeyKind::key_length` methods of `kem::Public` and `kem::Secret` have extracted definitions and are
not in the closures. Only `kem.Key.deserialize` calls `key_length`. The
core entry points `pqxdh_initiate` and `pqxdh_accept` take Kyber keys as values. The record caller
decodes both tagged keys of Bob's Kyber prekey record with `key_pair`, which calls
`kem.Key.deserialize` and the extracted `key_length`, so the statements on Bob's step with prekey
records cover that decoding. The four `SessionStructure` methods enter through Bob's session search.
The honest run passes `SessionRecord::new_fresh`, and `reuse_matching_session_new_fresh` proves that
the search returns `Ok false` on that fresh record without reaching the decoding or archiving
branches. Separately, the standalone stored-session specifications (`find_previous_session_spec`,
`promote_old_session_spec`, `promote_matching_session_spec`, `reuse_matching_session_spec`, and
`bobStep_stored_session_reuse`, none of which enter any security headline) do not assume universal
`prost` contracts; they condition only on path-guarded per-input factual trace premises
(`ArchivePrefixUnmatched`, `FindPreviousDecodeTrace`, `HasFirstArchiveMatch`,
`PromoteOldEncodeTrace`) on the `prost.message.Message.{decode,encode_to_vec}.external` calls
actually executed on non-matching archive branches, while `promote_matching_session_current_hit_spec`
proves the current-session hit branch with `0 sorryAx` and zero `prost` or `alloc` premises. Details
are in `Protocols/CONTRACTS.md` (sections 9 and 22) and `extraction-notes.md` ("Own code without a
body").

The closures of the statements on Bob's step with prekey records hold two leaves that no step calls.
The extracted dictionaries `signedRecordInst` and `kyberRecordInst` of the trait
`GenericSignedPreKey` carry every default method of the trait. The method
`GenericSignedPreKey.public_key.default` reaches `Shared0T.Insts.CoreConvertAsRef.as_ref`, through
the `AsRef<[u8]>` bound of the key decoder, and `GenericSignedPreKey.deserialize.default` reaches
`state.signed_prekey.GenericSignedPreKey.deserialize.external`, which decodes a stored record from
its protobuf bytes. Neither `bobStep` nor `callerRunWith` calls either method: Bob's step reads the
records from his stores and decodes them with `key_pair`. The checks on the two dictionaries in
`rust/Libsignal/Specs/Protocol/State.lean` freeze the same two leaves. The leaf
`prost.message.Message.encode_to_vec.external` of the protobuf encoding is already in the closure of
Bob's step. Neither the honest-run statements nor any security headline assumes anything about these
leaves; only the standalone stored-session archive-promotion specifications above take path-guarded
factual trace premises on executed `prost.message.Message.{decode,encode_to_vec}.external` calls.

## Hand models of Rust's standard library and `subtle`

Functions of Rust's `core` and `alloc` libraries, and of the `subtle` crate, that the Aeneas library
does not model, given a Lean definition by hand in place of an axiom. A proof that unfolds one of
them relies on the definition giving the results of the Rust function. `extraction-notes.md` ("Lean
model choices") lists every such choice.

| Item | Kind | Describes | Status |
| --- | --- | --- | --- |
| `core::slice::{split_first, split_first_chunk}`, `core.slice.Slice.split_first` and `core.slice.Slice.split_first_chunk` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | `split_first`: `none` on an empty slice, else the first element and a slice of the rest. `split_first_chunk N`: `none` when the slice has fewer than `N` elements, else an array of the first `N` elements and a slice of the rest; for `N = 0`, an empty array and the whole slice. The only extracted caller is libsignal-core's `PublicKey::deserialize`, which the extracted code of Bob's step, the callers' steps and the session set-up reaches | checked against the results that the core library documents; `signedPreKeyRecord_key_pair_new` and `preKeyRecord_key_pair_new` (`rust/Libsignal/Proofs/Protocol/State/PreKeyRecords.lean`) and the fixture `bobStep_signed31` (`ProtocolsTest/PQXDH/RecordFixtures.lean`) unfold both |
| `<str as ToOwned>::to_owned` (`alloc`), `Str.Insts.AllocBorrowToOwnedString.to_owned` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | returns the Lean string with the bytes of the slice when they are valid UTF-8, and panics otherwise. A Rust `&str` is valid UTF-8, so no Rust call reaches the panic; allocation failure is not modelled. The body comes from SPQR-verify (`Protocols/ATTRIBUTION.md`). It replaces the contract `ToOwnedTotal`, which is false for this model. `session_core::required_kyber_ciphertext` calls it on every run of Bob's step, and `pqxdh_accept` calls it in its rejection branch for a non-canonical ephemeral key | checked against `library/alloc/src/str.rs:252-255`; `rust/Libsignal/Proofs/Std/Alloc/Str/ToOwned.lean` proves its result on every string literal (`to_owned_toStr`) and that it panics on the byte `0xFF`; `callerSteps_joint_ok` uses `to_owned_toStr` |
| `Result::ok` (`core`), `core.result.Result.ok` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | `some v` on `Ok v` and `none` on `Err e`; always returns, with no step for the destructor of `e`. In Rust, `ok` drops the error, and a destructor can have side effects, fail to terminate or panic, so the model describes the Rust call only when dropping the error terminates and has no observable effect. That holds for `uuid::Error`, the error of the call on the result of `Uuid::try_parse` in `ServiceId::parse_from_service_id_string` (`rust/core/src/address.rs:270`), the only call of `ok` that the account check reaches. Any use at another error type must establish the same property for that type. The body comes from SPQR-verify (`Protocols/ATTRIBUTION.md`) | checked against `library/core/src/result.rs:709-718` and `library/core/src/ops/drop.rs:223-231`, and for the error type against `uuid` 1.23.4 `src/error.rs:5-38`; `rust/Libsignal/Proofs/Std/Core/Result/Ok.lean` gives both results |
| `str::{len, as_bytes}` (`core`), `core.str.Str.len` and `core.str.Str.as_bytes` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | `as_bytes` returns the bytes of the `Str` (a `Slice U8` in Aeneas); `len` returns their number. Both always return, because a slice holds at most `Usize.max` elements. The account check reaches them through `ServiceId::parse_from_service_id_string` | checked against `library/core/src/str/mod.rs:155-157, 514-517`; `rust/Libsignal/Proofs/Std/Core/Str/Len.lean` gives the results |
| `str::split_at` (`core`), `core.str.Str.split_at` and its test `core.str.Str.isCharBoundary` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | the first `mid` bytes and the rest when `mid` is a character boundary (`0`, the length, or the index of a byte that is not a UTF-8 continuation byte), and a panic otherwise, including past the end. `isCharBoundary` transcribes `str::is_char_boundary` with the test `(b as i8) >= -0x40`. `strip_pni_prefix` calls it at index 4 after the bytes `PNI:` | checked against `library/core/src/str/mod.rs:375-398, 860-865, 941-949, 999-1009` and `library/core/src/num/mod.rs:1229-1232`; `rust/Libsignal/Proofs/Std/Core/Str/SplitAt.lean` states the boundary test, the two results, and fixtures that panic inside `"é"` and past its end; `strip_pni_prefix_ok` shows that index 4 after `PNI:` is a boundary on valid UTF-8 |
| `<String as Deref<Target = str>>::deref` (`alloc`), `alloc.string.String.Insts.CoreOpsDerefDerefStr.deref` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | the slice of the UTF-8 bytes of the string, built as `toStr` builds a string literal, when it has at most `Usize.max` bytes, and a panic otherwise. A Rust `String` holds at most `isize::MAX` bytes, so no Rust call reaches the panic. The account check calls it on the name of each protocol address | checked against `library/alloc/src/string.rs:1073-1077, 2892-2898`; `rust/Libsignal/Proofs/Std/Alloc/String/Deref.lean` gives the result and the panic, `deref_toStr`, the round trip `to_owned_deref` with `str::to_owned`, and the validity of the bytes as UTF-8; `AddressFitsInMemory` is the bound on the names |
| `ConstantTimeEq for i32` (`subtle` 2.6.1), `I32.Insts.SubtleConstantTimeEq.ct_eq` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | returns upstream's `Choice` (`1#u8` when equal, `0#u8` otherwise), the value of the branch-free comparison; timing is not modelled. `ConstantTimeEq for PublicKey` calls it as `0.ct_eq(&1)` only when the key types differ, which no Djb key reaches | checked against `subtle` 2.6.1 `src/lib.rs:344-366, 372`; `rust/Libsignal/Proofs/Subtle/ConstantTimeEq.lean` gives the value |

## Other hand models of library functions

Further functions of Rust's `core` and `alloc` libraries, and of the `uuid` and `derive_more`
crates, that have a Lean definition by hand in place of an axiom, with the same reliance as the
section above. `extraction-notes.md` ("Lean model choices") gives the Rust body that each follows.
The two tables together name every definition with a `rust_fun` attribute in the hand-maintained
files `rust/Libsignal/Translated/*/FunsExternal.lean` and `rust/Libsignal/Translated/Shared/*.lean`.
`scripts/ledger-check.py` fails when one is missing, so a new hand model needs a row.

| Item | Kind | Describes | Status |
| --- | --- | --- | --- |
| `core::slice::{first_chunk, split_last_chunk}`, `core.slice.Slice.first_chunk` and `core.slice.Slice.split_last_chunk` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | `first_chunk N`: `none` when the slice has fewer than `N` elements, else an array of the first `N` elements (`List.take`). `split_last_chunk N`: `none` when the slice has fewer than `N` elements, else a slice without the last `N` elements and an array of those elements (`List.take` and `List.drop`) | follows the results that the core library documents; `signedPreKeyRecord_key_pair_new` and `preKeyRecord_key_pair_new` (`rust/Libsignal/Proofs/Protocol/State/PreKeyRecords.lean`) and the fixture `bobStep_signed31` (`ProtocolsTest/PQXDH/RecordFixtures.lean`) unfold `first_chunk` |
| `<Box<[T], A> as Clone>::clone` (`alloc`), `BoxSlice.Insts.CoreCloneClone.clone` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | clones the elements from the first to the last and returns the first failure, as the `alloc` body does; Aeneas has no allocator value, so only the element clones are modelled | `rust/Libsignal/Proofs/Std/Alloc/Boxed/Clone.lean` gives the result; `start_responder_session` and the refinement of the callers' steps use it |
| `<Box<T, A> as AsRef<T>>::as_ref` (`alloc`), `Box.Insts.CoreConvertAsRef.as_ref` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | returns its argument: the `alloc` body returns `self`, and Aeneas models `Box<T, A>` and `&T` as `T` | `rust/Libsignal/Proofs/Std/Alloc/Boxed/AsRef.lean` gives the result |
| `<Vec<T, A> as AsRef<[T]>>::as_ref` (`alloc`), `alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | the slice of the elements, through the library's `Vec.deref` | unfolded in `rust/Libsignal/Proofs/Protocol/SessionCore/VerifyBundleSignatures.lean` and `Protocols/PQXDH/Correctness/Refinement.lean` |
| `<String as Clone>::clone` (`alloc`), `alloc.string.String.Insts.CoreCloneClone.clone` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | returns its argument: the clone holds the same characters; allocation failure is not modelled | Core's derived `Clone` of `ProtocolAddress` calls it |
| `<PhantomData<T> as Clone>::clone` (`core`), `core.marker.PhantomData.Insts.CoreCloneClone.clone` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | returns its argument, as the `core` body returns `*self` | unfolded in `rust/Libsignal/Proofs/Protocol/Kem/Key.lean` |
| `Option::map` (`core`), `core.option.Option.map` in `rust/Libsignal/Translated/Shared/Core.lean` | hand model | `none` on `none`; on `some x`, the result of calling the closure on `x`, wrapped in `some`, with the closure's failures | unfolded in `rust/Libsignal/Proofs/Protocol/SessionCore/RequiredKyberPreKeyId.lean` and `Protocols/PQXDH/Correctness/Refinement.lean` |
| `<Option<T> as Default>::default` (`core`), `core.option.Option.Insts.CoreDefaultDefault.default` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | `none` | the derived `Default` of `SessionStructure` calls it; no proof unfolds it |
| `Iterator::position` for slice iterators (`core`), `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | applies the predicate to the elements in order and stops at the first `true`, as the loop of the `core` iterator macros does | `find_receiver_chain_index` and `take_skipped_key` call it; no proof unfolds it |
| `u8::try_from(u32)` (`core`), `U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | the backend's checked conversion `core.num.tryFromUScalar .U8` | no proof unfolds it |
| `PartialEq for uuid::Uuid` (`uuid` 1.23.4), `uuid.Uuid.Insts.CoreCmpPartialEqUuid.eq` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | compares the 16 bytes, as the derived `PartialEq` of `struct Uuid([u8; 16])` does | `rust/Libsignal/Proofs/Core/Address/ServiceIdEq.lean` unfolds it |
| `Uuid::as_bytes` (`uuid`), `uuid.Uuid.as_bytes` in `rust/Libsignal/Translated/Shared/Uuid.lean` | hand model | the 16 bytes of the identifier | `as_bytes_spec` in the same file gives the result; `rust/Libsignal/Proofs/Core/Address/ServiceIdBinary.lean` uses it |
| `FnOnce::call_once` of `Into::into` passed as a function value (`core`), `P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | applies the function to the argument, as a call of a function item does | unfolded in `rust/Libsignal/Proofs/Protocol/State/Session/SessionState/SetUnacknowledgedPreKeyMessage.lean` |
| default methods `encode`, `encode_to_vec` and `decode` of `prost::Message` (`prost` 0.14.4), `prost.message.Message.encode.default`, `prost.message.Message.encode_to_vec.default` and `prost.message.Message.decode.default` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | each forwards to an external indexed by the types (`prost.message.Message.encode.external` and so on); Rust coherence allows one impl of the trait per type, so this is as general as one external per impl | states nothing about the encoding; the axioms `….external` stay in the closures |
| `TryRngCore::unwrap_err` default (`rand_core` 0.9.5), `rand_core_1.TryRngCore.unwrap_err.default` in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` | hand model | returns its argument: `rand_core` returns `UnwrapErr(self)`, and Aeneas models `UnwrapErr<R>` as `R` | no proof unfolds it |
| `TryFromReprError::new` (`derive_more` 2.1.1), `libsignal_core.derive_more.convert.try_from.TryFromReprError.new` in `rust/Libsignal/Translated/Core/FunsExternal.lean` | hand model | the error that holds its input | no proof unfolds it |

## Upstream `dalek-cryptography/curve25519-dalek` trust and recorded scope gaps

`libsignal-core`'s `curve25519_dalek` declarations (`scalar.clamp_integer`,
`edwards.EdwardsPoint`, `montgomery.MontgomeryPoint.to_edwards` and
`edwards.EdwardsPoint.is_torsion_free`, and, for the XEdDSA signer and verifier, the types
`edwards.EdwardsBasepointTable` and `scalar.Scalar`, the functions `edwards.EdwardsPoint.compress`,
`edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint`, `edwards.CompressedEdwardsY.as_bytes`,
`scalar.Scalar.from_bytes_mod_order_wide`, `scalar.Scalar.from_bytes_mod_order` (upstream's body with the
`«64bit-tables»` `reduce`), `scalar.Scalar.as_bytes`, `Scalar + Scalar`, `Scalar * Scalar`,
`&Scalar * &EdwardsBasepointTable` and `-EdwardsPoint`, and the constant
`backend.serial.u64.constants.ED25519_BASEPOINT_TABLE`), together with `subtle`'s `Choice`, `ConstantTimeEq` for
`u8` and `[T]`, `From<Choice> for bool`, and `core::option::Option`'s `Try::branch` and
`FromResidual::from_residual`, are bound to upstream `dalek-cryptography/curve25519-dalek` at
commit `0040d7b0` on its serial `64bit-tables` configuration. This introduces one upstream axiom
and carries three recorded scope gaps:

| Item | Kind | Describes | Status |
| --- | --- | --- | --- |
| `RustAx.subtle` (`ForHumans.Specs.External.Subtle.Contract` in `dalek-cryptography/curve25519-dalek`) | upstream axiom | upstream's axiomatized specifications for `subtle` (`From<Choice> for bool`, `ConstantTimeEq` for `u8` and `[T]`, `Choice` bitwise ops, `ConditionallySelectable`, etc.), replacing our former hand-written models of `Choice`, `From<Choice> for bool`, and `ConstantTimeEq` for `u8` and `[T]`. Enters the closures of theorems whose proofs use upstream's `subtle` specs (`subtleCallerStepsAxioms`, `subtleRecordCallerStepsAxioms`, `subtleRecordSessionSetupAxioms`, `isSameAccount_returns`, `PublicKey.eq_ok`, `ct_eq_u8_slice`, `agreementDerived_of_contracts`, `agreementTotal_of_contracts`, `torsionFreeTotal`, `derivedCanonical_of_contracts`, and the X25519 vector proofs). `clampIntegerContract` does not depend on `RustAx.subtle` | upstream trust boundary; closes when upstream extracts and proves `subtle` |
| `src/backend/serial/u64/field.rs` refactor difference against crates.io `curve25519-dalek` 5.0.0 | source-match gap | `Cargo.lock` pins crates.io `curve25519-dalek` 5.0.0 (git commit `07bef73f`, from the crate's `.cargo_vcs_info.json`), whereas upstream Lean proofs at `0040d7b0` extract `src/backend/serial/u64/field.rs` after a non-functional refactor (`square_limbs`, `SIXTEEN_P`/`p_times`). In the other reachable source files (`src/scalar.rs`, `src/montgomery.rs`, `src/edwards.rs`, `src/constants.rs`, `src/backend/serial/u64/{constants,scalar}.rs`, `src/backend/serial/curve_models.rs`), the reachable serial Rust bodies are the same text in both trees, compared before upstream's translation patches (`variable_base-mul.patch`, for example, renames one parameter). The SIMD backend is outside this comparison. The previous fork commit `19c37220` had the same `u64/field.rs` difference | closes when libsignal moves to `curve25519-dalek` 5.1.0; this does not close the SIMD assumption below |
| Source match of the items bound for the signer and the verifier | source-match gap | the comparison in the row above covers the bodies that `clamp_integer`, `to_edwards` and `is_torsion_free` reach. The items bound for the XEdDSA signer and verifier reach more code: `EdwardsPoint::compress`, `vartime_double_scalar_mul_basepoint` (`src/backend/serial/scalar_mul/vartime_double_base.rs`), the `Scalar` arithmetic and `from_bytes_mod_order_wide` (`src/scalar.rs`, `src/backend/serial/u64/scalar.rs`) and `ED25519_BASEPOINT_TABLE` (`src/backend/serial/u64/constants.rs`). Their bodies were not compared with crates.io 5.0.0 function by function; the files differ in text (for example, upstream's `vartime_double_base.rs` folds the NAF additions into a macro `add_naf_digit`) | open: compare these bodies, or close when libsignal moves to `curve25519-dalek` 5.1.0 |
| `x86_64` SIMD dispatch in `EdwardsPoint::is_torsion_free` and `EdwardsPoint::vartime_double_scalar_mul_basepoint` | backend assumption | `is_torsion_free` computes `(self * BASEPOINT_ORDER).is_identity()` through `variable_base_mul`, and the verifier's `vartime_double_scalar_mul_basepoint` calls `vartime_double_base_mul` (`src/backend.rs:267-277` in 5.0.0), which dispatches the same way. A build on `x86_64` with the SIMD backend enabled selects, at run time, the AVX2 path or the AVX-512 IFMA/VL path when the CPU supports it, and the serial path otherwise (`src/backend.rs:55-75,253-263` in 5.0.0). Upstream's Lean extraction and proofs cover the serial backend only, in four configurations (`curve25519_dalek_bits` 32 and 64, each with and without the `precomputed-tables` feature: `«32bit-tables»`, `«32bit-notables»`, `«64bit-tables»` and `«64bit-notables»`); this repository binds `«64bit-tables»`. Our bindings assume that the SIMD `variable_base_mul` and `vartime_double_base_mul` paths, where a build takes them, give the same results as the serial implementation | assumed; closes if upstream proves the SIMD backend or production builds with the serial backend |

## Modelling choices of the abstract model

Choices of the abstract model in `Protocols/Models/PQXDH/` that the theorems above rest on. None of them is
an admission.

| Item | Kind | Describes | Status |
| --- | --- | --- | --- |
| Single identity key, `Parameters.sig` | modelling choice | Bob's identity key pair signs his pre-keys and takes part in Diffie-Hellman, as in production; the signature scheme `Parameters.sig` draws its keys with `dhKeygen`, so completeness and unforgeability of `P.sig` refer to Diffie-Hellman identity keys | matches production's key use |
| Joint EUF-CMA of the identity key (hop 3) | premise | hop 3 (`sigForgeProb_le_sig`) bounds the signature forgery probability directly by the explicit reduction `(SigReduction.sigAdversary P msg hasOPK A).advantage.toReal` in `SignatureAlg.jointUnforgeableExp` for `P.sig` (signing queries and agreement queries `Y ↦ DH x Y` on the one key pair, with no freshness condition on agreement queries, and a win by a valid signature on a message that was never signed). The signature forgery event compares signed keys and not signature bytes, because XEdDSA signatures are malleable. The companion `sigForgeProb_le_sig_within` (via deferred `sigAdversary_within`) bounds oracle query counts (`SigQueries`) only, with no running-time bound (#41) | reduction-form theorem proved; query bound `sigAdversary_within` deferred; the Full realization states the same premise as `jointSigForgeExp` |
| Original-key partnering, `originalKeyPartnering` | modelling choice | hop 1 starts from the experiment `PartneredExp` over this partnering, and the forgery events of hops 1 and 2 use its test of an authentication partner: Alice's challenge session and a session of Bob are partners when both accepted with the same associated data and the same key material `km`, the input of `P.kdf`, which each session context stores; an authentication partner must have accepted no later than Alice; the key identifiers, the signatures and the bytes of an unsigned one-time pre-key are not authenticated | the same relation as the Full realization's `fullPartnering`, which takes `km` from the entry-point call |
| Full EC key generation and abstract-generator relation | open bridge obligation | the abstract model draws identity, signed and one-time keys with `dhKeygen`, a uniform exponent; the Full realization draws with `P.ecKeygen`, whose distribution, public/private relation (`ECKeyPairValid`), clamping and generator assumption are separate. No correctness statement uses the distribution of a curve25519 key: they use only `ECKeyPairValid` and the contract `GenerateTotal`. They use `ECKeyPairValid` on the support of `P.ecKeygen` or, in the correctness statements that take the curve25519 identity and prekey pairs as fixed data of the inputs `c`, among them `pqxdh_keyAgreement_correct_extracted`, as a hypothesis on each of these pairs. They use `GenerateTotal` in the `wrapperAgreement_*` statements, where Core's `generate` draws Alice's ephemeral key, and in those statements on fixed inputs `c`, where it draws Alice's base key pair in the callers' steps; the four extracted correctness statements take `X25519SecretContract` in its place, from which `generateTotal_of_contracts` (using `clampIntegerContract`) proves it. So for the correctness statements (#72) the difference is a modelling choice. The restated security statements of the Full realization (#84) run the model theorems at `codeOps P.withCodeKeygen` and take `CoinsDrawsFresh` (which implies `CoinsDrawsUniform`), a premise on the bytes that Core's `generate` and Kyber encapsulation read across Alice's attempts, so that the experiment and the premises draw keys with the same distribution. These premises are then assumptions on X25519 with its own key generation. The relation between these premises and the uniform exponent of the abstract model is a separate proof, which the bridge of #84 must give | open: the bridge of #84; no statement transfers results on the uniform exponent to production |

## How to check

From the repository root:

```
rg -n -g '*.lean' 'sorry|axiom|native_decide|set_option' Protocols Protocols.lean ProtocolsTest ProtocolsTest.lean > admissions.log
python3 scripts/ledger-check.py admissions.log
```

The first command lists the candidate lines for admissions. `scripts/ledger-check.py` counts an admission on a
listed line when the line's executable text, with the comments of its file blanked, contains `sorry` or
`sorryAx` as a word, `axiom` as a declaration keyword (after optional attributes and modifiers), or
`native_decide` or `set_option`. So an explicit `sorryAx` term counts. The `sorryAx` in an axiom list that
`#guard_msgs` records in a doc comment does not count, and neither do the `#print axioms` commands of the spec
summaries and of the axiom checks. The scanner keeps string and character literals and quoted identifiers `«…»`, so a comment marker
inside one opens no comment. The script also compares the pins in the State table with `lean-toolchain` and
`lake-manifest.json`. `python3 scripts/ledger-check.py --self-test`, which CI runs first, checks the scanner on
fixed cases.
