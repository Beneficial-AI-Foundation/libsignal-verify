# Attribution

This repository is released under the GNU Affero General Public License 3.0, see `LICENSE` in the
project root. The files listed here were ported from other projects and keep their own licence.

## Galois Inc., libsignal-docs-and-models

- Source: <https://github.com/GaloisInc/libsignal-docs-and-models>, commit
  `e82e566ff4f1db69b2638c5813249a4d4497b14f`.
- Ported through the Beneficial AI Foundation fork <https://github.com/Beneficial-AI-Foundation/PQXDH-model>,
  commit `f8625935808bff4a85f9a59f751dac81d03384ca`. Its parent is `e82e566ff4`, and it exists only in
  the fork. It changes CI, blueprint, documentation, Lake and script files, so each file listed below is
  the same at both commits.
- Copyright (c) 2026 Galois Inc. Author Ben Hamlin.
- Licence: Apache License 2.0, text in `LICENSES/Apache-2.0.txt`.
- The source repository has no NOTICE file.
- A file that mixes ported and new material lists both copyright holders, Galois Inc. and Beneficial AI
  Foundation, and both authors, Ben Hamlin and Alessandro D'Angelo.
- In every file under `Protocols/Models/PQXDH/`, Bob has one identity key that signs and does
  Diffie-Hellman, where the source gives him a separate signature key pair. The type parameters `SPK` and
  `SSK` and the fields `sigpkB` and `sigkB` are removed; the rows below name the other changes. The Galois
  source at commit `e82e566ff4` keeps the separate-key model as a reference; it makes no production claim.
- The source's security theorems (`PQXDH/Spec/UAKE/Security.lean`) and its hops 5 and 6
  (`PQXDH/Spec/UAKE/SecurityLemmas/DHHops.lean` and `PQHops.lean`) were ported and are now removed
  from this repository. The model with fallible primitives in `Protocols/Models/PQXDHGen/` states
  the security bounds.

| File here | File there | Changes made here |
| --- | --- | --- |
| `Protocols/Models/PQXDH/Basic.lean` | `PQXDH/Spec/Basic.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, docstrings say "model" for the Lean side; `sign` and `verify` are fields and the signature scheme `Parameters.sig`, new here, draws its keys with `dhKeygen`; `setup` and `publish` sign with Bob's identity key and `initiate` verifies with it; the module note on key reuse rewritten; `SessionContext` stores the key material `km` that `initiate` and `accept` pass to `P.kdf` |
| `Protocols/Models/PQXDH/UAKE/Correctness.lean` | `PQXDH/Spec/UAKE/Correctness.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, docstrings say "model" for the Lean side |
| `Protocols/Models/PQXDH/UAKE/CorrectnessLemmas.lean` | `PQXDH/Spec/UAKE/CorrectnessLemmas.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, module docstring says "model", the proofs of `run_support_initiator` and `run_support_recipient` adapted to the finished-sender flag of `Party.runHonestLoop`; `sig_perfectlyComplete_iff` and `mem_support_setup_iff` are new here, and the completeness steps use Bob's identity key |
| `Protocols/Models/PQXDH/UAKE/Defs.lean` | `PQXDH/Spec/UAKE/Defs.lean` | header rewritten, import paths, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, docstring path and paper link updated; `initiator` and `recipient` keep the session context after they accept; `Adversary.OpensAtMost` moved to `ToVCVio/CryptoFoundations/AKE/UAKE/OpeningBudget.lean` |
| `Protocols/Models/PQXDH/UAKE/Projection.lean` | `PQXDH/Spec/UAKE/Defs.lean` (`initiator`, `recipient`) | `initiatorKeyOnly` and `recipientKeyOnly` copy the two parties as they were before they kept their session context; the simulation and projection lemmas are new here |
| `Protocols/Models/PQXDH/UAKE/SecurityLemmas.lean` | `PQXDH/Spec/UAKE/SecurityLemmas.lean` | header rewritten, import paths, module docstring says "model", describes hops 1 to 4 only and the forgery branch over original-key partnering, states that hop 3 is proved in reduction form and refers to `pqxdh_secure_kem`; the imports of hops 5 and 6 dropped |
| `Protocols/Models/PQXDH/UAKE/SecurityLemmas/Games.lean` | `PQXDH/Spec/UAKE/SecurityLemmas/Games.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, the replay example in the docstring of `pqpkGuessed` qualified by the one-time key, `honestBundle` compares the signed keys of a bundle and no signature bytes, with the docstrings of `honestBundle`, `sigForgeExp` and `forgeHonestGoodExp` updated; `forgeExp`, `forgeHonestGoodExp` and `indistExp` use original-key partnering (`challengePartnered`, `finalizePartnered`) in place of transcript matching |
| `Protocols/Models/PQXDH/UAKE/SecurityLemmas/SharedHops.lean` | `PQXDH/Spec/UAKE/SecurityLemmas/SharedHops.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, `pqpkGuessedProb_le` proved with the lemmas of the new `SecurityLemmas/KeyGuessing.lean`, its unused `[SampleableType K]` dropped, and its docstring rewritten; `sigForgeProb_le_sig` restated directly in reduction form over `SigReduction.sigAdversary` (with query-bounded companion `sigAdversary_within` / `sigForgeProb_le_sig_within`), its unused `[DecidableEq S]`, `[SampleableType K]` and `[Inhabited S]` dropped, and proved by the reduction of `SecurityLemmas/SigReduction.lean`, with a new docstring; the hop-2 docstring updated; hop 1 bounds the partnered advantage; the docstrings name no security theorem |
| `Protocols/Models/PQXDH/UAKE/SecurityLemmas/SigReduction.lean` | `PQXDH/Spec/Basic.lean` (`setup`, `publish`, `accept`), `PQXDH/Spec/UAKE/Defs.lean` (`recipient`, `initiator`) | `setupSim`, `publishSim`, `acceptSim`, `recipientSim` and `initiatorSim` copy these definitions, with queries to the signing and agreement oracles in place of the identity secret and with lifts into the oracles of the reduction; the reduction, the state map, the invariant, the simulation equation and all proofs are new here |
| `Protocols/Models/PQXDH/UAKE/WellFormed.lean` | `PQXDH/Spec/UAKE/WellFormed.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, docstrings say "model" for the Lean side, two theorem docstrings that said "extracted" corrected, both proofs also discharge the pure-output conditions of `Scheme.WellFormed`, module and theorem docstrings name them |
| `Protocols/Models/PQXDH/UAKE/WellFormedLemmas.lean` | `PQXDH/Spec/UAKE/WellFormedLemmas.lean` | header rewritten, import path, namespace `PQXDH` renamed `Protocols.Models.PQXDH`, docstrings say "model" for the Lean side, four lemmas added stating that the model parties' output functions are pure, module docstring names them |
| `Protocols/Models/PQXDHGen/Construction.lean` (the section of the UAKE experiment, under its own notice) | `PQXDH/Spec/UAKE/Defs.lean` (`Message`, `initiator`, `recipient`, `uakeInitiator`) | `UMsg`, `initiator`, `recipient` and `uakeSim` follow the three-message UAKE wrapper (`bundle`, `initial`, `confirmation`), three-round scheme and party state transitions of `PQXDH/Spec/UAKE/Defs.lean`; the `Hooks` abstraction over an arbitrary monad, `PrekeyKind`, `AliceLT`, `BobLT`, `realHooks` and the fallible-primitive callers of `PQXDHGen` are new here; the section was moved with its notice from a file of its own into `Construction.lean`, whose other parts are BAIF's |
| `Protocols/Models/PQXDHGen/Security/Games.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` (`finalize`, `Exp`), `PQXDH/Spec/UAKE/SecurityLemmas/Games.lean` (`transcriptStart`, `pqpkGuessed`, `challengePhase`) | `startTime`, `predicted`, `collCh`, `simRun`, `simChallenge` and `simOutcome` follow these precedents, the three `sim` definitions through `PartneredExp` and `finalizePartnered`, over the logged scheme; `uakeLogged`, `UAKELog`, `decapsErr`, `preHit` and the three experiments over the logged scheme are new here |
| `Protocols/PQXDH/Defs.lean` | `PQXDH/Aeneas/Full/UAKE/Defs.lean` (`Bytes`, `ECPub`, `Key`, `HandshakeKeys`, `rootKeyBytes`, `chainKeyBytes`, `pqrKeyBytes`, lines 68-71, 99-102, 220-227) | header rewritten, import paths, namespace `PQXDH.Aeneas.Full` renamed `Protocols.PQXDH`, module docstring added, only the seven declarations the KDF mirror uses are taken |
| `Protocols/PQXDH/Kdf.lean` | `PQXDH/Aeneas/Full/UAKE/SecurityDefs.lean` (`pubBytes`, `sliceOfKey`, `pubSlice`, `kdfInput`, `deriveHK`, `deriveKeys`, `DeriveKeysTotal`, lines 44-110) | header rewritten, import paths, namespace `PQXDH.Aeneas.Full` renamed `Protocols.PQXDH`, module docstring added, the source's `noncomputable section` replaced by `noncomputable` on `deriveHK` and `deriveKeys` only; theorem `deriveKeysTotal` is new here (not in the source): it proves `DeriveKeysTotal` from `HkdfSha256Contract` |
| `Protocols/PQXDH/Contracts.lean` | `PQXDH/Aeneas/Full/UAKE/CorrectnessDefs.lean` (`AgreeComm`, `SigModel`), `PQXDH/Aeneas/Full/UAKE/Assumptions.lean` (`extractedSig_signVerify`, `extractedSig_signTotal`, `encaps_toKey_isSome`, `decaps_toKey_isSome`), `PQXDH/Aeneas/Full/UAKE/SecurityDefs.lean` (`ECCanonicalSpec`, `EncapsTotalAll`) | restated as named contracts on the extracted leaves, never admitted: agreement commutes only on keys with derived public halves (`AgreementDerived`), canonicality only for derived keys (`DerivedCanonical`), and `SignTotal` and `SignVerify` keep the source's reasoning; the totality contracts on agreement, the torsion check, verification, Kyber and the standard library, every fault-or-value form, `GenerateTotal` for Core's key generator, and the exact specifications `ClampIntegerContract` (now proved from upstream `dalek-cryptography/curve25519-dalek`), `X25519SecretContract` and `X25519AgreementContract`, from which (together with upstream's torsion proofs) `AgreementDerived`, `AgreementTotal`, `TorsionFreeTotal`, `DerivedCanonical` and `GenerateTotal` are proved, are new here |
| `Protocols/PQXDH/Correctness/Full.lean` | `PQXDH/Aeneas/Full/UAKE/Correctness.lean` (`uakeInitiator_perfectlyCorrect`, `uakeRecipient_perfectlyCorrect`) | the two theorems restated as wrapper agreement with probability at least `1 - δ`, not conditioned on success, with contracts in place of `AgreeComm` and of perfect KEM correctness, and with the kind of Kyber prekey as a parameter; `coreHonestRun`, the success experiments and the two core statements are new here |
| `Protocols/PQXDH/Defs.lean` (additions of 30 October 2026) | `PQXDH/Aeneas/Full/UAKE/Defs.lean` (`ECPriv`, `ECKeyPair`, `IdKey`, `IdKeyPair`, `PQPub`, `PQPriv`, `PQKeyPair`, `InitiatorAgreement`, `ECKeyPairValid`) | taken as abbreviations of the extracted types; `JointKeys`, `AeadRoleKeys`, `syntheticAeadRoles` and `PQKeyPairShape` are new here |
| `Protocols/PQXDH/Kem.lean` | `PQXDH/Aeneas/Full/UAKE/Defs.lean` (`pqkem`, lines 233-247) | rebuilt as `kyberKem` in `RustOracleComp`: the returned `Result` values are kept instead of default-filled keys, and faults are lost mass; `kyberKem_correctExp_sound`, `KyberDeltaCorrect`, `kyberEncapsOn`, `kyberKemAfterGenerate` and `KyberDeltaCorrectAfterGenerate` are new here |
| `Protocols/PQXDH/Params.lean` | `PQXDH/Aeneas/Full/UAKE/Defs.lean` (`Parameters`, the `SampleableType` and `Fintype` instances for bytes and arrays, lines 52-64, 151-171) | parameters rebuilt with one identity key (no separate signature scheme) and no `ProbComp` wrappers; the array instances go through an explicit equivalence, since the pinned Aeneas `Array` is a structure; `EntryPoints` is new here |
| `Protocols/PQXDH/Construction.lean` | `PQXDH/Aeneas/Full/UAKE/Defs.lean` (`setup`, `publish`, `initiate`, `accept`, `confirm`, the four parties, `uakeInitiator`, `uakeRecipient`) | rebuilt in `RustOracleComp` instead of `ProbComp`: `runRaw`, `runRes`, `getRes`, the default-filled `pqkem` and `extractedSig` are not ported; one identity key signs and agrees; the generator state is in Alice's state, and Alice draws her ephemeral key with Core's `curve.KeyPair.generate` on it; completed states keep `JointKeys` and the call inputs; the one-time prekey is the one the message names; a signing error stops Bob from publishing; Bob also draws and signs a last-resort Kyber prekey in `setup`, and `KyberPrekeyKind` chooses it or a fresh one-time Kyber prekey for all his sessions, both new here |
| `Protocols/PQXDH/Security.lean` | `PQXDH/Aeneas/Full/UAKE/Security.lean` (the module docstring) | rewritten for the statements of `Protocols/PQXDH/Security/Full.lean`, with the changes listed in its row; the headline theorems `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted`, and the ε-form corollaries `pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted`, are new here |
| `Protocols/PQXDH/Security/Full.lean` | `PQXDH/Aeneas/Full/UAKE/Security.lean` (`uakeInitiator_secure_dh`, `uakeInitiator_secure_pq`) | `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem` (renamed from `uakeInitiator_secure_pq`) are proved by transport to the fallible-primitive model (`Protocols/Models/PQXDHGen/`) with an additive `+ Pr[⊥]` fault term, over original-key partnering, using narrow total outside-crate contracts, `CoinsDrawsFresh`, and explicit reductions for joint EUF-CMA, `GenODH`, `GenINDCCA`, `GenPRF`, and `INT_CTXT_D` in place of a group model, `hidKEM`, or all-adversary hardness premises; `fullExp`, `fullAdvantage`, `fullExp_noLostMass`, and the two `_total` corollaries (`uakeInitiator_secure_dh_total`, `uakeInitiator_secure_kem_total`, taking `Sha512PartsTotal` in place of `SignatureContracts`) are new here |
| `Protocols/PQXDH/Security/Defs.lean` | `PQXDH/Aeneas/Full/UAKE/SecurityDefs.lean` (`kdfPRF`, lines 136-141) | `kdfPRF` keyed by the Kyber secret on the HKDF of `H`; the joint EUF-CMA game, the oracle Diffie-Hellman game, `KyberBridge` and `FitsInMemory` are new here and replace `ECGroupModel`, `kdfPRFDH`, `KemPairModel` and `EncapsTotalAll` |
| `Protocols/PQXDH/Security/Witness.lean` | `PQXDH/Aeneas/Full/UAKE/SecurityLemmas.lean` (`pqxdh_initiate_toKdf`, `pqxdh_accept_toKdf`) | the order of the agreements follows the two lemmas, restated as specifications of one call without the group model; the witness theorems, the session identifiers and `fullPartnering` are new here |
| `Protocols/ToMathlib.lean` | `PQXDH/ToMathlib.lean` | header rewritten, module docstring added |
| `Protocols/ToVCVio/CryptoFoundations/AEAD.lean` | `ToVCVio/CryptoFoundations/AEAD.lean` | header rewritten, module docstring new here, IND-CPA challenge restricted to equal-length pairs (`EqualLengthChallenge`, new here), the four lemmas restated over explicit reductions (with `fallback` data for the two multiplicative ones) and proved; the reductions, their query-bound lemmas and the proof helpers are new here; the scheme argument of `INT_CTXT_D_Advantage` is implicit |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` | header rewritten, import paths, `Scheme.WellFormed` requires pure outputs, admissibility definitions from VCVio PR #476 added (see below), `agreementExp` added (new here), the docstring of `advantage` points to `distAdvantage` and to issues #29 and #30 |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/DistAdvantage.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` (`finalize`, `Exp`) | `finalizeGuess` and `FixedBitExp` follow `finalize` and `Exp` with the challenge bit as a parameter: they return the adversary's guess, and the hidden bit in the forgery case; the rest of the file follows secure-messaging (see below) |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Partnering.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` (`finalize`, `Exp`, `advantage`), `PQXDH/Spec/UAKE/Defs.lean` (`Adversary.OpensAtMost`) | `finalizePartnered` and `PartneredExp` follow `finalize` and `Exp` with a partnering relation and acceptance times in place of the ping-pong test; `partneredAdvantage` follows `advantage`, and `OpensAtMostPerPhase` has the body of `OpensAtMost`; `Partnering`, `acceptTime`, `authPartnered` and `revealedPartnered` are new here |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Budget.lean` | `PQXDH/Spec/UAKE/Defs.lean` (`Adversary.OpensAtMost`) | `Adversary.Within` generalizes the opening bound of `OpensAtMost` to the five query kinds of each stage, and `Adversary.Within.opensAtMostPerPhase` recovers `OpensAtMostPerPhase`; `PhaseBudget`, `Budget`, `WithinPhase` and the monotonicity lemmas are new here |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/OpeningBudget.lean` | `PQXDH/Spec/UAKE/Defs.lean` (`Adversary.OpensAtMost`) | moved from the model's `UAKE/Defs.lean` with its name, body and signature, and a docstring that says the budget is per stage; the count lemmas are new here |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/SessionPartnering.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` (`finalize`, `Exp`) | the experiment over a session partnering follows the shape of `Exp` and `finalize`; the partnering structure, its two instances and the equivalence lemmas are new here |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Party.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Party.lean` | header rewritten, `runHonestLoop` never steps a party after it reports `done = true`, `Party.PureOutput` added, the four `Party.runHonest*_of_stuck` lemmas added (new here) |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Transcript.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/Transcript.lean` | header rewritten |
| `ProtocolsTest/ToVCVio/CryptoFoundations/AKE/UAKE/TranscriptFixtures.lean` | `ToVCVio/CryptoFoundations/AKE/UAKE/TranscriptFixtures.lean` | header rewritten, import path |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Transport.lean` | `PQXDH/AKE/UAKE/Transport.lean` | header rewritten, import path, one `beta_reduce` that does nothing on Lean 4.31 removed, `runHonestLoop_transport` generalised over the finished-sender flag, identity lemmas `InitResult.map_id`, `StepResult.map_id`, `Sim.refl` and `Adversary.transport_id` added (not in the source) |
| `Protocols/ToVCVio/CryptoFoundations/HardnessAssumptions/DiffieHellman.lean` | `ToVCVio/CryptoFoundations/HardnessAssumptions/DiffieHellman.lean` | header rewritten, namespace `PQXDH.DiffieHellman` renamed `DiffieHellman` |
| `Protocols/ToVCVio/OracleComp/QueryTracking/Structures.lean` | `ToVCVio/OracleComp/QueryTracking/Structures.lean` | header rewritten |

## Verified-zkEVM, VCVio pull request #476

- Source: <https://github.com/Verified-zkEVM/VCVio/pull/476>, head commit
  `17b53734961eca3c8b74caed864d92f8ce40e9aa`. The pull request merged on 2026-10-20 as
  `abed2e31190f6bb0104338351f52aca15407f0ef`.
- Copyright (c) 2026 Galois Inc. Author Ben Hamlin (`Defs.lean`). Copyright (c) 2026 Devon
  Tuma (`Runtime.lean`).
- Licence: Apache License 2.0, text in `LICENSES/Apache-2.0.txt`.

| File here | File there | Changes made here |
| --- | --- | --- |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Defs.lean` | `VCVio/CryptoFoundations/AKE/UAKE/Defs.lean` | `HonestCompletionExp`, `Scheme.HonestlyCompletes` and `Scheme.Admissible` only, docstrings rewritten |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Runtime.lean` | `VCVio/CryptoFoundations/AKE/UAKE/Runtime.lean` | `RuntimeCoherent` and `runtimeCoherent_probComp` as upstream; the corollary is named `forall_mem_support_evalDist` instead of `ae_of_forall_mem_support` and takes `p` implicitly; docstrings rewritten |

## Beneficial AI Foundation, secure-messaging

- Source: <https://github.com/Beneficial-AI-Foundation/secure-messaging>, commit `8369ee7`. That repository
  uses Lean 4.35, with its own Mathlib and VCVio pins. This repository restates the declarations
  instead of importing them.
- Copyright (c) 2026 Beneficial AI Foundation.
- Licence: Apache License 2.0, as stated in the source file headers; text in `LICENSES/Apache-2.0.txt`.

| File here | File there | Changes made here |
| --- | --- | --- |
| `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/DistAdvantage.lean` | `SecureMessaging/AEAD/Defs.lean` (`securityExpFixedBit`, `distAdvantage`, `securityExp_evalDistEq_branch`, `securityExp_toReal_sub_half`, `guessAdvantage_eq_distAdvantage_div_two`, lines 301-378); the same pattern in `SecureMessaging/CKA/Defs.lean` (lines 857-933) | restated for the UAKE experiment over a runtime, with `Pr{let y ← ·}[y = ·]` and `Measure.boolDist` of the VCVio measure API: `FixedBitExp` takes the place of `securityExpFixedBit` and keeps the forgery and coin cases of `Exp`; `advantage_eq_distAdvantage_div_two` takes the place of `guessAdvantage_eq_distAdvantage_div_two` and holds under the `ProbComp` runtime; VCVio's `evalDist_boolBias_bind_coin` and `Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure` replace secure-messaging's `prEvent_uniformBool_branch_toReal_sub_half` |
| `Protocols/ToVCVio/CryptoFoundations/KEMCorrectness.lean` | `ToVCVio/CryptoFoundations/KeyEncapMech.lean` (`correctnessError`, `correctnessError_eq_zero_iff_perfectlyCorrect`, `deltaCorrect`) | `correctnessError_eq_evalDist_false_add_prFail` and the later lemmas are not copied; `one_sub_le_probOutput_of_deltaCorrect` is new here |

## Beneficial AI Foundation, SPQR-verify

- Source: <https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify>, commit
  `77e3634640e9b56069817973232dc0b50233fd90`.
- Copyright (c) 2026 The Beneficial AI Foundation.
- Licence: Apache License 2.0, text in `LICENSES/Apache-2.0.txt`. That repository releases its
  hand-written Lean code under Apache 2.0 and its Aeneas translation of SPQR (`SrcTranslated/Types.lean`
  and `SrcTranslated/Funs.lean`) under AGPL-3.0-only; the bodies below come from the hand-written
  `SrcTranslated/FunsExternal.lean`.

| File here | File there | Changes made here |
| --- | --- | --- |
| `rust/Libsignal/Translated/Protocol/FunsExternal.lean` (`Str.Insts.AllocBorrowToOwnedString.to_owned`) | `SrcTranslated/FunsExternal.lean` (`Str.Insts.AllocBorrowToOwnedString.to_owned`, lines 1526-1529) | the body copied unchanged; docstring rewritten, citing the Rust source of the pinned toolchain |
| `rust/Libsignal/Translated/Core/FunsExternal.lean` (`core.result.Result.ok`) | `SrcTranslated/FunsExternal.lean` (`core.result.Result.ok`, lines 1060-1064) | the definition copied unchanged; docstring extended, citing the Rust source of the pinned toolchain |

## Original Lean formalizations referencing published models

No third-party Lean source code was ported for the modules below; all definitions, reductions,
theorems, and fixtures are original formalizations in this repository:

- `Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/Scores.lean` and
  `Protocols/ToVCVio/CryptoFoundations/AEAD/Scores.lean`: reference the signed-advantage definition
  of Dodis and Fiore (2017, Definition 8) and VCVio's `boolBias`/`boolDist` API.
- `Protocols/Models/PQXDHGen/BAKE/*` and `Protocols/PQXDH/BAKE/*`: follow the multi-epoch prekey
  rotation and mixed one-time/last-resort bundle terminology of Hashimoto, Katsumata, and Wiggers
  (*Bundled Authenticated Key Exchange: A Concrete Treatment of (Post-Quantum) Signal's Handshake
  Protocol*, ePrint 2025/040).
- `Protocols/ToVCVio/CryptoFoundations/KEMBinding.lean`,
  `Protocols/ToVCVio/CryptoFoundations/AKE/FG/Defs.lean`, `Protocols/Models/PQXDHGen/FG/*`, and
  `Protocols/PQXDH/FG/*`: follow the multi-session key-indistinguishability and KEM binding
  terminology of Fiedler and Günther (PKC 2025) and Cremers, Dax, and Medinger (*Keeping up with
  the KEMs*, ACM CCS 2024).
