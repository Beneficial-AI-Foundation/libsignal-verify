/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Full
import Protocols.PQXDH.Security.Premises

/-!
# Code-side UAKE security of extracted PQXDH

Two headline theorems bound the advantage of every budget-bounded classical adversary against
`uakeCode`, the code-side UAKE scheme that runs the extracted caller steps
`Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`:

* `pqxdh_secure_dh_extracted` bounds the advantage by the advantages of named classical
  reductions against joint signature unforgeability, oracle Diffie-Hellman (`GenODH`), and AEAD
  ciphertext integrity (`INT_CTXT_D`), plus the statistical term
  `(β.ch.steps : ℝ) / 2 ^ 250`. It uses no security property of the KEM.
* `pqxdh_secure_kem_extracted` bounds the advantage by the advantages of named classical
  reductions against joint signature unforgeability, KEM IND-CCA (`GenINDCCA`), KDF
  pseudorandomness (`GenPRF`), and AEAD ciphertext integrity (`INT_CTXT_D`), plus statistical terms
  in the Kyber correctness error `δ`, the Kyber public-key guessing bound `εpk` (through
  `collTerm`), and `2 ^ 768 = Fintype.card Key ^ 3`. It uses no Diffie-Hellman advantage term.

Two corollaries, `pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted`, replace
each named advantage term by a constant `ε` that bounds the advantage of every adversary of its
game, with no limit on running time. Unlike the two headlines above and the model theorems in
`Protocols/Models/PQXDHGen/Security.lean` (where no hypothesis bounds every adversary of a game),
`pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted` are the only statements of
the code-side and fallible-primitive security stack whose premises bound every adversary of a
game. Each added game bound ranges over every adversary of its game, with no running-time limit.
Until the bounds carry a resource model, small values of `ε` in these game bounds are generally
unjustified for computational primitives, although a degenerate scheme, such as a toy AEAD whose
decryption always rejects, can meet a game bound with `ε = 0`. The reduction forms of the two
headlines are the statements whose right-hand sides can be small for concrete primitives. The
fixtures check the game bounds at `ε = 1`, which makes the numerical conclusions vacuous.

Both headline theorems take their premises in two records of
`Protocols/PQXDH/Security/Premises.lean`: `ExtractedContracts P prm (max 1 β.ch.challenges)`,
shared by both, and
`ExtractedKEMContracts P εpk δ`, for the KEM-based theorem only.

The advantage terms on the right-hand side are unquantified computational quantities, not hardness
premises: each term measures one named reduction in its own game, and neither theorem bounds those
terms. By contrast, the statistical terms come from premises on distributions. The generator
contract `CoinsDrawsFresh P (max 1 β.ch.challenges)` idealises the draws of Alice's threaded
generator, from a state drawn from `P.coins`, as independent and uniform for up to
`max 1 β.ch.challenges` draws; `genFreshAdvantage_genRed_eq_zero`
(`Protocols/PQXDH/Security/GenFreshZero.lean`) shows that this makes the generator game's advantage
`0`, so no `genFreshAdvantage` term appears in either bound. A domain `Dom` on which both generator
views are total contains every state drawn from `P.coins`. `pqKeyShape` fixes the shape of every
key pair in the support of `P.pqKeygen`, and `pkMaxProb` bounds by `εpk` the probability that
`P.pqKeygen` returns any given public key. `LibcruxKyberDeltaCorrect P δ` bounds by `δ` the
probability that Kyber decapsulation fails to recover the encapsulated secret.

Both theorems cover **classical adversaries only** and apply to both one-time
(`PrekeyKind.oneTime`) and last-resort (`PrekeyKind.lastResort`) Kyber prekeys. They restate
`uakeInitiator_secure_dh_total` and `uakeInitiator_secure_kem_total` of
`Protocols/PQXDH/Security/Full.lean`, which assemble the bounds from the frozen model theorems
`Protocols.Models.PQXDHGen.pqxdh_secure_dh` and `Protocols.Models.PQXDHGen.pqxdh_secure_pq` at
`codeOps P.withCodeKeygen` and drop the fault term via `fullExp_noLostMass`.

## Experiment and advantage

The experiment `fullExp` (`AKE.UAKE.PartneredExp` over `uakeCode`) models one initiator (Alice)
and one responder (Bob) with one fixed Kyber prekey kind `kind` (`PrekeyKind.oneTime` or
`PrekeyKind.lastResort`). The adversary `A` controls the network, receives Alice's long-term input
(including her identity key pair), and stays within the two-stage query budget `β` (`β.ch` before
the test key and `β.po` after it). The experiment draws a uniform challenge bit `b`, runs `A`'s
challenge stage, and then takes one of three branches:

* if Alice does not accept, the post stage runs with no key (`none`) in both worlds, and `A` wins
  if its guess equals `b` (a random guess wins with probability `1/2`);
* if Alice accepts without a matching, already-completed partner session of Bob, `A` wins;
* otherwise the post stage receives Alice's root key (`b = false`) or a uniform 32-byte key
  (`b = true`), and `A` wins if its guess equals `b`.

In both post-stage branches, if `A` has revealed the root key of a partner session of Bob, a fair
coin replaces the comparison of its guess with `b`. The advantage is `Adv(A) = |Pr[win] - 1/2|`
(`fullAdvantage`), which lies in `[0, 1/2]`. A right-hand side of `1/2` or more is vacuous.

## Fault mass `Pr[⊥]`

In `Protocols/PQXDH/Security/Full.lean`, `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem`
retain an additive fault term `(rustRuntime.prFail (fullExp …)).toReal`. Here **`Pr[⊥]` is the
probability that the experiment, run against the adversary, panics or does not terminate, from any
cause**. `fullExp_noLostMass` shows that `Pr[⊥] = 0` when the fault form's premises hold together
with `SignatureContracts` (supplying `VerifyTotal`), the three `libcrux` decapsulation contracts
(`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, and `LibcruxKyberDecapsTotal`, added in
the KEM-based total corollary alongside `LibcruxCiphertextRoundTrip`), `UuidTryParseTotal`, the
address-length premise (`AddressFitsInMemory`), and the fitting-messages premise
(`A.SendsFittingCodeMessages`).

## Input-domain premises

Three external input-domain premises remain explicit rather than derived from extracted code:

* `hA : A.SendsFittingCodeMessages` restricts every bundle sent by `A` in `stepT` or
  `stepChallenge` (in both stages) to Kyber public-key data of byte length strictly less than
  `Usize.max`, leaving room for the 1-byte tag that `serialize` adds. It checks no other field.
* The field `addrFits : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b` of
  `ExtractedContracts` restricts the two parties' protocol addresses to UTF-8 lengths that fit in
  memory.
* `hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768` (KEM-based theorem only) keeps the adversary's
  step budget below `2 ^ 768`, so that a good Diffie-Hellman part of the KDF input made of three
  32-byte Diffie-Hellman outputs (768 bits, with no fourth output) exists outside the query list.
  The witness `codeFreshIn` (`Protocols/PQXDH/Security/Requirements.lean`) is computable: it scans
  `natToGIn 0`, …, `natToGIn L.length` by byte-list comparison, and `codeFreshIn_good` proves that
  the scan succeeds under `hβF`. The full KDF input is longer: it also carries the optional fourth
  Diffie-Hellman output and the 32-byte Kyber shared secret.

## Scope limits

* **Classical adversaries only.** Neither theorem models quantum adversaries or quantum oracle
  access. Both theorems keep the joint signature unforgeability advantage
  `(sigRed ...).advantage.toReal` on the right-hand side as a computational advantage term rather
  than a hardness premise. Dropping the Diffie-Hellman advantage terms in
  `pqxdh_secure_kem_extracted` leaves that classical joint signature advantage term in place.
* **Adversary capabilities and error interface.** The game has no corruption query and no
  randomness-reveal query, and the theorems make no forward-secrecy claim. They do not distinguish
  the forward-secrecy properties of one-time and last-resort Kyber prekeys. The game still exposes
  keys in three ways: the challenge stage gives the adversary Alice's long-term input `AliceLT`
  (her identity key pair, the identity key she pins for Bob, and her plaintext), Bob's public keys
  appear in his session messages, and `revealT` returns the root key of a completed responder
  session (making a partnered challenge non-fresh). Every step rejection collapses to a single
  rejection answer in the adversary interface, so caller-visible error distinctions and timing
  differences are outside the adversary interface.
* **Per-session prekey pairing.** In `uakeCode`, each responder session holds only the single
  `(EC, Kyber)` prekey pair opened for that session. Production Rust looks up EC one-time prekeys
  and Kyber prekeys independently by ID in shared stores. Cross-bundle mixing of an EC prekey from
  one published bundle with a Kyber prekey from another bundle is therefore outside the experiment.
* **Synthetic wrapper, associated data, and omitted KDF/MAC context.** The bundle-as-message
  transport, AEAD encryption of the initial plaintext, and Bob's confirmation message form a
  synthetic wrapper outside the extracted code. The tested key is the root key, and Alice accepts
  on receiving Bob's confirmation rather than when she sends as in production. The wrapper passes
  Alice's identity key, Bob's identity key, and Bob's Kyber prekey as associated data to `P.aead`.
  Integrity of that associated data is qualified by the AEAD ciphertext-integrity advantage
  (`INT_CTXT_D_Advantage`), not unconditional for every `P.aead`. Production puts no public key,
  prekey ID, or Kyber ciphertext into the handshake KDF input, and its message MAC covers the
  serialized identity keys `IK_A` and `IK_B` (with the message bytes) while omitting Bob's Kyber
  prekey `PK_B`, prekey IDs, and Kyber ciphertext, so production relies on KEM binding properties
  that this synthetic associated-data wrapper abstracts away. Optional
  `addresses = None` MAC verification and unauthenticated outer metadata (`registration_id`,
  `device_id`, and the low version nibble) are also outside the experiment.
* **Single prekey kind and absent signature domain separation.** Each theorem fixes one `kind`
  (`PrekeyKind.oneTime` or `PrekeyKind.lastResort`), so mixed runs combining both kinds are not
  modelled. In addition, production's Kyber prekey signature covers only the serialised KEM public
  key without domain-separating one-time from last-resort keys, and the bundle carries no role
  flag.
* **Cross-primitive identity key reuse.** Both `uakeCode` and the frozen model reuse a single
  long-term Curve25519 `IdentityKeyPair` for both X25519 Diffie-Hellman key agreement and XEdDSA
  prekey signing. The signature reduction accounts for this reuse under the joint
  signature-with-agreement-oracle game (`SignatureAlg.JointAdversary` /
  `SignatureAlg.jointUnforgeableExp`). The remaining reductions (`GenODH`, `GenINDCCA`, `GenPRF`)
  do not expose a signing oracle under the identity key. XEdDSA totality and completeness are
  stated as own-code theorems in `Protocols/PQXDH/XEdDSA.lean` from `X25519SecretContract` and
  `Sha512PartsTotal` (discharging `SignatureContracts`, with proofs currently deferred); upstream
  `curve25519-dalek` source-match gaps remain tracked in `Protocols/LEDGER.md`.
* **Handshake boundary.** The statements stop at the 96-byte handshake output (`root`, `chain`,
  `pqr`), which production derives with the hardcoded Kyber-1024 HKDF info label
  `WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024`. The immediate Double Ratchet step (Alice's
  sending ratchet DH against Bob's signed prekey and Bob's receive-side ratchet step that discards
  `chain_key`), SPQR V1 initialisation, the receive-side `spqr::recv` call on unauthenticated
  `pq_ratchet` bytes before the MAC check, and the initial message layer (AES-256-CBC with an
  8-byte truncated HMAC-SHA256, whose forgery floor is `q_dec / 2^64`) are not modelled.
* **No efficiency claim.** Lean proves the advantage inequalities and query bounds only. It makes
  no claim about the runtime efficiency of the named reductions.
* **Single tested session.** `fullExp` tests one key of one initiator session. No bound for
  several tested sessions is stated; a hybrid argument would multiply each bound by the number of
  tested sessions.
* **Typed messages; parser outside.** Messages are typed Lean records (`UMsg codeTypes C`,
  converted via `bundleFrom` and `wireFrom`). Wire parsing and protobuf deserialisation are outside
  the statements.
* **Fresh session record per responder step.** Every call to `Protocols.PQXDH.bobStep` runs on a
  fresh `SessionRecord`. Persistent unacknowledged `PreKeySignalMessage` re-wrapping across
  multiple messages, promotion of existing or legacy v3 sessions, and the 40-state session archive
  window are not modelled in the experiment. Standalone code-level properties of
  `reuse_matching_session` and `bobStep` on arbitrary records appear in
  `Protocols/PQXDH/Security/PromotionFacts.lean`.
* **Identity trust model.** Bob's identity store always trusts incoming identities, and Alice pins
  a single identity key.
* **Canonicality checks and Kyber decapsulation rejection.** `pqxdh_accept` checks canonicality on
  the incoming ephemeral `base_key` only, not on other Curve25519 keys. A tagged Kyber ciphertext
  is 1,569 bytes: the one-byte `Kyber1024` type tag `0x08` followed by the 1,568-byte ciphertext.
  `Kyber1024` is the only KEM key type that extracted `kem.KeyType` recognises. Before any
  `libcrux` call, extracted `kem.Ciphertext.deserialize` returns an explicit protocol error on an
  empty ciphertext, on any other leading tag byte, and on any length other than 1,569 bytes.
  Because only one type is recognised, the key-type comparison in `kem.KeySecret.decapsulate`
  cannot fail on a deserialised ciphertext. On a 1,569-byte `Kyber1024` ciphertext that does not
  match Bob's key, production uses Fujisaki-Okamoto implicit rejection: it returns a pseudorandom
  32-byte secret and fails only downstream at the Double Ratchet, SPQR, or inner message decryption
  and MAC check. The formal contract `LibcruxKyberDecapsTotal` guarantees only termination without
  panic and a 32-byte output. The IND-CCA advantage term does not supply implicit-rejection
  pseudorandomness either: on every decapsulation query other than the challenge ciphertext,
  `GenINDCCA` answers `o.decaps sk ct` identically in both worlds and varies only the challenge
  secret. Neither the totality contract nor the IND-CCA term therefore establishes that implicit
  rejection is pseudorandom or that later decryption or MAC check rejects.
* **Replay store timing.** For `PrekeyKind.lastResort`, the experiment's replay store records a
  `(kyber_pre_key_id, signed_pre_key_id, base_key)` triple when Bob completes (`bobEnc`). It does
  not reproduce production's ordering across separate identity, prekey, and session stores.
* **Kyber key generation and RNG idealisation.** `P.pqKeygen` stands for Kyber key generation,
  whose libsignal wrapper is not extracted. Bob's draws and signatures use fresh states from
  `P.coins`. Alice's draws thread one generator state across her attempts;
  `CoinsDrawsFresh P (max 1 β.ch.challenges)` idealises the OS generator for those draws as
  independent and uniform, and `genFreshAdvantage_genRed_eq_zero`
  (`Protocols/PQXDH/Security/GenFreshZero.lean`) removes the generator advantage term from both
  bounds.

## Setting, named bound terms, and replay wrapper

All four theorems in this file are stated over `C : UakeCodeSetting`
(`Protocols/PQXDH/Security/Full.lean`), with contract bundles `C.ExtractedContracts β` and
`C.KemContracts ε_kemPub δ_kem`, dotted budget helpers on `AKE.UAKE.Budget` (`β.numKemKeys`,
`β.kemCollisionTerm`, `β.totalRespSteps`), and `x25519PointBound = (2 ^ 250 : ℝ)⁻¹` (`= 1 / 2^250`).
The universal game-cap records `C.DHGameBounds` and `C.KemGameBounds` are used only by the two
ε-form corollaries (`pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted`). While
`C.advantage A` runs `fullExp` directly on `A`, each right-hand-side reduction `C.adv*` delegates
to `C.toModelSetting` on `A' = dropReplays C.kind A`: for `PrekeyKind.oneTime`, `A'` is `A`
reindexed to the model scheme with no filtering; for `PrekeyKind.lastResort`, `A'` answers locally
every initial message to Bob whose `(kyber_pre_key_id, signed_pre_key_id, base_key)` triple matches
a previously accepted one, and forwards every other query. For stage-specific oracle query caps,
`odhRed₅` makes at most `β.ch.steps` KDF derivations and `odhRed₆` makes at most
`β.ch.steps + β.po.steps`, while `ccaRed₅` makes at most `β.ch.steps` decapsulations and `ccaRed₆`
makes at most `β.ch.steps + β.po.steps`. `prfHitRed` returns `false` without making its final
fresh-input PRF query when `β.numKemKeys C.kind = 0` or when no target Diffie-Hellman input was
recorded (`st.dhA = none`).

Supporting lemmas in the code-side stack and `fullExp_noLostMass` currently have deferred proofs,
so both headline theorems depend on `sorryAx` together with the opaque extraction axioms.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT Hooks uakeSim
  AliceState BobState genPartnering DHReqs PQReqs ModelReqs mult collTerm GIn goodIn
  sigRed odhRed₅ odhRed₆ ccaRed₅ ccaRed₆ prfRed₅ prfRed₆ prfHitRed aeRed₅ aeRed₆
  genODHAdvantage genCCAAdvantage genPRFAdvantage
  sigOf GenODHAdversary GenCCAAdversary GenPRFAdversary)

namespace Protocols.PQXDH

open scoped Protocols.PQXDH

/-- Extracted-code partnered UAKE bound (`|Pr[fullExp = true] - 1/2|`) on libsignal's Rust PQXDH
(DH route, `Pr[⊥] = 0`, classical adversaries only; three-message UAKE confirmation wrapper):
  `Adv(A) ≤ Adv_sig + q_step / 2^250`
          `+ Adv_odh,auth + Adv_odh,ind + Adv_intctxt,auth + Adv_intctxt,ind`
Here `q_step = β.ch.steps` and `x25519PointBound = 2⁻²⁵⁰` bounds ephemeral X25519 agreement hits.
`hExt` assumes crate, RNG, and address contracts (no KEM hardness assumed) so, for adversaries
sending fitting messages (`hA`), `Pr[⊥] = 0`. Unpartnered accept wins directly; revealed partner
scores by fair coin. Each `Adv_*` wraps `A` in `dropReplays` (replays filtered for `.lastResort`,
no runtime claim); one tested session, fixed `C.kind`, no corruption (see module docstring). -/
theorem pqxdh_secure_dh_extracted
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hExt : C.ExtractedContracts β)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages) (hβ : A.Within β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A :=
  uakeInitiator_secure_dh_total C β hExt A hA hβ

/-- Extracted-code partnered UAKE bound (`|Pr[fullExp = true] - 1/2|`) on libsignal's Rust PQXDH
(KEM route, `Pr[⊥] = 0`, classical adversaries only; three-message UAKE confirmation wrapper):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth`
          `+ Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,auth + Adv_intctxt,ind`
For `.oneTime`, `N_KEM = β.ch.opens` and `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`; for
`.lastResort`, `N_KEM = 1` and `coll_KEM = 0`. `Adv_prf,hit` tests fresh-input PRF hits, `p_key =`
`(β.ch.steps + β.po.steps) / 2^768` (`2^768 = |Key|³`), and `hβF` ensures a fresh input outside
`totalRespSteps`. `hKem` gives KEM upper bounds `ε_kemPub`, `δ_kem`; `hExt` and fitting-message `hA`
imply `Pr[⊥] = 0`. Unpartnered accept wins; revealed partner scores by fair coin; one tested
session, fixed `C.kind`, no corruption, no `RevealRand`, synthetic wrapper (module docstring). -/
theorem pqxdh_secure_kem_extracted
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages)
    (hβ : A.Within β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) *
          ((δ_kem : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A :=
  uakeInitiator_secure_kem_total C β hExt hKem A hA hβ hβF

/-- Universal-cap (`ε`-form) corollary of `pqxdh_secure_dh_extracted` on the Diffie–Hellman route
(`|Pr[fullExp = true] - 1/2|`; classical adversaries only; three-message UAKE wrapper):
  `Adv(A) ≤ ε_sig + q_step / 2^250 + 2 · ε_odh + 2 · ε_aead`
Here `q_step = β.ch.steps`, `x25519PointBound = 2⁻²⁵⁰`, and `hBounds` caps every adversary `B` of
the joint signature, oracle-DH (`GenODH`), and AEAD ciphertext-integrity (`INT_CTXT_D`) games.
Unpartnered accept wins; revealed partner scores by fair coin; `hExt` and `hA` imply `Pr[⊥] = 0`.
Each `∀ B` cap has no running-time limit, so small `ε` values are unjustified without a resource
model; prefer `pqxdh_secure_dh_extracted`. Fixed `C.kind`, no corruption (see module docstring). -/
theorem pqxdh_secure_dh_eps_extracted
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hExt : C.ExtractedContracts β)
    {ε_sig ε_odh ε_aead : ℝ} (hBounds : C.DHGameBounds ε_sig ε_odh ε_aead)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages) (hβ : A.Within β) :
    C.advantage A ≤
      ε_sig + (β.ch.steps : ℝ) * x25519PointBound + 2 * ε_odh + 2 * ε_aead := by
  refine (pqxdh_secure_dh_extracted C β hExt A hA hβ).trans ?_
  calc _ ≤ ε_sig + (β.ch.steps : ℝ) * x25519PointBound + ε_odh + ε_odh + ε_aead + ε_aead := by
        gcongr
        · exact hBounds.sig _
        · exact hBounds.odh _
        · exact hBounds.odh _
        · exact hBounds.aead _
        · exact hBounds.aead _
    _ = _ := by ring

/-- Universal-cap (`ε`-form) corollary of `pqxdh_secure_kem_extracted` on the KEM route
(`|Pr[fullExp = true] - 1/2|`; classical adversaries only; three-message UAKE wrapper):
  `Adv(A) ≤ ε_sig + coll_KEM + N_KEM · (δ_kem + 2 · ε_cca + 3 · ε_prf + p_key) + 2 · ε_aead`
For `.oneTime`, `N_KEM = β.ch.opens`, `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`; for
`.lastResort`, `N_KEM = 1`, `coll_KEM = 0`. `p_key = (β.ch.steps + β.po.steps) / 2^768` (`|Key|³`),
`hβF` bounds `totalRespSteps`, `hKem` gives KEM bounds `ε_kemPub`, `δ_kem`, and `hExt` with
fitting-message `hA` (`< Usize.max`) gives `Pr[⊥] = 0`. `hBounds` caps every signature, CCA (2:
auth, ind), PRF (3: auth, ind, hit), and AEAD (2) adversary `B`; unpartnered accept wins,
revealed partner scores by fair coin. Each `∀ B` cap lacks a runtime limit (small `ε` needs a
resource model; prefer `pqxdh_secure_kem_extracted`); fixed `C.kind` (see module docstring). -/
theorem pqxdh_secure_kem_eps_extracted
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    {ε_sig ε_cca ε_prf ε_aead : ℝ} (hBounds : C.KemGameBounds ε_sig ε_cca ε_prf ε_aead)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages)
    (hβ : A.Within β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      ε_sig + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) *
          ((δ_kem : ℝ) + 2 * ε_cca + 3 * ε_prf + C.sessionKeyHitBound β)
      + 2 * ε_aead := by
  refine (pqxdh_secure_kem_extracted C β hExt hKem A hA hβ hβF).trans ?_
  generalize C.sessionKeyHitBound β = s
  calc _ ≤ ε_sig + β.kemCollisionTerm C.kind ε_kemPub
          + (β.numKemKeys C.kind : ℝ) *
              ((δ_kem : ℝ) + ε_cca + ε_cca + ε_prf + ε_prf + ε_prf + s)
          + ε_aead + ε_aead := by
        gcongr
        · exact hBounds.sig _
        · exact hBounds.cca _
        · exact hBounds.cca _
        · exact hBounds.prf _
        · exact hBounds.prf _
        · exact hBounds.prf _
        · exact hBounds.aead _
        · exact hBounds.aead _
    _ = _ := by ring

end Protocols.PQXDH
