import Verso
import VersoManual
import VersoBlueprint
import LibsignalVerifyBlueprint.Code
import Protocols.Models.PQXDHGen.Core
import Protocols.Models.PQXDHGen.Caller
import Protocols.Models.PQXDHGen.Honest
import Protocols.Realization.RustOracleComp
import Protocols.Realization.FaultRefinement
import Protocols.PQXDH.Defs
import Protocols.PQXDH.Params
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.Kem
import Protocols.PQXDH.Scheme
import Protocols.PQXDH.CallerSteps
import Protocols.PQXDH.CallerRefinement
import Protocols.PQXDH.SessionSetup
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256
import Libsignal.Translated.Shared.RandCore
import Libsignal.Translated.Shared.Rand
import Libsignal.Translated.Core.CurveProvider
import Libsignal.Translated.Protocol.FunsExternal

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Correctness: model with fallible primitives and extracted code" =>
%%%
tag := "correctness"
%%%

Under their hypotheses, the two main theorems of this chapter state key agreement for one
honest PQXDH run: both steps return key records with probability 1, and with probability at
least $`1 - \delta` the two sides hold the same keys at chain index 0. Neither theorem states
that Bob decrypts Alice's first message, which is the last step of Signal's specification of
PQXDH (Section 3.4).

# Key agreement for the model with fallible primitives

::::theorem "pqxdhgen_key_agreement_correct" (lean := "Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct") (uses := "pqxdhgen_types, pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_records, pqxdhgen_honest_run, pqxdhgen_joint, pqxdhgen_pq_keys_shape, pqxdhgen_alice_draw_valid, pqxdhgen_sign_valid, pqxdhgen_agree_symm, pqxdhgen_pub_canonical, pqxdhgen_derive_returns, pqxdhgen_fresh_no_reuse, pqxdhgen_honest, pqxdhgen_decaps_returns, pqxdhgen_kem_delta_correct")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct (part := "signature") -docstrings -comments
Let $`t` be carrier types, $`o` primitives over $`t`, $`c` inputs, and `valid`, `shape`,
`good` and `cipher` predicates on $`\mathrm{EC}(t)`, $`\mathrm{PQ}(t)`, $`t.\mathrm{Bytes}`
and $`t.\mathrm{CT}`. Let $`\delta \in [0, \infty]`. Suppose `PqKeysShape`, `AliceDrawValid`,
`SignValid`, `AgreeSymm`, `PubCanonical`, `DeriveReturns`, `FreshNoReuse`, `Honest`,
`DecapsReturns` and `KemDeltaCorrect` hold for these data and $`\delta`. Then
$$`\Pr[x \leftarrow \mathrm{honestRun}(o, c) : x.\mathrm{isSome} = \mathrm{true}] = 1`
and
$$`1 - \delta \le \Pr[x \leftarrow \mathrm{honestRun}(o, c) : \mathrm{joint}(x)].`
:::
::::

This theorem applies to one honest run on fixed inputs $`c`. It assumes every primitive
property as a hypothesis and says nothing about the extracted code, repeated sessions, or an
adversary.

Every repository definition behind this statement appears below, except `KeyMaterial`
(chapter 3). Lean computed the list and stopped at external libraries.

## Run

::::definition "pqxdhgen_honest_run" (lean := "Protocols.Models.PQXDHGen.honestRun") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_alice_steps, pqxdhgen_bob_steps, pqxdhgen_honest_stores, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestRun -docstrings -comments
For primitives $`o` and inputs $`c`, `honestRun` is the probabilistic computation in
$`\mathrm{ProbComp}(\mathrm{Option}(\mathrm{AView}(t) \times \mathrm{BView}(t)))` in which
Bob signs his encoded signed prekey, draws a Kyber key pair from `o.pqKeys` and signs its
encoding, and forms a bundle; Alice runs `aliceStepDraw` with trust `true`, her identity key
pair and no stored session; Bob runs `bobStep` on the resulting message with trust `true`,
`honestStores` and `o.fresh`. Any error, or a reused session on Bob's side, yields `none`.
Otherwise the run returns `some (av, bv)`.
:::
::::

::::definition "pqxdhgen_alice_steps" (lean := "Protocols.Models.PQXDHGen.aliceStepDraw, Protocols.Models.PQXDHGen.aliceStep, Protocols.Models.PQXDHGen.aliceCore") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceStepDraw -docstrings -comments
`aliceStepDraw` draws Alice's base key pair and Kyber encapsulation from `o.aliceDraw` on
`bundle.kyber`, runs `aliceStep`, and drops `AliceExit`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceStep -docstrings -comments
`aliceStep` checks trust and both bundle signatures, reads Alice's stored session and
identity, runs `o.account`, calls `aliceCore`, and tracks `AliceExit`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceCore -docstrings -comments
`aliceCore` runs Alice's three or four DH agreements, sets `AliceExit.encapsulated`, reads
`enc`, and calls `o.derive`.
:::
::::

::::definition "pqxdhgen_bob_steps" (lean := "Protocols.Models.PQXDHGen.bobStep, Protocols.Models.PQXDHGen.bobCore") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_messages_and_stores, pqxdhgen_honest_stores")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobStep -docstrings -comments
`bobStep` checks trust, session reuse, and version, reads Bob's stores, runs `o.account`, and
calls `bobCore`, with `none` for a reused session.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobCore -docstrings -comments
`bobCore` checks `o.canonical p.base`, runs Bob's three or four DH agreements, decapsulates
`p.ct`, and calls `o.derive`.
:::
::::

::::definition "pqxdhgen_honest_stores" (lean := "Protocols.Models.PQXDHGen.honestStores, Protocols.Models.PQXDHGen.orError") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_messages_and_stores")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestStores -docstrings -comments
`honestStores` returns `c.ikB` and the supplied prekeys on matching IDs in `c`, or the errors
of `o` on absent keys or other IDs. Under `open Classical in`, the ID equality tests are
classical.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.orError -docstrings -comments
`orError` maps `some a` to `.ok a` and `none` to `.error e`.
:::
::::

## Event

::::definition "pqxdhgen_joint" (lean := "Protocols.Models.PQXDHGen.joint") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.joint -docstrings -comments
The event `joint` holds on an output of `honestRun` if the output is `some (a, b)` with
$`a.\mathrm{keys} = b.\mathrm{keys}` (equal root, chain, chain index and post-quantum ratchet
keys) and $`b.\mathrm{keys}.\mathrm{index} = 0`. It is false on `none`.
:::
::::

## Hypotheses

::::definition "pqxdhgen_pq_keys_shape" (lean := "Protocols.Models.PQXDHGen.PqKeysShape") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.PqKeysShape -docstrings -comments
Given primitives $`o` and a predicate `shape` on $`\mathrm{PQ}(t)`, `PqKeysShape` holds if
every Kyber key pair $`k` in the support of `o.pqKeys` satisfies `shape k`.
:::
::::

::::definition "pqxdhgen_alice_draw_valid" (lean := "Protocols.Models.PQXDHGen.AliceDrawValid") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AliceDrawValid -docstrings -comments
Given primitives $`o` and predicates `valid`, `shape`, `good` and `cipher`, `AliceDrawValid`
holds if, for every Kyber key pair $`k` with `shape k` and every $`z` in the support of
`o.aliceDraw k.1`, there exist $`\mathrm{ek}`, $`\mathrm{ss}` and $`\mathrm{ct}` such that
$`z = (\mathrm{ok}\ \mathrm{ek},\ \mathrm{ok}\ (\mathrm{ss}, \mathrm{ct}))`, `valid ek`,
`good ss`, and `cipher ct`.
:::
::::

::::definition "pqxdhgen_sign_valid" (lean := "Protocols.Models.PQXDHGen.SignValid") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.SignValid -docstrings -comments
Given primitives $`o` and a predicate `valid` on $`\mathrm{EC}(t)`, `SignValid` holds if, for
every $`k` with `valid k`, every $`m \in t.\mathrm{Bytes}` and every $`z` in the support of
`o.sign k.2 m`, there exists $`\sigma` such that $`z = \mathrm{ok}\ \sigma` and
`o.verify k.1 m σ = true`.
:::
::::

::::definition "pqxdhgen_agree_symm" (lean := "Protocols.Models.PQXDHGen.AgreeSymm") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AgreeSymm -docstrings -comments
Given primitives $`o` and predicates `valid` and `good`, `AgreeSymm` holds if, for all
$`x, y \in \mathrm{EC}(t)` with `valid x` and `valid y`, there exists $`d \in t.\mathrm{Bytes}`
such that `good d`, `o.agree x.2 y.1 = .ok d`, and `o.agree y.2 x.1 = .ok d`.
:::
::::

The name `AgreeSymm` states less than its definition. Both agreements must succeed without
error and return the same value satisfying `good`.

::::definition "pqxdhgen_pub_canonical" (lean := "Protocols.Models.PQXDHGen.PubCanonical") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.PubCanonical -docstrings -comments
Given primitives $`o` and a predicate `valid` on $`\mathrm{EC}(t)`, `PubCanonical` holds if
`o.canonical k.1 = true` for every $`k` with `valid k`.
:::
::::

::::definition "pqxdhgen_derive_returns" (lean := "Protocols.Models.PQXDHGen.DeriveReturns") (uses := "pqxdhgen_ops, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.DeriveReturns -docstrings -comments
Given primitives $`o` and a predicate `good` on $`t.\mathrm{Bytes}`, `DeriveReturns` holds if,
for all $`d_1, d_2, d_3, \mathrm{ss}` satisfying `good` and every optional $`d_4` whose
element (if present) satisfies `good`, there exists $`k` such that
`o.derive d₁ d₂ d₃ d₄ ss = .ok k` and $`k.\mathrm{index} = 0`.
:::
::::

::::definition "pqxdhgen_fresh_no_reuse" (lean := "Protocols.Models.PQXDHGen.FreshNoReuse") (uses := "pqxdhgen_ops, pqxdhgen_messages_and_stores")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.FreshNoReuse -docstrings -comments
Given primitives $`o`, `FreshNoReuse` holds if `o.reuse m o.fresh = (.ok false, o.fresh)` for
every wire message $`m`.
:::
::::

::::definition "pqxdhgen_honest" (lean := "Protocols.Models.PQXDHGen.Honest") (uses := "pqxdhgen_ops, pqxdhgen_inputs")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Honest -docstrings -comments
Given primitives $`o`, a predicate `valid` on $`\mathrm{EC}(t)` and inputs $`c`, `Honest`
holds if `c.ikA`, `c.ikB`, `c.spk` and any key in `c.opk` satisfy `valid`,
`o.preKyber c.version = false`, and each of the two account checks
`o.account c.ikA.1 c.a c.ikB.1 c.b` and `o.account c.ikB.1 c.b c.ikA.1 c.a` returns `.ok` of
some Boolean.
:::
::::

::::definition "pqxdhgen_decaps_returns" (lean := "Protocols.Models.PQXDHGen.DecapsReturns") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.DecapsReturns -docstrings -comments
Given primitives $`o` and predicates `shape`, `cipher` and `good`, `DecapsReturns` holds if,
for every $`k` with `shape k` and every $`\mathrm{ct}` with `cipher ct`, there exists
$`\mathrm{ss}` such that `o.decaps k.2 ct = .ok ss` and `good ss`.
:::
::::

::::definition "pqxdhgen_kem_ok" (lean := "Protocols.Models.PQXDHGen.kemOK") (uses := "pqxdhgen_ops, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.kemOK -docstrings -comments
For primitives $`o`, `kemOK` draws a Kyber key pair `pq` from `o.pqKeys` and `(g, e)` from
`o.aliceDraw pq.1`. It returns `false` if `g`, `e`, or `o.decaps pq.2 ct` is an error.
Otherwise it returns `true` when decapsulation recovers the encapsulated secret (`ss' = ss`)
and `false` otherwise. Under `open Classical in`, the secret equality test is classical.
:::
::::

::::definition "pqxdhgen_kem_delta_correct" (lean := "Protocols.Models.PQXDHGen.KemDeltaCorrect") (uses := "pqxdhgen_kem_ok, eval_dist")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.KemDeltaCorrect -docstrings -comments
For primitives $`o` and $`\delta \in [0, \infty]`, `KemDeltaCorrect o δ` holds if
$$`1 - \delta \le \Pr[b \leftarrow \mathrm{kemOK}(o) : b = \mathrm{true}].`
:::
::::

Because `kemOK` checks both components of `o.aliceDraw`, `KemDeltaCorrect` counts a failed
draw of Alice's base key pair as a failure alongside Kyber encapsulation errors and
decapsulation mismatches.

## Data

::::definition "pqxdhgen_types" (lean := "Protocols.Models.PQXDHGen.Types, Protocols.Models.PQXDHGen.EC, Protocols.Models.PQXDHGen.PQ, Protocols.Models.PQXDHGen.Ans, Protocols.Models.PQXDHGen.KM") (uses := "pqxdh_key_material")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Types -docstrings -comments
A record $`t` of _carrier types_ fixes fourteen types: curve25519 public and private keys,
Kyber public and secret keys, byte strings, Kyber ciphertexts, signatures, derived keys,
protocol errors, party addresses, prekey identifiers, message versions, session records, and
the remaining message fields (`Tail`). We write
$`\mathrm{EC}(t) := t.\mathrm{Pub} \times t.\mathrm{Priv}`,
$`\mathrm{PQ}(t) := t.\mathrm{PK} \times t.\mathrm{SK}`, and
$`\mathrm{Ans}(t, \alpha) := \mathrm{Except}(t.\mathrm{Err}, \alpha)` for an answer that is
either a value in $`\alpha` or an error in $`t.\mathrm{Err}`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.EC -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.PQ -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Ans -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.KM -docstrings -comments
`KM` specialises `KeyMaterial` (chapter 3) to `t.Bytes`.
:::
::::

::::definition "pqxdhgen_ops" (lean := "Protocols.Models.PQXDHGen.Ops") (uses := "pqxdhgen_types, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Ops -docstrings -comments
Given carrier types $`t`, a record $`o` of _primitives and constants_ holds four probabilistic
draws (`ecKeys`, `pqKeys`, `sign`, and `aliceDraw`, which draws Alice's base key pair and a
Kyber encapsulation together as answers), nine deterministic operations (`agree`, `canonical`,
`encodeEC`, `encodePQ`, `verify`, `decaps`, `derive`, `account`, `reuse`), the fresh session
record `fresh`, the version test `preKyber`, eight protocol error values, and an
untrusted-identity error indexed by address.
:::
::::

::::definition "pqxdhgen_inputs" (lean := "Protocols.Models.PQXDHGen.Inputs") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Inputs -docstrings -comments
Given carrier types $`t`, an _input record_ $`c` fixes the non-random data of one honest run:
Alice's and Bob's identity key pairs, Bob's signed prekey pair and optional one-time prekey
pair, the two party addresses, Bob's three prekey identifiers, the message version, and the
remaining message fields (`tail`).
:::
::::

::::definition "pqxdhgen_records" (lean := "Protocols.Models.PQXDHGen.AView, Protocols.Models.PQXDHGen.BView, Protocols.Models.PQXDHGen.Keys, Protocols.Models.PQXDHGen.AParams, Protocols.Models.PQXDHGen.BParams, Protocols.Models.PQXDHGen.AliceExit") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AView -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.BView -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Keys -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AParams -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.BParams -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AliceExit -docstrings -comments
`AliceExit` records the random-call stage reached in the modelled caller.
:::
::::

::::definition "pqxdhgen_messages_and_stores" (lean := "Protocols.Models.PQXDHGen.Bundle, Protocols.Models.PQXDHGen.Wire, Protocols.Models.PQXDHGen.Stores") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Bundle -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Wire -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Stores -docstrings -comments
:::
::::

The axiom check of `pqxdh_keyAgreement_correct` lists only Lean's three standard axioms. Event
probability (VCVio) and extended non-negative reals (Mathlib) come from external libraries.

# Key agreement for the extracted caller steps

::::theorem "pqxdh_key_agreement_correct_extracted" (lean := "Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_returns_keys_exp, pqxdh_caller_joint_key_exp, pqxdh_honest_data_builders, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_kyber_delta_correct_after_generate, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted (part := "signature") -docstrings -comments
Let $`P` be parameters, $`c` caller inputs, $`H` a MAC interface, `Dom` a predicate on `Rand`,
and $`\delta \in [0, \infty]`. Suppose:

* Contracts: `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`, and
  `HkdfSha256Contract H` hold, and both `RngCore` views of `P.cryptoRngInst` and `P.rngInst`
  satisfy `RngTotal` on `Dom`.
* Experiment premises: every key pair in the support of `P.pqKeygen` satisfies
  `PQKeyPairShape`, and every state in the support of `P.coins` lies in `Dom`.
* Honest data: `ECKeyPairValid` holds for `c.ikA`, `c.ikB`, `c.spkB`, and the key pair in
  `c.opkB` if present, and `c.messageVersion ≠ 3` (the pre-Kyber version
  `CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`).
* Account checks: each of the two calls
  `IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB`
  and
  `IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA) c.addrA`
  returns `.ok` of some Boolean (where `identityKeyOf` wraps the public key of a curve25519
  pair).
* Kyber error: `KyberDeltaCorrectAfterGenerate P δ` holds.

Then, with $`E_{\mathrm{ext}} := \mathrm{EntryPoints.extracted}`,
$$`\mathrm{rustRuntime.evalDist}(\mathrm{callerReturnsKeysExp}(P, E_{\mathrm{ext}}, c))(\{\mathrm{true}\}) = 1`
and
$$`1 - \delta \le \mathrm{rustRuntime.evalDist}(\mathrm{callerJointKeyExp}(P, E_{\mathrm{ext}}, c))(\{\mathrm{true}\}).`
:::
::::

The experiment runs the extracted synchronous steps of `session_core` and the extracted entry
points `pqxdh_initiate` and `pqxdh_accept`. It supplies honest store answers as data, builds
Bob's message from the bundle and Alice's view, and ends at the returned views. Because the
`async` callers in `rust/protocol/src/session.rs` are not extracted, the theorem does not
cover their call order, message delivery, store persistence, prekey consumption, or the later
replay check of a last-resort Kyber prekey.

Lean's statement walk skipped external libraries, generated-file contents, and anything reached
only through them. It reached 92 definitions: 88 below and three in chapter 2 (`AEAD.Scheme`,
`KEMScheme.correctnessError`, `KEMScheme.deltaCorrect`). The table locates private
`BoxSlice.cloneElems` and names the generated-file and bodyless leaves.

## Experiments and key projection

::::definition "pqxdh_caller_returns_keys_exp" (lean := "Protocols.PQXDH.callerReturnsKeysExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerReturnsKeysExp -docstrings -comments
For parameters $`P`, entry points $`E` and inputs $`c`, `callerReturnsKeysExp` runs `callerRun`
and outputs `out.isSome`.
:::
::::

::::definition "pqxdh_caller_joint_key_exp" (lean := "Protocols.PQXDH.callerJointKeyExp, Protocols.PQXDH.JointKeys.ofHandshakeKeys, Protocols.PQXDH.JointKeys, Protocols.PQXDH.rootKeyBytes, Protocols.PQXDH.chainKeyBytes, Protocols.PQXDH.pqrKeyBytes") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, pqxdh_type_abbrevs, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerJointKeyExp -docstrings -comments
For parameters $`P`, entry points $`E` and inputs $`c`, `callerJointKeyExp` runs `callerRun`
and outputs `true` if both views are returned, Alice's and Bob's `JointKeys` records are
equal, and Bob's chain index is `0#u32`. Other returned outcomes give `false`. A fault returns
no Boolean.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.JointKeys.ofHandshakeKeys -docstrings -comments
`JointKeys.ofHandshakeKeys` reads `hk.root_key.key`, `hk.chain_key.key`, `hk.chain_key.index`
and `hk.pqr_key` into `JointKeys`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.JointKeys -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.rootKeyBytes -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.chainKeyBytes -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqrKeyBytes -docstrings -comments
:::
::::

::::definition "pqxdh_entry_points_extracted" (lean := "Protocols.PQXDH.EntryPoints.extracted, Protocols.PQXDH.EntryPoints") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.EntryPoints.extracted -docstrings -comments
`EntryPoints.extracted` binds the two handshake entry points to the extracted Rust functions
`pqxdh.pqxdh_initiate` and `pqxdh.pqxdh_accept`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.EntryPoints -docstrings -comments
:::
::::

## Run and caller steps

::::definition "pqxdh_caller_run_with" (lean := "Protocols.PQXDH.callerRun, Protocols.PQXDH.callerRunWith") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_signing_helpers, pqxdh_caller_steps, pqxdh_honest_data_builders, pqxdh_caller_views, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRun -docstrings -comments
`callerRun` is `callerRunWith` with the continuation that returns `some (a, b)`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRunWith -docstrings -comments
Bob signs both public prekey encodings under `c.ikB.private_key`, drawing the Kyber pair from
`P.pqKeygen`. Alice runs `aliceSteps` on a state from `P.coins`, and Bob runs `bobSteps` on
`honestMessage`. Returned errors or `none` steps yield `none`, and faults propagate. If all
four pass, `callerRunWith` runs `finish`.
:::
::::

::::definition "pqxdh_signing_helpers" (lean := "Protocols.PQXDH.encodeEC, Protocols.PQXDH.encodeKEM, Protocols.PQXDH.signBytes, Protocols.PQXDH.signedKyberPrekey") (uses := "pqxdh_code_params, pqxdh_type_abbrevs, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.encodeEC -docstrings -comments
`encodeEC` lifts extracted serialization of a curve25519 public key into `RustOracleComp`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.encodeKEM -docstrings -comments
`encodeKEM` lifts extracted serialization of a Kyber public key into `RustOracleComp`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.signBytes -docstrings -comments
`signBytes` draws a generator state from `P.coins` and lifts
`curve.PrivateKey.calculate_signature` on `m`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.signedKyberPrekey -docstrings -comments
`signedKyberPrekey` draws a Kyber key pair from `P.pqKeygen`, encodes its public half, and
signs it with `signBytes`.
:::
::::

::::definition "pqxdh_caller_steps" (lean := "Protocols.PQXDH.aliceSteps, Protocols.PQXDH.aliceStep, Protocols.PQXDH.bobSteps, Protocols.PQXDH.bobStep") (uses := "pqxdh_entry_points_extracted, pqxdh_caller_monad, pqxdh_caller_views, pqxdh_honest_data_builders, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.aliceSteps -docstrings -comments
`aliceSteps` runs `aliceStep`, discards the outer generator state, maps protocol errors to
`none`, and propagates Aeneas faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.aliceStep -docstrings -comments
`aliceStep` runs Alice's extracted `session_core` checks, key generation, account check,
parameter setup, and `E.initiate` in `CallerM`, with the final generator state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.bobSteps -docstrings -comments
`bobSteps` runs `bobStep`, drops the session record, maps protocol errors and reused sessions
to `none`, and propagates Aeneas faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.bobStep -docstrings -comments
`bobStep` runs Bob's extracted `session_core` checks, store lookups, account check, parameter
setup, and `E.accept` in `CallerM`, with the returned session record.
:::
::::

::::definition "pqxdh_caller_monad" (lean := "Protocols.PQXDH.CallerM, Protocols.PQXDH.Answer, Protocols.PQXDH.answerExcept, Protocols.PQXDH.updateFromCall")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CallerM -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Answer -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.answerExcept -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.updateFromCall -docstrings -comments
`updateFromCall` runs `f` and returns its converted answer and new state, even on a protocol
error.
:::
::::

::::definition "pqxdh_honest_data_builders" (lean := "Protocols.PQXDH.honestBundle, Protocols.PQXDH.honestMessage, Protocols.PQXDH.honestBobStores, Protocols.PQXDH.BobStores, Protocols.PQXDH.identityKeyOf, Protocols.PQXDH.identityKeyPairOf") (uses := "pqxdh_caller_inputs, pqxdh_type_abbrevs, pqxdh_caller_monad")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.honestBundle -docstrings -comments
`honestBundle` builds Bob's `PreKeyBundle` from `c`, `pqpkB`, and both signatures, with the
optional one-time key and ID paired.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.honestMessage -docstrings -comments
`honestMessage` builds Alice's `PreKeySignalMessage` from `c`, the bundle's prekey IDs,
Alice's identity and base keys, and the ciphertext.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.honestBobStores -docstrings -comments
`honestBobStores` returns Bob's identity key pair and the supplied prekeys on matching bundle
IDs when present, or the matching invalid-ID error.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.BobStores -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.identityKeyOf -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.identityKeyPairOf -docstrings -comments
:::
::::

::::definition "pqxdh_caller_views" (lean := "Protocols.PQXDH.AliceView, Protocols.PQXDH.BobView") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AliceView -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.BobView -docstrings -comments
:::
::::

## Hypotheses

::::definition "pqxdh_core_contracts" (lean := "Protocols.PQXDH.CoreContracts") (uses := "pqxdh_curve_contracts, pqxdh_kyber_and_std_contracts")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CoreContracts -docstrings -comments
`CoreContracts` bundles eight total contracts on opaque leaves of the handshake entry points:
`AgreementDerived` and `AgreementTotal` for curve25519 agreement, `TorsionFreeTotal` and
`DerivedCanonical` for public-key checks, `KyberEncapsBadLength`, `KyberEncapsBackend` and
`KyberDecaps` for the Kyber1024 backend, and `ToOwnedTotal` for string allocation.
:::
::::

::::definition "pqxdh_curve_contracts" (lean := "Protocols.PQXDH.AgreementDerived, Protocols.PQXDH.AgreementTotal, Protocols.PQXDH.TorsionFreeTotal, Protocols.PQXDH.DerivedCanonical") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AgreementDerived -docstrings -comments
`AgreementDerived` states that two keys with derived public halves agree in both directions on
the same 32-byte slice.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AgreementTotal -docstrings -comments
`AgreementTotal` states that on any private and public key, `calculate_agreement` terminates
without panicking with 32 bytes or `InvalidKeyAgreement`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.TorsionFreeTotal -docstrings -comments
`TorsionFreeTotal` states that `is_torsion_free` terminates without panicking and returns a
Boolean on every public key.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.DerivedCanonical -docstrings -comments
`DerivedCanonical` states that every public key derived by `curve.PrivateKey.public_key`
passes `PublicKey.is_canonical` with `.ok true`.
:::
::::

::::definition "pqxdh_kyber_and_std_contracts" (lean := "Protocols.PQXDH.KyberEncapsBadLength, Protocols.PQXDH.KyberEncapsBackend, Protocols.PQXDH.KyberDecaps, Protocols.PQXDH.ToOwnedTotal") (uses := "pqxdh_rng_total")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberEncapsBadLength -docstrings -comments
`KyberEncapsBadLength` states that on a public key whose length is not 1568 bytes, Kyber1024
`encapsulate` returns `Err ()` and preserves the state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberEncapsBackend -docstrings -comments
`KyberEncapsBackend` states that under `RngTotal`, `encapsulate` on a 1568-byte key and `Dom`
state returns 32 secret bytes, 1568 ciphertext bytes, and a `Dom` state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberDecaps -docstrings -comments
`KyberDecaps` states that `decapsulate` returns `BadKeyLength` unless secret length is 3168,
else `BadCiphertext` unless ciphertext length is 1568, else 32 bytes, without panicking.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ToOwnedTotal -docstrings -comments
`ToOwnedTotal` states that `to_owned` terminates without panicking on every string slice.
:::
::::

::::definition "pqxdh_sign_total" (lean := "Protocols.PQXDH.SignTotal") (uses := "pqxdh_rng_total, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.SignTotal -docstrings -comments
`SignTotal` states that for every generator type $`R`, instances `crng` and `rng`, and domain
`Dom` on which both `RngCore` views satisfy `RngTotal`, calling
`curve.PrivateKey.calculate_signature` on any private key, message slice and state $`r` with
`Dom r` terminates without panicking and returns `Ok σ` for a 64-byte slice $`\sigma` with a
state $`r'` satisfying `Dom r'`.
:::
::::

::::definition "pqxdh_sign_verify" (lean := "Protocols.PQXDH.SignVerify") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.SignVerify -docstrings -comments
`SignVerify` states signature completeness for the identity key: for every generator type
$`R`, instances `crng` and `rng`, keys `sk` and `pk`, message `msg`, signature `σ` and states
`r` and `r'`, if `curve.PrivateKey.public_key sk = .ok (.Ok pk)` and
`curve.PrivateKey.calculate_signature crng rng sk msg r = .ok (.Ok σ, r')`, then
`libsignal_core.curve.PublicKey.verify_signature pk msg σ = .ok true`.
:::
::::

::::definition "pqxdh_generate_total" (lean := "Protocols.PQXDH.GenerateTotal") (uses := "pqxdh_rng_total, pqxdh_ec_keypair_valid")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.GenerateTotal -docstrings -comments
`GenerateTotal` states that for every generator type $`R`, instances `rng` and `crng`, and
domain `Dom` on which both `RngCore` views satisfy `RngTotal`, calling
`curve.KeyPair.generate` on any state $`r` with `Dom r` terminates without panicking and
returns `(kp, r')` with `ECKeyPairValid kp` and `Dom r'`.
:::
::::

In `Protocols/PQXDH/KeyGen.lean`, `generateTotal_of_contracts` proves `GenerateTotal` from
`ClampIntegerContract` and `X25519SecretContract`, although both code theorems still take
`GenerateTotal` as a hypothesis.

::::definition "pqxdh_hkdf_contract" (lean := "libsignal_protocol.crypto.HmacSha256, libsignal_protocol.crypto.HkdfSha256Contract, libsignal_protocol.crypto.HkdfSha256Domain, libsignal_protocol.crypto.hkdfSha256Okm96, libsignal_protocol.crypto.hkdfExtract, libsignal_protocol.crypto.hkdfExpand96, libsignal_protocol.crypto.hkdfExpandBlock, libsignal_protocol.crypto.hkdfDefaultSalt, libsignal_protocol.crypto.hashLen")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HmacSha256 -docstrings -comments
A MAC interface `HmacSha256` pairs a map `mac` on byte lists with a proof that every tag has
32 bytes. Lean does not identify `mac` with HMAC-SHA256.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256Contract -docstrings -comments
Given $`H`, `HkdfSha256Contract H` states that for all byte slices `ikm`, `info` and `out`
with `out.length = 96`, `ikm.val.length + 64 < 2^61` and `info.val.length + 97 < 2^61`,
`crypto.hkdf_sha256 none ikm info out` terminates without panicking and returns `(Ok (), out')`
where `out'` has length 96 and bytes `hkdfSha256Okm96 H none ikm.val info.val`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256Domain -docstrings -comments
`HkdfSha256Domain` requires any present salt to have length below $`2^{61}`, `ikm` length
plus 64 below $`2^{61}`, and `info` length plus 97 below $`2^{61}`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfSha256Okm96 -docstrings -comments
`hkdfSha256Okm96` runs `hkdfExtract` and then `hkdfExpand96` under `H`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExtract -docstrings -comments
`hkdfExtract` runs `H.mac` with `salt` (or `hkdfDefaultSalt` when absent) as key and `ikm` as
message.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExpand96 -docstrings -comments
`hkdfExpand96` chains three `hkdfExpandBlock` calls with counters 1, 2 and 3, and takes the
first 96 bytes.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExpandBlock -docstrings -comments
`hkdfExpandBlock` computes one HKDF-Expand block `H.mac prk (prev ++ info ++ [i])`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfDefaultSalt -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hashLen -docstrings -comments
:::
::::

In `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`, `hkdfSha256Contract_of_rfc` proves
`HkdfSha256Contract H` from `HkdfSha256RfcContract H` ("Session set-up").

::::definition "pqxdh_rng_total" (lean := "Protocols.PQXDH.RngTotal")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.RngTotal -docstrings -comments
Given an `RngCore` instance `core` on state type $`R` and a domain `Dom : R → Prop`,
`RngTotal core Dom` holds if from every state $`r` with `Dom r`, `next_u32` and `next_u64`
terminate without panicking and return a state in `Dom`, and for every buffer `buf`,
`fill_bytes r buf` terminates without panicking and returns a state in `Dom` with a buffer of
the same length.
:::
::::

::::definition "pqxdh_pq_keypair_shape" (lean := "Protocols.PQXDH.PQKeyPairShape") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.PQKeyPairShape -docstrings -comments
`PQKeyPairShape kp` holds if both halves of `kp` have key type `Kyber1024`, the public key
has 1568 bytes, and the secret key has 3168 bytes.
:::
::::

::::definition "pqxdh_ec_keypair_valid" (lean := "Protocols.PQXDH.ECKeyPairValid") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ECKeyPairValid -docstrings -comments
`ECKeyPairValid kp` holds if `curve.PrivateKey.public_key kp.private_key = .ok (.Ok kp.public_key)`.
:::
::::

::::definition "pqxdh_kyber_delta_correct_after_generate" (lean := "Protocols.PQXDH.KyberDeltaCorrectAfterGenerate") (uses := "pqxdh_code_params, pqxdh_kyber_kem, kem_delta_correct, kem_correctness_error, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberDeltaCorrectAfterGenerate -docstrings -comments
For parameters $`P` and $`\delta \in [0, \infty]`, `KyberDeltaCorrectAfterGenerate P δ` states
that `kyberKemAfterGenerate P` is $`\delta`-correct under `rustRuntime` (chapter 2): averaged
over `P.pqKeygen` and `P.coins`, one minus the probability that decapsulation recovers the
secret encapsulated on the state returned by `curve.KeyPair.generate` is at most $`\delta`.
Faults of `generate`, encapsulation or decapsulation and protocol errors count as failures.
:::
::::

::::definition "pqxdh_kyber_kem" (lean := "Protocols.PQXDH.kyberKemAfterGenerate, Protocols.PQXDH.kyberKem, Protocols.PQXDH.kyberEncapsOn, Protocols.PQXDH.KemSecret, Protocols.PQXDH.KemCiphertext, Protocols.PQXDH.instDecidableEqKemSecret") (uses := "pqxdh_code_params, pqxdh_type_abbrevs, kem_scheme, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.kyberKemAfterGenerate -docstrings -comments
`kyberKemAfterGenerate` modifies `kyberKem P` so encapsulation first runs
`curve.KeyPair.generate` on a draw from `P.coins` and encapsulates on the returned state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.kyberKem -docstrings -comments
`kyberKem` packages `P.pqKeygen`, `kyberEncapsOn` on `P.coins`, and extracted `decapsulate` as
a `KEMScheme`, with `none` for an error ciphertext.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.kyberEncapsOn -docstrings -comments
`kyberEncapsOn` lifts extracted `encapsulate` on `pk` and `r`, mapping `.Ok (ss, ct)` to
`(.Ok ct, .Ok ss)` and `.Err e` to `(.Err e, .Err e)`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KemSecret -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KemCiphertext -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.instDecidableEqKemSecret -docstrings -comments
`instDecidableEqKemSecret` provides classical decidable equality on `KemSecret` for the KEM
correctness experiment.
:::
::::

## Runtime

::::definition "rust_runtime" (lean := "Protocols.Realization.RustOracleComp, Protocols.Realization.rustRuntime, Protocols.Realization.Fault, Protocols.Realization.instMeasurableSpaceFault, Protocols.Realization.liftResult, Protocols.Realization.RustOracleComp.div") (uses := "prob_comp, prob_comp_runtime, eval_dist")
:::LibsignalVerifyBlueprint.pair Protocols.Realization.RustOracleComp -docstrings -comments
For an oracle specification $`O` and output type $`\alpha`, `RustOracleComp O α` is
`ExceptT Fault (OracleComp O) α`: an oracle computation that can also stop with a fault
(either a panic carrying an Aeneas error, or divergence).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.rustRuntime -docstrings -comments
The runtime `rustRuntime` gives `RustOracleComp unifSpec` its native output measure, in
which faults contribute missing probability mass, and lifts draws from `ProbComp` without
faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.Fault -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.instMeasurableSpaceFault -docstrings -comments
`instMeasurableSpaceFault` equips `Fault` with the discrete σ-algebra for the `ExceptT` output
measure.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.liftResult -docstrings -comments
`liftResult` lifts an Aeneas `Result` into `RustOracleComp`: returned values (including
protocol errors) become `pure`, `.fail e` becomes `.panic e`, and `.div` becomes
`RustOracleComp.div`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.RustOracleComp.div -docstrings -comments
:::
::::

## Parameters, inputs and type abbreviations

::::definition "pqxdh_code_params" (lean := "Protocols.PQXDH.Params") (uses := "pqxdh_type_abbrevs, prob_comp, aead_scheme")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Params -docstrings -comments
For types `Rand`, `Msg`, `C`, `IdC` and `IdK`, `Params` collects what the realization takes
from outside the extracted code: the caller's generator instances `rngInst` (`rand::Rng`) and
`cryptoRngInst` (`rand_core::CryptoRng`), the ideal distributions `coins`, `ecKeygen` and
`pqKeygen`, a synthetic AEAD scheme `aead`, and identifier maps `idEC` and `idKEM`.
:::
::::

The statements and experiments of this chapter use `rngInst`, `cryptoRngInst`, `coins` and
`pqKeygen`. They do not mention `ecKeygen`, `aead`, `idEC` or `idKEM`.

::::definition "pqxdh_caller_inputs" (lean := "Protocols.PQXDH.CallerInputs") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CallerInputs -docstrings -comments
`CallerInputs` fixes the non-random inputs of one honest run of the callers: Alice's and
Bob's curve25519 identity key pairs, Bob's signed prekey pair and optional one-time prekey
pair, both protocol addresses, both registration IDs and Bob's device ID, Bob's three prekey
IDs, the message version, and the embedded `SignalMessage` and serialized bytes that the
steps do not read.
:::
::::

::::definition "pqxdh_type_abbrevs" (lean := "Protocols.PQXDH.Bytes, Protocols.PQXDH.Key, Protocols.PQXDH.ECPub, Protocols.PQXDH.ECPriv, Protocols.PQXDH.ECKeyPair, Protocols.PQXDH.IdKey, Protocols.PQXDH.IdKeyPair, Protocols.PQXDH.PQPub, Protocols.PQXDH.PQPriv, Protocols.PQXDH.PQKeyPair, Protocols.PQXDH.HandshakeKeys, Protocols.PQXDH.InitiatorAgreement")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Bytes -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Key -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ECPub -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ECPriv -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ECKeyPair -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.IdKey -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.IdKeyPair -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.PQPub -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.PQPriv -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.PQKeyPair -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.HandshakeKeys -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.InitiatorAgreement -docstrings -comments
:::
::::

## Hand-written models and aliases

::::definition "pqxdh_handwritten_external_models" (lean := "rand_core_1.RngCore, rand_core_1.CryptoRng, rand.rng.Rng, curve.KeyPair.generate, curve.PrivateKey.public_key, BoxSlice.Insts.CoreCloneClone.clone")
:::LibsignalVerifyBlueprint.pair rand_core_1.RngCore -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair rand_core_1.CryptoRng -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair rand.rng.Rng -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair curve.KeyPair.generate -docstrings -comments
`curve.KeyPair.generate` is a hand-written alias for the extracted libsignal function
`libsignal_core.curve.KeyPair.generate`.
:::
:::LibsignalVerifyBlueprint.pair curve.PrivateKey.public_key -docstrings -comments
`curve.PrivateKey.public_key` is a hand-written alias for the extracted libsignal function
`libsignal_core.curve.PrivateKey.public_key`.
:::
:::LibsignalVerifyBlueprint.pair BoxSlice.Insts.CoreCloneClone.clone -docstrings -comments
:::
::::

## Leaves

:::table +header
*
  * File
  * Declarations
  * Group and kind
*
  * `rust/Libsignal/Translated/Core/Funs.lean`
  * `libsignal_core.curve.KeyPair.generate`, `libsignal_core.curve.PrivateKey.public_key`, `libsignal_core.curve.PublicKey.is_canonical`, `libsignal_core.curve.PublicKey.serialize`, `libsignal_core.curve.PublicKey.verify_signature`
  * In generated file (5)
*
  * `rust/Libsignal/Translated/Core/Types.lean`
  * `libsignal_core.address.DeviceId`, `libsignal_core.address.ProtocolAddress`, `libsignal_core.curve.CurveError`, `libsignal_core.curve.KeyPair`, `libsignal_core.curve.PrivateKey`, `libsignal_core.curve.PublicKey`, `libsignal_core.rand.rng.Rng`, `libsignal_core.rand_core_1.CryptoRng`
  * In generated file (8)
*
  * `rust/Libsignal/Translated/Protocol/Funs.lean`
  * `libsignal_protocol.identity_key.IdentityKey.is_same_account`, `libsignal_protocol.identity_key.IdentityKeyPair.impl.identity_key`, `libsignal_protocol.kem.Key.Insts.CoreCloneClone.clone`, `libsignal_protocol.kem.Key.serialize`, `libsignal_protocol.kem.KeyPublic.encapsulate`, `libsignal_protocol.kem.KeySecret.decapsulate`, `libsignal_protocol.kem.Public.Insts.Libsignal_protocolKemKeyKind`, `libsignal_protocol.pqxdh.InitiatorParameters.new`, `libsignal_protocol.pqxdh.InitiatorParameters.set_their_one_time_pre_key`, `libsignal_protocol.pqxdh.RecipientParameters.new`, `libsignal_protocol.pqxdh.pqxdh_accept`, `libsignal_protocol.pqxdh.pqxdh_initiate`, `libsignal_protocol.protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`, `libsignal_protocol.protocol.PreKeySignalMessage.impl.base_key`, `libsignal_protocol.protocol.PreKeySignalMessage.impl.identity_key`, `libsignal_protocol.session_core.choose_initiator_keys`, `libsignal_protocol.session_core.reject_pre_kyber_version`, `libsignal_protocol.session_core.require_trusted_identity`, `libsignal_protocol.session_core.required_kyber_ciphertext`, `libsignal_protocol.session_core.required_kyber_pre_key_id`, `libsignal_protocol.session_core.reuse_matching_session`, `libsignal_protocol.session_core.verify_bundle_signatures`, `libsignal_protocol.state.bundle.PreKeyBundle.impl.identity_key`, `libsignal_protocol.state.bundle.PreKeyBundle.impl.pre_key_public`, `libsignal_protocol.state.session.SessionRecord.new_fresh`
  * In generated file (25)
*
  * `rust/Libsignal/Translated/Protocol/Types.lean`
  * `libsignal_protocol.error.SignalProtocolError`, `libsignal_protocol.hkdf.errors.InvalidLength`, `libsignal_protocol.identity_key.IdentityKey`, `libsignal_protocol.identity_key.IdentityKeyPair`, `libsignal_protocol.kem.BadKEMKeyLength`, `libsignal_protocol.kem.DecapsulateError`, `libsignal_protocol.kem.Key`, `libsignal_protocol.kem.KeyMaterial`, `libsignal_protocol.kem.KeyPair`, `libsignal_protocol.kem.KeyType`, `libsignal_protocol.kem.Public`, `libsignal_protocol.kem.Secret`, `libsignal_protocol.pqxdh.HandshakeKeys`, `libsignal_protocol.pqxdh.InitiatorAgreement`, `libsignal_protocol.pqxdh.InitiatorParameters`, `libsignal_protocol.pqxdh.RecipientParameters`, `libsignal_protocol.protocol.KyberPayload`, `libsignal_protocol.protocol.PreKeySignalMessage`, `libsignal_protocol.protocol.SignalMessage`, `libsignal_protocol.ratchet.keys.ChainKey`, `libsignal_protocol.ratchet.keys.RootKey`, `libsignal_protocol.state.bundle.KyberPreKey`, `libsignal_protocol.state.bundle.PreKeyBundle`, `libsignal_protocol.state.bundle.SignedPreKey`, `libsignal_protocol.state.kyber_prekey.KyberPreKeyId`, `libsignal_protocol.state.prekey.PreKeyId`, `libsignal_protocol.state.session.SessionRecord`, `libsignal_protocol.state.signed_prekey.SignedPreKeyId`
  * In generated file (28)
*
  * `rust/Libsignal/Translated/Core/FunsExternal.lean`
  * `curve.PrivateKey.calculate_agreement`
  * Libsignal's own Rust (libsignal-core): declared without a body
*
  * `rust/Libsignal/Translated/Core/FunsExternal.lean`
  * `curve.PrivateKey.calculate_signature`
  * Libsignal's own Rust (libsignal-core): declared without a body
*
  * `rust/Libsignal/Translated/Core/FunsExternal.lean`
  * `curve.PublicKey.is_torsion_free`
  * Libsignal's own Rust (libsignal-core): declared without a body
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `Str.Insts.AllocBorrowToOwnedString.to_owned`
  * Rust standard library (alloc): declared without a body
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `crypto.hkdf_sha256`
  * Libsignal's own Rust (libsignal-protocol): declared without a body
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate`
  * Libsignal's own Rust (libsignal-protocol): declared without a body
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate`
  * Libsignal's own Rust (libsignal-protocol): declared without a body
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean` (lines 400 to 406)
  * `BoxSlice.cloneElems`
  * Private hand-written helper (not a leaf, not shown as a card)
:::

`IdentityKey.is_same_account` returns `false` on distinct keys and otherwise compares service
IDs if both addresses parse.

This statement also stands on the generated code and hand-written declarations above, and its
contracts are assumed without proof. Its axiom list has 47 Rust items without a body ("What
theorems rest on").

# From model to code

::::definition "fault_refines" (lean := "Protocols.Realization.Refines") (uses := "rust_runtime, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Realization.Refines -docstrings -comments
Let $`\alpha` and $`\beta` be types, $`x \in \mathrm{RustOracleComp}\ \mathrm{unifSpec}\ \alpha`,
$`R : \alpha \to \beta \to \mathrm{Prop}`, and $`y \in \mathrm{ProbComp}(\beta)`. We define
`Refines x R y` to be `RelTriple x.run y` for the postcondition that requires $`R(a, b)` when
`x.run` outputs `ok a` and imposes no condition on $`b` when `x.run` outputs a fault
(`error _`). Equivalently, there exists a coupling of the output distributions of `x.run` and
$`y` (each with the discrete σ-algebra) under which this postcondition holds almost surely.
:::
::::

`pqxdh_keyAgreement_correct_extracted` transfers `honest_returnsKeys` and `honest_joint` (the
two parts of `pqxdh_keyAgreement_correct`) using `callerRun_refines` and `callerRun_noFault`.
`code_requirements` gives the eight primitive laws, `inputsRep_honest` gives honest inputs, and
`code_same_delta` transfers the Kyber bound.

# Session set-up

Without faults or errors, `start_initiator_session` and `start_responder_session` run their
handshakes and call `spqr::initial_state` during Double Ratchet initialisation.

::::definition "pqxdh_session_setup_exp" (lean := "Protocols.PQXDH.sessionSetupExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_caller_run_with, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetupExp -docstrings -comments
For parameters $`P`, entry points $`E` and inputs $`c`, `sessionSetupExp` runs `callerRunWith`.
The continuation discards Bob's view, calls `session_core.start_initiator_session` from `a.r₁`,
and calls `session_core.start_responder_session` only if Alice's start returns `Ok`. Inside
each start, a handshake error skips initialisation. The experiment outputs `true` if both
return `Ok`, and `false` if `callerRunWith` returns `none` or either start returns an error.
A fault returns no Boolean.
:::
::::

::::definition "pqxdh_initial_state_contract" (lean := "Protocols.PQXDH.InitialStateContract")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.InitialStateContract -docstrings -comments
`InitialStateContract` states that for every `p : spqr.Params` with `p.version = .V1` and
`p.auth_key.length + 32 ≤ Usize.max`, calling the opaque `spqr.initial_state p` terminates
without panicking and returns `Ok v` for some byte vector `v`. It puts no condition on the
bytes of `v`.
:::
::::

::::definition "pqxdh_hkdf_rfc_contract" (lean := "libsignal_protocol.crypto.HkdfSha256RfcContract") (uses := "pqxdh_hkdf_contract")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256RfcContract -docstrings -comments
Given a MAC interface $`H`, `HkdfSha256RfcContract H` extends `HkdfSha256Contract H` to every
optional salt (with length below $`2^{61}` when present) and every buffer `out` of length
$`L \le 255 \cdot 32 = 8{,}160`. Whenever the inputs satisfy `HkdfSha256Domain`,
`crypto.hkdf_sha256 salt ikm info out` terminates without panicking and returns `(Ok (), out')`
with `out'.length = L` and bytes `hkdfSha256Okm H (salt.map (·.val)) ikm.val info.val L`.
:::
::::

::::theorem "pqxdh_session_setup_returns_sessions" (lean := "Protocols.PQXDH.sessionSetup_returnsSessions") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_rfc_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_initial_state_contract, pqxdh_session_setup_exp, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetup_returnsSessions (part := "signature") -docstrings -comments
Let $`P` be parameters, $`c` caller inputs, $`H` a MAC interface, and `Dom` a predicate on
`Rand`. Suppose:

* Contracts: `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`,
  `HkdfSha256RfcContract H`, and `InitialStateContract` hold, and both `RngCore` views of
  `P.cryptoRngInst` and `P.rngInst` satisfy `RngTotal` on `Dom`.
* Experiment premises: every key pair in the support of `P.pqKeygen` satisfies
  `PQKeyPairShape`, and every state in the support of `P.coins` lies in `Dom`.
* Honest data: `ECKeyPairValid` holds for `c.ikA`, `c.ikB`, `c.spkB`, and the key pair in
  `c.opkB` if present, and `c.messageVersion ≠ 3`.
* Account checks: each of the two calls
  `IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB`
  and
  `IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA) c.addrA`
  returns `.ok` of some Boolean.

Then
$$`\mathrm{rustRuntime.evalDist}(\mathrm{sessionSetupExp}(P, \mathrm{EntryPoints.extracted}, c))(\{\mathrm{true}\}) = 1.`
:::
::::

This theorem states only that both session set-ups return sessions with probability 1. It puts
no condition on the returned session states, and the experiment stops before the `async` stores
and Alice's later prekey-ID setters.

# What theorems rest on

The table groups the hypotheses of `pqxdh_keyAgreement_correct_extracted` and
`sessionSetup_returnsSessions` by kind.

:::table +header
*
  * Kind
  * Hypotheses
  * Role
*
  * Contracts
  * `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`, `HkdfSha256Contract` (replaced by `HkdfSha256RfcContract` in `sessionSetup_returnsSessions`), `RngTotal` for both views on `Dom`
  * Opaque primitives, `KeyPair::generate`, and caller generator
*
  * Experiment premises
  * `PQKeyPairShape` on support of `P.pqKeygen`; `Dom` on support of `P.coins`
  * Supports of the two supplied distributions
*
  * Honest data
  * `ECKeyPairValid` on `c.ikA`, `c.ikB`, `c.spkB`, and each key in `c.opkB`; `c.messageVersion ≠ 3`
  * Fixed inputs in `c`
*
  * Account checks
  * `IdentityKey.is_same_account` returns `.ok` of a Boolean in both directions
  * Libsignal account check
*
  * Kyber error
  * `KyberDeltaCorrectAfterGenerate` (`pqxdh_keyAgreement_correct_extracted` only)
  * KEM correctness error bound
*
  * Session set-up
  * `InitialStateContract` (`sessionSetup_returnsSessions` only)
  * `spqr::initial_state`
:::

`Protocols/Specs/Models/PQXDHGen.lean` checks `pqxdh_keyAgreement_correct` with
`#guard_msgs in #print axioms`. `Protocols/Specs/PQXDH.lean` checks
`pqxdh_keyAgreement_correct_extracted` against `callerStepsAxioms` and
`sessionSetup_returnsSessions` against `sessionSetupAxioms` with `guard_axioms`. Both named sets
are written out once in `Protocols/Specs/AxiomSets.lean`. Because `#guard_msgs` checks Lean's
printed output and `guard_axioms` compares the exact set of axioms that Lean collects, the
repository build fails on any difference. `pqxdh_keyAgreement_correct` uses the 3 standard
axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).
`pqxdh_keyAgreement_correct_extracted` uses 50 axioms (those 3 and 47 Rust items without a Lean
body), and `sessionSetup_returnsSessions` uses 55 (those 3 and 52 Rust items).
Thirteen of these Rust items are functions of libsignal's own code
(`Protocols/LEDGER.md`, section "Own code without a Lean body"; `Protocols/CONTRACTS.md`,
section 9). The honest run calls seven of them under contracts: `crypto::hkdf_sha256`,
`PrivateKey::calculate_agreement`, `PublicKey::is_torsion_free`,
`PrivateKey::calculate_signature`, `PublicKey::verify_signature_for_multipart_message`, and
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters`. The honest run never calls
the other six, which carry no contract: `KeyKind::key_length` for `kem::Public` and
`kem::Secret`, and `clear`, `encode_raw`, `encoded_len` and `merge_field` of
`proto::storage::SessionStructure`. The XEdDSA signer and verifier are libsignal's own
algorithm. `SignTotal` and `SignVerify` assume signing succeeds on the generator's domain and
matching signatures verify. The Rust bodies lack Lean proofs
([issue #108](https://github.com/Beneficial-AI-Foundation/libsignal-verify/issues/108)).

Both `#print axioms` and `guard_axioms` collect the axioms reached through the elaborated
statement and proof, including definition bodies. None of the three axiom sets contains
`sorryAx`. These sets show neither that the definitions express PQXDH nor that the hypotheses
hold together. The first two pages cover the definitions reached from `pqxdh_keyAgreement_correct`
and `pqxdh_keyAgreement_correct_extracted` within the stated boundaries (four in chapters 2 and
3) and list `BoxSlice.cloneElems` alongside the generated-file and bodyless leaves.
`hkdfSha256Okm` is in `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`.
