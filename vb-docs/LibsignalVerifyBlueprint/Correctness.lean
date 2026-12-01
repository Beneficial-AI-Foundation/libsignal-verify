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
import Protocols.PQXDH.CallerSteps
import Protocols.PQXDH.CallerRefinement
import Protocols.PQXDH.SessionSetup
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Correctness: the model with fallible primitives and the extracted code" =>
%%%
tag := "correctness"
%%%

# What this chapter states

This chapter states three proved theorems about one honest PQXDH run. First, `pqxdh_correct`
states completion and key agreement for an abstract model whose primitives can return protocol
errors. Next, `pqxdh_correct_extracted` states completion and key agreement for the extracted
synchronous steps of Alice's and Bob's callers, up to the keys that `pqxdh_initiate` and
`pqxdh_accept` return. Last, `sessionSetup_completion` states completion for the two
extracted session set-up calls on the run's values.

`pqxdh_correct_extracted` transfers `honest_completion` and `honest_joint` (the two parts of
`pqxdh_correct`) through refinement and zero fault probability. Read the three statements,
the shown definitions and contracts, "What the theorems rest on", and the "Where to audit"
table.

# The model with fallible primitives

The model in chapter 3 uses total primitives. Here every fallible primitive returns either a
value or an error of an abstract error type.

::::definition "pqxdhgen_types" (lean := "Protocols.Models.PQXDHGen.Types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Types -docstrings -comments
A record $`t` of _carrier types_ fixes fourteen types: curve25519 public and private keys,
Kyber public and secret keys, byte strings, Kyber ciphertexts, signatures, derived keys,
protocol errors, party addresses, prekey identifiers, message versions, session records, and
the remaining message fields (`Tail`). We write $`\mathrm{EC}(t) := t.\mathrm{Pub} \times t.\mathrm{Priv}`,
$`\mathrm{PQ}(t) := t.\mathrm{PK} \times t.\mathrm{SK}`, and
$`\mathrm{Ans}(t, \alpha) := \mathrm{Except}(t.\mathrm{Err}, \alpha)` for an answer that is
either a value in $`\alpha` or an error in $`t.\mathrm{Err}`.
:::
::::

::::definition "pqxdhgen_ops" (lean := "Protocols.Models.PQXDHGen.Ops") (uses := "pqxdhgen_types, prob_comp")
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

::::definition "pqxdhgen_honest_run" (lean := "Protocols.Models.PQXDHGen.honestRun") (uses := "pqxdhgen_ops, pqxdhgen_inputs, prob_comp")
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

::::definition "pqxdhgen_joint" (lean := "Protocols.Models.PQXDHGen.joint") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.joint -docstrings -comments
The event `joint` holds on an output of `honestRun` if the output is `some (a, b)` with
$`a.\mathrm{keys} = b.\mathrm{keys}` (equal root, chain, chain index and post-quantum ratchet
keys) and $`b.\mathrm{keys}.\mathrm{index} = 0`. It is false on `none`.
:::
::::

The model theorem takes ten hypotheses on the primitives $`o`, the inputs $`c`, and four
predicates (`valid` on $`\mathrm{EC}(t)`, `shape` on $`\mathrm{PQ}(t)`, `good` on
$`t.\mathrm{Bytes}`, and `cipher` on $`t.\mathrm{CT}`).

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

::::definition "pqxdhgen_derive_returns" (lean := "Protocols.Models.PQXDHGen.DeriveReturns") (uses := "pqxdhgen_ops")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.DeriveReturns -docstrings -comments
Given primitives $`o` and a predicate `good` on $`t.\mathrm{Bytes}`, `DeriveReturns` holds if,
for all $`d_1, d_2, d_3, \mathrm{ss}` satisfying `good` and every optional $`d_4` whose
element (if present) satisfies `good`, there exists $`k` such that
`o.derive d₁ d₂ d₃ d₄ ss = .ok k` and $`k.\mathrm{index} = 0`.
:::
::::

::::definition "pqxdhgen_fresh_no_reuse" (lean := "Protocols.Models.PQXDHGen.FreshNoReuse") (uses := "pqxdhgen_ops")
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
and `false` otherwise.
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

::::theorem "pqxdhgen_correct" (lean := "Protocols.Models.PQXDHGen.pqxdh_correct") (uses := "pqxdhgen_types, pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_honest_run, pqxdhgen_joint, pqxdhgen_pq_keys_shape, pqxdhgen_alice_draw_valid, pqxdhgen_sign_valid, pqxdhgen_agree_symm, pqxdhgen_pub_canonical, pqxdhgen_derive_returns, pqxdhgen_fresh_no_reuse, pqxdhgen_honest, pqxdhgen_decaps_returns, pqxdhgen_kem_delta_correct")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.pqxdh_correct (part := "signature") -docstrings -comments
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

# The extracted callers

Extracted Rust computations run in `RustOracleComp` under `rustRuntime`. Rust panics and
divergence become faults (missing probability mass), while returned protocol errors stay
ordinary values.

::::definition "rust_runtime" (lean := "Protocols.Realization.RustOracleComp, Protocols.Realization.rustRuntime") (uses := "prob_comp, prob_comp_runtime, eval_dist")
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
::::

::::definition "pqxdh_code_params" (lean := "Protocols.PQXDH.Params") (uses := "prob_comp, aead_scheme")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Params -docstrings -comments
For types `Rand`, `Msg`, `C`, `IdC` and `IdK`, `Params` collects what the realization takes
from outside the extracted code: the caller's generator instances `rngInst` (`rand::Rng`) and
`cryptoRngInst` (`rand_core::CryptoRng`), the ideal distributions `coins`, `ecKeygen` and
`pqKeygen`, a synthetic AEAD scheme `aead`, and identifier maps `idEC` and `idKEM`.
:::
::::

The statements and experiments of this chapter use `rngInst`, `cryptoRngInst`, `coins` and
`pqKeygen`. They do not mention `ecKeygen`, `aead`, `idEC` or `idKEM`.

::::definition "pqxdh_caller_inputs" (lean := "Protocols.PQXDH.CallerInputs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CallerInputs -docstrings -comments
`CallerInputs` fixes the non-random inputs of one honest run of the callers: Alice's and
Bob's curve25519 identity key pairs, Bob's signed prekey pair and optional one-time prekey
pair, both protocol addresses, both registration IDs and Bob's device ID, Bob's three prekey
IDs, the message version, and the embedded `SignalMessage` and serialized bytes that the
steps do not read.
:::
::::

::::definition "pqxdh_entry_points_extracted" (lean := "Protocols.PQXDH.EntryPoints.extracted")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.EntryPoints.extracted -docstrings -comments
`EntryPoints.extracted` binds the two handshake entry points to the extracted Rust functions
`pqxdh.pqxdh_initiate` and `pqxdh.pqxdh_accept`.
:::
::::

::::definition "pqxdh_caller_run_with" (lean := "Protocols.PQXDH.callerRunWith") (uses := "pqxdh_code_params, pqxdh_caller_inputs, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRunWith -docstrings -comments
Bob signs `c.spkB.public_key`, draws a Kyber pair from `P.pqKeygen`, and signs its public
key. Alice runs `aliceSteps` on a state from `P.coins`, and Bob runs `bobSteps` on
`honestMessage`. Returned errors or `none` steps yield `none`, and faults propagate. If all
four pass, `callerRunWith` runs `finish`.
:::
::::

::::definition "pqxdh_caller_completion_exp" (lean := "Protocols.PQXDH.callerCompletionExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_caller_run_with, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerCompletionExp -docstrings -comments
For parameters $`P`, entry points $`E` and inputs $`c`, `callerCompletionExp` runs `callerRun`
and outputs `out.isSome`. `callerRun` is `callerRunWith` with the continuation that returns
`some (a, b)`.
:::
::::

::::definition "pqxdh_caller_joint_key_exp" (lean := "Protocols.PQXDH.callerJointKeyExp, Protocols.PQXDH.JointKeys, Protocols.PQXDH.JointKeys.ofHandshakeKeys") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_caller_run_with, rust_runtime")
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
::::

The extracted-caller theorem takes the following contracts and predicates as hypotheses.

::::definition "pqxdh_core_contracts" (lean := "Protocols.PQXDH.CoreContracts") (uses := "pqxdh_rng_total")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CoreContracts -docstrings -comments
`CoreContracts` bundles eight total contracts on opaque leaves of the handshake entry points:
`AgreementDerived` and `AgreementTotal` for curve25519 agreement, `TorsionFreeTotal` and
`DerivedCanonical` for public-key checks, `KyberEncapsBadLength`, `KyberEncapsBackend` and
`KyberDecaps` for the Kyber1024 backend, and `ToOwnedTotal` for string allocation.
:::
::::

::::definition "pqxdh_sign_total" (lean := "Protocols.PQXDH.SignTotal") (uses := "pqxdh_rng_total")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.SignTotal -docstrings -comments
`SignTotal` states that for every generator type $`R`, instances `crng` and `rng`, and domain
`Dom` on which both `RngCore` views satisfy `RngTotal`, calling
`curve.PrivateKey.calculate_signature` on any private key, message slice and state $`r` with
`Dom r` terminates without panicking and returns `Ok σ` for a 64-byte slice $`\sigma` with a
state $`r'` satisfying `Dom r'`.
:::
::::

::::definition "pqxdh_sign_verify" (lean := "Protocols.PQXDH.SignVerify")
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
`ClampIntegerContract` and `X25519SecretContract`, although the theorems below still take
`GenerateTotal` as a hypothesis.

::::definition "pqxdh_hkdf_contract" (lean := "libsignal_protocol.crypto.HmacSha256, libsignal_protocol.crypto.HkdfSha256Contract")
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
::::

In `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`, `hkdfSha256Contract_of_rfc` proves
`HkdfSha256Contract H` from `HkdfSha256RfcContract H`, which appears in the section "The
session set-up".

::::definition "pqxdh_pq_keypair_shape" (lean := "Protocols.PQXDH.PQKeyPairShape")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.PQKeyPairShape -docstrings -comments
`PQKeyPairShape kp` holds if both halves of `kp` have key type `Kyber1024`, the public key
has 1568 bytes, and the secret key has 3168 bytes.
:::
::::

::::definition "pqxdh_rng_total" (lean := "Protocols.PQXDH.RngTotal")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.RngTotal -docstrings -comments
Given an `RngCore` instance `core` on state type $`R` and a domain `Dom : R → Prop`,
`RngTotal core Dom` holds if from every state $`r` with `Dom r`, `next_u32` and `next_u64`
terminate without panicking and return a state in `Dom`, and for every buffer `buf`,
`fill_bytes r buf` terminates without panicking and returns a state in `Dom` with a buffer of
the same length.
:::
::::

::::definition "pqxdh_ec_keypair_valid" (lean := "Protocols.PQXDH.ECKeyPairValid")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ECKeyPairValid -docstrings -comments
`ECKeyPairValid kp` holds if `curve.PrivateKey.public_key kp.private_key = .ok (.Ok kp.public_key)`.
:::
::::

::::definition "pqxdh_kyber_delta_correct_after_generate" (lean := "Protocols.PQXDH.KyberDeltaCorrectAfterGenerate") (uses := "pqxdh_code_params, kem_delta_correct, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberDeltaCorrectAfterGenerate -docstrings -comments
For parameters $`P` and $`\delta \in [0, \infty]`, `KyberDeltaCorrectAfterGenerate P δ` states
that `kyberKemAfterGenerate P` is $`\delta`-correct under `rustRuntime` (chapter 2): averaged
over `P.pqKeygen` and `P.coins`, one minus the probability that decapsulation recovers the
secret encapsulated on the state returned by `curve.KeyPair.generate` is at most $`\delta`.
Faults of `generate`, encapsulation or decapsulation and protocol errors count as failures.
:::
::::

::::theorem "pqxdh_correct_extracted" (lean := "Protocols.PQXDH.pqxdh_correct_extracted") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_completion_exp, pqxdh_caller_joint_key_exp, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_kyber_delta_correct_after_generate, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqxdh_correct_extracted (part := "signature") -docstrings -comments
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
$$`\mathrm{rustRuntime.evalDist}(\mathrm{callerCompletionExp}(P, E_{\mathrm{ext}}, c))(\{\mathrm{true}\}) = 1`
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

# From the model to the code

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

`pqxdh_correct_extracted` transfers `honest_completion` and `honest_joint` (the two parts of
`pqxdh_correct`) using `callerRun_refines` and `callerRun_noFault`. `code_requirements` gives
the eight primitive laws, `inputsRep_honest` gives honest inputs, and `code_same_delta`
transfers the Kyber bound.

# The session set-up

`start_initiator_session` and `start_responder_session` each run their handshake entry point,
then initialise the Double Ratchet and call `spqr::initial_state`.

::::definition "pqxdh_session_setup_exp" (lean := "Protocols.PQXDH.sessionSetupExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_caller_run_with, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetupExp -docstrings -comments
For parameters $`P`, entry points $`E` and inputs $`c`, `sessionSetupExp` runs `callerRunWith`.
On the run's inputs and Alice's saved state `a.r₁`, the continuation discards Bob's handshake
view and calls `session_core.start_initiator_session` and then
`session_core.start_responder_session`. Each start call runs its handshake entry point and
then initialises its session. The experiment outputs `true` if both return `Ok`, and `false`
if `callerRunWith` returns `none` or either start returns an error. A fault returns no
Boolean.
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

::::theorem "pqxdh_session_setup_completion" (lean := "Protocols.PQXDH.sessionSetup_completion") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_rfc_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_initial_state_contract, pqxdh_session_setup_exp, rust_runtime")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetup_completion (part := "signature") -docstrings -comments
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

This theorem states completion only. It puts no condition on the returned session states, and
the experiment stops before the `async` stores and Alice's later prekey-ID setters.

# What the theorems rest on

The table groups the hypotheses of `pqxdh_correct_extracted` and `sessionSetup_completion` by
kind.

:::table +header
*
  * Kind
  * Hypotheses
  * Role
*
  * Contracts
  * `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`, `HkdfSha256Contract` (replaced by `HkdfSha256RfcContract` in `sessionSetup_completion`), `RngTotal` for both views on `Dom`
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
  * `KyberDeltaCorrectAfterGenerate` (`pqxdh_correct_extracted` only)
  * KEM correctness error bound
*
  * Session set-up
  * `InitialStateContract` (`sessionSetup_completion` only)
  * `spqr::initial_state`
:::

The files `Protocols/Specs/Models/PQXDHGen.lean` and `Protocols/Specs/PQXDH.lean` record each
theorem's axiom list with `#guard_msgs in #print axioms`, so the repository build checks each
list against Lean's output. `pqxdh_correct` uses the 3 standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`). `pqxdh_correct_extracted` lists 50 axioms (those 3 and 47
Rust items without a Lean body), and `sessionSetup_completion` lists 55 (those 3 and 52 Rust
items). Thirteen of these Rust items are functions of libsignal's own code
(`Protocols/LEDGER.md`, section "Own code without a Lean body"; `Protocols/CONTRACTS.md`,
section 9). The honest run calls seven of them under contracts: `crypto::hkdf_sha256`,
`PrivateKey::calculate_agreement`, `PublicKey::is_torsion_free`,
`PrivateKey::calculate_signature`, `PublicKey::verify_signature_for_multipart_message`, and
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters`. The honest run never calls
the other six, which carry no contract: `KeyKind::key_length` for `kem::Public` and
`kem::Secret`, and `clear`, `encode_raw`, `encoded_len` and `merge_field` of
`proto::storage::SessionStructure`. The XEdDSA signer and verifier are libsignal's own
algorithm. `SignTotal` and `SignVerify` assume that signing returns and that a returned
signature is accepted. Their bodies have no Lean proof
([issue #108](https://github.com/Beneficial-AI-Foundation/libsignal-verify/issues/108)).

Lean's `#print axioms` lists the axioms reached through the elaborated statement and proof,
including definition bodies. None of the three lists contains `sorryAx`. These lists show
neither that the definitions express PQXDH nor that the hypotheses hold together. This
chapter shows the three statements, their model, experiment and contract definitions,
`callerRunWith`, `JointKeys` and `JointKeys.ofHandshakeKeys`. "Where to audit" lists the
remaining definitions with their files.

# Where to audit

* Statements: `pqxdh_correct`, `pqxdh_correct_extracted`, and `sessionSetup_completion`.
* Model definitions: `Types`, `Ops`, `Inputs`, `honestRun`, `joint`, `kemOK`, and the ten
  model predicates in section "The model with fallible primitives".
* Extracted-caller and set-up definitions: `RustOracleComp`, `rustRuntime`, `Params`,
  `CallerInputs`, `EntryPoints.extracted`, `callerRunWith`, `callerCompletionExp`,
  `callerJointKeyExp`, `JointKeys`, `JointKeys.ofHandshakeKeys`, `PQKeyPairShape`,
  `ECKeyPairValid`, `Refines`, and `sessionSetupExp`.
* Contracts: `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`, `HmacSha256`,
  `HkdfSha256Contract`, `HkdfSha256RfcContract`, `RngTotal`, `KyberDeltaCorrectAfterGenerate`,
  `InitialStateContract`, and `Protocols/CONTRACTS.md`.
* Axiom checks: `Protocols/Specs/Models/PQXDHGen.lean` and `Protocols/Specs/PQXDH.lean`.
* Trust ledger: `Protocols/LEDGER.md`, section "Own code without a Lean body".

The table lists the unboxed definitions used by the boxes.

:::table +header
*
  * Declaration
  * File
  * Role
*
  * `aliceStepDraw`, `aliceStep`, `bobStep`
  * `Protocols/Models/PQXDHGen/Caller.lean`
  * Model caller steps checking trust, signatures, reuse, version, stores, and accounts
*
  * `aliceCore`, `bobCore`
  * `Protocols/Models/PQXDHGen/Core.lean`
  * Model DH agreements, canonicality check, Kyber step, and key derivation
*
  * `honestStores`
  * `Protocols/Models/PQXDHGen/Honest.lean`
  * Model Bob stores returning supplied keys on matching IDs, else errors
*
  * `aliceSteps`, `bobSteps`
  * `Protocols/PQXDH/CallerSteps.lean`
  * Extracted caller steps; map errors and reuse to `none`, propagate faults
*
  * `honestBundle`, `honestMessage`
  * `Protocols/PQXDH/CallerSteps.lean`
  * Bob's signed bundle and Alice's message carrying her key and ciphertext
*
  * `honestBobStores`
  * `Protocols/PQXDH/CallerSteps.lean`
  * Code Bob stores returning bundle key pairs on matching IDs, else errors
*
  * `kyberKemAfterGenerate`
  * `Protocols/PQXDH/Kem.lean`
  * Extracted Kyber KEM encapsulating after `KeyPair.generate`; error ciphertexts return `none`
*
  * `IdentityKey.is_same_account`
  * `rust/Libsignal/Translated/Protocol/Funs.lean`
  * Extracted account check; returns `false` on distinct keys, else parses addresses
*
  * `AgreementDerived`, `AgreementTotal`, `TorsionFreeTotal`, `DerivedCanonical`, `KyberEncapsBadLength`, `KyberEncapsBackend`, `KyberDecaps`, `ToOwnedTotal`
  * `Protocols/PQXDH/Contracts.lean`
  * Eight `CoreContracts` clauses: curve25519 agreement and checks, Kyber1024 backend, string allocation
*
  * `hkdfSha256Okm96`, `hkdfSha256Okm`
  * `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`
  * RFC 5869 Extract-then-Expand over `H` (96 or `L` bytes)
:::
