import Verso
import VersoManual
import VersoBlueprint
import LibsignalVerifyBlueprint.Code
import Protocols.Models.PQXDHGen.Basic
import Protocols.Models.PQXDHGen.Construction
import Protocols.Models.PQXDHGen.Correctness.KeyAgreement
import Protocols.Models.PQXDHGen.Correctness.FirstMessage
import Protocols.Models.PQXDHGen.Correctness
import Protocols.Realization.RustOracleComp
import Protocols.Realization.FaultRefinement
import Protocols.PQXDH.Defs
import Protocols.PQXDH.Params
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.Kem
import Protocols.PQXDH.Construction
import Protocols.PQXDH.Correctness.CallerSteps
import Protocols.PQXDH.Correctness.Refinement
import Protocols.PQXDH.Correctness.SessionSetup
import Protocols.PQXDH.Correctness
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256
import Libsignal.Proofs.Protocol.State.PreKeyRecords
import Libsignal.Translated.Shared.RandCore
import Libsignal.Translated.Shared.Rand
import Libsignal.Translated.Core.CurveProvider
import Libsignal.Translated.Protocol.FunsExternal

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Correctness: model with fallible primitives and extracted code" =>
%%%
tag := "correctness"
%%%

This chapter states two first-message correctness theorems for one honest PQXDH run on fixed
inputs: `pqxdh_correct` for the model with fallible primitives, and `pqxdh_correct_extracted`
for the extracted synchronous caller steps with a synthetic AEAD wrapper. Under their
hypotheses, each theorem shows that with probability at least $`1 - \delta`, Bob decrypts
Alice's plaintext $`m`, both sides hold the same handshake keys, and the chain index is $`0`.

Any protocol rejection, primitive error, or Rust fault counts as a failure, so both theorems
give lower bounds only. In the extracted theorem, the AEAD scheme `P.aead` and key map
`syntheticAeadRoles` form a synthetic wrapper outside the extracted code. Production has no
such ciphertext and encrypts Alice's first message later under keys derived by the Double
Ratchet and SPQR.

Beside these two theorems stand the key-agreement theorems (`pqxdh_keyAgreement_correct` and
`pqxdh_keyAgreement_correct_extracted`), the refinement relation that transfers model results
to extracted code, the session set-up theorem (`sessionSetup_returnsSessions`), their
dependency lists, the leaf table of the extracted statements, and the axiom checks.

# First-message correctness for the model with fallible primitives

We start with the abstract PQXDH model with fallible primitives. Unlike the total primitives of
chapter 3, each primitive here returns either a value or a protocol error. A collection
$`\mathcal{T}` of _carrier types_ ({bpref "pqxdhgen_types"}[]) fixes the sets of the model:
curve25519 public and private keys ($`\mathrm{Pub}`, $`\mathrm{Priv}`), Kyber public and secret
keys ($`\mathrm{PK}`, $`\mathrm{SK}`), byte strings ($`\mathrm{Bytes}`), Kyber ciphertexts
($`\mathrm{CT}`), signatures, derived keys, protocol errors, party addresses, prekey identifiers,
message versions, session records, and remaining message fields. Here $`\mathrm{Bytes}` holds key
serializations, Diffie-Hellman outputs, and Kyber shared secrets. We write
$`\mathrm{EC} := \mathrm{Pub} \times \mathrm{Priv}` for curve25519 key pairs and
$`\mathrm{PQ} := \mathrm{PK} \times \mathrm{SK}` for Kyber key pairs. A handshake outputs a
record in $`\mathrm{Keys}` ({bpref "pqxdhgen_records"}[]) that holds a root key, a chain key with
its natural-number index, and a post-quantum ratchet key.

In one honest handshake ({bpref "pqxdhgen_honest_run"}[]) on primitives $`o`
({bpref "pqxdhgen_ops"}[]) and fixed non-random inputs $`I` ({bpref "pqxdhgen_inputs"}[]), Bob
signs his signed prekey, draws a Kyber key pair from `o.pqKeys`, signs it, and publishes his
bundle. Alice runs her step on that bundle with the identity-trust answer `true` (the identity store's
answer that Bob's identity is trusted), her identity key pair, and no stored session. Bob then
runs his step on Alice's message with the identity-trust answer `true`, his honest stores
({bpref "pqxdhgen_honest_stores"}[], `honestStores`, which return his identity key pair and each
prekey pair under its identifier in $`I`, and an error otherwise), and the fresh session record
(`o.fresh`, the starting session record used when no session is stored). If the handshake
succeeds, it returns both parties' records of the handshake, called views $`(a, b)`
({bpref "pqxdhgen_records"}[]). Alice's view $`a` holds her handshake parameters, her derived
handshake keys $`a.\mathrm{keys}`, and the Kyber ciphertext. Bob's view $`b` holds his handshake
parameters and his derived handshake keys $`b.\mathrm{keys}`. Given $`(a, b)`, Alice encrypts a
plaintext $`m` with an AEAD scheme $`(E, D)` over key space $`\mathcal{K}` under the key
$`\varphi(a.\mathrm{keys})`, where $`\varphi : \mathrm{Keys} \to \mathcal{K}` selects an AEAD
key from the handshake keys. Bob decrypts the ciphertext under $`\varphi(b.\mathrm{keys})`
({bpref "pqxdhgen_honest_first_message_run"}[]). Each party takes its associated data from its
view: Alice's identity public key, Bob's identity public key, and Bob's Kyber public key. We
write $`\mathsf{Run}_{\mathrm{FM}}` for this probabilistic experiment. We write
$`\mathsf{Deliv}_m` ({bpref "pqxdhgen_first_message_delivered"}[]) for the delivery event that
both views are returned, Bob decrypts $`m`, both views hold the same handshake keys, and the
chain index is $`0`.

Recall from {bpref "aead_perfectly_correct"}[] (chapter 2) that an AEAD scheme $`(E, D)` over
probabilistic computations is _perfectly correct_ (`AEAD.PerfectlyCorrect`) if its one-shot
correctness experiment ({bpref "aead_correct_exp"}[]) succeeds with probability $`1` for every
plaintext and associated data. That experiment draws a key uniformly from $`\mathcal{K}`,
encrypts the plaintext, decrypts the ciphertext, and checks whether decryption recovers the
plaintext. Because that experiment draws a key uniformly from $`\mathcal{K}` and compares
plaintexts, the theorem below requires uniform sampling on $`\mathcal{K}` and decidable equality
on the plaintext space $`\mathcal{M}`.

Recall from {bpref "kem_delta_correct"}[] (chapter 2) that a KEM is _$`\delta`-correct_ under a
runtime if its correctness error is at most $`\delta`. Equivalently, key generation,
encapsulation, and decapsulation recover the encapsulated secret with probability at least
$`1 - \delta`. From primitives $`o`, the model forms a KEM $`\Lambda(o)` over probabilistic
computations ({bpref "pqxdhgen_kem_of"}[]). Its key generation is `o.pqKeys`, its encapsulation
runs Alice's combined draw (`o.aliceDraw`) of her base key pair and Kyber encapsulation, and its
decapsulation is `o.decaps`. An error in either half of `o.aliceDraw` or in `o.decaps` counts as
a failure of $`\Lambda(o)`. The Kyber operations of $`o` are _$`\delta`-correct_
(`KemDeltaCorrect`, {bpref "pqxdhgen_kem_delta_correct"}[]) if $`\Lambda(o)` is
$`\delta`-correct under the `ProbComp` runtime.

::::theorem "pqxdhgen_correct" (lean := "Protocols.Models.PQXDHGen.pqxdh_correct") (uses := "pqxdhgen_types, pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_records, pqxdhgen_pq_keys_shape, pqxdhgen_alice_draw_valid, pqxdhgen_sign_valid, pqxdhgen_agree_symm, pqxdhgen_pub_canonical, pqxdhgen_derive_returns, pqxdhgen_fresh_no_reuse, pqxdhgen_honest, pqxdhgen_kem_delta_correct, aead_scheme, aead_perfectly_correct, aead_correct_exp, pqxdhgen_honest_first_message_run, pqxdhgen_first_message_delivered, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.pqxdh_correct (part := "signature") -docstrings -comments
Let $`\mathcal{T}` be model carrier types ({bpref "pqxdhgen_types"}[]), let $`o` be fallible
primitives over $`\mathcal{T}` ({bpref "pqxdhgen_ops"}[]), and let $`I` be fixed non-random
inputs ({bpref "pqxdhgen_inputs"}[]). Let $`\mathcal{M}` be a plaintext space with decidable
equality, let $`\mathcal{K}` be an AEAD key space with uniform sampling, and let $`\mathcal{C}`
be an AEAD ciphertext space (distinct from Kyber ciphertexts $`\mathrm{CT}`). Let $`(E, D)` be an
AEAD scheme over probabilistic computations ({bpref "aead_scheme"}[]) with plaintexts
$`\mathcal{M}`, keys $`\mathcal{K}`, associated data
$`\mathrm{Pub} \times \mathrm{Pub} \times \mathrm{PK}`, and ciphertexts $`\mathcal{C}`. Let
$`\varphi : \mathrm{Keys} \to \mathcal{K}` select an AEAD key from the handshake keys, let
$`m \in \mathcal{M}` be Alice's first-message plaintext, and let $`\delta \in [0, \infty]` be an
error bound.

Let `valid`, `shape`, `good`, and `cipher` be arbitrary predicates on curve25519 key pairs
$`\mathrm{EC}`, Kyber key pairs $`\mathrm{PQ}`, byte strings $`\mathrm{Bytes}`, and Kyber
ciphertexts $`\mathrm{CT}`. The theorem holds for every choice that satisfies the requirements
below: `valid` marks the curve25519 key pairs in $`I` and in Alice's base-key draw on which
signing, agreement, and canonicality hold; `shape` marks the Kyber key pairs that Bob draws;
`good` marks the byte strings that agreement and encapsulation return and on which key derivation
succeeds; and `cipher` marks the Kyber ciphertexts that Alice's draw returns. Suppose the
following requirements hold.

Requirements on the primitives:

1. Bob's Kyber key draw returns key pairs that satisfy `shape`
   ({bpref "pqxdhgen_pq_keys_shape"}[], `PqKeysShape`).
2. Alice's draw on a Kyber key pair that satisfies `shape` returns a `valid` base key pair, a
   `good` secret, and a ciphertext that satisfies `cipher`
   ({bpref "pqxdhgen_alice_draw_valid"}[], `AliceDrawValid`).
3. Signing with a `valid` curve25519 key pair succeeds without error and verifies
   ({bpref "pqxdhgen_sign_valid"}[], `SignValid`).
4. Diffie-Hellman agreement on two `valid` key pairs is symmetric and returns a `good` byte
   string ({bpref "pqxdhgen_agree_symm"}[], `AgreeSymm`).
5. Every `valid` curve25519 key pair has a canonical public key
   ({bpref "pqxdhgen_pub_canonical"}[], `PubCanonical`).
6. Key derivation on `good` inputs succeeds with chain index $`0`
   ({bpref "pqxdhgen_derive_returns"}[], `DeriveReturns`).
7. The session-reuse check on the fresh record returns `false` and leaves the record unchanged
   ({bpref "pqxdhgen_fresh_no_reuse"}[], `FreshNoReuse`).

Requirements on the inputs, the AEAD scheme, and the Kyber operations:

* The fixed inputs $`I` are honest: their key pairs satisfy `valid`, the version is not
  pre-Kyber, and both account checks return without error ({bpref "pqxdhgen_honest"}[], `Honest`).
* The AEAD scheme $`(E, D)` is perfectly correct
  ({bpref "aead_perfectly_correct"}[], `AEAD.PerfectlyCorrect`).
* The Kyber KEM $`\Lambda(o)` is $`\delta`-correct under `ProbComp`
  ({bpref "pqxdhgen_kem_delta_correct"}[], `KemDeltaCorrect`).

Then, for $`\mathsf{Run}_{\mathrm{FM}}` on $`(o, (E, D), \varphi, I, m)` and $`\mathsf{Deliv}_m`,
$$`1 - \delta \le \Pr[x \leftarrow \mathsf{Run}_{\mathrm{FM}} : \mathsf{Deliv}_m(x)].`
:::
::::

In Lean, the carrier collection $`\mathcal{T}` is `t : Types` (with sets `t.Pub`, `t.Priv`,
`t.PK`, `t.SK`, `t.Bytes`, `t.CT`, key pairs `EC t` and `PQ t`, and handshake keys `Keys t`), and
the fixed inputs $`I` are `c : Inputs t`. The AEAD scheme $`(E, D)` is `ae` over plaintexts
`Msg`, keys `κ`, and ciphertexts `C`, and the key-selection map $`\varphi` is `key`. The KEM
$`\Lambda(o)` is `kemOf o`, the experiment $`\mathsf{Run}_{\mathrm{FM}}` is
`honestFirstMessageRun o ae key c m`, and the delivery event $`\mathsf{Deliv}_m` is
`firstMessageDelivered m`.

The delivery experiment (`honestFirstMessageRun`) runs the honest handshake (`honestRun`) and
then the first-message exchange (`firstMessage`). A rejection or primitive error during the
handshake stops the run with `none`. A failed decryption returns Alice's view paired with `none`.
The delivery event (`firstMessageDelivered m`) is false on both outcomes, so rejections and
primitive errors never count as success.

Unlike the key-agreement theorem below (`pqxdh_keyAgreement_correct`), this theorem does not
require decapsulation to return a byte string that satisfies `good` on every Kyber key pair that
satisfies `shape` and every ciphertext that satisfies `cipher` (`DecapsReturns`). The
$`\delta`-correctness requirement on the Kyber operations (`KemDeltaCorrect`) already bounds how
often decapsulation fails or returns a different secret on draws of the KEM experiment (`kemOK`).
The predicate `cipher` appears here only in the requirement on Alice's draw (`AliceDrawValid`).
This theorem covers one honest run on fixed inputs and assumes every primitive requirement as a
hypothesis. It says nothing about the extracted code, repeated sessions, or an adversary.

To collect the repository definitions behind `pqxdh_correct`, Lean walks the constants reached
from the theorem's type, unfolding definition values and inductive constructors for constants
whose defining module lies under `Protocols.*` or `Libsignal.Proofs.*`, and stops at the first
constant whose defining module lies outside those two module trees. (Membership depends on the
defining module rather than the declaration namespace: for example, `AEAD.CorrectExp` is in
scope because its defining module is `Protocols.ToVCVio.CryptoFoundations.AEAD`.) The walk
visits 159 in-scope constants. Filtering out internal-detail names, projections, constructors,
recursors, and internal matcher and proof names leaves 45 reported in-scope top-level
declarations: 40 appear in this chapter (including `AEAD.CorrectExp`, which chapter 2 uses
without a separate definition) and 5 appear in chapters 2 and 3 (`AEAD.Scheme`,
`AEAD.PerfectlyCorrect`, `KEMScheme.deltaCorrect`, `KEMScheme.correctnessError`, and
`KeyMaterial`).

## First-message run and event

::::definition "pqxdhgen_honest_first_message_run" (lean := "Protocols.Models.PQXDHGen.honestFirstMessageRun") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_records, pqxdhgen_honest_run, pqxdhgen_first_message, aead_scheme, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestFirstMessageRun -docstrings -comments
For primitives $`o`, an AEAD scheme $`\mathrm{ae}`, a key map $`\mathrm{key} : \mathrm{Keys}(t) \to \kappa`,
inputs $`c`, and a plaintext $`m`, `honestFirstMessageRun` runs `honestRun o c`. If `honestRun`
returns `none`, the experiment returns `none`. If `honestRun` returns `some (a, b)`, the
experiment runs `firstMessage ae key m a b` and wraps its result in `some`.
:::
::::

::::definition "pqxdhgen_first_message" (lean := "Protocols.Models.PQXDHGen.firstMessage") (uses := "pqxdhgen_records, pqxdhgen_alice_ad, pqxdhgen_bob_ad, aead_scheme, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.firstMessage -docstrings -comments
Given an AEAD scheme $`\mathrm{ae}`, a key map $`\mathrm{key} : \mathrm{Keys}(t) \to \kappa`,
a plaintext $`m`, Alice's view $`a \in \mathrm{AView}(t)`, and Bob's view
$`b \in \mathrm{BView}(t)`, `firstMessage` encrypts $`m` with `ae.encrypt` under `key a.keys`
and associated data `aliceAD a` to obtain a ciphertext `body`, and then decrypts `body` with
`ae.decrypt` under `key b.keys` and associated data `bobAD b`. It returns `(a, some (b, m'))`
when decryption returns `some m'`, and `(a, none)` when decryption returns `none`.
:::
::::

::::definition "pqxdhgen_alice_ad" (lean := "Protocols.Models.PQXDHGen.aliceAD") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceAD -docstrings -comments
For Alice's view $`a \in \mathrm{AView}(t)`, `aliceAD a` is the triple
$`(a.\mathrm{params}.\mathrm{identity}.1,\ a.\mathrm{params}.\mathrm{remote},\ a.\mathrm{params}.\mathrm{kyber})`
in $`t.\mathrm{Pub} \times t.\mathrm{Pub} \times t.\mathrm{PK}`: Alice's identity public key,
Bob's identity key, and Bob's Kyber prekey, as Alice's parameters record them.
:::
::::

::::definition "pqxdhgen_bob_ad" (lean := "Protocols.Models.PQXDHGen.bobAD") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobAD -docstrings -comments
For Bob's view $`b \in \mathrm{BView}(t)`, `bobAD b` is the triple
$`(b.\mathrm{params}.\mathrm{remote},\ b.\mathrm{params}.\mathrm{identity}.1,\ b.\mathrm{params}.\mathrm{kyber}.1)`
in $`t.\mathrm{Pub} \times t.\mathrm{Pub} \times t.\mathrm{PK}`: Alice's identity key, Bob's
identity public key, and the public half of Bob's Kyber prekey pair, as Bob's parameters record
them.
:::
::::

Including Bob's Kyber prekey in the associated data follows the optional generic-KEM variant of
Signal's PQXDH specification (KS, Sections 3.3 and 4.12). The triple stays unencoded because
wire encoding of associated data lies outside this model. In `FirstMessage.lean`, the lemma
`honestRun_ad` proves that `aliceAD a = bobAD b` for every pair of views `some (a, b)` in the
support of `honestRun o c`, with no hypothesis on the primitives.

::::definition "pqxdhgen_first_message_delivered" (lean := "Protocols.Models.PQXDHGen.firstMessageDelivered") (uses := "pqxdhgen_records, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.firstMessageDelivered -docstrings -comments
For a plaintext $`m \in \mathrm{Msg}`, the event `firstMessageDelivered m` holds on an output
of `honestFirstMessageRun` if the output has the form `some (a, some (b, m'))` with
$`m' = m`, $`a.\mathrm{keys} = b.\mathrm{keys}`, and $`b.\mathrm{keys}.\mathrm{index} = 0`
(so both chain indices equal $`0`). On `none` and on `some (a, none)`, the event is `False`.
:::
::::

The AEAD hypothesis `AEAD.PerfectlyCorrect` (chapter 2) requires the one-shot correctness
experiment `AEAD.CorrectExp` below to return `true` with probability 1 for every plaintext
and associated data.

::::definition "aead_correct_exp" (lean := "AEAD.CorrectExp") (uses := "aead_scheme, prob_comp")
:::LibsignalVerifyBlueprint.pair AEAD.CorrectExp -docstrings -comments
Given an AEAD scheme `aead` over `ProbComp` whose plaintext type `Msg` has decidable equality
(`DecidableEq Msg`) and whose key type `Key` carries uniform sampling (`SampleableType Key`),
a plaintext `msg`, and associated data `ad`, `AEAD.CorrectExp` samples a key $`k` uniformly
from `Key`, encrypts `msg` under $`k` and `ad` to obtain a ciphertext $`c`, and returns `true`
if `aead.decrypt k ad c = some msg` and `false` otherwise.
:::
::::

By `AEAD.perfectlyCorrect_iff` (`Protocols/ToVCVio/CryptoFoundations/AEAD.lean`), perfect
correctness holds if and only if decryption recovers `msg` on every ciphertext in the support
of `aead.encrypt k ad msg`, for every key $`k`, associated data `ad`, and plaintext `msg`.

## Key agreement

Beside `pqxdh_correct` stands the key-agreement theorem for the same model. It stops at the
handshake views, drops `AEAD.PerfectlyCorrect ae`, and adds `DecapsReturns` so that `honestRun`
returns both views with probability 1.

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

## Handshake run and event

::::definition "pqxdhgen_honest_run" (lean := "Protocols.Models.PQXDHGen.honestRun") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_alice_steps, pqxdhgen_bob_steps, pqxdhgen_honest_stores, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp, pqxdhgen_types")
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

::::definition "pqxdhgen_alice_steps" (lean := "Protocols.Models.PQXDHGen.aliceStepDraw, Protocols.Models.PQXDHGen.aliceStep, Protocols.Models.PQXDHGen.aliceCore") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp, pqxdhgen_types")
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

::::definition "pqxdhgen_bob_steps" (lean := "Protocols.Models.PQXDHGen.bobStep, Protocols.Models.PQXDHGen.bobCore") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_messages_and_stores, pqxdhgen_honest_stores, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobStep -docstrings -comments
`bobStep` checks trust, session reuse, and version, reads Bob's stores, runs `o.account`, and
calls `bobCore`, with `none` for a reused session.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobCore -docstrings -comments
`bobCore` checks `o.canonical p.base`, runs Bob's three or four DH agreements, decapsulates
`p.ct`, and calls `o.derive`.
:::
::::

::::definition "pqxdhgen_honest_stores" (lean := "Protocols.Models.PQXDHGen.honestStores, Protocols.Models.PQXDHGen.orError") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_messages_and_stores, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestStores -docstrings -comments
`honestStores` returns `c.ikB` and the supplied prekeys on matching IDs in `c`, or the errors
of `o` on absent keys or other IDs. Under `open Classical in`, the ID equality tests are
classical.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.orError -docstrings -comments
`orError` maps `some a` to `.ok a` and `none` to `.error e`.
:::
::::

::::definition "pqxdhgen_joint" (lean := "Protocols.Models.PQXDHGen.joint") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.joint -docstrings -comments
The event `joint` holds on an output of `honestRun` if the output is `some (a, b)` with
$`a.\mathrm{keys} = b.\mathrm{keys}` (equal root, chain, chain index and post-quantum ratchet
keys) and $`b.\mathrm{keys}.\mathrm{index} = 0`. It is false on `none`.
:::
::::

## Hypotheses

::::definition "pqxdhgen_pq_keys_shape" (lean := "Protocols.Models.PQXDHGen.PqKeysShape") (uses := "pqxdhgen_ops, pqxdhgen_types, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.PqKeysShape -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let `shape` be a predicate
on Kyber key pairs $`\mathrm{PQ}`. The requirement `PqKeysShape` holds if every Kyber key pair in
the support of Bob's Kyber key draw (`o.pqKeys`) satisfies `shape`.
:::
::::

::::definition "pqxdhgen_alice_draw_valid" (lean := "Protocols.Models.PQXDHGen.AliceDrawValid") (uses := "pqxdhgen_ops, pqxdhgen_types, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AliceDrawValid -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let `valid`, `shape`,
`good`, and `cipher` be predicates on curve25519 key pairs $`\mathrm{EC}`, Kyber key pairs
$`\mathrm{PQ}`, byte strings $`\mathrm{Bytes}`, and Kyber ciphertexts $`\mathrm{CT}`. The
requirement `AliceDrawValid` holds if, for every Kyber key pair that satisfies `shape`, every
outcome in the support of Alice's draw (`o.aliceDraw` on that pair's public key) returns two
results without error: a base key pair in $`\mathrm{EC}` that satisfies `valid`, and a Kyber
encapsulation whose shared secret satisfies `good` and whose ciphertext satisfies `cipher`.
:::
::::

::::definition "pqxdhgen_sign_valid" (lean := "Protocols.Models.PQXDHGen.SignValid") (uses := "pqxdhgen_ops, pqxdhgen_types, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.SignValid -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let `valid` be a predicate
on curve25519 key pairs $`\mathrm{EC}`. The requirement `SignValid` holds if, for every
curve25519 key pair that satisfies `valid` and every byte string in $`\mathrm{Bytes}`, every
outcome in the support of signing (`o.sign` on the private key and that byte string) returns a
signature without error, and that signature passes verification (`o.verify`) under the public key
and that byte string.
:::
::::

::::definition "pqxdhgen_agree_symm" (lean := "Protocols.Models.PQXDHGen.AgreeSymm") (uses := "pqxdhgen_ops, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AgreeSymm -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, let `valid` be a predicate on
curve25519 key pairs $`\mathrm{EC}`, and let `good` be a predicate on byte strings
$`\mathrm{Bytes}`. The requirement `AgreeSymm` holds if, for any two curve25519 key pairs that
satisfy `valid`, Diffie-Hellman agreement (`o.agree`) in both directions (each private key with
the other public key) returns the same byte string without error, and that byte string satisfies
`good`.
:::
::::

The name `AgreeSymm` states less than its definition. Both agreements must succeed without
error and return the same value satisfying `good`.

::::definition "pqxdhgen_pub_canonical" (lean := "Protocols.Models.PQXDHGen.PubCanonical") (uses := "pqxdhgen_ops, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.PubCanonical -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let `valid` be a predicate
on curve25519 key pairs $`\mathrm{EC}`. The requirement `PubCanonical` holds if the public key of
every curve25519 key pair that satisfies `valid` passes the canonicality test `o.canonical`
(returns `true`).
:::
::::

::::definition "pqxdhgen_derive_returns" (lean := "Protocols.Models.PQXDHGen.DeriveReturns") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.DeriveReturns -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let `good` be a predicate
on byte strings $`\mathrm{Bytes}`. The requirement `DeriveReturns` holds if, whenever the three
mandatory Diffie-Hellman outputs, the optional fourth output (if present), and the Kyber shared
secret all satisfy `good`, key derivation (`o.derive`) returns handshake keys in $`\mathrm{Keys}`
without error, with chain index $`0`.
:::
::::

::::definition "pqxdhgen_fresh_no_reuse" (lean := "Protocols.Models.PQXDHGen.FreshNoReuse") (uses := "pqxdhgen_ops, pqxdhgen_messages_and_stores, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.FreshNoReuse -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`. The requirement `FreshNoReuse`
holds if the session-reuse check (`o.reuse`) on every wire message against the fresh session
record (`o.fresh`) returns `false` without error and leaves `o.fresh` unchanged.
:::
::::

::::definition "pqxdhgen_honest" (lean := "Protocols.Models.PQXDHGen.Honest") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Honest -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, let `valid` be a predicate on
curve25519 key pairs $`\mathrm{EC}`, and let $`I` be fixed non-random inputs for one honest run
({bpref "pqxdhgen_inputs"}[]). The inputs $`I` are _honest_ (`Honest`) if three conditions hold:

* Alice's and Bob's identity key pairs, Bob's signed prekey pair, and Bob's one-time prekey pair
  (if present) all satisfy `valid`.
* The message version is not the pre-Kyber version: the version test `o.preKyber` returns `false`
  on it.
* Both same-account checks (`o.account` in Alice-to-Bob and Bob-to-Alice order on the identity
  public keys and addresses of $`I`) return a Boolean without error.
:::
::::

::::definition "pqxdhgen_decaps_returns" (lean := "Protocols.Models.PQXDHGen.DecapsReturns") (uses := "pqxdhgen_ops, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.DecapsReturns -docstrings -comments
Given primitives $`o` and predicates `shape`, `cipher` and `good`, `DecapsReturns` holds if,
for every $`k` with `shape k` and every $`\mathrm{ct}` with `cipher ct`, there exists
$`\mathrm{ss}` such that `o.decaps k.2 ct = .ok ss` and `good ss`.
:::
::::

To phrase Kyber correctness through chapter 2's `KEMScheme.deltaCorrect`, we package the Kyber
operations of $`o` as a `KEMScheme` over `ProbComp`.

::::definition "pqxdhgen_kem_of" (lean := "Protocols.Models.PQXDHGen.kemOf") (uses := "pqxdhgen_ops, kem_scheme, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.kemOf -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`. The KEM $`\Lambda(o)`
(`kemOf o`) packages the Kyber operations of $`o` as a KEM over probabilistic computations
({bpref "kem_scheme"}[], chapter 2) with Kyber public keys $`\mathrm{PK}`, Kyber secret keys
$`\mathrm{SK}`, shared-secret answers (either a byte string in $`\mathrm{Bytes}` or a protocol
error), and ciphertext answers (either a Kyber ciphertext in $`\mathrm{CT}` or a protocol error):

* Key generation (`keygen`) draws a Kyber key pair from `o.pqKeys`.
* Encapsulation (`encaps`) on a Kyber public key runs Alice's combined draw (`o.aliceDraw`). If
  both halves return without error, `encaps` returns the Kyber ciphertext and shared secret as
  value answers. If either half returns an error, `encaps` returns the first error as both the
  ciphertext answer and the shared-secret answer.
* Decapsulation (`decaps`) on a Kyber secret key and a ciphertext answer applies `o.decaps` and
  wraps that answer in `some` when the input carries a ciphertext, and returns `none` when the
  input carries an error.
:::
::::

::::definition "pqxdhgen_kem_delta_correct" (lean := "Protocols.Models.PQXDHGen.KemDeltaCorrect") (uses := "pqxdhgen_kem_of, kem_delta_correct, prob_comp_runtime, pqxdhgen_types, pqxdhgen_ops, prob_comp_runtime_canonical, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.KemDeltaCorrect -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let $`\delta \in [0, \infty]`
be an error bound. The Kyber operations of $`o` are _$`\delta`-correct_ (`KemDeltaCorrect`) if
the KEM $`\Lambda(o)` ({bpref "pqxdhgen_kem_of"}[]) is $`\delta`-correct under the `ProbComp`
runtime ({bpref "kem_delta_correct"}[], chapter 2), meaning that its correctness error is at most
$`\delta`.
:::
::::

::::definition "pqxdhgen_kem_ok" (lean := "Protocols.Models.PQXDHGen.kemOK") (uses := "pqxdhgen_ops, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.kemOK -docstrings -comments
For primitives $`o`, `kemOK` draws a Kyber key pair `pq` from `o.pqKeys` and `(g, e)` from
`o.aliceDraw pq.1`. It returns `false` if `g`, `e`, or `o.decaps pq.2 ct` is an error.
Otherwise it returns `true` when decapsulation recovers the encapsulated secret (`ss' = ss`)
and `false` otherwise. Under `open Classical in`, the secret equality test is classical.
:::
::::

By `kemOf_deltaCorrect_iff` (`Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`),
`KemDeltaCorrect o δ` holds if and only if
$$`1 - \delta \le \Pr[b \leftarrow \mathrm{kemOK}(o) : b = \mathrm{true}].`
Because `kemOf` maps an error in either component of `o.aliceDraw` to an error ciphertext whose
decapsulation is `none`, `KemDeltaCorrect` counts a failed draw of Alice's base key pair as a
failure alongside Kyber encapsulation errors and decapsulation mismatches.

## Data

::::definition "pqxdhgen_types" (lean := "Protocols.Models.PQXDHGen.Types, Protocols.Models.PQXDHGen.EC, Protocols.Models.PQXDHGen.PQ, Protocols.Models.PQXDHGen.Ans, Protocols.Models.PQXDHGen.KM") (uses := "pqxdh_key_material")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Types -docstrings -comments
A collection $`\mathcal{T}` of _carrier types_ (`Types`) fixes fourteen sets for the model:
curve25519 public and private keys ($`\mathrm{Pub}`, $`\mathrm{Priv}`), Kyber public and secret
keys ($`\mathrm{PK}`, $`\mathrm{SK}`), byte strings ($`\mathrm{Bytes}`, for key serializations,
Diffie-Hellman outputs, and Kyber shared secrets), Kyber ciphertexts ($`\mathrm{CT}`),
signatures, derived keys, protocol errors, party addresses, prekey identifiers, message versions,
session records, and the remaining fields of Alice's message (`Tail`: the registration identifier,
the embedded message, and the serialized bytes that the existing-session check may read). From
$`\mathcal{T}`, we form curve25519 key pairs $`\mathrm{EC} := \mathrm{Pub} \times \mathrm{Priv}`,
Kyber key pairs $`\mathrm{PQ} := \mathrm{PK} \times \mathrm{SK}`, and fallible primitive answers
`Ans` (either a value of the output type or a protocol error).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.EC -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.PQ -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Ans -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.KM -docstrings -comments
`KM` specialises the handshake key-material tuple `KeyMaterial` ({bpref "pqxdh_key_material"}[],
chapter 3) to byte strings $`\mathrm{Bytes}` (three or four Diffie-Hellman outputs and the Kyber
shared secret).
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
Given model carrier types $`\mathcal{T}` ({bpref "pqxdhgen_types"}[]), a record $`I` of _fixed
non-random inputs_ (`Inputs`) fixes the non-random data for one honest run:

* Alice's and Bob's identity key pairs (`ikA`, `ikB`);
* Bob's signed prekey pair (`spk`) and optional one-time prekey pair (`opk`);
* Alice's and Bob's party addresses (`a`, `b`);
* Bob's three prekey identifiers: signed (`signedId`), Kyber (`kyberId`), and one-time (`oneId`);
* Alice's message version (`version`) and remaining message fields (`tail`).
:::
::::

::::definition "pqxdhgen_records" (lean := "Protocols.Models.PQXDHGen.AView, Protocols.Models.PQXDHGen.BView, Protocols.Models.PQXDHGen.Keys, Protocols.Models.PQXDHGen.AParams, Protocols.Models.PQXDHGen.BParams, Protocols.Models.PQXDHGen.AliceExit") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AView -docstrings -comments
`AView t` collects the output of Alice's model step: her handshake parameters
`params : AParams t`, the derived handshake keys `keys : Keys t`, and the Kyber ciphertext
`ct : t.CT`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.BView -docstrings -comments
`BView t` collects the output of Bob's model step: his handshake parameters
`params : BParams t` and the derived handshake keys `keys : Keys t`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Keys -docstrings -comments
`Keys t` holds the derived handshake output: the root key `root : t.Key`, the chain key
`chain : t.Key` with its natural-number index `index : ℕ`, and the post-quantum ratchet key
`pqr : t.Key`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AParams -docstrings -comments
`AParams t` collects the inputs that Alice passes to `aliceCore`: her identity and base
curve25519 key pairs, Bob's identity, signed prekey, optional one-time prekey, ratchet key,
and Kyber public key, and the account-check Boolean `sameAccount`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.BParams -docstrings -comments
`BParams t` collects the inputs that Bob passes to `bobCore`: his identity, signed prekey,
optional one-time prekey, and Kyber key pairs, Alice's identity and base public keys, the
Kyber ciphertext `ct`, and the account-check Boolean `sameAccount`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AliceExit -docstrings -comments
`AliceExit` records the last random-call stage reached by Alice's model step: `start` (before
any draw), `generated` (after base-key generation), or `encapsulated` (at Kyber
encapsulation).
:::
::::

::::definition "pqxdhgen_messages_and_stores" (lean := "Protocols.Models.PQXDHGen.Bundle, Protocols.Models.PQXDHGen.Wire, Protocols.Models.PQXDHGen.Stores") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Bundle -docstrings -comments
`Bundle t` models Bob's published prekey bundle: his identity public key, his signed prekey
with its identifier and signature, his Kyber public key with its identifier and signature,
and an optional one-time prekey public key and optional identifier as separate fields.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Wire -docstrings -comments
`Wire t` models Alice's initial message to Bob: the message version, the optional one-time
prekey identifier, the signed prekey identifier, an optional Kyber payload pairing a Kyber
prekey identifier with a ciphertext, Alice's base and identity public keys, and the remaining
fields `tail : t.Tail`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Stores -docstrings -comments
`Stores t` models the answers of Bob's local stores: his identity key pair (`Ans t (EC t)`)
and lookup maps returning, for each prekey identifier, the stored signed prekey pair, Kyber
prekey pair, or one-time prekey pair (each as an answer in `Ans t`).
:::
::::

`Protocols/Specs/Models/PQXDHGen/Correctness.lean` checks `pqxdh_correct` against
`standardAxioms` with `guard_axioms`, and `Protocols/Specs/Models/PQXDHGen.lean` checks
`pqxdh_keyAgreement_correct` with `#guard_msgs in #print axioms`. Both checks list only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Event probability (VCVio)
and extended non-negative reals (Mathlib) come from external libraries.

# First-message correctness for the extracted caller steps

We now turn to the extracted Rust code of libsignal and transfer the model theorem above
({bpref "pqxdhgen_correct"}[]) to the extracted synchronous caller steps. Extracted Rust
functions live in Aeneas's `Result` monad, where a call returns a value (which may itself be a
protocol error), panics, or diverges. We lift these functions into probabilistic computations
with faults (`RustOracleComp`, {bpref "rust_runtime"}[]). Under the Rust runtime
$`R_{\mathrm{rust}}` (`rustRuntime`), each computation has an output distribution in which panics
and divergence contribute missing probability mass.

One honest run of the callers (`callerRun`, {bpref "pqxdh_caller_run_with"}[]) takes external
parameters $`P` ({bpref "pqxdh_code_params"}[]), fixed caller inputs $`I`
({bpref "pqxdh_caller_inputs"}[]), and timestamps $`\mathrm{ts}_S` and $`\mathrm{ts}_K` for Bob's
signed and Kyber prekey records. First, Bob signs his signed prekey, draws a Kyber key pair from
`P.pqKeygen`, signs it, and publishes his bundle. Next, Alice draws a generator state from
`P.coins` and runs her synchronous steps (`aliceSteps`), which call the initiator's extracted
entry point `pqxdh_initiate` (`EntryPoints.extracted`, {bpref "pqxdh_entry_points_extracted"}[]).
She runs on Bob's bundle with the identity-trust answer `true` (the identity store's answer that
Bob's identity is trusted), her identity key pair, and no stored session. After Alice's steps,
Bob builds his prekey records on timestamps $`\mathrm{ts}_S` and $`\mathrm{ts}_K` with the
extracted constructors and creates a fresh session record (`SessionRecord.new_fresh`, which holds
no current or previous session). Bob then runs his synchronous steps (`bobSteps`), which call the
responder's extracted entry point `pqxdh_accept`, on Alice's message with the identity-trust
answer `true`, his honest stores, and that fresh session record. His honest stores
({bpref "pqxdh_honest_data_builders"}[], `honestBobStores`) return his identity key pair and
those prekey records under the bundle's identifiers, and return an error otherwise.

If both callers' steps succeed, the run returns both parties' records of the handshake, called
views $`(a, b)` ({bpref "pqxdh_caller_views"}[], `AliceView` and `BobView`). Alice's view $`a`
holds her generated base key pair, her generator states before and after `pqxdh_initiate`, her
initiator parameters, and the returned agreement (which holds her derived handshake keys
`a.agreement.keys` and the Kyber ciphertext). Bob's view $`b` holds his recipient parameters and
his derived handshake keys `b.keys`. A synthetic wrapper (`callerFirstMessageRun`,
{bpref "pqxdh_caller_first_message_run"}[]) then takes each party's joint key record (`JointKeys`,
{bpref "pqxdh_caller_joint_key_exp"}[]) from their handshake keys. Alice encrypts her plaintext
$`m` with `P.aead` under her derived chain key (`syntheticAeadRoles`,
{bpref "pqxdh_synthetic_aead_roles"}[]), and Bob decrypts the ciphertext under his derived chain
key. As in the model, each party takes its associated data from the parameter record in its view:
Alice's identity public key, Bob's identity public key, and Bob's Kyber public key. We write
$`\mathsf{Exp}_{\mathrm{ext}}` for the Boolean delivery experiment (`callerFirstMessageExp`,
{bpref "pqxdh_caller_first_message_exp"}[]), which returns `true` only when both views are
returned, Bob decrypts $`m`, both joint key records (`JointKeys`) are equal, and the chain index
is $`0` (`0#u32`).

Perfect correctness of `P.aead` is the notion of {bpref "aead_perfectly_correct"}[] (chapter 2)
recalled above. It uses the uniform sampling instance on the 32-byte key type `Key`
({bpref "pqxdh_sampleable_key_bytes"}[]) and decidable equality on the plaintext space
$`\mathcal{M}`.

For the Kyber error bound, we package the extracted Kyber operations into a KEM
$`\Lambda_{\mathrm{ext}}(P)` over `RustOracleComp` (`kyberKemAfterGenerate P`,
{bpref "pqxdh_kyber_kem"}[]). Its key generation is Bob's Kyber key draw (`P.pqKeygen`). Its
encapsulation draws a generator state from `P.coins`, runs Core's extracted
`curve.KeyPair.generate`, and runs extracted Kyber-1024 encapsulation on the returned state. Its
decapsulation is extracted Kyber-1024 decapsulation. The extracted Kyber operations after key
generation are _$`\delta`-correct_ (`KyberDeltaCorrectAfterGenerate`,
{bpref "pqxdh_kyber_delta_correct_after_generate"}[]) if $`\Lambda_{\mathrm{ext}}(P)` is
$`\delta`-correct under $`R_{\mathrm{rust}}` ({bpref "kem_delta_correct"}[], chapter 2), where
panics, divergence, and protocol errors count as failures.

::::theorem "pqxdh_correct_extracted" (lean := "Protocols.PQXDH.pqxdh_correct_extracted") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_first_message_exp, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_ec_keypair_clamped, pqxdh_honest_data_builders, aead_perfectly_correct, aead_correct_exp, pqxdh_sampleable_key_bytes, pqxdh_kyber_delta_correct_after_generate, rust_runtime, pqxdh_handwritten_external_models, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqxdh_correct_extracted (part := "signature") -docstrings -comments
Let $`\mathrm{Rand}` be a set of generator states, let $`\mathcal{M}` be a plaintext space with
decidable equality, let $`\mathcal{C}` be an AEAD ciphertext space (distinct from serialized
Kyber ciphertexts), and let $`\mathrm{Id}_{\mathrm{EC}}` and $`\mathrm{Id}_{\mathrm{KEM}}` be
sets of curve25519 and Kyber prekey identifiers. Let $`P` be external parameters
({bpref "pqxdh_code_params"}[]), let $`I` be fixed caller inputs ({bpref "pqxdh_caller_inputs"}[]),
let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's signed and Kyber prekey timestamps, let
$`m \in \mathcal{M}` be Alice's first-message plaintext, and let $`\delta \in [0, \infty]` be an
error bound.

Let $`H` be an arbitrary MAC interface that maps pairs of byte strings to 32-byte tags
({bpref "pqxdh_hkdf_contract"}[]), and let $`\mathrm{Dom}` be an arbitrary predicate on
$`\mathrm{Rand}`. The theorem holds for every choice of $`H` and $`\mathrm{Dom}` that satisfies
the requirements below, where $`\mathrm{Dom}` marks the generator states drawn from `P.coins` and
preserved by both generator views. Suppose the following hold.

Contracts on the caller's generator, opaque leaves, and extracted helpers:

1. Both `RngCore` views of the caller's generator (`P.cryptoRngInst` and `P.rngInst`) are total
   on $`\mathrm{Dom}` ({bpref "pqxdh_rng_total"}[], `RngTotal`).
2. The eight core contracts hold on the opaque curve25519, Kyber-1024, and string-allocation
   leaves ({bpref "pqxdh_core_contracts"}[], `CoreContracts`).
3. Under any generator total on a domain, curve25519 signing returns a 64-byte signature without
   panicking and preserves that domain ({bpref "pqxdh_sign_total"}[], `SignTotal`).
4. Every curve25519 signature returned by `calculate_signature` verifies without panicking under
   the derived public key ({bpref "pqxdh_sign_verify"}[], `SignVerify`).
5. Under any generator total on a domain, Core's extracted `curve.KeyPair.generate` returns a
   valid curve25519 key pair without panicking and preserves that domain
   ({bpref "pqxdh_generate_total"}[], `GenerateTotal`).
6. On 96-byte buffers, with inputs within the SHA-256 length bounds, `crypto.hkdf_sha256` with no
   salt returns the 96-byte RFC 5869 output from $`H` without panicking
   ({bpref "pqxdh_hkdf_contract"}[], `HkdfSha256Contract H`).

Requirements on the supplied distributions:

* Every Kyber key pair in the support of `P.pqKeygen` has the Kyber-1024 shape
  ({bpref "pqxdh_pq_keypair_shape"}[], `PQKeyPairShape`).
* Every generator state in the support of `P.coins` lies in $`\mathrm{Dom}`.

Requirements on the fixed caller inputs:

* Alice's and Bob's identity key pairs, Bob's signed prekey pair, and Bob's one-time prekey pair
  (if present) are valid curve25519 key pairs ({bpref "pqxdh_ec_keypair_valid"}[],
  `ECKeyPairValid`).
* Bob's signed prekey pair and his one-time prekey pair (if present) have clamped private keys
  ({bpref "pqxdh_ec_keypair_clamped"}[], `ECKeyPairClamped`).
* The message version in $`I` is not $`3`, the pre-Kyber version
  (`CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`).
* In both Alice-to-Bob and Bob-to-Alice order, the extracted same-account check
  (`IdentityKey.is_same_account`) on the identity public keys of $`I` (wrapped by
  `identityKeyOf`) and the addresses of $`I` terminates without panicking and returns a Boolean.

Correctness of the synthetic AEAD scheme and extracted Kyber operations:

* The synthetic AEAD scheme `P.aead` is perfectly correct ({bpref "aead_perfectly_correct"}[],
  `AEAD.PerfectlyCorrect`) under uniform sampling on 32-byte keys
  ({bpref "pqxdh_sampleable_key_bytes"}[]).
* The extracted Kyber KEM $`\Lambda_{\mathrm{ext}}(P)` after Alice's key generation is
  $`\delta`-correct under $`R_{\mathrm{rust}}`
  ({bpref "pqxdh_kyber_delta_correct_after_generate"}[], `KyberDeltaCorrectAfterGenerate`).

Then, for $`\mathsf{Exp}_{\mathrm{ext}}` on $`(P, I, \mathrm{ts}_S, \mathrm{ts}_K, m)`,
$$`1 - \delta \le \Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{ext}} = \mathrm{true}].`
:::
::::

In Lean, the plaintext and ciphertext spaces $`\mathcal{M}` and $`\mathcal{C}` are `Msg` and
`C`, the identifier types $`\mathrm{Id}_{\mathrm{EC}}` and $`\mathrm{Id}_{\mathrm{KEM}}` are
`IdC` and `IdK`, the parameter record $`P` has type `Params Rand Msg C IdC IdK`, and the fixed
caller inputs $`I` are `c : CallerInputs`. The timestamps $`\mathrm{ts}_S` and $`\mathrm{ts}_K`
are `tsS` and `tsK`, the KEM $`\Lambda_{\mathrm{ext}}(P)` is `kyberKemAfterGenerate P`, the
runtime $`R_{\mathrm{rust}}` is `rustRuntime`, and
$`\Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{ext}} = \mathrm{true}]` is
`rustRuntime.evalDist (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true}`. From
$`P`, this experiment uses only the generator instances, `P.coins`, `P.pqKeygen`, and `P.aead`,
and does not use `P.ecKeygen`, `P.idEC`, or `P.idKEM`.

The delivery run (`callerFirstMessageRun`) runs the honest caller run (`callerRun`) on Alice's
and Bob's synchronous steps (`aliceSteps` and `bobSteps`) over the extracted entry points
(`EntryPoints.extracted`). In that run, Bob builds his prekey records on timestamps
$`\mathrm{ts}_S` and $`\mathrm{ts}_K` with the extracted constructors and starts from a fresh
session record (`SessionRecord.new_fresh`). The delivery run then applies the synthetic AEAD
wrapper, so Alice encrypts $`m` and Bob decrypts the ciphertext with `P.aead`. Both sides take
the derived chain key as the AEAD key
(`(syntheticAeadRoles (JointKeys.ofHandshakeKeys _)).alice`), and the `bob` field of
`AeadRoleKeys` (the post-quantum ratchet key) is unused. Both `P.aead` and `syntheticAeadRoles`
form a synthetic wrapper outside the extracted code. Production has no such ciphertext and
encrypts Alice's first message later under keys that the Double Ratchet and SPQR derive.

The delivery experiment (`callerFirstMessageExp`) returns `true` only when both views are
returned, Bob decrypts $`m`, both joint key records (`JointKeys`) are equal, and both chain
indices equal $`0` (`0#u32`). Any signature error, failed or rejected caller step (which returns
`none`), or failed decryption returns `false`. Under the Rust runtime (`rustRuntime`), any Rust
panic or divergence contributes missing probability mass and adds nothing to the probability of
`true`, so the theorem gives a lower bound only.

The experiment covers first contact only: both identity-trust answers are fixed to `true`, Alice
holds no stored session (`none`), and Bob starts from a fresh session record
(`SessionRecord.new_fresh`). Each same-account check may return either Boolean. Because the
honest caller run (`callerRun`) draws a fresh Kyber key pair for Bob from `P.pqKeygen`, the
$`1 - \delta` bound averages over that draw and gives no per-key bound for a single fixed or
reused last-resort Kyber prekey. Because the `async` callers in `rust/protocol/src/session.rs`
are not extracted, the theorem also does not cover their call order, message delivery, store
persistence, prekey consumption, or the later replay check of a last-resort Kyber prekey.

Walking the constants reached from the statement of `pqxdh_correct_extracted` under the same
defining-module rule visits 188 in-scope constants in `Protocols.*` and `Libsignal.Proofs.*`
and stops at 135 unfiltered `Libsignal.*` boundary constants. Applying the same reporting
filter (excluding internal-detail names, projections, constructors, recursors, and internal
matcher and proof names) leaves 98 reported in-scope top-level declarations and 84 reported
top-level boundary declarations. Of the 98 reported in-scope top-level declarations, 91 appear
in this chapter, 4 appear in chapter 2 (`AEAD.Scheme`, `AEAD.PerfectlyCorrect`,
`KEMScheme.correctnessError`, and `KEMScheme.deltaCorrect`), and 3 belong to `JointKeys`:
the two equality declarations generated by `deriving DecidableEq` (`instDecidableEqJointKeys`
and `instDecidableEqJointKeys.decEq`) and the structure's case eliminator `JointKeys.casesOn`
used by that code, all covered by the `JointKeys` definition. The leaf table lists all 84
reported top-level boundary declarations and locates the private helper `BoxSlice.cloneElems`.

## First-message delivery and synthetic AEAD

::::definition "pqxdh_caller_first_message_exp" (lean := "Protocols.PQXDH.callerFirstMessageExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_first_message_run, pqxdh_caller_joint_key_exp, rust_runtime, pqxdh_caller_views")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerFirstMessageExp -docstrings -comments
For types `Rand`, `Msg` (with decidable equality), `C`, `IdC`, and `IdK`, parameters
$`P : \mathrm{Params}\ \mathrm{Rand}\ \mathrm{Msg}\ C\ \mathrm{IdC}\ \mathrm{IdK}`, entry
points $`E`, inputs $`c`, timestamps `tsS` and `tsK`, and plaintext $`m \in \mathrm{Msg}`,
`callerFirstMessageExp` runs `callerFirstMessageRun P E c tsS tsK m`. It returns `true`
if the output has the form `some (a, some (b, m'))` with $`m' = m`,
`JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys`, and
`(JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32` (so both chain indices equal `0#u32`).
On `none` and on `some (a, none)`, it returns `false`. A Rust fault returns no Boolean.
:::
::::

::::definition "pqxdh_caller_first_message_run" (lean := "Protocols.PQXDH.callerFirstMessageRun") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, pqxdh_caller_views, pqxdh_caller_joint_key_exp, pqxdh_synthetic_aead_roles, pqxdh_type_abbrevs, aead_scheme, rust_runtime, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerFirstMessageRun -docstrings -comments
For parameters $`P`, entry points $`E`, inputs $`c`, timestamps `tsS` and `tsK`, and plaintext
$`m`, `callerFirstMessageRun` runs `callerRun P E c tsS tsK`. If `callerRun` returns `none`,
the run returns `none`. If `callerRun` returns `some (a, b)`, Alice encrypts $`m` with
`P.aead.encrypt` (lifted into `RustOracleComp`) under
`(syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice` and the associated
data `(a.params.our_identity_key_pair.identity_key.public_key, a.params.their_identity_key.public_key, a.params.their_kyber_pre_key)`.
Bob decrypts the ciphertext with `P.aead.decrypt` under
`(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice` and the matching triple
`(b.params.their_identity_key.public_key, b.params.our_identity_key_pair.identity_key.public_key, b.params.our_kyber_pre_key_pair.public_key)`.
The run returns `some (a, some (b, m'))` when decryption returns `some m'`, and `some (a, none)`
when decryption returns `none`.
:::
::::

Bob decrypts under his own joint key record. When decryption returns `none`, the run returns
`some (a, none)` even if Alice's and Bob's joint key records differ.

::::definition "pqxdh_synthetic_aead_roles" (lean := "Protocols.PQXDH.syntheticAeadRoles, Protocols.PQXDH.AeadRoleKeys") (uses := "pqxdh_caller_joint_key_exp, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.syntheticAeadRoles -docstrings -comments
Given a joint key record $`j : \mathrm{JointKeys}`, `syntheticAeadRoles j` sets
`alice := j.chain` (the chain key) and `bob := j.pqr` (the post-quantum ratchet key).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AeadRoleKeys -docstrings -comments
`AeadRoleKeys` pairs the two 32-byte keys `alice` and `bob` of the synthetic AEAD wrapper.
:::
::::

`callerFirstMessageRun` uses only the `alice` field (`j.chain`) on both sides and leaves `bob`
(`j.pqr`) unused. Production uses neither key for a synthetic AEAD ciphertext, and on the
honest path the chain key at index `0` keys no message.

## Key agreement

Beside `pqxdh_correct_extracted` stands the key-agreement theorem for the same extracted caller
steps. It drops `AEAD.PerfectlyCorrect P.aead` and states that both callers return views with
probability 1 and agree on their joint key records at chain index `0#u32` with probability at
least $`1 - \delta`.

::::theorem "pqxdh_key_agreement_correct_extracted" (lean := "Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_returns_keys_exp, pqxdh_caller_joint_key_exp, pqxdh_honest_data_builders, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_ec_keypair_clamped, pqxdh_kyber_delta_correct_after_generate, rust_runtime, pqxdh_handwritten_external_models, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted (part := "signature") -docstrings -comments
Let `Rand`, `Msg`, `C`, `IdC`, and `IdK` be types, let
$`P : \mathrm{Params}\ \mathrm{Rand}\ \mathrm{Msg}\ C\ \mathrm{IdC}\ \mathrm{IdK}` be
parameters, let $`c` be caller inputs, let `tsS` and `tsK` be timestamps of Bob's signed and
Kyber prekey records, let $`H` be a MAC interface, let
$`\mathrm{Dom} : \mathrm{Rand} \to \mathrm{Prop}` be a predicate on generator states, and let
$`\delta \in [0, \infty]`. Suppose:

* Contracts: `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`, and
  `HkdfSha256Contract H` hold, and both `RngCore` views of `P.cryptoRngInst` and `P.rngInst`
  satisfy `RngTotal` on `Dom`.
* Experiment premises: every key pair in the support of `P.pqKeygen` satisfies
  `PQKeyPairShape`, and every state in the support of `P.coins` lies in `Dom`.
* Honest data: `ECKeyPairValid` holds for `c.ikA`, `c.ikB`, `c.spkB`, and the key pair in
  `c.opkB` if present; `ECKeyPairClamped` holds for `c.spkB` and the key pair in `c.opkB` if
  present; and `c.messageVersion ≠ 3` (the pre-Kyber version
  `CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`).
* Account checks: each of the two calls
  `IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB`
  and
  `IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA) c.addrA`
  returns `.ok` of some Boolean (where `identityKeyOf` wraps the public key of a curve25519
  pair).
* Kyber error: `KyberDeltaCorrectAfterGenerate P δ` holds.

Then, with $`E_{\mathrm{ext}} := \mathrm{EntryPoints.extracted}`,
$$`\mathrm{rustRuntime.evalDist}(\mathrm{callerReturnsKeysExp}(P, E_{\mathrm{ext}}, c, \mathrm{tsS}, \mathrm{tsK}))(\{\mathrm{true}\}) = 1`
and
$$`1 - \delta \le \mathrm{rustRuntime.evalDist}(\mathrm{callerJointKeyExp}(P, E_{\mathrm{ext}}, c, \mathrm{tsS}, \mathrm{tsK}))(\{\mathrm{true}\}).`
:::
::::

::::definition "pqxdh_caller_returns_keys_exp" (lean := "Protocols.PQXDH.callerReturnsKeysExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, rust_runtime, pqxdh_caller_views")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerReturnsKeysExp -docstrings -comments
For parameters $`P`, entry points $`E`, inputs $`c`, and timestamps `tsS` and `tsK`,
`callerReturnsKeysExp` runs `callerRun P E c tsS tsK` and outputs `out.isSome`.
:::
::::

::::definition "pqxdh_caller_joint_key_exp" (lean := "Protocols.PQXDH.callerJointKeyExp, Protocols.PQXDH.JointKeys.ofHandshakeKeys, Protocols.PQXDH.JointKeys, Protocols.PQXDH.rootKeyBytes, Protocols.PQXDH.chainKeyBytes, Protocols.PQXDH.pqrKeyBytes") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, pqxdh_type_abbrevs, rust_runtime, pqxdh_caller_views")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerJointKeyExp -docstrings -comments
For parameters $`P`, entry points $`E`, inputs $`c`, and timestamps `tsS` and `tsK`,
`callerJointKeyExp` runs `callerRun P E c tsS tsK` and outputs `true` if both views are
returned, Alice's and Bob's `JointKeys` records are equal, and Bob's chain index is `0#u32`.
Other returned outcomes give `false`. A fault returns no Boolean.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.JointKeys.ofHandshakeKeys -docstrings -comments
`JointKeys.ofHandshakeKeys` reads `hk.root_key.key`, `hk.chain_key.key`, `hk.chain_key.index`
and `hk.pqr_key` into `JointKeys`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.JointKeys -docstrings -comments
`JointKeys` stores the handshake's derived keys in derivation order: the 32-byte `root`,
`chain`, and `pqr` keys together with the 32-bit `chainIndex`, equipped with derived
`DecidableEq`. The three projections `rootKeyBytes`, `chainKeyBytes`, and `pqrKeyBytes`
extract the corresponding 32-byte fields from `HandshakeKeys`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.rootKeyBytes -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.chainKeyBytes -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqrKeyBytes -docstrings -comments
:::
::::

::::definition "pqxdh_entry_points_extracted" (lean := "Protocols.PQXDH.EntryPoints.extracted, Protocols.PQXDH.EntryPoints") (uses := "pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.EntryPoints.extracted -docstrings -comments
`EntryPoints.extracted` binds the two handshake entry points to the extracted Rust functions
`pqxdh.pqxdh_initiate` and `pqxdh.pqxdh_accept`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.EntryPoints -docstrings -comments
For a generator state type `Rand`, `EntryPoints Rand` packages the signatures of the two
handshake entry points: `initiate` takes generator instances, `InitiatorParameters`, and a
state in `Rand` and returns an `InitiatorAgreement` (or protocol error) with the updated
state in `Result`, while `accept` takes `RecipientParameters` and returns `HandshakeKeys`
(or protocol error) in `Result`.
:::
::::

## Run and caller steps

::::definition "pqxdh_caller_run_with" (lean := "Protocols.PQXDH.callerRun, Protocols.PQXDH.callerRunWith") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_signing_helpers, pqxdh_caller_steps, pqxdh_honest_data_builders, pqxdh_caller_views, pqxdh_prekey_record_insts, rust_runtime, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRun -docstrings -comments
`callerRun` is `callerRunWith` with the continuation that returns `some (a, b)`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRunWith -docstrings -comments
`callerRunWith` is a Lean orchestration of the extracted synchronous functions and supplied
store answers. It fixes the first-contact store inputs: both identity-trust answers are
`true`, Alice's stored session is `none`, and Bob starts from `SessionRecord.new_fresh`.
Bob signs both public prekey encodings under `c.ikB.private_key`, drawing the Kyber key pair
from `P.pqKeygen`, and publishes `honestBundle`. Alice draws a generator state from `P.coins`
and runs `aliceSteps` with her identity key pair `identityKeyPairOf c.ikA`. After Alice's
run, Bob builds his prekey records with the extracted constructors: the signed prekey record
on `tsS` via `GenericSignedPreKey.new.default` with `signedRecordInst`, the Kyber prekey
record on `tsK` via `GenericSignedPreKey.new.default` with `kyberRecordInst`, and (when
`c.opkB` is present) the one-time prekey record via `PreKeyRecord.new`. He then creates the
fresh session record with `SessionRecord.new_fresh` and runs `bobSteps` on `honestMessage`
with `honestBobStores` holding those records. Returned errors or `none` steps yield `none`,
and any fault (including a constructor fault) propagates. If every step succeeds,
`callerRunWith` runs `finish`.
:::
::::

::::definition "pqxdh_signing_helpers" (lean := "Protocols.PQXDH.encodeEC, Protocols.PQXDH.encodeKEM, Protocols.PQXDH.signBytes, Protocols.PQXDH.signedKyberPrekey") (uses := "pqxdh_code_params, pqxdh_type_abbrevs, rust_runtime, prob_comp")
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

::::definition "pqxdh_caller_steps" (lean := "Protocols.PQXDH.aliceSteps, Protocols.PQXDH.aliceStep, Protocols.PQXDH.bobSteps, Protocols.PQXDH.bobStep") (uses := "pqxdh_entry_points_extracted, pqxdh_caller_monad, pqxdh_caller_views, pqxdh_honest_data_builders, pqxdh_prekey_record_insts, pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.aliceSteps -docstrings -comments
`aliceSteps` runs `aliceStep`, discards the outer generator state, maps protocol errors to
`none`, and propagates Aeneas faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.aliceStep -docstrings -comments
`aliceStep` runs Alice's extracted `session_core` checks, key generation, account check,
parameter set-up, and `E.initiate` in `CallerM`, with the final generator state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.bobSteps -docstrings -comments
`bobSteps` runs `bobStep`, drops the session record, maps protocol errors and reused sessions
to `none`, and propagates Aeneas faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.bobStep -docstrings -comments
`bobStep` runs Bob's extracted `session_core` checks, reads the prekey records from `S`,
decodes each record with `GenericSignedPreKey.key_pair.default` (using `signedRecordInst` and
`kyberRecordInst`) and `PreKeyRecord.key_pair`, runs the account check and parameter set-up,
and calls `E.accept` in `CallerM`, returning the session record alongside the result.
:::
::::

::::definition "pqxdh_caller_monad" (lean := "Protocols.PQXDH.CallerM, Protocols.PQXDH.Answer, Protocols.PQXDH.answerExcept, Protocols.PQXDH.updateFromCall")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CallerM -docstrings -comments
`CallerM σ` is `ExceptT SignalProtocolError (StateT σ Result)`: an extracted computation
carrying mutable state `σ` that may stop early with a protocol error or fault in Aeneas's
`Result`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Answer -docstrings -comments
`Answer α` abbreviates `core.result.Result α SignalProtocolError`, the value-or-protocol-error
type returned by extracted calls.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.answerExcept -docstrings -comments
`answerExcept` converts a `core.result.Result α ε` into Lean's `Except ε α`.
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
`honestBobStores` returns Bob's identity key pair and the supplied prekey records `spr`, `kpr`,
and `opr` on matching bundle IDs when present, or the matching invalid-ID error.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.BobStores -docstrings -comments
`BobStores` supplies Bob's identity key pair and, for each identifier, the stored
`SignedPreKeyRecord`, `KyberPreKeyRecord`, or `PreKeyRecord` (or a protocol error).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.identityKeyOf -docstrings -comments
`identityKeyOf` wraps the public key of an `ECKeyPair` as an `IdKey`, and `identityKeyPairOf`
wraps the full pair as an `IdKeyPair`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.identityKeyPairOf -docstrings -comments
:::
::::

::::definition "pqxdh_prekey_record_insts" (lean := "libsignal_protocol.state.signedRecordInst, libsignal_protocol.state.kyberRecordInst")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.state.signedRecordInst -docstrings -comments
`signedRecordInst` abbreviates the extracted `GenericSignedPreKey` instance for
`SignedPreKeyRecord`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.state.kyberRecordInst -docstrings -comments
`kyberRecordInst` abbreviates the extracted `GenericSignedPreKey` instance for
`KyberPreKeyRecord`.
:::
::::

`callerRunWith` passes `signedRecordInst` and `kyberRecordInst` to `GenericSignedPreKey.new.default`
to construct Bob's signed and Kyber prekey records, and `bobStep` passes them to
`GenericSignedPreKey.key_pair.default` to decode those records. Each extracted dictionary
carries every default method of the trait, so passing these instances adds two unused leaves
to the axiom closures (`Shared0T.Insts.CoreConvertAsRef.as_ref` and
`state.signed_prekey.GenericSignedPreKey.deserialize.external`), even though no step calls them.

::::definition "pqxdh_caller_views" (lean := "Protocols.PQXDH.AliceView, Protocols.PQXDH.BobView") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AliceView -docstrings -comments
For a generator state type `Rand`, `AliceView Rand` collects the data returned by a
successful `aliceStep`: Alice's generated base key pair `ekA : ECKeyPair`, the generator
state `r₁ : Rand` passed into `initiate`, the constructed `InitiatorParameters` record
`params`, the returned `InitiatorAgreement` (`agreement`), and the final generator state
`r' : Rand`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.BobView -docstrings -comments
`BobView` collects the data returned by a successful `bobStep`: the constructed
`RecipientParameters` record `params` and the returned `HandshakeKeys` (`keys`).
:::
::::

## Hypotheses

::::definition "pqxdh_core_contracts" (lean := "Protocols.PQXDH.CoreContracts") (uses := "pqxdh_curve_contracts, pqxdh_kyber_and_std_contracts")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CoreContracts -docstrings -comments
`CoreContracts` bundles eight total contracts on the opaque leaves of the handshake entry points
({bpref "pqxdh_curve_contracts"}[], {bpref "pqxdh_kyber_and_std_contracts"}[]). Each contract
requires the leaf to terminate without panicking:

* Curve25519 agreement (`calculate_agreement`) on key pairs with derived public halves returns
  the same 32 bytes in both directions without error (`AgreementDerived`).
* Curve25519 agreement on every private and public key returns either 32 bytes or
  `InvalidKeyAgreement` (`AgreementTotal`).
* The torsion check (`is_torsion_free`) returns a Boolean on every curve25519 public key
  (`TorsionFreeTotal`).
* Every curve25519 public key derived by `curve.PrivateKey.public_key` passes the canonicality
  check `is_canonical` (`DerivedCanonical`).
* Kyber-1024 encapsulation rejects any public key whose length is not 1568 bytes (`Err ()`)
  without changing the generator state (`KyberEncapsBadLength`).
* Under any `CryptoRng` generator whose `RngCore` view is total on a domain
  ({bpref "pqxdh_rng_total"}[]), Kyber-1024 encapsulation on a 1568-byte public key from a state
  in that domain returns 32 secret bytes and 1568 ciphertext bytes without error, together with a
  state in that domain (`KyberEncapsBackend`).
* Kyber-1024 decapsulation returns `BadKeyLength` if the secret key does not have 3168 bytes,
  returns `BadCiphertext` if the secret key has 3168 bytes and the ciphertext does not have
  1568 bytes, and otherwise returns 32 secret bytes without error (`KyberDecaps`).
* String allocation (`to_owned`) succeeds on every string slice (`ToOwnedTotal`).
:::
::::

::::definition "pqxdh_curve_contracts" (lean := "Protocols.PQXDH.AgreementDerived, Protocols.PQXDH.AgreementTotal, Protocols.PQXDH.TorsionFreeTotal, Protocols.PQXDH.DerivedCanonical") (uses := "pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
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

::::definition "pqxdh_kyber_and_std_contracts" (lean := "Protocols.PQXDH.KyberEncapsBadLength, Protocols.PQXDH.KyberEncapsBackend, Protocols.PQXDH.KyberDecaps, Protocols.PQXDH.ToOwnedTotal") (uses := "pqxdh_rng_total, pqxdh_handwritten_external_models")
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

::::definition "pqxdh_sign_total" (lean := "Protocols.PQXDH.SignTotal") (uses := "pqxdh_rng_total, pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.SignTotal -docstrings -comments
The contract `SignTotal` holds if, for every generator state type $`\mathrm{Rand}` with
`CryptoRng` and `Rng` instances whose two `RngCore` views are total on a domain $`\mathrm{Dom}`
({bpref "pqxdh_rng_total"}[]), signing any message slice with any curve25519 private key
(`curve.PrivateKey.calculate_signature`) from a state in $`\mathrm{Dom}` terminates without
panicking and returns a 64-byte signature without error together with a state in $`\mathrm{Dom}`.
:::
::::

::::definition "pqxdh_sign_verify" (lean := "Protocols.PQXDH.SignVerify") (uses := "pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.SignVerify -docstrings -comments
The contract `SignVerify` expresses signature completeness for the identity key. It holds if,
for every generator state type and generator instances, every signature returned without error by
`curve.PrivateKey.calculate_signature` on a message slice with a curve25519 private key verifies
without panicking (`verify_signature` returns `true` on that message slice) under the public key
derived from that private key by `curve.PrivateKey.public_key`.
:::
::::

::::definition "pqxdh_generate_total" (lean := "Protocols.PQXDH.GenerateTotal") (uses := "pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.GenerateTotal -docstrings -comments
The contract `GenerateTotal` holds if, for every generator state type $`\mathrm{Rand}` with `Rng`
and `CryptoRng` instances whose two `RngCore` views are total on a domain $`\mathrm{Dom}`
({bpref "pqxdh_rng_total"}[]), Core's extracted key generator (`curve.KeyPair.generate`) from
any state in $`\mathrm{Dom}` terminates without panicking and returns a valid curve25519 key pair
({bpref "pqxdh_ec_keypair_valid"}[], `ECKeyPairValid`) together with a state in $`\mathrm{Dom}`.
:::
::::

In `Protocols/PQXDH/KeyGen.lean`, `generateTotal_of_contracts` proves `GenerateTotal` from
`ClampIntegerContract` and `X25519SecretContract`, although the code theorems still take
`GenerateTotal` as a hypothesis.

::::definition "pqxdh_hkdf_contract" (lean := "libsignal_protocol.crypto.HmacSha256, libsignal_protocol.crypto.HkdfSha256Contract, libsignal_protocol.crypto.HkdfSha256Domain, libsignal_protocol.crypto.hkdfSha256Okm96, libsignal_protocol.crypto.hkdfExtract, libsignal_protocol.crypto.hkdfExpand96, libsignal_protocol.crypto.hkdfExpandBlock, libsignal_protocol.crypto.hkdfDefaultSalt, libsignal_protocol.crypto.hashLen")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HmacSha256 -docstrings -comments
A MAC interface $`H` (`HmacSha256`) pairs a map `mac` from pairs of byte strings to byte strings
with a proof that every tag has 32 bytes. Lean does not identify `mac` with HMAC-SHA256.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256Contract -docstrings -comments
Let $`H` be a MAC interface (`HmacSha256`). The contract `HkdfSha256Contract H` holds if, on
every 96-byte output buffer `out` and every input keying material `ikm` and `info` within the
SHA-256 length bounds (`HkdfSha256Domain` with no salt: `ikm` length plus 64 and `info` length
plus 97 are below $`2^{61}`), `crypto.hkdf_sha256` with no salt terminates without
panicking, returns `Ok ()`, and returns a 96-byte buffer filled with the three-block output of
RFC 5869 computed from $`H` (`hkdfSha256Okm96 H none ikm.val info.val`).
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256Domain -docstrings -comments
`HkdfSha256Domain` requires every SHA-256 input to have fewer than $`2^{61}` bytes: any supplied
salt has length below $`2^{61}`, `ikm` length plus 64 is below $`2^{61}`, and `info` length plus
97 is below $`2^{61}`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfSha256Okm96 -docstrings -comments
`hkdfSha256Okm96` runs HKDF-Extract (`hkdfExtract`) and then 96-byte HKDF-Expand (`hkdfExpand96`)
under $`H`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExtract -docstrings -comments
`hkdfExtract` runs `H.mac` with the supplied salt (or `hkdfDefaultSalt` when no salt is given) as
key and `ikm` as message.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExpand96 -docstrings -comments
`hkdfExpand96` chains three `hkdfExpandBlock` calls with single-byte counters 1, 2, and 3, and
takes the first 96 bytes.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExpandBlock -docstrings -comments
`hkdfExpandBlock` computes one HKDF-Expand block `H.mac prk (prev ++ info ++ [i])`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfDefaultSalt -docstrings -comments
`hashLen` is 32 (the SHA-256 digest length in bytes), and `hkdfDefaultSalt` is the salt of 32
zero bytes used when no salt is supplied.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hashLen -docstrings -comments
:::
::::

In `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`, `hkdfSha256Contract_of_rfc` proves
`HkdfSha256Contract H` from `HkdfSha256RfcContract H` ("Session set-up").

::::definition "pqxdh_rng_total" (lean := "Protocols.PQXDH.RngTotal") (uses := "pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.RngTotal -docstrings -comments
Let $`\mathrm{Rand}` be a set of generator states, let `core` be an `RngCore` instance on
$`\mathrm{Rand}`, and let $`\mathrm{Dom}` be a predicate on $`\mathrm{Rand}`. The instance `core`
is _total on $`\mathrm{Dom}`_ (`RngTotal`) if, from every state in $`\mathrm{Dom}`, `next_u32`,
`next_u64`, and `fill_bytes` terminate without panicking and return a state in $`\mathrm{Dom}`,
and `fill_bytes` keeps the length of every input buffer.
:::
::::

::::definition "pqxdh_pq_keypair_shape" (lean := "Protocols.PQXDH.PQKeyPairShape") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.PQKeyPairShape -docstrings -comments
Let `kp` be an extracted Kyber key pair (`PQKeyPair`). The pair `kp` has the _Kyber-1024 shape_
(`PQKeyPairShape`) if both halves carry key type `Kyber1024`, the public key has 1568 bytes, and
the secret key has 3168 bytes.
:::
::::

::::definition "pqxdh_ec_keypair_valid" (lean := "Protocols.PQXDH.ECKeyPairValid") (uses := "pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ECKeyPairValid -docstrings -comments
Let `kp` be an extracted curve25519 key pair (`ECKeyPair`). The pair `kp` is _valid_
(`ECKeyPairValid`) if `curve.PrivateKey.public_key` terminates without panicking on its private
half and derives its public half without error.
:::
::::

Decoding a curve25519 private key from a prekey record clamps its bytes with `clamp_integer`.
The code theorems therefore require Bob's signed and one-time prekey pairs to hold private
bytes that `clamp_integer` leaves unchanged.

::::definition "pqxdh_ec_keypair_clamped" (lean := "libsignal_protocol.state.ECKeyPairClamped") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.state.ECKeyPairClamped -docstrings -comments
Let `kp` be an extracted curve25519 key pair (`ECKeyPair`). The pair `kp` has a _clamped private
key_ (`ECKeyPairClamped`) if its private half holds a 32-byte curve25519 scalar (`DjbPrivateKey`)
that `curve25519_dalek.scalar.clamp_integer` returns unchanged without panicking.
:::
::::

Under `ECKeyPairClamped`, decoding a signed or one-time prekey record built by the
corresponding extracted constructor (`GenericSignedPreKey.new.default` or `PreKeyRecord.new`)
from that clamped pair returns the original key pair. A stored record whose private bytes are
not clamped (which libsignal accepts and clamps on decode) lies outside the statements of this
chapter.

::::definition "pqxdh_kyber_delta_correct_after_generate" (lean := "Protocols.PQXDH.KyberDeltaCorrectAfterGenerate") (uses := "pqxdh_code_params, pqxdh_kyber_kem, kem_delta_correct, kem_correctness_error, rust_runtime, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberDeltaCorrectAfterGenerate -docstrings -comments
Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]) and let $`\delta \in [0, \infty]`
be an error bound. The extracted Kyber operations after Alice's key generation are
_$`\delta`-correct_ (`KyberDeltaCorrectAfterGenerate`) if the KEM $`\Lambda_{\mathrm{ext}}(P)`
({bpref "pqxdh_kyber_kem"}[]) is $`\delta`-correct under the Rust runtime $`R_{\mathrm{rust}}`
({bpref "kem_delta_correct"}[], chapter 2). Equivalently, averaged over `P.pqKeygen` and
`P.coins`, one minus the probability that decapsulation recovers the secret encapsulated on the
generator state returned by `curve.KeyPair.generate` is at most $`\delta`. Protocol errors and
faults of `curve.KeyPair.generate`, encapsulation, or decapsulation all count as failures.
:::
::::

No proof yet relates a published failure bound of Kyber-1024 to
`KyberDeltaCorrectAfterGenerate`.

::::definition "pqxdh_kyber_kem" (lean := "Protocols.PQXDH.kyberKemAfterGenerate, Protocols.PQXDH.kyberKem, Protocols.PQXDH.kyberEncapsOn, Protocols.PQXDH.KemSecret, Protocols.PQXDH.KemCiphertext, Protocols.PQXDH.instDecidableEqKemSecret") (uses := "pqxdh_code_params, pqxdh_type_abbrevs, kem_scheme, rust_runtime, pqxdh_handwritten_external_models, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.kyberKemAfterGenerate -docstrings -comments
Given external parameters $`P` ({bpref "pqxdh_code_params"}[]), the KEM
$`\Lambda_{\mathrm{ext}}(P)` (`kyberKemAfterGenerate P`) adapts `kyberKem P` to Alice's caller
order. Its key generation and decapsulation are those of `kyberKem P`. Its encapsulation draws a
generator state from `P.coins`, runs Core's extracted `curve.KeyPair.generate` on that state,
drops the generated curve25519 key pair, and runs `kyberEncapsOn` on the returned generator
state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.kyberKem -docstrings -comments
Given external parameters $`P`, `kyberKem P` packages the extracted Kyber-1024 operations as a
KEM over `RustOracleComp` ({bpref "kem_scheme"}[], chapter 2). Its key generation draws a Kyber
key pair from `P.pqKeygen`. Its encapsulation draws a generator state from `P.coins` and runs
`kyberEncapsOn`. Its decapsulation runs extracted `decapsulate` on a ciphertext value and returns
`none` when the ciphertext is a protocol error.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.kyberEncapsOn -docstrings -comments
Given external parameters $`P`, a Kyber public key, and a generator state, `kyberEncapsOn` lifts
extracted `encapsulate` into `RustOracleComp`. It returns the ciphertext and the shared secret as
value answers on success, and returns the protocol error as both the ciphertext and the shared
secret on an encapsulation error.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KemSecret -docstrings -comments
`KemSecret` and `KemCiphertext` both abbreviate
`core.result.Result (Slice U8) SignalProtocolError`. They represent either the shared-secret
bytes or serialized ciphertext returned by the extracted Kyber calls, or a protocol error.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KemCiphertext -docstrings -comments
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.instDecidableEqKemSecret -docstrings -comments
`instDecidableEqKemSecret` supplies classical decidable equality on `KemSecret` for the KEM
correctness experiment.
:::
::::

## Runtime

::::definition "rust_runtime" (lean := "Protocols.Realization.RustOracleComp, Protocols.Realization.rustRuntime, Protocols.Realization.Fault, Protocols.Realization.instMeasurableSpaceFault, Protocols.Realization.liftResult, Protocols.Realization.RustOracleComp.div") (uses := "prob_comp, prob_comp_runtime, eval_dist, oracle_spec, oracle_comp")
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
`Fault` has two constructors: `panic e` for an Aeneas error `e`, and `divergence` for
non-termination.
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
`RustOracleComp.div` is the diverging computation `throw Fault.divergence`.
:::
::::

## Parameters, inputs and type abbreviations

::::definition "pqxdh_code_params" (lean := "Protocols.PQXDH.Params") (uses := "pqxdh_type_abbrevs, prob_comp, aead_scheme, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Params -docstrings -comments
Let $`\mathrm{Rand}` be a set of generator states, let $`\mathcal{M}` and $`\mathcal{C}` be
plaintext and ciphertext spaces for the synthetic AEAD wrapper, and let
$`\mathrm{Id}_{\mathrm{EC}}` and $`\mathrm{Id}_{\mathrm{KEM}}` be sets of curve25519 and Kyber
prekey identifiers. A record $`P` of _external parameters_ (`Params`) supplies the data that the
realization takes from outside the extracted code:

* the caller's generator instances (`rngInst` as `rand::Rng` and `cryptoRngInst` as
  `rand_core::CryptoRng`);
* the distribution `coins` of initial generator states;
* ideal key-pair generators for curve25519 and Kyber (`ecKeygen`, `pqKeygen`);
* a synthetic AEAD scheme `aead` (not extracted code) over probabilistic computations with
  32-byte keys (`Key`), plaintexts $`\mathcal{M}`, associated data of two curve25519 public keys
  and a Kyber public key (`ECPub × ECPub × PQPub`), and ciphertexts $`\mathcal{C}`;
* prekey identifier maps (`idEC` into $`\mathrm{Id}_{\mathrm{EC}}` and `idKEM` into
  $`\mathrm{Id}_{\mathrm{KEM}}`).
:::
::::

Because `AEAD.PerfectlyCorrect P.aead` requires uniform sampling on the 32-byte key type `Key`
(`Aeneas.Std.Array Aeneas.Std.U8 32#usize`), `pqxdh_correct_extracted` reaches the following
sampling instances.

::::definition "pqxdh_sampleable_key_bytes" (lean := "Protocols.PQXDH.instSampleableTypeArray_protocols, Protocols.PQXDH.arrayEquivVector, Protocols.PQXDH.instSampleableTypeU8_protocols")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.instSampleableTypeArray_protocols -docstrings -comments
`instSampleableTypeArray_protocols` lifts uniform sampling along `arrayEquivVector` to
`Aeneas.Std.Array α n` for any sampleable element type `α`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.arrayEquivVector -docstrings -comments
`arrayEquivVector` gives the bijection between `List.Vector α n.val` and
`Aeneas.Std.Array α n`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.instSampleableTypeU8_protocols -docstrings -comments
`instSampleableTypeU8_protocols` equips `Aeneas.Std.U8` with uniform sampling through its
bijection with `BitVec 8`.
:::
::::

The statements and experiments of this chapter use `rngInst`, `cryptoRngInst`, `coins`,
`pqKeygen`, and (in `pqxdh_correct_extracted` and `callerFirstMessageRun`) `aead`. They do not
mention `ecKeygen`, `idEC`, or `idKEM`.

::::definition "pqxdh_caller_inputs" (lean := "Protocols.PQXDH.CallerInputs") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CallerInputs -docstrings -comments
A record $`I` of _fixed caller inputs_ (`CallerInputs`) fixes the non-random data of one honest
run of the callers:

* curve25519 key pairs for Alice's and Bob's identities (`ikA`, `ikB`);
* Bob's signed prekey pair (`spkB`) and optional one-time prekey pair (`opkB`);
* Alice's and Bob's protocol addresses (`addrA`, `addrB`);
* Alice's and Bob's registration identifiers (`registrationIdA`, `registrationIdB`) and Bob's
  device identifier (`deviceIdB`);
* Bob's three prekey identifiers: signed (`signedPreKeyId`), Kyber (`kyberPreKeyId`), and
  one-time (`preKeyId`);
* Alice's message version (`messageVersion`), plus the embedded `SignalMessage` (`signalMessage`)
  and serialized bytes (`serialized`) that the caller steps do not read.
:::
::::

::::definition "pqxdh_type_abbrevs" (lean := "Protocols.PQXDH.Bytes, Protocols.PQXDH.Key, Protocols.PQXDH.ECPub, Protocols.PQXDH.ECPriv, Protocols.PQXDH.ECKeyPair, Protocols.PQXDH.IdKey, Protocols.PQXDH.IdKeyPair, Protocols.PQXDH.PQPub, Protocols.PQXDH.PQPriv, Protocols.PQXDH.PQKeyPair, Protocols.PQXDH.HandshakeKeys, Protocols.PQXDH.InitiatorAgreement")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Bytes -docstrings -comments
These abbreviations name the extracted byte and key types used throughout this chapter.
`Bytes n` denotes the fixed-length Aeneas array `Aeneas.Std.Array Aeneas.Std.U8 n`, and
`Key` denotes `Bytes 32#usize` (a 32-byte derived key). For curve25519, `ECPub`, `ECPriv`,
and `ECKeyPair` denote `libsignal_core.curve.PublicKey`, `PrivateKey`, and `KeyPair`, while
`IdKey` and `IdKeyPair` denote `identity_key.IdentityKey` and `IdentityKeyPair`. For Kyber,
`PQPub`, `PQPriv`, and `PQKeyPair` denote `kem.Key kem.Public`, `kem.Key kem.Secret`, and
`kem.KeyPair`. Finally, `HandshakeKeys` denotes `pqxdh.HandshakeKeys` (the derived root,
chain, and post-quantum ratchet keys) and `InitiatorAgreement` denotes
`pqxdh.InitiatorAgreement` (Alice's handshake keys paired with the serialized KEM ciphertext).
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
These three structures model the Rust random-number-generator traits hand-written for
extraction: `rand_core_1.RngCore Self` supplies state-passing operations `next_u32`,
`next_u64`, and `fill_bytes` in `Result`, while `rand_core_1.CryptoRng` and `rand.rng.Rng`
each wrap an `RngCore` parent instance.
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
`BoxSlice.Insts.CoreCloneClone.clone` is a hand-written model of Rust's `Clone`
implementation for `Box<[T]>`: it clones slice elements in order from first to last via the
private helper `BoxSlice.cloneElems` (stopping at the first failure) and rebuilds the slice
of equal length.
:::
::::

## Leaves

The table below lists all 84 reported top-level boundary declarations from `Libsignal.*`
modules at which Lean's statement walk stops for `pqxdh_correct_extracted`. The walk starts at
the theorem's type, unfolds definition values and inductive constructors for constants whose
defining module lies under `Protocols.*` or `Libsignal.Proofs.*`, and stops at the first
constant whose defining module lies outside those two module trees without entering any
`Libsignal.Translated.*` body. (Because the test uses the defining module, a declaration such
as `curve.PrivateKey.calculate_signature` is included as a boundary declaration from
`Libsignal.Translated.Core.FunsExternal`.) Before reporting, the filter excludes
internal-detail names, projections, constructors, recursors, and internal matcher and proof
names, reducing 135 unfiltered `Libsignal.*` boundary constants for `pqxdh_correct_extracted`
to 84 reported top-level boundary declarations. The statement
`pqxdh_keyAgreement_correct_extracted` stops at 127 unfiltered boundary constants and yields
the exact same 84 reported top-level boundary declarations.

:::table +header
*
  * File
  * Declarations
  * Group and kind
*
  * `rust/Libsignal/Translated/Core/Funs.lean`
  * `libsignal_core.curve.PublicKey.is_canonical`, `libsignal_core.curve.PublicKey.serialize`, `libsignal_core.curve.PublicKey.verify_signature`
  * Generated definition (3)
*
  * `rust/Libsignal/Translated/Core/Types.lean`
  * `libsignal_core.address.DeviceId`, `libsignal_core.address.ProtocolAddress`, `libsignal_core.curve.CurveError`, `libsignal_core.curve.KeyPair`, `libsignal_core.curve.PrivateKey`, `libsignal_core.curve.PrivateKeyData`, `libsignal_core.curve.PublicKey`
  * Generated type (7)
*
  * `rust/Libsignal/Translated/Protocol/Funs.lean`
  * `libsignal_protocol.identity_key.IdentityKey.is_same_account`, `libsignal_protocol.identity_key.IdentityKeyPair.impl.identity_key`, `libsignal_protocol.kem.Key.Insts.CoreCloneClone.clone`, `libsignal_protocol.kem.Key.serialize`, `libsignal_protocol.kem.KeyPublic.encapsulate`, `libsignal_protocol.kem.KeySecret.decapsulate`, `libsignal_protocol.kem.Public.Insts.Libsignal_protocolKemKeyKind`, `libsignal_protocol.pqxdh.InitiatorParameters.new`, `libsignal_protocol.pqxdh.InitiatorParameters.set_their_one_time_pre_key`, `libsignal_protocol.pqxdh.RecipientParameters.new`, `libsignal_protocol.pqxdh.pqxdh_accept`, `libsignal_protocol.pqxdh.pqxdh_initiate`, `libsignal_protocol.protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`, `libsignal_protocol.protocol.PreKeySignalMessage.impl.base_key`, `libsignal_protocol.protocol.PreKeySignalMessage.impl.identity_key`, `libsignal_protocol.session_core.choose_initiator_keys`, `libsignal_protocol.session_core.reject_pre_kyber_version`, `libsignal_protocol.session_core.require_trusted_identity`, `libsignal_protocol.session_core.required_kyber_ciphertext`, `libsignal_protocol.session_core.required_kyber_pre_key_id`, `libsignal_protocol.session_core.reuse_matching_session`, `libsignal_protocol.session_core.verify_bundle_signatures`, `libsignal_protocol.state.bundle.PreKeyBundle.impl.identity_key`, `libsignal_protocol.state.bundle.PreKeyBundle.impl.pre_key_public`, `libsignal_protocol.state.kyber_prekey.KyberPreKeyRecord.Insts.Libsignal_protocolStateSigned_prekeyGenericSignedPreKeyKeyPairKyberPreKeyIdKeyPublicKeySecret`, `libsignal_protocol.state.prekey.PreKeyRecord.key_pair`, `libsignal_protocol.state.prekey.PreKeyRecord.new`, `libsignal_protocol.state.session.SessionRecord.new_fresh`, `libsignal_protocol.state.signed_prekey.GenericSignedPreKey.key_pair.default`, `libsignal_protocol.state.signed_prekey.GenericSignedPreKey.new.default`, `libsignal_protocol.state.signed_prekey.SignedPreKeyRecord.Insts.Libsignal_protocolStateSigned_prekeyGenericSignedPreKeyKeyPairSignedPreKeyIdPublicKeyPrivateKey`
  * Generated definition (31)
*
  * `rust/Libsignal/Translated/Protocol/Types.lean`
  * `libsignal_protocol.error.SignalProtocolError`, `libsignal_protocol.identity_key.IdentityKey`, `libsignal_protocol.identity_key.IdentityKeyPair`, `libsignal_protocol.kem.DecapsulateError`, `libsignal_protocol.kem.Key`, `libsignal_protocol.kem.KeyMaterial`, `libsignal_protocol.kem.KeyPair`, `libsignal_protocol.kem.KeyType`, `libsignal_protocol.kem.Public`, `libsignal_protocol.kem.Secret`, `libsignal_protocol.pqxdh.HandshakeKeys`, `libsignal_protocol.pqxdh.InitiatorAgreement`, `libsignal_protocol.pqxdh.InitiatorParameters`, `libsignal_protocol.pqxdh.RecipientParameters`, `libsignal_protocol.protocol.KyberPayload`, `libsignal_protocol.protocol.PreKeySignalMessage`, `libsignal_protocol.protocol.SignalMessage`, `libsignal_protocol.state.bundle.PreKeyBundle`, `libsignal_protocol.state.kyber_prekey.KyberPreKeyRecord`, `libsignal_protocol.state.prekey.PreKeyRecord`, `libsignal_protocol.state.session.SessionRecord`, `libsignal_protocol.state.signed_prekey.GenericSignedPreKey`, `libsignal_protocol.state.signed_prekey.SignedPreKeyRecord`, `libsignal_protocol.timestamp.Timestamp`
  * Generated type (24)
*
  * `rust/Libsignal/Translated/Protocol/Types.lean`
  * `libsignal_protocol.hkdf.errors.InvalidLength`, `libsignal_protocol.kem.BadKEMKeyLength`, `libsignal_protocol.state.kyber_prekey.KyberPreKeyId`, `libsignal_protocol.state.prekey.PreKeyId`, `libsignal_protocol.state.signed_prekey.SignedPreKeyId`
  * Generated alias (5)
*
  * `rust/Libsignal/Translated/Core/FunsExternal.lean`
  * `curve.PrivateKey.calculate_agreement`, `curve.PrivateKey.calculate_signature`, `curve.PublicKey.is_torsion_free`
  * Libsignal's own Rust (`libsignal-core`): bodyless axiom (3)
*
  * `rust/Libsignal/Translated/Core/FunsExternal.lean`
  * `curve25519_dalek.scalar.clamp_integer`
  * Outside crate (`curve25519-dalek`): bodyless axiom (1)
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `crypto.hkdf_sha256`, `kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate`, `kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate`
  * Libsignal's own Rust (`libsignal-protocol`): bodyless axiom (3)
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `Str.Insts.AllocBorrowToOwnedString.to_owned`
  * Rust standard library (`alloc`): bodyless axiom (1)
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean`
  * `BoxSlice.Insts.CoreCloneClone.clone`
  * Hand-written definition, shown above (1)
*
  * `rust/Libsignal/Translated/Core/CurveProvider.lean`
  * `curve.KeyPair.generate`, `curve.PrivateKey.public_key`
  * Hand-written alias, shown above (2)
*
  * `rust/Libsignal/Translated/Shared/RandCore.lean`
  * `rand_core_1.CryptoRng`, `rand_core_1.RngCore`
  * Hand-written trait, shown above (2)
*
  * `rust/Libsignal/Translated/Shared/Rand.lean`
  * `rand.rng.Rng`
  * Hand-written trait, shown above (1)
*
  * `rust/Libsignal/Translated/Protocol/FunsExternal.lean` (lines 400 to 406)
  * `BoxSlice.cloneElems`
  * Private hand-written helper called by `BoxSlice.Insts.CoreCloneClone.clone` (not a boundary leaf, not shown as a separate definition)
:::

Under the same defining-module rule and reporting filter, `sessionSetup_returnsSessions` stops
at 128 unfiltered `Libsignal.*` boundary constants, yielding 89 reported top-level boundary
declarations: it omits `libsignal_protocol.kem.KeyPublic.encapsulate` and
`libsignal_protocol.kem.KeySecret.decapsulate`, and adds the two generated start functions
`session_core.start_initiator_session` and `session_core.start_responder_session`, the four
generated types `spqr.Error`, `spqr.Params`, `spqr.proto.pq_ratchet.Version`, and
`state.session.SessionState`, and the bodyless axiom `spqr.initial_state`.

`IdentityKey.is_same_account` returns `false` on distinct keys and otherwise compares service
IDs if both addresses parse.

The theorems `pqxdh_correct_extracted`, `pqxdh_keyAgreement_correct_extracted`, and
`sessionSetup_returnsSessions` all stand on the generated code and hand-written declarations
above, and their contracts are assumed without proof. Their axiom lists contain 45 Rust items
without a Lean body for `pqxdh_correct_extracted` and `pqxdh_keyAgreement_correct_extracted`,
and 50 Rust items without a Lean body for `sessionSetup_returnsSessions` (see "What theorems
rest on").

# From model to code

To transfer probabilities from the abstract model to extracted Rust computations that may fault,
we relate a `RustOracleComp` to a `ProbComp` by the following fault-refinement predicate.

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

In `Protocols/PQXDH/Correctness.lean`, `pqxdh_correct_extracted` transfers `pqxdh_correct`
through `refines_event` using the private lemmas `callerFirstMessageRun_refines`,
`callerFirstMessageRun_noFault`, and `callerFirstMessageRun_delivered_iff`. For the model
hypotheses, `code_requirements` supplies the eight primitive laws on `codeOps P` (of which
`pqxdh_correct` uses the seven other than `DecapsReturns`), `inputsRep_honest` supplies honest
inputs, and `code_same_delta` transfers the Kyber bound. Similarly,
`pqxdh_keyAgreement_correct_extracted` transfers `honest_returnsKeys` and `honest_joint` (the
two parts of `pqxdh_keyAgreement_correct`) using `callerRun_refines` and `callerRun_noFault`
together with `code_requirements`, `inputsRep_honest`, and `code_same_delta`.

# Session set-up

Without faults or errors, `start_initiator_session` and `start_responder_session` run their
handshakes and call `spqr::initial_state` during Double Ratchet initialisation.

::::definition "pqxdh_session_setup_exp" (lean := "Protocols.PQXDH.sessionSetupExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_caller_run_with, rust_runtime, pqxdh_caller_views, pqxdh_entry_points_extracted, pqxdh_honest_data_builders, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetupExp -docstrings -comments
For parameters $`P`, entry points $`E`, inputs $`c`, and timestamps `tsS` and `tsK`,
`sessionSetupExp` runs `callerRunWith P E c tsS tsK`. The continuation discards Bob's view,
calls `session_core.start_initiator_session` from `a.r₁`, and calls
`session_core.start_responder_session` only if Alice's start returns `Ok`. The responder's
start runs on Bob's input key pairs `c.spkB`, `c.opkB`, and `pq`, which agree with the pairs
decoded from Bob's prekey records when `c.spkB` and `c.opkB` are clamped and `pq` has the
Kyber1024 shape. Inside each start, a handshake error skips initialisation. The experiment
outputs `true` if both return `Ok`, and `false` if `callerRunWith` returns `none` or either
start returns an error. A fault returns no Boolean.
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

::::definition "pqxdh_hkdf_rfc_contract" (lean := "libsignal_protocol.crypto.HkdfSha256RfcContract") (uses := "pqxdh_hkdf_contract, pqxdh_hkdf_rfc_okm")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256RfcContract -docstrings -comments
Given a MAC interface $`H`, `HkdfSha256RfcContract H` extends `HkdfSha256Contract H` to every
optional salt (with length below $`2^{61}` when present) and every buffer `out` of length
$`L \le 255 \cdot 32 = 8{,}160`. Whenever the inputs satisfy `HkdfSha256Domain`,
`crypto.hkdf_sha256 salt ikm info out` terminates without panicking and returns `(Ok (), out')`
with `out'.length = L` and bytes `hkdfSha256Okm H (salt.map (·.val)) ikm.val info.val L`.
:::
::::

::::definition "pqxdh_hkdf_rfc_okm" (lean := "libsignal_protocol.crypto.hkdfSha256Okm, libsignal_protocol.crypto.hkdfExpand, libsignal_protocol.crypto.hkdfT") (uses := "pqxdh_hkdf_contract")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfSha256Okm -docstrings -comments
`hkdfSha256Okm H salt ikm info L` is a total function that runs the extract-and-expand
recurrence with the supplied interface `H`: it evaluates `hkdfExtract H salt ikm` and passes
the resulting 32-byte PRK to `hkdfExpand` for length $`L`. It matches RFC 5869 HKDF-SHA256
when `H.mac` is HMAC-SHA256, the input lengths satisfy `HkdfSha256Domain`, and
$`L \le 255 \cdot \mathrm{hashLen} = 8{,}160`. For every `H`, `salt`, `ikm`, and `info`,
`hkdfSha256Okm_ninetySix` proves equality with `hkdfSha256Okm96` at $`L = 96`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExpand -docstrings -comments
`hkdfExpand H prk info L` is a total function that concatenates `hkdfT H prk info 1` through
`hkdfT H prk info N`, where $`N = \lceil L / 32 \rceil`, and takes the first $`L` bytes. For
$`L \le 255 \cdot \mathrm{hashLen} = 8{,}160` and a PRK of at least 32 bytes, the counter byte
does not wrap and the definition implements the RFC 5869 Section 2.3 expansion recurrence
relative to `H`. This is a statement about the recurrence only and does not prove that `H.mac`
implements HMAC-SHA256.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfT -docstrings -comments
`hkdfT H prk info n` defines the $`n`-th HKDF-Expand block $`T(n)`: $`T(0)` is empty, and
$`T(i + 1)` applies `hkdfExpandBlock` to `H`, `prk`, $`T(i)`, `info`, and the single counter
byte $`(i + 1) \bmod 256`.
:::
::::

::::theorem "pqxdh_session_setup_returns_sessions" (lean := "Protocols.PQXDH.sessionSetup_returnsSessions") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_core_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_generate_total, pqxdh_hkdf_rfc_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_ec_keypair_clamped, pqxdh_initial_state_contract, pqxdh_session_setup_exp, rust_runtime, pqxdh_honest_data_builders, pqxdh_hkdf_contract, pqxdh_handwritten_external_models, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetup_returnsSessions (part := "signature") -docstrings -comments
Let `Rand`, `Msg`, `C`, `IdC`, and `IdK` be types, let
$`P : \mathrm{Params}\ \mathrm{Rand}\ \mathrm{Msg}\ C\ \mathrm{IdC}\ \mathrm{IdK}` be
parameters, let $`c` be caller inputs, let `tsS` and `tsK` be timestamps of Bob's signed and
Kyber prekey records, let $`H` be a MAC interface, and let
$`\mathrm{Dom} : \mathrm{Rand} \to \mathrm{Prop}` be a predicate on generator states. Suppose:

* Contracts: `CoreContracts`, `SignTotal`, `SignVerify`, `GenerateTotal`,
  `HkdfSha256RfcContract H`, and `InitialStateContract` hold, and both `RngCore` views of
  `P.cryptoRngInst` and `P.rngInst` satisfy `RngTotal` on `Dom`.
* Experiment premises: every key pair in the support of `P.pqKeygen` satisfies
  `PQKeyPairShape`, and every state in the support of `P.coins` lies in `Dom`.
* Honest data: `ECKeyPairValid` holds for `c.ikA`, `c.ikB`, `c.spkB`, and the key pair in
  `c.opkB` if present; `ECKeyPairClamped` holds for `c.spkB` and the key pair in `c.opkB` if
  present; and `c.messageVersion ≠ 3`.
* Account checks: each of the two calls
  `IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB`
  and
  `IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA) c.addrA`
  returns `.ok` of some Boolean.

Then
$$`\mathrm{rustRuntime.evalDist}(\mathrm{sessionSetupExp}(P, \mathrm{EntryPoints.extracted}, c, \mathrm{tsS}, \mathrm{tsK}))(\{\mathrm{true}\}) = 1.`
:::
::::

This theorem states only that both session set-ups return sessions with probability 1. It puts
no condition on the returned session states, and the experiment stops before the `async` stores
and Alice's later prekey-ID setters.

# What theorems rest on

The table groups the hypotheses of `pqxdh_correct_extracted`,
`pqxdh_keyAgreement_correct_extracted`, and `sessionSetup_returnsSessions` by kind.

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
  * `ECKeyPairValid` on `c.ikA`, `c.ikB`, `c.spkB`, and each key in `c.opkB`; `ECKeyPairClamped` on `c.spkB` and each key in `c.opkB`; `c.messageVersion ≠ 3`
  * Fixed inputs in `c` and prekey record round trips
*
  * Account checks
  * `IdentityKey.is_same_account` returns `.ok` of a Boolean in both directions
  * Libsignal account check
*
  * First-message AEAD
  * `AEAD.PerfectlyCorrect P.aead` (`pqxdh_correct_extracted` only)
  * Synthetic AEAD wrapper for Alice's first message
*
  * Kyber error
  * `KyberDeltaCorrectAfterGenerate` (`pqxdh_correct_extracted` and `pqxdh_keyAgreement_correct_extracted` only)
  * KEM correctness error bound
*
  * Session set-up
  * `InitialStateContract` (`sessionSetup_returnsSessions` only)
  * `spqr::initial_state`
:::

Four spec-summary files freeze these statements and their axiom closures against named sets in
`Protocols/Specs/AxiomSets.lean`:

* `Protocols/Specs/Models/PQXDHGen/Correctness.lean` checks `pqxdh_correct` against
  `standardAxioms` with `guard_axioms`, and `Protocols/Specs/Models/PQXDHGen.lean` checks
  `pqxdh_keyAgreement_correct` with `#guard_msgs in #print axioms`. Both closures hold only the
  3 standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).
* `Protocols/Specs/PQXDH/Correctness.lean` checks `pqxdh_correct_extracted` against
  `recordCallerStepsAxioms` (48 axioms: the 3 standard axioms and 45 Rust items without a Lean
  body), and checks `callerFirstMessageRun` and `callerFirstMessageExp` against
  `recordCallerRunAxioms` (43 axioms: the 3 standard axioms and 40 Rust items).
* `Protocols/Specs/PQXDH.lean` checks `pqxdh_keyAgreement_correct_extracted` against
  `recordCallerStepsAxioms` (48 axioms: 3 standard and 45 Rust items) and
  `sessionSetup_returnsSessions` against `recordSessionSetupAxioms` (53 axioms: 3 standard and
  50 Rust items) with `guard_axioms`.

Because `#guard_msgs` checks Lean's printed output and `guard_axioms` compares the exact set of
axioms that Lean collects, the repository build fails on any difference. Both commands collect
the axioms reached through the elaborated statement and proof, including definition bodies.
None of `standardAxioms`, `recordCallerRunAxioms`, `recordCallerStepsAxioms`, or
`recordSessionSetupAxioms` contains `sorryAx`.

Twelve of the 45 Rust items in `recordCallerStepsAxioms` are functions of libsignal's own code
(`Protocols/LEDGER.md`, section "Own code without a Lean body"; `Protocols/CONTRACTS.md`,
section 9). The honest run calls seven of them under contracts: `crypto::hkdf_sha256`,
`PrivateKey::calculate_agreement`, `PublicKey::is_torsion_free`,
`PrivateKey::calculate_signature`, `PublicKey::verify_signature_for_multipart_message`, and
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters`. The honest run never calls the
other five, which carry no contract: `clear`, `encode_raw`, `encoded_len`, and `merge_field` of
`proto::storage::SessionStructure` (reached through the `prost::Message` instance in Bob's
session search), and `GenericSignedPreKey::deserialize` (reached only through the extracted
prekey-record dictionaries, alongside `AsRef::as_ref` from Rust's `core`). The two
`KeyKind::key_length` methods of `kem::Public` and `kem::Secret` have extracted Lean
definitions: although the extracted decoder can call `key_length`, neither appears in the
axiom sets.

The XEdDSA signer and verifier are libsignal's own algorithm. `SignTotal` and `SignVerify`
assume that signing succeeds on the generator's domain and that matching signatures verify. The
Rust bodies lack Lean proofs
([issue #108](https://github.com/Beneficial-AI-Foundation/libsignal-verify/issues/108)).

## What the theorems do not prove

The axiom checks show neither that the definitions express PQXDH nor that the hypotheses hold
together. In particular, the theorems of this chapter do not prove any of the following:

* Security against an adversary and per-key Kyber bounds: every statement covers one honest
  first-contact run on the fixed curve25519 inputs in `c` (with either Boolean value for the
  account checks). Because each run samples Bob's Kyber key pair afresh from `P.pqKeygen`
  (or `o.pqKeys` in the model), the $`1 - \delta` bound averages over that draw and does not
  give a per-key bound for one fixed or reused last-resort Kyber key.
* The `async` callers in `rust/protocol/src/session.rs`: their call order, message delivery,
  store persistence, prekey consumption, and the later replay check of a last-resort Kyber
  prekey are outside the extracted synchronous steps.
* Production first-message encryption: `P.aead` and `syntheticAeadRoles` form a synthetic
  wrapper, whereas production encrypts Alice's first message later under Double Ratchet and
  SPQR keys.
* Multi-session generator behaviour: the statements cover one honest session. On a run that
  reaches both callers, Bob draws a generator state from `P.coins` for each of his two prekey
  signatures (`signBytes` and `signedKyberPrekey`) and Alice draws a state from `P.coins` for
  her step (three draws in all), whereas the KEM premise `KyberDeltaCorrectAfterGenerate`
  draws one initial state per trial. Production's long-lived generator and correlations across
  sessions remain outside these results.
* A concrete Kyber failure bound: no proof yet relates a published failure bound of Kyber-1024
  to `KyberDeltaCorrectAfterGenerate`.
* Unclamped stored prekeys: a stored prekey record whose private bytes are not clamped (which
  libsignal accepts and clamps on decode) lies outside these statements.
* Unproved Rust leaves: the contracts on the opaque leaves, including the XEdDSA signer and
  verifier ([issue #108](https://github.com/Beneficial-AI-Foundation/libsignal-verify/issues/108)),
  remain hypotheses.

The first two sections of this chapter cover the reported in-scope top-level declarations
reached from `pqxdh_correct` and `pqxdh_correct_extracted` under the defining-module rule
(alongside the five definitions in chapters 2 and 3) and list `BoxSlice.cloneElems` with the
84 reported top-level boundary declarations.
