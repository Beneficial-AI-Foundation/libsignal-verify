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
hypotheses, each theorem shows that with probability at least $`1 - \delta` (where $`\delta`
bounds the Kyber correctness error), Bob decrypts Alice's plaintext $`m`, both sides hold the
same handshake keys, and the chain index is $`0`.

Any protocol rejection, primitive error, or Rust fault counts as a failure, so both theorems
give lower bounds only. In the extracted theorem, an external AEAD scheme (supplied in the
external parameters, {bpref "pqxdh_code_params"}[]) and a key-selection map
(`syntheticAeadRoles`, {bpref "pqxdh_synthetic_aead_roles"}[]) form a synthetic wrapper outside
the extracted code. Production has no such ciphertext and encrypts Alice's first message later
under keys that the Double Ratchet and SPQR derive.

The chapter also states the key-agreement theorems (`pqxdh_keyAgreement_correct` and
`pqxdh_keyAgreement_correct_extracted`), the refinement relation that transfers model results
to extracted code, and the session set-up theorem (`sessionSetup_returnsSessions`). Alongside
them sit their supporting definitions and dependency lists, and the axiom checks.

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
runs his step on Alice's message with the identity-trust answer `true` (the identity store's
answer that Alice's identity is trusted), his honest stores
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
runs Alice's combined draw (`o.aliceDraw`) of her ephemeral base key pair and Kyber
encapsulation, and its decapsulation is `o.decaps`. An error in either half of `o.aliceDraw` or
in `o.decaps` counts as
a failure of $`\Lambda(o)`. The Kyber operations of $`o` are _$`\delta`-correct_
(`KemDeltaCorrect`, {bpref "pqxdhgen_kem_delta_correct"}[]) if $`\Lambda(o)` is
$`\delta`-correct under the `ProbComp` runtime.

::::theorem "pqxdhgen_correct" (lean := "Protocols.Models.PQXDHGen.pqxdh_correct") (uses := "pqxdhgen_types, pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_records, pqxdhgen_pq_keys_shape, pqxdhgen_alice_draw_valid, pqxdhgen_sign_valid, pqxdhgen_agree_symm, pqxdhgen_pub_canonical, pqxdhgen_derive_returns, pqxdhgen_fresh_no_reuse, pqxdhgen_honest, pqxdhgen_kem_delta_correct, aead_scheme, aead_perfectly_correct, aead_correct_exp, pqxdhgen_honest_first_message_run, pqxdhgen_first_message_delivered, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.pqxdh_correct (part := "signature") -docstrings -comments (layout := "pinned")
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

To collect the repository definitions behind `pqxdh_correct`, Lean walks every constant reached
from the theorem's type. For each constant whose defining module lies under `Protocols.*` or
`Libsignal.Proofs.*`, the walk unfolds definition values and inductive constructors. It stops
at the first constant whose defining module lies outside those two module trees. Membership
depends on the defining module rather than the declaration namespace: for example,
`AEAD.CorrectExp` is in scope because its defining module is
`Protocols.ToVCVio.CryptoFoundations.AEAD`. The walk visits 159 in-scope constants. A reporting
filter removes internal-detail names, projections, constructors, recursors, and internal matcher
and proof names. That filter leaves 45 reported top-level declarations in scope: 40 appear in
this chapter (including `AEAD.CorrectExp`, which chapter 2 uses without a separate definition)
and 5 appear in chapters 2 and 3 (`AEAD.Scheme`, `AEAD.PerfectlyCorrect`,
`KEMScheme.deltaCorrect`, `KEMScheme.correctnessError`, and `KeyMaterial`).

## First-message run and event

::::definition "pqxdhgen_honest_first_message_run" (lean := "Protocols.Models.PQXDHGen.honestFirstMessageRun") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_records, pqxdhgen_honest_run, pqxdhgen_first_message, aead_scheme, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestFirstMessageRun -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}` ({bpref "pqxdhgen_ops"}[]),
let $`(E, D)` be an AEAD scheme over probabilistic computations ({bpref "aead_scheme"}[]) with
plaintexts $`\mathcal{M}`, keys $`\mathcal{K}`, associated data
$`\mathrm{Pub} \times \mathrm{Pub} \times \mathrm{PK}`, and ciphertexts $`\mathcal{C}`, let
$`\varphi : \mathrm{Keys} \to \mathcal{K}` select an AEAD key from the handshake keys, let $`I`
be fixed non-random inputs ({bpref "pqxdhgen_inputs"}[]), and let $`m \in \mathcal{M}` be
Alice's first-message plaintext. The delivery experiment $`\mathsf{Run}_{\mathrm{FM}}`
(`honestFirstMessageRun`) runs the honest handshake ({bpref "pqxdhgen_honest_run"}[],
`honestRun`). If the handshake returns `none`, the experiment returns `none`. If the handshake
returns both views `some (a, b)`, the experiment runs the first-message exchange
({bpref "pqxdhgen_first_message"}[], `firstMessage`) on $`m`, $`a`, and $`b`, and wraps its
result in `some`.
:::
::::

::::definition "pqxdhgen_first_message" (lean := "Protocols.Models.PQXDHGen.firstMessage") (uses := "pqxdhgen_records, pqxdhgen_alice_ad, pqxdhgen_bob_ad, aead_scheme, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.firstMessage -docstrings -comments
Let $`(E, D)` be an AEAD scheme over probabilistic computations ({bpref "aead_scheme"}[]) with
plaintexts $`\mathcal{M}`, keys $`\mathcal{K}`, associated data
$`\mathrm{Pub} \times \mathrm{Pub} \times \mathrm{PK}`, and ciphertexts $`\mathcal{C}`, let
$`\varphi : \mathrm{Keys} \to \mathcal{K}` select an AEAD key from the handshake keys, let
$`m \in \mathcal{M}` be Alice's plaintext, and let $`a` and $`b` be Alice's and Bob's handshake
views ({bpref "pqxdhgen_records"}[], `AView` and `BView`). The first-message exchange
(`firstMessage`) encrypts $`m` with $`E` under Alice's selected key $`\varphi(a.\mathrm{keys})`
and associated data `aliceAD a` ({bpref "pqxdhgen_alice_ad"}[]) to get a ciphertext `body`.
Bob then decrypts `body` with $`D` under his selected key $`\varphi(b.\mathrm{keys})` and
associated data `bobAD b` ({bpref "pqxdhgen_bob_ad"}[]). The exchange returns
`(a, some (b, m'))` when decryption returns `some m'`, and returns `(a, none)` when decryption
returns `none`.
:::
::::

::::definition "pqxdhgen_alice_ad" (lean := "Protocols.Models.PQXDHGen.aliceAD") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceAD -docstrings -comments
Let $`a` be Alice's handshake view ({bpref "pqxdhgen_records"}[], `AView`) over carrier types
$`\mathcal{T}`. Alice's associated data (`aliceAD a`) is the triple
$`(a.\mathrm{params}.\mathrm{identity}.1,\ a.\mathrm{params}.\mathrm{remote},\ a.\mathrm{params}.\mathrm{kyber})`
in $`\mathrm{Pub} \times \mathrm{Pub} \times \mathrm{PK}`: Alice's identity public key, Bob's
identity public key, and Bob's Kyber public key, as Alice's parameters record them.
:::
::::

::::definition "pqxdhgen_bob_ad" (lean := "Protocols.Models.PQXDHGen.bobAD") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobAD -docstrings -comments
Let $`b` be Bob's handshake view ({bpref "pqxdhgen_records"}[], `BView`) over carrier types
$`\mathcal{T}`. Bob's associated data (`bobAD b`) is the triple
$`(b.\mathrm{params}.\mathrm{remote},\ b.\mathrm{params}.\mathrm{identity}.1,\ b.\mathrm{params}.\mathrm{kyber}.1)`
in $`\mathrm{Pub} \times \mathrm{Pub} \times \mathrm{PK}`: Alice's identity public key, Bob's
identity public key, and the public half of Bob's Kyber prekey pair, as Bob's parameters record
them.
:::
::::

Both associated-data triples include Bob's Kyber prekey, as in the optional generic-KEM variant
of Signal's PQXDH specification (KS, Sections 3.3 and 4.12). The triple stays unencoded because
wire encoding of associated data lies outside this model. In `FirstMessage.lean`, the lemma
`honestRun_ad` proves that `aliceAD a = bobAD b` for every pair of views `some (a, b)` in the
support of the honest handshake (`honestRun` on $`o` and $`I`), with no requirement on the
primitives.

::::definition "pqxdhgen_first_message_delivered" (lean := "Protocols.Models.PQXDHGen.firstMessageDelivered") (uses := "pqxdhgen_records, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.firstMessageDelivered -docstrings -comments
Let $`m \in \mathcal{M}` be Alice's plaintext. The delivery event $`\mathsf{Deliv}_m`
(`firstMessageDelivered m`) holds on an outcome of the delivery experiment
({bpref "pqxdhgen_honest_first_message_run"}[], `honestFirstMessageRun`) if the outcome has the
form `some (a, some (b, m'))`, where $`m' = m`, Alice's and Bob's handshake keys are equal
($`a.\mathrm{keys} = b.\mathrm{keys}`), and Bob's chain index is $`0`
($`b.\mathrm{keys}.\mathrm{index} = 0`, so both chain indices equal $`0`). The event is `False`
on `none` and on `some (a, none)`.
:::
::::

Perfect correctness of an AEAD scheme ({bpref "aead_perfectly_correct"}[],
`AEAD.PerfectlyCorrect`, chapter 2) requires the one-shot correctness experiment
(`AEAD.CorrectExp`) below to return `true` with probability $`1` for every plaintext and
associated data.

::::definition "aead_correct_exp" (lean := "AEAD.CorrectExp") (uses := "aead_scheme, prob_comp")
:::LibsignalVerifyBlueprint.pair AEAD.CorrectExp -docstrings -comments
Let $`(E, D)` be an AEAD scheme over probabilistic computations ({bpref "aead_scheme"}[]) with
plaintext space $`\mathcal{M}` (with decidable equality), key space $`\mathcal{K}` (with
uniform sampling), associated-data space $`\mathrm{AD}`, and ciphertext space $`\mathcal{C}`.
Let $`m \in \mathcal{M}` be a plaintext and let $`d \in \mathrm{AD}` be associated data. The
one-shot correctness experiment (`AEAD.CorrectExp`) draws a key $`k` uniformly from
$`\mathcal{K}`, encrypts $`m` with $`E` under $`k` and $`d` to get a ciphertext $`c`, and
returns `true` if decryption $`D(k, d, c)` returns `some m`, and `false` otherwise.
:::
::::

By `AEAD.perfectlyCorrect_iff` (`Protocols/ToVCVio/CryptoFoundations/AEAD.lean`), perfect
correctness holds if and only if, for every key $`k \in \mathcal{K}`, associated data
$`d \in \mathrm{AD}`, and plaintext $`m \in \mathcal{M}`, decryption recovers $`m` on every
ciphertext in the support of encryption $`E(k, d, m)`.

## Key agreement

Beside `pqxdh_correct` ({bpref "pqxdhgen_correct"}[]) stands the key-agreement theorem for the
same model. It stops at the handshake views returned by the honest handshake
$`\mathsf{Run}_{\mathrm{KA}}` ({bpref "pqxdhgen_honest_run"}[], `honestRun` on $`o` and $`I`).
It drops the AEAD scheme and its perfect-correctness requirement, and adds a decapsulation
requirement ({bpref "pqxdhgen_decaps_returns"}[], `DecapsReturns`) so that
$`\mathsf{Run}_{\mathrm{KA}}` returns both views (`x.isSome = true`) with probability $`1`. We
write $`\mathsf{Joint}` ({bpref "pqxdhgen_joint"}[], `joint`) for the event that both views are
returned, both hold the same handshake keys, and the chain index is $`0`.

::::theorem "pqxdhgen_key_agreement_correct" (lean := "Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct") (uses := "pqxdhgen_types, pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_records, pqxdhgen_honest_run, pqxdhgen_joint, pqxdhgen_pq_keys_shape, pqxdhgen_alice_draw_valid, pqxdhgen_sign_valid, pqxdhgen_agree_symm, pqxdhgen_pub_canonical, pqxdhgen_derive_returns, pqxdhgen_fresh_no_reuse, pqxdhgen_honest, pqxdhgen_decaps_returns, pqxdhgen_kem_delta_correct")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct (part := "signature") -docstrings -comments (layout := "pinned")
Let $`\mathcal{T}` be model carrier types ({bpref "pqxdhgen_types"}[]), let $`o` be fallible
primitives over $`\mathcal{T}` ({bpref "pqxdhgen_ops"}[]), let $`I` be fixed non-random inputs
({bpref "pqxdhgen_inputs"}[]), and let $`\delta \in [0, \infty]` be an error bound.

Let `valid`, `shape`, `good`, and `cipher` be arbitrary predicates on curve25519 key pairs
$`\mathrm{EC}`, Kyber key pairs $`\mathrm{PQ}`, byte strings $`\mathrm{Bytes}`, and Kyber
ciphertexts $`\mathrm{CT}`. The theorem holds for every choice that satisfies the requirements
below: `valid` marks the curve25519 key pairs in $`I` and in Alice's base-key draw on which
signing, agreement, and canonicality hold; `shape` marks the Kyber key pairs that Bob draws;
`good` marks the byte strings that agreement, encapsulation, and decapsulation return and on
which key derivation succeeds; and `cipher` marks the Kyber ciphertexts that Alice's draw
returns and on which decapsulation succeeds. Suppose the following requirements hold.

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
8. Decapsulation on a Kyber key pair that satisfies `shape` and a ciphertext that satisfies
   `cipher` returns a `good` secret without error ({bpref "pqxdhgen_decaps_returns"}[],
   `DecapsReturns`).

Requirements on the inputs and the Kyber operations:

* The fixed inputs $`I` are honest: their key pairs satisfy `valid`, the version is not
  pre-Kyber, and both account checks return without error ({bpref "pqxdhgen_honest"}[], `Honest`).
* The Kyber KEM $`\Lambda(o)` is $`\delta`-correct under `ProbComp`
  ({bpref "pqxdhgen_kem_delta_correct"}[], `KemDeltaCorrect`).

Then, for $`\mathsf{Run}_{\mathrm{KA}}` on $`(o, I)` and $`\mathsf{Joint}`,
$$`\Pr[x \leftarrow \mathsf{Run}_{\mathrm{KA}} : x.\mathrm{isSome} = \mathrm{true}] = 1`
and
$$`1 - \delta \le \Pr[x \leftarrow \mathsf{Run}_{\mathrm{KA}} : \mathsf{Joint}(x)].`
:::
::::

In Lean, the carrier collection $`\mathcal{T}` is `t : Types`, the fixed inputs $`I` are
`c : Inputs t`, the KEM $`\Lambda(o)` is `kemOf o`, the handshake experiment
$`\mathsf{Run}_{\mathrm{KA}}` is `honestRun o c`, and the joint event $`\mathsf{Joint}` is
`joint`.

## Handshake run and event

::::definition "pqxdhgen_honest_run" (lean := "Protocols.Models.PQXDHGen.honestRun") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_alice_steps, pqxdhgen_bob_steps, pqxdhgen_honest_stores, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestRun -docstrings -comments
Let $`o` be fallible primitives over carrier types $`\mathcal{T}` ({bpref "pqxdhgen_ops"}[]),
and let $`I` be fixed non-random inputs ({bpref "pqxdhgen_inputs"}[]). The honest handshake
$`\mathsf{Run}_{\mathrm{KA}}` (`honestRun`) is a probabilistic computation that returns either
both views `some (av, bv)` ({bpref "pqxdhgen_records"}[], `AView` and `BView`) or `none`:

1. Bob signs his encoded signed prekey (`o.encodeEC`), draws a Kyber key pair from `o.pqKeys`,
   signs its encoding (`o.encodePQ`), and builds his prekey bundle
   ({bpref "pqxdhgen_messages_and_stores"}[], `Bundle`).
2. Alice runs her step ({bpref "pqxdhgen_alice_steps"}[], `aliceStepDraw`) on that bundle with
   the identity-trust answer `true` (Bob's identity is trusted), her identity key pair from
   $`I`, and no stored session (`none`).
3. Bob receives Alice's wire message ({bpref "pqxdhgen_messages_and_stores"}[], `Wire`) built
   from the bundle and Alice's view. He runs his step ({bpref "pqxdhgen_bob_steps"}[],
   `bobStep`) with the identity-trust answer `true` (Alice's identity is trusted), his honest
   stores ({bpref "pqxdhgen_honest_stores"}[], `honestStores`), and the fresh session record
   (`o.fresh`).

Any signature error, step error, or reused session on Bob's side returns `none`. Otherwise the
run returns `some (av, bv)`.
:::
::::

::::definition "pqxdhgen_alice_steps" (lean := "Protocols.Models.PQXDHGen.aliceStepDraw, Protocols.Models.PQXDHGen.aliceStep, Protocols.Models.PQXDHGen.aliceCore") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_messages_and_stores, prob_comp, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceStepDraw -docstrings -comments
Given fallible primitives $`o`, both party addresses, Alice's store answers (identity trust, her
identity key pair, and optional stored session record), and Bob's bundle, `aliceStepDraw` draws
Alice's ephemeral base key pair and Kyber encapsulation from `o.aliceDraw` on the bundle's Kyber
public key (`bundle.kyber`). It then runs `aliceStep` on those draws and discards the exit stage
(`AliceExit`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceStep -docstrings -comments
Given the same inputs together with the answers for Alice's base key pair and Kyber
encapsulation, `aliceStep` checks the identity-trust answer (which raises `o.untrusted` on Bob's
address if `false`) and verifies both bundle signatures (`o.verify`). It then reads Alice's
stored session, base key pair, and identity key pair, runs the same-account check (`o.account`),
assembles her handshake parameters (`AParams`), and calls `aliceCore`. It returns her view
(`AView`) or the first error, paired with the last random-call stage reached (`AliceExit`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.aliceCore -docstrings -comments
Given fallible primitives $`o`, Alice's handshake parameters (`AParams`), and the Kyber
encapsulation answer (`enc`), `aliceCore` computes Alice's three mandatory Diffie-Hellman
agreements and optional fourth agreement (`o.agree`). It then sets the exit stage to
`AliceExit.encapsulated`, unpacks `enc` into the shared secret and Kyber ciphertext, and derives
the handshake keys (`o.derive`). It returns the keys, ciphertext, and key material (`KM`), or
the first error, paired with `AliceExit` (`generated` if an agreement failed, and `encapsulated`
otherwise).
:::
::::

::::definition "pqxdhgen_bob_steps" (lean := "Protocols.Models.PQXDHGen.bobStep, Protocols.Models.PQXDHGen.bobCore") (uses := "pqxdhgen_ops, pqxdhgen_records, pqxdhgen_messages_and_stores, pqxdhgen_honest_stores, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobStep -docstrings -comments
Given fallible primitives $`o`, both party addresses, Bob's identity-trust answer, his local
stores ({bpref "pqxdhgen_messages_and_stores"}[], `Stores`), Alice's wire message (`Wire`), and
his session record, `bobStep` checks identity trust (which raises `o.untrusted` on Alice's
address if `false`), checks for an existing session (`o.reuse`), and returns `none` without
error if the message matches one. Otherwise it rejects pre-Kyber message versions
(`o.preKyber`). It then reads Bob's signed prekey, the payload's Kyber identifier and his Kyber
prekey, the payload's Kyber ciphertext, his optional one-time prekey, and his identity key pair.
Finally, it runs the same-account check (`o.account`), assembles his handshake parameters
(`BParams`), and calls `bobCore`. It returns Bob's view (`some bv`), `none` for a reused
session, or the first error, paired with the session record (updated by `o.reuse` once reached).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.bobCore -docstrings -comments
Given fallible primitives $`o` and Bob's handshake parameters (`BParams`), `bobCore` checks that
Alice's base public key is canonical (`o.canonical`), computes Bob's three mandatory
Diffie-Hellman agreements and optional fourth agreement (`o.agree`), decapsulates the Kyber
ciphertext (`o.decaps`), and derives the handshake keys (`o.derive`). It returns the derived
keys and key material (`KM`), or the first error.
:::
::::

::::definition "pqxdhgen_honest_stores" (lean := "Protocols.Models.PQXDHGen.honestStores, Protocols.Models.PQXDHGen.orError") (uses := "pqxdhgen_ops, pqxdhgen_inputs, pqxdhgen_messages_and_stores, pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.honestStores -docstrings -comments
Given fallible primitives $`o`, fixed non-random inputs $`I` ({bpref "pqxdhgen_inputs"}[]), and
Bob's drawn Kyber key pair $`k_{\mathrm{pq}} \in \mathrm{PQ}`, `honestStores` builds Bob's local
stores ({bpref "pqxdhgen_messages_and_stores"}[], `Stores`). The identity store returns Bob's
identity key pair from $`I`. The signed, Kyber, and one-time prekey stores return Bob's signed
prekey pair, $`k_{\mathrm{pq}}`, and Bob's one-time prekey pair (if present) on their matching
identifiers in $`I`, and return the corresponding error of $`o` (`unknownSigned`,
`unknownKyber`, or `unknownOne`) on an absent key or any other identifier. Under
`open Classical in`, identifier equality is decided classically.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.orError -docstrings -comments
Given an error value $`e` and an optional value, `orError` converts `some a` to `.ok a` and
`none` to `.error e`.
:::
::::

::::definition "pqxdhgen_joint" (lean := "Protocols.Models.PQXDHGen.joint") (uses := "pqxdhgen_types, pqxdhgen_records")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.joint -docstrings -comments
The joint event $`\mathsf{Joint}` (`joint`) holds on an outcome of the honest handshake
({bpref "pqxdhgen_honest_run"}[], `honestRun`) if the outcome has the form `some (a, b)`,
Alice's and Bob's handshake keys are equal ($`a.\mathrm{keys} = b.\mathrm{keys}`, so their root,
chain, chain index, and post-quantum ratchet keys all match), and Bob's chain index is $`0`
($`b.\mathrm{keys}.\mathrm{index} = 0`). The event is `False` on `none`.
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
error and return the same byte string that satisfies `good`.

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
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`, and let `shape`, `cipher`,
and `good` be predicates on Kyber key pairs $`\mathrm{PQ}`, Kyber ciphertexts $`\mathrm{CT}`,
and byte strings $`\mathrm{Bytes}`. The requirement `DecapsReturns` holds if, for every Kyber
key pair that satisfies `shape` and every Kyber ciphertext that satisfies `cipher`,
decapsulation (`o.decaps` on that pair's secret key and that ciphertext) returns a byte string
without error, and that byte string satisfies `good`.
:::
::::

To express Kyber correctness through chapter 2's KEM $`\delta`-correctness
({bpref "kem_delta_correct"}[], `KEMScheme.deltaCorrect`), we package the Kyber operations of
$`o` as a KEM over probabilistic computations ({bpref "kem_scheme"}[], `KEMScheme`).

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
Let $`o` be fallible primitives over carrier types $`\mathcal{T}`. The Kyber experiment `kemOK`
draws a Kyber key pair from Bob's Kyber key draw (`o.pqKeys`) and runs Alice's combined draw
(`o.aliceDraw`) on its public key. If either half of Alice's draw (her ephemeral base key pair
or the Kyber encapsulation) returns an error, or if decapsulation (`o.decaps` on the Kyber
secret key and returned ciphertext) returns an error, `kemOK` returns `false`. Otherwise it
returns `true` if the decapsulated secret equals the encapsulated secret, and `false`
otherwise. Under `open Classical in`, secret equality is decided classically.
:::
::::

By `kemOf_deltaCorrect_iff` (`Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`), the
$`\delta`-correctness requirement `KemDeltaCorrect` on $`o` and $`\delta` holds if and only if
$$`1 - \delta \le \Pr[b \leftarrow \mathrm{kemOK}(o) : b = \mathrm{true}].`
Because the packaged KEM $`\Lambda(o)` (`kemOf o`) maps an error in either half of Alice's
draw (`o.aliceDraw`) to an error ciphertext whose decapsulation returns `none`,
`KemDeltaCorrect` counts a failed draw of Alice's ephemeral base key pair as a failure
alongside Kyber encapsulation errors, decapsulation errors, and decapsulation mismatches.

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
Given model carrier types $`\mathcal{T}` ({bpref "pqxdhgen_types"}[]), a record $`o` of
_fallible primitives_ (`Ops`) collects the primitives, constants, and error values of the model:

* four probabilistic draws: curve25519 key generation (`ecKeys`), Kyber key generation
  (`pqKeys`), signing (`sign`), and Alice's combined draw (`aliceDraw`, which draws her
  ephemeral base key pair and a Kyber encapsulation together as answers);
* nine deterministic operations: Diffie-Hellman agreement (`agree`), public-key canonicality
  (`canonical`), curve25519 and Kyber public-key serialization (`encodeEC`, `encodePQ`),
  signature verification (`verify`), Kyber decapsulation (`decaps`), key derivation (`derive`),
  the same-account check (`account`), and the existing-session check (`reuse`);
* the fresh session record (`fresh`) and the pre-Kyber version test (`preKyber`);
* eight protocol error values (`badSignature`, `badBase`, `oldVersion`, `missingKyberId`,
  `missingCiphertext`, `unknownSigned`, `unknownKyber`, `unknownOne`) and an untrusted-identity
  error indexed by party address (`untrusted`).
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
Given carrier types $`\mathcal{T}`, Alice's handshake view (`AView`) collects the output of
Alice's model step: her handshake parameters (`params`, of type `AParams`), her derived
handshake keys (`keys` in $`\mathrm{Keys}`), and the Kyber ciphertext (`ct` in $`\mathrm{CT}`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.BView -docstrings -comments
Given carrier types $`\mathcal{T}`, Bob's handshake view (`BView`) collects the output of Bob's
model step: his handshake parameters (`params`, of type `BParams`) and his derived handshake
keys (`keys` in $`\mathrm{Keys}`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Keys -docstrings -comments
Given carrier types $`\mathcal{T}`, a handshake-key record in $`\mathrm{Keys}` (`Keys`) holds
the derived output of the handshake: the root key (`root`), the chain key (`chain`) with its
natural-number index (`index`), and the post-quantum ratchet key (`pqr`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AParams -docstrings -comments
Given carrier types $`\mathcal{T}`, `AParams` collects the handshake parameters that Alice
passes to `aliceCore`: her identity key pair (`identity`) and ephemeral base key pair (`base`)
in $`\mathrm{EC}`, Bob's identity public key (`remote`), Bob's signed prekey (`signed`),
optional one-time prekey (`one`), ratchet key (`ratchet`), and Kyber public key (`kyber`), and
the same-account flag (`sameAccount`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.BParams -docstrings -comments
Given carrier types $`\mathcal{T}`, `BParams` collects the handshake parameters that Bob passes
to `bobCore`: his identity, signed prekey, optional one-time prekey, and Kyber key pairs
(`identity`, `signed`, `one`, `kyber`), Alice's identity and base public keys (`remote`,
`base`), Alice's Kyber ciphertext (`ct`), and the same-account flag (`sameAccount`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.AliceExit -docstrings -comments
`AliceExit` records the last random-call stage reached by Alice's model step: `start` (before
any random call), `generated` (after base-key generation, before encapsulation), or
`encapsulated` (when Kyber encapsulation was reached).
:::
::::

::::definition "pqxdhgen_messages_and_stores" (lean := "Protocols.Models.PQXDHGen.Bundle, Protocols.Models.PQXDHGen.Wire, Protocols.Models.PQXDHGen.Stores") (uses := "pqxdhgen_types")
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Bundle -docstrings -comments
Given carrier types $`\mathcal{T}`, `Bundle` models Bob's published prekey bundle: his identity
public key (`identity`), his signed prekey with its identifier and signature (`signed`,
`signedId`, `signedSig`), his Kyber public key with its identifier and signature (`kyber`,
`kyberId`, `kyberSig`), and an optional one-time prekey public key (`one`) and optional
identifier (`oneId`) as independent fields.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Wire -docstrings -comments
Given carrier types $`\mathcal{T}`, `Wire` models Alice's initial message to Bob: the message
version (`version`), the optional one-time prekey identifier (`oneId`), the signed prekey
identifier (`signedId`), an optional Kyber payload that pairs a Kyber prekey identifier with a
ciphertext (`payload`), Alice's base and identity public keys (`base`, `identity`), and the
remaining message fields (`tail`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Models.PQXDHGen.Stores -docstrings -comments
Given carrier types $`\mathcal{T}`, `Stores` models the answers of Bob's local stores: his
identity key pair (`identity`, an answer in `Ans` that holds a curve25519 key pair in
$`\mathrm{EC}`), and lookup maps that return, for each prekey identifier, the stored signed
prekey pair (`signed`), Kyber prekey pair (`kyber`), or one-time prekey pair (`one`), each as a
fallible answer in `Ans`.
:::
::::

`ProtocolsTest/Models/PQXDHGen/CorrectnessAxioms.lean` checks `pqxdh_correct` against
`standardAxioms` with `guard_axioms`, and `pqxdh_keyAgreement_correct` with
`#guard_msgs in #print axioms`. Both checks list only Lean's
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
answer `true` (the identity store's answer that Alice's identity is trusted), his honest stores,
and that fresh session record. His honest stores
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

Recall that $`\mathrm{X25519}(k, u)` (RFC 7748 §5) clamps the scalar bytes $`k` (it clears bits
0, 1, 2 and 255 of their little-endian value and sets bit 254). It reads the bytes $`u` as a
little-endian number with bit 255 cleared, reduces that number modulo $`p = 2^{255} - 19`, runs
the Montgomery ladder with the clamped scalar on this u-coordinate, and returns the resulting
u-coordinate as 32 bytes. The u-coordinate need not belong to a point of the Montgomery curve. It
can belong to a point of the quadratic twist of the curve (RFC 7748 §7), and the ladder runs all
the same. The torsion check of a public key maps its u-coordinate to a point of the Edwards curve.
If the map gives no point, as for $`u = -1`, the check returns `false`. Otherwise the check asks
whether $`L` times that point is the identity, where $`L` is the prime order of the base point
({bpref "pqxdh_curve_bytes"}[]).

::::theorem "pqxdh_correct_extracted" (lean := "Protocols.PQXDH.pqxdh_correct_extracted") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_first_message_exp, pqxdh_clamp_integer_contract, pqxdh_x25519_secret_contract, pqxdh_x25519_agreement_contract, pqxdh_curve_contracts, pqxdh_curve_contracts_proved, pqxdh_generate_total, pqxdh_libcrux_contracts, pqxdh_account_check_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_hkdf_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_ec_keypair_clamped, pqxdh_honest_data_builders, aead_perfectly_correct, aead_correct_exp, pqxdh_sampleable_key_bytes, pqxdh_kyber_delta_correct_after_generate, rust_runtime, pqxdh_handwritten_external_models, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqxdh_correct_extracted (part := "signature") -docstrings -comments (layout := "pinned")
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
2. The two contracts on x25519-dalek 3.0.0 hold. A secret keeps its bytes $`x`, and the public key
   derived from it has the bytes $`\mathrm{X25519}(x, 9)` ({bpref "pqxdh_x25519_secret_contract"}[],
   `X25519SecretContract`). A public key keeps its bytes $`b`, and agreement of a secret with bytes
   $`x` and that key returns the bytes $`\mathrm{X25519}(x, b)`
   ({bpref "pqxdh_x25519_agreement_contract"}[], `X25519AgreementContract`). Clamping
   ({bpref "pqxdh_clamp_integer_contract"}[], `ClampIntegerContract`) and the torsion check
   (`to_edwards` and `is_torsion_free`) are proved from upstream
   `dalek-cryptography/curve25519-dalek` on its serial `64bit-tables` backend rather than taken as
   hypotheses. From these proofs and the two x25519-dalek contracts, the proof derives agreement on
   derived keys and canonical derived keys ({bpref "pqxdh_curve_contracts"}[],
   {bpref "pqxdh_curve_contracts_proved"}[]) and total key
   generation ({bpref "pqxdh_generate_total"}[]).
3. Under any generator total on a domain, curve25519 signing returns a 64-byte signature without
   panicking and preserves that domain ({bpref "pqxdh_sign_total"}[], `SignTotal`).
4. Every curve25519 signature returned by `calculate_signature` verifies without panicking under
   the derived public key ({bpref "pqxdh_sign_verify"}[], `SignVerify`).
5. On 96-byte buffers, with inputs within the SHA-256 length bounds, `crypto.hkdf_sha256` with no
   salt returns the 96-byte RFC 5869 output from $`H` without panicking
   ({bpref "pqxdh_hkdf_contract"}[], `HkdfSha256Contract H`).
6. The six contracts on `libcrux-ml-kem` 0.0.10 hold ({bpref "pqxdh_libcrux_contracts"}[],
   `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
   `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal`).
7. UUID parsing in `uuid` 1.23.4 is total ({bpref "pqxdh_account_check_contracts"}[],
   `UuidTryParseTotal`).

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
* The name strings of Alice's and Bob's protocol addresses in $`I` (`c.addrA` and `c.addrB`) each
  have at most `Usize.max` UTF-8 bytes ({bpref "pqxdh_account_check_contracts"}[],
  `AddressFitsInMemory`).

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

Under the same defining-module rule, Lean's statement walk for `pqxdh_correct_extracted` visits
192 in-scope constants in `Protocols.*` and `Libsignal.Proofs.*` and stops at 146 unfiltered
`Libsignal.*` boundary constants. The same reporting filter removes internal-detail names,
projections, constructors, recursors, and internal matcher and proof names. That filter leaves
98 reported top-level declarations in scope and 97 reported top-level declarations at the
boundary. The statement `pqxdh_keyAgreement_correct_extracted` stops at 138 unfiltered boundary
constants and yields the exact same 97 reported declarations. Of the 98 declarations in scope,
91 appear in this chapter, 4 appear in chapter 2 (`AEAD.Scheme`, `AEAD.PerfectlyCorrect`,
`KEMScheme.correctnessError`, and `KEMScheme.deltaCorrect`), and 3 belong to `JointKeys`: the
two equality declarations generated by `deriving DecidableEq` (`instDecidableEqJointKeys` and
`instDecidableEqJointKeys.decEq`) and the structure's case eliminator `JointKeys.casesOn` used
by that code, all covered by the `JointKeys` definition.

These counts describe the statements, and they include only boundary constants whose module lies
under `Libsignal.*`. The statements also stop at six external declarations of the upstream
`dalek-cryptography/curve25519-dalek` Lean package, which the counts above do not include. The
two statements stop at the same six declarations:

* `curve25519.X25519` and `curve25519.encodeUCoordinate`, in the module `ForHumans.Specs.X25519`;
* `curve25519.p`, in `ForHumans.Specs.Constants`;
* `Aeneas.Std.Array.toVector`, in `ForHumans.Specs.Representation.Array`;
* `Aeneas.Std.Array.ofVector`, in `Proofs.ToAeneas.Array`;
* the instance `curve25519.instFactPrimeP_proofs`, in `Proofs.Curve25519.Prime`.

The statements reach them through the contracts on x25519-dalek. `X25519SecretContract` reaches
all six, and `X25519AgreementContract` reaches `curve25519.X25519`, `Aeneas.Std.Array.toVector` and
`Aeneas.Std.Array.ofVector`. These six declarations have Lean bodies in
`dalek-cryptography/curve25519-dalek`.

The proofs of the two theorems have more dependencies than their statements. The statement
walk follows the types of the statements and the definitions in scope. It does not follow the
proofs, so it does not see the theorems that the proofs use. Through the upstream bindings
({bpref "pqxdh_curve_bytes"}[]), the proofs use upstream's theorems `clamp_integer_spec` (in
`Proofs.Scalar.ClampInteger`), `to_edwards_spec` (in `Proofs.Montgomery.ToEdwards`) and
`is_torsion_free_spec` (in `Proofs.Edwards.IsTorsionFree`), and the upstream extracted
functions `clamp_integer`, `to_edwards` and `is_torsion_free` and the type `EdwardsPoint`. The
book gives no count of these proof dependencies.

## First-message delivery and synthetic AEAD

::::definition "pqxdh_caller_first_message_exp" (lean := "Protocols.PQXDH.callerFirstMessageExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_first_message_run, pqxdh_caller_joint_key_exp, rust_runtime, pqxdh_caller_views")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerFirstMessageExp -docstrings -comments
Let $`\mathrm{Rand}` be a set of generator states, let $`\mathcal{M}` be a plaintext space with
decidable equality, let $`\mathcal{C}` be an AEAD ciphertext space, and let
$`\mathrm{Id}_{\mathrm{EC}}` and $`\mathrm{Id}_{\mathrm{KEM}}` be sets of curve25519 and Kyber
prekey identifiers. Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`E`
be handshake entry points ({bpref "pqxdh_entry_points_extracted"}[]), let $`I` be fixed caller
inputs ({bpref "pqxdh_caller_inputs"}[]), let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's
signed and Kyber prekey timestamps, and let $`m \in \mathcal{M}` be Alice's plaintext. The
Boolean delivery experiment (`callerFirstMessageExp`, written $`\mathsf{Exp}_{\mathrm{ext}}`
when $`E` is `EntryPoints.extracted`) runs the delivery run
({bpref "pqxdh_caller_first_message_run"}[], `callerFirstMessageRun`). It returns `true` if the
output has the form `some (a, some (b, m'))`, where $`m' = m`, Alice's and Bob's joint key
records ({bpref "pqxdh_caller_joint_key_exp"}[], `JointKeys.ofHandshakeKeys` on
`a.agreement.keys` and `b.keys`) are equal, and Bob's chain index is $`0` (`0#u32`, so both
chain indices equal `0#u32`). On `none` and on `some (a, none)`, it returns `false`. A Rust
fault returns no Boolean.
:::
::::

::::definition "pqxdh_caller_first_message_run" (lean := "Protocols.PQXDH.callerFirstMessageRun") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, pqxdh_caller_views, pqxdh_caller_joint_key_exp, pqxdh_synthetic_aead_roles, pqxdh_type_abbrevs, aead_scheme, rust_runtime, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerFirstMessageRun -docstrings -comments
Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`E` be handshake entry
points ({bpref "pqxdh_entry_points_extracted"}[]), let $`I` be fixed caller inputs
({bpref "pqxdh_caller_inputs"}[]), let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's signed
and Kyber prekey timestamps, and let $`m \in \mathcal{M}` be Alice's plaintext. The delivery
run (`callerFirstMessageRun`) runs the honest caller run ({bpref "pqxdh_caller_run_with"}[],
`callerRun`). If `callerRun` returns `none`, the delivery run returns `none`. If `callerRun`
returns both views `some (a, b)` ({bpref "pqxdh_caller_views"}[]), Alice encrypts $`m` with the
external AEAD scheme `P.aead` (lifted into `RustOracleComp`) under her derived chain key
(`(syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice`,
{bpref "pqxdh_synthetic_aead_roles"}[]) and the associated-data triple of Alice's identity
public key, Bob's identity public key, and Bob's Kyber public key from `a.params`. Bob decrypts
the ciphertext with `P.aead` under his derived chain key
(`(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice`) and the matching triple from
`b.params`. The delivery run returns `some (a, some (b, m'))` when decryption returns
`some m'`, and returns `some (a, none)` when decryption returns `none`.
:::
::::

Bob decrypts under his own joint key record. When decryption returns `none`, the run returns
`some (a, none)` even if Alice's and Bob's joint key records differ.

::::definition "pqxdh_synthetic_aead_roles" (lean := "Protocols.PQXDH.syntheticAeadRoles, Protocols.PQXDH.AeadRoleKeys") (uses := "pqxdh_caller_joint_key_exp, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.syntheticAeadRoles -docstrings -comments
Given a joint key record $`j` ({bpref "pqxdh_caller_joint_key_exp"}[], `JointKeys`), the
key-selection map `syntheticAeadRoles` assigns the chain key (`j.chain`) to Alice's role
(`alice`) and the post-quantum ratchet key (`j.pqr`) to Bob's role (`bob`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AeadRoleKeys -docstrings -comments
`AeadRoleKeys` pairs the two 32-byte keys (`Key`, {bpref "pqxdh_type_abbrevs"}[]) of the
synthetic AEAD wrapper: `alice` for Alice's initial ciphertext and `bob` for Bob's
confirmation.
:::
::::

The delivery run (`callerFirstMessageRun`) uses only the `alice` field (the chain key) on both
sides and leaves the `bob` field (the post-quantum ratchet key) unused. Production uses neither
key for a synthetic AEAD ciphertext, and on the honest path the chain key at index $`0` keys no
message.

## Key agreement

Beside `pqxdh_correct_extracted` ({bpref "pqxdh_correct_extracted"}[]) stands the key-agreement
theorem for the same extracted caller steps. It drops the perfect-correctness requirement on
`P.aead` and stops at the handshake views. We write $`\mathsf{Exp}_{\mathrm{ret}}` for the
Boolean key-return experiment ({bpref "pqxdh_caller_returns_keys_exp"}[],
`callerReturnsKeysExp` on `EntryPoints.extracted`), which returns `true` when both callers
return views. We write $`\mathsf{Exp}_{\mathrm{joint}}` for the Boolean joint-key experiment
({bpref "pqxdh_caller_joint_key_exp"}[], `callerJointKeyExp` on `EntryPoints.extracted`), which
returns `true` when both callers return views, their joint key records (`JointKeys`) are equal,
and Bob's chain index is $`0` (`0#u32`).

Recall that $`\mathrm{X25519}(k, u)` (RFC 7748 §5) clamps the scalar bytes $`k` (it clears bits
0, 1, 2 and 255 of their little-endian value and sets bit 254). It reads the bytes $`u` as a
little-endian number with bit 255 cleared, reduces that number modulo $`p = 2^{255} - 19`, runs
the Montgomery ladder with the clamped scalar on this u-coordinate, and returns the resulting
u-coordinate as 32 bytes. The u-coordinate need not belong to a point of the Montgomery curve. It
can belong to a point of the quadratic twist of the curve (RFC 7748 §7), and the ladder runs all
the same. The torsion check of a public key maps its u-coordinate to a point of the Edwards curve.
If the map gives no point, as for $`u = -1`, the check returns `false`. Otherwise the check asks
whether $`L` times that point is the identity, where $`L` is the prime order of the base point
({bpref "pqxdh_curve_bytes"}[]).

::::theorem "pqxdh_key_agreement_correct_extracted" (lean := "Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_returns_keys_exp, pqxdh_caller_joint_key_exp, pqxdh_honest_data_builders, pqxdh_clamp_integer_contract, pqxdh_x25519_secret_contract, pqxdh_x25519_agreement_contract, pqxdh_curve_contracts, pqxdh_curve_contracts_proved, pqxdh_generate_total, pqxdh_libcrux_contracts, pqxdh_account_check_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_hkdf_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_ec_keypair_clamped, pqxdh_kyber_delta_correct_after_generate, rust_runtime, pqxdh_handwritten_external_models, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted (part := "signature") -docstrings -comments (layout := "pinned")
Let $`\mathrm{Rand}` be a set of generator states, let $`\mathcal{M}` and $`\mathcal{C}` be
plaintext and ciphertext spaces for the unused AEAD slot of $`P`, and let
$`\mathrm{Id}_{\mathrm{EC}}` and $`\mathrm{Id}_{\mathrm{KEM}}` be sets of curve25519 and Kyber
prekey identifiers. Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`I`
be fixed caller inputs ({bpref "pqxdh_caller_inputs"}[]), let $`\mathrm{ts}_S` and
$`\mathrm{ts}_K` be Bob's signed and Kyber prekey timestamps, and let $`\delta \in [0, \infty]`
be an error bound.

Let $`H` be an arbitrary MAC interface that maps pairs of byte strings to 32-byte tags
({bpref "pqxdh_hkdf_contract"}[]), and let $`\mathrm{Dom}` be an arbitrary predicate on
$`\mathrm{Rand}`. The theorem holds for every choice of $`H` and $`\mathrm{Dom}` that satisfies
the requirements below, where $`\mathrm{Dom}` marks the generator states drawn from `P.coins`
and preserved by both generator views. Suppose the following hold.

Contracts on the caller's generator, opaque leaves, and extracted helpers:

1. Both `RngCore` views of the caller's generator (`P.cryptoRngInst` and `P.rngInst`) are total
   on $`\mathrm{Dom}` ({bpref "pqxdh_rng_total"}[], `RngTotal`).
2. The two contracts on x25519-dalek 3.0.0 hold. A secret keeps its bytes $`x`, and the public key
   derived from it has the bytes $`\mathrm{X25519}(x, 9)` ({bpref "pqxdh_x25519_secret_contract"}[],
   `X25519SecretContract`). A public key keeps its bytes $`b`, and agreement of a secret with bytes
   $`x` and that key returns the bytes $`\mathrm{X25519}(x, b)`
   ({bpref "pqxdh_x25519_agreement_contract"}[], `X25519AgreementContract`). Clamping
   ({bpref "pqxdh_clamp_integer_contract"}[], `ClampIntegerContract`) and the torsion check
   (`to_edwards` and `is_torsion_free`) are proved from upstream
   `dalek-cryptography/curve25519-dalek` on its serial `64bit-tables` backend rather than taken as
   hypotheses. From these proofs and the two x25519-dalek contracts, the proof derives agreement on
   derived keys and canonical derived keys ({bpref "pqxdh_curve_contracts"}[],
   {bpref "pqxdh_curve_contracts_proved"}[]) and total key
   generation ({bpref "pqxdh_generate_total"}[]).
3. Under any generator total on a domain, curve25519 signing returns a 64-byte signature without
   panicking and preserves that domain ({bpref "pqxdh_sign_total"}[], `SignTotal`).
4. Every curve25519 signature returned by `calculate_signature` verifies without panicking under
   the derived public key ({bpref "pqxdh_sign_verify"}[], `SignVerify`).
5. On 96-byte buffers, with inputs within the SHA-256 length bounds, `crypto.hkdf_sha256` with no
   salt returns the 96-byte RFC 5869 output from $`H` without panicking
   ({bpref "pqxdh_hkdf_contract"}[], `HkdfSha256Contract H`).
6. The six contracts on `libcrux-ml-kem` 0.0.10 hold ({bpref "pqxdh_libcrux_contracts"}[],
   `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
   `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal`).
7. UUID parsing in `uuid` 1.23.4 is total ({bpref "pqxdh_account_check_contracts"}[],
   `UuidTryParseTotal`).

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
* The name strings of Alice's and Bob's protocol addresses in $`I` (`c.addrA` and `c.addrB`) each
  have at most `Usize.max` UTF-8 bytes ({bpref "pqxdh_account_check_contracts"}[],
  `AddressFitsInMemory`).

Correctness of the extracted Kyber operations:

* The extracted Kyber KEM $`\Lambda_{\mathrm{ext}}(P)` after Alice's key generation is
  $`\delta`-correct under $`R_{\mathrm{rust}}`
  ({bpref "pqxdh_kyber_delta_correct_after_generate"}[], `KyberDeltaCorrectAfterGenerate`).

Then, for $`\mathsf{Exp}_{\mathrm{ret}}` and $`\mathsf{Exp}_{\mathrm{joint}}` on
$`(P, I, \mathrm{ts}_S, \mathrm{ts}_K)`,
$$`\Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{ret}} = \mathrm{true}] = 1`
and
$$`1 - \delta \le \Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{joint}} = \mathrm{true}].`
:::
::::

In Lean, the types $`\mathcal{M}`, $`\mathcal{C}`, $`\mathrm{Id}_{\mathrm{EC}}`, and
$`\mathrm{Id}_{\mathrm{KEM}}` are `Msg`, `C`, `IdC`, and `IdK`, the fixed caller inputs $`I` are
`c : CallerInputs`, and the timestamps $`\mathrm{ts}_S` and $`\mathrm{ts}_K` are `tsS` and
`tsK`. The runtime $`R_{\mathrm{rust}}` is `rustRuntime`, the probability
$`\Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{ret}} = \mathrm{true}]` is
`rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true}`, and
$`\Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{joint}} = \mathrm{true}]` is
`rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true}`.

::::definition "pqxdh_caller_returns_keys_exp" (lean := "Protocols.PQXDH.callerReturnsKeysExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, rust_runtime, pqxdh_caller_views")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerReturnsKeysExp -docstrings -comments
Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`E` be handshake entry
points ({bpref "pqxdh_entry_points_extracted"}[]), let $`I` be fixed caller inputs
({bpref "pqxdh_caller_inputs"}[]), and let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's
signed and Kyber prekey timestamps. The key-return experiment (`callerReturnsKeysExp`, written
$`\mathsf{Exp}_{\mathrm{ret}}` when $`E` is `EntryPoints.extracted`) runs the honest caller
run ({bpref "pqxdh_caller_run_with"}[], `callerRun`) and returns `true` if both callers return
views (`out.isSome`), and `false` if `callerRun` returns `none`. A Rust fault returns no
Boolean.
:::
::::

::::definition "pqxdh_caller_joint_key_exp" (lean := "Protocols.PQXDH.callerJointKeyExp, Protocols.PQXDH.JointKeys.ofHandshakeKeys, Protocols.PQXDH.JointKeys, Protocols.PQXDH.rootKeyBytes, Protocols.PQXDH.chainKeyBytes, Protocols.PQXDH.pqrKeyBytes") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_caller_run_with, pqxdh_type_abbrevs, rust_runtime, pqxdh_caller_views")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerJointKeyExp -docstrings -comments
Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`E` be handshake entry
points ({bpref "pqxdh_entry_points_extracted"}[]), let $`I` be fixed caller inputs
({bpref "pqxdh_caller_inputs"}[]), and let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's
signed and Kyber prekey timestamps. The joint-key experiment (`callerJointKeyExp`, written
$`\mathsf{Exp}_{\mathrm{joint}}` when $`E` is `EntryPoints.extracted`) runs the honest caller
run ({bpref "pqxdh_caller_run_with"}[], `callerRun`). It returns `true` if both views are
returned, Alice's and Bob's joint key records (`JointKeys`) are equal, and Bob's chain index is
$`0` (`0#u32`). Every other returned outcome gives `false`. A Rust fault returns no Boolean.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.JointKeys.ofHandshakeKeys -docstrings -comments
Given extracted handshake keys (`HandshakeKeys`, {bpref "pqxdh_type_abbrevs"}[]),
`JointKeys.ofHandshakeKeys` copies the root-key bytes, chain-key bytes, chain index, and
post-quantum ratchet key bytes into a `JointKeys` record.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.JointKeys -docstrings -comments
`JointKeys` records the derived output of the handshake in the order in which HKDF produces it:
the 32-byte root key (`root`), the 32-byte chain key (`chain`) with its 32-bit index
(`chainIndex`), and the 32-byte post-quantum ratchet key (`pqr`), with derived decidable
equality (`DecidableEq`). The three projections `rootKeyBytes`, `chainKeyBytes`, and
`pqrKeyBytes` read those three 32-byte fields from `HandshakeKeys`.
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
`EntryPoints.extracted` instantiates the two handshake entry points with the extracted Rust
functions `pqxdh.pqxdh_initiate` (for Alice) and `pqxdh.pqxdh_accept` (for Bob).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.EntryPoints -docstrings -comments
Given a generator state type $`\mathrm{Rand}`, a record in `EntryPoints` fixes the two
handshake entry points: `initiate` takes generator instances, Alice's initiator parameters
(`InitiatorParameters`), and a state in $`\mathrm{Rand}` and returns either an
`InitiatorAgreement` or a protocol error together with the updated state in Aeneas's `Result`;
`accept` takes Bob's recipient parameters (`RecipientParameters`) and returns either
`HandshakeKeys` or a protocol error in `Result`.
:::
::::

## Run and caller steps

::::definition "pqxdh_caller_run_with" (lean := "Protocols.PQXDH.callerRun, Protocols.PQXDH.callerRunWith") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_signing_helpers, pqxdh_caller_steps, pqxdh_honest_data_builders, pqxdh_caller_views, pqxdh_prekey_record_insts, rust_runtime, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRun -docstrings -comments
Given external parameters $`P`, entry points $`E`, fixed caller inputs $`I`, and prekey
timestamps $`\mathrm{ts}_S` and $`\mathrm{ts}_K`, `callerRun` runs `callerRunWith` with the
continuation that returns both views `some (a, b)`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.callerRunWith -docstrings -comments
Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`E` be handshake entry
points ({bpref "pqxdh_entry_points_extracted"}[]), let $`I` be fixed caller inputs
({bpref "pqxdh_caller_inputs"}[]), let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's signed
and Kyber prekey timestamps, and let `finish` be a continuation on the bundle, Bob's Kyber key
pair, and both views. The honest caller run `callerRunWith` orchestrates the extracted
synchronous functions and supplied store answers for first contact (both identity-trust answers
are `true`, Alice holds no stored session, and Bob starts from a fresh session record):

1. Bob encodes and signs his signed prekey under his identity private key, draws a Kyber key
   pair from `P.pqKeygen`, encodes and signs its public half
   ({bpref "pqxdh_signing_helpers"}[]), and builds his prekey bundle
   ({bpref "pqxdh_honest_data_builders"}[], `honestBundle`).
2. Alice draws a generator state from `P.coins` and runs her synchronous steps
   ({bpref "pqxdh_caller_steps"}[], `aliceSteps`) with identity-trust answer `true` (Bob's
   identity is trusted), her identity key pair (`identityKeyPairOf`), and no stored session
   (`none`).
3. Bob builds his prekey records with the extracted constructors: the signed prekey record on
   $`\mathrm{ts}_S` (`GenericSignedPreKey.new.default` with `signedRecordInst`), the Kyber
   prekey record on $`\mathrm{ts}_K` (`GenericSignedPreKey.new.default` with `kyberRecordInst`),
   and the optional one-time prekey record (`PreKeyRecord.new`, when present in $`I`).
4. Bob builds a fresh session record (`SessionRecord.new_fresh`) and runs his synchronous steps
   (`bobSteps`) on Alice's message (`honestMessage`) with identity-trust answer `true` (Alice's
   identity is trusted), his honest stores (`honestBobStores`) that hold those records, and
   that fresh session record.

If a signature returns an error or either caller step returns `none`, `callerRunWith` returns
`none`. Any Rust fault (including a constructor fault) propagates. If every step succeeds,
`callerRunWith` runs `finish`.
:::
::::

::::definition "pqxdh_signing_helpers" (lean := "Protocols.PQXDH.encodeEC, Protocols.PQXDH.encodeKEM, Protocols.PQXDH.signBytes, Protocols.PQXDH.signedKyberPrekey") (uses := "pqxdh_code_params, pqxdh_type_abbrevs, rust_runtime, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.encodeEC -docstrings -comments
Given an extracted curve25519 public key (`ECPub`), `encodeEC` lifts extracted public-key
serialization (`libsignal_core.curve.PublicKey.serialize`) into `RustOracleComp`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.encodeKEM -docstrings -comments
Given an extracted Kyber public key (`PQPub`), `encodeKEM` lifts extracted key serialization
(`kem.Key.serialize`) into `RustOracleComp`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.signBytes -docstrings -comments
Given external parameters $`P`, a curve25519 private key (`ECPriv`), and a message slice,
`signBytes` draws a generator state from `P.coins` and lifts extracted signing
(`curve.PrivateKey.calculate_signature`) into `RustOracleComp`. It returns the signature or
curve error and discards the updated state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.signedKyberPrekey -docstrings -comments
Given external parameters $`P` and a curve25519 private key (`ECPriv`), `signedKyberPrekey`
draws a Kyber key pair from `P.pqKeygen`, serializes its public half with `encodeKEM`, and
signs those bytes with `signBytes`.
:::
::::

::::definition "pqxdh_caller_steps" (lean := "Protocols.PQXDH.aliceSteps, Protocols.PQXDH.aliceStep, Protocols.PQXDH.bobSteps, Protocols.PQXDH.bobStep") (uses := "pqxdh_entry_points_extracted, pqxdh_caller_monad, pqxdh_caller_views, pqxdh_honest_data_builders, pqxdh_prekey_record_insts, pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.aliceSteps -docstrings -comments
Given the same arguments as `aliceStep`, `aliceSteps` runs `aliceStep`, discards the final
generator state, maps protocol errors to `none`, and propagates Aeneas faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.aliceStep -docstrings -comments
Given handshake entry points $`E`, generator instances (`Rng` and `CryptoRng`), both protocol
addresses, Alice's store answers (identity trust, her identity key pair, and optional stored
session record), Bob's bundle, and an initial generator state, `aliceStep` runs Alice's
extracted `session_core` checks (`require_trusted_identity` on Bob's address and
`verify_bundle_signatures`), loads her stored session or creates a fresh one, generates her
ephemeral base key pair (`choose_initiator_keys`), clones Bob's Kyber public key, runs the
same-account check (`IdentityKey.is_same_account`), constructs `InitiatorParameters`, and calls
`E.initiate` in `CallerM` ({bpref "pqxdh_caller_monad"}[]). It returns Alice's view
(`AliceView`) or the first protocol error, paired with the final generator state.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.bobSteps -docstrings -comments
Given the same arguments as `bobStep`, `bobSteps` runs `bobStep`, discards the returned session
record, maps protocol errors and reused sessions to `none`, and propagates Aeneas faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.bobStep -docstrings -comments
Given handshake entry points $`E`, both protocol addresses, Bob's identity-trust answer, his
stores (`BobStores`), Alice's message (`PreKeySignalMessage`), and his session record,
`bobStep` runs Bob's extracted `session_core` checks (`require_trusted_identity` on Alice's
address, `reuse_matching_session`, and `reject_pre_kyber_version`). If the message matches an
existing session, it returns `none` without error. Otherwise it reads Bob's signed, Kyber, and
optional one-time prekey records from his stores (with `required_kyber_pre_key_id` and
`required_kyber_ciphertext`) and decodes each record with `GenericSignedPreKey.key_pair.default`
(`signedRecordInst`, `kyberRecordInst`) or `PreKeyRecord.key_pair`. It then reads Bob's
identity key pair, clones the Kyber ciphertext, runs the same-account check
(`IdentityKey.is_same_account`), constructs `RecipientParameters`, and calls `E.accept` in
`CallerM`. It returns Bob's view (`some bv`), `none` for a reused session, or the first
protocol error, paired with the session record.
:::
::::

::::definition "pqxdh_caller_monad" (lean := "Protocols.PQXDH.CallerM, Protocols.PQXDH.Answer, Protocols.PQXDH.answerExcept, Protocols.PQXDH.updateFromCall")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.CallerM -docstrings -comments
Given a mutable state type $`\sigma`, the monad `CallerM σ` is
`ExceptT SignalProtocolError (StateT σ Result)`: an extracted computation with state $`\sigma`
that can stop early with a protocol error or fault in Aeneas's `Result`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.Answer -docstrings -comments
Given an output type $`\alpha`, `Answer α` abbreviates
`core.result.Result α SignalProtocolError`, the value-or-protocol-error type returned by
extracted calls.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.answerExcept -docstrings -comments
Given a Rust result value (`core.result.Result α ε`), `answerExcept` converts `Ok a` to `.ok a`
and `Err e` to `.error e` in Lean's `Except ε α`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.updateFromCall -docstrings -comments
Given a stateful extracted call $`f : \sigma \to \mathrm{Result}(\mathrm{Answer}\ \alpha \times \sigma)`,
`updateFromCall` runs $`f`, installs the updated state even when $`f` returns a protocol error,
and returns the converted answer in `CallerM`.
:::
::::

::::definition "pqxdh_honest_data_builders" (lean := "Protocols.PQXDH.honestBundle, Protocols.PQXDH.honestMessage, Protocols.PQXDH.honestBobStores, Protocols.PQXDH.BobStores, Protocols.PQXDH.identityKeyOf, Protocols.PQXDH.identityKeyPairOf") (uses := "pqxdh_caller_inputs, pqxdh_type_abbrevs, pqxdh_caller_monad")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.honestBundle -docstrings -comments
Given fixed caller inputs $`I` ({bpref "pqxdh_caller_inputs"}[]), Bob's Kyber key pair
(`PQKeyPair`), and his signed-prekey and Kyber-prekey signatures, `honestBundle` builds Bob's
`PreKeyBundle`. Both the optional one-time prekey public key and its identifier are present if
and only if $`I` holds a one-time prekey pair.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.honestMessage -docstrings -comments
Given fixed caller inputs $`I`, Bob's bundle, Alice's ephemeral base key pair (`ECKeyPair`),
and the Kyber ciphertext, `honestMessage` builds Alice's `PreKeySignalMessage` with her
identity public key, base public key, ciphertext, the bundle's prekey identifiers, and the
version and unread fields from $`I`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.honestBobStores -docstrings -comments
Given fixed caller inputs $`I`, Bob's bundle, his signed and Kyber prekey records (`spr`,
`kpr`), and his optional one-time prekey record (`opr`), `honestBobStores` builds Bob's stores
(`BobStores`). They return Bob's identity key pair from $`I` and return `spr`, `kpr`, or `opr`
(when present) on the matching bundle identifiers, and return the matching invalid-ID error
(`InvalidSignedPreKeyId`, `InvalidKyberPreKeyId`, or `InvalidPreKeyId`) otherwise.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.BobStores -docstrings -comments
`BobStores` supplies the answers of Bob's local stores: his identity key pair (`IdKeyPair`) and,
for each prekey identifier, the stored `SignedPreKeyRecord`, `KyberPreKeyRecord`, or
`PreKeyRecord` (each as a value or protocol error in `Answer`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.identityKeyOf -docstrings -comments
Given an extracted curve25519 key pair (`ECKeyPair`), `identityKeyOf` wraps its public key as
an `IdKey`, and `identityKeyPairOf` wraps the full key pair as an `IdKeyPair`.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.identityKeyPairOf -docstrings -comments
:::
::::

::::definition "pqxdh_prekey_record_insts" (lean := "libsignal_protocol.state.signedRecordInst, libsignal_protocol.state.kyberRecordInst")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.state.signedRecordInst -docstrings -comments
`signedRecordInst` abbreviates the extracted `GenericSignedPreKey` trait instance for
`SignedPreKeyRecord`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.state.kyberRecordInst -docstrings -comments
`kyberRecordInst` abbreviates the extracted `GenericSignedPreKey` trait instance for
`KyberPreKeyRecord`.
:::
::::

`callerRunWith` passes `signedRecordInst` and `kyberRecordInst` to
`GenericSignedPreKey.new.default` to construct Bob's signed and Kyber prekey records.
`bobStep` passes them to `GenericSignedPreKey.key_pair.default` to decode those records. Each
extracted trait dictionary carries every default method of the trait. Therefore, those two
instances add two unused leaves to the axiom closures (`Shared0T.Insts.CoreConvertAsRef.as_ref`
and `state.signed_prekey.GenericSignedPreKey.deserialize.external`), even though no step calls
them.

::::definition "pqxdh_caller_views" (lean := "Protocols.PQXDH.AliceView, Protocols.PQXDH.BobView") (uses := "pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AliceView -docstrings -comments
Given a generator state type $`\mathrm{Rand}`, Alice's view (`AliceView`) collects the output
of a successful `aliceStep`: her generated ephemeral base key pair (`ekA` of type `ECKeyPair`),
the generator state passed into `initiate` (`r₁` in $`\mathrm{Rand}`), her constructed
initiator parameters (`params` of type `InitiatorParameters`), the returned agreement
(`agreement` of type `InitiatorAgreement`), and the final generator state (`r'` in
$`\mathrm{Rand}`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.BobView -docstrings -comments
Bob's view (`BobView`) collects the output of a successful `bobStep`: his constructed recipient
parameters (`params` of type `RecipientParameters`) and his returned handshake keys (`keys` of
type `HandshakeKeys`).
:::
::::

## Hypotheses

The contracts and proofs below speak of three functions of RFC 7748, as upstream
`dalek-cryptography/curve25519-dalek` defines them in Lean. A curve25519 key is 32 bytes, read as a little-endian number. _Clamping_
(`decodeScalar25519`, RFC 7748 §5) clears bits 0, 1, 2 and 255 of that number and sets bit 254, so a
clamped scalar is a multiple of 8 at least $`2^{254}` and below $`2^{255}`. The function
$`\mathrm{X25519}(k, u)` (RFC 7748 §5) clamps the scalar bytes $`k`, reads the bytes $`u` as a
little-endian number with bit 255 cleared, reduces that number modulo $`p = 2^{255} - 19`, runs the
Montgomery ladder with the clamped scalar on this u-coordinate, and returns the resulting
u-coordinate as 32 bytes. If the reduced number is the u-coordinate of a point of the Montgomery
curve, the result is the u-coordinate of the clamped scalar times that point. Otherwise it is the
u-coordinate of a point of the quadratic twist of the curve (RFC 7748 §7), and the result is the
u-coordinate of the clamped scalar times that point of the twist. The base point has u-coordinate
$`9`, so the public key of a private key $`a` is $`\mathrm{X25519}(a, 9)`, the u-coordinate of the
clamped scalar times the base point, and two parties with private keys $`a` and $`b` both compute
$`\mathrm{X25519}(a, \mathrm{X25519}(b, 9)) = \mathrm{X25519}(b, \mathrm{X25519}(a, 9))` (RFC 7748
§6.1). The _torsion check_ asks whether a public key lies in the subgroup generated by the base
point. It maps the u-coordinate to a point $`P` of the birationally equivalent twisted Edwards
curve (RFC 7748 §4.1). If the map gives no point, as for $`u = -1`, the check returns `false`.
Otherwise it tests whether $`L \cdot P` is the identity, where $`L` is the prime order of the base
point (RFC 8032 §5.1).

The Rust functions behind these steps belong to two crates outside libsignal: `curve25519-dalek`
5.0.0 and `x25519-dalek` 3.0.0. Core's `PrivateKey::public_key`, `KeyPair::generate`,
`PrivateKey::calculate_agreement`, and `PublicKey::is_torsion_free` are extracted with their bodies
and call them. The four `curve25519-dalek` declarations (`clamp_integer`, `EdwardsPoint`,
`MontgomeryPoint::to_edwards`, and `EdwardsPoint::is_torsion_free`) are bound to upstream
`dalek-cryptography/curve25519-dalek`'s extracted Lean definitions on its serial `64bit-tables`
backend, and their properties are proved from upstream's theorems rather than assumed. The
`x25519-dalek` 3.0.0 items remain opaque under the two contracts below, which connect Aeneas
32-byte arrays to upstream's byte vectors through `Array.toVector` and `Array.ofVector`.

::::definition "pqxdh_curve_bytes" (lean := "Protocols.PQXDH.montgomeryToEdwards")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.montgomeryToEdwards -docstrings -comments
Let $`u` be 32 bytes and $`s` a natural number (the sign). The map `montgomeryToEdwards u s` states
what curve25519-dalek's `MontgomeryPoint::to_edwards` computes. It reads $`u` as a u-coordinate
$`v` (with bit 255 cleared). If $`v = -1`, it returns no point. Otherwise it maps $`v` to
$`y = (v - 1)/(v + 1)` (RFC 7748 §4.1), sets bit 255 of the 32-byte encoding of $`y` to the low
bit of $`s`, and decodes the result as a point of the twisted Edwards curve with upstream's lenient
decoder (`decodeLenientNat`). Like curve25519-dalek's decoder, and unlike RFC 8032 §5.1.3, that
decoder accepts the x-coordinate $`0` with sign bit 1 and returns the same point as with sign bit 0.
:::
::::

Recall that clamping reads 32 bytes as a little-endian number, clears its bits 0, 1, 2 and 255,
and sets its bit 254.

::::definition "pqxdh_clamp_integer_contract" (lean := "Protocols.PQXDH.ClampIntegerContract")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.ClampIntegerContract -docstrings -comments
The proposition `ClampIntegerContract` states that, for every 32-byte array $`b`, curve25519-dalek's
`clamp_integer` terminates without panicking on $`b` and returns the array whose bytes are the 32
little-endian bytes of the clamped value of $`b` (`decodeScalar25519` of `b.toVector`, encoded by
`encodeLittleEndian` and turned back into an array by `Array.ofVector`). Because `clamp_integer` is
bound to upstream `dalek-cryptography/curve25519-dalek`, `clampIntegerContract` proves this
proposition unconditionally from upstream's `clamp_integer_spec` using only Lean's three standard
axioms; it is no longer a hypothesis of the three extracted-code theorems.
:::
::::

Recall that $`\mathrm{X25519}(k, u)` clamps the scalar bytes $`k` and runs the Montgomery ladder
with the clamped scalar on the u-coordinate that the bytes $`u` encode, and that $`9` is the
u-coordinate of the base point. So $`\mathrm{X25519}(k, 9)` is the u-coordinate of the clamped
scalar times the base point.

::::definition "pqxdh_x25519_secret_contract" (lean := "Protocols.PQXDH.X25519SecretContract")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.X25519SecretContract -docstrings -comments
The contract `X25519SecretContract` holds if two things hold for x25519-dalek's secret keys
(`StaticSecret`) and public keys (`PublicKey`). First, for every 32-byte array $`x`, building a
secret from $`x` (`From<[u8; 32]> for StaticSecret`) terminates without panicking and returns a
secret whose bytes (`StaticSecret::to_bytes`) are $`x`. Second, for every secret $`s`, its bytes
are some array $`x`, deriving its public key (`From<&StaticSecret> for PublicKey`) returns a key
$`\mathit{pk}`, and the bytes of $`\mathit{pk}` (`PublicKey::as_bytes`) are
$`\mathrm{X25519}(x, 9)`. Each of these calls terminates without panicking. Here $`x` and the
bytes of $`\mathit{pk}` pass through `Array.toVector` and `Array.ofVector`, and $`9` is encoded with
`encodeUCoordinate`.
:::
::::

Recall that two parties with private keys $`a` and $`b` and public keys $`A` and $`B` agree on
$`\mathrm{X25519}(a, B) = \mathrm{X25519}(b, A)`.

::::definition "pqxdh_x25519_agreement_contract" (lean := "Protocols.PQXDH.X25519AgreementContract")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.X25519AgreementContract -docstrings -comments
The contract `X25519AgreementContract` holds if two things hold. First, for every 32-byte array
$`b`, building an x25519-dalek public key from $`b` (`From<[u8; 32]> for PublicKey`) terminates
without panicking and returns a key whose bytes (`PublicKey::as_bytes`) are $`b`. Second, for every
secret $`s` with bytes $`x` and every public key $`\mathit{pk}` with bytes $`b`, Diffie-Hellman
agreement (`StaticSecret::diffie_hellman`) of $`s` and $`\mathit{pk}` terminates without panicking
and returns a shared secret whose bytes (`SharedSecret::as_bytes`) are $`\mathrm{X25519}(x, b)`,
read through `Array.toVector` and `Array.ofVector`.
:::
::::

The torsion check (`PublicKey::is_torsion_free`) maps a public key's u-coordinate to a point $`P`
of the Edwards curve (`MontgomeryPoint::to_edwards`) and tests whether $`L \cdot P` is the identity
(`EdwardsPoint::is_torsion_free`), where $`L` is the prime order of the base point. Because both
functions and `EdwardsPoint` are bound to upstream `dalek-cryptography/curve25519-dalek`'s serial
`64bit-tables` definitions, `Protocols/PQXDH/Torsion.lean` proves `TorsionFreeTotal`, which says
that the torsion check returns a Boolean without panicking on every public key, with no hypothesis
(`torsionFreeTotal`). The proof uses upstream's `to_edwards_spec` and `is_torsion_free_spec`
directly. It needs only that `to_edwards` returns either no point or a point on the curve with
bounded limbs, not which point, so it does not use the Edwards map `montgomeryToEdwards`. None of
the three extracted-code theorems uses `TorsionFreeTotal`.

The two statements below are not premises of the three extracted-code theorems. Helper lemmas
such as `code_requirements` take them as premises, and the proofs of the three theorems derive
them from the two x25519-dalek contracts above ({bpref "pqxdh_curve_contracts_proved"}[]).

::::definition "pqxdh_curve_contracts" (lean := "Protocols.PQXDH.AgreementDerived, Protocols.PQXDH.DerivedCanonical") (uses := "pqxdh_type_abbrevs, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AgreementDerived -docstrings -comments
The contract `AgreementDerived` holds if, for any two curve25519 private keys whose public keys
are derived without error by `curve.PrivateKey.public_key`, Diffie-Hellman agreement
(`curve.PrivateKey.calculate_agreement`) in both directions terminates without panicking and
returns the same 32-byte slice without error.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.DerivedCanonical -docstrings -comments
The contract `DerivedCanonical` holds if every curve25519 public key derived without error by
`curve.PrivateKey.public_key` passes the canonicality check
`libsignal_core.curve.PublicKey.is_canonical` without panicking (returns `true`).
:::
::::

Recall that the public key of a private key $`a` has the bytes $`\mathrm{X25519}(a, 9)`, that the
Edwards map `montgomeryToEdwards` states what `MontgomeryPoint::to_edwards` computes
({bpref "pqxdh_curve_bytes"}[]), and that $`L` is the prime order of the base point. The
canonicality check `is_canonical` asks for two things: the torsion check returns `true`, and the
range check `scalar_is_in_range` accepts the bytes, which holds when their little-endian value is
below $`p = 2^{255} - 19`. The two statements above follow from the two x25519-dalek contracts.

::::theorem "pqxdh_curve_contracts_proved" (lean := "Protocols.PQXDH.agreementDerived_of_contracts, Protocols.PQXDH.derivedCanonical_of_contracts") (uses := "pqxdh_curve_bytes, pqxdh_x25519_secret_contract, pqxdh_x25519_agreement_contract, pqxdh_curve_contracts")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.agreementDerived_of_contracts -docstrings -comments
Suppose that `X25519SecretContract` holds: an x25519-dalek secret built from the bytes $`x` keeps
them, and its derived public key has the bytes $`\mathrm{X25519}(x, 9)`. Suppose also that
`X25519AgreementContract` holds: an x25519-dalek public key built from the bytes $`b` keeps them,
and agreement of a secret with bytes $`x` and that key returns the bytes $`\mathrm{X25519}(x, b)`.
Then `AgreementDerived` holds (`agreementDerived_of_contracts`): for any two curve25519 private
keys whose public keys `curve.PrivateKey.public_key` derives without error, agreement
(`curve.PrivateKey.calculate_agreement`) in both directions terminates without panicking and
returns the same 32-byte slice without error. If $`c_1` and $`c_2` are the clamped bytes of the
two private keys, the two directions compute $`\mathrm{X25519}(c_1, \mathrm{X25519}(c_2, 9))` and
$`\mathrm{X25519}(c_2, \mathrm{X25519}(c_1, 9))`. These are equal and are not the encoding of
$`0`, so neither direction returns `InvalidKeyAgreement`. This proof does not use the Edwards map.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.derivedCanonical_of_contracts -docstrings -comments
Suppose that `X25519SecretContract` holds. Then `DerivedCanonical` holds
(`derivedCanonical_of_contracts`): every curve25519 public key that `curve.PrivateKey.public_key`
derives without error passes the canonicality check `libsignal_core.curve.PublicKey.is_canonical`
without panicking (returns `true`). Such a key has the bytes $`\mathrm{X25519}(c, 9)`, where $`c`
is the clamped private key. The Edwards map `montgomeryToEdwards` with sign $`0` takes these bytes
to a point $`P` with $`L \cdot P` the identity, so by upstream's `to_edwards_spec` and
`is_torsion_free_spec` the torsion check returns `true`. The little-endian value of the bytes is
below $`p`, so the range check accepts them. Of the two statements, only this one goes through the
Edwards map.
:::
::::

Libsignal's extracted Kyber-1024 wrappers (`kem::kyber1024::Parameters`) call six opaque functions
of `libcrux-ml-kem` 0.0.10, the external ML-KEM library, using its pre-standard `kyber1024` module.
Those functions act on three opaque types: 1568-byte public keys (`MlKemPublicKey`), 3168-byte
private keys (`MlKemPrivateKey`), and 1568-byte ciphertexts (`MlKemCiphertext`). Two result layers
appear in the three `try_from` contracts below. An outer `.ok` in Aeneas's `Result` means that
the call terminates without panicking or diverging. An inner `.Ok` or `.Err ()` in Rust's
`core.result.Result` is the value or error that the Rust function returns. The encapsulation and
decapsulation functions have no Rust `Result`, so only the outer `.ok` appears.

::::definition "pqxdh_libcrux_contracts" (lean := "Protocols.PQXDH.LibcruxPublicKeyTryFrom, Protocols.PQXDH.LibcruxPrivateKeyTryFrom, Protocols.PQXDH.LibcruxCiphertextTryFrom, Protocols.PQXDH.LibcruxCiphertextAsRef, Protocols.PQXDH.LibcruxKyberEncapsTotal, Protocols.PQXDH.LibcruxKyberDecapsTotal")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.LibcruxPublicKeyTryFrom -docstrings -comments
The contract `LibcruxPublicKeyTryFrom` holds if, on every byte slice (`Slice U8`),
`MlKemPublicKey`'s `try_from` terminates without panicking or diverging, returns a 1568-byte
public key (`Ok`) when the slice has 1568 bytes, and returns an error (`Err ()`) on any other
length.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.LibcruxPrivateKeyTryFrom -docstrings -comments
The contract `LibcruxPrivateKeyTryFrom` holds if, on every byte slice (`Slice U8`),
`MlKemPrivateKey`'s `try_from` terminates without panicking or diverging, returns a 3168-byte
private key (`Ok`) when the slice has 3168 bytes, and returns an error (`Err ()`) on any other
length.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.LibcruxCiphertextTryFrom -docstrings -comments
The contract `LibcruxCiphertextTryFrom` holds if, on every byte slice (`Slice U8`),
`MlKemCiphertext`'s `try_from` terminates without panicking or diverging, returns a 1568-byte
ciphertext (`Ok`) when the slice has 1568 bytes, and returns an error (`Err ()`) on any other
length.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.LibcruxCiphertextAsRef -docstrings -comments
The contract `LibcruxCiphertextAsRef` holds if, on every 1568-byte libcrux ciphertext
(`MlKemCiphertext`), `as_ref` terminates without panicking or diverging and returns a slice of
1568 bytes. The contract constrains only that length. It does not state that `as_ref` and
`try_from` are inverses.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.LibcruxKyberEncapsTotal -docstrings -comments
The contract `LibcruxKyberEncapsTotal` holds if, on every 1568-byte public key of libcrux
(`MlKemPublicKey`) and every 32-byte array of randomness (`Array U8 32#usize`),
`libcrux_ml_kem.mlkem1024.kyber.encapsulate` terminates without panicking or diverging and returns
a ciphertext and a 32-byte shared secret. The contract says nothing about the returned values.
Termination rests on an unbounded sampling loop in `libcrux-ml-kem` 0.0.10.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.LibcruxKyberDecapsTotal -docstrings -comments
The contract `LibcruxKyberDecapsTotal` holds if, on every 3168-byte private key of libcrux
(`MlKemPrivateKey`) and every 1568-byte ciphertext (`MlKemCiphertext`),
`libcrux_ml_kem.mlkem1024.kyber.decapsulate` terminates without panicking or diverging and returns
a 32-byte shared secret. On a mismatched ciphertext, implicit rejection returns a pseudorandom
secret instead of an error. The contract says nothing about which secret is returned, and
termination rests on the same unbounded sampling loop as encapsulation.
:::
::::

The three contracts below constrain libsignal's extracted Kyber-1024 wrappers
(`kem::kyber1024::Parameters`). None of them is a premise of the three extracted-code theorems.
The lemmas in `Protocols/PQXDH/Correctness/KyberWrappers.lean` prove all three from the
`libcrux-ml-kem` 0.0.10 contracts ({bpref "pqxdh_libcrux_contracts"}[]). The three theorems derive
`KyberEncapsBackend` and `KyberDecaps` inside their proofs and do not use `KyberEncapsBadLength`.
Other lemmas (`code_requirements`, `callerReturnsKeys_extracted`, and
`callerJointKeyAgreement_extracted`) still take `KyberEncapsBackend` and `KyberDecaps` as
premises. `CoreContracts` (a bundle of seven contracts used by other correctness and security
statements outside this chapter) still holds all three wrapper contracts as fields.

::::definition "pqxdh_kyber_wrapper_contracts" (lean := "Protocols.PQXDH.KyberEncapsBadLength, Protocols.PQXDH.KyberEncapsBackend, Protocols.PQXDH.KyberDecaps") (uses := "pqxdh_libcrux_contracts, pqxdh_rng_total, pqxdh_handwritten_external_models")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberEncapsBadLength -docstrings -comments
The contract `KyberEncapsBadLength` holds if, for every generator state type with a `CryptoRng`
instance and every Kyber public key material whose length is not 1568 bytes, libsignal's extracted
Kyber-1024 encapsulation wrapper terminates without panicking, rejects the key (`Err ()`), and
leaves the generator state unchanged. This contract is not a premise of the three theorems, and
their proofs do not use it. The lemma `kyberEncapsBadLength_of_libcrux` proves it from the error
direction of `LibcruxPublicKeyTryFrom` ({bpref "pqxdh_libcrux_contracts"}[]).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberEncapsBackend -docstrings -comments
The contract `KyberEncapsBackend` holds if, for every generator state type with a `CryptoRng`
instance whose `RngCore` view is total on a domain $`\mathrm{Dom}`
({bpref "pqxdh_rng_total"}[]), libsignal's extracted Kyber-1024 encapsulation wrapper on a
1568-byte public key material from any state in $`\mathrm{Dom}` terminates without panicking and
returns a 32-byte shared secret and a 1568-byte ciphertext without error, together with a state in
$`\mathrm{Dom}`. This contract is not a premise of the three theorems. Each theorem derives it
inside its proof by `kyberEncapsBackend_of_libcrux` from `LibcruxPublicKeyTryFrom`,
`LibcruxKyberEncapsTotal`, and `LibcruxCiphertextAsRef` ({bpref "pqxdh_libcrux_contracts"}[]).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.KyberDecaps -docstrings -comments
The contract `KyberDecaps` holds if, on every Kyber secret key material and ciphertext slice,
libsignal's extracted Kyber-1024 decapsulation wrapper terminates without panicking and returns
`BadKeyLength` if the secret key does not have 3168 bytes, returns `BadCiphertext` if the secret
key has 3168 bytes and the ciphertext does not have 1568 bytes, and otherwise returns a 32-byte
shared secret without error. This contract is not a premise of the three theorems. Each theorem
derives it inside its proof by `kyberDecaps_of_libcrux` from `LibcruxPrivateKeyTryFrom`,
`LibcruxCiphertextTryFrom`, and `LibcruxKyberDecapsTotal` ({bpref "pqxdh_libcrux_contracts"}[]).
:::
::::

`IdentityKey.is_same_account` returns `false` on distinct keys and otherwise compares service IDs if
both addresses parse. When two identity keys are equal, the account check converts each protocol
address name from a `String` to a `&str` and parses it as a service ID with
`uuid.parser.Uuid.try_parse` from `uuid` 1.23.4. Because the parser has no Lean body, and because a
Lean `String` has no length bound whereas an Aeneas `&str` (`Str`, a byte slice) holds at most
`Usize.max` bytes, the three extracted-code theorems take the two premises below.

::::definition "pqxdh_account_check_contracts" (lean := "Protocols.PQXDH.UuidTryParseTotal, Protocols.PQXDH.AddressFitsInMemory")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.UuidTryParseTotal -docstrings -comments
The contract `UuidTryParseTotal` holds if UUID parsing (`uuid.parser.Uuid.try_parse`, from `uuid`
1.23.4) terminates without panicking or diverging on every string slice (`Str`) and returns either
a parsed UUID (`uuid.Uuid`) or a parse error (`uuid.error.Error`). The contract says nothing about
which UUID or error is returned.
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.AddressFitsInMemory -docstrings -comments
Let `a` be a protocol address (`libsignal_core.address.ProtocolAddress`). The input premise
`AddressFitsInMemory a` holds if the name string `a.name` has at most `Usize.max` UTF-8 bytes
(`a.name.utf8ByteSize ≤ Usize.max`). The bound counts UTF-8 bytes rather than characters and is
non-strict (`≤`). Every Rust `String` satisfies this bound.
:::
::::

From `UuidTryParseTotal` and `AddressFitsInMemory` on both protocol addresses,
`isSameAccount_returns` (`Protocols/PQXDH/Correctness/AccountCheck.lean`, which restates
`IdentityKey.is_same_account_returns` in
`rust/Libsignal/Proofs/Protocol/IdentityKey/IsSameAccount.lean`) proves that
`IdentityKey.is_same_account` terminates without panicking and returns a Boolean on all identity
keys. Each of the three extracted-code theorems calls `isSameAccount_returns` twice inside its
proof, once in Alice-to-Bob order and once in Bob-to-Alice order. The check can still return
either Boolean.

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
derived without error from that private key by `curve.PrivateKey.public_key`.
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
`X25519SecretContract` ({bpref "pqxdh_x25519_secret_contract"}[]) together with
`clampIntegerContract` ({bpref "pqxdh_clamp_integer_contract"}[]). The three extracted-code
theorems take `X25519SecretContract` and derive `GenerateTotal` in their proofs. Other statements,
such as the wrapper agreement lemmas, still take `GenerateTotal` as a hypothesis.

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

In `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`, `hkdfSha256Contract_of_rfc` derives
`HkdfSha256Contract H` from the general RFC 5869 contract ({bpref "pqxdh_hkdf_rfc_contract"}[],
`HkdfSha256RfcContract H`, "Session set-up").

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
Let $`O` be an oracle specification ({bpref "oracle_spec"}[], chapter 2) and let $`\alpha` be
an output type. `RustOracleComp O α` abbreviates `ExceptT Fault (OracleComp O) α`: an oracle
computation ({bpref "oracle_comp"}[]) that can also stop with a fault (`Fault`: a panic that
carries an Aeneas error, or divergence).
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.rustRuntime -docstrings -comments
The Rust runtime $`R_{\mathrm{rust}}` (`rustRuntime`) equips `RustOracleComp unifSpec` with its
native output distribution ({bpref "prob_comp_runtime"}[], {bpref "eval_dist"}[], chapter 2),
in which faults contribute missing probability mass. It lifts probabilistic computations from
`ProbComp` ({bpref "prob_comp"}[]) without faults.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.Fault -docstrings -comments
`Fault` represents how extracted Rust code can fail to return a value. It has two constructors:
`panic e` for an Aeneas error `e`, and `divergence` for non-termination.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.instMeasurableSpaceFault -docstrings -comments
`instMeasurableSpaceFault` equips `Fault` with the discrete $`\sigma`-algebra needed for the
`ExceptT` output measure.
:::
:::LibsignalVerifyBlueprint.pair Protocols.Realization.liftResult -docstrings -comments
Given an Aeneas computation in `Result`, `liftResult` lifts it into `RustOracleComp`: returned
values (including protocol errors) become `pure`, a panic `.fail e` becomes
`throw (Fault.panic e)`, and divergence `.div` becomes `RustOracleComp.div`.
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
Given a sampleable element type $`\alpha` and a length $`n`,
`instSampleableTypeArray_protocols` lifts uniform sampling along `arrayEquivVector` to
fixed-length Aeneas arrays (`Aeneas.Std.Array α n`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.arrayEquivVector -docstrings -comments
Given a type $`\alpha` and a length $`n`, `arrayEquivVector` constructs the bijection between
vectors of length `n.val` (`List.Vector α n.val`) and fixed-length Aeneas arrays
(`Aeneas.Std.Array α n`).
:::
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.instSampleableTypeU8_protocols -docstrings -comments
`instSampleableTypeU8_protocols` equips 8-bit bytes (`Aeneas.Std.U8`) with uniform sampling
through their bijection with `BitVec 8`.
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
These abbreviations name the extracted byte and key types used throughout the code sections:

* Fixed-length bytes: `Bytes n` denotes the Aeneas byte array `Aeneas.Std.Array Aeneas.Std.U8 n`,
  and `Key` denotes `Bytes 32#usize` (a 32-byte derived key).
* Curve25519 keys: `ECPub`, `ECPriv`, and `ECKeyPair` denote `libsignal_core.curve.PublicKey`,
  `PrivateKey`, and `KeyPair`. `IdKey` and `IdKeyPair` denote `identity_key.IdentityKey` and
  `IdentityKeyPair`.
* Kyber keys: `PQPub`, `PQPriv`, and `PQKeyPair` denote `kem.Key kem.Public`,
  `kem.Key kem.Secret`, and `kem.KeyPair`.
* Handshake outputs: `HandshakeKeys` denotes `pqxdh.HandshakeKeys` (the derived root, chain,
  and post-quantum ratchet keys), and `InitiatorAgreement` denotes `pqxdh.InitiatorAgreement`
  (Alice's handshake keys paired with the serialized KEM ciphertext).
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
These three structures are hand-written models of Rust's random-number-generator traits for
extraction. Given a generator state type `Self`, `rand_core_1.RngCore Self` supplies the
state-passing operations `next_u32`, `next_u64`, and `fill_bytes` in Aeneas's `Result`. Both
`rand_core_1.CryptoRng` and `rand.rng.Rng` wrap an `RngCore` parent instance.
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
`BoxSlice.Insts.CoreCloneClone.clone` is a hand-written model of Rust's `Clone` implementation
for boxed slices (`Box<[T]>`). It clones slice elements in order from first to last through the
private helper `BoxSlice.cloneElems` (which stops at the first failure) and rebuilds a slice of
equal length.
:::
::::

Under the same defining-module rule and reporting filter, `sessionSetup_returnsSessions` stops
at 138 unfiltered `Libsignal.*` boundary constants and yields 101 reported boundary
declarations. Compared with the 97 reported boundary declarations of `pqxdh_correct_extracted`,
it omits `libsignal_protocol.kem.KeyPublic.encapsulate`,
`libsignal_protocol.kem.KeySecret.decapsulate`, and `curve.KeyPair.generate`, and adds seven
declarations: the two generated start functions (`session_core.start_initiator_session` and
`session_core.start_responder_session`), four generated types (`spqr.Error`, `spqr.Params`,
`spqr.proto.pq_ratchet.Version`, and `state.session.SessionState`), and the bodyless axiom
`spqr.initial_state`. The other two statements reach `curve.KeyPair.generate` through the Kyber
bound after Alice's key generation (`KyberDeltaCorrectAfterGenerate`), which session set-up does
not take. The statement of `sessionSetup_returnsSessions` stops at the same six upstream
`dalek-cryptography/curve25519-dalek` declarations, and its proof uses the same upstream theorems
and extracted functions.

The theorems `pqxdh_correct_extracted`, `pqxdh_keyAgreement_correct_extracted`, and
`sessionSetup_returnsSessions` all stand on the generated code and hand-written declarations
above, and their contracts are assumed without proof. Their axiom lists contain 44 Rust items
without a Lean body (plus upstream's `RustAx.subtle`) for `pqxdh_correct_extracted` and
`pqxdh_keyAgreement_correct_extracted`, and 49 Rust items without a Lean body (plus
`RustAx.subtle`) for `sessionSetup_returnsSessions` (see "What theorems rest on"). Four items of
`curve25519-dalek` 5.0.0 (`EdwardsPoint`, `clamp_integer`, `MontgomeryPoint::to_edwards`, and
`EdwardsPoint::is_torsion_free`) left the axiom lists: they are now bound to upstream
`dalek-cryptography/curve25519-dalek`'s extracted Lean definitions on its serial `64bit-tables`
backend, and their properties are proved from upstream's Lean proofs rather than assumed under
contracts. Upstream's `RustAx.subtle` axiom entered through the `subtle` specifications used by the
proofs.

# From model to code

To transfer event probabilities from the abstract model to extracted Rust computations that can
fault, we relate a probabilistic computation with Rust faults (`RustOracleComp`,
{bpref "rust_runtime"}[]) to a model computation (`ProbComp`, {bpref "prob_comp"}[]) through the
fault-refinement relation below.

::::definition "fault_refines" (lean := "Protocols.Realization.Refines") (uses := "rust_runtime, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.Realization.Refines -docstrings -comments
Let $`\alpha` and $`\beta` be result types, let $`x` be a probabilistic computation with Rust
faults in $`\alpha` (`RustOracleComp unifSpec α`, {bpref "rust_runtime"}[]), let $`y` be a
probabilistic model computation in $`\beta` (`ProbComp β`, {bpref "prob_comp"}[]), and let $`R`
be a relation between $`\alpha` and $`\beta` (`α → β → Prop`). Fault refinement (`Refines x R y`)
holds when the relational triple `RelTriple x.run y` holds for the postcondition that requires
$`R(a, b)` whenever `x.run` returns a value `ok a` and puts no condition on $`b` whenever `x.run`
returns a fault (`error _`). Equivalently, there is a coupling of the output distributions of
`x.run` and $`y` (each with the discrete σ-algebra) under which this postcondition holds almost
surely.
:::
::::

The event-transfer lemma (`refines_event`) turns a fault refinement into probability bounds. When
a code event and a model event agree on related outputs, the model event probability is at most
the code event probability plus the fault probability (`rustRuntime.prFail`). When the fault
probability is $`0`, any lower bound from the model transfers to the code.

To apply the model theorems to the extracted code, three lemmas connect the code's parameters $`P`
and inputs $`I` to the model instance (`codeOps P`):

* `code_requirements` supplies all eight primitive requirements on `codeOps P` (first-message
  correctness uses the seven requirements other than decapsulation return,
  {bpref "pqxdhgen_decaps_returns"}[], `DecapsReturns`).
* `inputsRep_honest` shows that the model representation of $`I` satisfies the model's honesty
  condition ({bpref "pqxdhgen_honest"}[], `Honest`).
* `code_same_delta` transfers the extracted Kyber bound
  ({bpref "pqxdh_kyber_delta_correct_after_generate"}[]) to the model's KEM bound
  ({bpref "pqxdhgen_kem_delta_correct"}[]) with the same $`\delta`.

In `Protocols/PQXDH/Correctness.lean`, the extracted first-message theorem
({bpref "pqxdh_correct_extracted"}[], `pqxdh_correct_extracted`) transfers the model theorem
({bpref "pqxdhgen_correct"}[], `pqxdh_correct`) through `refines_event` using three private
lemmas: the delivery run refines the model's delivery run (`callerFirstMessageRun_refines`), the
delivery run has fault probability $`0` (`callerFirstMessageRun_noFault`), and the code and model
delivery events agree on related outputs (`callerFirstMessageRun_delivered_iff`). The extracted
key-agreement theorem ({bpref "pqxdh_key_agreement_correct_extracted"}[],
`pqxdh_keyAgreement_correct_extracted`) transfers both parts of the model's key-agreement theorem
({bpref "pqxdhgen_key_agreement_correct"}[], `honest_returnsKeys` and `honest_joint`) in the same
way, using honest-run refinement (`callerRun_refines`), zero fault probability
(`callerRun_noFault`), and the three bridge lemmas above.

# Session set-up

After the two entry points return keys, `session_core.start_initiator_session` and
`session_core.start_responder_session` set up the Double Ratchet
(`ratchet.initialize_initiator_session` on Alice's side and
`ratchet.initialize_recipient_session` on Bob's) and call the opaque function
`spqr::initial_state`. We write $`\mathsf{Exp}_{\mathrm{setup}}` for the session set-up
experiment ({bpref "pqxdh_session_setup_exp"}[], `sessionSetupExp`) on the extracted entry points
(`EntryPoints.extracted`). The theorem below replaces the 96-byte HKDF contract with the general
RFC 5869 contract ({bpref "pqxdh_hkdf_rfc_contract"}[], `HkdfSha256RfcContract`) and adds a
return contract on `spqr::initial_state` ({bpref "pqxdh_initial_state_contract"}[],
`InitialStateContract`).

::::definition "pqxdh_session_setup_exp" (lean := "Protocols.PQXDH.sessionSetupExp") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_caller_run_with, rust_runtime, pqxdh_caller_views, pqxdh_entry_points_extracted, pqxdh_honest_data_builders, pqxdh_type_abbrevs")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetupExp -docstrings -comments
Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`E` be handshake entry
points ({bpref "pqxdh_entry_points_extracted"}[]), let $`I` be fixed caller inputs
({bpref "pqxdh_caller_inputs"}[]), and let $`\mathrm{ts}_S` and $`\mathrm{ts}_K` be Bob's signed
and Kyber prekey timestamps. The session set-up experiment (`sessionSetupExp`, written
$`\mathsf{Exp}_{\mathrm{setup}}` when $`E` is `EntryPoints.extracted`) runs `callerRunWith`
({bpref "pqxdh_caller_run_with"}[]) on $`(P, E, I, \mathrm{ts}_S, \mathrm{ts}_K)`. Its
continuation discards Bob's view, calls `session_core.start_initiator_session` on Alice's
ephemeral base key pair `a.ekA` and generator state `a.r₁`, and calls
`session_core.start_responder_session` only if Alice's start returns `Ok`. Bob's start runs on
Alice's message (`honestMessage`) and Bob's input key pairs: his signed prekey pair (`spkB`), his
optional one-time prekey pair (`opkB`), and his drawn Kyber key pair `pq`. Those pairs agree with
the pairs decoded from Bob's prekey records when `spkB` and `opkB` are clamped
({bpref "pqxdh_ec_keypair_clamped"}[]) and `pq` has the Kyber-1024 shape
({bpref "pqxdh_pq_keypair_shape"}[]). Inside each start, a handshake error skips Double Ratchet
initialization. The experiment returns `true` if both start calls return `Ok`, and `false` if
`callerRunWith` returns `none` or either start returns an error. A Rust fault returns no Boolean.
:::
::::

::::definition "pqxdh_initial_state_contract" (lean := "Protocols.PQXDH.InitialStateContract")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.InitialStateContract -docstrings -comments
The SPQR initial-state contract (`InitialStateContract`) states that for every SPQR parameter
record `p` (`spqr.Params`) of version `V1` (`p.version = .V1`) whose authentication key satisfies
`p.auth_key.length + 32 ≤ Usize.max`, the opaque extracted function `spqr.initial_state p`
terminates without panicking and returns `Ok v` for some byte vector `v` (`alloc.vec.Vec U8`). It
puts no condition on the bytes of `v`.
:::
::::

::::definition "pqxdh_hkdf_rfc_contract" (lean := "libsignal_protocol.crypto.HkdfSha256RfcContract") (uses := "pqxdh_hkdf_contract, pqxdh_hkdf_rfc_okm")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.HkdfSha256RfcContract -docstrings -comments
Let $`H` be a MAC interface ({bpref "pqxdh_hkdf_contract"}[], `HmacSha256`). The general RFC 5869
contract (`HkdfSha256RfcContract H`) extends `HkdfSha256Contract H` to every optional salt and
every output buffer `out` of length $`L \le 255 \cdot 32 = 8{,}160`. Whenever the optional salt,
input keying material `ikm`, and `info` satisfy the SHA-256 length bounds (`HkdfSha256Domain`,
{bpref "pqxdh_hkdf_contract"}[]), calling `crypto.hkdf_sha256 salt ikm info out` terminates
without panicking, returns `Ok ()`, and returns a buffer `out'` of length $`L` whose bytes equal
the RFC 5869 output from $`H` ({bpref "pqxdh_hkdf_rfc_okm"}[],
`hkdfSha256Okm H (salt.map (·.val)) ikm.val info.val L`).
:::
::::

::::definition "pqxdh_hkdf_rfc_okm" (lean := "libsignal_protocol.crypto.hkdfSha256Okm, libsignal_protocol.crypto.hkdfExpand, libsignal_protocol.crypto.hkdfT") (uses := "pqxdh_hkdf_contract")
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfSha256Okm -docstrings -comments
Given a MAC interface $`H`, an optional salt `salt`, input keying material `ikm`, `info`, and an
output length $`L`, the total function `hkdfSha256Okm` runs HKDF-Extract (`hkdfExtract H salt ikm`,
{bpref "pqxdh_hkdf_contract"}[]) and passes the resulting 32-byte PRK to `hkdfExpand` for length
$`L`. The output matches RFC 5869 HKDF-SHA256 when `H.mac` is HMAC-SHA256, the input lengths
satisfy `HkdfSha256Domain`, and $`L \le 255 \cdot \mathrm{hashLen} = 8{,}160`. For every $`H`,
`salt`, `ikm`, and `info`, `hkdfSha256Okm_ninetySix` shows that `hkdfSha256Okm` at $`L = 96`
equals `hkdfSha256Okm96`.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfExpand -docstrings -comments
Given a MAC interface $`H`, a key `prk`, `info`, and an output length $`L`, the total function
`hkdfExpand` concatenates the blocks `hkdfT H prk info 1` through `hkdfT H prk info N`, where
$`N = \lceil L / 32 \rceil`, and takes the first $`L` bytes. When
$`L \le 255 \cdot \mathrm{hashLen} = 8{,}160` and `prk` has at least 32 bytes, the single-byte
counter does not wrap and the definition matches the RFC 5869 Section 2.3 expansion recurrence
relative to $`H`. This statement covers only the recurrence; Lean does not identify `H.mac` with
HMAC-SHA256.
:::
:::LibsignalVerifyBlueprint.pair libsignal_protocol.crypto.hkdfT -docstrings -comments
Given a MAC interface $`H`, a key `prk`, `info`, and a block index $`n`, `hkdfT` defines the
$`n`-th HKDF-Expand block $`T(n)`: $`T(0)` is empty, and $`T(i + 1)` applies `hkdfExpandBlock`
({bpref "pqxdh_hkdf_contract"}[]) to $`H`, `prk`, $`T(i)`, `info`, and the single counter byte
$`(i + 1) \bmod 256`.
:::
::::

Recall that $`\mathrm{X25519}(k, u)` (RFC 7748 §5) clamps the scalar bytes $`k` (it clears bits
0, 1, 2 and 255 of their little-endian value and sets bit 254). It reads the bytes $`u` as a
little-endian number with bit 255 cleared, reduces that number modulo $`p = 2^{255} - 19`, runs
the Montgomery ladder with the clamped scalar on this u-coordinate, and returns the resulting
u-coordinate as 32 bytes. The u-coordinate need not belong to a point of the Montgomery curve. It
can belong to a point of the quadratic twist of the curve (RFC 7748 §7), and the ladder runs all
the same. The torsion check of a public key maps its u-coordinate to a point of the Edwards curve.
If the map gives no point, as for $`u = -1`, the check returns `false`. Otherwise the check asks
whether $`L` times that point is the identity, where $`L` is the prime order of the base point
({bpref "pqxdh_curve_bytes"}[]).

::::theorem "pqxdh_session_setup_returns_sessions" (lean := "Protocols.PQXDH.sessionSetup_returnsSessions") (uses := "pqxdh_code_params, pqxdh_caller_inputs, pqxdh_entry_points_extracted, pqxdh_clamp_integer_contract, pqxdh_x25519_secret_contract, pqxdh_x25519_agreement_contract, pqxdh_curve_contracts, pqxdh_curve_contracts_proved, pqxdh_generate_total, pqxdh_libcrux_contracts, pqxdh_account_check_contracts, pqxdh_sign_total, pqxdh_sign_verify, pqxdh_hkdf_rfc_contract, pqxdh_pq_keypair_shape, pqxdh_rng_total, pqxdh_ec_keypair_valid, pqxdh_ec_keypair_clamped, pqxdh_initial_state_contract, pqxdh_session_setup_exp, rust_runtime, pqxdh_honest_data_builders, pqxdh_hkdf_contract, pqxdh_handwritten_external_models, pqxdh_type_abbrevs, prob_comp")
:::LibsignalVerifyBlueprint.pair Protocols.PQXDH.sessionSetup_returnsSessions (part := "signature") -docstrings -comments (layout := "pinned")
Let $`\mathrm{Rand}` be a set of generator states, let $`\mathcal{M}` and $`\mathcal{C}` be
plaintext and ciphertext spaces for the unused AEAD slot of $`P`, and let
$`\mathrm{Id}_{\mathrm{EC}}` and $`\mathrm{Id}_{\mathrm{KEM}}` be sets of curve25519 and Kyber
prekey identifiers. Let $`P` be external parameters ({bpref "pqxdh_code_params"}[]), let $`I` be
fixed caller inputs ({bpref "pqxdh_caller_inputs"}[]), and let $`\mathrm{ts}_S` and
$`\mathrm{ts}_K` be Bob's signed and Kyber prekey timestamps.

Let $`H` be an arbitrary MAC interface that maps pairs of byte strings to 32-byte tags
({bpref "pqxdh_hkdf_contract"}[]), and let $`\mathrm{Dom}` be an arbitrary predicate on
$`\mathrm{Rand}`. The theorem holds for every choice of $`H` and $`\mathrm{Dom}` that satisfies
the requirements below, where $`\mathrm{Dom}` marks the generator states drawn from `P.coins` and
preserved by both generator views. Suppose the following hold.

Contracts on the caller's generator, opaque leaves, and extracted helpers:

1. Both `RngCore` views of the caller's generator (`P.cryptoRngInst` and `P.rngInst`) are total
   on $`\mathrm{Dom}` ({bpref "pqxdh_rng_total"}[], `RngTotal`).
2. The two contracts on x25519-dalek 3.0.0 hold. A secret keeps its bytes $`x`, and the public key
   derived from it has the bytes $`\mathrm{X25519}(x, 9)` ({bpref "pqxdh_x25519_secret_contract"}[],
   `X25519SecretContract`). A public key keeps its bytes $`b`, and agreement of a secret with bytes
   $`x` and that key returns the bytes $`\mathrm{X25519}(x, b)`
   ({bpref "pqxdh_x25519_agreement_contract"}[], `X25519AgreementContract`). Clamping
   ({bpref "pqxdh_clamp_integer_contract"}[], `ClampIntegerContract`) and the torsion check
   (`to_edwards` and `is_torsion_free`) are proved from upstream
   `dalek-cryptography/curve25519-dalek` on its serial `64bit-tables` backend rather than taken as
   hypotheses. From these proofs and the two x25519-dalek contracts, the proof derives agreement on
   derived keys and canonical derived keys ({bpref "pqxdh_curve_contracts"}[],
   {bpref "pqxdh_curve_contracts_proved"}[]) and total key
   generation ({bpref "pqxdh_generate_total"}[]).
3. Under any generator total on a domain, curve25519 signing returns a 64-byte signature without
   panicking and preserves that domain ({bpref "pqxdh_sign_total"}[], `SignTotal`).
4. Every curve25519 signature returned by `calculate_signature` verifies without panicking under
   the derived public key ({bpref "pqxdh_sign_verify"}[], `SignVerify`).
5. On every optional salt and every output buffer of at most 8,160 bytes, with inputs within the
   SHA-256 length bounds, `crypto.hkdf_sha256` returns the RFC 5869 output from $`H` without
   panicking ({bpref "pqxdh_hkdf_rfc_contract"}[], `HkdfSha256RfcContract H`).
6. The six contracts on `libcrux-ml-kem` 0.0.10 hold ({bpref "pqxdh_libcrux_contracts"}[],
   `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
   `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal`).
7. UUID parsing in `uuid` 1.23.4 is total ({bpref "pqxdh_account_check_contracts"}[],
   `UuidTryParseTotal`).
8. On every version-`V1` SPQR parameter record whose authentication key length plus 32 is at most
   `Usize.max`, `spqr.initial_state` returns `Ok` of a byte vector without panicking
   ({bpref "pqxdh_initial_state_contract"}[], `InitialStateContract`).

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
* The name strings of Alice's and Bob's protocol addresses in $`I` (`c.addrA` and `c.addrB`) each
  have at most `Usize.max` UTF-8 bytes ({bpref "pqxdh_account_check_contracts"}[],
  `AddressFitsInMemory`).

Then, for $`\mathsf{Exp}_{\mathrm{setup}}` on $`(P, I, \mathrm{ts}_S, \mathrm{ts}_K)`,
$$`\Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{setup}} = \mathrm{true}] = 1.`
:::
::::

In Lean, the types $`\mathcal{M}`, $`\mathcal{C}`, $`\mathrm{Id}_{\mathrm{EC}}`, and
$`\mathrm{Id}_{\mathrm{KEM}}` are `Msg`, `C`, `IdC`, and `IdK`, the fixed caller inputs $`I` are
`c : CallerInputs`, and the timestamps $`\mathrm{ts}_S` and $`\mathrm{ts}_K` are `tsS` and `tsK`.
The runtime $`R_{\mathrm{rust}}` is `rustRuntime`, and the probability
$`\Pr_{R_{\mathrm{rust}}}[\mathsf{Exp}_{\mathrm{setup}} = \mathrm{true}]` is
`rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c tsS tsK) {true}`.

This theorem states only that both session set-ups return sessions with probability $`1`. It puts
no condition on the returned session states, and the experiment stops before the `async` stores
and Alice's later prekey-ID setters.

# What theorems rest on

The table below groups the hypotheses of the three extracted-code theorems by kind: first-message
correctness ({bpref "pqxdh_correct_extracted"}[], `pqxdh_correct_extracted`), key agreement
({bpref "pqxdh_key_agreement_correct_extracted"}[], `pqxdh_keyAgreement_correct_extracted`), and
session set-up ({bpref "pqxdh_session_setup_returns_sessions"}[], `sessionSetup_returnsSessions`).

:::table +header
*
  * Kind
  * Hypotheses
  * Role
*
  * Contracts
  * Two exact contracts on x25519-dalek 3.0.0: secret and public keys ({bpref "pqxdh_x25519_secret_contract"}[], `X25519SecretContract`) and agreement ({bpref "pqxdh_x25519_agreement_contract"}[], `X25519AgreementContract`); signing totality and verification ({bpref "pqxdh_sign_total"}[], `SignTotal`; {bpref "pqxdh_sign_verify"}[], `SignVerify`); 96-byte HKDF contract on $`H` ({bpref "pqxdh_hkdf_contract"}[], `HkdfSha256Contract H`, replaced by the general RFC 5869 contract {bpref "pqxdh_hkdf_rfc_contract"}[], `HkdfSha256RfcContract H`, in `sessionSetup_returnsSessions`); six `libcrux-ml-kem` 0.0.10 contracts on key and ciphertext conversions, ciphertext byte views, encapsulation, and decapsulation ({bpref "pqxdh_libcrux_contracts"}[], `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal`); UUID parsing totality for `uuid` 1.23.4 ({bpref "pqxdh_account_check_contracts"}[], `UuidTryParseTotal`); generator totality on $`\mathrm{Dom}` for both `RngCore` views ({bpref "pqxdh_rng_total"}[], `RngTotal`)
  * Opaque primitives (libsignal's own leaves and the outside crates `x25519-dalek` 3.0.0, `libcrux-ml-kem` 0.0.10, and `uuid` 1.23.4) and the caller's generator
*
  * Experiment premises
  * Kyber-1024 shape ({bpref "pqxdh_pq_keypair_shape"}[], `PQKeyPairShape`) on the support of Bob's Kyber key draw (`P.pqKeygen`); generator domain $`\mathrm{Dom}` on the support of the state draw (`P.coins`)
  * Supports of the two supplied distributions in $`P`
*
  * Honest data
  * Valid curve25519 key pairs ({bpref "pqxdh_ec_keypair_valid"}[], `ECKeyPairValid`) for Alice's and Bob's identity key pairs, Bob's signed prekey pair, and Bob's optional one-time prekey pair in $`I` (`ikA`, `ikB`, `spkB`, `opkB`); clamped private keys ({bpref "pqxdh_ec_keypair_clamped"}[], `ECKeyPairClamped`) for Bob's signed and optional one-time prekey pairs (`spkB`, `opkB`); message version in $`I` not equal to $`3` (`messageVersion ≠ 3`)
  * Fixed inputs in $`I` and prekey records that decode back to Bob's input key pairs
*
  * Address bounds
  * UTF-8 byte-length bound on Alice's and Bob's protocol address names in $`I` ({bpref "pqxdh_account_check_contracts"}[], `AddressFitsInMemory` on `c.addrA` and `c.addrB`)
  * Fixed address names in $`I`; together with `UuidTryParseTotal`, they prove that `IdentityKey.is_same_account` terminates without panicking and returns a Boolean in both directions
*
  * First-message AEAD
  * Perfect correctness of the supplied AEAD scheme in $`P` ({bpref "aead_perfectly_correct"}[], `AEAD.PerfectlyCorrect P.aead`; `pqxdh_correct_extracted` only)
  * Synthetic AEAD wrapper for Alice's first message
*
  * Kyber error
  * $`\delta`-correctness of the extracted Kyber KEM after Alice's key generation ({bpref "pqxdh_kyber_delta_correct_after_generate"}[], `KyberDeltaCorrectAfterGenerate`; `pqxdh_correct_extracted` and `pqxdh_keyAgreement_correct_extracted` only)
  * KEM correctness error bound $`\delta`
*
  * Session set-up
  * Return contract on `spqr::initial_state` ({bpref "pqxdh_initial_state_contract"}[], `InitialStateContract`; `sessionSetup_returnsSessions` only)
  * Opaque `spqr::initial_state` call in Double Ratchet initialization
:::

Beyond the hypotheses in the table, the proofs also rest on trusted hand-written Lean declarations
that are neither extracted nor proved against the Rust source, and on upstream
`dalek-cryptography/curve25519-dalek`'s `subtle` models (which introduce the `RustAx.subtle` axiom
in place of our former hand-written models of `Choice`, `From<Choice> for bool`, and
`ConstantTimeEq` for `u8` and `[T]`) and `core::option::Option` `Try`/`FromResidual` models. The
repository's ledger (`Protocols/LEDGER.md`, section "Hand models of Rust's standard library and
`subtle`") records checks by hand against cited Rust source lines for the remaining hand-written
models of Rust standard-library functions and `ConstantTimeEq for i32` (and against `uuid` 1.23.4
for the error type dropped by `Result::ok`). The same ledger section records
`core::slice::{split_first, split_first_chunk}` as checked against the results that the core
library documents. The ledger has no entries for the generator traits, the curve aliases, the
boxed-slice `Clone` model in "Hand-written models and aliases"
({bpref "pqxdh_handwritten_external_models"}[]), or the hand-written `uuid.Uuid` structure. The
ledger records no hand check against the Rust source for any of them. The two curve aliases rename
extracted `libsignal-core` definitions.

Two test files freeze the axiom closures of these statements, against named sets in
`ProtocolsTest/AxiomSets.lean` or with `#guard_msgs in #print axioms`. They do not restate the
statements:

* `ProtocolsTest/Models/PQXDHGen/CorrectnessAxioms.lean` checks model first-message correctness
  ({bpref "pqxdhgen_correct"}[], `pqxdh_correct`) against `standardAxioms` with `guard_axioms`,
  and model key agreement
  ({bpref "pqxdhgen_key_agreement_correct"}[], `pqxdh_keyAgreement_correct`) with
  `#guard_msgs in #print axioms`. Both closures contain only Lean's 3 standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
* `ProtocolsTest/PQXDH/CorrectnessAxioms.lean` checks extracted first-message correctness
  ({bpref "pqxdh_correct_extracted"}[], `pqxdh_correct_extracted`) against
  `subtleRecordCallerStepsAxioms` (48 axioms: the 3 standard axioms, upstream's `RustAx.subtle`,
  and 44 Rust items without a Lean body). It also checks the delivery run
  ({bpref "pqxdh_caller_first_message_run"}[], `callerFirstMessageRun`) and its Boolean experiment
  ({bpref "pqxdh_caller_first_message_exp"}[], `callerFirstMessageExp`) against
  `recordCallerRunAxioms` (33 axioms: the 3 standard axioms and 30 Rust items). It also checks
  extracted key agreement
  ({bpref "pqxdh_key_agreement_correct_extracted"}[], `pqxdh_keyAgreement_correct_extracted`)
  against `subtleRecordCallerStepsAxioms` (48 axioms: the 3 standard axioms, `RustAx.subtle`, and
  44 Rust items) and session set-up ({bpref "pqxdh_session_setup_returns_sessions"}[],
  `sessionSetup_returnsSessions`) against `subtleRecordSessionSetupAxioms` (53 axioms: the 3
  standard axioms, `RustAx.subtle`, and 49 Rust items) with `guard_axioms`.

Moving `curve25519-dalek` to upstream `dalek-cryptography/curve25519-dalek` removed the four
bodyless `curve25519_dalek.*` leaves (`EdwardsPoint`, `clamp_integer`,
`MontgomeryPoint::to_edwards`, and `EdwardsPoint::is_torsion_free`) from every closure, lowering
`recordCallerRunAxioms` from 34 to 33 and removing all four from the caller-steps and session
set-up sets; upstream's `RustAx.subtle` axiom entered the closures of the theorems whose proofs
use upstream's `subtle` specifications (`subtleRecordCallerStepsAxioms`: 48, down from 51;
`subtleRecordSessionSetupAxioms`: 53, down from 56). Earlier changes also reshaped these sets:
`PrivateKey::calculate_agreement` and `PublicKey::is_torsion_free` became extracted bodies calling
`x25519-dalek` 3.0.0 under `X25519AgreementContract` ({bpref "pqxdh_x25519_agreement_contract"}[])
and upstream `curve25519-dalek`; standard-library hand models replaced axioms without shrinking
the trusted base (among them `<str as ToOwned>::to_owned`, which panics on non-UTF-8 bytes); and
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` became extracted bodies resting on
the nine `libcrux-ml-kem` 0.0.10 axioms. A count of axioms alone therefore does not measure the
trusted base.

Because `#guard_msgs` checks Lean's printed output and `guard_axioms` compares the exact set of
axioms that Lean collects, the repository build fails on any difference. Both commands collect
every axiom reached through the elaborated statement and proof, including definition bodies. None
of `standardAxioms`, `recordCallerRunAxioms`, `subtleRecordCallerStepsAxioms`, or
`subtleRecordSessionSetupAxioms` contains `sorryAx`.

Eight of the 44 Rust items in `subtleRecordCallerStepsAxioms` are functions of libsignal's own code
(`Protocols/LEDGER.md`, section "Own code without a Lean body"; `Protocols/CONTRACTS.md`, section
9). The honest run calls three of them under contracts: `crypto::hkdf_sha256` (`HkdfSha256Contract`,
or `HkdfSha256RfcContract` in session set-up), `PrivateKey::calculate_signature` (`SignTotal` and
`SignVerify`), and `PublicKey::verify_signature_for_multipart_message` (`SignVerify`, through
`PublicKey::verify_signature`). `PrivateKey::calculate_agreement` and `PublicKey::is_torsion_free`
have extracted Lean bodies that call `x25519-dalek` (under the two x25519-dalek contracts) and
upstream `dalek-cryptography/curve25519-dalek`, from which the proofs derive `AgreementDerived` and
`DerivedCanonical` ({bpref "pqxdh_curve_contracts"}[]). Both
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` have extracted Lean bodies that
call the opaque `libcrux-ml-kem` 0.0.10 functions. The honest run never calls the other five own
functions, which carry no contract: `clear`, `encode_raw`, `encoded_len`, and `merge_field` of
`proto::storage::SessionStructure` (reached through the `prost::Message` instance in Bob's session
search), and `GenericSignedPreKey::deserialize` (reached only through the extracted prekey-record
dictionaries, alongside `AsRef::as_ref` from Rust's `core`). Both `KeyKind::key_length` methods of
`kem::Public` and `kem::Secret` have extracted Lean definitions; although the extracted decoder
can call `key_length`, neither appears in the axiom sets.

The XEdDSA signer and verifier are libsignal's own algorithm. The signing contracts
({bpref "pqxdh_sign_total"}[], `SignTotal`, and {bpref "pqxdh_sign_verify"}[], `SignVerify`)
assume that signing succeeds on the generator's domain and that matching signatures verify. Their
Rust bodies have no Lean proofs.

## What the theorems do not prove

The axiom checks show neither that the definitions express PQXDH nor that the hypotheses hold
together. In particular, the theorems of this chapter do not prove any of the following:

* Security against an adversary and per-key Kyber bounds: every statement covers one honest
  first-contact run on the fixed curve25519 inputs in $`I` (with either Boolean value for the
  same-account checks). Because each run draws a fresh Kyber key pair for Bob from `P.pqKeygen`
  (or `o.pqKeys` in the model), the $`1 - \delta` bound averages over that draw and gives no
  per-key bound for one fixed or reused last-resort Kyber key.
* The `async` callers in `rust/protocol/src/session.rs`: their call order, message delivery, store
  persistence, prekey consumption, and the later replay check of a last-resort Kyber prekey are
  outside the extracted synchronous steps.
* Production first-message encryption: the supplied AEAD scheme `P.aead` and the role assignment
  ({bpref "pqxdh_synthetic_aead_roles"}[], `syntheticAeadRoles`) form a synthetic wrapper.
  Production instead encrypts Alice's first message later under Double Ratchet and SPQR keys.
* Multi-session generator behaviour: the statements cover one honest session. On a run that
  reaches both callers, Bob draws a generator state from `P.coins` for each of his two prekey
  signatures ({bpref "pqxdh_signing_helpers"}[], `signBytes` and `signedKyberPrekey`), and Alice
  draws a state from `P.coins` for her step (three draws in all). By contrast, the Kyber
  correctness premise ({bpref "pqxdh_kyber_delta_correct_after_generate"}[],
  `KyberDeltaCorrectAfterGenerate`) draws one initial state per trial. Production's long-lived
  generator and correlations across sessions lie outside these results.
* A concrete Kyber failure bound: no proof yet relates a published failure bound of Kyber-1024 to
  the extracted KEM premise ({bpref "pqxdh_kyber_delta_correct_after_generate"}[],
  `KyberDeltaCorrectAfterGenerate`).
* Unclamped stored prekeys: a stored prekey record whose private bytes are not clamped (which
  libsignal accepts and clamps on decode) lies outside these statements.
* Unproved Rust leaves: the contracts on the opaque leaves, including `x25519-dalek` 3.0.0 and the
  XEdDSA signer and verifier, remain hypotheses.
* Upstream `curve25519-dalek` source and backend scope: the bindings for `clamp_integer`,
  `MontgomeryPoint::to_edwards`, `EdwardsPoint`, and `EdwardsPoint::is_torsion_free` link against
  upstream `dalek-cryptography/curve25519-dalek` commit `0040d7b0` on its serial `64bit-tables`
  backend, leaving two separate recorded scope gaps (`Protocols/LEDGER.md`): (a) a refactor
  difference in `src/backend/serial/u64/field.rs` (`square_limbs`, `SIXTEEN_P`/`p_times`) against
  crates.io `curve25519-dalek` 5.0.0, which closes when libsignal moves to `curve25519-dalek`
  5.1.0, and (b) a build on `x86_64` with the SIMD backend enabled can run `variable_base_mul`,
  which `is_torsion_free` calls, on the AVX2 or AVX-512 IFMA/VL path when the CPU supports it, and
  otherwise falls back to the serial path. The SIMD paths are assumed to give the same results as
  the serial `64bit-tables` code proved upstream. Moving to 5.1.0 closes (a) only.

The first two sections of this chapter cover the reported in-scope top-level declarations reached
from model first-message correctness ({bpref "pqxdhgen_correct"}[], `pqxdh_correct`) and extracted
first-message correctness ({bpref "pqxdh_correct_extracted"}[], `pqxdh_correct_extracted`) under
the defining-module rule (alongside the five definitions in chapters 2 and 3).
