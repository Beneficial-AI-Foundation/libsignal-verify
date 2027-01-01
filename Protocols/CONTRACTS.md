# Contract reviews

The PQXDH statements of the Full realization rest on contracts: named hypotheses about opaque leaves of
the extraction, or about extracted functions whose bodies call opaque leaves. `Protocols/LEDGER.md`
lists them. This file reviews the contracts that stay assumptions: what each one states, which Rust
code it stands for, why we believe it, what breaks if it is false, and what would discharge it. It
also reviews contracts that are now proved from others or from upstream `dalek-cryptography/curve25519-dalek`:
`GenerateTotal` (section 8), the four curve25519 contracts `AgreementDerived`, `AgreementTotal`,
`TorsionFreeTotal` and `DerivedCanonical` (section 7), `ClampIntegerContract` (section 10, proved
with no premise from upstream), and `HkdfSha256Contract`, from `HkdfSha256RfcContract` (section 1).
Section 17 records the removal of the former `EdwardsTorsionContract`: it was not proved itself, and
its two consumers, `TorsionFreeTotal` and `DerivedCanonical`, are now proved from upstream's theorems
for the points that the conversion produces. It also
reviews `InitialStateContract`, a proposed assumption on `spqr::initial_state` (section 12).
Sections 11, 13, 14 and 16 review the remaining premises of the three correctness statements
`pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted` and `sessionSetup_returnsSessions`
in `Protocols/PQXDH/Correctness.lean`: two contracts on x25519-dalek (`X25519SecretContract` and
`X25519AgreementContract`), six contracts on `libcrux-ml-kem`, a contract on `uuid`, and a premise on
the length of address names. Section 15 covers the Lean definition of `str::to_owned`, which
replaced the contract `ToOwnedTotal` (section 2).

## Scope and conventions

The file covers:

- the contracts in `Protocols/PQXDH/Contracts.lean`, with their fault-or-value forms where they exist;
- `HkdfSha256RfcContract` in `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`, and
  `HkdfSha256Contract` in the same file, which is proved from it;
- `KyberBridge` in `Protocols/PQXDH/Security/Defs.lean`, and `KyberDeltaCorrect` and
  `KyberDeltaCorrectAfterGenerate` in `Protocols/PQXDH/Kem.lean`;
- `InitialStateContract` in `Protocols/PQXDH/Correctness/SessionSetup.lean`, the assumption on
  `spqr::initial_state` that the session set-up statement takes as a hypothesis;
- `AddressFitsInMemory` in `Protocols/PQXDH/Defs.lean`, a premise on the inputs of the three
  correctness statements, and the definition of `Str.Insts.AllocBorrowToOwnedString.to_owned` in
  `rust/Libsignal/Translated/Protocol/FunsExternal.lean`, a hand model of `str::to_owned`;
- the opaque declarations of the extraction that the PQXDH statements of the Full realization reach.
  These are the axioms of the extraction among those that the `#guard_msgs` checks of
  `rust/Libsignal/Specs/Protocol/Pqxdh.lean`, `rust/Libsignal/Specs/Protocol/Kem.lean`,
  `ProtocolsTest/PQXDH/FullAxioms.lean` and `ProtocolsTest/PQXDH/SecurityAxioms.lean` print. The
  checks also print `propext`, `Classical.choice` and `Quot.sound`, and five checks print
  `sorryAx`: one in `ProtocolsTest/PQXDH/FullAxioms.lean` and four in
  `ProtocolsTest/PQXDH/SecurityAxioms.lean`. None of these comes from the extraction (section 9).
  The closures that `ProtocolsTest/PQXDH/SecurityAxioms.lean` prints also hold leaves of the
  callers, of `prost`, of `uuid`, of byte buffers and of the prekey records, such as
  `uuid.parser.Uuid.try_parse` and `prost.message.Message.decode.external`. The `guard_axioms` checks of
  `ProtocolsTest/PQXDH/CorrectnessAxioms.lean` name further leaves of the extraction in their sets,
  such as `spqr.initial_state`. This file reviews only `spqr.initial_state` among those further
  leaves (section 12).

The fault-or-value form of a contract says only what a call returns when it returns: each `*Partial`
definition in `Protocols/PQXDH/Contracts.lean` assumes that the call equals `.ok r` and constrains `r`,
so it allows a panic or non-termination. The total form says that the call returns, and what it
returns, under its own premises. A fault-or-value form does not always follow from its total form
(finding 1). `GenerateTotal` has no fault-or-value form (finding 6).
The two remaining contracts on x25519-dalek (`X25519SecretContract` and `X25519AgreementContract`)
and the now-proved `ClampIntegerContract` are stated in one form, as exact equations. What each
gives as a fault-or-value form is in sections 10, 11 and 16.

The security bounds of the Full realization are six reduction-form bounds and two ε-form
corollaries. The two bounds with the fault term, `uakeInitiator_secure_dh` and
`uakeInitiator_secure_kem`, count faults in `Pr[⊥]`. Their two `_total` corollaries
(`uakeInitiator_secure_dh_total` and `uakeInitiator_secure_kem_total`) drop that term, and the
headline theorems `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted` restate the
corollaries with their premises bundled in `ExtractedContracts` and `ExtractedKEMContracts`
(`Protocols/PQXDH/Security/Premises.lean`). Two ε-form corollaries in
`Protocols/PQXDH/Security.lean`, `pqxdh_secure_dh_eps_extracted` and
`pqxdh_secure_kem_eps_extracted`, follow from those headlines and take the same premise records
together with separate all-adversary `∀ B` premises bounding every adversary of each computational
game by a constant `ε`. Those `∀ B` premises quantify over unbounded adversaries and are distinct
from the extraction-boundary contract records (section 20). Among the UAKE statements, only the
two headlines and the two ε-form corollaries use the records. The code-side BAKE statements and
the FG KEM record also use them (section 20). The four unbundled bounds take each contract as a
separate hypothesis,
and so does the separate no-lost-mass theorem `fullExp_noLostMass`, which takes no
generator-freshness premise (no `CoinsDrawsFresh`) and no budget. Where this file says that the
`_total` corollaries take an extraction-boundary contract, `CoinsDrawsFresh`, `pqKeyShape` or
`addrFits`, the two headlines and the two ε-form corollaries take it through those records; the
fields are listed once in section 20. The adversary conditions stay explicit hypotheses wherever they appear:
the budget `A.Within β` in all eight bounds, `A.SendsFittingCodeMessages` in the six no-fault
bounds and in `fullExp_noLostMass`, and `β.ch.steps + β.po.steps + 1 < 2 ^ 768` in the four
KEM-route bounds.

Policies and modelling choices (`ECKeyPairValid`, `PQKeyPairShape`, `Adversary.SendsFittingMessages`,
`Adversary.SendsFittingCodeMessages`,
`P.coins`, `P.ecKeygen`, `P.pqKeygen`, the synthetic AEAD wrapper, the last-resort Kyber prekey,
`KyberPrekeyKind`) are not contracts, and neither are the limits of the model, such as the missing
corruption oracle. The ledger lists them, and this file does not review them.

Each review separates two kinds of evidence. "Checked here" means that we read the code or did the
arithmetic for this review. "From the source" means that we take the claim from the cited code or
document without checking it again.

Rust crates are at the versions that `Cargo.lock` pins: `hkdf` 0.13.0, `hmac` 0.13.0, `libcrux-ml-kem`
0.0.10, `rand` 0.9.4, `rand_core` 0.9.5, `curve25519-dalek` 5.0.0, `x25519-dalek` 3.0.0 and
`uuid` 1.23.4. A path in a crate, such as `src/lib.rs`, is relative to that crate's root.

The committed `rust/` tree is upstream libsignal. The extraction runs on a copy with the patches of
`translation-patches/` applied. The Lean docstrings and the extracted `Source:` comments cite line
numbers in that patched copy. This file cites the committed tree unless it says "patched".

## Findings

1. **Two parts of the fault-or-value forms do not follow from the total forms.** The first part of
   `SignaturePartial` and the part of `KyberPartial` for encapsulation on a 1568-byte key cannot be
   derived in Lean from the total forms: these parts quantify over every generator, while
   `SignTotal` and `KyberEncapsBackend` assume `RngTotal`, and the operations reach opaque leaves
   (for signing, SHA-512; for Kyber, the libcrux backend; section 13). Both parts
   are true of the Rust code, because array types fix the output sizes. They are therefore separate
   trusted claims, not consequences of the total forms. Every other part of the fault-or-value forms
   follows from a total form. Lean proves this for HKDF (`hkdfSha256Partial_of_contract`). For the
   other contracts no Lean lemma states these implications: this review checked them against the
   definitions. See sections 1, 4 and 7.
2. **Kyber termination is a claim about SHAKE128 on every seed.** `KyberEncapsBackend` and
   `KyberDecaps` state termination for every key of the right length. libcrux samples the public matrix
   in a loop with no bound, and its seed comes from the key, which the adversary chooses. For Kyber as
   specified, Barbosa and Schwabe prove that matrix sampling ends on every seed; the only property of
   Keccak-f[1600] they use is that it is a permutation of the 1600-bit state (*Kyber terminates*, IACR
   ePrint 2023/708, Section 3). Their proof is about the algorithm, and we know of no proof for
   libcrux's code. libcrux marks the sampling function `verification_status(lax)`. Section 4 applies
   their argument to libcrux's code. It is a possible discharge route, not a proof: this review checked
   its steps only for libcrux's portable backend, and not that libcrux's permutation is Keccak-f[1600].
   The contracts still trust termination. See section 4.
3. **No published δ reaches `KyberDeltaCorrect` or `KyberDeltaCorrectAfterGenerate` yet.** The
   published failure bound is for Kyber's own key generation and uniform coins. `KyberDeltaCorrect`
   bounds the failure mass over the ideal draws `P.pqKeygen` and `P.coins`, counting faults, protocol
   errors and mismatched secrets. Reusing a published δ needs a proof that this mass is at most δ, and
   no such proof is done. The contract does not need the draws to be production's (#75), nor
   termination on every key (section 4): only the failure mass on the ideal draws counts.
   `KyberDeltaCorrectAfterGenerate` bounds the same mass with encapsulation on the state that Core's
   `generate` returns. No premise describes the distribution of that state, and this contract cannot
   be derived in Lean from `KyberDeltaCorrect`. See section 6.
4. **The HKDF contracts describe a patched helper.** `crypto::hkdf_sha256` exists only in the patched
   copy. Its link to production is the translation patches that add it and route its callers through
   it, which we checked. See section 1.
5. **Stale citation.** The docstring of `RngTotal` cites `rand_core` 0.9.3. `Cargo.lock` pins 0.9.5.
   The cited lines are the same in both versions.
6. **Closed in the restated security bounds (historically, the fault bounds reached `generate` with
   no premise on it).** An earlier formulation of the fault bounds took `PartialContracts`, which
   included no fault-or-value form for Core's `curve.KeyPair.generate`. The restated code-side
   security bounds `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem`
   (`Protocols/PQXDH/Security/Full.lean`) no longer use `PartialContracts`: they take
   `X25519SecretContract`, `RngTotal` for both generator views on a domain containing
   `support P.coins`, and `CoinsDrawsFresh P (max 1 β.ch.challenges)`, which together cover
   `KeyPair::generate` and Alice's threaded generator across retries. See sections 8, 18, and 20.

## Summary

| Contract | Stands for | Discharge |
| --- | --- | --- |
| `HkdfSha256RfcContract` | `crypto::hkdf_sha256` (patched), `hkdf` 0.13.0, for every optional salt and every output of at most 8,160 bytes, on input lengths that keep every SHA-256 input below 2^61 bytes (`HkdfSha256Domain`) | a verified HMAC-SHA256 and HKDF, or an extraction of `hkdf`, `hmac` and `sha2`, with a proof that it meets the contract |
| `HkdfSha256Contract` | the same helper with no salt and 96 bytes of output, on the same input lengths | proved from `HkdfSha256RfcContract` (`hkdfSha256Contract_of_rfc`) |
| `RngTotal` | the caller's generator; production passes `UnwrapErr<OsRng>` | the caller's choice of generator; #84 for how the drawn states relate to it; an OS entropy failure stays outside any proof |
| `KyberEncapsBadLength`, `KyberEncapsBackend`, `KyberDecaps` | `kyber1024::Parameters`, whose `encapsulate` and `decapsulate` have extracted bodies that call libcrux `kyber1024` | proved from the six contracts on `libcrux-ml-kem` 0.0.10 (`kyberEncapsBadLength_of_libcrux`, `kyberEncapsBackend_of_libcrux`, `kyberDecaps_of_libcrux`; section 13); those contracts need a model of libcrux, and for termination a bound in libcrux, an assumption on SHAKE128, or the permutation argument of section 4 once all its steps are checked |
| `KyberBridge` | libcrux Kyber-1024 as an abstract KEM (retained from an earlier formulation; not a premise of the restated KEM-route security bounds) | a model of libcrux, with the Full-side security experiment for the coins; libsignal's `encapsulate` and `decapsulate` have extracted bodies (section 13) |
| `KyberDeltaCorrect`, `KyberDeltaCorrectAfterGenerate` | the decryption-failure probability of Kyber-1024, with encapsulation on a state from `P.coins` or on the state that `generate` returns | a proof that the failure mass on the ideal draws is at most δ, from the published analysis and a model of libcrux, over libsignal's extracted `encapsulate` and `decapsulate` (section 13); for the second, also a description of the state that `generate` returns (or `CoinsDrawsUniform` and `LibcruxKyberDeltaCorrect`, section 19) |
| `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal` (the three correctness statements and the restated code-side security bounds) | `TryFrom<&[u8]>` for the three key and ciphertext types, `AsRef<[u8]>` for the ciphertext, and `kyber1024::{encapsulate, decapsulate}` of `libcrux-ml-kem` 0.0.10 | a model or an extraction of the three conversions and `as_ref`; for the two functions, a model of libcrux's Kyber-1024 with a proof of termination (section 4) |
| `LibcruxCiphertextRoundTrip` (`decapsulate_of_exported`, the specialized `pqxdh_correct_extracted`, and the KEM-route code-side security bounds) | `TryFrom<&[u8]>` and `AsRef<[u8]>` of `MlKemCiphertext::<1568>` as inverse conversions, `libcrux-ml-kem` 0.0.10 | a model or an extraction of the two conversions (section 13) |
| `UuidTryParseTotal` (the three correctness statements, `fullExp_noLostMass`, the `_total` security corollaries, and the two headlines) | `Uuid::try_parse` of `uuid` 1.23.4 | an extraction of `uuid`'s parser, or a model of it with a proof that it returns |
| `AgreementDerived`, `AgreementTotal`, `TorsionFreeTotal`, `DerivedCanonical` | X25519 agreement and the torsion and canonicality checks of `rust/core/src/curve.rs`, extracted with their bodies, which call items of x25519-dalek that have no body and items of curve25519-dalek bound to upstream's translated definitions | `AgreementDerived` and `AgreementTotal` proved from `X25519SecretContract` and `X25519AgreementContract` (`agreementDerived_of_contracts`, `agreementTotal_of_contracts`); `TorsionFreeTotal` proved with no premise (`torsionFreeTotal`); `DerivedCanonical` proved from `X25519SecretContract` (`derivedCanonical_of_contracts`); section 7 |
| `SignTotal`, `SignVerify`, `VerifyTotal` | XEdDSA in `rust/core/src/curve.rs` and `rust/core/src/curve/curve25519.rs`, extracted with their bodies, which call the external SHA-512 helper `sha512_parts` and curve25519-dalek items bound to upstream's translated definitions | #76: proofs from the curve25519-dalek specifications and a contract on SHA-512 |
| `GenerateTotal` | `KeyPair::generate` of libsignal-core (`rust/core/src/curve.rs`), extracted with its body, which calls items of x25519-dalek that have no body and `clamp_integer`, bound to upstream's translated definition | proved from `X25519SecretContract` (`generateTotal_of_contracts`), using the proved `clampIntegerContract`; `RngTotal` is a premise inside `GenerateTotal` |
| `ClampIntegerContract` | `clamp_integer` of `curve25519-dalek` 5.0.0: the bytes of RFC 7748's `decodeScalar25519` (section 10) | proved with no premise from upstream's `clamp_integer_spec` (`clampIntegerContract`) |
| `X25519SecretContract` (the correctness statements and the restated code-side security bounds) | `StaticSecret`, `StaticSecret::to_bytes`, `PublicKey::from(&StaticSecret)` and `PublicKey::as_bytes` of `x25519-dalek` 3.0.0: the derived public key has the bytes `X25519(x, 9)` (section 11) | an extraction or a verification of `x25519-dalek` |
| `X25519AgreementContract` (the correctness statements and the restated code-side security bounds) | `PublicKey::from([u8; 32])`, `StaticSecret::diffie_hellman` and `SharedSecret::as_bytes` of `x25519-dalek` 3.0.0: agreement returns the bytes `X25519(x, b)` (section 16) | an extraction or a verification of `x25519-dalek` |
| `CoinsDrawsFresh`, `CoinsDrawsUniform` (the restated code-side security bounds) | OS generator (`rand_core::RngCore`) draws across up to `q` threaded attempts (`CoinsDrawsFresh`) and on one draw (`CoinsDrawsUniform`, proved from `CoinsDrawsFresh` for `q ≥ 1`; section 18) | no PRG or statistical-distance assumption discharges them: `CoinsDrawsFresh` states exact equality of the threaded and the ideal uniform schedule distributions, which is what gives `genFreshAdvantage = 0`, and `CoinsDrawsUniform` states exact uniformity of one draw, which gives only the one-draw transfers; a computational or approximate replacement would need separately proved non-zero terms in the bounds (section 18); for `OsRng`, exact uniformity is an idealization of the OS entropy source outside Lean |
| `LibcruxKyberDeltaCorrect` (the KEM-route code-side security bounds and the specialized `pqxdh_correct_extracted`) | decryption correctness of `libcrux-ml-kem` 0.0.10 Kyber-1024 on `P.pqKeygen` and uniform 32-byte encapsulation randomness (section 19) | a model or extraction of `libcrux-ml-kem` Kyber-1024 paired with a proof of its decryption-failure probability on `P.pqKeygen` |
| `InitialStateContract` (proposed assumption) | `spqr::initial_state` of SPQR 1.6.0, which both session set-up calls reach with version `V1`: it returns, with an inner `Ok`, for a parameter record of version `V1` whose authentication key has at most `Usize.max − 32` bytes | SPQR-verify's theorem `initial_state_spec_v1` (#102), with the source, types and toolchain of the extraction matched to it, and the protobuf, HKDF and HMAC assumptions of that theorem |

## 1. `HkdfSha256RfcContract` and `HkdfSha256Contract`

**Statement.** `HkdfSha256RfcContract H` in `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`.
For every optional salt, every input key material `ikm`, every `info` and every buffer `out` of at
most 255 · 32 = 8,160 bytes, where the salt, `ikm` and `info` satisfy `HkdfSha256Domain`, the call
`crypto.hkdf_sha256 salt ikm info out` returns `Ok(())` and a buffer of the same length. The buffer holds `hkdfSha256Okm H salt ikm info L`, where `L` is the
length of `out`: HKDF-Extract with the salt, followed by HKDF-Expand for `L` bytes (RFC 5869,
Sections 2.2 and 2.3), computed from the MAC interface `H`. A present salt, the empty one included,
is the HMAC key as given. An absent salt is `hkdfDefaultSalt`, 32 zero bytes. The contract does not
say that `H` is HMAC-SHA256.

`HkdfSha256Domain salt ikm info` bounds the input lengths: a present salt has fewer than 2^61 bytes,
`ikm` has fewer than 2^61 - 64 bytes, and `info` has fewer than 2^61 - 97 bytes. On these inputs,
every SHA-256 input of the call has fewer than 2^61 bytes. This is the limit of FIPS 180-4 and of
the `sha2` crate. The bound is uniform in the output length, so it is sufficient for every output
length but not always necessary (see the `info` item below). "Checked here" gives the reason for
each number.

`HkdfSha256Contract H`, in the same file, is the case that PQXDH uses: no salt, a 96-byte buffer, and
`ikm` and `info` in `HkdfSha256Domain`. The buffer is filled with `hkdfSha256Okm96 H none ikm info`.
It is no longer assumed: `hkdfSha256Contract_of_rfc` proves it from `HkdfSha256RfcContract H`,
through `hkdfSha256Okm_ninetySix`, which says that the HKDF output of `hkdfSha256Okm` at 96 bytes is
`hkdfSha256Okm96`. The statements that take `HkdfSha256Contract H` still take it as a hypothesis.
Three theorems about the extracted key derivation also take the domain as a hypothesis:

- `hkdf_sha256_okm96_spec` and `derive_with_label_spec` take `HkdfSha256Domain` with no salt;
- `derive_spec` takes `secret_input.length + 64 < 2 ^ 61`, which gives the domain with the 46-byte
  PQXDH label.

The statements above them call the derivation on at most 192 bytes, and their proofs show the bound
by arithmetic (`deriveKeysTotal` and `kdfInput_derive_ok`).

**Stands for.** The helper `libsignal_protocol::crypto::hkdf_sha256` that
`translation-patches/protocol-crypto-hkdf_sha256.patch` adds. Its body is
`hkdf::Hkdf::<Sha256>::new(salt, input_key_material).expand(info, output)`. Production has no such
helper. Upstream `HandshakeKeys::derive_with_label` (`rust/protocol/src/pqxdh.rs`) makes the same
`Hkdf` call inside `libsignal_core::derive_arrays`.
`translation-patches/protocol-pqxdh-HandshakeKeys-derive_with_label.patch` replaces that call with the
helper on a 96-byte buffer, split into three 32-byte arrays. In the patched copy, the helper also
serves `RootKey::create_chain` (`rust/protocol/src/ratchet/keys.rs`), with the 32-byte root key as
salt and a 64-byte buffer, and `MessageKeys::derive_keys`, inside `derive_arrays`. No statement uses
these two calls yet.

**Checked here.** The review of the 96-byte case without salt read these lines:

- In `hkdf` 0.13.0, a missing salt becomes `Output::<H>::default()`, that is 32 zero bytes
  (`src/lib.rs:46-50`). This is RFC 5869's default salt and the Lean `hkdfDefaultSalt`.
- Extract is the HMAC of `ikm` under the salt (`src/lib.rs:53-64`, `:117-121`).
- `expand_multi_info` (`src/lib.rs:130-166`) computes `T(i) = HMAC(PRK, T(i-1) | info | i)` with a
  one-byte counter `i` from 1. This is `hkdfExpandBlock`. It returns an error only when the output is
  longer than 255 · 32 bytes, so a 96-byte output excludes this error. The loop runs three times. This
  argument bounds only the output. The bound on the input lengths is the domain, below.
- The three `expect` calls on this path cannot fail. HMAC accepts a key of any length
  (`src/hmac_impl.rs`), and the PRK has 32 bytes, at least `HashLen` (`src/lib.rs:60-64`, `from_prk`).
  The counter `u8::try_from(block_n).expect(..) + 1` (`src/lib.rs:155`) sees the block indices 0, 1
  and 2, so the conversion succeeds and the sum is at most 3.
- `derive_arrays` (`rust/core/src/lib.rs:40-66`) fills a `#[repr(C)]` struct of three `[u8; 32]`
  arrays and returns them in order. So the patched split `[..32]`, `[32..64]`, `[64..]` gives the same
  three arrays.

For the general contract, this review read these lines of `hkdf` 0.13.0, `hmac` 0.13.0 and
`digest` 0.11.3:

- A present salt. `GenericHkdfExtract::new` (`hkdf`, `src/lib.rs:46-51`) passes a present salt
  unchanged to `HmacImpl::new_from_slice` (`src/hmac_impl.rs:23-25`). That function calls
  `KeyInit::new_from_slice` of `Hmac<Sha256>` and expects its result. The wrapper passes the key to
  `HmacCore::new_from_slice` (`digest`, `src/buffer_macros/fixed.rs:374-378`), which always
  returns `Ok` (`hmac`, `src/block_api.rs:53-69`). Its `get_der_key` (`hmac`, `src/utils.rs:9-32`)
  pads a key of at most 64 bytes with zeros to one block and hashes a longer key first. So every
  salt gives an HMAC key, the empty one and one longer than 64 bytes included, and the `expect`
  cannot fail. This is HMAC's key rule. In Rust, the empty salt and the absent salt therefore give the
  same PRK. In Lean the contract writes `H.mac [] ikm` for the empty salt and
  `H.mac hkdfDefaultSalt ikm` for the absent one. Both are right when `H` is HMAC-SHA256, but
  `HmacSha256` records only the length of a tag, so Lean cannot show that the two are equal.
- The PRK and the `expect` of `finalize` are as in the 96-byte case: the PRK has 32 bytes whatever
  the salt (`src/lib.rs:60-64`, `:104-112`).
- The output length. `expand_multi_info` returns `InvalidLength` only when the buffer is longer than
  `32 * 255` bytes (`src/lib.rs:137-140`), before it writes anything. Otherwise
  `okm.chunks_mut(32)` (`:142`) splits the buffer into `N = ⌈L / 32⌉` chunks, the last one shorter
  when 32 does not divide `L`. Each chunk receives the first `block.len()` bytes of its block
  (`:159-160`). So the buffer holds the first `L` bytes of `T(1) | … | T(N)`, which is
  `hkdfExpand`, and the call returns `Ok(())` (`:165`). For the lengths that this review traced:
  - 0: no chunk, and the buffer stays empty (`hkdfExpand` gives `[]`);
  - 1 and 31: one chunk with the first byte, or the first 31 bytes, of `T(1)`;
  - 32: one full chunk;
  - 33: `T(1)` and the first byte of `T(2)`;
  - 64 and 96: two and three full chunks;
  - 8,160: 255 full chunks.
- The truncation of the last block changes nothing later: the next block, if any, takes the full
  32-byte output of the block before (`:162`, `:145-147`), as RFC 5869 and `hkdfT` do. The first
  block takes nothing before `info` (`prev` starts as `None`, `:135`), and `hkdfT` starts from the
  empty `T(0)`.
- The counter. `enumerate` gives the block indices 0 to `N - 1`, at most 254. So
  `u8::try_from(block_n)` succeeds, and adding 1 gives at most 255 without overflow (`:155`). This
  is the byte `i + 1` of `hkdfT` for `i` from 0 to 254, where `BitVec.ofNat 8 (i + 1)` does not wrap.
- The buffer. The helper writes into the `&mut [u8]` it is given and never changes its length. The
  extraction returns the new slice, and the contract states that it keeps the length.
- Above 8,160 bytes, on inputs in the domain, the helper returns `Err(InvalidLength)` and writes
  nothing. The contract has the premise `out.length ≤ 255 * hashLen` and says nothing about these
  buffers. It does not state that the call fails there.

The domain. This review read these lines of `sha2` 0.11.0, `hmac` 0.13.0 and `hkdf` 0.13.0, and the
workspace `Cargo.toml`:

- The limit. `sha2` counts the full 64-byte blocks that a hash has received (`src/block_api.rs:36-42`).
  At the end it computes the message length in bits as `8 * (buffer.get_pos() as u64 + bs * self.block_len)`,
  a `u64` (`:64-67`). This product overflows exactly when the hash has received 2^61 bytes or more.
  So every SHA-256 input must have fewer than 2^61 bytes. FIPS 180-4 has the same limit: it defines
  SHA-256 for messages of fewer than 2^64 bits.
- The salt. HMAC hashes a key longer than the 64-byte block (`hmac`, `src/utils.rs:15-18`), so a
  present salt longer than 64 bytes is itself a SHA-256 input. This gives the bound on the salt. A
  salt of at most 64 bytes is not hashed, and the bound holds for it anyway.
- `ikm`. In Extract, HMAC's inner hash receives one 64-byte pad block (`hmac`,
  `src/block_api.rs:53-58`) and then `ikm` (`hkdf`, `src/lib.rs:53-56`, `:117-120`). This gives
  `ikm.length + 64 < 2^61`.
- `info`. In Expand, the inner hash of each block receives the pad block, the 32-byte block before
  (none for the first block), `info` and the counter byte (`hkdf`, `src/lib.rs:142-155`). That is
  at most `info.length + 97` bytes. The exact need depends on the output length `L`: at `L = 0`
  Expand hashes no block and `info` needs no bound; for `1 ≤ L ≤ 32` the only block needs
  `info.length + 65 < 2^61`; for `33 ≤ L ≤ 8,160` the second block needs
  `info.length + 97 < 2^61`. The domain uses the last bound for every output length. It is
  sufficient for each `L`, and it excludes some long `info` that the code accepts at `L ≤ 32`.
- Every other SHA-256 input has at most 96 bytes. HMAC's outer hash receives the 64-byte pad block
  and the 32-byte inner hash (`hmac`, `src/block_api.rs:79-90`). The PRK has 32 bytes, so HMAC
  pads it and does not hash it.
- Extract runs before Expand checks the output length (`hkdf`, `src/lib.rs:94-96`). So the bounds
  on the salt and `ikm` are needed at output length 0 too. Outside the domain, a buffer longer than
  8,160 bytes does not reach the `InvalidLength` check when a build with overflow checks panics in
  Extract.
- Overflow checks. The workspace enables them for release builds (`Cargo.toml:251-252`) and
  disables them for `sha2` and `hmac` (`:257-261`). Outside the domain, a SHA-256 input of the call can reach
  2^61 bytes. When one does, a build with overflow checks panics in `sha2`. The release build of
  this workspace wraps instead. The hash of that input then encodes the bit length modulo 2^64 and
  returns a value, although SHA-256 is not defined on such inputs. What the helper then returns depends on
  the output length `L`. At `L = 0` and above 8,160 bytes, only the hashes of Extract can wrap.
  At `L = 0` the helper still returns `Ok(())` and an empty buffer. Above 8,160 bytes it still
  returns `Err(InvalidLength)` and writes nothing. From 1 to 8,160 bytes, it returns `Ok(())` and
  fills the buffer, and at least part of the buffer depends on a wrapped hash. Aeneas translates Rust arithmetic as
  checked arithmetic (at the Aeneas pin, `UScalar.mul` is `UScalar.tryMk` of the product,
  `Aeneas/Std/Scalar/Ops/Mul.lean:18-19`), so an extraction of `sha2` would also fail there. The contract says nothing
  about these inputs.

**From the source.** That `Hmac<Sha256>` from the `hmac` and `sha2` crates computes HMAC-SHA256
(FIPS 198-1 over FIPS 180-4).

**Gaps.** The contract describes the patched helper. Its link to production is the patches, which
we read. `H` is a parameter: a theorem that assumes `HkdfSha256RfcContract H` holds for every `H`
that the helper matches, and the identification of `H` with HMAC-SHA256 is outside Lean. Lean
cannot show that the empty salt and the absent salt give the same output (see above). This review
did not read the buffer crate `block-buffer` 0.12.1, which `digest` uses to count the bytes of a
partial block. The argument for the limit above assumes, without reading that crate, that this
count stays below 64 and does not overflow.

The domain bounds the inputs in bytes, with the same numbers on every target. On a 32-bit target
every slice has fewer than 2^32 bytes, so every input is in the domain: an Aeneas slice has at most
`Usize.max` elements (`Aeneas/Std/SliceDef.lean:18`), and `Usize.max` is 2^32 - 1 there
(`Aeneas/Std/Scalar/Core.lean:53`, `:97`). On a 64-bit target the type
allows longer slices, and the domain excludes them. The calls that the statements reach are far
below the limit. The PQXDH call has no salt, its input key material has at most 192 bytes
(`deriveKeysTotal` in `Protocols/PQXDH/Kdf.lean`), and its `info` is the fixed 46-byte label
`WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024`.

**If false.** `hkdfSha256Contract_of_rfc` then gives nothing, and `HkdfSha256Contract H` loses
this proof. The 96-byte contract can still hold, since it is only about the call without salt on a
96-byte buffer. If the helper
returns a wrong output, another length, an error or a fault on the 96-byte call without salt and
with inputs in the domain, `HkdfSha256Contract` fails too.
`derive_spec` and `derive_with_label_spec` take `HkdfSha256Contract H` as the hypothesis `h_hkdf`. If the contract
fails for HMAC-SHA256, this hypothesis fails for that `H`. The two theorems then say nothing about
production: neither that the derivation returns, nor that the root key, the chain key and the pqr key
are bytes 0 to 32, 32 to 64 and 64 to 96 of the HKDF output. The same hypothesis fails in
`deriveKeysTotal` and in every Full statement that takes the contract, such as
`coreReturnsKeys_extracted`, `jointKeyAgreement_extracted`, both `wrapperAgreement_*`, the lemmas
`uakeInitiator_agreement_le` and `uakeRecipient_agreement_le`, `fullExp_noLostMass`, the two fault
bounds `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem`, their two `_total` corollaries,
and their bundled restatements `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted`
(and the two ε-form corollaries, through `ExtractedContracts.hkdf`). All restated code-side
security bounds take total
`HkdfSha256Contract H`, not `HkdfSha256Partial` or `PartialContracts` (section 20). If the helper
returns anything else (an error, another length, or other bytes), or faults, that hypothesis fails,
and the security bounds say nothing about production's key derivation.
Each caller passes the result of its own call to `expect`. The `expect` in `derive_with_label`
panics only if its call, with no salt and a 96-byte buffer, returns an error. The `expect` in
`create_chain` panics only if its call, with the 32-byte root key as salt and a 64-byte buffer,
returns an error. The same holds for the `expect` in `MessageKeys::derive_keys` and its call. A
fault in the helper never returns to the caller, so it never reaches an `expect`. The caller
faults with the helper.

**Discharge.** A verified HMAC-SHA256 and HKDF that the extraction can call, or an extraction of the
`hkdf`, `hmac` and `sha2` crates, together with a proof that this code meets
`HkdfSha256RfcContract H` on its whole domain: every optional salt, every output of at most 8,160
bytes and the input lengths of `HkdfSha256Domain`. An extraction alone does not give this
proof. The proof discharges `HkdfSha256Contract` too, by `hkdfSha256Contract_of_rfc`, and
`derive_spec` already proves the extracted key derivation from it. On the domain, the length
computation of `sha2` does not overflow, so checked arithmetic, as in Aeneas, does not block such
a discharge. The identification of
`H` with HMAC-SHA256 stays outside Lean in both cases.

**Fault-or-value form.** `HkdfSha256Partial H`, on the same domain: no salt, a 96-byte buffer, and
`ikm` and `info` in `HkdfSha256Domain`. `hkdfSha256Partial_of_contract`
(`Protocols/PQXDH/Contracts.lean`) proves it from `HkdfSha256Contract H`, so it also follows from
`HkdfSha256RfcContract H`.

## 2. `str::to_owned` and the retired contract `ToOwnedTotal`

`ToOwnedTotal` stated that `Str.Insts.AllocBorrowToOwnedString.to_owned` returns some value on every
`s : Str`, and it was a field of `CoreContracts`. It is retired. `to_owned` now has a Lean
definition in `rust/Libsignal/Translated/Protocol/FunsExternal.lean`, which section 15 describes.
That definition panics on a byte slice that is not valid UTF-8, so `ToOwnedTotal` is false of it
(`Str.Insts.AllocBorrowToOwnedString.not_to_owned_total`). Had the field stayed, `CoreContracts`
would be uninhabited, and every statement that takes `CoreContracts` would hold vacuously. The
definition and the removal of the field therefore came in the same change.

No statement takes a contract on `to_owned`. The calls that the statements reach pass string
literals, and `Str.Insts.AllocBorrowToOwnedString.to_owned_toStr` proves that `to_owned` returns the
literal on each of them. The honest run evaluates `to_owned` once, on `"missing pq ciphertext"` in
`session_core::required_kyber_ciphertext`, and the proof of `callerSteps_joint_ok` uses that lemma
there. `pqxdh_accept` calls `to_owned` on `"incoming base key is invalid"` in the rejection branch
for a non-canonical ephemeral key (`rust/protocol/src/pqxdh.rs:328-333`; patched 339-344), which an
adversary can reach. `fullExp_noLostMass` takes narrow extraction-boundary contracts (section 20) rather than `CoreContracts`;
the statements of `Protocols/PQXDH/Correctness/Full.lean` and
`Protocols/PQXDH/Correctness/WrapperRun.lean` still take `CoreContracts`, now without this field.

## 3. `RngTotal`

**Statement.** `RngTotal core Dom` in `Protocols/PQXDH/Contracts.lean`. Here `core` is a
`rand_core_1.RngCore R` instance, the generator's methods on states of type `R`. `Dom : R → Prop` is
the set of states on which the contract holds. On every state in `Dom`, the
methods `next_u32`, `next_u64` and `fill_bytes` terminate without a panic and return a state in `Dom`.
`fill_bytes` also keeps the length of the buffer.

**Stands for.** The caller's generator. `RngTotal` is a hypothesis on the `rand_core_1.RngCore`
instance over which the statements quantify. It is not about an opaque declaration. libsignal's
language bridge passes `rand::rngs::OsRng.unwrap_err()` to `process_prekey_bundle`
(`rust/bridge/shared/src/protocol.rs:1011`). This is `UnwrapErr<OsRng>` from `rand_core` 0.9.5.

**Checked here.** Each method of `UnwrapErr` calls the `try_` method of the inner generator and unwraps
it (`rand_core` 0.9.5, `src/lib.rs:300-315`). So `UnwrapErr<OsRng>` panics exactly when the operating
system's entropy source returns an error. `fill_bytes` writes into the caller's slice in place, and a
Rust slice cannot change its length, so the length condition holds.

**Gaps.** For production, totality rests on two properties of the OS entropy source: each request
returns no error, and each request returns at all. `OsRng` documents that its first call may block
until the system's RNG is initialised (`rand_core` 0.9.5, `src/os.rs:24-34`). Both properties are
outside any proof. The extraction declares the methods of `UnwrapErr` as axioms
(`rand_core_1.UnwrapErr.Insts.Rand_core_1RngCore.*`), but no statement uses that instance. The
statements hold for every generator that satisfies `RngTotal`.

**If false.** Signing, Kyber encapsulation and Core's `generate` could fault, because `SignTotal`,
`KyberEncapsBackend` and `GenerateTotal` take `RngTotal` as a premise. The statements that both
return keys, the agreement statements, and `fullExp_noLostMass` depend on it. All restated
code-side security bounds (the two fault bounds `uakeInitiator_secure_dh` and
`uakeInitiator_secure_kem`, their two `_total` corollaries, and the two headlines and two ε-form
corollaries in `Protocols/PQXDH/Security.lean`, through `ExtractedContracts.rng`)
take `RngTotal` for both views of the generator on a domain that contains `support P.coins`
(`Protocols/PQXDH/Security/Full.lean`), so all of them depend on it.

**Discharge.** The draws from `P.coins` stay a modelling choice for the correctness statements. How
they relate to a caller's generator across sessions belongs to the Full-side security experiment
(#84). For a deterministic generator, such as the ChaCha generator of the tests, `RngTotal` could
be proved from a body.

## 4. Kyber1024 backend: `KyberEncapsBadLength`, `KyberEncapsBackend`, `KyberDecaps`

**Statements.** All three are in `Protocols/PQXDH/Contracts.lean`.

- `KyberEncapsBadLength`: on a public key that does not have 1568 bytes, encapsulation returns
  `BadKEMKeyLength` and leaves the generator state unchanged.
- `KyberEncapsBackend`: when the generator is total on `Dom` and the state is in `Dom`, encapsulation
  on a 1568-byte key terminates without a panic. It returns a 32-byte secret, a 1568-byte ciphertext
  and a state in `Dom`.
- `KyberDecaps`: on every secret key and ciphertext, decapsulation terminates without a panic. It
  returns `BadKeyLength` if the key does not have 3168 bytes, else `BadCiphertext` if the ciphertext
  does not have 1568 bytes, else a 32-byte secret.

**Stands for.** `encapsulate` and `decapsulate` of `kyber1024::Parameters`
(`rust/protocol/src/kem/kyber1024.rs:31-54`). They call `libcrux_ml_kem::kyber1024::{encapsulate,
decapsulate}` from `libcrux-ml-kem` 0.0.10. That module is "Kyber 1024 (NIST PQC Round 3)"
(`src/lib.rs:104-114`): the pre-standard Kyber, not ML-KEM.

The two wrappers now have extracted bodies (`rust/Libsignal/Translated/Protocol/Funs.lean`), after
four translation patches (`extraction-notes.md`, "Source modifications"). The three statements are
therefore claims about extracted code, and `kyberEncapsBadLength_of_libcrux`,
`kyberEncapsBackend_of_libcrux` and `kyberDecaps_of_libcrux`
(`Protocols/PQXDH/Correctness/KyberWrappers.lean`) prove them from the six contracts on
`libcrux-ml-kem` in section 13. The three correctness statements of
`Protocols/PQXDH/Correctness.lean` take those six contracts and derive `KyberEncapsBackend` and
`KyberDecaps` in their proofs. The four theorems of `Protocols/PQXDH/Correctness/Full.lean` and the
lemmas `uakeInitiator_agreement_le` and `uakeRecipient_agreement_le`
(`Protocols/PQXDH/Correctness/WrapperRun.lean`) still take the three wrapper statements as fields
of `CoreContracts`. The restated code-side security bounds (`uakeInitiator_secure_dh`,
`uakeInitiator_secure_kem`, `fullExp_noLostMass`, the two `_total` corollaries, and the headlines
`pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted`) take neither `CoreContracts` nor
`PartialContracts`: they take the narrow `libcrux-ml-kem` contracts of section 13 directly (with
`uakeInitiator_secure_kem` omitting the three decapsulation contracts and taking
`LibcruxCiphertextRoundTrip` and `LibcruxKyberDeltaCorrect` instead; section 20). What this
section says about libcrux applies to the six contracts of section 13.

**Checked here.**

- libsignal converts its byte slices with `MlKem1024PublicKey::try_from`,
  `MlKem1024PrivateKey::try_from` and `MlKem1024Ciphertext::try_from`. Each succeeds exactly when the
  slice has the array's length (`src/types.rs:45-54`).
- The lengths follow from the constants of `src/mlkem1024.rs:1-19` (rank 4, compression 11 and 5)
  and `src/constants.rs` (256 coefficients of 12 bits, a 32-byte digest). The public key has 4 · 384 + 32 = 1568 bytes, the secret key
  1536 + 1568 + 32 + 32 = 3168 bytes and the ciphertext 4 · 352 + 160 = 1568 bytes. The shared secret
  has 32 bytes (`src/constants.rs:14`).
- Encapsulation converts the key before `csprng.random()`, so a bad length leaves the state unchanged.
  Decapsulation checks the key before the ciphertext, in the order of `KyberDecaps`.
- Array types fix the sizes of the outputs.

**From the source.**

- Termination. libcrux samples the public matrix in `sample_from_xof` (`src/sampling.rs:75-105`). After
  three SHAKE128 blocks it squeezes further blocks in `while !done` with no bound (`:95-102`). The loop
  ends once every entry has 256 coefficients below q. Its seed comes from the public key, and
  decapsulation samples the same matrix when it re-encrypts. The source comment (`:90-92`) cites
  ePrint 2023/708 for the claim that needing more than five blocks should be very unlikely. The paper
  derives this for uniformly random input (Section 2) and leaves it open for SHAKE128; what it proves
  for SHAKE128 is termination on every seed, with no useful bound (see "Gaps").
- Panic freedom of libcrux's arithmetic. libcrux carries hax and F* annotations, but `sample_from_xof`
  is marked `verification_status(lax)` (`src/sampling.rs:74`).
- On a 1568-byte ciphertext that does not match the key, Kyber returns a pseudorandom secret, not an
  error (implicit rejection). `KyberDecaps` claims only that some 32-byte secret is returned.

**Gaps.** Termination on every key is a claim about SHAKE128 on every seed, and the adversary chooses
the seed. Under a random-oracle view of SHAKE128 the loop ends with probability 1. For a fixed seed,
ePrint 2023/708 proves that Kyber's sampling, as specified, ends after at most 3 · 2^1600 calls of the
permutation per matrix entry. We know of no such proof for libcrux's code. The route below applies the
paper's argument to it, but this review did not check all its steps. libsignal does not call libcrux's
`validate_public_key`, so encapsulation accepts any 1568 bytes. The contract matches this.

**A possible discharge route for termination (not fully checked).** For a fixed seed, the sampling
loop may end for a deterministic reason. Steps 1 to 4 follow the argument of ePrint 2023/708
(Section 3), which is about Kyber as specified, and locate its premises in libcrux's code. We checked
the first three steps below in `libcrux-sha3` 0.0.10 and in the portable backend of `libcrux-ml-kem`
0.0.10, both pinned in `Cargo.lock`.

1. Each matrix entry absorbs a 34-byte seed into a zero state with rate 168 bytes
   (`libcrux-ml-kem` `src/hash_functions.rs:133-172`; `libcrux-sha3`
   `src/portable/incremental.rs:246-290`, `src/generic_keccak.rs:44-48`). Padding
   writes the delimiter at byte 34 and `0x80` at byte 167 (`src/simd/portable.rs:91-106`). So the
   state `S` before the first permutation has zero bytes at offsets 36, 37 and 38.
2. `absorb_final` applies the permutation `f` after padding (`src/generic_keccak.rs:282-298`). The
   first three blocks are the rate parts of `f(S)`, `f²(S)` and `f³(S)`, and each later block applies
   `f` once more (`src/generic_keccak/portable.rs:14-43`). Load and squeeze use the same
   little-endian lane order (`src/simd/portable.rs:56-83`, `:115-140`). So block `k` is the first 168
   bytes of `fᵏ(S)`.
3. The sampler reads each block in 24-byte chunks and each chunk in 3-byte groups
   (`libcrux-ml-kem` `src/sampling.rs:45-71`, `src/vector/portable/sampling.rs:8-32`). 168 is a
   multiple of 24, so the group at bytes 36 to 38 of a block is aligned. A zero group gives two
   values 0 < q, and the sampler accepts both while the entry is not yet full. The count of accepted
   coefficients never decreases.
4. Not checked: that libcrux's `keccakf1600` is a permutation of the 1600-bit state, for example
   because it computes Keccak-f[1600]. If it is, `S` lies on a cycle of `f`, so `fᵖ(S) = S` for some
   `p ≥ 1`. Then blocks `p`, `2p`, … contain the zero group, and each entry fills after at most 128
   such blocks.
5. Not checked: the neon and avx2 backends, which libcrux can use in place of the portable one, and
   the path by which decapsulation reaches the sampler.

The argument gives no useful time bound, because `p` can be as large as 2^1600.

**If false.** Alice's encapsulation or Bob's decapsulation could fault on honest runs. All
statements that both return keys and all agreement statements depend on these contracts, and the
restated code-side security bounds depend on the corresponding `libcrux-ml-kem` contracts of
section 13 (and `LibcruxKyberDeltaCorrect` in section 19).

**Discharge.** Proved in Lean from the six contracts in section 13, now that libsignal's
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` have bodies. Those contracts need a
model of libcrux's Kyber-1024. Termination needs a bound on the sampling loop in libcrux, an
explicit assumption on SHAKE128, or the route above once all its steps are checked for every
backend.

**Fault-or-value form.** `KyberPartial`. Its decapsulation part and its bad-length part follow from
`KyberDecaps` and `KyberEncapsBadLength`. Its 1568-byte encapsulation part says, for every generator,
that a returning call gives a 32-byte secret and a 1568-byte ciphertext. `KyberEncapsBackend` gives
this only for generators that satisfy `RngTotal`. So this part is a separate claim. It holds for the
Rust code, because array types fix both sizes.

## 5. `KyberBridge`

**Statement.** `KyberBridge P K` in `Protocols/PQXDH/Security/Defs.lean`. For an abstract KEM `K`:

- `P.pqKeygen` is `K`'s key generation.
- `K`'s encapsulation is a function `encDet` of the public key and of a generator state from
  `P.coins`; its decapsulation is a function `decDet`.
- When the extracted encapsulation returns on a 1568-byte key, it returns `encDet`'s output.
- When the extracted decapsulation returns on a secret key from `P.pqKeygen`, it returns `decDet`'s
  key, or an error where `decDet` gives no key.
- The bridge claims no termination.

**Stands for.** In an earlier formulation of the KEM-route security bound, the claim that libcrux's
Kyber-1024, with coins drawn from the caller's generator, is the abstract KEM whose IND-CCA
advantage entered the bound. The restated code-side KEM-route bounds (`uakeInitiator_secure_kem`,
`uakeInitiator_secure_kem_total`, and `pqxdh_secure_kem_extracted`) do not take `KyberBridge`: they
run the frozen model's `GenINDCCA` game directly at `codeOps P.withCodeKeygen` under the narrow
`libcrux-ml-kem` contracts (section 13) and `CoinsDrawsFresh` (section 18).

**Checked here.** We read the statement and the two extracted wrappers it names in
`rust/Libsignal/Translated/Protocol/Funs.lean`: `kem.KeyPublic.encapsulate`, which also serializes the
ciphertext, and `kem.KeySecret.decapsulate`, which first deserializes the ciphertext and checks the
key type. The bridge's clauses on the extracted calls constrain only calls that return: encapsulation
on a 1568-byte public key, for every generator state, including states outside the support of
`P.coins`, and decapsulation on secret keys from `P.pqKeygen`. Its clauses on `K` are three
equations: `P.pqKeygen` is `K`'s key generation, `K`'s encapsulation is `encDet` applied to a state
from `P.coins`, and `K`'s decapsulation is `decDet`. Given `KyberPartial`, a returning encapsulation on
a 1568-byte key gives a 32-byte secret, and a returning decapsulation gives an error or a 32-byte
secret. A Lean function is deterministic, so one can then define `encDet` and `decDet` from the
extracted calls, and a `K` from them, so that the bridge holds by construction. This construction
needs arbitrary defaults in three cases: a call that faults, a public key of another length, and a
secret key outside the support of `P.pqKeygen`. Two such `K` can agree on every call that returns and
differ on these inputs, and the IND-CCA premise is about the chosen `K`, defaults included. For a `K`
given in advance the bridge is not automatic: its three equations and its two clauses on returning
calls must be checked. We did not write this construction in Lean.

**Gaps.** IND-CCA of Kyber-1024 is a hardness assumption, out of scope for the correctness work (#72).
libsignal draws the 32 encapsulation bytes with `csprng.random()`. The premise is the standard Kyber
assumption only if these bytes are uniform when the state comes from `P.coins`. The Full-side
security experiment (#84) is where this question belongs. Two more
differences separate the Lean premise from the usual computational assumption. In the earlier
formulation that used `KyberBridge`, the premise `hkem` bounded the advantage of every
`K.IND_CCA_Adversary` with no resource bound (#41; in the restated KEM-route bounds
`uakeInitiator_secure_kem` and `pqxdh_secure_kem_extracted`, `GenINDCCA` is evaluated directly on
explicit reductions, still with no running-time bound; see the module docstring of
`Protocols/PQXDH/Security.lean`). And the key generation of `K` has the distribution of
`P.pqKeygen`, so the premise is about Kyber's own key generation only if `P.pqKeygen` draws keys as
Kyber does. #75 lists `P.pqKeygen` among the ideal draws that nothing relates yet, but none of its
proposed steps relates it to Kyber's key generation. Last, `KyberBridge`'s clause on the extracted
encapsulation holds on every state, whereas `K`'s encapsulation draws its state from `P.coins`; in
the restated security bounds, `CoinsDrawsFresh` (section 18) covers Alice's threaded generator
across retries.

**If false.** No current code-side security bound takes `KyberBridge P K` as a hypothesis
(section 20). For any statement that does take `KyberBridge P K` next to an IND-CCA premise on `K`,
if the bridge fails for that `K`, the statement says nothing for that `K`.

**Discharge.** A model of libcrux's Kyber-1024, with the Full-side security experiment for the
coins. libsignal's `encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` have extracted
bodies (section 13).

## 6. `KyberDeltaCorrect` and `KyberDeltaCorrectAfterGenerate`

**Statements.** Both are in `Protocols/PQXDH/Kem.lean`. `δ` stays symbolic in both.

- `KyberDeltaCorrect P δ`: the correctness error of `kyberKem P` under `rustRuntime` is at most `δ`.
  This is the probability, over a key pair from `P.pqKeygen` and a state from `P.coins`, that
  encapsulation and decapsulation do not return the same secret. Faults and protocol errors count as
  failures.
- `KyberDeltaCorrectAfterGenerate P δ`: the same bound for `kyberKemAfterGenerate P`. Its key
  generation and decapsulation are those of `kyberKem P`. Its encapsulation draws a state from
  `P.coins`, runs Core's `curve.KeyPair.generate` on it, drops the key pair, and encapsulates on the
  state that `generate` returns. Faults of `generate` count as failures too.

**Stands for.** The decryption-failure probability of Kyber-1024 as libcrux implements it.
`KyberDeltaCorrectAfterGenerate` stands for it with encapsulation on Alice's generator after that
generator has drawn her ephemeral key.

**Checked here, `KyberDeltaCorrectAfterGenerate`.**

- In production, `process_prekey_bundle` calls `KeyPair::generate(&mut csprng)`
  (`rust/protocol/src/session.rs:237`) and passes the same generator to `initialize_alice_session`
  (`:262`). That function passes it to `pqxdh_initiate` (`rust/protocol/src/ratchet.rs:55`,
  `rust/protocol/src/pqxdh.rs:48`), which computes three or four agreements and then encapsulates with
  it (`pqxdh.rs:227`). Nothing draws from the generator between `generate` and the encapsulation.
- `kyberKem` and `kyberKemAfterGenerate` share key generation, decapsulation and `kyberEncapsOn`.
  They differ only in encapsulation. `kyberKemAfterGenerate` first runs `generate` on the drawn state.
  If `generate` faults, encapsulation faults without running `kyberEncapsOn`. Otherwise it runs
  `kyberEncapsOn` on the state that `generate` returns. In the wrapper, `initiate`
  (`Protocols/PQXDH/Construction.lean`) runs the initiator's entry point on the state that `generate`
  returns, which is the state that `kyberKemAfterGenerate` uses.
- Neither contract can be derived in Lean from the other. Both bound an average over the
  encapsulation state, and the two states can have different distributions. `GenerateTotal` says
  only that the returned state is in `Dom` (section 8). No Lean lemma relates the two contracts.

**Why believed.** In this paragraph, three facts about libcrux's `kyber1024` are checked here: its
round-3 label (`src/lib.rs:104-114`), rank 4, and compression 11 and 5. The failure analysis is cited
from a specification that we did not read. The round-3 Kyber specification analyses the failure probability of Kyber-1024
(R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation*, version
3.02, 2021). We did not read it for this review and give no value for δ here. libcrux's `kyber1024`
is round-3 Kyber with the Kyber-1024 parameters. We checked rank 4 and compression 11 and 5 in
`src/mlkem1024.rs`. So that analysis applies if libcrux implements the specification, which is a
question for libcrux (#72 puts it out of scope).

**Gaps.**

- The published bound is over Kyber's own key generation from uniform seeds and uniform 32-byte
  encapsulation coins. `KyberDeltaCorrect` is over `P.pqKeygen`, which only `PQKeyPairShape`
  constrains, and over the generator states of `P.coins`. Reusing a published δ needs a proof that the failure mass
  on these draws, counting faults, protocol errors and mismatched secrets, is at most δ. Such a proof
  would also need libcrux to implement the specification. It would not need the wrappers to be free of
  faults: their faults count toward the same mass, so a proof that the wrappers do not fault on these
  draws is one way to bound that part. It does not need the draws to be production's. #75 lists
  `P.pqKeygen` and `P.coins` among the ideal draws that nothing relates yet, but none of its proposed
  steps relates `P.pqKeygen` to Kyber's key generation. No route to the proof is done.
- The contract averages over key pairs and coins, as `KEMScheme.deltaCorrect` does. VCVio supplies the
  experiment `KEMScheme.correctnessExperiment`. This project defines `correctnessError` and
  `deltaCorrect` in `Protocols/ToVCVio/CryptoFoundations/KEMCorrectness.lean`, after secure-messaging.
  VCVio's own `deltaCorrect` is a different predicate, for public-key encryption. Fiedler and Günther
  phrase δ-correctness "for every key pair (pk, sk) ←$ KGen(), and every encapsulation
  (ct, ss) ←$ Enc(pk)" (*Security Analysis of Signal's PQXDH Handshake*, PKC 2025, Section 3). A
  reader who carries their δ_corr over should check that it is the same averaged quantity.
- Faults and protocol errors count as failures. The bound concerns only the faults, protocol errors
  and mismatches on the ideal draws, so termination on every key, as section 4 states it, is not
  necessary for it.
- A published δ reaches `KyberDeltaCorrectAfterGenerate` only with a proof that the failure mass is at
  most δ when encapsulation runs on the state that `generate` returns from a state drawn from
  `P.coins`. `KyberDeltaCorrect P δ` does not give this, and no premise describes the distribution
  of that state (section 8).

**If false.** `jointKeyAgreement_extracted` takes `KyberDeltaCorrect P δ` as a hypothesis, and both
`wrapperAgreement_*` take `KyberDeltaCorrectAfterGenerate P δ`. They conclude that the two parties
agree with probability at least `1 − δ`. If the correctness error of the KEM in the hypothesis is
above the chosen `δ`, the hypothesis fails, and the statement gives no agreement bound for that `δ`.

**Discharge.** libsignal's `encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` have
extracted bodies, and both bounds are stated over them, so the conversions between the two calls
sit inside the bound (section 13). For `KyberDeltaCorrect`, a proof that the failure mass on the
ideal draws is at most δ, from the published analysis and a model of libcrux. #75 has no step yet
for `P.pqKeygen`. For `KyberDeltaCorrectAfterGenerate`, the same proof for encapsulation on the
state that `generate` returns, which needs more about that state than `GenerateTotal` says.

## 7. Curve25519 and XEdDSA contracts

All seven are in `Protocols/PQXDH/Contracts.lean`. Four of them are now proved from the two
contracts on x25519-dalek and upstream `dalek-cryptography/curve25519-dalek`'s theorems.
`agreementDerived_of_contracts` (`Protocols/PQXDH/Agreement.lean`) proves `AgreementDerived` from
`X25519SecretContract` and `X25519AgreementContract`, and `agreementTotal_of_contracts` proves
`AgreementTotal` from the same two contracts, using the proved `clampIntegerContract`.
`torsionFreeTotal` (`Protocols/PQXDH/Torsion.lean`) proves `TorsionFreeTotal` with no premise, and
`derivedCanonical_of_contracts` proves `DerivedCanonical` from `X25519SecretContract` alone, both
from upstream's `to_edwards_spec` and `is_torsion_free_spec` (sections 10, 11, 16 and 17). The three signature contracts `SignTotal`,
`SignVerify` and `VerifyTotal` stay assumptions. #76 plans to discharge them from the
curve25519-dalek specifications and a contract on SHA-512. `PrivateKey::calculate_signature` and
`PublicKey::verify_signature_for_multipart_message` now have Lean bodies; this review of them stands
until those proofs exist.

**Stands for.** `PrivateKey::public_key`, `calculate_agreement` and `calculate_signature` and
`PublicKey::is_torsion_free`, `is_canonical` and `verify_signature_for_multipart_message` in
`rust/core/src/curve.rs`, over `rust/core/src/curve/curve25519.rs`, `x25519-dalek` 3.0.0 and
`curve25519-dalek` 5.0.0. Of these, `PrivateKey::public_key`, `PrivateKey::calculate_agreement`,
`PublicKey::is_torsion_free` and `PublicKey::is_canonical` are extracted with their bodies
(`rust/Libsignal/Translated/Core/Funs.lean`), and the contracts that name them speak of these
definitions. `calculate_agreement` calls `curve25519::PrivateKey::calculate_agreement`, extracted
after a translation patch that removes its `trace_block!` line
(`translation-patches/core-curve_curve25519-PrivateKey-calculate_agreement-trace_block.patch`).
The bodies call items of x25519-dalek that have no body in Lean (section 9), and the
curve25519-dalek items `clamp_integer`, `MontgomeryPoint::to_edwards` and
`EdwardsPoint::is_torsion_free`, bound to upstream's translated definitions. `X25519SecretContract`
and `X25519AgreementContract` state what the x25519-dalek items compute (sections 11 and 16);
upstream's theorems give what the curve25519-dalek items compute (sections 10 and 17).

| Contract | Statement | Checked here | From the source |
| --- | --- | --- | --- |
| `AgreementTotal` | agreement returns 32 bytes or `InvalidKeyAgreement` | `calculate_agreement` (`curve.rs:296-309`) runs X25519 and rejects only the all-zero value | proved (`agreementTotal_of_contracts`); that X25519 returns is part of `X25519AgreementContract` (section 16) |
| `AgreementDerived` | on keys with derived public halves, both agreements return the same 32 bytes | `public_key` (`curve.rs:259-267`) and agreement both use the clamped scalar (`curve25519.rs:170-174`); argument 1 below the table | proved (`agreementDerived_of_contracts`): under the contracts the two values are `X25519(c₁, X25519(c₂, 9))` and `X25519(c₂, X25519(c₁, 9))` for the clamped scalars `c₁` and `c₂`, which are equal (`x25519_basepoint_comm`) and not the encoding of 0 (`x25519_basepoint_ne_zero`, by argument 1) |
| `TorsionFreeTotal` | the torsion check returns a Boolean | `is_torsion_free` (`curve.rs:165-174`) has no panic path of its own | proved with no premise (`torsionFreeTotal`), from upstream's `to_edwards_spec` and `is_torsion_free_spec`: `to_edwards` returns, and on a returned point the torsion check returns (section 17) |
| `DerivedCanonical` | a derived public key passes `is_canonical` | `is_canonical` is `is_torsion_free && scalar_is_in_range` (`curve.rs:165-190`) | proved (`derivedCanonical_of_contracts`): the derived key has the bytes `X25519(c, 9)`, which `montgomeryToEdwards` maps to a multiple of the base point (`montgomeryToEdwards_X25519_basepoint`), so `L` times it is the identity; its encoding is below `2^255 - 19` (`scalar_is_in_range_of_lt`) |
| `SignTotal` | when both views of the generator, `crng.RngCoreInst` and `rng.rand_core_1RngCoreInst`, are total on the same `Dom` and the starting state is in `Dom`, signing returns 64 bytes and a state in `Dom` | signing (`curve.rs:275-294`, `curve25519.rs:66-117`) draws 64 bytes with `fill_bytes` and always returns `Ok` of a 64-byte array | assumed: SHA-512 and scalar arithmetic do not panic |
| `SignVerify` | a signature by `sk` verifies under the public key derived from `sk` | argument 2 below the table | `to_edwards` on `A`'s u-coordinate and sign bit returns `A` |
| `VerifyTotal` | verification returns a Boolean | `verify_signature_for_multipart_message` (`curve.rs:138-151`) returns `false` on a wrong signature length and otherwise calls `verify_signature`. That function returns `false` on a failed `to_edwards` or when bit 253 or 254 of `s` is set (`curve25519.rs:125-139`), and otherwise compares the recomputed `R` with the signature bytes (`:142-158`). The libsignal code has no panic path of its own | assumed: curve25519-dalek's double-scalar multiplication does not panic |

**Checked here, argument 1 (`AgreementDerived`).** A clamped scalar is a multiple of 8 in
`[2^254, 2^255)`. If it were a multiple `kℓ` of the group order, then `k < 8`, and `8 ∣ kℓ` with `ℓ`
odd forces `8 ∣ k`, a contradiction.

**Checked here, argument 2 (`SignVerify`).** The signer uses `A = aB` with `a` the clamped scalar and
puts `A`'s sign bit in the top bit of the signature. `s = ha + r` is reduced, so `s < 2^253` and the
high-bit check passes (`curve25519.rs:119-159`). The verifier hashes `R`, the compressed `A` and the
message, the same inputs as the signer, so it gets the same `h` (`:101-108`, `:142-149`), given that
`to_edwards` returns `A` (last column of the table). It then computes `sB − hA` (`:151-155`;
`curve25519-dalek` 5.0.0 documents this function as computing `aA + bB`, `src/edwards.rs:1079`).
Since `A = aB` with `a` reduced modulo the order of `B`, `sB − hA = (ha + r)B − haB = rB`. The
compression of `rB` is the first 32 bytes of the signature (`:99`, `:112`), so the final comparison
succeeds (`:156-158`).

The cells marked "assumed" are not checked. The properties of X25519 and of the curve that the
cells of `AgreementDerived` and `DerivedCanonical` assumed before are now proved in Lean from the
contracts of sections 11 and 16 and upstream `dalek-cryptography/curve25519-dalek`'s mathematics
and theorems (sections 10 and 17); we did not check the two x25519-dalek contracts in the pinned
code. The
`curve25519-dalek` 5.0.0 doc comments that we read (`src/montgomery.rs:227-239` for `to_edwards`,
`src/edwards.rs:1079` for the double-scalar multiplication) say what these functions compute but state
no guarantee that they do not panic. We did not look for such a guarantee for X25519 or SHA-512, and we did not read any of this code for
panics.

**Gaps.** `VerifyTotal` states only that verification returns a Boolean. It does not say which
signatures or keys give `false`.

**If false.** The statements of the Full realization that both return keys and the agreement
statements take `CoreContracts` and, for the wrapper, `SignatureContracts`; both
`wrapperAgreement_*` also take `GenerateTotal` (section 8), while `coreReturnsKeys_extracted` and
`jointKeyAgreement_extracted` do not. In `Protocols/PQXDH/Correctness.lean`,
`pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted_of_aead`, and
`sessionSetup_returnsSessions` still take `SignTotal` and `SignVerify` (frozen as a stated limit),
whereas the specialized `pqxdh_correct_extracted` takes `Sha512PartsTotal` (section 21) and derives
`SignTotal` and `SignVerify` via the deferred theorems `signTotal_of_contracts` and
`signVerify_of_contracts`; all four replace `AgreementDerived`, `DerivedCanonical`, and
`GenerateTotal` with the two contracts on x25519-dalek, from which, with upstream's theorems, their
proofs derive the three. The sender `callerFirstMessageSent_extracted` takes
`X25519SecretContract` and `X25519AgreementContract` in place of `AgreementDerived` and
`GenerateTotal`. The restated code-side security bounds (`uakeInitiator_secure_dh`,
`uakeInitiator_secure_kem`, `fullExp_noLostMass`, the two `_total` corollaries, and the two
headlines `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted`) take neither
`CoreContracts`, `PartialContracts`, nor `GenerateTotal`: they take `X25519SecretContract` and
`X25519AgreementContract` directly, together with `SignTotal` on the fault bounds and
`SignatureContracts` on `fullExp_noLostMass`, while the `_total` corollaries and the two headlines
take `Sha512PartsTotal` in place of `SignatureContracts` (sections 20–21). If one of the two
contracts on x25519-dalek is false, the lemmas above give nothing for it, and the statements that
take it say nothing about production.

**Fault-or-value forms.** `AgreementPartial` and `DerivedCanonicalPartial` follow from the total forms.
The second part of `SignaturePartial` follows from `SignVerify`. The first part says, for every
generator, that a returning call gives a 64-byte signature. `SignTotal` gives this only for generators
that satisfy `RngTotal`, so this part is a separate claim. It holds for the Rust code, which returns a
64-byte array.

## 8. `GenerateTotal`

**Statement.** `GenerateTotal` in `Protocols/PQXDH/Contracts.lean`. When both views of the generator,
`crng.RngCoreInst` and `rng.rand_core_1RngCoreInst`, are total on the same `Dom` and the state is in
`Dom`, Core's `curve.KeyPair.generate` terminates without a panic. It returns a key pair that satisfies
`ECKeyPairValid` and a state in `Dom`. `ECKeyPairValid` (`Protocols/PQXDH/Defs.lean`) says that
`PrivateKey::public_key` on the private half returns `Ok` of the public half. The contract says
nothing about the distribution of the pair or of the returned state.

**Stands for.** `KeyPair::generate` of libsignal-core (`rust/core/src/curve.rs:327-341`). This is a
function of libsignal-core itself, not of an outside library. The Core extraction gives it and the
three functions of `curve::curve25519` that it calls their bodies
(`rust/Libsignal/Translated/Core/Funs.lean`), so the contract is a statement about these definitions.
It is proved from one contract on an outside crate and the proved `clampIntegerContract`, with the
totality of the generator as its premise: see "Discharge". The bodies call items of x25519-dalek
that have no body in Lean (section 9), and `clamp_integer` of curve25519-dalek, bound to upstream's
translated definition (section 10). The contract stands for these lines:

- `KeyPair::generate` (`curve.rs:327-341`). It calls `curve25519::PrivateKey::new`, and it stores
  `derive_public_key_bytes()` as the public key and `private_key_bytes()` as the private key.
- `curve25519::PrivateKey::new` (`rust/core/src/curve/curve25519.rs:27-37`). It fills a 32-byte array
  with `fill_bytes`, clamps it with `clamp_integer` and stores it in an `x25519_dalek::StaticSecret`.
- `derive_public_key_bytes` and `private_key_bytes` (`curve25519.rs:161-167`).

`process_prekey_bundle` calls it to draw Alice's ephemeral key (`rust/protocol/src/session.rs:237`).
In the Full realization, `initiate` (`Protocols/PQXDH/Construction.lean`) calls the extracted
`curve.KeyPair.generate` on Alice's generator state for the same purpose, and `kyberKemAfterGenerate`
calls it before encapsulation (section 6).

**Checked here.** `generateTotal_of_contracts` (`Protocols/PQXDH/KeyGen.lean`) proves the contract in
Lean from `X25519SecretContract` (section 11) and the proved `clampIntegerContract` (section 10), using the premise
`RngTotal` of the `CryptoRng` view inside `GenerateTotal` (section 3). The proof follows the code:

- `generate_eq_readClampDerive` rewrites `generate` as one `fill_bytes` on a zeroed 32-byte buffer,
  then `clamp_integer`, `StaticSecret::from`, `PublicKey::from`, `as_bytes` and `to_bytes`. On a
  state in `Dom`, `fill_bytes` returns a state in `Dom`, and `clampIntegerContract` and
  `X25519SecretContract` say that each later call returns. So `generate` returns, with the state that `fill_bytes` returned.
- The private half holds the clamped bytes `c`, because `to_bytes` gives back the bytes that
  `StaticSecret::from` stored. `public_key_djb_eq` rewrites `PrivateKey::public_key` on `c` as the
  same sequence of calls, which clamps `c` again. `clamp_integer` returns `c` on `c`, so
  `public_key` makes the same calls on the same bytes and returns `Ok` of the same public key:
  `ECKeyPairValid` holds.

The proof uses neither `RngTotal` of the `rand::Rng` view, which `generate` never calls, nor the
part of `RngTotal` that keeps the length of the buffer.

**From the source.** As in sections 10 and 11. In particular, the base-point multiplication of
`curve25519-dalek` 5.0.0 is assumed not to panic (section 11).

**Gaps.**

- No fault-or-value form (`PartialContracts` does not include `GenerateTotal`). In the restated
  code-side security bounds this no longer leaves `curve.KeyPair.generate` unconstrained:
  `uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`, `fullExp_noLostMass`, the two `_total`
  corollaries, and the two headlines do not use `PartialContracts` or `GenerateTotal`; they take
  `X25519SecretContract` and `RngTotal` directly (finding 6 and section 20).
- `GenerateTotal` itself states only `ECKeyPairValid` and says nothing about the distribution of
  Alice's ephemeral key or of the state that `generate` returns from `P.coins`. For the restated
  code-side security bounds, `CoinsDrawsFresh P (max 1 β.ch.challenges)` (section 18) supplies the
  multi-draw uniform-byte premise for Alice's threaded generator (and implies `CoinsDrawsUniform P`
  for one draw). For `wrapperAgreement_*`, `KyberDeltaCorrectAfterGenerate` (section 6) remains a
  separate hypothesis over the post-`generate` state.
- Both `wrapperAgreement_*` still take `GenerateTotal` as the hypothesis `hG`. The three
  correctness statements of `Protocols/PQXDH/Correctness.lean`, `callerFirstMessageSent_extracted`,
  and the restated code-side security bounds take `X25519SecretContract` in its place.

**If false.** Then, by `generateTotal_of_contracts`, `X25519SecretContract` is false, since
`clampIntegerContract` is proved. Alice's ephemeral draw could fault on honest runs, or give a pair
whose public half is not the one derived from its private half. Both `wrapperAgreement_*` take
`GenerateTotal` as the hypothesis `hG`; if it fails, those statements say nothing about production.
The three correctness statements, the sender, and the restated code-side security bounds take
`X25519SecretContract` in its place and lose their support in the same way.
`coreReturnsKeys_extracted` and `jointKeyAgreement_extracted` do not take it: they draw the
ephemeral key from `P.ecKeygen` (`coreHonestRun` in `Protocols/PQXDH/Correctness/Full.lean`), and
they do not run `generate`.

**Discharge.** Proved: `generateTotal_of_contracts` derives `GenerateTotal` from
`X25519SecretContract`, using `clampIntegerContract`, which is proved from upstream (section 10).
What remains is to discharge `X25519SecretContract` (section 11) and, for each caller, the totality
of its generator (section 3).

**Fault-or-value form.** None. `PartialContracts` does not include `GenerateTotal`.

## 9. Opaque declarations reached by the PQXDH statements

The table below lists a selection of the axioms of the extraction that the frozen closures of the
core entry points (`pqxdh_initiate` and `pqxdh_accept`) and the original Full statements contain:
the leaves that the contracts of this file speak of, and some that need no contract. It is not a
complete list of those closures. A closure is frozen when a `#guard_msgs` check on its
`#print axioms` output, or a `guard_axioms` check against a named set of `ProtocolsTest/AxiomSets.lean`, fixes it, so that `lake build` fails
when it changes. For the core entry points, the checks are those of the spec summaries
`rust/Libsignal/Specs/Protocol/Pqxdh.lean` and `rust/Libsignal/Specs/Protocol/Kem.lean`. For the
original Full statements, they are those of `ProtocolsTest/PQXDH/FullAxioms.lean`, with one
exception. The two bounds with the fault term and their two `_total` corollaries have no check of
their own. The closure of each of these four is contained in the closure of the headline theorem
that uses or restates it, and `ProtocolsTest/PQXDH/SecurityAxioms.lean` checks the closures of the
two headlines `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted` and of their two ε-form
corollaries `pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted`. The outputs of
those checks are the complete closures of these four statements. Each closure has 49 names: 45
declarations of the extraction, together with `propext`, `Classical.choice`, `Quot.sound` and
`sorryAx`. Besides the declarations in the table, the 45 include declarations that the security
statements share with the callers' steps: leaves of `uuid`, of `prost`, of byte buffers and vectors,
and of the dictionaries of the prekey records, such as `uuid.parser.Uuid.try_parse` and
`prost.message.Message.decode.external` (under `bobStep_ok`). The session set-up reaches further
extraction leaves outside those closures, such as `spqr.initial_state` (section 12). The named
sets in `ProtocolsTest/AxiomSets.lean` (including `aliceStepAxioms`, `callerStepsAxioms`,
`recordBobStepAxioms`, `recordCallerStepsAxioms`, `recordCallerRunAxioms`, `recordSetupEqAxioms`,
`recordSessionSetupAxioms`, `subtleCallerStepsAxioms`, `subtleRecordCallerStepsAxioms` and
`subtleRecordSessionSetupAxioms`) list the closures of the callers' steps and the session set-up in
full. Bob's stores return prekey records that his step decodes with `key_pair`, so these closures also
hold the leaves that the extracted dictionaries of the prekey records reach and that no step or run
calls: `Shared0T.Insts.CoreConvertAsRef.as_ref` and
`state.signed_prekey.GenericSignedPreKey.deserialize.external`. No contract speaks of them, and the
statements assume nothing about what they return. Besides these declarations, those closures contain `propext`,
`Classical.choice` and `Quot.sound`. Among the Full realization statements, nine closures also
contain `sorryAx`: those of `uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`, their two `_total`
corollaries, `fullExp_noLostMass`, `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted`
(which restate the corollaries), and `pqxdh_secure_dh_eps_extracted` and
`pqxdh_secure_kem_eps_extracted` (which follow from the headlines).
`ProtocolsTest/PQXDH/FullAxioms.lean` checks the closure of `fullExp_noLostMass`, and
`ProtocolsTest/PQXDH/SecurityAxioms.lean` those of the two headlines and the two ε-form corollaries. This
`sorryAx` comes from the admitted statements that `Protocols/LEDGER.md` lists under "Security placeholders",
not from the extraction.

| Declaration | Covered by |
| --- | --- |
| `crypto.hkdf_sha256` | `HkdfSha256RfcContract`, and `HkdfSha256Contract`, which is proved from it (section 1) |
| `libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from` | `LibcruxPublicKeyTryFrom` (section 13), in the three statements of `Protocols/PQXDH/Correctness.lean` and in all restated code-side security bounds (section 20); in `Protocols/PQXDH/Correctness/Full.lean` and `WrapperRun.lean`, through the extracted `encapsulate`, by `KyberEncapsBadLength` and `KyberEncapsBackend` (section 4) inside `CoreContracts`. `pqxdh_keyAgreement_correct_extracted` also takes `KyberDeltaCorrectAfterGenerate` (section 6); the specialized `pqxdh_correct_extracted` takes `LibcruxKyberDeltaCorrect` (section 19), `CoinsDrawsUniform`, and `LibcruxCiphertextRoundTrip` (section 13) and derives it; session set-up takes no agreement bound. Both `wrapperAgreement_*` take `KyberDeltaCorrectAfterGenerate` too, and `jointKeyAgreement_extracted` takes `KyberDeltaCorrect` (section 6). The KEM-route code-side security bounds take `LibcruxKyberDeltaCorrect` (section 19) and `LibcruxCiphertextRoundTrip` (section 13) |
| `libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from`, `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from` | `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom` (section 13), in the three statements of `Protocols/PQXDH/Correctness.lean`, `uakeInitiator_secure_dh`, `fullExp_noLostMass`, the two `_total` security corollaries, and the two headlines (`uakeInitiator_secure_kem` takes `LibcruxCiphertextRoundTrip` and `LibcruxKyberDeltaCorrect` instead); in `Correctness/Full.lean` and `WrapperRun.lean`, through `KyberDecaps` (section 4) inside `CoreContracts` |
| `libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref`, `libcrux_ml_kem.mlkem1024.kyber.encapsulate` | `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal` (section 13), in the three statements of `Protocols/PQXDH/Correctness.lean` and in all restated code-side security bounds; in `Correctness/Full.lean` and `WrapperRun.lean`, through the extracted `encapsulate` as above |
| `libcrux_ml_kem.mlkem1024.kyber.decapsulate` | `LibcruxKyberDecapsTotal` (section 13), in the three statements of `Protocols/PQXDH/Correctness.lean`, `uakeInitiator_secure_dh`, `fullExp_noLostMass`, the two `_total` security corollaries, and the two headlines (`uakeInitiator_secure_kem` takes `LibcruxKyberDeltaCorrect` instead); in `Correctness/Full.lean` and `WrapperRun.lean`, through `KyberDecaps` as above |
| `libcrux_ml_kem.types.MlKemPublicKey`, `libcrux_ml_kem.types.MlKemPrivateKey`, `libcrux_ml_kem.types.MlKemCiphertext` | none needed: an axiom that declares a type claims only that the type exists |
| `curve.curve25519.sha512_parts` (SHA-512 of byte slices; the helper that the translation patch `core-curve_curve25519-sha512_parts` adds) | `Sha512PartsTotal` (section 21) names it alone; through the extracted signer and verifier it also underlies `SignTotal`, `SignVerify`, and `VerifyTotal` (section 7) |
| `x25519_dalek.x25519.StaticSecret`, `x25519_dalek.x25519.PublicKey`, `x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from`, `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from`, `x25519_dalek.x25519.PublicKey.as_bytes` | `X25519SecretContract` (section 11); the bodies of `public_key` and `generate` call them, and that of `calculate_agreement` calls `StaticSecret::from`, see below |
| `x25519_dalek.x25519.StaticSecret.to_bytes` | `X25519SecretContract` (section 11); the body of `generate` calls it, see below |
| `x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from` (`x25519-dalek` 3.0.0, `src/x25519.rs:34-39`), `x25519_dalek.x25519.StaticSecret.diffie_hellman` (`:212-214`), `x25519_dalek.x25519.SharedSecret.as_bytes` (`:297-299`) | `X25519AgreementContract` (section 16); the body of `calculate_agreement` calls them, see below |
| `x25519_dalek.x25519.SharedSecret` (`x25519-dalek` 3.0.0, `src/x25519.rs:286`) | none needed for the type; `X25519AgreementContract` states what the functions above do on its values (section 16) |
| `RustAx.subtle` (`ForHumans.Specs.External.Subtle.Contract` in `dalek-cryptography/curve25519-dalek`) | upstream's axiomatized specifications for `subtle` (`From<Choice> for bool`, `ConstantTimeEq`, etc.), replacing our former hand models of `Choice`, `From<Choice> for bool`, and `ConstantTimeEq` for `u8` and `[T]`; enters proofs that call `PublicKey.eq_ok`, `calculate_agreement`, or `is_torsion_free` (`Protocols/LEDGER.md`) |
| `core.num.niche_types.NonZeroU8Inner`, `core.num.nonzero.NonZero` | none needed, see below |

Ten of the opaque functions in these closures and in the closures of the callers' steps,
session set-up, and the specialized first-message correctness statement `pqxdh_correct_extracted`
are libsignal's own code without a Lean body, not functions of outside libraries
(`extraction-notes.md`, "Own code without a body"). Five of them have explicit contracts at the
extraction boundary: the translation-patch adapter `crypto::hkdf_sha256` (one call to `hkdf`),
the translation-patch adapter `curve25519::sha512_parts` of libsignal-core (an `update` loop and
`finalize` over `sha2`, constrained directly by `Sha512PartsTotal` and through the signer/verifier
by the signature contracts), the translation-patch adapter `crypto::hmac_sha256_parts` of
libsignal-protocol (an `update` loop and `finalize` over `hmac` and `sha2`, constrained by
`HmacSha256PartsContract`), and Signal's two `signal_crypto::aes_cbc` wrappers
(`aes_256_cbc_encrypt` and `aes_256_cbc_decrypt` in `rust/crypto/src/aes_cbc.rs`, which choose
CBC mode, PKCS#7 padding, and length checks over `aes` and `cbc`, left opaque because extraction
fails on `cbc::Decryptor`, and constrained by `Aes256CbcContract`). `PrivateKey::calculate_signature`, `PublicKey::verify_signature_for_multipart_message`,
`PrivateKey::calculate_agreement` and `PublicKey::is_torsion_free` have extracted bodies, which
call the items of x25519-dalek and curve25519-dalek in the table above. `encapsulate` and
`decapsulate` of `kem::kyber1024::Parameters` now have extracted bodies. The three types and six
functions of `libcrux-ml-kem` that they call appear in the table above. In particular, the
extracted bodies of `PrivateKey::calculate_signature` and
`PublicKey::verify_signature_for_multipart_message` are libsignal's own XEdDSA algorithm in
`rust/core/src/curve/curve25519.rs`, not a thin wrapper around a library call. Five have no
contract and no hypothesis speaks of them: the `prost::Message` methods of
`proto::storage::SessionStructure` (`clear`, `encode_raw`, `encoded_len` and `merge_field`),
generated at build time by `prost-build` from `rust/protocol/src/proto/storage.proto`, and the
default trait method `GenericSignedPreKey::deserialize` of libsignal-protocol, which only the
dictionaries of the prekey records reach and which no step or run calls.

**Checked here.**

- The contracts constrain the same constants that the entry points and the Full realization call. The
  closures of `SignatureContracts` and `PartialContracts` name the leaves that the extracted signer
  and verifier call: `curve.curve25519.sha512_parts` (in `rust/Libsignal/Translated/Core/FunsExternal.lean`)
  and, for the signer, the `x25519-dalek` items that `curve25519::PrivateKey::from` and its own call
  of `StaticSecret::to_bytes` reach. The closure of `GenerateTotal` does not name `sha512_parts`:
  besides `propext`, `Classical.choice` and `Quot.sound`, it contains only the six outside items that
  `generate` calls, two types and four functions of `x25519-dalek` (below), which the signer's
  closure shares.
  `rust/Libsignal/Translated/Protocol/FunsExternal.lean` declares no axiom for the curve functions in
  the table above. `rust/Libsignal/Translated/Core/CurveProvider.lean` makes the root names
  `curve.KeyPair.generate`, `curve.PrivateKey.public_key`, `curve.PrivateKey.calculate_agreement`,
  `curve.PublicKey.is_torsion_free`, `curve.PrivateKey.calculate_signature`,
  `curve.PrivateKey.calculate_signature_for_multipart_message` and
  `curve.PublicKey.verify_signature_for_multipart_message`, the names that the contracts use,
  abbreviations of Core's generated definitions `libsignal_core.curve.KeyPair.generate` and so on.
  `KeyPair::calculate_agreement` has no root name. So a caller of any of these functions reaches the
  definition that the contracts' name abbreviates. Core's translated body of `is_canonical` calls
  `libsignal_core.curve.PublicKey.is_torsion_free`. `initiate` and `kyberKemAfterGenerate` call
  `curve.KeyPair.generate`, the declaration that `GenerateTotal` names.
- The ten declarations of `x25519-dalek` 3.0.0 in the table remain opaque items called by the
  extracted bodies of `PrivateKey::public_key`, `KeyPair::generate`, and
  `PrivateKey::calculate_agreement` (`rust/Libsignal/Translated/Core/Funs.lean`). The four
  `curve25519-dalek` declarations (`clamp_integer`, `EdwardsPoint`, `MontgomeryPoint::to_edwards`,
  and `EdwardsPoint::is_torsion_free`) are no longer opaque: `Core/TypesExternal.lean` and
  `Core/FunsExternal.lean` bind them as abbreviations of upstream
  `dalek-cryptography/curve25519-dalek`'s extracted Lean definitions on the serial `64bit-tables`
  backend, so they do not appear in any axiom closure. `StaticSecret`, `PublicKey`, and
  `SharedSecret` are declared in `rust/Libsignal/Translated/Core/TypesExternal.lean`, and the seven
  `x25519-dalek` functions in `rust/Libsignal/Translated/Core/FunsExternal.lean`. `X25519SecretContract`
  and `X25519AgreementContract` state the facts about them that the proofs use; sections 11 and 16
  review them and cite the lines of their source, while sections 10 and 17 record how upstream
  `dalek-cryptography/curve25519-dalek` discharges clamping and the torsion check together with
  their two recorded scope gaps.
- The two `key_length` methods of `kem::Public` and `kem::Secret` have extracted definitions
  (`rust/Libsignal/Translated/Protocol/Funs.lean`) that depend on no axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`. So they are not in the closures above. They are fields of
  the `KeyKind` instances. The handshake entry points take Kyber keys as values. Bob's caller
  (`bobStep`, and with it `callerRunWith` and the session set-up) loads a Kyber prekey record and runs
  `key_pair`. This decodes the public and secret keys with `kem.Key.deserialize`. After reading the type byte, the decoder calls the
  corresponding `KeyKind.key_length` method and checks the length of the tagged key. For
  Kyber1024, the public key material has 1568 bytes and the secret key material has 3168 bytes.
  The two methods have extracted definitions.
- The four `SessionStructure` methods (`clear`, `encode_raw`, `encoded_len` and `merge_field` on
  `proto.storage.SessionStructure.Insts.ProstMessageMessage`) and the generic `prost` message
  functions beside them (`prost.message.Message.decode.external`, `encode.external` and
  `encode_to_vec.external`) enter the closures of the callers' steps and session set-up through
  `reuse_matching_session`. Through `SessionRecord::promote_matching_session`, its helpers pass the
  `SessionStructure` instance to `decode.default` and `encode_to_vec.default`
  (`rust/Libsignal/Translated/Protocol/Funs.lean:577-602`, `:7327-7330`, `:7424-7428`,
  `:7492-7512`). No hypothesis speaks of any of the four generated `SessionStructure` methods
  (`clear`, `encode_raw`, `encoded_len`, `merge_field`), and no honest-run or security-headline
  statement constrains `decode.external`, `encode.external`, or `encode_to_vec.external`. The
  default models ignore the `SessionStructure` instance and call the `.external` constants
  (`rust/Libsignal/Translated/Protocol/FunsExternal.lean:864-910`). On the honest run, the
  statements pass the fresh session record `SessionRecord::new_fresh`, and
  `reuse_matching_session_new_fresh`
  (`rust/Libsignal/Proofs/Protocol/SessionCore/ReuseMatchingSession.lean`) proves that
  `reuse_matching_session` returns `Ok false` on that record without entering the decoding or
  archiving branches. Separately, the standalone stored-session promotion specifications
  (`PromoteMatchingSession.lean`, `ReuseMatchingSession.lean`, `PromotionFacts.lean`, section 22)
  condition only on path-guarded per-input factual trace premises (not contracts) on executed
  `decode.external` and `encode_to_vec.external` calls on non-matching archive branches, while
  `promote_matching_session_current_hit_spec` proves Branch 1 with `0 sorryAx` and zero `prost` or
  `alloc` premises.
- The two `NonZero` axioms are types from Rust's `core` that have no Lean body:
  `rust/Libsignal/Translated/Core/TypesExternal.lean` declares them as axioms, `NonZeroU8Inner` of
  type `Type` and `NonZero` as a type with two type arguments. That file also declares a third such
  type, `core.num.niche_types.NonZeroU64Inner`, which no Lean file under `Protocols/` or
  `ProtocolsTest/` names. The `DeviceId` of a `ProtocolAddress` holds a value of
  `core.num.nonzero.NonZero Std.U8 core.num.niche_types.NonZeroU8Inner`, and the function that
  builds such a value, `core.num.nonzero.NonZero.new`, is an outside function without a body too
  (`rust/Libsignal/Translated/Core/FunsExternal.lean`). So Lean has no concrete device id or
  address. Variants of `SignalProtocolError` carry an address, and the statements of the callers'
  steps take addresses as inputs and quantify over them. An axiom that declares a type claims only
  that the type exists.

## 10. `ClampIntegerContract` (proved from upstream)

**Statement.** `ClampIntegerContract` in `Protocols/PQXDH/Contracts.lean`. For every 32-byte array `b`,
the call `curve25519_dalek.scalar.clamp_integer b` returns the array whose bytes are the 32
little-endian bytes of RFC 7748's `decodeScalar25519` of the bytes of `b`:

```lean
∀ b : Array U8 32#usize, curve25519_dalek.scalar.clamp_integer b =
  .ok (Array.ofVector (n := 32#usize)
    (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 b.toVector)))
```

`decodeScalar25519` (RFC 7748 §5), as upstream `dalek-cryptography/curve25519-dalek` defines it
(`ForHumans.Specs.X25519`), reads the bytes as a little-endian number, clears its bits 0, 1, 2
and 255 and sets bit 254. Upstream's `Array.toVector` (`ForHumans.Specs.Representation.Array`) and
`Array.ofVector` (`Proofs.ToAeneas.Array`) convert between 32-byte Aeneas arrays and
`Vector UInt8 32`. `ClampIntegerContract` is no longer a
hypothesis: `clampIntegerContract` (`Protocols/PQXDH/Contracts.lean`) proves it unconditionally from
upstream's `Curve25519Dalek.scalar.clamp_integer_spec` using only Lean's three standard axioms. The
earlier idempotence form follows as `ClampIntegerContract.idem`, by `Protocols.PQXDH.clamp_clamp`
(`Protocols/PQXDH/X25519.lean`).

**Stands for.** `clamp_integer` of `curve25519-dalek` 5.0.0 (`src/scalar.rs:1407-1412`), bound in
`rust/Libsignal/Translated/Core/FunsExternal.lean` as an abbreviation of upstream
`Curve25519Dalek.scalar.clamp_integer` (commit `0040d7b0`). `src/scalar.rs`'s `clamp_integer` body
matches crates.io `curve25519-dalek` 5.0.0 byte-for-byte. `curve25519::PrivateKey::new`
(`rust/core/src/curve/curve25519.rs:34`) and `From<[u8; 32]> for curve25519::PrivateKey`
(`curve25519.rs:170-174`) call it, so `KeyPair::generate`, `PrivateKey::public_key` and
`PrivateKey::calculate_agreement` reach it.

**Checked here.**

- `clamp_integer` is a `const fn` on a `[u8; 32]`. Its body in crates.io 5.0.0 matches commit
  `0040d7b0` byte-for-byte, and no upstream translation patch changes it.
- Lean proves `clampIntegerContract : ClampIntegerContract` directly from upstream's
  `Curve25519Dalek.scalar.clamp_integer_spec` (`Protocols/PQXDH/Contracts.lean`), with closure
  `standardAxioms` (no `RustAx.subtle` and no opaque leaf).
- Test vectors (`ProtocolsTest/PQXDH/X25519Vectors.lean`). The two input scalars of RFC 7748 §5.2
  are transcribed from the RFC's hexadecimal strings. The RFC gives their clamped values only as
  decimal integers, so the clamped arrays are derived: the 32 little-endian bytes of these integers.
  With no premise, `clamp_vector₁`, `clamp_vector₂`, and `clamp_integer_vectors` prove that the
  extracted `clamp_integer` call returns these clamped arrays.

**Gaps.** None for `clamp_integer` itself. A statement about the distribution of the generated key
needs, besides the value of the clamp, the distribution of the drawn bytes (#84).

**Discharge.** Proved from upstream `dalek-cryptography/curve25519-dalek`'s `clamp_integer_spec`
(`clampIntegerContract` in `Protocols/PQXDH/Contracts.lean`).

**Fault-or-value form.** None of its own; the proved equation gives both totality and exact output.

## 11. `X25519SecretContract`

**Statement.** `X25519SecretContract` in `Protocols/PQXDH/Contracts.lean`, with two clauses. First,
for every 32-byte array `x`, `StaticSecret::from` on `x` returns a secret `s`, and
`StaticSecret::to_bytes` on `s` returns `x`. Second, for every secret `s`, `to_bytes` on `s` returns
some bytes `x`, `PublicKey::from(&StaticSecret)` on `s` returns a public key `pk`, and
`PublicKey::as_bytes` on `pk` returns the bytes `X25519(x, 9)`:

```lean
(∀ x : Array U8 32#usize, ∃ s,
  x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from x = .ok s ∧
  x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x) ∧
∀ s : x25519_dalek.x25519.StaticSecret, ∃ x pk,
  x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x ∧
  x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from s = .ok pk ∧
  x25519_dalek.x25519.PublicKey.as_bytes pk =
    .ok (Array.ofVector (n := 32#usize)
      (curve25519.X25519 x.toVector (curve25519.encodeUCoordinate 9)))
```

`X25519` is the function of RFC 7748 §5 as upstream `dalek-cryptography/curve25519-dalek` defines
it (`ForHumans.Specs.X25519`, with its properties in `Proofs.Curve25519.X25519`): it clamps the
scalar, decodes the u-coordinate, runs the Montgomery ladder and encodes the result. `9` is the
encoded u-coordinate of the base point, so the second clause is RFC 7748 §6.1's
`K_A = X25519(a, 9)`. The earlier form of the second clause (the derivation and `as_bytes` return)
follows as `X25519SecretContract.derive_total`.

The contract was first stated with local conversions that read and write byte `i` of the array as
byte `i` of the byte string (`UInt8.ofNat` and `BitVec.ofNat 8`). `x25519_conversion_eq`
(`Protocols/PQXDH/Curve25519Bytes.lean`) proves that these conversions equal `Array.toVector` and
`Array.ofVector` on every input, and that the X25519 result on the base point is the same with
either pair. So the restatement keeps the meaning of the contract.

**Stands for.** Items of `x25519-dalek` 3.0.0 that the extraction declares without a body
(`rust/Libsignal/Translated/Core/FunsExternal.lean` and `TypesExternal.lean`): the types
`StaticSecret` (`src/x25519.rs:206`) and `PublicKey` (`:32`), `From<[u8; 32]> for StaticSecret`
(`:247-252`), `StaticSecret::to_bytes` (`:235-237`), `From<&StaticSecret> for PublicKey` (`:255-260`)
and `PublicKey::as_bytes` (`:50-52`). In libsignal-core, `curve25519::PrivateKey::new`,
`derive_public_key_bytes`, `private_key_bytes` and `From<[u8; 32]> for curve25519::PrivateKey` call them
(`rust/core/src/curve/curve25519.rs:36`, `:161-174`).

**Checked here.**

- `StaticSecret` is a tuple struct around a `[u8; 32]`. `From<[u8; 32]>` stores the array, and
  `to_bytes` returns the field. Neither has a panic path.
- `PublicKey` is a tuple struct around a `MontgomeryPoint`. `PublicKey::as_bytes` returns
  `self.0.as_bytes()`, and `MontgomeryPoint::as_bytes` returns a reference to the point's 32-byte
  field (`curve25519-dalek` 5.0.0, `src/montgomery.rs:214-216`).
- `From<&StaticSecret> for PublicKey` computes
  `EdwardsPoint::mul_base_clamped(secret.0).to_montgomery()`: the u-coordinate of the clamped
  multiple of the Edwards base point.
- Test vectors (`ProtocolsTest/PQXDH/X25519Vectors.lean`). `X25519_vectors` carries upstream's
  kernel checks of `X25519` on Alice's and Bob's keys of RFC 7748 §6.1 to the arrays, and under
  the x25519-dalek contracts (with `clampIntegerContract`), `alice_rfc7748` shows that libsignal's
  `public_key` returns Alice's public key on her private key.

**From the source.** Upstream `dalek-cryptography/curve25519-dalek` proves that the u-coordinate of
the clamped multiple of the Edwards base point is `X25519` on the base point
(`curve25519.x25519Nat_basepoint_edwards`); the contract trusts that `x25519-dalek` calls dalek's
code and that `EdwardsPoint::mul_base_clamped` and `EdwardsPoint::to_montgomery` do not panic.

**Gaps.** In Lean `StaticSecret` is opaque, so the second clause is stated for every value of that
type. In Rust a `StaticSecret` is 32 bytes.

**If false.** `generateTotal_of_contracts`, `agreementDerived_of_contracts`,
`agreementTotal_of_contracts` and `derivedCanonical_of_contracts` give nothing. The three
correctness statements, which take the contract, then say nothing about production, and nothing
supports the hypothesis `GenerateTotal` of the statements that take it (section 8). The proofs use
the second clause only on secrets that `StaticSecret::from` returns. A failure of the second clause
only on other values of the opaque type would make the contract false and lose these proofs, but
would say nothing against `GenerateTotal`: `generate` makes no call on such a value.

**Discharge.** An extraction or a verification of `x25519-dalek` 3.0.0, with upstream's
`x25519Nat_basepoint_edwards`. Upstream `dalek-cryptography/curve25519-dalek` contains the source
of `x25519-dalek` but no Lean translation of it, so importing upstream does not discharge this
contract.

**Fault-or-value form.** None of its own. The first clause also gives the fault-or-value form of the
round trip: if `StaticSecret::from` on `x` returns `s`, then `to_bytes` on `s`, when it returns,
returns `x`.

## 12. `InitialStateContract`

**Statement.** `InitialStateContract` in `Protocols/PQXDH/Correctness/SessionSetup.lean`. For every `spqr.Params`
record `p` with `p.version = .V1` and `p.auth_key.length + 32 ≤ Usize.max`, the call
`spqr.initial_state p` returns, and its result is `.Ok v` for some byte vector `v`. An outer return
with an inner `Err` does not satisfy it. It is a proposed assumption: a proposition that
`sessionSetup_returnsSessions` takes as its hypothesis `hInit`. No axiom states it.

**Stands for.** `spqr::initial_state` of SPQR 1.6.0 (`src/lib.rs`, line 211), which the extraction
declares without a body (`rust/Libsignal/Translated/Protocol/FunsExternal.lean`). libsignal calls it
once in each session set-up:

- `initialize_initiator_session` (`rust/protocol/src/ratchet.rs:83-96`), with direction `A2B`;
- `initialize_recipient_session` (`ratchet.rs:146-159`), with direction `B2A`.

Both calls pass `version: Version::V1`, `min_version: Version::V1`, the PQR key of the handshake,
which has 32 bytes, as `auth_key`, and `chain_params: spqr_chain_params(self_session)`. Both turn an
error into `SignalProtocolError::InvalidArgument`, with a message that `format!` builds. In the
extraction `spqr_chain_params` has a body, and so has the `Default` instance of `ChainParams` that it
calls, so neither adds an assumption.

**Checked here.**

- Both call sites pass `V1` as `version` and as `min_version`, and a 32-byte array as the key. The
  two hypotheses of the contract hold for them: the key length is 32, and `32 + 32 ≤ Usize.max`. The
  directions are opposite, and the chain parameters come from `spqr_chain_params`.
- An error of the call reaches `map_err`, which builds its message with `format!` through the
  `Display` formatter of `spqr::Error`. The extraction declares that formatter without a body
  (`spqr.Error.Insts.CoreFmtDisplay.fmt`). So a returned error is not a case that a proof of the
  set-up can follow, and the contract asks for an inner `Ok`.

**From the source.** SPQR-verify is a separate project that extracts SPQR and proves specifications
of some of its functions. A clone of it has the theorems `initial_state_spec_v0` and
`initial_state_spec_v1`. The first gives an empty vector at version `V0`. The second has the two
hypotheses of the contract, version `V1` and the bound on the key length, and concludes that the call
returns an `Ok`. It also describes the decoding of the bytes and the well-formedness of the decoded
state. We did not check these theorems or their proofs.

**Gaps.**

- The contract says only that the call returns `Ok v`. It does not say what `v` is. The extraction
  contains `spqr.Params` but not SPQR's protobuf state type or its decoding relation, so no statement
  here says anything about the state that `v` encodes. A return of arbitrary bytes satisfies the
  contract.
- The upstream theorem rests on assumptions about protobuf, HKDF and HMAC. A discharge has to match
  them.
- Nothing in Lean links the definitions of SPQR-verify to this extraction.

**If false.** A fault or an inner `Err` on either call means that `start_initiator_session` or
`start_responder_session` returns no session on that input, and in production the error becomes
`InvalidArgument`. Then the progress argument of `sessionSetup_returnsSessions` fails, and the
statement says nothing about production. The statements of the handshake do not use the contract,
because they stop before the set-up.

**Discharge.** SPQR-verify's `initial_state_spec_v1` (#102). It needs matching source, types and
toolchain between the extraction and SPQR-verify, and the assumptions of the upstream theorem on
protobuf, HKDF and HMAC. This file copies no SPQR text.

**Fault-or-value form.** None.

## 13. Contracts on `libcrux-ml-kem`: `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, `LibcruxKyberDecapsTotal`

**Statements.** All six are in `Protocols/PQXDH/Contracts.lean`, one per function of
`libcrux-ml-kem` 0.0.10 that the extracted wrappers call, each at the one size that
`kem::kyber1024` uses.

- `LibcruxPublicKeyTryFrom`: on a byte slice of 1568 bytes, `MlKemPublicKey::<1568>::try_from`
  returns a key; on any other slice it returns the error `TryFromSliceError`, which the Aeneas
  library represents as `()`.
- `LibcruxPrivateKeyTryFrom`: the same for `MlKemPrivateKey::<3168>` and 3168 bytes.
- `LibcruxCiphertextTryFrom`: the same for `MlKemCiphertext::<1568>` and 1568 bytes.
- `LibcruxCiphertextAsRef`: on every ciphertext, `MlKemCiphertext::<1568>::as_ref` returns a slice
  of 1568 bytes.
- `LibcruxKyberEncapsTotal`: on every public key and every 32 bytes of randomness,
  `kyber1024::encapsulate` returns a ciphertext and a 32-byte shared secret.
- `LibcruxKyberDecapsTotal`: on every private key and every ciphertext, `kyber1024::decapsulate`
  returns a 32-byte shared secret.

A seventh contract in the same section of `Contracts.lean`, `LibcruxCiphertextRoundTrip`, states
that `MlKemCiphertext::<1568>::try_from` and `as_ref` are inverses of each other. Of the three
correctness statements, only the specialized `pqxdh_correct_extracted` takes it. See "The round
trip" below.

Each says that the call terminates without a panic. None says which key, ciphertext or secret is
returned. The three correctness statements of `Protocols/PQXDH/Correctness.lean` take all six as
hypotheses and derive `KyberEncapsBackend` and `KyberDecaps` (section 4) from them with
`kyberEncapsBackend_of_libcrux` and `kyberDecaps_of_libcrux`
(`Protocols/PQXDH/Correctness/KyberWrappers.lean`). The restated code-side security bounds also
take these narrow contracts directly rather than `CoreContracts` or `PartialContracts`:
`uakeInitiator_secure_dh`, `fullExp_noLostMass`, the two `_total` corollaries, and the two
headlines take all six, while `uakeInitiator_secure_kem` takes the three encapsulation contracts
together with `LibcruxCiphertextRoundTrip` and `LibcruxKyberDeltaCorrect` (section 20). The
statements of `Protocols/PQXDH/Correctness/Full.lean` and `WrapperRun.lean` still take
`KyberEncapsBackend` and `KyberDecaps` as fields of `CoreContracts`.

**Stands for.** The items of `libcrux-ml-kem` 0.0.10 (`Cargo.lock:2512-2515`) that the extracted
`encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` call
(`rust/Libsignal/Translated/Protocol/Funs.lean`; `rust/protocol/src/kem/kyber1024.rs:31-54`,
patched `:31-63`). The extraction declares them without a body
(`rust/Libsignal/Translated/Protocol/FunsExternal.lean`, `TypesExternal.lean`): the types
`MlKemPublicKey`, `MlKemPrivateKey` and `MlKemCiphertext`, the three `TryFrom<&[u8]>` conversions,
`AsRef<[u8]>` for `MlKemCiphertext`, and `kyber1024::encapsulate` and `kyber1024::decapsulate`.

**Checked here.**

- The three types come from one macro, `impl_generic_struct!` (`src/types.rs:1-136`), instantiated
  at `:138` (`MlKemCiphertext`), `:139` (`MlKemPrivateKey`) and `:140` (`MlKemPublicKey`). Each
  wraps a field `value: [u8; SIZE]` (`:5-7`).
- `try_from` converts the slice into `[u8; SIZE]` with `value.try_into()`, returns
  `Ok(Self { value })` on success, and passes the error through unchanged (`src/types.rs:45-54`).
  Converting a slice to an array succeeds exactly when the lengths are equal, so both directions of
  the three `try_from` contracts hold.
- `as_ref` returns `&self.value` (`src/types.rs:15-21`), a slice of `SIZE` bytes.
- `kyber1024::encapsulate` (`src/mlkem1024.rs:646-665`) and `kyber1024::decapsulate` (`:671-694`)
  return `(MlKem1024Ciphertext, MlKemSharedSecret)` and `MlKemSharedSecret`, with no `Result`. The
  shared secret is a `[u8; 32]` (`src/constants.rs:14`). `src/lib.rs:104-114` re-exports them as
  `kyber1024::{encapsulate, decapsulate}`.
- The extracted `encapsulate` converts the key before the 32 randomness draws and calls libcrux
  after them. The extracted `decapsulate` converts the key before the ciphertext.
- Lean proves the three wrapper statements of section 4 from the six contracts without `sorry`:
  - `kyberEncapsBadLength_of_libcrux` follows from the error direction of `LibcruxPublicKeyTryFrom`
    alone, for every generator;
  - `kyberEncapsBackend_of_libcrux` follows from the success direction of `LibcruxPublicKeyTryFrom`,
    `LibcruxKyberEncapsTotal`, `LibcruxCiphertextAsRef` and the `next_u32` clause of `RngTotal`;
  - `kyberDecaps_of_libcrux` follows from `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`
    and `LibcruxKyberDecapsTotal`.
- The fixtures in the same file also establish the order of the checks. Even with a generator whose
  every call diverges, encapsulation on the empty key returns the error. On an empty key and an
  empty ciphertext, decapsulation returns `BadKeyLength` using `LibcruxPrivateKeyTryFrom` alone.

**The random draws and the `rand` pin.** Production calls `csprng.random()` for the 32 bytes of
encapsulation randomness. `Rng::random` reaches the `rand` 0.9 traits `Distribution` and `Rng`,
which refer to each other. Aeneas does not support mutually recursive trait declarations (as noted
in the `Why:` line of the patch). The translation patch
`protocol-kem_kyber1024-Parameters-encapsulate-random` replaces the call with a loop that fills
index `i`, for `i` from 0 to 31, with `csprng.next_u32() as u8`. Under `rand` 0.9.4 this is the
same program: `Rng::random` calls `StandardUniform.sample(self)` (`src/rng.rs:94-100`), sampling
`[T; N]` calls `array::from_fn(|_| rng.random())` (`src/distr/other.rs:295-303`) in ascending index
order (`core/src/array/mod.rs:99-100` of the `nightly-2026-09-17` library source), and sampling a
`u8` computes `rng.next_u32() as u8` (`src/distr/integer.rs:28-33`).

In Lean, the write order comes from the range traversal `0..32` and the per-step invariant
`encapsulate_loop_inv`. The fixture `encapsulate_loop_trace_fixture` runs the extracted loop on a
counting generator whose `next_u32` returns `256 + n` in state `n` while `next_u64` and
`fill_bytes` diverge, starting from an array of `0xFF` bytes. The loop ends in state `32` with the
bytes `0, 1, …, 31`. The fixture therefore distinguishes `next_u32` from `next_u64` and
`fill_bytes` (a call to either diverges), detects any skipped write including index `0` (since
`0xFF` is not among `0, …, 31`), and confirms both low-byte truncation of `256, …, 287` and the 32
draws recorded in final state `32`. Because this equivalence relies on crate internals, a `rand`
version update can break it without a build error. It must be checked again whenever `rand` changes
in `Cargo.lock`.

**From the source.** Termination of the two Kyber functions, as section 4 describes: the sampling of
the public matrix has an unbounded loop (`src/sampling.rs:75-105`, marked
`verification_status(lax)` at `:74`).

**The round trip.** `LibcruxCiphertextRoundTrip` states, for every slice `s` and every
ciphertext `ct`, that `try_from` on `s` returns `ct` exactly when `as_ref` on `ct` returns `s`. In
the source the ciphertext is the struct with the single field `value: [u8; 1568]`
(`src/types.rs:5-7`, instantiated at `:138`): `try_from` copies the slice into `value`
(`:45-54`), and `as_ref` returns `&self.value` (`:15-21`). So both directions hold. The direction
from `try_from` to `as_ref` says that converting bytes to a ciphertext and back gives the same
bytes. The other direction says that the bytes determine the ciphertext, a claim about an opaque
type. Together with `LibcruxCiphertextTryFrom` and `LibcruxCiphertextAsRef`,
`LibcruxCiphertextRoundTrip` puts the 1568-byte slices and the ciphertexts in one-to-one
correspondence.

`pqxdh_keyAgreement_correct_extracted` and `sessionSetup_returnsSessions` do not take this
contract. For key agreement, the only link between the secret from Alice's encapsulation and the
secret from Bob's decapsulation is `KyberDeltaCorrectAfterGenerate` (section 6). The specialized
`pqxdh_correct_extracted` takes it together with `CoinsDrawsUniform` and
`LibcruxKyberDeltaCorrect`, and derives `KyberDeltaCorrectAfterGenerate` from them with
`kyberDeltaAfterGenerate_of_libcrux`. That contract is stated over libsignal's `kem::Key` encapsulation and decapsulation,
which call the extracted wrappers, so it already covers the whole chain from libcrux's
`encapsulate` through `as_ref`, serialization, deserialization and `try_from` to libcrux's
`decapsulate`. The round trip is used by `decapsulate_of_exported` in
`Protocols/PQXDH/Correctness/KyberWrappers.lean`, by `kyberDeltaAfterGenerate_of_contracts` in
`Protocols/PQXDH/Security/Requirements.lean`, by `kyberDeltaAfterGenerate_of_libcrux` in
`Protocols/PQXDH/MessageCipher.lean` for `pqxdh_correct_extracted`, and as a premise of the KEM-route code-side security
bounds (`uakeInitiator_secure_kem`, `uakeInitiator_secure_kem_total`, and
`pqxdh_secure_kem_extracted` through `ExtractedKEMContracts.ctRoundTrip`). On the bytes that
`as_ref` exports from a ciphertext, the extracted `decapsulate` returns the bytes of libcrux's
`kyber1024::decapsulate` on that same ciphertext. `decapsulate_of_exported` uses only the direction
from `as_ref` to `try_from`.
A restatement of `KyberDeltaCorrectAfterGenerate` over libcrux's own functions would need this step.
On libsignal's side, the round trip of `kem::Ciphertext` needs no contract:
`kem.Ciphertext.deserialize_serialize` (`rust/Libsignal/Proofs/Protocol/Kem/Ciphertext.lean`) proves
it from the extracted code.

`MlKemPublicKey::<1568>` and `MlKemPrivateKey::<3168>` have `try_from` in the closures but no
`as_ref`, because the wrappers never export a key. The source defines both conversions for all three
types with one macro: a single field `value` (`src/types.rs:5-7`), `as_ref` returning it
(`:15-21`), `try_from` on a slice of the right length storing its bytes in `value` (`:45-54`), and
the three instantiations (`:138-140`). So for the keys too, the bytes that `try_from` accepts are
the bytes that `as_ref` returns. The extracted interface says less: it has no `as_ref` on a key, so
over its key names only the injectivity of `try_from` on slices of the right length can be stated.
No proof uses injectivity, so no Lean contract states it.

**The six contracts can hold together.** The six contracts are jointly consistent. Consider a model
in which the three types are byte arrays of the stated sizes, each `try_from` tests the length and
copies the bytes, `as_ref` returns the bytes of the ciphertext, and `encapsulate` and `decapsulate`
are total functions of the required types (for example, constant functions). Every one of the six
contracts holds in this model, and so does `LibcruxCiphertextRoundTrip`. Here `try_from s` returns
the array holding the bytes of `s` and `as_ref` returns those bytes, so each side of the equivalence
states that `ct` has the bytes of `s`. Because Lean cannot check this model against declarations
without a body, this consistency argument remains prose.

**Gaps.** The contracts say nothing about the values returned, so they give no correctness of
Kyber. That role belongs to `KyberDeltaCorrectAfterGenerate`. Termination is trusted (section 4).
Each `try_from` contract states both directions: the honest run uses only the success direction,
while the error direction gives the rejection branches of `KyberEncapsBadLength` and `KyberDecaps`.

**If false.** Each of the six contracts is quantified over all inputs of its function. One
counterexample falsifies the premise as a whole, so a correctness statement that takes it as a
hypothesis can no longer be applied. This holds not only for the run that reaches the
counterexample, which faults, but also for runs on other inputs, which would not. The wrapper
statements of section 4 lose their proof from these contracts in the same way.

**Discharge.** A model or an extraction of the three conversions and of `as_ref`, which are short
and have no loop. For `kyber1024::encapsulate` and `decapsulate`, a model of libcrux's Kyber-1024
with a proof of termination, or one of the routes of section 4.

**Fault-or-value form.** None of their own. The `try_from` and `as_ref` contracts are about
functions with a single value on each input, so they also give what a returning call returns.

## 14. `UuidTryParseTotal` and `AddressFitsInMemory`

**Statements.** `UuidTryParseTotal` in `Protocols/PQXDH/Contracts.lean`: for every `s : Str`, the
call `uuid.parser.Uuid.try_parse s` returns a UUID or an error. `AddressFitsInMemory a` in
`Protocols/PQXDH/Defs.lean`: the name of the protocol address `a` has at most `Usize.max` bytes in
UTF-8 (`a.name.utf8ByteSize ≤ Usize.max`). The statements of the callers' steps take two premises
asserting that the account check returns. The three correctness statements replace those two
premises with `UuidTryParseTotal` and `AddressFitsInMemory` for both addresses.
`AddressFitsInMemory` is a premise on inputs, not a contract on code.

**Stands for.** The account check `IdentityKey::is_same_account`
(`rust/protocol/src/identity_key.rs:76-96`). It compares the two public keys and returns `false`
when they differ, before it reads any name. Otherwise it reads each address name as a `&str`
(`rust/core/src/address.rs:800-802`; `ProtocolAddress` is at `:769-772`) and passes it to
`ServiceId::parse_from_service_id_string` (`:263-280`; patched `:808-810`, `:777-780`, `:267-284`).
That function strips an optional `PNI:` prefix and calls `Uuid::try_parse` from `uuid` 1.23.4
(`Cargo.lock:5982-5985`) only on 36-byte inputs, the length of the hyphenated form
(`src/fmt.rs:292`).

**Checked here.**

- `Uuid::try_parse` calls `try_parse_ascii` on the input bytes (`src/parser.rs:110-112`), which
  maps every error of the private `try_parse` to `Error(ErrorKind::ParseOther)` (`:137-144`). The
  private `try_parse` matches on the length with slice patterns: 32 bytes go to `parse_simple` and
  36 bytes to `parse_hyphenated`. Length 38 enters `parse_hyphenated` only when the input is
  wrapped in braces `{...}`, and length 45 only when it starts with the lowercase prefix
  `urn:uuid:`. Every other input returns an error (`:147-163`). Both parsers check the length again
  and run bounded loops of at most 16 and 8 steps that return early on an invalid hex digit or
  hyphen (`:208-225`, `:253-275`). They index the input only below that length and index their two
  256-entry tables only with a byte (`:188-283`, tables at `:285` and `:305`). So `try_parse`
  returns on every byte slice, valid UTF-8 or not. The contract is stated for every `Str`, not only
  for 36 bytes. Restricting it to 36 bytes would change no proof.
- In the extraction a `&str` is a `Slice U8`, and a slice holds at most `Usize.max` elements
  (`Aeneas/Std/SliceDef.lean:15-18`). The conversion of the name from `String` to `&str`
  (`String::deref`) has a Lean model in `rust/Libsignal/Translated/Core/FunsExternal.lean`. It
  returns the slice of the name's bytes exactly when `AddressFitsInMemory` holds and panics
  otherwise, because a Lean `String` has no length bound. The bound counts bytes rather than
  characters (`String.length`), and it is `≤` rather than `<` because nothing adds one to the
  length. Every Rust `String` satisfies this bound.
- The fixtures in `ProtocolsTest/PQXDH/PremiseFixtures.lean` are stated for every supplied device
  identifier `d : DeviceId`, because `DeviceId` wraps an opaque `NonZero` and the file constructs
  no address. They verify that `AddressFitsInMemory` holds for a 36-byte UUID name, a 40-byte
  `PNI:` name and the one-character, two-byte name `"é"`, and that
  `a.name.utf8ByteSize ≤ U32.max` suffices on every target. Conversely,
  `exists_not_addressFitsInMemory` exhibits a string of `Usize.max + 1` letters for which the
  premise fails, showing that it is not `True`. Finally,
  `exists_name_within_char_bound_not_addressFitsInMemory` gives a name of `Usize.max / 2 + 1`
  copies of `'é'` (at most `Usize.max` characters and `2 * (Usize.max / 2 + 1)` bytes) for which
  `AddressFitsInMemory` fails for every `d`, whereas a character-count bound would accept it.

**From the source.** The UUID that `try_parse` returns is not needed: `is_same_account` compares
the two service ids, and its Boolean result passes through the run as the flag `self_session`.

**Gaps.** None for the account check itself. Its static dependencies include eleven items of the
standard library and of `subtle`: `String::deref`, `str::{len, as_bytes, split_at}`, `Result::ok`,
`Option`'s `Try::branch` and `FromResidual::from_residual`, `i32::ct_eq`, `ConstantTimeEq for [T]`,
`ConstantTimeEq for u8` and `From<Choice> for bool`. Six of them, `String::deref`,
`str::{len, as_bytes, split_at}`, `Result::ok` and `i32::ct_eq`, have a hand model in
`rust/Libsignal/Translated/Core/FunsExternal.lean` (`Protocols/LEDGER.md`, "Hand models of Rust's
standard library and `subtle`"). The other five come from upstream
`dalek-cryptography/curve25519-dalek` (`Protocols/LEDGER.md`, "Upstream
`dalek-cryptography/curve25519-dalek` trust and recorded scope gaps"). `Option`'s `Try::branch` and
`FromResidual::from_residual` are upstream's Lean definitions in `ForHumans.Specs.External.Core`,
which `rust/Libsignal/Translated/Shared/Core.lean` imports. `ConstantTimeEq for [T]`,
`ConstantTimeEq for u8` and `From<Choice> for bool` are opaque functions of upstream's
`ForHumans.Specs.External.Subtle.Contract`, which `rust/Libsignal/Translated/Crypto/FunsExternal.lean`
imports. Only upstream's axiom `RustAx.subtle` states their results, and the axiom checks of
`is_same_account_returns` (`rust/Libsignal/Specs/Protocol/IdentityKey.lean`) and
`isSameAccount_returns` (`ProtocolsTest/PQXDH/CorrectnessAxioms.lean`) list it. From the six hand
models, upstream's two definitions and `RustAx.subtle`, `is_same_account_returns`
(`rust/Libsignal/Proofs/Protocol/IdentityKey/IsSameAccount.lean`) proves that the account check
returns when `Uuid::try_parse` returns on every string and both names have at most `Usize.max`
bytes. `isSameAccount_returns` (`Protocols/PQXDH/Correctness/AccountCheck.lean`)
states the same with `UuidTryParseTotal` and `AddressFitsInMemory`, the three premises that replace
the two account-return premises in the three correctness statements. The model of `str::split_at`
panics when its index is not a character boundary. The proof shows that index 4, after the ASCII
bytes `PNI:`, is a character boundary, because the bytes of a Lean `String` are valid UTF-8.

One of the eleven, `i32::ct_eq`, sits on a dead branch. The call is guarded by unequal key types
(`rust/Libsignal/Translated/Core/Funs.lean:942-952`), and there `key_type` always returns `Djb` and
the key-type equality always returns `true` (`:816-818` and `:696-698`). Its Lean body removes an
axiom name from the closure, and the statements need no premise for it.

Another of the eleven, `Result::ok`, has a model with no step for a destructor: it returns `none` on
`Err e` for every `e`. The Rust call drops `e`, and a destructor can have side effects, fail to
terminate or panic (`E: [const] Destruct` at `library/core/src/result.rs:712`;
`library/core/src/ops/drop.rs:223-231`). The account check reaches `Result::ok` at one call site,
`Uuid::try_parse(input).ok()` (`rust/core/src/address.rs:270`, extracted at
`rust/Libsignal/Translated/Core/Funs.lean:463-464`), which runs for each of the two address names
and has `e : uuid::Error`. In `uuid` 1.23.4 that type is a struct around an enum of scalars, unit
variants and, with the `std` feature, a `&'static str` (`src/error.rs:5-38`), and the crate has no
`Drop` implementation. So the drop terminates and has no observable effect, and the model agrees
with Rust at this call. The fidelity of `Result::ok` is established for this error type only. Any
use at another error type needs the same check for that type.

**If false.** If `try_parse` faulted, the account check would fault and the callers would return no
session. `UuidTryParseTotal` is quantified over every `Str`, so a fault on any one input falsifies
the premise, and the three correctness statements then cannot be applied to any run, not only to the
run that reaches that input. `AddressFitsInMemory` is a premise on inputs: on a name too long for
memory, the statements say nothing.

**Discharge.** For `UuidTryParseTotal`, an extraction of the `uuid` parser or a model of it with a
proof that it returns. `AddressFitsInMemory` is not discharged, because it describes honest inputs.

**Fault-or-value form.** None.

## 15. The UTF-8 model of `str::to_owned`

**Statement.** `Str.Insts.AllocBorrowToOwnedString.to_owned` in
`rust/Libsignal/Translated/Protocol/FunsExternal.lean`:

```lean
def Str.Insts.AllocBorrowToOwnedString.to_owned : Str → Result String :=
  fun s =>
    let bytes : ByteArray := ⟨⟨s.val.map (fun b => UInt8.ofNat b.val)⟩⟩
    if h : bytes.IsValidUTF8 then ok ⟨bytes, h⟩ else fail .panic
```

It returns the Lean string whose bytes are those of `s` when they are valid UTF-8, and panics
otherwise. It is a model (a definition with a body), not a contract, and `#print axioms` lists
only `propext`, `Classical.choice` and `Quot.sound` for it
(`rust/Libsignal/Specs/Std/Alloc/Str.lean`). The body comes from SPQR-verify
(`SrcTranslated/FunsExternal.lean`, lines 1526-1529, commit
`77e3634640e9b56069817973232dc0b50233fd90`), so that a later import of SPQR-verify can drop this
copy. `Protocols/ATTRIBUTION.md` records the source.

**Stands for.** `<str as ToOwned>::to_owned`, which copies the bytes of a `&str` into a new `String`
(`library/alloc/src/str.rs:252-255` of the `nightly-2026-09-17` library source, whose body is
`String::from_utf8_unchecked(self.as_bytes().to_owned())`; the production toolchain 1.98.1 has no
library source here). The honest run evaluates it once, on the literal `"missing pq ciphertext"` in
`session_core::required_kyber_ciphertext` (patched `rust/protocol/src/session_core.rs:194-205`),
because `ok_or` evaluates its argument eagerly
(`translation-patches/protocol-session_core-prekey_steps.patch`). The call on
`"incoming base key is invalid"` in `pqxdh_accept` (`rust/protocol/src/pqxdh.rs:331`; patched
`:342`) lies in the rejection branch of the `is_canonical` guard. Honest runs do not evaluate it,
because derived keys pass `is_canonical`. `ProtocolsTest/PQXDH/PremiseFixtures.lean` has a fixture
for each literal.

**Checked here.**

- In the pinned Aeneas library `Str` is `Slice U8`, with no UTF-8 invariant
  (`Aeneas/Std/StringDef.lean:8`). A Lean `String` is a byte array together with a proof that it is
  valid UTF-8 (`Init/Prelude.lean:3681-3687` of Lean 4.35.0).
- A Rust `&str` is valid UTF-8. On every input that Rust can produce, the model therefore returns
  the string with the same bytes, as `to_owned` does. A byte slice that is not valid UTF-8 has no
  successful string result, so the model panics on it.
- Lean proves, in `rust/Libsignal/Proofs/Std/Alloc/Str/ToOwned.lean`: `to_owned_eq_ok_iff` (the call
  returns `t` exactly when the bytes of the slice are the UTF-8 bytes of `t`); `to_owned_toStr` (on
  `toStr t` for every string `t`, the call returns `t`); `to_owned_invalid` (the single byte `0xFF`
  panics); and `not_to_owned_total`. The fixtures in `ProtocolsTest/PQXDH/PremiseFixtures.lean`
  apply `to_owned_toStr` to the two literals above and to the non-ASCII `"héllo ∀"`.

**Gaps.** Like the rest of the extraction, the model does not represent running out of memory. The
Rust call has no panic branch. The model panics only on inputs that no Rust `&str` holds.

**If false.** Because the model is a definition, the question is whether it is faithful, which the
checks above address.

**Discharge.** None needed for a body. The link to Rust is the reading above.

**Fault-or-value form.** None.

## 16. `X25519AgreementContract`

**Statement.** `X25519AgreementContract` in `Protocols/PQXDH/Contracts.lean`, with two clauses. First,
for every 32-byte array `b`, `From<[u8; 32]> for PublicKey` on `b` returns a public key `pk`, and
`PublicKey::as_bytes` on `pk` returns `b`. Second, for every secret `s` whose bytes (`to_bytes`) are
`x` and every public key `pk` whose bytes (`as_bytes`) are `b`, `StaticSecret::diffie_hellman` on `s`
and `pk` returns a shared secret `ss`, and `SharedSecret::as_bytes` on `ss` returns the bytes
`X25519(x, b)`:

```lean
(∀ b : Array U8 32#usize, ∃ pk,
  x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from b = .ok pk ∧
  x25519_dalek.x25519.PublicKey.as_bytes pk = .ok b) ∧
∀ (s : x25519_dalek.x25519.StaticSecret) (pk : x25519_dalek.x25519.PublicKey)
  (x b : Array U8 32#usize),
  x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x →
  x25519_dalek.x25519.PublicKey.as_bytes pk = .ok b →
  ∃ ss, x25519_dalek.x25519.StaticSecret.diffie_hellman s pk = .ok ss ∧
    x25519_dalek.x25519.SharedSecret.as_bytes ss =
      .ok (Array.ofVector (n := 32#usize) (curve25519.X25519 x.toVector b.toVector))
```

This is the X25519 function of RFC 7748 §5, used as the key agreement of §6.1. `X25519`,
`Array.toVector`, and `Array.ofVector` are as in sections 10 and 11. The last clause of
`x25519_conversion_eq` shows that the X25519 result on arbitrary peer bytes is the same as with the
local index-by-index conversions of the first statement, so the restatement keeps the meaning of
this contract too.

**Stands for.** Items of `x25519-dalek` 3.0.0 that the extraction declares without a body
(`rust/Libsignal/Translated/Core/FunsExternal.lean` and `TypesExternal.lean`): the type
`SharedSecret` (`src/x25519.rs:286`), `From<[u8; 32]> for PublicKey` (`:34-39`),
`PublicKey::as_bytes` (`:50-52`), `StaticSecret::diffie_hellman` (`:212-214`) and
`SharedSecret::as_bytes` (`:297-299`). In libsignal-core,
`curve25519::PrivateKey::calculate_agreement` (`rust/core/src/curve/curve25519.rs:47-57`) calls
`PublicKey::from`, `diffie_hellman` and `as_bytes`, and `PrivateKey::calculate_agreement`
(`rust/core/src/curve.rs:296-309`) calls it. Both are extracted with their bodies.

**Checked here.**

- `From<[u8; 32]> for PublicKey` stores the bytes as a `MontgomeryPoint`, and `PublicKey::as_bytes`
  returns them, so the first clause holds with no panic path.
- `StaticSecret::diffie_hellman` computes `their_public.0.mul_clamped(self.0)`: the Montgomery
  ladder on the point of the public key with the clamped secret bytes (`curve25519-dalek` 5.0.0,
  `src/montgomery.rs:150-162`). `SharedSecret::as_bytes` returns the bytes of the result.
- Lean proves, in `Protocols/PQXDH/Agreement.lean`, that under `X25519SecretContract` and this
  contract agreement on derived keys is symmetric and not zero (`agreementDerived_of_contracts`),
  using upstream's `X25519` on the base point (`x25519_basepoint_comm`, `x25519_basepoint_ne_zero`
  in `Protocols/PQXDH/X25519.lean`), and (together with `clampIntegerContract`) that agreement
  returns on every pair of keys (`agreementTotal_of_contracts`).
- Test vectors (`ProtocolsTest/PQXDH/X25519Vectors.lean`). `X25519_vectors` carries upstream's
  kernel checks of `X25519` on both vectors of RFC 7748 §5.2 and on the shared secret of §6.1 to the
  arrays. Under the two x25519-dalek contracts (and `clampIntegerContract`), `alice_rfc7748` shows
  that libsignal's `calculate_agreement` of Alice's private key and Bob's public key returns the
  shared secret `K` of §6.1, and `calculate_agreement_zero` that agreement of every private key with
  the all-zero public key returns `InvalidKeyAgreement`. The iterated test of §5.2 (1,000 and
  1,000,000 iterations) is not run: each iteration is a 255-step ladder, too slow for kernel
  evaluation, and the library admits no evaluation outside the kernel. Upstream's module of test
  vectors that these checks reuse is `Proofs.Curve25519.TestVectors.X25519`.

**From the source.** Assumed, not checked: `mul_clamped` and its ladder in `curve25519-dalek` 5.0.0
compute `X25519` and do not panic. We did not read them for panics, as in section 7.

**Gaps.** In Lean `StaticSecret` and `PublicKey` are opaque, so the second clause is stated for every
pair of values of those types. The contract says nothing about the time the ladder takes.

**If false.** `agreementDerived_of_contracts` and `agreementTotal_of_contracts` give nothing, and
the three correctness statements and `callerFirstMessageSent_extracted`, which take the contract,
say nothing about production.

**Discharge.** An extraction or a verification of `x25519-dalek` 3.0.0, with upstream's theorems on
the Montgomery ladder (`X25519` and `mul_clamped`).

**Fault-or-value form.** None of its own. The first clause gives the fault-or-value form of the
round trip of the public key, and the second that a returning agreement returns `X25519(x, b)`.

## 17. `EdwardsTorsionContract` (replaced by proofs of its consumers, and removed)

**Status.** `EdwardsTorsionContract` has been removed from `Protocols/PQXDH/Contracts.lean` and
dropped from the hypotheses of `pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted`,
and `sessionSetup_returnsSessions`. The contract itself is not proved: its torsion clause covered
every `EdwardsPoint`, while upstream's `is_torsion_free_spec` needs a bounded point on the curve.
Instead, its two consumers, `TorsionFreeTotal` and `DerivedCanonical`, are proved directly from
upstream's theorems, for the points that `to_edwards` returns, which `to_edwards_spec` shows to be
bounded and on the curve. `rust/Libsignal/Translated/Core/TypesExternal.lean` and
`Core/FunsExternal.lean` bind `curve25519_dalek.edwards.EdwardsPoint`,
`curve25519_dalek.montgomery.MontgomeryPoint.to_edwards`, and
`curve25519_dalek.edwards.EdwardsPoint.is_torsion_free` directly to upstream
`dalek-cryptography/curve25519-dalek`'s extracted serial `64bit-tables` definitions (`0040d7b0`).

**Proved here.**

- `Protocols/PQXDH/Torsion.lean` proves `TorsionFreeTotal` unconditionally (`torsionFreeTotal`) and
  `DerivedCanonical` from `X25519SecretContract` alone (`derivedCanonical_of_contracts`) directly
  from upstream's `MontgomeryPoint.«64bit-tables».to_edwards_spec` and
  `«EdwardsPoint64bit-tables».is_torsion_free_spec`, linked to `montgomeryToEdwards`
  (`Protocols/PQXDH/EdwardsMap.lean`).
- Test vectors (`ProtocolsTest/PQXDH/X25519Vectors.lean`). With no contract hypothesis,
  `is_torsion_free_vectors` proves that the extracted `PublicKey::is_torsion_free` accepts the base
  point (`u = 9`) and rejects the all-zero key (`u = 0`).

**Trust and recorded scope gaps.**

- *Upstream `RustAx.subtle`.* Upstream's `to_edwards_spec` and `is_torsion_free_spec` depend on
  upstream's `RustAx.subtle` axiom (`ForHumans.Specs.External.Subtle.Contract`), which enters the
  closures of `torsionFreeTotal`, `derivedCanonical_of_contracts`, `is_torsion_free_vectors`, and
  the three correctness theorems.
- *Source-match gap (`src/backend/serial/u64/field.rs`).* `Cargo.lock` pins crates.io
  `curve25519-dalek` 5.0.0 (git commit `07bef73f`, from the crate's `.cargo_vcs_info.json`),
  whereas upstream commit `0040d7b0` extracts `src/backend/serial/u64/field.rs` after a
  non-functional refactor (`square_limbs`, `SIXTEEN_P`/`p_times`). In the other reachable source
  files (`src/montgomery.rs`, `src/edwards.rs`, `src/constants.rs`,
  `src/backend/serial/u64/{constants,scalar}.rs`, `src/backend/serial/curve_models.rs`), the
  reachable serial Rust bodies are the same text in crates.io 5.0.0 and at `0040d7b0`. This
  comparison is of the Rust sources before upstream's translation patches, which change the text
  that Aeneas reads (for example, `variable_base-mul.patch` renames one parameter), and it does
  not cover the SIMD backend. This gap closes when libsignal moves to `curve25519-dalek` 5.1.0;
  that move does not close the SIMD gap below.
- *Backend assumption (`x86_64` AVX2 or AVX-512 IFMA/VL).* `EdwardsPoint::is_torsion_free`
  computes `(self * BASEPOINT_ORDER).is_identity()`, through `variable_base_mul`. A build of
  `curve25519-dalek` on `x86_64` with the SIMD backend enabled selects, at run time, the AVX2 path
  or the AVX-512 IFMA/VL path when the CPU supports it, and the serial path otherwise
  (`src/backend.rs:55-75,253-263` in 5.0.0). Upstream's Lean extraction and proofs cover the serial
  backend only, in four configurations: `curve25519_dalek_bits` 32 and 64, each with and without the
  `precomputed-tables` feature (`32bit-tables`, `32bit-notables`, `64bit-tables` and
  `64bit-notables`). This repository binds `64bit-tables`. Our binding assumes that the SIMD
  `variable_base_mul` paths, where a build takes them, give the same results as the serial code that
  upstream proves.

## 18. `CoinsDrawsFresh` and `CoinsDrawsUniform`

**Statements.** Both contracts are in `Protocols/PQXDH/Security/Contracts.lean` and mention only
`P.coins` and `rand_core::RngCore` methods, with no libsignal function and no adversary.

- `CoinsDrawsUniform P` (the one-draw contract): draw a state `r` from `P.coins`, call
  `P.cryptoRngInst.RngCoreInst.fill_bytes` into a zeroed 32-byte buffer to obtain `(r₁, s)`, and
  then call `drawLowBytes32 P.cryptoRngInst.RngCoreInst r₁` (32 consecutive `next_u32` calls that
  keep the low byte of each draw) to obtain `b₂`. The pair `(Array.from_slice buf s, b₂)` has the
  uniform distribution over `Key × Key`.
- `CoinsDrawsFresh P q` (the multi-draw contract): define `drawStep core withEncaps r` to read 32
  bytes via `fill_bytes` into a zeroed buffer and, when `withEncaps = true`, also read 32 low bytes
  via `drawLowBytes32` on the successor state, returning the drawn bytes and the last state reached.
  `drawSchedule core sched r` runs `drawStep` sequentially along a Boolean schedule `sched`,
  threading the state from one draw to the next. `CoinsDrawsFresh P q` asserts that for every
  schedule `sched` of length at most `q`, running `drawSchedule` on a state drawn from `P.coins`
  produces the joint distribution of independent uniform 32-byte arrays (`idealSchedule sched`),
  with total mass `1` (so no draw in the schedule panics or diverges). `CoinsDrawsFresh.mono` gives
  monotonicity in `q`, and `coinsDrawsUniform_of_fresh` derives `CoinsDrawsUniform P` from
  `CoinsDrawsFresh P q` for every `q ≥ 1` (by applying it to the schedule `[true]`).

**Why multi-draw retries need `CoinsDrawsFresh`.** `CoinsDrawsUniform` constrains only the 64 output
bytes of one draw from a fresh state (32 `fill_bytes` bytes and 32 low bytes, which may consume more
bytes of the state, 160 for a byte buffer) and says nothing about the state after that draw. In the code-side
experiment `uakeCode`, Alice's generator state is threaded across retries: if an adversary sends a
bundle that passes the identity pin and signature checks, Alice calls `KeyPair::generate` (consuming
bytes from her generator state) and may then fail an agreement check (for example, on an all-zero
unsigned one-time prekey) and remain open to a later bundle. A generator that satisfies
`CoinsDrawsUniform` only for one draw can make Alice's later draws predictable.
`ProtocolsTest/PQXDH/CodeSecurityFixtures.lean` witnesses this separation in the standalone
`GenFresh` game, not in the UAKE experiment. The fixture generator `bufParams 160` is a uniform
160-byte buffer that outputs zeros once exhausted. A draw with encapsulation outputs 64 bytes (the
32 bytes of `fill_bytes` and the 32 low bytes of `drawLowBytes32`) but consumes all 160 buffer
bytes, because each of the 32 `next_u32` calls reads 4 bytes. So `bufParams 160` satisfies
`CoinsDrawsUniform` (`coinsDrawsUniform_buf`), fails `CoinsDrawsFresh` for two draws
(`not_coinsDrawsFresh_buf_160`; `mixedSchedule_buf_192` gives the same failure at 192 bytes even
though the mixed schedule `[false, true]` is ideal there), and `twoDrawAttack_advantage` proves
`255 / 256 ≤ genFreshAdvantage` for the adversary `twoDrawAttack`, assuming the key-generation and
encapsulation contracts and a 1568-byte Kyber public key. `genFreshAdvantage` is the absolute
difference of the probabilities that the adversary outputs `true` in the threaded and the fresh
world, so it lies in `[0, 1]`. `twoDrawAttack` makes two direct draw queries to the `GenFresh`
oracle and tests byte 1 of the second private key: the threaded world always outputs `true`, and
the fresh world outputs `true` with probability `1 / 256`. The fixture is not a UAKE adversary, and
it proves no bound on the UAKE advantage `|Pr[win] − 1/2|`. A UAKE adversary reaches the same
generator only through bundles that make Alice retry, and no fixture constructs such a trace.

Under `CoinsDrawsFresh P q` and the key-generation and encapsulation contracts,
`Protocols/PQXDH/Security/GenFreshZero.lean` proves without `sorry` that every `GenFresh` adversary
making at most `q` draw queries has advantage `0` (`genFreshAdvantage_eq_zero_of_fresh`; for at
most one draw query, `genFresh_one_draw_eq_zero` proves advantage `0` with no premise). Applied to
`genRed` through `genRed_within`, `genFreshAdvantage_genRed_eq_zero` shows that Alice's threaded
generator adds `0` under `CoinsDrawsFresh P (max 1 β.ch.challenges)`, removing `genFreshAdvantage`
from all restated code-side security bounds. The headlines `pqxdh_secure_dh_extracted` and
`pqxdh_secure_kem_extracted` (and their two ε-form corollaries) take
`CoinsDrawsFresh P (max 1 β.ch.challenges)` as the field
`drawsFresh` of `ExtractedContracts` (`Protocols/PQXDH/Security/Premises.lean`).

**Stands for.** The caller's operating-system entropy source (`UnwrapErr<OsRng>`, `rand_core`
0.9.5) across Alice's consecutive initiation attempts, each reading 32 bytes through `fill_bytes`
for the ephemeral curve25519 key (`KeyPair::generate`) and, when encapsulation is reached, 32 low
bytes through `next_u32` for Kyber-1024 encapsulation (`kem::kyber1024::Parameters::encapsulate`).

**Checked here.** Both `readClampDerive` (`Protocols/PQXDH/KeyGen.lean`) and `encapsulate_loop`
(`Protocols/PQXDH/Correctness/KyberWrappers.lean`) read through `P.cryptoRngInst.RngCoreInst`. In
`ProtocolsTest/PQXDH/CodeSecurityFixtures.lean`, `coinsDrawsFresh_buf` proves without `sorry` that
a uniform byte buffer of length at least `160 * q` satisfies `CoinsDrawsFresh` for `q` draws.

**Gaps.** Exact joint uniformity across up to `max 1 β.ch.challenges` draws is an idealization of
the OS generator. Production passes `UnwrapErr<OsRng>`, whose output distribution and availability
depend on the host operating system outside Lean. In addition, the query bound `genRed_within` used
by `genFreshAdvantage_genRed_eq_zero` still has a deferred proof (`Protocols/LEDGER.md`).

**If false.** The two contracts are separate premises, and the consequences differ.

- If the one-draw contract `CoinsDrawsUniform P` fails, the ephemeral curve25519 agreement
  unpredictability bound (`1 / 2 ^ 250`, `code_aliceAgreeUnpredictable`) and the transfer of
  `LibcruxKyberDeltaCorrect` to `KyberDeltaCorrectAfterGenerate`
  (`kyberDeltaAfterGenerate_of_contracts`) do not apply to the caller's generator. Since
  `CoinsDrawsFresh P q` implies `CoinsDrawsUniform P` for `q ≥ 1`, the multi-draw contract then
  fails too.
- If only the multi-draw contract `CoinsDrawsFresh P q` fails at some `q ≥ 2`, the two one-draw
  transfers above still apply whenever `CoinsDrawsUniform P` holds, as for `bufParams 160`. What is
  lost, for every budget `β` with `max 1 β.ch.challenges ≥ q`, is the zero-advantage reduction
  `genFreshAdvantage_genRed_eq_zero` for Alice's threaded generator, and with it the restated
  code-side security bounds at that budget, which all take
  `CoinsDrawsFresh P (max 1 β.ch.challenges)` (the two headlines and two ε-form corollaries through
  `ExtractedContracts`).
  Budgets with `max 1 β.ch.challenges < q` need only `CoinsDrawsFresh` at that smaller bound,
  which may still hold.

**Discharge.** Both contracts state exact equality of distributions. `CoinsDrawsFresh P q` says
that the threaded draws of every schedule of length at most `q` have exactly the distribution of
independent uniform draws, and the proof that `genFreshAdvantage` is `0` uses this equality for
every history and every query-bounded adversary, with no running-time bound. `CoinsDrawsUniform P`
says only that the 64 output bytes of one draw from a fresh state are exactly uniform; it supports
the one-draw transfers and does not by itself give `genFreshAdvantage = 0` (`bufParams 160`
satisfies it while `twoDrawAttack_advantage` gives `255 / 256 ≤ genFreshAdvantage`). A
computational PRG assumption or a positive statistical-distance bound on a deterministic PRNG with a
body permits unequal distributions, so it does not discharge `CoinsDrawsFresh` or
`CoinsDrawsUniform`. Replacing exact uniformity by such an assumption would need a separately proved
bound with a non-zero `genFreshAdvantage` term (and, for the one-draw transfers, non-zero error
terms) in place of the current zero. For `OsRng`, exact uniformity is an idealization of the OS
entropy source, and any assumption on that source stays outside Lean.

## 19. `LibcruxKyberDeltaCorrect`

**Statement.** `LibcruxKyberDeltaCorrect P δ` in `Protocols/PQXDH/Security/Contracts.lean`. Draw a
key pair from `P.pqKeygen` and uniform 32-byte encapsulation randomness, convert the public and
secret key bytes with `libcrux_ml_kem`'s `try_from` functions, and run
`libcrux_ml_kem::mlkem1024::kyber::encapsulate` followed by `decapsulate`. The contract asserts
that this returns `true` (matching 32-byte shared secrets, with conversion failures returning
`false` and faults counting as missing mass) with probability at least `1 - δ`. It mentions only
`P.pqKeygen` and `libcrux_ml_kem` functions, with no libsignal function and no adversary. The
KEM-route headline `pqxdh_secure_kem_extracted` takes it as the field `deltaCorrect` of
`ExtractedKEMContracts` (`Protocols/PQXDH/Security/Premises.lean`). The specialized first-message
correctness statement `pqxdh_correct_extracted` takes it directly, with `CoinsDrawsUniform` and
`LibcruxCiphertextRoundTrip`, to derive `KyberDeltaCorrectAfterGenerate`.

**Stands for.** Decryption correctness of `libcrux-ml-kem` 0.0.10's pre-standard Kyber-1024
(`libcrux_ml_kem::kyber1024::{encapsulate, decapsulate}`) together with its `MlKemPublicKey` and
`MlKemPrivateKey` `TryFrom<&[u8]>` conversions on keys from `P.pqKeygen`.

**Checked here.** `libcruxKyberOK` separates the outside `libcrux-ml-kem` correctness claim from
libsignal's extracted `kem::kyber1024` wrappers (`Protocols/PQXDH/Correctness/KyberWrappers.lean`),
which bridge to `KyberDeltaCorrectAfterGenerate` via `CoinsDrawsUniform` (supplied by
`coinsDrawsUniform_of_fresh`) and `LibcruxCiphertextRoundTrip`.

**Gaps.** Lean does not derive a concrete `δ < 1` from `libcrux-ml-kem`'s Rust code. `δ` remains a
symbolic parameter, and `P.pqKeygen` remains a stand-in for the unextracted Kyber key generator.

**If false.** The decryption-failure summand `(δ : ℝ)` inside the `(mult kind β : ℝ)` factor of
the KEM-route security bound does not apply to `libcrux-ml-kem`'s Kyber-1024 implementation at that
`δ`.

**Discharge.** A model or extraction of `libcrux-ml-kem` 0.0.10's Kyber-1024 paired with a proof
of its decryption-failure probability on keys generated by `P.pqKeygen`.

## 20. Premises of the Restated Code-Side Security Bounds

The restated code-side security bounds in `Protocols/PQXDH/Security/Full.lean`
(`uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`, `fullExp_noLostMass`, and the two `_total`
corollaries) and the two headline theorems and two ε-form corollaries in
`Protocols/PQXDH/Security.lean` (`pqxdh_secure_dh_extracted`, `pqxdh_secure_kem_extracted`,
`pqxdh_secure_dh_eps_extracted`, and `pqxdh_secure_kem_eps_extracted`) take narrow
extraction-boundary contracts directly (on outside crates `x25519-dalek`, `libcrux-ml-kem`, and
`uuid`, and on the opaque libsignal adapters `curve25519::sha512_parts` over `sha2` and
`crypto::hkdf_sha256` over `hkdf`) rather than `CoreContracts`, `PartialContracts`, or
`KyberBridge`.

**Fault forms.** `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem` both take:

- total HKDF (`HkdfSha256Contract`, section 1) rather than its fault-or-value form;
- `RngTotal` (section 3) for both generator views (`P.cryptoRngInst.RngCoreInst` and
  `P.rngInst.rand_core_1RngCoreInst`) on a domain containing `support P.coins`;
- `X25519SecretContract` (section 11) and `X25519AgreementContract` (section 16);
- `SignTotal`;
- `CoinsDrawsFresh P (max 1 β.ch.challenges)` (section 18), which implies `CoinsDrawsUniform P` via
  `coinsDrawsUniform_of_fresh` and removes the generator advantage term via
  `genFreshAdvantage_genRed_eq_zero`;
- `hPQ`, fixing the shape of key pairs from `P.pqKeygen`.

`uakeInitiator_secure_dh` also takes all six `libcrux` contracts of section 13
(`LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
`LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, and `LibcruxKyberDecapsTotal`), because the
decapsulation step needs `LibcruxKyberDecapsTotal`. `uakeInitiator_secure_kem` omits the three
decapsulation contracts (`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, and
`LibcruxKyberDecapsTotal`). Instead, it takes `LibcruxCiphertextRoundTrip` and
`LibcruxKyberDeltaCorrect` (section 19), together with `hpk` (a bound `εpk` on the probability of
each public key from `P.pqKeygen`) and the budget bound `hβF`.

**No-lost-mass, total corollaries, and bundled headlines.** `fullExp_noLostMass` retains
`SignatureContracts` (supplying `SignTotal` and `VerifyTotal`), `UuidTryParseTotal`,
`AddressFitsInMemory` for both addresses, and `A.SendsFittingCodeMessages`. The restated `_total`
corollaries (`uakeInitiator_secure_dh_total`, `uakeInitiator_secure_kem_total`) and the headline
theorems (`pqxdh_secure_dh_extracted`, `pqxdh_secure_kem_extracted`) replace `SignatureContracts`
with the extraction-boundary contract `Sha512PartsTotal` on the opaque libsignal-core adapter
`curve25519::sha512_parts` (section 21), discharging `SignTotal`, `VerifyTotal`, and `SignVerify`
through `Protocols/PQXDH/XEdDSA.lean` (whose proofs are deferred).
The KEM-route total forms also add the three decapsulation contracts omitted by
`uakeInitiator_secure_kem`. `fullExp_noLostMass` takes each contract as a separate hypothesis and
takes neither `CoinsDrawsFresh` nor a budget; its proof is deferred.

The headline theorems `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted` restate the
`_total` corollaries with their premises bundled in two records of
`Protocols/PQXDH/Security/Premises.lean`. Among the UAKE statements, only those two headlines and
their two ε-form corollaries below use the records. The code-side BAKE statements in
`Protocols/PQXDH/BAKE/Security.lean` (the no-lost-mass statement, the two no-fault corollaries,
and the extracted fixed-kind recoveries) also take `ExtractedContracts`, with
`ExtractedKEMContracts` on the KEM route, and the FG record `FGExtractedKEMContracts`
(`Protocols/PQXDH/FG/Premises.lean`) is an abbreviation of `ExtractedKEMContracts`. The adversary
conditions (`A.SendsFittingCodeMessages`, `A.Within β` and,
for the KEM route, `hβF`) stay explicit hypotheses of all four statements:

- `ExtractedContracts P prm (max 1 β.ch.challenges)` holds the shared extraction-boundary contracts
  — on outside crates (`x25519-dalek`, `libcrux-ml-kem`, `uuid`) and on the opaque libsignal
  adapters (`crypto::hkdf_sha256` over `hkdf` and `curve25519::sha512_parts` over `sha2`, with the
  HMAC interface `H` and generator domain `Dom` existential, since neither appears in the
  conclusions, and field `sha512 : Sha512PartsTotal` in place of the former
  `sig : SignatureContracts`) — together with `CoinsDrawsFresh P (max 1 β.ch.challenges)`,
  `pqKeyShape`, and `addrFits`.
- `ExtractedKEMContracts P εpk δ` holds `LibcruxCiphertextRoundTrip`, `pkMaxProb` (`εpk`), and
  `LibcruxKyberDeltaCorrect P δ`.

In the conclusions of the four bounds in `Full.lean` and the two headlines in `Security.lean`, the
Diffie-Hellman statistical term is written `(β.ch.steps : ℝ) / 2 ^ 250` (with the `GenODH` terms
before the `INT_CTXT_D` terms), and the KEM-route bound groups `(δ : ℝ)`, the `GenINDCCA` and
`GenPRF` terms, and `(β.ch.steps + β.po.steps : ℝ) / 2 ^ 768` under one factor `(mult kind β : ℝ)`,
followed by the two `INT_CTXT_D` terms.

**ε-form corollaries and all-adversary `∀ B` premises.** `pqxdh_secure_dh_eps_extracted` and
`pqxdh_secure_kem_eps_extracted` (`Protocols/PQXDH/Security.lean`) take the same
`ExtractedContracts` (and, for the KEM route, `ExtractedKEMContracts`) records and explicit
adversary hypotheses as the two headlines, and add all-adversary `∀ B` premises bounding every
adversary of each computational game by a constant `ε` (`SignatureAlg.JointAdversary`,
`GenODHAdversary`, `GenCCAAdversary`, `GenPRFAdversary`, and `AEAD.INT_CTXT_D_Adversary`). These
`∀ B` premises are not part of the contract records and are not extraction-boundary code contracts. Each
added game bound ranges over every adversary of its game, with no running-time limit. Until the
bounds carry a resource model, small values of `ε` in these game bounds are generally unjustified
for computational primitives. A degenerate scheme can still meet a game bound with `ε = 0`: a toy
AEAD whose decryption always rejects does so for the `INT_CTXT_D` bound. The other premises
(fitting messages, the budget, the contract records and the KEM size bound) are not quantified
over adversaries in this way. The reduction forms above are the statements whose right-hand sides
can be small for concrete primitives. The two headlines above do not take any all-adversary `∀ B`
premise.

**`PartialContracts` and `KyberBridge`.** The restated bounds do not use `PartialContracts` or
`KyberBridge`. The frozen model theorems require total HKDF and total key-generation operations, so
the restated statements cannot weaken those premises to fault-or-value forms, and the KEM-route
bounds run `GenINDCCA` directly at `codeOps P.withCodeKeygen` rather than through an abstract KEM
bridge.

## 21. `Sha512PartsTotal`

**Statement.** `Sha512PartsTotal` in `Protocols/PQXDH/Contracts.lean`. On every triple of byte-slice
slices `(p1, p2, p3 : Slice (Slice U8))`, `_root_.curve.curve25519.sha512_parts p1 p2 p3` returns
`.ok h` for some 64-byte `Array U8 64#usize` without panicking or diverging.

**Stands for.** `sha2` (SHA-512) invoked through the translation-patch adapter
`curve::curve25519::sha512_parts` inside `libsignal-core` (`rust/core/src/curve/curve25519.rs`,
running an `update` loop over prefix, message, and suffix followed by `finalize`). Scope note:
`sha2` accumulates bit lengths in `u128` (overflowing at `≥ 2^125` total input bytes); the
workspace release profile disables integer overflow checks for `sha2` (`Cargo.toml:257-258`).

**Role and discharge.** Replaces `SignatureContracts` in `ExtractedContracts`,
`uakeInitiator_secure_{dh,kem}_total`, `pqxdh_secure_{dh,kem}_extracted`, specialized
`pqxdh_correct_extracted`, and `FGFaultContracts`. `SignTotal`, `VerifyTotal`, and `SignVerify`
become own-code theorems in `Protocols/PQXDH/XEdDSA.lean` (with outer `curve::PrivateKey` clamping
unconditionally, while the inner `curve25519::PrivateKey` helper `curve25519_signVerify_clamped`
requires clamped stored bytes). The proofs of the four XEdDSA theorems are deferred
(`Protocols/LEDGER.md`).

## 22. Session Promotion Contracts (`alloc`) and `prost` Trace Premises

**Outside-crate contracts (`alloc`).** Two outside-crate contracts in
`rust/Libsignal/Proofs/Protocol/State/Session/SessionRecord/PromoteMatchingSession.lean`:

- `VecRemoveContract`: `alloc.vec.Vec.remove` on `i.val < v.length` returns `(v[i], v.eraseIdx i)`.
- `VecPopContract`: `alloc.vec.Vec.pop` on `0 < v.length` returns `(some last, v.dropLast)`.

**Trace premises (not contracts).** No universal `prost` contract and no hypothesis about the four
build-generated `SessionStructure` methods (`clear`, `encode_raw`, `encoded_len`, `merge_field`)
appear anywhere in the session-promotion specifications. Instead, `find_previous_session_spec`,
`promote_old_session_spec`, `promote_matching_session_spec`, `reuse_matching_session_spec`, and
`bobStep_stored_session_reuse` take path-guarded per-input factual outcome atoms
(`ArchivePrefixUnmatched`, `FindPreviousDecodeTrace`, `HasFirstArchiveMatch`,
`PromoteOldEncodeTrace`) stating the observed `.ok` return value only for the
`prost.message.Message.{decode,encode_to_vec}.external` calls actually executed along a non-matching
archive branch. If an executed `prost` call fails or diverges (`.fail`/`.div`), no success
statement applies and its outcome depends on opaque generated methods about which nothing is proved
or assumed. On Branch 1 (a matching `current_session`), `promote_matching_session_current_hit_spec`
is proved with `0 sorryAx` and zero `prost` or `alloc` premises. None of these statements or trace
premises enters any security headline or premise record.

**Stands for.** Rust `alloc::vec::Vec::{remove, pop}` (contracts) and observed outcomes of `prost`
0.14.4 `prost::Message::{decode, encode_to_vec}` on `proto::storage::SessionStructure` (trace
premises only).

**Role.** Used by the deferred session-promotion specifications (`find_previous_session_spec`,
`promote_old_session_spec` — specifying the exact surviving archive order via `PromotedArchive` —
`promote_matching_session_spec`, `reuse_matching_session_spec`, and `bobStep_stored_session_reuse`).

## 23. Message Cipher Contracts (`Aes256CbcContract` and `HmacSha256PartsContract`)

**Statements.** Defined in `Protocols/PQXDH/MessageCipher/Contracts.lean` (with
`HmacSha256PartsContract` defined in `rust/Libsignal/Proofs/Protocol/Protocol/SignalMessage.lean`
and re-exported, and parameterized forms `Aes256CbcSpec`, `HmacSha256PartsSpec`,
`HkdfSha256RfcSpec` alongside):

- `Aes256CbcContract`: on any 32-byte key, 16-byte IV, and plaintext with
  `(ptext.length : ℤ) + 16 ≤ Isize.max`, `signal_crypto.aes_cbc.aes_256_cbc_encrypt` returns
  `.ok (.Ok ctext)` with `0 < ctext.length`, `ctext.length % 16 = 0`, and
  `ctext.length ≤ ptext.length + 16`, and `aes_256_cbc_decrypt` recovers `ptext.val`.
- `HmacSha256PartsContract H`: on any `key : Slice U8` with `key.length < 2 ^ 61` and
  `parts : Slice (Slice U8)` with `(parts.val.map (·.length)).sum + 64 < 2 ^ 61`,
  `_root_.crypto.hmac_sha256_parts key parts` returns `.ok tag` with
  `tag.val = H.mac key.val (parts.val.flatMap (·.val))`.

**Stands for.** Contracts at the opaque extraction boundary: `signal_crypto::aes_cbc`
(`rust/crypto/src/aes_cbc.rs`) is Signal-written wrapper code in crate `signal-crypto` (choosing
CBC mode, PKCS#7 padding, length checks, and error mapping over `aes`/`cbc`, left opaque because
extraction fails on `cbc::Decryptor`, so its mode, padding, and length check are trusted through
the contract); `crypto::hmac_sha256_parts` is a translation-patch adapter inside
`libsignal_protocol` (an `update` loop and `finalize` over `hmac` 0.13.0 and `sha2` 0.11.0, left
opaque because of Charon generic-associated-type limits).

**Role and limits.** Together with `HkdfSha256RfcContract H` (over the translation-patch adapter
`crypto::hkdf_sha256` and the same `H : crypto.HmacSha256`) and `Sha512PartsTotal`, these serve as
the opaque-boundary contracts for the specialized first-message correctness theorem
`pqxdh_correct_extracted` (`Protocols/PQXDH/Correctness.lean`) via `signTotal_of_contracts`,
`signVerify_of_contracts`, and `libsignalMessageCipher_perfectlyCorrect` (all three proofs
deferred; no contract on `MessageKeys::derive_keys` or `SignalMessage::new`;
`pqxdh_correct_extracted_of_aead` preserves the generic `0`-`sorryAx` theorem). `SignalMessage::new`
protobuf wire framing (`proto::wire::SignalMessage::encoded_len`) is parked; only single-message
round-trip correctness (`AEAD.PerfectlyCorrect`) is stated, not confidentiality or ciphertext
integrity (`compute_mac` omits `PQPK_B` and outer `PreKeySignalMessage` headers, and the IV is
derived deterministically from HKDF). The Lean message-key derivation calls HKDF with no salt on
the key handed to the cipher, whereas production uses `HMAC-SHA256(chain_key, 0x01)` after
`RootKey::create_chain` and the SPQR message key as salt, so production's key separation from the
handshake output is not modelled. IV reuse after state rollback or copying, length leakage up to
16-byte blocks, the CBC block-collision term, and the `q_dec / 2^64` forgery floor of the 8-byte
tag are outside the round-trip statement. On receipt, production calls `spqr::recv` on the
untrusted `pq_ratchet` bytes before the MAC check (`rust/protocol/src/triple_ratchet.rs:226-269`).
SPQR stays an external component, and that input exposure before the MAC check is outside these
statements.

## 24. Choice-Mode `OsRng` Handler Contracts

**Statements.** `IsIdealOsRngHandler` and `IsFallibleOsRngHandler` in
`Protocols/Realization/ChoiceProbComp.lean`, paired with `ChoiceDrawsFresh` and the choice-mode
schedule lemmas in `Protocols/PQXDH/Security/ChoiceDraws.lean`.

- `IsIdealOsRngHandler`: specifies exact uniformity and zero error/fault probability for Aeneas's
  choice-effect `rand_core::os::OsRng` requests (`try_next_u32`, `try_next_u64`, and
  `try_fill_bytes` for `9 ≤ n`). `exists_idealOsRngHandler` constructs a witness from
  `Finite rand_core.os.OsError`.
- `IsFallibleOsRngHandler`: bounds the sum of OS error probability and handler fault probability per
  request by `p` without assuming uniformity.

**Stands for.** `rand_core` 0.9.5 `os::OsRng`, `os::OsError` (`NonZeroU32`-backed), and `UnwrapErr`.

**Limits.** `main`'s extraction remains on `-no-choice-models` (`CoinsDrawsFresh`); these
contracts govern the choice-mode counterpart over `rand_core.RngCore`. Indefinite blocking at boot,
randomness revelation, clock behavior, and zeroization are outside scope.

## 25. Multi-Epoch Store (BAKE), Multi-Session (FG), and UAKE/AEAD Score Scope

- **BAKE (`Protocols/Models/PQXDHGen/BAKE/*`, `Protocols/PQXDH/BAKE/*`):** introduces no new
  extraction-boundary axioms. Uses finite-capacity injective ID allocation `IdAlloc` (`codeIdAlloc` on
  `Fin (2^32)` via `U32.ofNatCore`) with explicit capacity premise `alloc.HasRoom β`, lazy per-epoch
  last-resort allocation, `EcSpkUnpredictable` / `bakeSpkCollTerm` for cross-epoch signed-prekey
  collisions, and classical reductions (`A.Within β` bounds the BAKE adversary; no `IsQueryBoundP`
  query bounds or running-time bounds are stated for the ten reductions). `revealT` reveals any
  completed responder session key and marks it revealed (final scoring neutralizes
  key-distinguishing when a partner is revealed, while early authentication wins precede that
  check). Key differences from production Rust (`rust/protocol/src/session_management.rs:207-291`):
  the `KyberPreKeyStore` trait (`storage/traits.rs:114-140`) does not distinguish one-time from
  last-resort keys and enforces no deletion or replay policy, while its `mark_kyber_pre_key_used`
  doc comment asks backends to delete used one-time keys and to keep last-resort keys while
  rejecting repeated `(kyber_id, signed_id, base_key)` triples; production calls
  `mark_kyber_pre_key_used` only when a Kyber prekey ID is present, after `save_identity`
  (`session_management.rs:263-279`); the in-memory backend `InMemKyberPreKeyStore`
  (`storage/inmem.rs:196-266`) deletes no Kyber record in `mark_kyber_pre_key_used` and rejects a
  repeated triple for every Kyber ID there (L247-264), while `save_kyber_pre_key` replaces an
  entry under a duplicate ID via `HashMap::insert` without clearing that ID's `base_keys_seen`
  (L237-245); and the client, not
  libsignal, allocates prekey IDs. The model instead tracks key kinds, marks used one-time keys
  consumed and logs accepted triples for both kinds in one atomic step, uses lazy per-epoch
  last-resort keys, and allocates IDs injectively with finite capacity; in-memory `ReceiverPrekeyStore` reusing unmodified `aliceStep`/`bobStep` on
  fresh `SessionRecord` per step rather than in-place sequential async updates (`save_identity` →
  `mark_kyber_pre_key_used` → `remove_pre_key` → `store_session`) and `SessionRecord` promotion;
  explicit `(kyber_id, signed_id, base_key)` replay table; 3-message confirmation wrapper whose
  associated data `(IK_A, IK_B, PK_B)` is context that production's KDF input lacks, while its
  message MAC covers `IK_A` and `IK_B` but not `PK_B` (the KEM-route bound has no KEM binding term
  and does not extend to KEM key corruption); single tested session (no multi-Test bound); no key
  expiry, prekey compromise, server replenishment, or multi-device synchronization (production's
  `SignedPreKeyStore` and `KyberPreKeyStore` traits have no removal method, and neither
  `process_prekey_bundle` nor `process_prekey` reads prekey timestamps, so rotated prekeys stay
  usable until the application deletes them; no statement here claims forward secrecy after
  rotation).
- **FG (`Protocols/Models/PQXDHGen/FG/*`, `Protocols/PQXDH/FG/*`):** introduces no new axioms and
  no new own-code contracts. Bundles existing extraction-boundary contracts in
  `Protocols/PQXDH/FG/Premises.lean` as `FGFaultContracts` (using `Sha512PartsTotal`, omitting
  `UuidTryParseTotal` and `AddressFitsInMemory`), `FGExtractedContracts` (adding `UuidTryParseTotal`
  and per-party `AddressFitsInMemory` to discharge `fgCodeExp_noLostMass`), and
  `FGExtractedKEMContracts` (`abbrev` of `ExtractedKEMContracts P.toParams`). Scope limits:
  classical adversaries only; standard-model interactive ODH / `GenINDCCA` / `GenPRF` /
  joint-signing-key analogue of FG Theorem 5.1; initiator-only `Test` (single-shot, `β.tests ≤ 1`;
  no multi-Test bound) on full 96-byte `TripleKey`
  (no synthetic AEAD confirmation wrapper), so no key-compromise impersonation property for Bob
  is stated, and production's reuse of Bob's signed EC prekey as his first Double Ratchet key
  (`rust/protocol/src/session.rs:182-183`) is outside the statements; separate `CorruptLTKey`
  and `CorruptSSKey` (`.dh`/`.kem`) queries, with signed-prekey compromise alone falsifying
  `cleanLTSS` and identity-key compromise alone not; no `RevealRand` or one-time prekey store
  compromise, so the one-time post-quantum guarantee of `cleanQ_EE` (and Case F of the classical
  bound) transfers to production only for a `KyberPreKeyStore` that deletes used one-time Kyber
  prekeys in `mark_kyber_pre_key_used`, which `InMemKyberPreKeyStore` does not do;
  coupled `full`/`reduced` delivery guard (`w.oneId.isSome = s.opk.isSome`); fitting predicates
  bound slice lengths by `Usize.max` rather than Rust's stricter `isize::MAX` allocation limit
  (production Kyber decoding enforces fixed lengths); average-case KEM correctness
  (`β.initSends * N_KEM * δ`); collapsed `.rejected` status; query-only reductions with no
  running-time claims; logical erasure only (no `zeroize` of ephemeral or intermediate secrets
  in `rust/protocol/src/`, and no memory-compromise query); no Double Ratchet, SPQR, wire
  parsing, or deniability.
- **UAKE/AEAD score & honest-relay layers (`AKE/UAKE/Scores.lean`, `AEAD/Scores.lean`,
  `AKE/UAKE/HonestRelay.lean`, `PQXDHGen/Security/HonestRelay.lean`):** `AKE/UAKE/Scores.lean`
  defines raw `(prWin, prLoss, prFail)` scores, `ZeroLostMass`, and the defect bound
  `|boolBias - 2*|prWin - 1/2|| ≤ prFail`; `AEAD/Scores.lean` provides a multi-query equal-length
  `IND-CPA` and monadic `IND_CPA_GameM`/`INT_CTXT_GameM`/`INT_CTXT_D_GameM` reference layer
  (inapplicable to production's deterministic-IV cipher); `PQXDHGen/Security/HonestRelay.lean`
  covers the 3-message `uakeInitiator` wrapper under `KemDeltaCorrect o 0`.
