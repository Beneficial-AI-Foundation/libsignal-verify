# libsignal-verify

The blueprint book is published at
[beneficial-ai-foundation.github.io/libsignal-verify-docs](https://beneficial-ai-foundation.github.io/libsignal-verify-docs/).
The book states what this Lean development proves about PQXDH, the key agreement protocol of Signal,
and what the development does not prove. The book is work in progress. We currently concentrate our
verification work on PQXDH, so the book covers PQXDH. We plan to extend the book in the future.

This repository is a fork of Signal's `libsignal` and is early work in progress. The repository will
hold the verification of the full `libsignal` protocol and combine the results and work of
[SPQR-verify](https://github.com/Beneficial-AI-Foundation/SparsePostQuantumRatchet-verify) and
[Secure Messaging](https://github.com/Beneficial-AI-Foundation/secure-messaging). At present, the
repository focuses on PQXDH, as part of the work that Galois started in
[libsignal-docs-and-models](https://github.com/GaloisInc/libsignal-docs-and-models).

The Lean development states and proves specifications for selected Rust code translated by Aeneas.
The development also defines models of PQXDH and proves correctness and well-formedness theorems for
the abstract model. The security bounds of the model with fallible primitives are proved, and the
security statements of the realization on the extracted code depend on stubs. The correctness and security of the production handshake remain
open. The blueprint book and
[`Protocols/LEDGER.md`](Protocols/LEDGER.md) record what the development assumes and what remains
open.

## Repository layout

The main folders are:

- `rust/Libsignal/`: Aeneas translations of Rust code, hand-written specifications and proofs, and
  specification summaries.
- `Protocols/`: protocol models, statements, and proofs. [`Protocols/LEDGER.md`](Protocols/LEDGER.md)
  records the admitted lemmas, stubs, contracts, and pins.
- `ProtocolsTest/`: fixtures and tests for `Protocols`.
- `vb-docs/`: Verso Blueprint sources of the blueprint book. [`vb-docs/README.md`](vb-docs/README.md)
  explains how to build the book.

## Upstream Rust baseline

The Rust source under `rust/` is upstream libsignal at commit
[`e8cc2ddd`](https://github.com/signalapp/libsignal/commit/e8cc2dddd578859b4a029c9c94670b24ce2b616a)
(`upstream.commit` in [`rust/aeneas-config.yml`](rust/aeneas-config.yml)), without changes. The
"commits behind" counter of GitHub counts Git ancestry. It does not tell how old the Rust baseline is.
The upstream changes after the baseline are in
[this comparison](https://github.com/signalapp/libsignal/compare/e8cc2dddd578859b4a029c9c94670b24ce2b616a...main).

Charon and Aeneas cannot translate some Rust items as they are written. Each change made for the
translation is one patch in [`translation-patches/`](translation-patches/), with a header that gives
the item, the change, the reason and the effect on the production build. `npm run aeneas-extract`
copies the Cargo workspace to `.aeneas/work/`, applies the patches there and runs Charon on the copy,
so the committed Rust source stays upstream. The check `npm run patches-check` fails when `rust/`
differs from upstream or when a patch does not apply.
[`translation-patches/README.md`](translation-patches/README.md) explains the format and the checks.

## License

Copyright 2020-2026 Signal Messenger, LLC

Licensed under the GNU AGPLv3: https://www.gnu.org/licenses/agpl-3.0.html
