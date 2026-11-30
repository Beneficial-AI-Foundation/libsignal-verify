# libsignal-verify

The blueprint book is published at
[beneficial-ai-foundation.github.io/libsignal-verify-docs](https://beneficial-ai-foundation.github.io/libsignal-verify-docs/).
The book states what this Lean development proves about PQXDH, the key agreement protocol of Signal,
and what the development does not prove.

This repository is a fork of Signal's `libsignal`. The Lean development here states and proves
specifications for selected Rust code translated by Aeneas. It also defines models of PQXDH and
proves correctness and well-formedness theorems for the abstract model. The security theorems depend
on admitted lemmas or stubs. The correctness and security of the production handshake remain open.
The blueprint book and [`Protocols/LEDGER.md`](Protocols/LEDGER.md) record what the development
assumes and what remains open.

## Repository layout

The main folders are:

- `rust/Libsignal/`: Aeneas translations of Rust code, hand-written specifications and proofs, and
  specification summaries.
- `Protocols/`: protocol models, statements, and proofs. [`Protocols/LEDGER.md`](Protocols/LEDGER.md)
  records the admitted lemmas, stubs, contracts, and pins.
- `ProtocolsTest/`: fixtures and tests for `Protocols`.
- `vb-docs/`: Verso Blueprint sources of the blueprint book. [`vb-docs/README.md`](vb-docs/README.md)
  explains how to build the book.

## License

Copyright 2020-2026 Signal Messenger, LLC

Licensed under the GNU AGPLv3: https://www.gnu.org/licenses/agpl-3.0.html
