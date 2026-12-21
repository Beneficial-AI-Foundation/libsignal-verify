# Protocol models and correspondence

## Project layout

A single root Lake project and `lean-toolchain` govern all libraries. `Libsignal` uses `srcDir = "rust"`; its root `rust/Libsignal.lean` imports the extracted code and functional-correctness specifications. `Protocols.lean` is the separate root for local protocol models and correspondence.

`lake build Libsignal` builds the functional-correctness library independently of the `Protocols` target. Plain `lake build` builds all default targets.

Upstream `rust/bridge/` contains language bindings for C/Swift, Java/Kotlin and Node.js. It is separate from the protocol-model and correspondence library.

## File placement

The `Protocols` library keeps the theory of a protocol apart from its realisation on the extracted code. For a protocol `<P>`, such as PQXDH:

| Path | Namespace | Content |
| --- | --- | --- |
| `Protocols/Models/<P>/` | `Protocols.Models.<P>` | the models library: the abstract model of `<P>` over generic primitives, with its correctness and security |
| `Protocols/<P>/` | `Protocols.<P>` | the realisation of `<P>` on the extracted code: its scheme, contracts, and correctness and security statements |
| `Protocols/Realization/` | `Protocols.Realization` | infrastructure that the realisations of several protocols share, such as `RustOracleComp` |
| `Protocols/ToVCVio/`, `Protocols/ToMathlib.lean` | as in VCVio and Mathlib | the shared foundation: definitions and lemmas staged for VCVio and Mathlib |
| `Protocols/Specs/` | | spec summaries that freeze the headline statements with `recall` and dependency checks; the full summary `Protocols/Specs/<P>.lean` covers `Protocols/<P>/`, and `Protocols/Specs/Models/<P>.lean` the endpoint theorems of `Protocols/Models/<P>/`; the focused summaries `Protocols/Specs/<P>/Correctness.lean` and `Protocols/Specs/Models/<M>/Correctness.lean`, for a model `<M>` of `<P>` (for PQXDH, `Protocols/Specs/PQXDH/Correctness.lean` and `Protocols/Specs/Models/PQXDHGen/Correctness.lean`), each freeze the main correctness statement, with the bodies of its experiment and event and a list of its hypotheses, and the full summary points to them; the security bounds of `Protocols/Models/PQXDHGen/` and `Protocols/PQXDH/` are the exception: no spec summary restates them, the two `Security.lean` files hold the four headline theorems, and `ProtocolsTest/PQXDH/SecurityAxioms.lean` checks only their dependencies |

Inside `Protocols/Models/<P>/` and `Protocols/<P>/`, files follow the roles of the Secure Messaging library:

| File | Content |
| --- | --- |
| `Basic.lean`, `Defs.lean` | the data, primitives and shared definitions of the protocol |
| `Construction.lean` | the construction: the steps of the parties and the packaged scheme |
| `Correctness.lean`, `Correctness/` | the headline correctness statements in `Correctness.lean`; the runs, refinements and lemmas that they use in `Correctness/` |
| `Security.lean`, `Security/` | the headline security statements in `Security.lean`; the games, premises and lemmas that they use in `Security/` |

Files that hold no single role, such as `Params.lean`, `Contracts.lean` or the file of one primitive, stay at the top of the folder. For PQXDH the models library holds two models side by side. `Protocols/Models/PQXDH/` is the abstract model over generic primitives, ported from Galois, and keeps its own layout. `Protocols/Models/PQXDHGen/` is the model with fallible primitives, close to the extracted code, which the callers' steps in `Protocols/PQXDH/` refine.

Files outside these folders:

| Path | Content |
| --- | --- |
| `ProtocolsTest/` | fixtures and tests for the `Protocols` library, at the paths of the modules they test (`ProtocolsTest/<P>/` for a realisation); built by default but not part of the library |
| `Protocols/LEDGER.md` | the admitted lemmas, stubs, contracts and pins of the `Protocols` library, with the command that checks its pins and admission counts; the axiom closures are frozen by `#guard_msgs` checks in the spec summaries and in `ProtocolsTest/` |
| `Protocols/CONTRACTS.md` | written reviews of the contracts that stay assumptions, and of the opaque declarations that the PQXDH statements reach |
| `Protocols/ATTRIBUTION.md` | the files ported from other projects, which keep their own licence |
| `rust/Libsignal/Proofs/` | functional-correctness specifications of extracted functions, with their proofs |
| `rust/Libsignal/Specs/` | spec summaries of `rust/Libsignal/Proofs/`, one per Rust source file |

The dependency rule: no file under `Protocols/Models/` imports the extraction (`Libsignal`) or a realisation (`Protocols.<P>`, `Protocols.Realization`). Inside the `Protocols` library, a model imports only `Protocols.Models`, `Protocols.ToVCVio` and `Protocols.ToMathlib`. A realisation may import the models. CI checks the rule with `scripts/models-dependency-check.sh`. The check reads each import header with Lean's own header parser, so comments, line breaks, `public`, `meta` and `import all` count as they do for Lean. CI first runs a self-test of the check on fixed headers.

A `recall` restatement in a spec summary is checked up to definitional equality: it fails when a statement
changes its meaning, but not when it only changes its spelling or the names of its binders.
