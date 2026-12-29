# Scripts

These scripts build or install the pinned Aeneas and Charon and translate libsignal's Rust code into Lean under `rust/Libsignal/Translated/`. The default run extracts `libsignal-core`, the supported `signal-crypto` operations, the `libsignal-protocol` crate, and the Double Ratchet state conversion built with default Cargo features.

## Workflow

```sh
npm ci
opam init -y --bare --no-setup   # once, if opam has no root yet (add --disable-sandboxing only where bubblewrap cannot run, e.g. in a container)
npm run aeneas-install    # source build of the pinned Aeneas commit and its Charon
npm run aeneas-extract    # all four profiles, in order
lake build Libsignal
```

| Command | Effect |
| --- | --- |
| `npm run aeneas-extract` | Runs the `core`, `crypto`, `protocol` and `ratchet-state` profiles |
| `npm run aeneas-extract:<profile>` | Runs one profile |
| `npm run aeneas-extract:crypto-full` | Runs the crypto selection diagnostically; output stays under `.logs/` |
| `npm run aeneas-extract:crypto-cbc` | Runs the narrower CBC diagnostic without replacing canonical crypto output |
| `npm run aeneas-install` (`-- --source`) | Builds the pinned Aeneas commit and its Charon pin from source (the mode that `rust/aeneas-config.yml` selects); needs git, opam, make and rustup |
| `npm run aeneas-install -- --release` | Installs a release bundle; only for a configuration in release mode, with release pins. `--archive <path>` supplies a local copy, still checked against the pinned SHA-256 |
| `npm run patches-check` | Checks that `rust/` is the pinned upstream libsignal commit and that the translation patches apply (see [`translation-patches/README.md`](../translation-patches/README.md)) |
| `npm run typecheck` | Type-checks the scripts |
| `npm test` | Runs the tests of the scripts, among them those of the LLBC reader `scripts/lib/llbc.ts` on the Charon output in `scripts/tests/llbc/` |

## Checks

The Lean Build workflow also runs two checks:

| Script | Fails when |
| --- | --- |
| `ledger-check.py` | an admission count or pin recorded in `Protocols/LEDGER.md` differs from the Lean sources (the `sorry` count under `rust/Libsignal/` included), `lean-toolchain` or `lake-manifest.json`, or a hand model of a library function in `rust/Libsignal/Translated/` has no row in the ledger; the header shows how to run it. Axiom closures are not checked here: the `#guard_msgs` blocks of the spec summaries in `rust/Libsignal/Specs/` and of the files in `ProtocolsTest/`, and the `guard_axioms` checks against the named sets of `ProtocolsTest/AxiomSets.lean`, freeze them |
| `spec-layout-check.sh` | a directory under `rust/Libsignal/Proofs/` or `Specs/` is named `Aeneas` or `Charon`; a file outside `Proofs/Std/` and `Specs/Std/` opens, declares or recalls a `core`, `alloc`, `std` or `Aeneas.Std` name; a public theorem or definition of a proof file is missing from the summary at an ancestor path; or a summary has a `recall` without an axiom check, or an axiom check without `#guard_msgs`. `--self-test` plants one violation of each rule |

## Profiles

| Profile | Configuration | Lean output |
| --- | --- | --- |
| `core` | `aeneas-config.core.yml` | `Libsignal/Translated/Core` |
| `crypto` | `aeneas-config.crypto.yml` | `Libsignal/Translated/Crypto`: AES-GCM constructors and encrypt/decrypt/tag control flow, GCM state cloning, MAC update-and-return, and existing primitive interfaces |
| `protocol` | `aeneas-config.protocol.yml` | `Libsignal/Translated/Protocol`: PQXDH, Double and Triple Ratchet, messages, session and prekey state, sender keys, fingerprints |
| `ratchet-state` | `aeneas-config.protocol.yml` + `ratchet-state.yml` | `Libsignal/Translated/RatchetState`: ratchet state ↔ session protobuf fields, default features |

The `crypto` profile retains opaque AES/CTR/GHASH/hash boundaries and excludes HPKE. Its two GCM constructors are translated around the shared external `setup_gcm` operation. It translates the surrounding AES-GCM and MAC operations; it is not a verification of the underlying primitives. The narrower `crypto-cbc` profile adds `cbc.yml` for diagnosis only.

The `crypto` and `protocol` profiles build with the crate's `extraction` feature. The committed `rust/` tree is upstream libsignal. Every Rust change made for extraction is a patch in [`translation-patches/`](../translation-patches/), indexed in [`extraction-notes.md`](../extraction-notes.md#source-modifications); each profile's YAML lists its opaque and excluded items with the reason.

## Developer reference

### Pins

`lakefile.toml` requires the Aeneas Lean backend at an exact commit, and `rust/aeneas-config.yml` names the same commit and repository (`aeneas.commit`, `aeneas.repo`) with `mode: source`: the pinned Aeneas is the branch `marco/choice-effect` of the Beneficial AI Foundation fork, which adds a choice effect and a model of randomness (upstream Aeneas PR 1650, on top of PR 1622) and has no release bundles, plus one commit that adds the option `-no-choice-models`. The companion Charon is the `charon-pin` of that commit, and the Rust nightly is Charon's `rust-toolchain`. The extraction does not use choice mode (`-choice-funs`), and every profile passes `-no-choice-models`, so the `rand_core` traits are translated as ordinary traits whose methods return a `Result`, as before the pin. In release mode the configuration instead holds the release tag's commit, Charon commit, Lean version, Rust nightly and per-platform SHA-256.

To change the pin, update the Lake requirement, `lake-manifest.json` and `aeneas.commit` together. Installation reports incompatible pins and extraction rejects them before writing output; neither rewrites them.

CI re-runs the extraction and fails if generated files differ from the committed ones.

### Installation

A source build checks out the pinned Aeneas commit and its `charon-pin` (with Charon's submodules), builds Charon with the pinned nightly, creates a dedicated opam switch with OCaml 5.2.0 and the libraries that Aeneas and charon-ml link, and builds both. Release mode uses the existing Node/TypeScript dependencies, `curl` and `rustup`; explicit local source builds need git, opam and make. The installer checks the archive digest and every archive member (no extended metadata payloads, path traversal, links or special files), installs the exact Rust nightly and components, and runs version checks before activating the installation. Never use a floating `latest` URL or a `lean-build-*` proof-cache asset.

Installations live in:

- `.aeneas/releases/<tag>/<platform>/` for releases;
- `.aeneas/sources/<commit>/<platform>/` for managed source builds;
- `.aeneas/aeneas/` for an existing developer checkout, which installation never modifies.

A lock prevents concurrent installs. Each install is staged and then renamed into a fresh versioned directory, so a failed install leaves earlier ones intact. An existing destination is re-verified on reuse and never overwritten.

### Extraction runs

Each run first copies the Cargo workspace (the root `Cargo.toml`, `Cargo.lock` and `rust-toolchain`, and `rust/` without `rust/Libsignal/`) to `.aeneas/work/` and applies the translation patches there in file-name order. Charon runs in that copy as `charon cargo --preset=aeneas --sysroot=default`. Aeneas, Charon and `charon-driver` come from one installation with no `PATH` fallback. Aeneas emits non-module Lean files (`-use-lean-modules false`) to match the maintained external models.

The extractor reads the function declarations of the LLBC file with `scripts/lib/llbc.ts`, which accepts both formats that Charon has written (the older one with `null` entries and names as arrays, the newer one with `Ok`/`Err` entries and hash-consed names) and stops on any other shape. The extractor enables `-emit-json` centrally for every profile. Each run writes its command, LLBC, translation metadata, output hashes and logs to `.logs/<profile>/<timestamp>/`.

Generated files are copied into `rust/Libsignal/Translated/` only after Charon reports no errors, the required roots have transparent bodies, Aeneas succeeds and every `required` tweak matches. The hand-maintained `TypesExternal.lean` and `FunsExternal.lean` are never overwritten; Aeneas writes `*_Template.lean` beside them.

The Cargo cache is `.aeneas/work/.aeneas/cargo/<aeneas-commit>/<platform>/` unless `CARGO_TARGET_DIR` is set. It sits inside the work copy at the path it would have inside the repository, because Charon records the files that build scripts generate (the protobuf code) relative to its working directory, and Aeneas orders declarations by that path. Moving the cache changes the order of declarations in `Types.lean`.

The run records the applied patches and their SHA-256 in `command.json` and `result.json`.

### Configuration

`rust/aeneas-config.yml` is the base; `aeneas-config.{core,crypto,protocol}.yml` are per-crate overlays, and `aeneas-config.{cbc,ratchet-state}.yml` add the narrower profiles' roots and mappings. Lists of excluded and opaque items carry a comment giving the reason. `tweaks` are text substitutions applied to the generated `Types.lean` and `Funs.lean`. A tweak marked `required` must match, so a change in the generated shape stops the run. `aeneas_args.namespace` places a profile under its own Lean namespace. `AENEAS_CONFIG` selects another base file.
