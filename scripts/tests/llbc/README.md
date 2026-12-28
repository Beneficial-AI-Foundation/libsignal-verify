# LLBC samples

Two files of Charon output for the tests of `scripts/lib/llbc.ts` (`npm test`). Both are the
complete output, gzipped, for the same slice of libsignal-core: the item roots at
`PublicKey::deserialize` in `rust/core/src/curve.rs`.

| File | Charon | Formats |
| --- | --- | --- |
| `vector.llbc.json.gz` | 0.1.332, commit `c15e066e00d7e4968a743d5095aa8e14e5a7c530` (the `charon-pin` of Aeneas `8bb720c100a1bd598d251e8ef00b40bccb59bf6a`) | `fun_decls` entries are declarations or `null`; names are arrays of path elements |
| `item-map.llbc.json.gz` | 0.1.343, commit `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9` (the `charon-pin` of Aeneas `ab0f2177190919e93e9ad19ede397c239ab229eb`) | `fun_decls` entries are `{"Ok": …}` or `{"Err": {name, reason}}`; names are hash-consed nodes |

Each file was made from the repository root, at the commit that added it, with the Rust nightly
that Charon pins (`nightly-2026-11-25`), and then compressed with `gzip -9 -n`:

```sh
charon cargo --preset=aeneas --dest-file core.llbc \
  --start-from 'libsignal_core::curve::_::deserialize' \
  --exclude 'libsignal_core::{impl core::fmt::Debug for _}' \
  --exclude 'libsignal_core::_::{impl core::fmt::Debug for _}' \
  --exclude 'libsignal_core::_::{impl core::fmt::Display for _}' \
  --exclude 'core::str::pattern' --exclude zerocopy --exclude log \
  --opaque 'libsignal_core::curve::log_public_key_trailing_bytes' \
  -- -p libsignal-core --locked
```
