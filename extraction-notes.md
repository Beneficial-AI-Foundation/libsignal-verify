# Extraction notes

Each crate is extracted by its own profile (see [`scripts/README.md`](scripts/README.md)): `libsignal-core`, the supported `signal-crypto` operations, and `libsignal-protocol`. Types shared across crates are declared once, by the profile that owns them.

The crypto profile translates AES-GCM constructors, encryption/decryption and tag control flow, GCM state cloning, and MAC update-and-return. The constructors propagate errors and assemble their state; `setup_gcm`, including its key/nonce validation and primitive initialization, remains external. Its existing AES/CTR/GHASH/hash primitive interfaces remain opaque; HPKE remains excluded. Backend declarations reached through opaque-type layout metadata are excluded without hiding additional local operations. `subtle::Choice`, `subtle::ConstantTimeEq` (for `u8` and `[T]`), and `From<Choice> for bool` are imported from upstream `dalek-cryptography/curve25519-dalek` (with `aeneas-config.crypto.yml` aliasing `signal_crypto.subtle.ConstantTimeEq` to `Curve25519Dalek.subtle.ConstantTimeEq`) and reused by Core and Protocol.

PQXDH's optional-prekey accessors, `HandshakeKeys::derive` and `derive_with_label` are translated. The generated code supplies the domain-separation label, calls HKDF-SHA256 for 96 bytes, and copies bytes 0–31, 32–63 and 64–95 into the root, chain and initial PQR keys. HKDF remains the primitive boundary; splitting and key construction are generated.

## Public functions — signal-crypto

Depends on: `libsignal-core`, `aes`, `cbc`, `ctr`, `ghash`, `hmac`, `sha1`, `sha2`, `hkdf`, `hpke-rs`, `subtle`

### Error

- `Error` enum: `UnknownAlgorithm`, `InvalidKeySize`, `InvalidNonceSize`, `InvalidInputSize`, `InvalidTag`

### CryptographicMac

- `new(algo: &str, key: &[u8]) -> Result<Self>` — opaque (calls hmac)
- `update(&mut self, input: &[u8])` — opaque (calls hmac)
- `update_and_get(&mut self, input: &[u8]) -> &mut Self`
- `finalize(&mut self) -> Vec<u8>` — opaque (calls hmac)

### CryptographicHash

- `new(algo: &str) -> Result<Self>` — opaque (calls sha1/sha2)
- `update(&mut self, input: &[u8])` — opaque (calls sha1/sha2)
- `finalize(&mut self) -> Vec<u8>` — opaque (calls sha1/sha2)

### aes_cbc

- `aes_256_cbc_encrypt(ptext: &[u8], key: &[u8], iv: &[u8]) -> Result<Vec<u8>, EncryptionError>` — opaque
- `aes_256_cbc_decrypt(ctext: &[u8], key: &[u8], iv: &[u8]) -> Result<Vec<u8>, DecryptionError>` — opaque

### Aes256Ctr32

- `NONCE_SIZE: usize` (associated constant)
- `new(aes256: Aes256, nonce: &[u8], init_ctr: u32) -> Result<Self>` — opaque
- `from_key(key: &[u8], nonce: &[u8], init_ctr: u32) -> Result<Self>` — opaque
- `process(&mut self, buf: &mut [u8])` — opaque

### aes_gcm (module-level)

- `TAG_SIZE: usize = 16`
- `NONCE_SIZE: usize = 12`

### Aes256GcmEncryption

- `TAG_SIZE: usize` (associated constant)
- `NONCE_SIZE: usize` (associated constant)
- `new(key: &[u8], nonce: &[u8], associated_data: &[u8]) -> Result<Self>`
- `encrypt(&mut self, buf: &mut [u8])`
- `compute_tag(self) -> [u8; TAG_SIZE]`

### Aes256GcmDecryption

- `TAG_SIZE: usize` (associated constant)
- `NONCE_SIZE: usize` (associated constant)
- `new(key: &[u8], nonce: &[u8], associated_data: &[u8]) -> Result<Self>`
- `decrypt(&mut self, buf: &mut [u8])`
- `verify_tag(self, tag: &[u8]) -> Result<()>`

### HPKE (excluded)

Excluded entirely — complex external crypto provider (`hpke-rs`).

- `SimpleHpkeSender` trait
- `SimpleHpkeReceiver` trait
- `SignalHpkeCiphertextType` enum

## Public functions — libsignal-core

Depends on: `curve25519-dalek`, `x25519-dalek`, `sha2`, `uuid`, `zerocopy`, `derive_more`, `rand`

### E164

- `new(number: NonZeroU64) -> Self`
- `to_be_bytes(&self) -> [u8; 8]`
- `from_be_bytes(bytes: [u8; 8]) -> Option<Self>`

### SpecificServiceId

- `from_uuid_bytes(bytes: [u8; 16]) -> Self`
- `service_id_binary(&self) -> Vec<u8>`
- `service_id_fixed_width_binary(&self) -> ServiceIdFixedWidthBinaryBytes`
- ~~`service_id_string(&self) -> String`~~ — excluded (uses `format!`)
- `parse_from_service_id_binary(bytes: &[u8]) -> Option<Self>`
- `parse_from_service_id_fixed_width_binary(bytes: &ServiceIdFixedWidthBinaryBytes) -> Option<Self>`
- `parse_from_service_id_string(input: &str) -> Option<Self>` (calls `ServiceId::parse_from_service_id_string`)

### ServiceId

- `kind(&self) -> ServiceIdKind`
- `service_id_binary(&self) -> Vec<u8>`
- `service_id_fixed_width_binary(&self) -> ServiceIdFixedWidthBinaryBytes`
- ~~`service_id_string(&self) -> String`~~ — excluded (uses `format!`)
- `parse_from_service_id_binary(bytes: &[u8]) -> Option<Self>`
- `parse_from_service_id_fixed_width_binary(bytes: &ServiceIdFixedWidthBinaryBytes) -> Option<Self>`
- `parse_from_service_id_string(input: &str) -> Option<Self>` — `strip_prefix` replaced by `strip_pni_prefix`, a byte-prefix test and `split_at` (patch `core-address-ServiceId-parse_from_service_id_string`); calls `str::{len, as_bytes, split_at}`, which `Core/FunsExternal.lean` defines (see [Lean model choices](#lean-model-choices)), and `Uuid::try_parse`, which has no model
- `raw_uuid(self) -> Uuid`
- derived `PartialEq` (with the derived `PartialEq` of `SpecificServiceId`), and `PartialEq<SpecificServiceId<KIND>> for ServiceId`
- ~~`to_protocol_address(&self, device_id: DeviceId) -> ProtocolAddress`~~ — excluded (calls `service_id_string`)

### DeviceId

- `new(id: u8) -> Result<Self, InvalidDeviceId>`
- `new_nonzero(id: NonZeroU8) -> Result<Self, InvalidDeviceId>`

### ProtocolAddress

- `new(name: String, device_id: DeviceId) -> Self`
- derived `Clone` (with the derived `Clone` of `DeviceId`)
- `name(&self) -> &str`
- `device_id(&self) -> DeviceId`

### PublicKey

- `deserialize(value: &[u8]) -> Result<Self, CurveError>` — the `log::warn!` for trailing bytes moves into `log_public_key_trailing_bytes`, which stays opaque; calls `split_first` and `split_first_chunk` of `core::slice`, which `Core/FunsExternal.lean` defines (see [Lean model choices](#lean-model-choices))
- `TryFrom<&[u8]>` (calls `deserialize`)
- `public_key_bytes(&self) -> &[u8]`
- `from_djb_public_key_bytes(bytes: &[u8]) -> Result<Self, CurveError>`
- `serialize(&self) -> Box<[u8]>`
- `verify_signature(&self, message: &[u8], signature: &[u8]) -> bool`
- `verify_signature_for_multipart_message(&self, message: &[&[u8]], signature: &[u8]) -> bool` — extracted with its body (calls `curve25519::PrivateKey::verify_signature`; see "curve25519 (submodule)")
- `key_type(&self) -> KeyType`
- `is_canonical(&self) -> bool`
- `PartialEq` (calls `ConstantTimeEq for PublicKey`, `key_data` and the derived `PartialEq` of `KeyType`)

### PrivateKey

- `deserialize(value: &[u8]) -> Result<Self, CurveError>` — calls `scalar::clamp_integer`, bound to upstream `dalek-cryptography/curve25519-dalek`
- `TryFrom<&[u8]>` (calls `deserialize`)
- `serialize(&self) -> Vec<u8>`
- `public_key(&self) -> Result<PublicKey, CurveError>` — extracted with its body (calls `curve25519::PrivateKey::from` and `derive_public_key_bytes`)
- `key_type(&self) -> KeyType`
- `calculate_signature(...)` — extracted with its body (calls `calculate_signature_for_multipart_message`)
- `calculate_signature_for_multipart_message(...)` — extracted with its body (calls `curve25519::PrivateKey::calculate_signature`; see "curve25519 (submodule)")
- `calculate_agreement(&self, their_key: &PublicKey) -> Result<Box<[u8]>, CurveError>` — extracted with its body (calls `curve25519::PrivateKey::from` and `curve25519::PrivateKey::calculate_agreement`, and compares the result with 32 zero bytes through `ConstantTimeEq` of `subtle`)

### KeyPair

- `generate(csprng: &mut R) -> Self` — extracted with its body (calls `curve25519::PrivateKey::new`, `derive_public_key_bytes` and `private_key_bytes`)
- `new(public_key: PublicKey, private_key: PrivateKey) -> Self`
- `from_public_and_private(public_key: &[u8], private_key: &[u8]) -> Result<Self, CurveError>`
- `calculate_signature(...)` — extracted with its body (calls `PrivateKey::calculate_signature`)
- `calculate_agreement(&self, their_key: &PublicKey) -> Result<Box<[u8]>, CurveError>` — extracted with its body (calls `PrivateKey::calculate_agreement`)

### curve25519 (submodule)

The core profile does not exclude this module. `KeyPair::generate`, `PrivateKey::public_key` and `PrivateKey::calculate_agreement` call five of its items, which are extracted with their bodies: `PrivateKey::new`, `derive_public_key_bytes`, `private_key_bytes`, `From<[u8; 32]> for PrivateKey` and `PrivateKey::calculate_agreement`. The last is extracted after the patch `core-curve_curve25519-PrivateKey-calculate_agreement-trace_block`, which removes its `trace_block!` line (see [Gated out or opaque under the `extraction` feature](#gated-out-or-opaque-under-the-extraction-feature)). Its signer and verifier, `PrivateKey::calculate_signature` and `PrivateKey::verify_signature`, are extracted with their bodies after two patches: `core-curve_curve25519-PrivateKey-signature-trace_block` removes their `trace_block!` lines, and `core-curve_curve25519-sha512_parts` replaces each of their three SHA-512 states, fed with `update` and reduced with `Scalar::from_hash`, by `Scalar::from_bytes_mod_order_wide` of the digest that the new helper `sha512_parts` computes over the same parts; `sha512_parts` stays opaque (see "Own code without a body"). The module was first excluded because Charon panicked on the `simplify_constants` pass on an array constant in `calculate_signature`; that panic does not occur with Charon `c15e066e00d7e4968a743d5095aa8e14e5a7c530`. The protocol profile still excludes the module.

These items, and `PublicKey::is_torsion_free` of `curve.rs`, which is extracted with its body, call items of two crates outside libsignal:

- `curve25519-dalek` 5.0.0: the function `scalar::clamp_integer`, the types `edwards::EdwardsPoint`, `edwards::EdwardsBasepointTable` and `scalar::Scalar`, the functions `MontgomeryPoint::to_edwards`, `EdwardsPoint::is_torsion_free`, `EdwardsPoint::compress`, `EdwardsPoint::vartime_double_scalar_mul_basepoint`, `CompressedEdwardsY::as_bytes`, `Scalar::from_bytes_mod_order_wide`, `Scalar::as_bytes`, `Scalar + Scalar`, `Scalar * Scalar`, `&Scalar * &EdwardsBasepointTable` and `-EdwardsPoint`, and the constant `ED25519_BASEPOINT_TABLE` (`curve25519_dalek.*` in `Core/TypesExternal.lean` and `Core/FunsExternal.lean`) are bound as abbreviations of upstream `dalek-cryptography/curve25519-dalek`'s extracted Lean definitions on its serial `64bit-tables` backend (commit `0040d7b0`), with three recorded scope gaps in `Protocols/LEDGER.md` (`src/backend/serial/u64/field.rs` refactor difference against crates.io 5.0.0, closing on 5.1.0; the source match of the items bound for the signer and the verifier, not yet compared function by function; and, separately, the assumption that the AVX2 and AVX-512 IFMA/VL SIMD paths, which `x86_64` builds with the SIMD backend can take for `is_torsion_free` and `vartime_double_scalar_mul_basepoint` when the CPU supports them, agree with the proved serial code). `Scalar * Scalar` and `Scalar + Scalar` are bound to upstream's `«64bit-tables»` implementations, not to its wrappers that dispatch on the axiom `get_target`. `Scalar::from_bytes_mod_order` has no `«64bit-tables»` variant upstream: `Core/FunsExternal.lean` restates upstream's translated body with the `«64bit-tables»` `reduce`.
- `x25519-dalek` 3.0.0: the types `StaticSecret`, `PublicKey` and `SharedSecret`, and the functions `From<[u8; 32]> for StaticSecret`, `StaticSecret::to_bytes`, `From<&StaticSecret> for PublicKey` (the base-point multiplication), `From<[u8; 32]> for PublicKey`, `PublicKey::as_bytes`, `StaticSecret::diffie_hellman` and `SharedSecret::as_bytes` (`x25519_dalek.x25519.*` in `Core/TypesExternal.lean` and `Core/FunsExternal.lean`) remain bodyless axioms under `X25519SecretContract` and `X25519AgreementContract` in `Protocols/PQXDH/Contracts.lean`.

Contains:
- `AGREEMENT_LENGTH: usize = 32`
- `PRIVATE_KEY_LENGTH: usize = 32`
- `PUBLIC_KEY_LENGTH: usize = 32`
- `SIGNATURE_LENGTH: usize = 64`
- `PrivateKey::new`, `calculate_agreement`, `calculate_signature`, `verify_signature`, `derive_public_key_bytes`, `private_key_bytes`

### Free functions

- `try_scoped(f: impl FnOnce() -> Result<T, E>) -> Result<T, E>`
- `derive_arrays(derive: impl FnOnce(&mut [u8])) -> ([u8; N1], [u8; N2], [u8; N3])` — opaque (uses zerocopy)
- `try_derive_arrays(derive: impl FnOnce(&mut [u8]) -> Result<(), E>) -> Result<(...), E>` — opaque (uses zerocopy)
- `VERSION: &str`

## Source modifications

The committed `rust/` tree is upstream libsignal at `upstream.commit` in `rust/aeneas-config.yml`. Every change made for extraction is a patch in [`translation-patches/`](translation-patches/), applied only to the work copy that Charon reads. Each patch header gives the change, the reason and the effect on the production build. This section indexes the patches. Items that a profile makes opaque or excludes in its YAML need no source change. The YAML lists them with the reason.

The correspondence claims concern protocol values and cryptographic operation order, not identical memory layout or logging locations. To revert a patch, delete it and require clean Charon LLBC, Aeneas generation of the same roots, `lake build Libsignal` and the production Rust build.

### Crate setup and tool attributes

| Patch | Change |
| --- | --- |
| `crypto-Cargo-extraction_feature`, `protocol-Cargo-extraction_feature` | An empty `extraction` feature |
| `crypto-lib-register_tool`, `protocol-lib-register_tool` | Under the feature, `register_tool(charon)`, so that `#[charon::…]` attributes are valid |

### Representation changes

| Patch | Change | Limitation |
| --- | --- | --- |
| `core-address-SpecificServiceId`, `core-address-DeviceId`, `core-e164-E164`, `crypto-aes_ctr-Aes256Ctr32`, `protocol-timestamp-Timestamp` | Tuple struct with one private field → struct with one named field | [aeneas#767](https://github.com/AeneasVerif/aeneas/issues/767) |
| `protocol-kem-Ciphertext`, `protocol-pqxdh-RecipientParameters` | Own the ciphertext (`Box<[u8]>`, `kem::SerializedCiphertext`) instead of borrowing it, so the types have no lifetime parameter; the caller clones the ciphertext it passes (`session_core::start_responder_session`) | Charon fails on a lifetime parameter in a field type |

### Gated out or opaque under the `extraction` feature

| Patch | Items | Limitation |
| --- | --- | --- |
| `protocol-lib-store_api`, `protocol-storage-store_api`, `protocol-storage_traits-store_traits`, `protocol-sealed_sender-store_api`, `protocol-session_management-store_api` | The `#[async_trait]` store traits, their in-memory implementations and the API that takes stores | Charon's hax frontend panics on the async store traits |
| `protocol-handshake-Handshake`, `protocol-pqxdh-Pqxdh-Handshake` | The `Handshake` trait and its impl (excluded); callers use the free functions (`protocol-ratchet-pqxdh_calls`, `protocol-pqxdh-InitiatorAgreement`) | Trait associated type with a lifetime parameter |
| `protocol-kem-DynParameters` | `DynParameters` and its blanket impl (excluded); five callers dispatch on `KeyType` directly: `KeyKind::key_length` for `Public` and for `Secret`, `Key<Public>::encapsulate`, `Key<Secret>::decapsulate` and `Ciphertext::deserialize`. `protocol-kem-KeyPair-generate` does the same for `KeyPair::generate` | `dyn` trait dispatch |
| `protocol-error-ApplicationCallbackError` | The variant and its constructor | Not recorded; the variant holds a `Box<dyn Error>` |
| `protocol-state_session-SessionUsabilityRequirements` | `bitflags!` type → a `u32` newtype with the same constants, `all` and `contains` | `bitflags!` generic iterator code |
| `protocol-timestamp-Timestamp-serde`, `protocol-timestamp-Timestamp-Distribution` | The serde derives and the `Distribution` impl of `Timestamp` | Not recorded |
| `crypto-hash-CryptographicMac`, `crypto-hash-CryptographicHash` | The `Clone` derive (gated) and the enum (opaque) | Not recorded |
| `protocol-kem-KeyMaterial` | Explicit `Deref` to `[u8]` instead of `derive_more::Deref` with `forward` | Forwarding dereference gives an Aeneas type mismatch |
| `protocol-kem_kyber1024-Parameters-trace_block` | The `let _trace = libsignal_debug::trace_block!(..)` line of `Parameters::encapsulate` and of `Parameters::decapsulate` (gated with `#[cfg(not(feature = "extraction"))]`) | `trace_block!` expands to an inline `const { .. }` block; Aeneas stops with `Failure("Expected a primitive constant")` |
| `core-curve_curve25519-PrivateKey-calculate_agreement-trace_block` | The `let _trace = libsignal_debug::trace_block!(..)` line of `curve25519::PrivateKey::calculate_agreement`, replaced in the work copy by a comment, so no line moves. libsignal-core has no `extraction` feature, so the line is removed from the work copy rather than gated | `trace_block!` expands to an inline `const { .. }` block; Aeneas stops with `Failure("Expected a primitive constant")` |
| `core-curve_curve25519-PrivateKey-signature-trace_block` | The `let _trace = libsignal_debug::trace_block!(..)` lines of `curve25519::PrivateKey::calculate_signature` and `curve25519::PrivateKey::verify_signature`, replaced in the work copy by comments, as for `calculate_agreement` | As for `calculate_agreement` |

### Rewrites of translated code

Each workaround names its limitation in the patch header or in a comment in the patched source.

| Patch | Change | Limitation | Revert when |
| --- | --- | --- | --- |
| `core-address-ServiceId-parse_from_service_id_string` | `input.strip_prefix("PNI:")` → `strip_pni_prefix(input)`, a new function at the end of the file that tests that `input.as_bytes()` starts with `b"PNI:"` (a length check and a slice comparison) and returns the second half of `input.split_at(4)` | `str::strip_prefix` is generic over `core::str::pattern::Pattern`, which the profiles exclude (generic associated types); without the patch Aeneas reports "Could not find: trait_decl_id" at the signature of `strip_prefix` and leaves the parser without a body | `core::str::pattern` translates |
| `core-curve-PublicKey-deserialize-logging` | The `log::warn!` for trailing bytes in `PublicKey::deserialize` moved into `log_public_key_trailing_bytes`, a `#[track_caller]` function called on the line of the old call with `tail.len()`; same level, target, module path, file, line and message, with one extra stack frame (the helper's) while the warning is logged | Aeneas stops with an internal error on the `log!` expansion, then with `Not_found` in `llbc/FunsAnalysis.ml` | `log!` translates inline |
| `protocol-crypto-hkdf_sha256`; callers `protocol-ratchet_keys-MessageKeys-derive_keys`, `protocol-ratchet_keys-RootKey-create_chain`, `protocol-pqxdh-HandshakeKeys-derive_with_label` | Byte-slice HKDF-SHA256 helper, same salt/input/info/output | Charon cannot lift HKDF's generic-array associated types under `--preset=aeneas` | `Hkdf::<Sha256>::expand` translates inline |
| `protocol-crypto-hmac_sha256_parts`; caller `protocol-protocol-SignalMessage-compute_mac` | One HMAC-SHA256 state fed the same three parts in order | Same associated-type limitation, for incremental `Hmac` | Inline `Hmac::update` calls translate |
| `core-curve_curve25519-sha512_parts`; callers `curve25519::PrivateKey::calculate_signature` and `curve25519::PrivateKey::verify_signature` | The three SHA-512 states of the signer and the verifier, each fed with `update` and reduced with `Scalar::from_hash`, become `Scalar::from_bytes_mod_order_wide` of `sha512_parts(prefix, message, suffix)`, a new helper at the end of the file that hashes the same parts in the same order. In curve25519-dalek 5.0.0, `Scalar::from_hash(h)` is `Scalar::from_bytes_mod_order_wide` of the 64-byte digest (`src/scalar.rs:663-670`). A test of both versions on 300 random keys and messages gave the same signatures and the same verdicts | The `sha2` state reaches `hybrid-array`'s generic associated type `ArraySize`, which Charon cannot lift under `--preset=aeneas` | Charon lifts the generic associated types of `hybrid-array` |
| `protocol-kem-KeyPair-generate` | `key_type.parameters().generate(csprng)` → a `match` on `KeyType` that calls `<kyber1024::Parameters as Parameters>::generate(csprng)`, as `protocol-kem-DynParameters` does for the other uses | `dyn` trait dispatch | `dyn` dispatch translates, or `KeyType` gets more variants (then the `match` needs them) |
| `protocol-pqxdh-HandshakeKeys-derive_with_label` | Replace `derive_arrays` with a zeroed 96-byte buffer and three fixed 32-byte copies; retain the same HKDF call, label, error expectation and chain counter zero | Excluded zerocopy traits leave impls that trigger an Aeneas prepass error; retaining them exposes unsupported pointer operations | The original array helper translates with concrete splitting and no added assumptions |
| `protocol-pqxdh-pqxdh_initiate` | `encapsulate(&mut csprng)` → `encapsulate::<R>(&mut *csprng)` | For a `&mut &mut R` argument Aeneas generates an ill-typed RNG state update | The double borrow translates |
| `protocol-double_ratchet-error_messages` | Four literals moved to named `&str` constants with the same bytes | Aeneas loses a literal returned from a `map_err` closure ("no bottoms in the value") | Inline literals translate |
| `protocol-double_ratchet-option_map_closures` | `map(SenderChain::from_pb)` → `map(\|chain\| SenderChain::from_pb(chain))`, same for `to_pb` | Function-item arguments to `Option::map` are not translated | The function-item form translates |
| `protocol-double_ratchet-logging` | The four `log!` calls in `consume_message_key` and `find_receiver_chain_index` moved into `log_duplicate_message`, `log_future_message_limit`, `log_jump_ahead` and `log_corrupt_receiver_chain`, same level and message, called at the same point | As for `protocol-triple_ratchet-logging` | `log!` translates inline |
| `protocol-double_ratchet-take_skipped_key` | `MessageKeyGenerator::from_pb(key_pb).map(Some).map_err(InvalidSessionError)` moved unchanged into `skipped_key_from_pb` | `from_pb` is opaque and returns a `&'static str` error; moving it into `InvalidSessionError` hits the static-borrow defect described for `DecryptionError` | The expression translates inline |
| `protocol-double_ratchet-dh_ratchet_step` | The first statement of `dh_ratchet_step`, `self.sender_chain.as_ref().ok_or(InvalidSessionError("missing sender chain"))?.ratchet_key.private_key`, becomes `let Some(sender_chain) = self.sender_chain.as_ref() else { return Err(InvalidSessionError("missing sender chain").into()); };` followed by the read of `private_key`. The function stays transparent. | From nightly-2026.10.24-74aabd5 on (checked up to nightly-2026.11.10-0d21a9e), Aeneas stops on the original body with `Unreachable` in `interp/InterpExpansion.ml`. The trigger is `.ok_or(E)?` on a borrow of `self`, then the `&mut self` call `take_root_key`, then `?` on `create_chain`, whose error type holds a `&'static str`. The nightlies 2026.09.30-0855ce1 and 2026.10.15-cd41995 translate the original | The original `?` form translates |
| `protocol-triple_ratchet-error_messages` | Five literals (`"version does not fit in u8"`, `"encrypt"`, `"decrypt"`, `"invalid sender/receiver chain message keys"`) moved to named `&str` constants with the same bytes | As in `double_ratchet.rs`, for literals returned from closures and early returns | Inline literals translate |
| `protocol-triple_ratchet-logging` | The `log::error!` in `encrypt` and the `log::warn!` in `decrypt` moved into `log_sender_chain_corrupt` / `log_receiver_chain_corrupt`, same level and message, called at the same point; log records now give the helper's line | Aeneas stops with an internal error on `log!` expansions | `log!` translates inline |
| `protocol-triple_ratchet-address_pair` | `local_address.map(\|addr\| (addr, remote_address))` → a helper whose body is the equivalent `match` | A closure returning two borrows cannot be ended; the same `match` inline fails to join its branches | Either inline form translates |
| `protocol-triple_ratchet-decrypt-aes_cbc_errors` | `Err(BadKeyOrIv)` / `Err(BadCiphertext(msg))` arms → `Err(e) if is_bad_key_or_iv(&e)` / `Err(e)`; the message is built by `decrypt_failure_message(e)`, which matches `BadCiphertext(msg)` and formats as before. Its `BadKeyOrIv` arm is `unreachable!`, because the guard handles that variant first. | `BadCiphertext(&'static str)` comes from an opaque call; Aeneas has no loan for that static borrow, so expanding the variant or copying the field fails | Matching the variants inline translates |
| `protocol-triple_ratchet-decrypt-spqr_errors` | `match e { StateDecode => …, _ => … }` → `if is_state_decode(&e) { … } else { … }` with the same two results | `spqr::Error` has an `InvalidParams(&'static str)` variant; matching it hits the same static-borrow defect (a crash in Aeneas's translation pass) | Same |
| `protocol-triple_ratchet-from_session_state` | Parameter `state` renamed `session_state` | A parameter named like the `state` module shadows it in the generated Lean ([aeneas#1098](https://github.com/AeneasVerif/aeneas/issues/1098)) | Aeneas avoids the clash |
| `protocol-protocol-SignalMessage-verify_mac_with_addresses` | The two `log::warn!` calls in `SignalMessage::verify_mac_with_addresses` moved into `log_invalid_local_addresses` / `log_address_mismatch`, same level and message, called at the same point | As for `protocol-triple_ratchet-logging` | `log!` translates inline |
| `protocol-state_session-promote_matching_session` | The search loop of `SessionRecord::promote_matching_session` moves into the new method `find_previous_session`, an index loop that decodes each stored session inline; the local `state` is renamed `promoted` | At nightly-2026.10.30-de16f3c Aeneas stops on the original `for` loop over `previous_session_states().enumerate()` with an internal error (`interp/InterpReduceCollapse.ml`), and the closure impls of `previous_session_states` fail a prepass (see the YAML). A local named `state` hides the `state` module in the generated Lean ([aeneas#1098](https://github.com/AeneasVerif/aeneas/issues/1098)) | The original loop translates |
| `protocol-state_session-set_unacknowledged_kyber_pre_key_id` | `as_mut().expect(..)` → `take().expect(..)`, then the updated value is stored back with `Some(pending)` | For `expect` on an `Option<&mut T>` Aeneas generates a write-back function, but its model of `Option::expect` returns the value only, so the Lean does not type-check | The model of `expect` has the write-back |
| `protocol-session_core-prekey_steps`; callers `protocol-session-process_prekey`, `protocol-session-process_prekey_bundle` | The stretches of code of the `async` callers `process_prekey`, `process_prekey_impl` and `process_prekey_bundle` between two store calls move into the functions of the new module `session_core`. The callers keep every store call in its place and call the functions in the original order. The functions cover the trust answer, the two signature checks, the initiator's key choice, session set-up (up to `ratchet::initialize_alice_session`) and pending prekey IDs, and the responder's session lookup, version check, Kyber checks and session set-up (up to `ratchet::initialize_bob_session`). The `log::info!` call of `process_prekey_bundle` stays in the caller | Charon cannot translate the `async` store traits, so the extraction leaves out the `session` module | Charon translates the `async` store traits |
| `protocol-protocol-PreKeySignalMessage-kyber_ciphertext` | `self.kyber_payload.as_ref().map(\|kyber\| &kyber.ciphertext)` → a `match` on `&self.kyber_payload` that returns `Some(&kyber.ciphertext)` or `None` | At nightly-2026.10.30-de16f3c Aeneas cannot translate the closure, which returns a borrow of a field of its argument ("Can't end abstraction 3 as it is set as non-endable") | The closure form translates |
| `protocol-state_session-archive_current_state_inner` | `self.previous_sessions.insert(0, …)` → `push` when the list is empty, `insert(0, …)` otherwise; the session is encoded first, as before | The pinned library model of `Vec::insert` fails at index `len`, where Rust appends (see [Known model defects](#known-model-defects)) | The library models `insert` at index `len` as an append |
| `protocol-state_session-add_receiver_chain-logging` | The `log::info!` in `SessionState::add_receiver_chain` moved into `log_trimming_receiver_chain`, a `#[track_caller]` function called on the line of the old call with the session state. The helper's `log::info!` has the same format string and arguments, so they are evaluated only when the level is enabled; same level, target, module path, file, line and message, with one extra stack frame (the helper's) while the message is built and while the record is dispatched, which a logger or the shared panic hook that reads the stack can observe | Aeneas reports "Internal error: please file an issue" at the `log!` expansion, then stops with `Not_found` in `llbc/FunsAnalysis.ml` | `log!` translates inline |
| `protocol-ratchet_keys-RootKey-derive_arrays` | In `RootKey::create_chain`, `derive_arrays` replaced by a zeroed 64-byte buffer filled by the same `hkdf_sha256` call, then copied into the 32-byte root key and chain key; the same `expect` message | `derive_arrays` has no body in any profile: the core profile excludes it (its zerocopy-based impls crash an Aeneas pre-pass), and the protocol profile has only an outside declaration for it. Without the patch the keys would come from that bodiless function | The original array helper translates with concrete splitting and no added assumptions |
| `protocol-kem_kyber1024-Parameters-box_from_slice` | In `Parameters::encapsulate` and `Parameters::decapsulate`, `x.as_ref().into()` → `Box::from(x.as_ref().to_vec())` for the shared secret and the ciphertext | Aeneas's library models `<[T]>::to_vec` and `From<Vec<T>> for Box<[T]>` but not `From<&[T]> for Box<[T]>`, which would enter the closure as an axiom | The library models `From<&[T]> for Box<[T]>` |
| `protocol-kem_kyber1024-Parameters-encapsulate-random` | `csprng.random()` for the 32-byte randomness of `Parameters::encapsulate` → a loop over the array that sets each byte to `csprng.next_u32() as u8`. This makes the same 32 calls to `next_u32` in the same order as `rand` 0.9.4, and holds only for that pin | `Rng::random` reaches the `rand` 0.9 traits `Distribution` and `Rng`, which refer to each other; the generated `Types.lean` does not type-check | Mutually recursive traits translate |
| `protocol-kem_kyber1024-Parameters-try_from_deref` | `pub_key.as_ref()` and `secret_key.as_ref()` → `&**pub_key` and `&**secret_key` as the key bytes of `MlKem1024PublicKey::try_from` and `MlKem1024PrivateKey::try_from` | `KeyMaterial` dereferences to `[u8]`, so `as_ref()` is `<[u8] as AsRef<[u8]>>::as_ref`, which Aeneas's library does not model; the extraction would declare it as an axiom | The library models `<[T] as AsRef<[T]>>::as_ref` |

### Outside `rust/`

The root `Cargo.toml` adds `exclude = [".aeneas"]`, so Cargo does not treat the work copy in `.aeneas/work/` as part of the repository's workspace.

The helper `log_public_key_trailing_bytes` (in core's `curve.rs`) is marked opaque in `aeneas-config.core.yml`, and `Core/FunsExternal.lean` defines it as `ok ()`. The helpers `log_*` (in `double_ratchet.rs`, `triple_ratchet.rs`, `protocol.rs` and `state/session.rs`), `skipped_key_from_pb`, `is_bad_key_or_iv`, `decrypt_failure_message` and `is_state_decode` are marked opaque in `aeneas-config.protocol.yml`, because their bodies contain the constructs listed above. `Protocol/FunsExternal.lean` gives Lean definitions for all of them except `decrypt_failure_message` (see [Lean model choices](#lean-model-choices)), so only that message formatting stays external.

## Lean model choices

`Protocol/TypesExternal.lean` and `Protocol/FunsExternal.lean` start from the Aeneas templates. A declaration that an imported Shared/Core/Crypto module already provides is dropped and replaced by a `(dropped axiom …)` line. The remaining choices are:

| Declaration | Model | Reason |
| --- | --- | --- |
| `prost::Message::{encode, encode_to_vec, decode}` defaults; `GenericSignedPreKey::deserialize` default | `@[trait_default]` definition that calls an external indexed by the types (`….external`) | `impl_def` must unfold a default to close a trait instance; an axiom taking the instance itself cannot be unfolded. Rust coherence allows one impl per type, so indexing by types loses nothing compared with one external per impl. These bodies were already opaque on `main`. |
| `rand_core::TryRngCore::unwrap_err` default | `fun self => ok self` | rand_core 0.9.5 returns `UnwrapErr(self)`, and Aeneas models `UnwrapErr<R>` as `R` |
| `FnOnce::call_once` for `Into::into` used as a function value | `fun f x => f x` | The template prints the type without parentheses; calling a function item applies it |
| `core::num::error::TryFromIntError` (`Shared/Core.lean`) | Alias of the backend's `Aeneas.Std.core.num.error.TryFromIntError` | The backend now defines it, so a separate opaque type made the two incompatible |
| `u8::try_from(u32)` | `core.num.tryFromUScalar .U8` from the backend | The backend's checked conversion is the same operation |
| `signal_crypto::aes_cbc::{aes_256_cbc_encrypt, aes_256_cbc_decrypt}` and their error types | Reuse the crypto profile's externals and types | Protocol and Crypto share one AES-CBC model. Exact-match tweaks remove Protocol's duplicate error types and fail if their generated shape changes. |
| `spqr::{initial_state, send, recv}` | Externals | The SPQR v1.6.0 interface libsignal consumes. This repository assumes `spqr::initial_state`, `spqr::send`, `spqr::recv` and the `Display` formatter of `spqr::Error` without bodies. It imports nothing from SPQR-verify, a separate project that extracts SPQR itself and proves specifications of some SPQR functions. `ChainParams::default` of SPQR and the constant `DEFAULT_CHAIN_PARAMS` that it returns are not externals: the `include` list of `aeneas-config.protocol.yml` translates them with their bodies, because `ratchet::spqr_chain_params` calls `Default::default()` |
| `triple_ratchet::{is_state_decode, is_bad_key_or_iv}` | `ok (match error with \| .StateDecode => true \| _ => false)` and the same for `BadKeyOrIv` | Exact transcription of the `matches!` bodies; the Lean inductive has no borrow problem |
| The `log_*` helpers in `double_ratchet`, `triple_ratchet` and `protocol`, and `curve::log_public_key_trailing_bytes` in Core | `ok ()` | The model leaves out the log records and the loggers' effects, and assumes that an enabled logger returns; then logging affects neither protocol state nor results |
| `Option::default` | `fun T => ok none` | The derived `Default` of `SessionStructure`, which `decode` takes as an argument, calls it. The Aeneas library does not model it |
| `String::clone` (`Core/FunsExternal.lean`) | `fun s => ok s` | The clone holds the same characters. Core's derived `Clone` of `ProtocolAddress` clones the name with it, and `session_core::require_trusted_identity` calls that `Clone` for the `UntrustedIdentity` error; Protocol uses Core's definition |
| `<str as ToOwned>::to_owned` | The Lean string with the bytes of the slice when they are valid UTF-8, else `fail .panic`; body from SPQR-verify (`Protocols/ATTRIBUTION.md`) | A Rust `&str` is valid UTF-8 and `to_owned` copies its bytes. Aeneas's `Str` has no UTF-8 invariant, so the model checks the bytes to build a Lean `String`. The Aeneas library builds no `String` from a `str`. `session_core::required_kyber_ciphertext` and `pqxdh_accept` call it on string literals |
| `uuid::fmt::Hyphenated::LENGTH` (`Core/FunsExternal.lean`) | `ok 36#usize` | uuid 1.23.4 declares `pub const LENGTH: usize = 36`. `ServiceId::parse_from_service_id_string` compares the input length with it; `Uuid::try_parse` stays external |
| `PartialEq for uuid::Uuid` (`Core/FunsExternal.lean`) | `ok (decide (self.bytes = other.bytes))` | uuid 1.23.4 declares `struct Uuid([u8; 16])` with a derived `PartialEq`, which compares the 16 bytes. Core's derived equality of `ServiceId` calls it |
| `PublicKey::verify_signature` | Dropped; Core's definition is used | `session_core::verify_bundle_signatures` calls it. Core defines it over its extracted `verify_signature_for_multipart_message`, so no Protocol-side verifier axiom enters the closure |
| `KeyPair::generate`, `PrivateKey::public_key` | Dropped; Core's generated definitions `libsignal_core.curve.KeyPair.generate` and `libsignal_core.curve.PrivateKey.public_key` have the names that the Protocol code calls. `Core/CurveProvider.lean` makes the root names `curve.KeyPair.generate` and `curve.PrivateKey.public_key` aliases of these definitions | Core extracts both functions with their bodies. There is one constant for each Rust function, and the PQXDH statements, which use the root names, speak of the extracted definitions |
| `PrivateKey::{calculate_signature, calculate_signature_for_multipart_message}`, `PublicKey::verify_signature_for_multipart_message` | Dropped; Core's generated definitions have the names that the Protocol code calls, and `Core/CurveProvider.lean` makes the root names (`curve.PrivateKey.calculate_signature` and so on) that the contracts use abbreviations of them | Core translates them with their bodies (see "curve25519 (submodule)") |
| `double_ratchet::skipped_key_from_pb` | `MessageKeyGenerator::from_pb` followed by the same `map` and `map_err` | Transcription; `InvalidSessionError` translates to `Str` |
| `Iterator::position` for slice iterators | Transcription of the loop in core's `slice/iter/macros.rs`: apply the predicate in order, stop at the first `true`, consume that element | It was an axiom, so nothing fixed which receiver chain or skipped key `find_receiver_chain_index` and `take_skipped_key` select |
| `subtle::Choice` | Imported from upstream `dalek-cryptography/curve25519-dalek` (`Curve25519Dalek.Types`) in `Crypto/TypesExternal.lean` | Shares the single `subtle.Choice` type with upstream's extracted `curve25519-dalek` code |
| `Result::ok` (`Core/FunsExternal.lean`) | `some v` on `Ok v`, `none` on `Err _`; body from SPQR-verify (`Protocols/ATTRIBUTION.md`) | Transcription of the `match` in `library/core/src/result.rs`, with no step for a destructor. Rust's `ok` takes `self` and drops the error on `Err` (`E: [const] Destruct`). Because a destructor is arbitrary code that can have side effects, fail to terminate or panic (`library/core/src/ops/drop.rs`), the model is faithful only when dropping the error terminates and has no observable effect. That holds for `uuid::Error`, the error of the call on the result of `Uuid::try_parse` in `ServiceId::parse_from_service_id_string` (`rust/core/src/address.rs:270`), which is the only call that the account check reaches. In `uuid` 1.23.4 (`src/error.rs:5-38`), `uuid::Error` is a struct around an enum of scalars, unit variants and, with the `std` feature, a `&'static str`, with no `Drop` implementation. Any use at another error type must establish the same property for that type |
| `Try::branch` and `FromResidual<Option<!>>::from_residual` for `Option` (`Shared/Core.lean`) | Imported from upstream `dalek-cryptography/curve25519-dalek` (`ForHumans.Specs.External.Core`) | Shares upstream's `Option` `?`-operator definitions without duplicating names |
| `str::len`, `str::as_bytes` (`Core/FunsExternal.lean`) | `len`: `ok (Slice.len s)`. `as_bytes`: `ok s` | Aeneas's `Str` is `Slice U8`, the bytes of the string, so `as_bytes` (a `transmute` in Rust) returns its argument and `len` (`self.as_bytes().len()`) their number. A slice holds at most `Usize.max` elements, so neither fails |
| `str::split_at` (`Core/FunsExternal.lean`) | The first `mid` bytes and the rest when `core.str.Str.isCharBoundary s mid`, else `fail .panic`. `isCharBoundary` transcribes `str::is_char_boundary`: `mid = 0`, or `mid` equal to the length when `mid` is at or past the end, or `(b as i8) >= -0x40` for the byte `b` at `mid` | Rust panics through `slice_error_fail` exactly when `is_char_boundary(mid)` fails. Aeneas's `Str` has no UTF-8 invariant, so the test reads the bytes it is given. `strip_pni_prefix` calls it at index 4 |
| `<String as Deref<Target = str>>::deref` (`Core/FunsExternal.lean`) | The slice of `s.toByteArray`, built as `toStr` builds a literal, when `s.utf8ByteSize ≤ Usize.max`, else `fail .panic` | Rust views the bytes of the string as a `&str`. A Rust `String` holds at most `isize::MAX` bytes, so its bytes fit in a slice. A Lean `String` has no bound, and no slice holds more than `Usize.max` bytes. The account check calls it on the names of the two addresses |
| `ConstantTimeEq for i32` (`subtle` 2.6.1, `Core/FunsExternal.lean`) | `ok (if a = b then 1#u8 else 0#u8)` (returning upstream's `subtle.Choice`) | The `i32` implementation casts both sides to `u32`, a bijection, and the `u32` implementation computes 1 for equal values and 0 otherwise without a branch. Timing is outside the model. `ConstantTimeEq for PublicKey` calls it as `0.ct_eq(&1)` only when the key types differ, which no Djb key reaches |
| `subtle::ConstantTimeEq` for `u8` and `[T]`; `From<Choice> for bool` (`Crypto/FunsExternal.lean`, `aeneas-config.crypto.yml`) | Imported from upstream `dalek-cryptography/curve25519-dalek` (`ForHumans.Specs.External.Subtle.Contract`, axiomatized under `RustAx.subtle`); `signal_crypto.subtle.ConstantTimeEq` aliased to `Curve25519Dalek.subtle.ConstantTimeEq` | Shares upstream's `subtle` models across Crypto, Core, Protocol, and upstream `curve25519-dalek` without name clashes. `ConstantTimeEq for i32` has its own row above |
| `core::slice::{first_chunk, split_last_chunk}` | Definitions with `List.take` and `List.drop` | The Aeneas library does not model them; the definitions follow the core library's documented results |
| `core::slice::{split_first, split_first_chunk}` (`Core/FunsExternal.lean`) | `split_first`: `none` on an empty slice, else the first element and a slice of the rest. `split_first_chunk N`: `none` when the slice has fewer than `N` elements, else an array of the first `N` elements (`List.take`) and a slice of the rest (`List.drop`); for `N = 0` an empty array and the whole slice | The Aeneas library does not model them; the definitions follow the core library's documented results. `PublicKey::deserialize` calls both, and no other extracted function does |
| `<Box<T, A> as AsRef<T>>::as_ref` | `fun x => ok x` | The `alloc` body returns `self`, a borrow of the boxed value with no failing path, and Aeneas models both `Box<T, A>` and `&T` as `T`. The allocator type parameter stays in the signature |
| `<Vec<T, A> as AsRef<[T]>>::as_ref` | `fun v => ok (alloc.vec.Vec.deref v)` | The `alloc` body returns `self`, deref-coerced to the slice of the elements; the library's `Vec.deref` gives that slice |
| `<Box<[T], A> as Clone>::clone` | `BoxSlice.cloneElems`, a private helper in the same file, clones the elements from the first to the last and returns the first failure | The `alloc` body clones the allocator, then clones the elements from the first to the last into a new box (`to_vec_in`, `into_boxed_slice`), so the first failing clone ends it. The library's `Slice.clone` runs the clones from the last element to the first, so the definition does not use it. For a type with a trivial clone, such as `u8`, `to_vec_in` copies the elements instead, which gives the same values. Aeneas models `Box<[T], A>` as `Slice T` with no allocator value, so only the element clones are modelled, with their failures. The `Clone` instance of `A` stays in the signature, unused |
| `<PhantomData<T> as Clone>::clone` | `fun x => ok x` | The `core` body returns `*self` |
| `triple_ratchet::decrypt_failure_message` | External | String formatting, as for `format!` elsewhere |
| `state::session::log_trimming_receiver_chain` | `ok ()` | The helper only logs. Its message is built from `sender_ratchet_key_for_logging` (which decodes the sender ratchet key and may log a warning of its own) and the chain count, and only when the level is enabled; nothing it computes reaches the session state or the result. The model also assumes that the helper returns: if a logger panics there, Rust unwinds before `remove(0)`, while the model goes on |

`OutgoingTripleRatchet::{from_session_state, encrypt}` and `TripleRatchet::{from_session_state, decrypt}` are transparent. Their Lean bodies contain the SPQR calls, the mixing of chain and SPQR keys, MAC verification, AES-CBC, error classification, and the order in which ratchet and SPQR state is committed. `SignalMessage::{compute_mac, verify_mac, verify_mac_with_addresses}` are transparent as well, so the MAC is computed and compared in translated code; HMAC-SHA256 (`hmac_sha256_parts`) is the remaining external. `RatchetState::{consume_message_key, take_skipped_key, find_receiver_chain_index}`, which `decrypt` calls, are transparent; `MessageKeyGenerator::from_pb` stays external.

## Own code without a body

This section lists functions of libsignal's own code that the extraction keeps without a body, with the reason. The list is not complete: the configuration comments give the reasons for the other opaque items.

| Item | Configuration | Reason | Layer | Translator revisions |
| --- | --- | --- | --- | --- |
| `crypto::hkdf_sha256`, the helper that `protocol-crypto-hkdf_sha256` adds | `opaque` | Its body is one call, `hkdf::Hkdf::<Sha256>::new(salt, input_key_material).expand(info, output)`, into the outside crate `hkdf`, whose generic-array associated types Charon cannot lift under `--preset=aeneas` (patch header). It is the HKDF-SHA256 primitive boundary | `charon` | not recorded |
| `impl prost::Message` for `SessionStructure` and the messages it contains (`Chain`, `ChainKey`, `MessageKey`, `PendingPreKey`, `PendingKyberPreKey`), generated by `prost-build` from `proto/storage.proto` | `opaque`, through the four `proto` Message patterns | With `include` lines on their methods, Aeneas fails: first "Unimplemented" on the `FnOnce` instance of `<u32 as Default>::default`, which the generated code passes as a function value, then "Internal error: please file an issue" | `aeneas` | Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca` |
| `call_once` of the closure `\|pending\| (pending.pre_key_id.into(), pending.ciphertext.as_slice())` that `UnacknowledgedPreKeyMessageItems::new` passes to `Option::map` | `opaque`, through `…::state::session::_::new::{impl core::ops::function::FnOnce<_> for _}` | The closure returns a borrow of a field of its argument. Aeneas fails on its body with "Can't end abstraction 16 as it is set as non-endable". `UnacknowledgedPreKeyMessageItems::new` itself is translated; it calls the closure through `Option::map`, then `Option::unzip`, which has no model | `aeneas` | Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca` |
| `curve25519::sha512_parts`, the helper that `core-curve_curve25519-sha512_parts` adds | `opaque` | Its body is one SHA-512 computation over byte slices in the `sha2` crate. The `sha2` state, and `Scalar::from_hash` which the signer and the verifier used before the patch, reach the generic associated type `ArraySize` of `hybrid-array` 0.4.13, which Charon cannot lift under `--preset=aeneas` ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)). The signer and the verifier keep their bodies | `charon` | Aeneas `8bb720c100a1bd598d251e8ef00b40bccb59bf6a`, Charon `c15e066e00d7e4968a743d5095aa8e14e5a7c530` |
| `signal_crypto::aes_cbc::{aes_256_cbc_encrypt, aes_256_cbc_decrypt}` | `opaque` | Each body is one chain of calls into the `cbc` crate (`Encryptor`/`Decryptor::new_from_slices`, then `encrypt_padded_vec`/`decrypt_padded_vec`) with an error mapping. Without the `opaque` entries, Charon translates the crate, and Aeneas stops with "Internal error" in the `update_array_default` pre-pass on `cbc::Decryptor` (`cbc-0.2.1/src/decrypt.rs:24-26`); the pre-pass runs before opacity, so an `opaque` entry for `cbc` does not help | `aeneas` | Aeneas `8bb720c100a1bd598d251e8ef00b40bccb59bf6a`, Charon `c15e066e00d7e4968a743d5095aa8e14e5a7c530` |
| `crypto::{hmac_sha256, hmac_sha256_parts}` | `opaque` | Each body is one HMAC-SHA256 computation in the `hmac` crate over byte slices. Without the `opaque` entries, Charon reports "GATs cannot work with the `--lift-associated-types` option" on `hybrid-array`'s `ArraySize`, reached from `Hmac<Sha256>` (`rust/protocol/src/crypto.rs:61`) ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) | `charon` | Charon `c15e066e00d7e4968a743d5095aa8e14e5a7c530` |

## Excluded and opaque items

Every `exclude` and `opaque` entry of the configurations in `rust/` (`charon.exclude` and `charon.opaque`), with the reason or the upstream issue. An `exclude` entry removes the item from the translation: nothing translated may refer to it. An `opaque` entry keeps the item's signature as a declaration without a body (an axiom in `FunsExternal.lean`, or a hand model where "Lean model choices" lists one). The configurations `aeneas-config.yml`, `aeneas-config.cbc.yml` and `aeneas-config.ratchet-state.yml` add no entry; the `ratchet-state` profile uses the entries of the protocol profile. Translator revisions are named where the failure was recorded with them. The table lists the entries in the order of the files. Most reasons restate the comments in the files; the others describe what the entry does in this configuration.

### `aeneas-config.core.yml` (18 entries)

| Kind | Item | Reason or upstream issue |
| --- | --- | --- |
| `exclude` | `libsignal_core::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::_::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::_::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::_::_::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::_::_::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::{impl core::error::Error for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::_::{impl core::error::Error for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_core::address::_::service_id_string` | Uses `format!`, which Aeneas does not translate |
| `exclude` | `libsignal_core::address::_::to_protocol_address` | Calls `service_id_string`, which uses `format!` |
| `exclude` | `core::str::pattern` | Uses generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `exclude` | `rand::distr::uniform` | Mutually recursive traits, which Aeneas does not translate |
| `exclude` | `zerocopy` | Raw pointer operations and generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `exclude` | `log` | Logging; the translated code reaches logging only through the helpers listed below |
| `exclude` | `libsignal_core::derive_arrays` | Built on `zerocopy`; its nested `Default<[u8; N]>` and zerocopy impls crash the `update_array_default` pre-pass of Aeneas (`PrePasses.matches_default_array`), which runs before opacity is applied, so `opaque` does not help |
| `exclude` | `libsignal_core::try_derive_arrays` | Built on `zerocopy`; its nested `Default<[u8; N]>` and zerocopy impls crash the `update_array_default` pre-pass of Aeneas (`PrePasses.matches_default_array`), which runs before opacity is applied, so `opaque` does not help |
| `opaque` | `libsignal_core::curve::log_public_key_trailing_bytes` | Logging helper (`log::warn!`, moved there by `core-curve-PublicKey-deserialize-logging`); the Lean model is `ok ()` |
| `opaque` | `libsignal_core::curve::curve25519::sha512_parts` | SHA-512 of byte slices, the helper that `core-curve_curve25519-sha512_parts` adds: one call into `sha2`, whose generic associated types Charon cannot lift ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); the signer and the verifier that call it are translated with their bodies |

### `aeneas-config.crypto.yml` (35 entries)

| Kind | Item | Reason or upstream issue |
| --- | --- | --- |
| `exclude` | `signal_crypto::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::_::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::_::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::_::_::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::_::_::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::{impl core::error::Error for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::_::{impl core::error::Error for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `signal_crypto::hpke` | HPKE (`hpke-rs`), outside the scope of the verification |
| `exclude` | `core::str::pattern` | Uses generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `exclude` | `rand::distr::uniform` | Mutually recursive traits, which Aeneas does not translate |
| `exclude` | `zerocopy` | Raw pointer operations and generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `exclude` | `log` | Logging; the translated code reaches logging only through the helpers listed below |
| `exclude` | `hybrid_array` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `cipher` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `crypto_common` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `ctr` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `digest` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `block_buffer` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `hmac` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `sha1` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `sha2` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `exclude` | `aes` | RustCrypto backend crate: the layout metadata of the opaque primitive types reaches its declarations, which use generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); no translated `signal-crypto` body calls it |
| `opaque` | `aes::autodetect::Aes256` | Keeps the AES type in the interface of `Aes256Ctr32::new`; this rule overrides the exclusion of `aes` for the type only, without its impls |
| `opaque` | `signal_crypto::aes_cbc::aes_256_cbc_encrypt` | Calls the `aes` and `cbc` crates; the AES-256-CBC primitive is the boundary |
| `opaque` | `signal_crypto::aes_cbc::aes_256_cbc_decrypt` | Calls the `aes` and `cbc` crates; the AES-256-CBC primitive is the boundary |
| `opaque` | `signal_crypto::aes_ctr::_::new` | Calls the `aes` and `ctr` crates; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_ctr::_::from_key` | Calls the `aes` and `ctr` crates; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_ctr::_::process` | Calls the `aes` and `ctr` crates; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::_::update` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::_::finalize` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::setup_gcm` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::hash::_::new` | Calls the `sha1`/`sha2`/`hmac` backends; the primitive is the boundary |
| `opaque` | `signal_crypto::hash::_::update` | Calls the `sha1`/`sha2`/`hmac` backends; the primitive is the boundary |
| `opaque` | `signal_crypto::hash::_::finalize` | Calls the `sha1`/`sha2`/`hmac` backends; the primitive is the boundary |

### `aeneas-config.protocol.yml` (162 entries)

| Kind | Item | Reason or upstream issue |
| --- | --- | --- |
| `exclude` | `libsignal_protocol::fingerprint::_::DisplayToDisplayDoc` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::fingerprint::_::PathToDisplayDoc` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::session_management::_::DisplayToDisplayDoc` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::session_management::_::PathToDisplayDoc` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::fingerprint::_::{impl libsignal_protocol::fingerprint::_::DisplayToDisplayDoc for _}` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::fingerprint::_::{impl libsignal_protocol::fingerprint::_::PathToDisplayDoc for _}` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::session_management::_::{impl libsignal_protocol::session_management::_::DisplayToDisplayDoc for _}` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::session_management::_::{impl libsignal_protocol::session_management::_::PathToDisplayDoc for _}` | Formatting scaffolding generated by `displaydoc`; excluded with its impls, so no reference to an excluded trait remains |
| `exclude` | `libsignal_protocol::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_protocol::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_protocol::_::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_protocol::_::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_protocol::_::_::{impl core::fmt::Debug for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_protocol::_::_::{impl core::fmt::Display for _}` | `Debug`, `Display` and `Error` impls: formatting and error reporting, which no statement uses |
| `exclude` | `libsignal_protocol::proto::_::_::{impl core::fmt::Debug for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::proto::_::_::{impl core::fmt::Display for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::proto::_::_::_::{impl core::fmt::Debug for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::proto::_::_::_::{impl core::fmt::Display for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::proto::_::_::_::_::{impl core::fmt::Debug for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::proto::_::_::_::_::{impl core::fmt::Display for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::{impl core::error::Error for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::_::{impl core::error::Error for _}` | Formatting impls of nested prost messages, three to five modules deep; their helper impls clash by name and Aeneas reports "no bottoms" |
| `exclude` | `libsignal_protocol::group_cipher::group_encrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::group_cipher::group_decrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::group_cipher::process_sender_key_distribution_message` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::group_cipher::create_sender_key_distribution_message` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session_management::message_encrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session_management::message_decrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session_management::message_decrypt_prekey` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session_management::message_decrypt_signal` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session::process_prekey` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session::process_prekey_impl` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::session::process_prekey_bundle` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::sealed_sender_encrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::sealed_sender_encrypt_from_usmc` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::sealed_sender_decrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::sealed_sender_decrypt_to_usmc` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::sealed_sender_multi_recipient_encrypt` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::sealed_sender_multi_recipient_encrypt_impl` | `async fn` API: its `impl Future` return type cannot be kept as an opaque declaration; nothing translated calls it |
| `exclude` | `libsignal_protocol::sealed_sender::_::deserialize` | The `[u8; ASSOCIATED_CONST]` array default in the local `PrefixRepr` crashes the `update_array_default` pre-pass of Aeneas, which runs before opacity is applied; its callers are gated or opaque |
| `exclude` | `libsignal_protocol::protocol::should_use_nonpq_session` | Takes an `f64`: the Aeneas Lean backend names `F64` but does not define it; only tests and the bridge layer call it |
| `exclude` | `libsignal_protocol::sender_keys::_::chain_ids_for_logging` | Builds a `Map` iterator, which the `Iterator` of the Aeneas library does not model, and returns `impl ExactSizeIterator`; its only caller is in the gated `group_cipher` module |
| `exclude` | `libsignal_protocol::kem::_::parameters` | Returns `&'static dyn DynParameters`: excluded so that the `dyn` trait and its blanket impl (with `&mut dyn CryptoRng`) are never translated; after the `DynParameters` and `KeyPair-generate` patches only the tests call it |
| `exclude` | `libsignal_protocol::state::session::_::previous_session_states::{impl core::ops::function::FnMut<_> for _}` | The `FnMut`/`FnOnce` impls of the map closure of the opaque `previous_session_states`; their bodies fail an Aeneas pre-pass ("Unexpected error"), so `opaque` cannot help |
| `exclude` | `libsignal_protocol::state::session::_::previous_session_states::{impl core::ops::function::FnOnce<_> for _}` | The `FnMut`/`FnOnce` impls of the map closure of the opaque `previous_session_states`; their bodies fail an Aeneas pre-pass ("Unexpected error"), so `opaque` cannot help |
| `exclude` | `libsignal_core::curve::curve25519` | Charon panics in `curve25519_dalek` code when the protocol profile reaches this module; the core profile translates it |
| `exclude` | `core::str::pattern` | Uses generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `exclude` | `rand::distr::uniform` | Mutually recursive traits, which Aeneas does not translate |
| `exclude` | `zerocopy` | Raw pointer operations and generic associated types, which Aeneas does not support yet ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `exclude` | `log` | Logging; the translated code reaches logging only through the helpers listed below |
| `exclude` | `libsignal_protocol::incremental_mac` | `update` returns `impl Iterator + 'a`; Aeneas reports "Unexpected erased region" |
| `exclude` | `libsignal_protocol::storage` | The `#[async_trait]` store traits and their in-memory impls; Charon cannot translate async traits |
| `exclude` | `libsignal_protocol::session_cipher_legacy` | Reaches the `&mut dyn CryptoRng` methods of `DynParameters` and the async store traits |
| `opaque` | `libsignal_protocol::proto::_::{impl prost::message::Message for _}` | Generated `prost::Message` bodies: prost's encoding and decoding make Aeneas fail; the impls stay as axioms so that callers resolve, and the message structs stay transparent. With `include` lines on the methods of `SessionStructure`, Aeneas fails with "Unimplemented" on the `FnOnce` instance of `<u32 as Default>::default`, then with an internal error (Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca`) |
| `opaque` | `libsignal_protocol::proto::_::_::{impl prost::message::Message for _}` | Generated `prost::Message` bodies: prost's encoding and decoding make Aeneas fail; the impls stay as axioms so that callers resolve, and the message structs stay transparent. With `include` lines on the methods of `SessionStructure`, Aeneas fails with "Unimplemented" on the `FnOnce` instance of `<u32 as Default>::default`, then with an internal error (Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca`) |
| `opaque` | `libsignal_protocol::proto::_::_::_::{impl prost::message::Message for _}` | Generated `prost::Message` bodies: prost's encoding and decoding make Aeneas fail; the impls stay as axioms so that callers resolve, and the message structs stay transparent. With `include` lines on the methods of `SessionStructure`, Aeneas fails with "Unimplemented" on the `FnOnce` instance of `<u32 as Default>::default`, then with an internal error (Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca`) |
| `opaque` | `libsignal_protocol::proto::_::_::_::_::{impl prost::message::Message for _}` | Generated `prost::Message` bodies: prost's encoding and decoding make Aeneas fail; the impls stay as axioms so that callers resolve, and the message structs stay transparent. With `include` lines on the methods of `SessionStructure`, Aeneas fails with "Unimplemented" on the `FnOnce` instance of `<u32 as Default>::default`, then with an internal error (Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca`) |
| `opaque` | `libsignal_protocol::kem::kyber1024::_::generate` | Calls `libcrux_ml_kem::kyber1024::generate_key_pair`, an outside primitive |
| `opaque` | `libsignal_protocol::crypto::aes_256_ctr_encrypt` | Wrapper over the `aes`, `ctr` and `hmac` crates; the primitives are the boundary |
| `opaque` | `libsignal_protocol::crypto::hmac_sha256` | Wrapper over the `hmac` and `sha2` crates; the primitive is the boundary |
| `opaque` | `libsignal_protocol::crypto::hmac_sha256_parts` | Feeds parts to one `Hmac<Sha256>` state; the same associated-type limitation as `hkdf_sha256` ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)) |
| `opaque` | `libsignal_protocol::crypto::hkdf_sha256` | One call into the `hkdf` crate, whose generic-array associated types Charon cannot lift under `--preset=aeneas` ([aeneas#1112](https://github.com/AeneasVerif/aeneas/issues/1112)); see "Own code without a body" |
| `opaque` | `libsignal_protocol::crypto::aes256_ctr_hmacsha256_decrypt` | Wrapper over the `aes`, `ctr` and `hmac` crates; the primitives are the boundary |
| `opaque` | `libsignal_protocol::ratchet::keys::_::derive_keys` | HKDF derivation of chain and message keys; HKDF is an outside primitive |
| `opaque` | `libsignal_protocol::ratchet::keys::_::calculate_base_material` | HKDF derivation of chain and message keys; HKDF is an outside primitive |
| `opaque` | `libsignal_protocol::ratchet::keys::_::from_pb` | Returns `Result<_, &'static str>`; Aeneas reports "no bottoms" on the `&str` error payload |
| `opaque` | `libsignal_protocol::state::session::_::sender_ratchet_key` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::current_pq_state` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::deserialize` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::get_kyber_ciphertext` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::get_receiver_chain` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::get_receiver_chain_key` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::get_receiver_chain_key_bytes` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::get_sender_chain_key` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::get_sender_chain_key_bytes` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::local_identity_key` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::local_identity_key_bytes` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::local_registration_id` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::previous_session_states` | Decodes the archived states and maps them with a closure; builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::remote_identity_key_bytes` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::remote_registration_id` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::sender_ratchet_private_key` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::unacknowledged_pre_key_message_items` | Builds or reads an error with a `&'static str` payload, or uses `format!`/`log!`; Aeneas fails on such bodies ("no bottoms" or an internal error) |
| `opaque` | `libsignal_protocol::state::session::_::archive_current_state` | Uses `log::info!`; Aeneas fails on the expansion |
| `opaque` | `libsignal_protocol::state::session::_::has_usable_sender_chain` | Uses the `contains` of the `bitflags!` type, whose generic iterator code Aeneas does not translate |
| `opaque` | `libsignal_protocol::state::session::log_trimming_receiver_chain` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::state::session::{impl core::convert::From<_> for libsignal_protocol::proto::storage::SessionStructure}::from` | Conversion back to `SessionStructure`, off the handshake path; `From<SessionStructure> for SessionState` is translated |
| `opaque` | `libsignal_protocol::state::session::_::new::{impl core::ops::function::FnOnce<_> for _}` | The closure that `UnacknowledgedPreKeyMessageItems::new` passes to `Option::map` returns a borrowed slice; Aeneas fails on its `call_once` with "Can't end abstraction 16 as it is set as non-endable" (Aeneas `de16f3cf877976e966906dc890f63dcb418884fa`, Charon `373d84044d80f6eb44285c2c349bae1453f5b6ca`) |
| `opaque` | `libsignal_protocol::state::bundle::_::modify` | Generic builder that takes a closure over `PreKeyBundleContent` and converts back with `try_into`; no translated step calls it |
| `opaque` | `libsignal_protocol::double_ratchet::log_duplicate_message` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::double_ratchet::log_future_message_limit` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::double_ratchet::log_jump_ahead` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::double_ratchet::log_corrupt_receiver_chain` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::double_ratchet::skipped_key_from_pb` | Moves a `&'static str` error out of an opaque call; Aeneas fails on the static borrow |
| `opaque` | `libsignal_protocol::triple_ratchet::log_sender_chain_corrupt` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::triple_ratchet::log_receiver_chain_corrupt` | Logging helper (a translation patch moved the `log!` call into it); a transparent `log!` expansion makes Aeneas stop with an internal error, then `Not_found` in `llbc/FunsAnalysis.ml`; the Lean model is `ok ()` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::triple_ratchet::is_bad_key_or_iv` | Matches `DecryptionError`, which has a `&'static str` field; the Lean model transcribes the `matches!` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::triple_ratchet::decrypt_failure_message` | Reads the `&'static str` field of `DecryptionError` (string formatting) |
| `opaque` | `libsignal_protocol::triple_ratchet::is_state_decode` | Matches `spqr::Error`, which has a `&'static str` variant; the Lean model transcribes the `matches!` (see "Lean model choices") |
| `opaque` | `libsignal_protocol::fingerprint::_::deserialize` | Protobuf decoding, `ParsingError(&str)`, `ct_eq` and `Display`; outside the handshake |
| `opaque` | `libsignal_protocol::fingerprint::_::compare` | Protobuf decoding, `ParsingError(&str)`, `ct_eq` and `Display`; outside the handshake |
| `opaque` | `libsignal_protocol::fingerprint::get_encoded_string` | Protobuf decoding, `ParsingError(&str)`, `ct_eq` and `Display`; outside the handshake |
| `opaque` | `libsignal_protocol::fingerprint::_::get_fingerprint` | Charon (`a535e914`) does not finish translating its `&[u8; 2][..]` (`Index<RangeFull>` on a promoted constant); the function is iterated SHA-512 |
| `opaque` | `libsignal_protocol::sender_keys::_::next` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::signing_key_private` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::signing_key_public` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::remove_state` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::remove_states_with_chain_id` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::sender_key_state` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::sender_key_state_mut` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::add_sender_key_state` | Sender-key state: HMAC chain derivation, curve-key decoding with `&str` or `CurveError` errors, or state access with `&str` errors or logging; Aeneas fails on these bodies |
| `opaque` | `libsignal_protocol::sender_keys::_::new` | Charon (`a535e914`) is very slow on its `Index<RangeFull>` trait proofs |
| `opaque` | `libsignal_protocol::protocol::_::verify_signature` | Calls the XEdDSA verifier of libsignal-core, which is opaque |
| `opaque` | `libsignal_protocol::protocol::log_invalid_local_addresses` | Logging helper (`log::warn!`); the Lean model is `ok ()` |
| `opaque` | `libsignal_protocol::protocol::log_address_mismatch` | Logging helper (`log::warn!`); the Lean model is `ok ()` |
| `opaque` | `libsignal_protocol::protocol::_::try_from` | Protobuf parsing with `&str` errors |
| `opaque` | `libsignal_protocol::protocol::extract_decryption_error_message_from_serialized_content` | Protobuf parsing of the decryption-error content; outside the handshake |
| `opaque` | `libsignal_protocol::protocol::_::from` | `From` impls that build protobuf structs with `Default::default` |
| `opaque` | `libsignal_protocol::group_cipher::get_sender_key` | Uses `log!` and builds errors with `format!`-style messages; its callers are the excluded `async fn` API of `group_cipher` |
| `opaque` | `libsignal_protocol::session_management::try_decrypt_from_record` | Decryption attempts over the stored sessions: AES-CBC, HMAC, `&str` errors and `format!` |
| `opaque` | `libsignal_protocol::session_management::try_decrypt_with_state` | Decryption attempts over the stored sessions: AES-CBC, HMAC, `&str` errors and `format!` |
| `opaque` | `libsignal_protocol::session_management::format_decryption_failure_log` | Decryption attempts over the stored sessions: AES-CBC, HMAC, `&str` errors and `format!` |
| `opaque` | `libsignal_protocol::sealed_sender::_::offset_of_shared_bytes` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::offset_within_full_message` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::parse` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::range_for_recipient_key_material` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::received_message_parts_for_recipient` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::signer` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::sealed_sender_v1::_::calculate` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::sealed_sender_v2::apply_agreement_xor` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::validate` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::_::validate_with_trust_roots` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::sealed_sender::sealed_sender_v2::_::derive_e` | Sealed-sender parsing with slices, ranges and borrows, the certificate signer with the static `CERT_MAP`, or the HKDF and XOR key agreement; outside the handshake |
| `opaque` | `libsignal_protocol::storage::inmem::_::load_existing_sessions` | In-memory store helper with a closure and `&str` errors; the async store impls never reach Aeneas |
| `opaque` | `libsignal_protocol::fingerprint::_::display_string` | Formatting of the fingerprint (`to_string` of its display form) |
| `opaque` | `libsignal_protocol::state::kyber_prekey::_::deserialize` | Default method `GenericSignedPreKey::deserialize`: its `map_err` closure captures the instance, and the per-impl copies refer to the instance before it is defined ("Unknown constant"); kept opaque until Aeneas emits a mutual block |
| `opaque` | `libsignal_protocol::state::signed_prekey::GenericSignedPreKey::deserialize` | Default method `GenericSignedPreKey::deserialize`: its `map_err` closure captures the instance, and the per-impl copies refer to the instance before it is defined ("Unknown constant"); kept opaque until Aeneas emits a mutual block |
| `opaque` | `libsignal_core::try_derive_arrays` | Built on `zerocopy`; see the core profile |
| `opaque` | `libsignal_core::address::_::service_id_string` | Uses `format!`, which Aeneas does not translate |
| `opaque` | `libsignal_core::address::_::to_protocol_address` | Calls `service_id_string`, which uses `format!` |
| `opaque` | `libsignal_core::curve::_::public_key` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::generate` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::calculate_agreement` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::calculate_signature` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::calculate_signature_for_multipart_message` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::verify_signature` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::verify_signature_for_multipart_message` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `libsignal_core::curve::_::is_torsion_free` | Item of libsignal-core: the protocol profile keeps it opaque and uses the core profile's translation or external declaration (`Core/FunsExternal.lean`) |
| `opaque` | `signal_crypto::aes_cbc::aes_256_cbc_encrypt` | Calls the `aes` and `cbc` crates; the AES-256-CBC primitive is the boundary |
| `opaque` | `signal_crypto::aes_cbc::aes_256_cbc_decrypt` | Calls the `aes` and `cbc` crates; the AES-256-CBC primitive is the boundary |
| `opaque` | `signal_crypto::aes_ctr::_::new` | Calls the `aes` and `ctr` crates; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_ctr::_::from_key` | Calls the `aes` and `ctr` crates; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_ctr::_::process` | Calls the `aes` and `ctr` crates; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::_::new` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::_::update` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::_::finalize` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::aes_gcm::setup_gcm` | Calls the AES and GHASH backends; the primitive is the boundary |
| `opaque` | `signal_crypto::hash::_::new` | Calls the `sha1`/`sha2`/`hmac` backends; the primitive is the boundary |
| `opaque` | `signal_crypto::hash::_::update` | Calls the `sha1`/`sha2`/`hmac` backends; the primitive is the boundary |
| `opaque` | `signal_crypto::hash::_::finalize` | Calls the `sha1`/`sha2`/`hmac` backends; the primitive is the boundary |
| `opaque` | `libsignal_core::address::_::service_id_string` | A second entry for the same item as above (the profile lists it twice). No non-test function of the protocol crate calls it: `is_same_account` and `serialize_addresses` call `ServiceId::parse_from_service_id_string` |
| `opaque` | `libsignal_core::address::_::to_protocol_address` | A second entry for the same item as above (the profile lists it twice). No non-test function of the protocol crate calls it: `is_same_account` and `serialize_addresses` call `ServiceId::parse_from_service_id_string` |

## Known model defects

### `Vec::insert` at the end of a vector

The pinned Aeneas library models `Vec::insert(i, x)` as failing with `arrayOutOfBounds` when `i = len`; Rust appends in that case, and its index check panics only when `i > len` ([aeneas#1288](https://github.com/AeneasVerif/aeneas/issues/1288), still open after the partial fix in #1302). `insert` first rejects an index greater than `len`. For a valid index it then grows a full vector, and that can still panic with "capacity overflow", or call `handle_alloc_error` when the allocator fails. `RatchetState::store_skipped_key` inserts at index 0, so its Lean model fails on an empty vector, for the first skipped message key of a receiver chain, where Rust succeeds. Proofs about that path need the corrected model. In-order delivery does not call `store_skipped_key`.

`SessionRecord::archive_current_state_inner` inserts at index 0 as well, so without the patch its Lean model fails when the record has a current session and no previous sessions, where Rust succeeds. That case is reached through `promote_state`, which `process_prekey_impl` (called by `process_prekey`) and `process_prekey_bundle` call for each new session, through `promote_old_session` when it promotes the only stored session, and through `archive_current_state`. The translation patch `protocol-state_session-archive_current_state_inner` calls `push` in that case, so its Lean model agrees with Rust.

## Known warnings

### `inout::inout::InOut` — region parameter warning

Aeneas warns: "Found an unknown type declaration with region parameters: as we can not know whether the regions are used in mutable borrows or not the extracted code may be incorrect."

`InOut<'inp, 'out, T>` is from the RustCrypto `inout` crate, used by the `cipher` crate for in-place block cipher operations. It appears in the LLBC because `ctr::Ctr32BE<Aes256>` (wrapped by our `Aes256Ctr32`) implements `cipher::BlockBackend`, whose `proc_block` method signature references `InOut`.

Currently all functions that use `InOut` are opaque, so the warning is harmless — Aeneas never needs to model its borrow semantics. It cannot be excluded from the LLBC without breaking the cipher trait chain.

When we later want transparent functions that use `InOut`, this will need to be resolved upstream in Aeneas (either by supporting region analysis for foreign types, or by allowing manual annotation of region usage).
