-- [libsignal_protocol]: external types.
import Aeneas
import Libsignal.Translated.Shared
import Libsignal.Translated.Core.CurveProvider
import Libsignal.Translated.Crypto.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/-- [core::time::Duration]
    Source: '/rustc/library/core/src/time.rs', lines 81:0-81:19
    Name pattern: [core::time::Duration]
    Visibility: public -/
@[rust_type "core::time::Duration"]
axiom core.time.Duration : Type

/-- [std::time::SystemTime]
    Source: '/rustc/library/std/src/time.rs', lines 248:0-248:21
    Name pattern: [std::time::SystemTime]
    Visibility: public -/
@[rust_type "std::time::SystemTime"]
axiom std.time.SystemTime : Type

/-- [std::time::SystemTimeError]
    Source: '/rustc/library/std/src/time.rs', lines 270:0-270:26
    Name pattern: [std::time::SystemTimeError]
    Visibility: public -/
@[rust_type "std::time::SystemTimeError"]
axiom std.time.SystemTimeError : Type

/-- [alloc::collections::vec_deque::iter::Iter]
    Source: '/rustc/library/alloc/src/collections/vec_deque/iter.rs', lines 13:0-13:26
    Name pattern: [alloc::collections::vec_deque::iter::Iter]
    Visibility: public -/
@[rust_type "alloc::collections::vec_deque::iter::Iter"]
axiom alloc.collections.vec_deque.iter.Iter (T : Type) : Type

/-- [alloc::collections::vec_deque::VecDeque]
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 104:0-107:1
    Name pattern: [alloc::collections::vec_deque::VecDeque]
    Visibility: public -/
@[rust_type "alloc::collections::vec_deque::VecDeque"]
axiom alloc.collections.vec_deque.VecDeque (T : Type) (A : Type) : Type

/-- [bytes::buf::uninit_slice::UninitSlice]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/bytes-1.12.0/src/buf/uninit_slice.rs', lines 22:0-22:22
    Name pattern: [bytes::buf::uninit_slice::UninitSlice]
    Visibility: public -/
@[rust_type "bytes::buf::uninit_slice::UninitSlice"]
axiom bytes.buf.uninit_slice.UninitSlice : Type

/-- [libcrux_ml_kem::types::MlKemPublicKey]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcrux-ml-kem-0.0.10/src/types.rs', lines 5:8-7:9; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcrux-ml-kem-0.0.10/src/types.rs', lines 140:0-140:60
    Name pattern: [libcrux_ml_kem::types::MlKemPublicKey]
    Visibility: public -/
@[rust_type "libcrux_ml_kem::types::MlKemPublicKey"]
axiom libcrux_ml_kem.types.MlKemPublicKey (SIZE : Std.Usize) : Type

/-- [libcrux_ml_kem::types::MlKemCiphertext]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcrux-ml-kem-0.0.10/src/types.rs', lines 5:8-7:9; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcrux-ml-kem-0.0.10/src/types.rs', lines 138:0-138:61
    Name pattern: [libcrux_ml_kem::types::MlKemCiphertext]
    Visibility: public -/
@[rust_type "libcrux_ml_kem::types::MlKemCiphertext"]
axiom libcrux_ml_kem.types.MlKemCiphertext (SIZE : Std.Usize) : Type

/-- [libcrux_ml_kem::types::MlKemPrivateKey]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcrux-ml-kem-0.0.10/src/types.rs', lines 5:8-7:9; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcrux-ml-kem-0.0.10/src/types.rs', lines 139:0-139:62
    Name pattern: [libcrux_ml_kem::types::MlKemPrivateKey]
    Visibility: public -/
@[rust_type "libcrux_ml_kem::types::MlKemPrivateKey"]
axiom libcrux_ml_kem.types.MlKemPrivateKey (SIZE : Std.Usize) : Type

-- (dropped axiom libsignal_core.address.SpecificServiceId; provided by an imported sibling lib)

-- (dropped axiom libsignal_core.address.DeviceId; provided by an imported sibling lib)

-- (dropped axiom libsignal_core.address.ProtocolAddress; provided by an imported sibling lib)

-- (dropped axiom libsignal_core.curve.PublicKey; provided by an imported sibling lib)

-- (dropped axiom libsignal_core.curve.PrivateKey; provided by an imported sibling lib)

/-- [prost::encoding::DecodeContext]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/prost-0.14.4/src/encoding.rs', lines 37:0-37:24
    Name pattern: [prost::encoding::DecodeContext]
    Visibility: public -/
@[rust_type "prost::encoding::DecodeContext"]
axiom prost.encoding.DecodeContext : Type

/-- [prost::error::DecodeError]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/prost-0.14.4/src/error.rs', lines 19:0-19:22
    Name pattern: [prost::error::DecodeError]
    Visibility: public -/
@[rust_type "prost::error::DecodeError"]
axiom prost.error.DecodeError : Type

/-- [prost::error::EncodeError]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/prost-0.14.4/src/error.rs', lines 185:0-185:22
    Name pattern: [prost::error::EncodeError]
    Visibility: public -/
@[rust_type "prost::error::EncodeError"]
axiom prost.error.EncodeError : Type

/-- [rand_core#1::os::OsError]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.9.5/src/os.rs', lines 51:0-51:18
    Name pattern: [rand_core#1::os::OsError]
    Visibility: public -/
@[rust_type "rand_core#1::os::OsError"]
axiom rand_core_1.os.OsError : Type

-- subtle.Choice is provided by Libsignal.Translated.Crypto.TypesExternal.

/-- [libsignal_protocol::state::session::{libsignal_protocol::state::session::SessionRecord}::previous_session_states::{closure}]
    Source: 'rust/protocol/src/state/session.rs', lines 818:42-822:9 -/
axiom state.session.SessionRecord.previous_session_states.closure : Type
