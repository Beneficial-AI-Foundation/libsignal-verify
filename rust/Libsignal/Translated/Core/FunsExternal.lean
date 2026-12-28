-- [libsignal_core]: external functions.
import Aeneas
import Curve25519Dalek.Funs
import Libsignal.Translated.Core.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.setOption false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
set_option linter.style.whitespace false
open libsignal_core

/-- [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU64Inner}::clone]:
    Source: '/rustc/library/core/src/num/niche_types.rs', lines 17:17-17:22
    Name pattern: [core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone]
    Visibility: public -/
@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
axiom core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
  :
  core.num.niche_types.NonZeroU64Inner → Result
    core.num.niche_types.NonZeroU64Inner

/-- [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU8Inner}::clone]:
    Source: '/rustc/library/core/src/num/niche_types.rs', lines 17:17-17:22
    Name pattern: [core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU8Inner>}::clone]
    Visibility: public -/
@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU8Inner>}::clone"]
axiom core.num.niche_types.NonZeroU8Inner.Insts.CoreCloneClone.clone
  :
  core.num.niche_types.NonZeroU8Inner → Result
    core.num.niche_types.NonZeroU8Inner

/-- [core::num::nonzero::{core::num::nonzero::NonZero<T, Clause0_NonZeroInner>}::new]:
    Source: '/rustc/library/core/src/num/nonzero.rs', lines 404:4-404:42
    Name pattern: [core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new]
    Visibility: public -/
@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
axiom core.num.nonzero.NonZero.new
  {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
  core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) :
  T → Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner))

/-- [core::num::nonzero::{core::num::nonzero::NonZero<T, Clause0_NonZeroInner>}::get]:
    Source: '/rustc/library/core/src/num/nonzero.rs', lines 483:4-483:31
    Name pattern: [core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get]
    Visibility: public -/
@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
axiom core.num.nonzero.NonZero.get
  {T : Type} {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
  core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) :
  core.num.nonzero.NonZero T Clause0_NonZeroInner → Result T

-- core::option::Option::map is shared; imported from Libsignal.Translated.Shared.Core.

-- core::option Try::branch + FromResidual::from_residual are shared (Libsignal.Translated.Shared.Core).

/-- [core::result::{core::result::Result<T, E>}::ok]:
    Source: '/rustc/library/core/src/result.rs', lines 708:4-711:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::ok]
    Visibility: public

    In Rust, `ok` returns `Some(x)` on `Ok(x)` and `None` on `Err(_)`, and drops the error
    (`library/core/src/result.rs`, lines 709-718, rustc 1.100.0-nightly (923c95cdf 2026-09-16)).
    The body comes from SPQR-verify (`SrcTranslated/FunsExternal.lean`, lines 1060-1064,
    commit `77e3634640e9b56069817973232dc0b50233fd90`). `Protocols/ATTRIBUTION.md` records the
    source.

    Scope of the model: `ok` takes `self` by value, and the bound `E: [const] Destruct` (line 712)
    means that the `Err` branch runs the destructor of the error. The Lean body has no step for
    that destructor and returns `none` for every `E`. A destructor is arbitrary code: it can have
    side effects or fail to terminate, and the documentation of `Drop::drop` allows it to panic
    (`library/core/src/ops/drop.rs`, lines 223-231). So the body describes the Rust call only when
    dropping the error terminates and has no observable effect. That holds for `uuid::Error`, the
    error of `Uuid::try_parse(input).ok()` in `ServiceId::parse_from_service_id_string`
    (`rust/core/src/address.rs`, line 270), which is the only call of `ok` that the account check
    reaches. In `uuid` 1.23.4 (`src/error.rs`, lines 5-38), `uuid::Error` is a struct around an
    enum whose variants hold only `char`, `usize` and, with the `std` feature, a `&'static str`.
    Because `uuid` defines no `Drop` implementation, dropping `uuid::Error` runs no code. Any
    other use of `ok` must establish the same property for its own error type. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T E : Type} (r : core.result.Result T E) :
    Result (Option T) :=
  match r with
  | core.result.Result.Ok v => _root_.Aeneas.Std.Result.ok (some v)
  | core.result.Result.Err _ => _root_.Aeneas.Std.Result.ok none

-- core::result Try::branch + FromResidual::from_residual are shared (Libsignal.Translated.Shared.Core).

/-- [core::slice::{[T]}::split_first]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 200:4-200:57
    Name pattern: [core::slice::{[@T]}::split_first]
    Visibility: public -/
-- The core library function: the first element and the rest of the slice,
-- or `None` when the slice is empty.
@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first
  {T : Type _} (s : Slice T) : Result (Option (T × (Slice T))) :=
  match s.val with
  | [] => ok none
  | x :: _ =>
    ok (some (x, Slice.from (s.val.drop 1)
      (by have := s.property; simp only [List.length_drop]; omega)))

/-- [core::slice::{[T]}::split_first_chunk]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 389:4-389:84
    Name pattern: [core::slice::{[@T]}::split_first_chunk]
    Visibility: public -/
-- The core library function: the first `N` elements and the rest of the
-- slice, or `None` when the slice is shorter.
@[rust_fun "core::slice::{[@T]}::split_first_chunk"]
def core.slice.Slice.split_first_chunk
  {T : Type _} (N : Std.Usize) (s : Slice T) :
  Result (Option ((Array T N) × (Slice T))) :=
  if h : N.val ≤ s.length then
    ok (some
      (Array.from (s.val.take N.val)
        (by simp only [List.length_take, Slice.length] at *; omega),
       Slice.from (s.val.drop N.val)
        (by have := s.property; simp only [List.length_drop]; omega)))
  else ok none

/-- [core::str::{str}::len]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 155:4-155:36
    Name pattern: [core::str::{str}::len]
    Visibility: public

    In Rust, `len` is `self.as_bytes().len()`, the number of bytes (`library/core/src/str/mod.rs`,
    lines 155-157, rustc 1.100.0-nightly (923c95cdf 2026-09-16)). In Aeneas, `Str` is `Slice U8`,
    which holds at most `Usize.max` bytes, so the call always returns. -/
@[rust_fun "core::str::{str}::len"]
def core.str.Str.len (s : Str) : Result Std.Usize :=
  ok (Slice.len s)

/-- [core::str::{str}::as_bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 514:4-514:41
    Name pattern: [core::str::{str}::as_bytes]
    Visibility: public

    In Rust, `as_bytes` reinterprets the `&str` as the `&[u8]` of its bytes with
    `mem::transmute` (`library/core/src/str/mod.rs`, lines 514-517, rustc 1.100.0-nightly
    (923c95cdf 2026-09-16)). In Aeneas, `Str` is `Slice U8`, so the call returns its argument. -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) :=
  ok s

/-- The character-boundary test `str::is_char_boundary` (`library/core/src/str/mod.rs`, lines
375-398, rustc 1.100.0-nightly (923c95cdf 2026-09-16)). Index `0` is a boundary, and an index at
or past the end is a boundary exactly when it equals the length. Any other index is a boundary
when its byte `b` is not a UTF-8 continuation byte, tested as `(b as i8) >= -0x40`
(`u8::is_utf8_char_boundary`, `library/core/src/num/mod.rs`, lines 1229-1232). `BitVec.toInt`
reads the bits of `b` as the `i8` of that cast. Because the Rust function returns a `bool` and
cannot fail, this definition is a plain function. -/
def core.str.Str.isCharBoundary (s : Str) (index : Std.Usize) : Bool :=
  if index.val = 0 then true
  else if h : s.length ≤ index.val then index.val = s.length
  else (s.val[index.val]'(by simp only [Slice.length] at h; omega)).bv.toInt ≥ -0x40

/-- [core::str::{str}::split_at]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 860:4-860:60
    Name pattern: [core::str::{str}::split_at]
    Visibility: public

    In Rust, `split_at(mid)` calls `split_at_checked(mid)`. That helper returns the first `mid`
    bytes and the rest when `is_char_boundary(mid)` holds, and panics through `slice_error_fail`
    otherwise (`library/core/src/str/mod.rs`, lines 860-865, 941-949 and 999-1009, rustc
    1.100.0-nightly (923c95cdf 2026-09-16)). `is_char_boundary(mid)` fails when `mid` is past the
    end or when the byte at `mid` continues a UTF-8 character. `core.str.Str.isCharBoundary`
    transcribes this test, and the model panics in the same cases. -/
@[rust_fun "core::str::{str}::split_at"]
def core.str.Str.split_at (s : Str) (mid : Std.Usize) : Result (Str × Str) :=
  if core.str.Str.isCharBoundary s mid then
    ok (Slice.from (s.val.take mid.val)
          (by have := s.property; simp only [List.length_take]; omega),
        Slice.from (s.val.drop mid.val)
          (by have := s.property; simp only [List.length_drop]; omega))
  else fail .panic

/-- [alloc::string::{impl core::clone::Clone for alloc::string::String}::clone]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2425:4-2425:27
    Name pattern: [alloc::string::{core::clone::Clone<alloc::string::String>}::clone]
    Visibility: public -/
-- The clone holds the same characters as the original.
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String :=
  ok s

/-- [alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2835:4-2835:27
    Name pattern: [alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref]
    Visibility: public

    In Rust, `deref` is `self.as_str()`, which views the bytes of the string's vector as a `&str`
    with `str::from_utf8_unchecked` (`library/alloc/src/string.rs`, lines 2892-2898 and 1073-1077,
    rustc 1.100.0-nightly (923c95cdf 2026-09-16)). The model returns the slice of the UTF-8 bytes of
    the Lean string, built as `toStr` builds the slice of a string literal. A Rust `String` holds at
    most `isize::MAX` bytes, so its bytes always fit in a slice. A Lean `String` has no such bound.
    When a Lean `String` has more than `Usize.max` bytes, no slice holds them and the model panics.
    No Rust `String` reaches the panic branch. -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  if h : s.utf8ByteSize ≤ Usize.max then
    ok (Slice.from (s.toByteArray.toList.map (fun x => ⟨x.toNat, by
          cases x; simp only [UInt8.toNat_ofBitVec, UScalarTy.U8_numBits_eq, Nat.reducePow]; omega⟩))
      (by
        simp only [List.length_map]
        rw [ByteArray.length_toList]
        exact h))
  else fail .panic

-- alloc::vec::Vec::into_boxed_slice is shared; imported from Libsignal.Translated.Shared.Alloc.

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/scalar.rs', lines 248:4-248:64
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide"]
abbrev curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide
  : Array Std.U8 64#usize → Result curve25519_dalek.scalar.Scalar :=
  Curve25519Dalek.scalar.Scalar.from_bytes_mod_order_wide.«64bit-tables»

/-- [curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::compress]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 615:4-615:48
    Name pattern: [curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::compress]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::compress"]
abbrev curve25519_dalek.edwards.EdwardsPoint.compress
  :
  curve25519_dalek.edwards.EdwardsPoint → Result
    curve25519_dalek.edwards.CompressedEdwardsY :=
  Curve25519Dalek.edwards.«EdwardsPoint64bit-tables».compress

/-- [curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::vartime_double_scalar_mul_basepoint]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 1080:4-1084:21
    Name pattern: [curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::vartime_double_scalar_mul_basepoint]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::vartime_double_scalar_mul_basepoint"]
abbrev curve25519_dalek.edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint
  :
  curve25519_dalek.scalar.Scalar → curve25519_dalek.edwards.EdwardsPoint →
    curve25519_dalek.scalar.Scalar → Result
    curve25519_dalek.edwards.EdwardsPoint :=
  Curve25519Dalek.edwards.«EdwardsPoint64bit-tables».vartime_double_scalar_mul_basepoint

/-- [curve25519_dalek::edwards::{curve25519_dalek::edwards::CompressedEdwardsY}::as_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 198:4-198:45
    Name pattern: [curve25519_dalek::edwards::{curve25519_dalek::edwards::CompressedEdwardsY}::as_bytes]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::edwards::{curve25519_dalek::edwards::CompressedEdwardsY}::as_bytes"]
abbrev curve25519_dalek.edwards.CompressedEdwardsY.as_bytes
  :
  curve25519_dalek.edwards.CompressedEdwardsY → Result (Array Std.U8
    32#usize) :=
  Curve25519Dalek.edwards.CompressedEdwardsY.as_bytes

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/scalar.rs', lines 698:4-698:45
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
abbrev curve25519_dalek.scalar.Scalar.as_bytes
  : curve25519_dalek.scalar.Scalar → Result (Array Std.U8 32#usize) :=
  Curve25519Dalek.scalar.Scalar.as_bytes

/-- [curve25519_dalek::backend::serial::u64::constants::ED25519_BASEPOINT_TABLE]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/backend/serial/u64/constants.rs', lines 343:0-343:58
    Name pattern: [curve25519_dalek::backend::serial::u64::constants::ED25519_BASEPOINT_TABLE]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_const
  "curve25519_dalek::backend::serial::u64::constants::ED25519_BASEPOINT_TABLE"]
noncomputable abbrev curve25519_dalek.backend.serial.u64.constants.ED25519_BASEPOINT_TABLE
  : Result curve25519_dalek.edwards.EdwardsBasepointTable :=
  Curve25519Dalek.backend.serial.u64.constants.ED25519_BASEPOINT_TABLE

/-- [curve25519_dalek::scalar::{impl core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar> for curve25519_dalek::scalar::Scalar}::mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/macros.rs', lines 107:12-107:43; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/scalar.rs', lines 324:0-324:65
    Name pattern: [curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
noncomputable abbrev curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul
  :
  curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result
    curve25519_dalek.scalar.Scalar :=
  -- `Scalar * Scalar` is `&self * &rhs`; upstream's dispatching wrapper chooses the configuration
  -- with the axiom `get_target`, so the binding names the `«64bit-tables»` implementation.
  Curve25519Dalek.scalar.MulShared0ScalarSharedAScalarScalar.mul.«64bit-tables»

/-- [curve25519_dalek::scalar::{impl core::ops::arith::Add<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar> for curve25519_dalek::scalar::Scalar}::add]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/macros.rs', lines 33:12-33:43; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/scalar.rs', lines 344:0-344:65
    Name pattern: [curve25519_dalek::scalar::{core::ops::arith::Add<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Add<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
noncomputable abbrev curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add
  :
  curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result
    curve25519_dalek.scalar.Scalar :=
  -- `Scalar + Scalar` is `&self + &rhs`; as for `mul`, the `«64bit-tables»` implementation.
  Curve25519Dalek.scalar.AddShared0ScalarSharedAScalarScalar.add.«64bit-tables»

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/scalar.rs', lines 235:4-235:58
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order]
    Visibility: public -/
-- Upstream `curve25519-dalek`'s translated body of `from_bytes_mod_order`, with the
-- `«64bit-tables»` `reduce` in place of upstream's dispatch on the axiom `get_target`.
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order"]
noncomputable abbrev curve25519_dalek.scalar.Scalar.from_bytes_mod_order
  : Array Std.U8 32#usize → Result curve25519_dalek.scalar.Scalar :=
  fun bytes => do
  let s ← Curve25519Dalek.scalar.Scalar.reduce.«64bit-tables» { bytes }
  let i ← Curve25519Dalek.scalar.Scalar.Insts.CoreOpsIndexIndexUsizeU8.index s 31#usize
  let right_val ← i >>> 7#i32
  massert (0#u8 = right_val)
  ok s

/-- [curve25519_dalek::edwards::{impl core::ops::arith::Mul<&'a curve25519_dalek::edwards::EdwardsBasepointTable, curve25519_dalek::edwards::EdwardsPoint> for &'b curve25519_dalek::scalar::Scalar}::mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 1228:12-1228:62; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 1248:8-1254:9
    Name pattern: [curve25519_dalek::edwards::{core::ops::arith::Mul<&'b curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::edwards::EdwardsBasepointTable, curve25519_dalek::edwards::EdwardsPoint>}::mul]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::edwards::{core::ops::arith::Mul<&'b curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::edwards::EdwardsBasepointTable, curve25519_dalek::edwards::EdwardsPoint>}::mul"]
noncomputable abbrev
  SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul
  :
  curve25519_dalek.scalar.Scalar →
    curve25519_dalek.edwards.EdwardsBasepointTable → Result
    curve25519_dalek.edwards.EdwardsPoint :=
  Curve25519Dalek.SharedBScalar.Insts.«CoreOpsArithMulSharedAEdwardsBasepointTable64bit-tablesEdwardsPoint64bit-tables».mul

/-- [curve25519_dalek::edwards::{impl core::ops::arith::Neg<curve25519_dalek::edwards::EdwardsPoint> for curve25519_dalek::edwards::EdwardsPoint}::neg]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 869:4-869:32
    Name pattern: [curve25519_dalek::edwards::{core::ops::arith::Neg<curve25519_dalek::edwards::EdwardsPoint, curve25519_dalek::edwards::EdwardsPoint>}::neg]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::edwards::{core::ops::arith::Neg<curve25519_dalek::edwards::EdwardsPoint, curve25519_dalek::edwards::EdwardsPoint>}::neg"]
noncomputable abbrev
  curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg
  :
  curve25519_dalek.edwards.EdwardsPoint → Result
    curve25519_dalek.edwards.EdwardsPoint :=
  Curve25519Dalek.edwards.EdwardsPoint.«64bit-tables».Insts.«CoreOpsArithNegEdwardsPoint64bit-tables».neg

/-- [libsignal_core::curve::curve25519::sha512_parts]:
    Source: 'rust/core/src/curve/curve25519.rs', lines 166:0-172:1 -/
-- SHA-512 of byte slices; the helper that `core-curve_curve25519-sha512_parts` adds. Its body is
-- one call into `sha2`, which stays external.
axiom curve.curve25519.sha512_parts
  :
  Slice (Slice Std.U8) → Slice (Slice Std.U8) → Slice (Slice Std.U8) →
    Result (Array Std.U8 64#usize)

/-- [curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::is_torsion_free]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/edwards.rs', lines 1435:4-1435:41
    Name pattern: [curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::is_torsion_free]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::edwards::{curve25519_dalek::edwards::EdwardsPoint}::is_torsion_free"]
abbrev curve25519_dalek.edwards.EdwardsPoint.is_torsion_free
  : curve25519_dalek.edwards.EdwardsPoint → Result Bool :=
  Curve25519Dalek.edwards.«EdwardsPoint64bit-tables».is_torsion_free

/-- [curve25519_dalek::montgomery::{curve25519_dalek::montgomery::MontgomeryPoint}::to_edwards]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/montgomery.rs', lines 239:4-239:62
    Name pattern: [curve25519_dalek::montgomery::{curve25519_dalek::montgomery::MontgomeryPoint}::to_edwards]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek` (`«64bit-tables»` serial configuration).
@[rust_fun
  "curve25519_dalek::montgomery::{curve25519_dalek::montgomery::MontgomeryPoint}::to_edwards"]
abbrev curve25519_dalek.montgomery.MontgomeryPoint.to_edwards
  :
  curve25519_dalek.montgomery.MontgomeryPoint → Std.U8 → Result (Option
    curve25519_dalek.edwards.EdwardsPoint) :=
  Curve25519Dalek.montgomery.MontgomeryPoint.to_edwards.«64bit-tables»

/-- [curve25519_dalek::scalar::clamp_integer]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-5.0.0/src/scalar.rs', lines 1407:0-1407:59
    Name pattern: [curve25519_dalek::scalar::clamp_integer]
    Visibility: public -/
-- Bound to upstream `curve25519-dalek`.
@[rust_fun "curve25519_dalek::scalar::clamp_integer"]
abbrev curve25519_dalek.scalar.clamp_integer
  : Array Std.U8 32#usize → Result (Array Std.U8 32#usize) :=
  Curve25519Dalek.scalar.clamp_integer

/-- [derive_more::convert::try_from::{derive_more::convert::try_from::TryFromReprError<T>}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/derive_more-2.1.1/src/convert.rs', lines 29:8-29:42
    Name pattern: [derive_more::convert::try_from::{derive_more::convert::try_from::TryFromReprError<@T>}::new]
    Visibility: public -/
@[rust_fun
  "derive_more::convert::try_from::{derive_more::convert::try_from::TryFromReprError<@T>}::new"]
def libsignal_core.derive_more.convert.try_from.TryFromReprError.new
  {T : Type} (input : T) :
  Result (libsignal_core.derive_more.convert.try_from.TryFromReprError T) :=
  ok { input }

-- (dropped axiom Bool.Insts.CoreConvertFromChoice.from; provided by an imported sibling lib)

-- (dropped axiom Slice.Insts.SubtleConstantTimeEq.ct_eq; provided by an imported sibling lib)

-- (dropped axiom U8.Insts.SubtleConstantTimeEq.ct_eq; provided by an imported sibling lib)

/-- [subtle::{impl subtle::ConstantTimeEq for i32}::ct_eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/subtle-2.6.1/src/lib.rs', lines 362:12-362:51; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/subtle-2.6.1/src/lib.rs', lines 372:0-372:37
    Name pattern: [subtle::{subtle::ConstantTimeEq<i32>}::ct_eq]
    Visibility: public -/
-- Returns the value of the branch-free comparison in `subtle` 2.6.1 (`src/lib.rs`, macro
-- `generate_integer_equal!` at lines 344-366, instantiated for `i32` at line 372). The `i32`
-- implementation casts both sides to `u32`, which is a bijection, and the `u32` implementation
-- returns 1 when they are equal and 0 otherwise. Timing is not modelled.
@[rust_fun "subtle::{subtle::ConstantTimeEq<i32>}::ct_eq"]
def I32.Insts.SubtleConstantTimeEq.ct_eq (a b : Std.I32) : Result subtle.Choice :=
  ok (if a = b then 1#u8 else 0#u8)

/-- [uuid::builder::{uuid::Uuid}::from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uuid-1.19.0/src/builder.rs', lines 287:4-287:54
    Name pattern: [uuid::builder::{uuid::Uuid}::from_slice]
    Visibility: public -/
@[rust_fun "uuid::builder::{uuid::Uuid}::from_slice"]
axiom uuid.builder.Uuid.from_slice
  : Slice Std.U8 → Result (core.result.Result uuid.Uuid uuid.error.Error)

/-- [uuid::builder::{uuid::Uuid}::from_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uuid-1.19.0/src/builder.rs', lines 364:4-364:49
    Name pattern: [uuid::builder::{uuid::Uuid}::from_bytes]
    Visibility: public -/
@[rust_fun "uuid::builder::{uuid::Uuid}::from_bytes"]
axiom uuid.builder.Uuid.from_bytes : Array Std.U8 16#usize → Result uuid.Uuid

/-- [uuid::fmt::{uuid::fmt::Hyphenated}::LENGTH]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uuid-1.23.4/src/fmt.rs', lines 292:4-292:27
    Name pattern: [uuid::fmt::{uuid::fmt::Hyphenated}::LENGTH]
    Visibility: public -/
-- uuid 1.23.4 declares `pub const LENGTH: usize = 36;`, the length of a hyphenated UUID string.
@[rust_const "uuid::fmt::{uuid::fmt::Hyphenated}::LENGTH"]
def uuid.fmt.Hyphenated.LENGTH : Result Std.Usize :=
  ok 36#usize

/-- [uuid::{impl core::cmp::PartialEq<uuid::Uuid> for uuid::Uuid}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uuid-1.23.4/src/lib.rs', lines 446:31-446:40
    Name pattern: [uuid::{core::cmp::PartialEq<uuid::Uuid, uuid::Uuid>}::eq]
    Visibility: public -/
-- `Uuid` is `struct Uuid([u8; 16])` with a derived `PartialEq`, which compares the 16 bytes.
@[rust_fun "uuid::{core::cmp::PartialEq<uuid::Uuid, uuid::Uuid>}::eq"]
def uuid.Uuid.Insts.CoreCmpPartialEqUuid.eq (self other : uuid.Uuid) : Result Bool :=
  ok (decide (self.bytes = other.bytes))

/-- [uuid::parser::{uuid::Uuid}::try_parse]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/uuid-1.23.4/src/parser.rs', lines 110:4-110:62
    Name pattern: [uuid::parser::{uuid::Uuid}::try_parse]
    Visibility: public -/
@[rust_fun "uuid::parser::{uuid::Uuid}::try_parse"]
axiom uuid.parser.Uuid.try_parse
  : Str → Result (core.result.Result uuid.Uuid uuid.error.Error)

/-- [x25519_dalek::x25519::{impl core::convert::From<[u8; 32usize]> for x25519_dalek::x25519::StaticSecret}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 249:4-249:44
    Name pattern: [x25519_dalek::x25519::{core::convert::From<x25519_dalek::x25519::StaticSecret, [u8; 32]>}::from]
    Visibility: public -/
@[rust_fun
  "x25519_dalek::x25519::{core::convert::From<x25519_dalek::x25519::StaticSecret, [u8; 32]>}::from"]
axiom x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from
  : Array Std.U8 32#usize → Result x25519_dalek.x25519.StaticSecret

/-- [x25519_dalek::x25519::{x25519_dalek::x25519::StaticSecret}::to_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 235:4-235:38
    Name pattern: [x25519_dalek::x25519::{x25519_dalek::x25519::StaticSecret}::to_bytes]
    Visibility: public -/
@[rust_fun
  "x25519_dalek::x25519::{x25519_dalek::x25519::StaticSecret}::to_bytes"]
axiom x25519_dalek.x25519.StaticSecret.to_bytes
  : x25519_dalek.x25519.StaticSecret → Result (Array Std.U8 32#usize)

/-- [x25519_dalek::x25519::{impl core::convert::From<&'a x25519_dalek::x25519::StaticSecret> for x25519_dalek::x25519::PublicKey}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 257:4-257:50
    Name pattern: [x25519_dalek::x25519::{core::convert::From<x25519_dalek::x25519::PublicKey, &'a x25519_dalek::x25519::StaticSecret>}::from]
    Visibility: public -/
@[rust_fun
  "x25519_dalek::x25519::{core::convert::From<x25519_dalek::x25519::PublicKey, &'a x25519_dalek::x25519::StaticSecret>}::from"]
axiom
  x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from
  : x25519_dalek.x25519.StaticSecret → Result x25519_dalek.x25519.PublicKey

/-- [x25519_dalek::x25519::{x25519_dalek::x25519::PublicKey}::as_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 50:4-50:39
    Name pattern: [x25519_dalek::x25519::{x25519_dalek::x25519::PublicKey}::as_bytes]
    Visibility: public -/
@[rust_fun "x25519_dalek::x25519::{x25519_dalek::x25519::PublicKey}::as_bytes"]
axiom x25519_dalek.x25519.PublicKey.as_bytes
  : x25519_dalek.x25519.PublicKey → Result (Array Std.U8 32#usize)

/-- [x25519_dalek::x25519::{impl core::convert::From<[u8; 32usize]> for x25519_dalek::x25519::PublicKey}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 36:4-36:41
    Name pattern: [x25519_dalek::x25519::{core::convert::From<x25519_dalek::x25519::PublicKey, [u8; 32]>}::from]
    Visibility: public -/
@[rust_fun
  "x25519_dalek::x25519::{core::convert::From<x25519_dalek::x25519::PublicKey, [u8; 32]>}::from"]
axiom x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from
  : Array Std.U8 32#usize → Result x25519_dalek.x25519.PublicKey

/-- [x25519_dalek::x25519::{x25519_dalek::x25519::StaticSecret}::diffie_hellman]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 212:4-212:74
    Name pattern: [x25519_dalek::x25519::{x25519_dalek::x25519::StaticSecret}::diffie_hellman]
    Visibility: public -/
@[rust_fun
  "x25519_dalek::x25519::{x25519_dalek::x25519::StaticSecret}::diffie_hellman"]
axiom x25519_dalek.x25519.StaticSecret.diffie_hellman
  :
  x25519_dalek.x25519.StaticSecret → x25519_dalek.x25519.PublicKey → Result
    x25519_dalek.x25519.SharedSecret

/-- [x25519_dalek::x25519::{x25519_dalek::x25519::SharedSecret}::as_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/x25519-dalek-3.0.0/src/x25519.rs', lines 297:4-297:39
    Name pattern: [x25519_dalek::x25519::{x25519_dalek::x25519::SharedSecret}::as_bytes]
    Visibility: public -/
@[rust_fun
  "x25519_dalek::x25519::{x25519_dalek::x25519::SharedSecret}::as_bytes"]
axiom x25519_dalek.x25519.SharedSecret.as_bytes
  : x25519_dalek.x25519.SharedSecret → Result (Array Std.U8 32#usize)

/-- [libsignal_core::curve::log_public_key_trailing_bytes]:
    Source: 'rust/core/src/curve.rs', lines 567:0-569:1 -/
-- The model leaves out the log record and the logger's effects,
-- and assumes that the logger returns.
def curve.log_public_key_trailing_bytes (_trailing : Std.Usize) : Result Unit :=
  ok ()

-- (dropped axioms curve.PublicKey.verify_signature_for_multipart_message,
-- curve.PrivateKey.calculate_signature, curve.PrivateKey.calculate_signature_for_multipart_message
-- and curve.KeyPair.calculate_signature: translated with their bodies in Funs.lean)
