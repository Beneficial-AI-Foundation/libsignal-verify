/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs

/-! # Spec theorem for `ratchet::spqr_chain_params`

`spqr_chain_params` builds the chain parameters of the post-quantum ratchet. For a session with
oneself the forward jump is `u32::MAX`; otherwise it is `MAX_FORWARD_JUMPS`, 25000. The number of
out-of-order keys is `MAX_MESSAGE_KEYS`, 2000. Both constants fit in a `u32`, so neither `expect`
panics. The function also calls SPQR's `ChainParams::default` and drops its result; that call
returns its constant.

**Source**: rust/protocol/src/ratchet.rs, lines 28:0-39:1 (`spqr_chain_params`) of the work copy
that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.ratchet

/-
natural language description:

• Converts the two limits from `usize` to `u32` with `expect`, using `u32::MAX` as the forward jump
  for a session with oneself, and returns the two values as the chain parameters.

natural language specs:

• For both values of the flag, the call returns chain parameters.
-/

/-- **Spec theorem for `ratchet.spqr_chain_params`**: the call returns chain parameters for both
values of the flag. -/
theorem spqr_chain_params_ok (self_connection : Bool) :
    ∃ cp, spqr_chain_params self_connection = .ok cp := by
  cases self_connection <;> simp [spqr_chain_params,
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.result.Result.expect,
    consts.MAX_FORWARD_JUMPS, consts.MAX_MESSAGE_KEYS,
    spqr.chain.ChainParams.Insts.CoreDefaultDefault.default, core.num.tryFromUScalar,
    UScalarTy.numBits, U32.max, U32.numBits]

/-- Weakest-precondition specification for `ratchet.spqr_chain_params`: succeeds for both
values of the self-connection flag. -/
@[step]
theorem spqr_chain_params_spec (self_connection : Bool) :
    spqr_chain_params self_connection ⦃ _ => True ⦄ := by
  obtain ⟨cp, hcp⟩ := spqr_chain_params_ok self_connection
  rw [hcp, WP.spec_ok]
  trivial

end libsignal_protocol.ratchet
