/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Batteries.Tactic.OpenPrivate

/-! # Spec theorem for `Box::<[u8]>::clone`

`BoxSlice.Insts.CoreCloneClone.clone` is the Lean model of `<Box<[T], A> as Clone>::clone` in
`Protocol/FunsExternal.lean`. It clones the elements of the slice from the first to the last and
stops at the first element whose clone fails. Aeneas models `Box<[T], A>` as `Slice T` and has no
value for the allocator, so only the clones of the elements appear. For `u8` the clone of an element
is `core.clone.CloneU8.clone`, which returns its argument.

The model is a modelling choice that is trusted, not verified: no Lean proof connects it to the
Rust source or to the Charon/Aeneas translation. `clone_u8` is a property of the model. It states
that the clone of a boxed byte slice succeeds and returns a slice equal to its argument. The proof
goes by induction on the list of bytes, through the recursion `BoxSlice.cloneElems` of the model.
The recursion is private, so the file opens it with `open private`, and `cloneElems_u8` states what
it returns.

**Source**: `library/alloc/src/boxed.rs`, lines 2136:4-2136:27, rustc 1.100.0-nightly
(923c95cdf 2026-09-16), the `rust_channel` of the pinned Aeneas release in
`rust/aeneas-config.yml`.
-/

open Aeneas Aeneas.Std Result

open private BoxSlice.cloneElems from Libsignal.Translated.Protocol.FunsExternal

namespace BoxSlice.Insts.CoreCloneClone

/-
natural language description:

• Clones each element of the boxed slice with the clone of the element type, from the first to the
  last, and returns the clones as a new boxed slice. A failed clone stops the call.

natural language specs:

• The clone of a boxed slice of bytes succeeds and returns the slice it received.
-/

/-- The recursion of the model on a list of bytes succeeds and returns the list. -/
private theorem cloneElems_u8 (l : List U8) :
    BoxSlice.cloneElems core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [BoxSlice.cloneElems, ih]
    simp

/-- **Spec theorem for `Box::<[u8]>::clone`**: the clone of a boxed byte slice succeeds and returns
the slice. -/
theorem clone_u8 (s : Slice U8) :
    BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8 core.clone.CloneGlobal s = ok s := by
  unfold BoxSlice.Insts.CoreCloneClone.clone
  rw [cloneElems_u8]
  simp

/-- Weakest-precondition specification for `Box::<[u8]>::clone`: cloning a boxed byte slice
succeeds and returns the slice unchanged. -/
@[step]
theorem clone_u8_spec (s : Slice U8) :
    BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8 core.clone.CloneGlobal s ⦃ r =>
      r = s ⦄ := by
  rw [clone_u8, WP.spec_ok]

end BoxSlice.Insts.CoreCloneClone
