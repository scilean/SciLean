module

public import SciLeanReborn.Basic

/-!
# ODE: in-place vector helpers

`axpy` and `copyInto` are the two vector kernels of the Runge–Kutta step on the in-place path:
the stage argument `x + h • ∑ⱼ aᵢⱼ • kⱼ` is accumulated with `axpy` into one scratch buffer, and
a result is moved into a buffer with `copyInto`, with no temporary vector in either.

NumLean has no user-level `axpy` (GAP(N7)): `+` and `•` allocate the scaled temporary. `axpy` is
the same `TensorRingOps.tensorAxpy` call (identity layout) that `Tensor.instAdd` makes, which
writes in place when its destination is unique. `copyInto` is NumLean's `TensorType.copySlice`
with identity layouts (GAP(N8): no `Tensor.copy`), which overwrites the destination.
-/

@[expose] public section

namespace SciLeanReborn.Impl.ODE

open NumLean Tensor

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `y + a • x`, written into `y`: the buffer of `y` is reused when `y` is unique, otherwise it is
copied first. `x` is only read. One `tensorAxpy` call with the identity layout, the same code as
`Tensor.instAdd` (GAP(N7)). -/
def axpy (a : R) (x y : R^[I]) : R^[I] :=
  let map : Layout h(nI * 1) h(nI * 1) := Layout.id h(nI * 1)
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * 1)
  { data := TensorRingOps.tensorAxpy a x.data map y.data map hmap }

/-- The values of `x` written into `dst`: the result is `x` componentwise. The old contents of
`dst` are never read (a `0 • dst` would turn a `NaN` there into `NaN`), and `dst` is reused when
it is unique, so nothing is allocated; `x` is only read. One `copySlice` call with the identity
layout (GAP(N7)/GAP(N8)). -/
def copyInto (x dst : R^[I]) : R^[I] :=
  let map : Layout h(nI * 1) h(nI * 1) := Layout.id h(nI * 1)
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * 1)
  { data := TensorType.copySlice (K := R) x.data map dst.data map hmap }

end SciLeanReborn.Impl.ODE
