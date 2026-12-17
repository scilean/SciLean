/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.ODE.Internal.Impl.Error
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the error norm

How the adaptive solvers measure the error of a step. The solvers accept a step when this measure
is at most `1`, and use it to choose the initial step. Pass one with the trailing argument
`errNorm` of `SciLean.ODE.solve`.

* `ErrorNorm.wrms`: component by component, the default for states with flat storage (`R^[I]`,
  products, `R^[I, J]`).
* `ErrorNorm.normwise`: uses the norm of the whole state. Pass it for a state without flat
  storage, such as `Complex64^[I]`, which has no default and otherwise gives a compile error.
* Your own: build an `ErrorNorm` with your `eval`.

`SciLean.ODE.errorNorm` evaluates a norm with the tolerances of a `SciLean.ODE.Config`.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean

/-- A way to measure the local error of a step, relative to the tolerances. A step is accepted
when the result is at most `1`. The tolerances are arguments, so that explicit and implicit
solvers can share a norm.

The result must be positive for a large error: a norm that is always `0` accepts every step,
whatever its error. -/
structure ErrorNorm (R X : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- `eval rtol atol x xNew e` is the size of the error `e` of the step from `x` to `xNew`,
  under the relative and absolute tolerances `rtol` and `atol`. -/
  eval : (rtol atol : R) → X → X → X → R

/-- The error norm used when you pass no `errNorm`, found by instance search. It exists only for
a state with flat storage, where it is `ErrorNorm.wrms`. Any other state must pass its norm
explicitly. -/
class ErrorNorm.Default (R X : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The default norm. -/
  norm : ErrorNorm R X

section Flat

variable {R Rs : Type} [RealModelOps R Rs] {X : Type} {n : ℕ} [HasFlatRepr X Rs n]

/-- The component-wise weighted root mean square norm, the default for states with flat storage:
$√((1/n) ∑_i (e_i / (atol + rtol · max(|x_i|, |xNew_i|)))^2)$ over the `n` flat components, and `0`
for `n = 0`. Because it averages, the same tolerances mean the same thing whatever the dimension.
It is the norm of SciPy's `solve_ivp`, so step counts can be compared with SciPy. -/
def ErrorNorm.wrms : ErrorNorm R X where
  eval rtol atol x xNew e := Impl.ODE.wrmsNorm rtol atol x xNew e

/-- The default error norm of a state with flat storage is `ErrorNorm.wrms`. -/
instance instDefaultOfHasFlatRepr : ErrorNorm.Default R X := ⟨ErrorNorm.wrms⟩

end Flat

section Normwise

variable {R Rs : Type} [RealModelOps R Rs] {X : Type} [RNorm X R]

/-- The norm of the whole state, for any state with an `RNorm`:
`‖e‖₂ / (atol + rtol * max ‖x‖₂ ‖xNew‖₂)`. To use a different norm, give the state a
type synonym with its own `RNorm` instance.

It is never chosen for you: pass `errNorm := ErrorNorm.normwise`. It holds the whole state to one
scale, so a small component gets no tolerance of its own. At `R^[I]`, `‖·‖₂` is the Euclidean
norm: when `atol` dominates, the result is $√n$ times that of `ErrorNorm.wrms`, so it depends on
the dimension. The same `rtol` and `atol` then mean something different, and step counts change.

`‖·‖₂` overflows for components above about `1e154`, which makes this norm `NaN` for a healthy
state: the run then ends with `.nonFinite` or `.maxSteps`. `ErrorNorm.wrms` does not have this
limit. -/
def ErrorNorm.normwise : ErrorNorm R X where
  eval rtol atol x xNew e :=
    ‖e‖₂ / (atol + rtol * ROps.max ‖x‖₂ ‖xNew‖₂)

end Normwise

end SciLean.ODE
