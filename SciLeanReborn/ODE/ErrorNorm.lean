module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Internal.Impl.Error
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the error norm of the step size controller

`ErrorNorm R X` is the function that scales the local error of a step: a step is accepted when it
is `≤ 1`, and the same function serves the initial step heuristic. The library gives two,
`ErrorNorm.wrms` (component-wise, today's norm, for a state with flat storage) and
`ErrorNorm.normwise` (for a state with an `RNorm`). The default exists only for a state with flat
storage (`ErrorNorm.Default`, instance search: `wrms`); there is no silent fallback to `normwise`,
a state without flat storage (e.g. `Complex64^[I]`) passes `errNorm := ErrorNorm.normwise` (or its
own norm) explicitly. The adaptive solvers take the norm as their trailing
argument `errNorm`. The public `errorNorm` of `ODE/Basic.lean` evaluates it with the tolerances of a
`Config`.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean
open SciLeanReborn.Impl.LinearAlgebra (rmax)

/-- The error norm of the step size controller: a scaled norm of the local error `e` of a step from
`x` to `xNew`; a step is accepted when it is `≤ 1`. The tolerances are passed as scalars, so that
the explicit (`Config`) and the implicit (`ImplicitConfig`) solvers share the norms. -/
structure ErrorNorm (R X : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- `eval rtol atol x xNew e`: the scaled norm of the error `e` of the step from `x` to `xNew`
  with the relative and absolute tolerances `rtol`, `atol`. -/
  eval : (rtol atol : R) → X → X → X → R

/-- The default error norm of a state type, by instance search: `ErrorNorm.wrms`, and only for a state
with flat storage. A state without flat storage has no default and passes its norm explicitly
(`errNorm := ErrorNorm.normwise`). -/
class ErrorNorm.Default (R X : Type) {Rs : Type} [RealModelOps R Rs] where
  norm : ErrorNorm R X

section Flat

variable {R Rs : Type} [RealModelOps R Rs] {X : Type} {n : ℕ} [HasFlatRepr X Rs n]

/-- Component-wise weighted RMS norm: `√(1/n ∑ᵢ (eᵢ / (atol + rtol * max |xᵢ| |xNewᵢ|))²)` over
the `n` flat components (`0` for `n = 0`), the norm of the library at `R^[I]` (`n = nI`). -/
def ErrorNorm.wrms : ErrorNorm R X where
  eval rtol atol x xNew e := Impl.ODE.wrmsNorm rtol atol x xNew e

instance instDefaultOfHasFlatRepr : ErrorNorm.Default R X := ⟨ErrorNorm.wrms⟩

end Flat

section Normwise

variable {R Rs : Type} [RealModelOps R Rs] {X : Type} [RNorm X R]

/-- Normwise error norm: `rnorm e / (atol + rtol * max (rnorm x) (rnorm xNew))`, for any state with
an `RNorm`. A different norm is attached to a state by a type synonym with its own `RNorm` (and
Mathlib `Norm`) instance. At `R^[I]`, `rnorm` is the Euclidean norm, not RMS: the test depends on
the dimension (it is `√n` times the RMS one), unlike `wrms`, so the same `rtol`/`atol` mean something
different. It is never chosen implicitly: pass `errNorm := ErrorNorm.normwise` or your own. -/
def ErrorNorm.normwise : ErrorNorm R X where
  eval rtol atol x xNew e :=
    RNorm.rnorm e / (atol + rtol * rmax (RNorm.rnorm x) (RNorm.rnorm xNew))

end Normwise

end SciLeanReborn.ODE
