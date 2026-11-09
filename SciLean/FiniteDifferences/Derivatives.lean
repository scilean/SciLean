module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Stencils
public import SciLean.FiniteDifferences.Internal.Impl.Derivatives
public import SciLean.FiniteDifferences.Internal.Impl.Gradient
public import SciLean.FiniteDifferences.Internal.Impl.Jvp

/-!
# Finite differences: numerical differentiation of functions

Approximates derivatives of a function you can only evaluate.

* One derivative of `R → R`, with extrapolation and an error estimate: `Derivatives.derivative`.
* All partial derivatives, by one fixed formula per entry and without an error estimate:
  `Derivatives.gradient`, `Derivatives.jacobian`, `Derivatives.hessian`.
* A Jacobian times a vector, for a function between vector spaces: `Derivatives.jvp`, or
  `Derivatives.jvpInPlace` to avoid allocating.

The difference formula is a `SciLean.FinDiff.Stencil`, and the default depends on the function.

```lean
-- The gradient of x₀² + 3 x₀ x₁ at (1, 2), by central differences.
let g := FinDiff.Derivatives.gradient
  (fun x : Float^[2] => x[0] * x[0] + 3 * x[0] * x[1]) ⊞[1.0, 2.0]
-- g is close to (8, 3).
```

For what these functions guarantee, see `SciLean.FiniteDifferences.DerivativesSpec`.
-/

@[expose] public section

namespace SciLean.FinDiff.Derivatives

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- Computes a derivative of `f : R → R` at a point, by Richardson extrapolation of difference
quotients with shrinking steps, and estimates its error.

* `f`: the function.
* `x`: the point.
* `s`: the difference formula, which sets the order of the derivative. Default:
  `SciLean.FinDiff.Stencil.central2`, the first derivative. Its `order` must be at least `1`.
* `cfg`: the first step, the number of levels, the step ratio and the tolerances; see
  `SciLean.FinDiff.Derivatives.Config`.

Returns a `SciLean.FinDiff.Derivatives.Result`. Check its `status`:

* `SciLean.FinDiff.Derivatives.Status.converged`: the error estimate passed the tolerance. The run
  stops at the first level that passes.
* `SciLean.FinDiff.Derivatives.Status.maxLevels`: all levels were used without passing.
* `SciLean.FinDiff.Derivatives.Status.stepTooSmall`: a step became too small, or a quotient after
  the first was not finite.

Each level removes one term of the error: `SciLean.FinDiff.Stencil.central2` gains $h^2$ per level,
`SciLean.FinDiff.Stencil.forward1` gains $h$.
`SciLean.FinDiff.Derivatives.Result.evals` counts one call for each distinct point; `f x` is
shared, and a point repeated at a later level is reused.

Traps:

* The estimate does not see all the rounding error, and can be `0` when the true error is not. For
  `Float.sin` at `1`, the automatic step has a true error near `5e-12`, while the explicit
  `step := some 0.1` has one below `1e-15`. On a smooth function, prefer a larger explicit step.
* The default tolerances can be out of reach with the automatic step. `forward1` on `Float.sin` at
  `1` ends in `maxLevels` with a true error near `6e-9`. So does `central2` on a function whose
  derivative is zero, such as `fun x => Float.exp x - x` at `0`, with a true error near `2e-12`.
* A kink is not detected: `Float.abs` at `0` gives `0` with `Status.converged`.
* A first quotient that is not finite is not detected. If only that one is, a `NaN` ends in
  `Status.maxLevels` with the value `NaN`, and an infinity in `Status.converged` with an infinite
  value. So check that `Result.value` is finite when the function can leave its domain.

```lean
let r := FinDiff.Derivatives.derivative Float.sin 1
-- r.status is .converged and r.value is close to cos 1.

let r2 := FinDiff.Derivatives.derivative Float.sin 1
  (cfg := { step := some 0.1 })
-- r2 is more accurate. r2.levels is 3.

-- The second derivative, by choosing the stencil.
let r3 := FinDiff.Derivatives.derivative Float.sin 1
  FinDiff.Stencil.secondCentral2
-- r3.value is close to -sin 1.
```
-/
def derivative {k : ℕ} (f : R → R) (x : R)
    (s : Stencil R k := by exact SciLean.FinDiff.Stencil.central2)
    (cfg : Config R := {}) : Result R :=
  Impl.FinDiff.Derivatives.derivative f x s cfg

/-- Computes the gradient of `f : R^[I] → R`, by applying one difference formula along each
coordinate, without extrapolation or error estimate.

* `f`: the function.
* `x`: the point.
* `s`: a first-derivative formula. Default: `SciLean.FinDiff.Stencil.central2`.
* `step`: the step for every coordinate. `none` is the automatic step of
  `SciLean.FinDiff.Derivatives.Config.step`, computed for each coordinate from $|x_i|$.

The cost is one call of `f` per nonzero offset and coordinate, plus one if `0` is an offset: `2 nI`
for `SciLean.FinDiff.Stencil.central2`, `nI + 1` for `SciLean.FinDiff.Stencil.forward1`.

```lean
let g := FinDiff.Derivatives.gradient
  (fun x : Float^[2] => x[0] * x[0] + 3 * x[0] * x[1]) ⊞[1.0, 2.0]
-- g is close to (8, 3), with an error near 1e-10.
```
-/
def gradient {k : ℕ} (f : R^[I] → R) (x : R^[I])
    (s : Stencil R k := by exact SciLean.FinDiff.Stencil.central2)
    (step : Option R := none) : R^[I] :=
  Impl.FinDiff.Derivatives.gradient f x s step

/-- Computes the Jacobian of `f : R^[I] → R^[J]`: the entry `[j, i]` is $∂f_j/∂x_i$, so each row is
an output and each column an input.

* `f`: the function.
* `x`: the point.
* `s`: a first-derivative formula. Default: `SciLean.FinDiff.Stencil.central2`.
* `step`: the step for every coordinate, as in `gradient`.

The cost is the same number of calls of `f` as one `gradient`, whatever the size of the output.

```lean
let A := FinDiff.Derivatives.jacobian
  (fun x : Float^[2] => (⊞[x[0] * x[1], x[0] * x[0]] : Float^[2]))
  ⊞[1.0, 2.0]
-- A is close to ((2, 1), (2, 0)).
```
-/
def jacobian {k : ℕ} (f : R^[I] → R^[J]) (x : R^[I])
    (s : Stencil R k := by exact SciLean.FinDiff.Stencil.central2)
    (step : Option R := none) : R^[J, I] :=
  Impl.FinDiff.Derivatives.jacobian f x s step

section Jvp

-- `AddGroupOps X` and `SMul R X` stay inline in `jvp` and `jvpInPlace`: a `def` includes a section
-- instance variable only if its body uses it, and the Impl needs neither.
variable {X : Type} [Axpy R X] [RNorm X R] {Y : Type} [AddGroupOps Y] [SMul R Y] [Axpy R Y]

/-- Computes the Jacobian-vector product $Df(x) v$ of `f : X → Y`, by a difference along `v`,
without forming the Jacobian. Works for any vector spaces with the needed operations: `R^[I]`,
products, `R^[I, J]`.

* `f`: the function.
* `x`: the point.
* `v`: the direction. If its norm is `0`, the result is `0` and `f` is not called.
* `s`: a first-derivative formula. Default: `SciLean.FinDiff.Stencil.forward1`.
* `step`: the step. `none` is `machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖) / ‖v‖`, so the argument
  moves by the same distance whatever the length of `v`. The norm is `rnorm`.
* `fx`: the value `f x`, if you already have it. It saves a call for a stencil with a zero offset.
  It is trusted: a wrong value gives a wrong result. Other stencils ignore it.

The cost is one call of `f` per nonzero offset, plus one for a zero offset without `fx`: for
`SciLean.FinDiff.Stencil.forward1`, one call with `fx` and two without; for
`SciLean.FinDiff.Stencil.central2`, two.

```lean
let d := FinDiff.Derivatives.jvp
  (fun x : Float^[2] => (⊞[x[0] * x[1], x[0] * x[0]] : Float^[2]))
  ⊞[1.0, 2.0] ⊞[1.0, 0.0]
-- d is close to (2, 2).
```
-/
def jvp {k : ℕ} [AddGroupOps X] [SMul R X] (f : X → Y) (x v : X)
    (s : Stencil R k := by exact SciLean.FinDiff.Stencil.forward1)
    (step : Option R := none) (fx : Option Y := none) : Y :=
  Impl.FinDiff.Derivatives.jvp f x v s step fx

section CopyInto

variable [CopyInto X] [CopyInto Y]

/-- Same as `jvp`, for a function that writes into a buffer: `f y b` returns `f y` written into `b`.
It allocates nothing beyond what `f` does, as long as the direction is nonzero. For a zero direction
or an empty stencil it returns a new `0` rather than `dst`.

* `xs`: a buffer for the shifted point.
* `fxb`: a buffer for `f x`, used only if `fx` is `none` and `0` is an offset.
* `w`: a buffer for the other values of `f`.
* `dst`: the buffer that holds the result.

The contents of the buffers on entry do not matter. The other arguments are those of `jvp`, and the
value is the same (`SciLean.FinDiff.Derivatives.jvpInPlace_eq`). -/
def jvpInPlace {k : ℕ} [AddGroupOps X] [SMul R X] (f : X → Y → Y)
    (x v xs : X) (fxb w dst : Y)
    (s : Stencil R k := by exact SciLean.FinDiff.Stencil.forward1)
    (step : Option R := none) (fx : Option Y := none) : Y :=
  Impl.FinDiff.Derivatives.jvpInPlace f x v xs fxb w dst s step fx

end CopyInto

end Jvp

/-- Computes the Hessian of `f : R^[I] → R`, a symmetric matrix, by central second differences.

* `f`: the function.
* `x`: the point.
* `step`: the step for every coordinate. `none` is automatic, with a separate step for each
  coordinate: `machinePrec ^ (1/4) · max 1 |xᵢ|`, about `1.2e-4` at `Float` for $|x_i| ≤ 1$.

The diagonal is $(f(x + h_i e_i) - 2 f(x) + f(x - h_i e_i)) / h_i^2$. An entry off the diagonal is
the mixed difference of the values at the four points $x ± h_i e_i ± h_j e_j$, divided by
$4 h_i h_j$.

The cost is `1 + 2 nI²` calls of `f`.

```lean
let H := FinDiff.Derivatives.hessian
  (fun x : Float^[2] => x[0] * x[0] + 3 * x[0] * x[1]) ⊞[1.0, 2.0]
-- H is close to ((2, 3), (3, 0)).
```
-/
def hessian (f : R^[I] → R) (x : R^[I]) (step : Option R := none) : R^[I, I] :=
  Impl.FinDiff.Derivatives.hessian f x step

end SciLean.FinDiff.Derivatives
