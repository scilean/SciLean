module

public import SciLeanReborn.Basic
public import SciLeanReborn.RootFinding.Types
public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.RootFinding.NewtonKrylov
public import SciLeanReborn.RootFinding.NewtonKrylovSpec
public import SciLeanReborn.RootFinding.Spec

/-!
# Root finding

Scalar equations `f x = 0`, square systems `F : R^[I] → R^[I]` (`newtonSystem`) and, by
Newton–Krylov, `F : X → X` on a general state `X`.

* **Bracketing methods** (`bisection`, `brent`) take a bracket `a b` with `f a * f b ≤ 0` and
  always return a point inside a bracket of width `≤ xtol + rtol * |x|`. `findZero` is `brent`.
* **Open methods** (`secant`, `newton`) take starting points and stop on `|f x| ≤ ftol` or on a
  small step. They may diverge; the theorems only say what they compute and that the textbook
  recurrence converges quadratically near a simple root.
* **Systems** (`newtonSystem`): damped Newton with a dense Jacobian and an LU solve.
* **Newton–Krylov** (`newtonKrylov`, `newtonKrylovInPlace`, in `NewtonKrylov`): matrix-free
  inexact Newton for `F x = 0` on a general vector space `X` (`F : X → X`; `Config.ofDim n` gives the
  inner limit `10 n`) with GMRES inner solves, the Eisenstat–Walker forcing term, a
  backtracking line search and a finite-difference Jacobian-vector product when none is given.
  The statements are in `NewtonKrylovSpec`: the residual bookkeeping and monotonicity, the first
  step as an inexact Newton step, and local convergence to a regular root.
  Skeleton (stiff ODE plan, Phase 1): `newtonKrylovInPlace` has the algorithm in its docstring and
  a `sorry` body (`newtonKrylov` is defined from it); the statements are `sorry` except
  `newtonKrylovInPlace_eq`, and local convergence is `Proof: hard`. The finite-difference
  Jacobian-vector product is `FinDiff.Derivatives.jvpInPlace`.

Every function is total: failure is reported in `Result.status`, never by `panic`.
-/
