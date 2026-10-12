module

public import SciLeanReborn.Basic
public import SciLeanReborn.RootFinding.Types
public import SciLeanReborn.RootFinding.Internal.Impl.Bracketing
public import SciLeanReborn.RootFinding.Internal.Impl.Open
public import SciLeanReborn.RootFinding.Internal.Impl.System

/-!
# RootFinding: entry points

The functions of `SciLeanReborn.RootFinding`; the statements about them are in
`SciLeanReborn.RootFinding.Spec`. The bodies delegate to `RootFinding/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-! ## Bracketing methods -/

/-- Bisection on `[a, b]` with `f a * f b ≤ 0`. Halves the bracket until its width is
`≤ xtol + rtol * |x|`; returns the midpoint of the final bracket. Robust, linear convergence. -/
def bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.bisection f a b cfg

/-- Brent–Dekker on `[a, b]` with `f a * f b ≤ 0`: inverse quadratic interpolation and secant
steps, falling back to bisection, with the bracket maintained throughout. Superlinear on smooth
functions and never worse than bisection. The default scalar root finder. -/
def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.brent f a b cfg

/-- Find a zero of `f` in the bracket `[a, b]`. Currently `brent`. -/
@[inline] def findZero (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  brent f a b cfg

/-! ## Open methods -/

/-- Secant method from the two starting points `x0`, `x1`. Stops on `|f x| ≤ ftol` or on a step
`≤ xtol + rtol * |x|`; `.singular` if two consecutive values coincide. -/
def secant (f : R → R) (x0 x1 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.secant f x0 x1 cfg

/-- Newton's method from `x0`. `fdf x = (f x, f' x)` returns the value and the derivative
together (this is what automatic differentiation produces). Stops on `|f x| ≤ ftol` or on a step
`≤ xtol + rtol * |x|`; `.singular` on a zero derivative. -/
def newton (fdf : R → R × R) (x0 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.newton fdf x0 cfg

/-! ## Systems -/

/-- Damped Newton for `F x = 0`, `F : R^[I] → R^[I]`. `fjac x = (F x, DF x)` returns the residual
and the dense Jacobian (row `i` is the gradient of component `i`). Each step solves
`DF x • Δ = -F x` by LU and backtracks (halving `Δ` at most `maxDamping` times) until
`‖F (x + Δ)‖` decreases. Stops on `‖F x‖ ≤ ftol` or on a step `≤ xtol + rtol * ‖x‖`;
`.singular` if the LU factorization meets a zero pivot. -/
def newtonSystem {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x0 : R^[I]) (cfg : Config R := {})
    (maxDamping : ℕ := 10) : Result (R^[I]) :=
  Impl.Roots.newtonSystem fjac x0 cfg maxDamping

end SciLeanReborn.Roots
