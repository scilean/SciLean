module

public import SciLeanReborn.Basic
public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.BFGS
public import SciLeanReborn.Optimization.Internal.Impl.Minimize
public import SciLeanReborn.Optimization.Internal.Impl.Newton
public import SciLeanReborn.Optimization.Internal.Impl.NelderMead
public import SciLeanReborn.Optimization.Internal.Impl.Scalar

/-!
# Optimization: entry points

The functions of `SciLeanReborn.Optimization`; the statements about them are in
`SciLeanReborn.Optimization.Spec`. The bodies delegate to `Optimization/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Minimize `f` from `x0` with a first-order method (`gradientDescent` or `lbfgs`; for BFGS see
`minimizeBFGS`). `fg x = (f x, ∇f x)`. -/
def minimize (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R (R^[I]) := Impl.Optim.minimize fg x0 method cfg

/-- BFGS with a dense inverse-Hessian approximation `H : R^[I, I]` (`O(n²)` memory) and the line
search `ls` (default strong Wolfe, which gives the positive curvature BFGS needs), at `R^[I]`: the
former `Method.bfgs` as its own entry point, since it indexes the components of the point and does
not generalize to a vector space with only `axpy`, `inner` and `rnorm`. The direction is
`d = -H g`; after an accepted step `H` gets the BFGS update with `s = x' - x`, `y = g' - g`; the
stopping rules, `Config` and `Result` are those of `minimize`. -/
def minimizeBFGS (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (ls : LineSearch R := .strongWolfe)
    (cfg : Config R := {}) : Result R (R^[I]) := Impl.Optim.bfgs fg x0 ls cfg

/-- Newton's method with a line search. `fgh x = (f x, ∇f x, ∇²f x)`; each step solves
`∇²f x *ᵥ d = -∇f x` by LU (Cholesky when positive definite later). If `d` is not a descent
direction the step falls back to `-∇f x` (with `backtracking` or `strongWolfe`; with `fixed α`
the step is always `x + α • d`). -/
def minimizeNewton (fgh : R^[I] → R × R^[I] × R^[I, I]) (x0 : R^[I])
    (ls : LineSearch R := .backtracking) (cfg : Config R := {}) :
    Result R (R^[I]) := Impl.Optim.minimizeNewton fgh x0 ls cfg

/-- Nelder–Mead simplex method (derivative-free). The initial simplex has `x0` as a vertex and
edges `step` along each coordinate. Stops when the simplex diameter (max norm) is `≤ cfg.xtol`
and the spread of values (largest minus smallest) is `≤ cfg.ftol`; `cfg.gtol` is unused. The
default tolerances are SciPy's `xatol = fatol = 1e-4`. -/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1)
    (cfg : Config R := { xtol := 1e-4, ftol := 1e-4 }) :
    Result R (R^[I]) := Impl.Optim.nelderMead f x0 step cfg

/-- Minimize `f : R → R` on `[a, b]` by Brent's method (golden section with parabolic
interpolation; MATLAB's `fminbnd`). Stops when the bracket has width `≤ xtol + rtol * |x|`. -/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R := Impl.Optim.minimize1D f a b xtol rtol maxIter

/-- Golden-section search on `[a, b]`; every iteration shrinks the bracket by `1/φ`. -/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R := Impl.Optim.goldenSection f a b xtol rtol maxIter

end SciLeanReborn.Optim
