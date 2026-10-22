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

`minimize` works on a general vector space `X` (`AddGroupOps`, `SMul`, `Axpy`, `Inner`, `RNorm`);
`minimizeBFGS`, `minimizeNewton` and `nelderMead` stay at `R^[I]`, `minimize1D` and `goldenSection`
are on `R`. The functions of `SciLeanReborn.Optimization`; the statements about them are in
`SciLeanReborn.Optimization.Spec`. The bodies delegate to `Optimization/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]

/-- Minimize `f` from `x0` with a first-order method. `fg x = (f x, ∇f x)`, `∇f x : X` the
gradient for the inner product of `Inner R X` (the Riesz representative of the derivative), so `X`
is a vector space with only `AddGroupOps`, `SMul`, `Axpy`, `Inner` and `RNorm`: `R^[I]`, products,
`R^[I, J]`, `Complex64^[I]` over `Float`. `‖·‖` is `rnorm` of `X`; as for the Krylov solvers, the method assumes
`rnorm v = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at `ℝ`; at `Float` the analogue), so that
`‖g‖² = ⟪g, g⟫`. They agree at those types; with a different `RNorm` the stopping tests mix two
norms (`gtol` is tested in `rnorm`, the line search and the directions use `⟪·, ·⟫`).

**Iteration.** At the iterate `x` with `(f, g) = fg x`: the direction is `d = -g` for
`gradientDescent`, and `d = -H g` by the L-BFGS two-loop recursion for `lbfgs`; the step `α` comes
from the line search on `φ α = f (x + α • d)` with the slope `φ' 0 = ⟪g, d⟫`, and the new point is
`x' = x + α • d` (`axpy`).
* *Line searches* (`LineSearch`), each trial computing `x + α • d` once and calling `fg` on it:
  `fixed α` accepts the step `α` without a test; `backtracking c₁ ρ` starts at `α = 1` and shrinks
  by `ρ` until the Armijo condition `φ α ≤ φ 0 + c₁ α φ' 0` (and `φ α ≤ φ 0`) holds; `strongWolfe c₁
  c₂` also asks `|φ' α| ≤ c₂ |φ' 0|`, `φ' α = ⟪∇f (x + α • d), d⟫` (bracketing and zoom,
  Nocedal–Wright 3.5, 3.6). If `φ' 0 ≥ 0` (not a descent direction) no trial is made and the
  search fails.
* *L-BFGS history.* A ring of `memory` slots of pairs `(s, y) = (x' - x, g' - g)`, held as
  `S Y : Array X` of size `memory` (slot `k` of each), with `ρ : Array R`, `ρₖ = 1 / ⟪sₖ, yₖ⟫`, the
  next slot to write `head`, the number of stored pairs `count ≤ memory`, and the scaling `γ`. After
  an accepted step with `sy = ⟪s, y⟫ > 0` the pair is stored in slot `head` (overwriting the oldest
  when full), `head ← (head + 1) % memory`, `count ← min (count + 1) memory`, `γ ← sy / ⟪y, y⟫`;
  a pair with `sy ≤ 0` is skipped (the memory is unchanged), which keeps `H` positive definite.
  The two-loop recursion is `q ← g`; from the newest pair to the oldest `αₖ ← ρₖ ⟪sₖ, q⟫`,
  `q ← q - αₖ yₖ`; `r ← γ q` (`γ = 1` before the first pair); from the oldest to the newest
  `β ← ρₖ ⟪yₖ, r⟫`, `r ← r + (αₖ - β) sₖ`; `d = -r`. With `memory = 0` (or before the first pair) it
  is steepest descent.

**Stopping.** Exit order of each pass: (1) `0 < gtol ∧ ‖g‖ ≤ gtol` gives `.converged`; (2) no
iteration left (`cfg.maxIter` accepted steps taken) gives `.maxIter`; (3) a failed line search
gives `.lineSearchFailed` and keeps the current point; (4) otherwise the step is accepted
(`iterations + 1`), and `.converged` follows if `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or
`0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`. The result is the current point with `f` from its stored
oracle output, `iterations` = accepted steps and `evals` = oracle calls (`1` plus all trials). -/
def minimize (fg : X → R × X) (x0 : X) (method : Method R := .lbfgs) (cfg : Config R := {}) :
    Result R X := Impl.Optim.minimize fg x0 method cfg

end NumLeanOps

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
