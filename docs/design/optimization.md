# Optimization: design

Unconstrained local minimization: line-search methods on a general vector space, BFGS, Newton and Nelder–Mead on
`R^[I]`, and two one-variable methods. The area is `SciLean/Optimization/`; the umbrella `SciLean/Optimization.lean`
helps you choose a function, and the general design is in [overview.md](overview.md).

## What it offers

| Function | Method | Point type |
|---|---|---|
| `Optim.minimize fg x0 method cfg` | `.lbfgs memory ls` (default) or `.gradientDescent ls` | general `X`, below |
| `Optim.minimizeBFGS fg x0 ls cfg` | BFGS with a dense inverse Hessian | `R^[I]` |
| `Optim.minimizeNewton fgh x0 ls cfg` | Newton, LU on the Hessian | `R^[I]` |
| `Optim.nelderMead f x0 step cfg` | Nelder–Mead simplex, no derivatives | `R^[I]` |
| `Optim.minimize1D`, `Optim.goldenSection` | Brent's `fminbnd`, golden section on an interval | `R` |

`LineSearch` is `fixed α | backtracking c₁ ρ | strongWolfe c₁ c₂`. All functions return one `Optim.Result`
(`x`, `f`, `status`, `iterations`, `evals`) with `Status` `converged | maxIter | lineSearchFailed | singular`
(`SciLean/Optimization/Types.lean`). Entry points in `SciLean/Optimization/Basic.lean`, guarantees in
`SciLean/Optimization/Spec.lean`.

Not offered: constraints, least squares, stochastic methods, Newton–CG with Hessian-vector products, nonlinear CG.

## Decisions

**Optim.jl's architecture, with a smaller surface.** Kept from Optim.jl and LineSearches.jl: methods separate from
line searches, `x`/`f`/`g` stopping tests, L-BFGS by the two-loop recursion, `gtol = 1e-8` as Optim.jl's `g_abstol`.
Rejected: Optim.jl's thirty option fields, an `OptimProblem`/`OptimOptions`/`OptimSolution` record set, and the
earlier SciLean `AbstractOptimizer` class with twenty methods. One `Config` (`gtol`, `ftol`, `xtol`, `maxIter`) with
plain scalar tolerances; a tolerance `≤ 0` switches its test off; `ftol` and `xtol` are off by default.

**Oracles return value and derivatives together**: `fg x = (f x, ∇f x)`, `fgh x = (f x, ∇f x, ∇²f x)`, what automatic
differentiation produces; one call counts once in `evals`, which includes every line-search trial.

**One descent loop.** Gradient descent, BFGS, L-BFGS and Newton are instances of one loop
(`Internal/Impl/Descent.lean`), generic in the oracle output, the method's memory, a direction function returning
`Option` (`none` is `singular`) and a memory update. The exit order of a pass is fixed: gradient test, iteration limit,
direction, line search (`lineSearchFailed` keeps the point), accept, then the `ftol` and `xtol` tests. The loop
recurses on a `Nat` fuel, so the Spec names the sequence of accepted points once (`Internal/Spec/Descent.lean`) and
each method is bridged to it.

**`minimize` runs on a general point type.** `X` needs `AddGroupOps X`, `SMul R X`, `Axpy R X`, `Inner R X` and
`RNorm X R`: `R^[I]`, products, `R^[I, J]`, `Complex64^[I]` over `Float`. Trial points are `Axpy.axpy α d x`, slopes
`Inner.inner`, no component access. The L-BFGS history is a ring of `S Y : Array X` (grown by `push` up to `memory`,
then overwritten by `Array.set`). BFGS, Newton and Nelder–Mead stay at `R^[I]` because they hold dense matrices or
a simplex; this is why `Method` has only `gradientDescent` and `lbfgs`, and BFGS is its own entry point. The stopping
tests use `rnorm`, which must equal $\sqrt{⟪v, v⟫}$ for the tests to measure in the norm of the line search; the
statements therefore use `norm₂` and the hypothesis `LawfulRNormInner`, not Mathlib's `‖·‖`, which is the max norm on a
product.

**Line searches are written for their acceptance proofs.**

- `backtracking` tries `1, ρ, ρ², …` (at most 1000) and accepts on `armijoOk`: Armijo and `φ(α) ≤ φ(0)`. Rejected:
  LineSearches.jl's quadratic/cubic interpolation of the trial step; plain shrinking is enough for the theorems and the
  tests.
- `strongWolfe` is Nocedal–Wright Algorithms 3.5/3.6: doubling up to `αmax = 65536`, then zoom with the cubic
  interpolant of the bracket (bisection when the cubic minimizer is within 10 % of an end), at most 30 + 30 trials.
- Every successful exit of `backtracking` and `strongWolfe` returns a trial that passed `armijoOk`; with `dφ0 ≥ 0` no
  trial is made and the search fails. So `minimize_antitone` follows from the code's own test.

**BFGS and L-BFGS skip bad curvature pairs.** The update is applied only when
`machineEps · ‖s‖ ‖y‖ < ⟪s, y⟫`, which keeps the inverse Hessian positive definite; the first BFGS update scales `H` to
`(⟪s, y⟫/⟪y, y⟫) 1` (Nocedal–Wright (6.20)), L-BFGS scales by the newest pair's `γ`. L-BFGS with `memory = 0` is
gradient descent bit for bit. `strongWolfe` is the recommended search for both, as it guarantees positive curvature.

**Newton falls back to `-∇f` only with the Armijo searches.** With `backtracking` or `strongWolfe` a non-descent Newton
direction is replaced by the negative gradient; with `fixed α` the step is always `x + α d`, possibly uphill. An
unconditional fallback would break `minimizeNewton_step`: for `f x = -x²/2` the Hessian is invertible but the Newton
step goes uphill. A zero pivot of the LU gives `singular`.

**Nelder–Mead** uses the standard non-adaptive coefficients (SciPy's): reflection 1, expansion 2, contraction and
shrink 1/2. It stops when the simplex diameter (max norm) is at most `xtol` and the value spread at most `ftol`, both
absolute and both required, so the "zero switches a test off" rule of `Config` does not fit it; its default `cfg` is
SciPy's `xtol = ftol = 1e-4`. Passing a `cfg` replaces those defaults; the docstring warns about it.

**One-variable methods** are generic in `R`. `minimize1D` is Brent's `fminbnd` (golden section with parabolic steps);
its implementation keeps a bracket invariant at every state whatever the trial point, so the proof never follows
Brent's trial-point logic. `goldenSection` shrinks the bracket by `1/φ` every step.

## What is proved, what is tested

Proved at `R := ℝ`, no `sorry` in the area; the axioms of the public theorems are pinned to the standard three in
`SciLeanTests/Optimization.lean`:

- At a general `X`: `minimize_converged` (with `ftol` and `xtol` off, `norm₂` of the gradient at most `gtol`),
  `minimize_f`, `minimize_antitone` (Armijo searches never increase `f`), `minimize_gradientDescent_fixed_eq` (the
  textbook recurrence), and `gdStep_rate`: the $O(1/k)$ rate of gradient descent on a convex function with
  `L`-Lipschitz gradient and $α ≤ 1/L$ (Nesterov, Theorem 2.1.14; the descent lemma is proved locally, applied at
  `WithLp 2 X` inside the proofs).
- At `ℝ^[I]`: `minimizeBFGS_converged`, `minimizeBFGS_f`, `minimizeBFGS_antitone`, `minimizeNewton_step` (with
  `fixed 1` and invertible Hessians every step solves the Newton system).
- At `ℝ`: `goldenSection_error_le` (within `(b - a)/φ^iterations` of the minimizer of a strictly unimodal `f`),
  `minimize1D_converged`.

Not stated: positive definiteness of the BFGS update, equality of the L-BFGS two-loop recursion with the recursively
defined `Hₖ`, superlinear or quadratic rates, anything about Nelder–Mead (tested only).

Tested: Rosenbrock by every method and line search, quadratics where BFGS and L-BFGS finish in `n` steps, Nelder–Mead
on a nonsmooth function, the one-variable methods, against SciPy `minimize` (`BFGS`, `L-BFGS-B` unbounded,
`Nelder-Mead`, `Newton-CG`) and `minimize_scalar`; `minimize` at a product `Float^[3] × Float^[2]`, `Float^[I, J]` and
`Complex64^[I]` against flat twins (`SciLeanTests/OptimizationGeneral.lean`). Benchmarks
`optim.{1d,neldermead,gd,bfgs,lbfgs,lbfgs.large,newton}`.

## Open

- Newton–CG with Hessian-vector products and nonlinear CG on a general `X`; later stepper methods (Adam, SGD) and
  composite methods (proximal gradient, constraints as projections), which need new oracles.
- BFGS on a general `X` (it needs a representation of the dense inverse Hessian).
- L-BFGS allocates the new pair `s`, `y`, one copy of the gradient for the direction and an `O(memory)` coefficient
  array per iteration (`Internal/Impl/LBFGS.lean`); the pair is stored, the rest could be reused.
- The theorems not stated above (BFGS positive definiteness, L-BFGS recursion, rates), and Consistency/Rounding
  statements in the layout piloted by Quadrature.
