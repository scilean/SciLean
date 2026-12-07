# Root finding: design

Solves $f(x) = 0$ for one variable and for square systems with a dense Jacobian. The area is
`SciLean/RootFinding/`; the umbrella `SciLean/RootFinding.lean` helps you choose a function, and the general design
(layers, `Internal/`, statement conventions) is in [overview.md](overview.md).

## What it offers

| Function | Method | Point type |
|---|---|---|
| `Roots.bisection` | bisection on a bracket | `R` |
| `Roots.brent`, `Roots.findZero` (the same) | Brent–Dekker: inverse quadratic interpolation, secant, bisection | `R` |
| `Roots.secant` | secant from two starting points | `R` |
| `Roots.newton` | Newton with the oracle `fdf x = (f x, f' x)` | `R` |
| `Roots.newtonSystem` | damped Newton, LU with partial pivoting, step halving on the residual | `R^[I]` |

All of them take one `Roots.Config` (`xtol`, `rtol`, `ftol`, `maxIter`) and return one `Roots.Result` (`x`, `fx`,
`status`, `iterations`, `evals`) (`SciLean/RootFinding/Types.lean`). The entry points are in
`SciLean/RootFinding/Basic.lean`, the guarantees in `SciLean/RootFinding/Spec.lean`.

Not offered: polynomial root solvers, methods that find all roots, matrix-free Newton–Krylov, Halley, ITP.

## Decisions

**One function per method, natural arguments, one area-local result type.** A bracket is two arguments `a b`, a
starting point one argument, a derivative is part of the oracle's type. So a missing bracket or derivative is a type
error, not a run-time failure. Rejected: a `ZeroProblem` record with an `Option` bracket and a generic
`solve problem algorithm options`, and a shared vocabulary of `Tol`/`Retcode`/`Stats` across areas. The per-area
`Config`/`Status`/`Result` is smaller to read and to state theorems about, and `cfg := {}` gives working defaults.

**Failure is a status, never a panic.** `Status` is `converged | maxIter | noBracket | nonFinite | singular`.
`noBracket` and `nonFinite` belong to the bracketing methods, `singular` to the methods with starting points (a zero or
negligible derivative, coinciding secant values, a singular pivot, a `NaN` in the step). The docstrings say which
statuses each function can return and what `x` is in each case.

**Two stopping tests, with documented traps.**

- Size test: bracket width, or the last step, at most `xtol + rtol * |x|` (the Euclidean norm for systems).
- Residual test: `|f x| ≤ ftol`, used by the methods with starting points only. The bracketing methods ignore it, so a
  `converged` bracketing result always comes with a small bracket (or, for Brent, an exact zero), which is what
  `bisection_converged` and `brent_converged` need.
- Defaults `xtol = 0`, `rtol = 1e-12`, `ftol = 0`: purely relative. The cost is that the test never passes at a root at
  `0`; every docstring says so and tells the user to set `xtol`. An absolute default would silently mean different
  things at different scales.
- For the open methods, `xtol = rtol = 0` switches the step test off. This is what makes `newton_converged`
  (residual at most `ftol`) true.

**Evaluation counts are part of the contract**: bisection `iterations + 3`, Brent and secant `iterations + 2`, Newton
`iterations + 1` (calls of `fdf`), `newtonSystem` counts every call of `fjac` including rejected trials.

**Oracles return the value and the derivative together** (`fdf : R → R × R`, `fjac : R^[I] → R^[I] × R^[I, I]`): this
is what automatic differentiation produces, and one call counts once. Rejected: separate `f` and `f'` arguments.

**Damped Newton for systems accepts the last trial.** Each step solves $J Δ = -F$ by LU and halves $Δ$ up to
`maxDamping` (default 10) times until $‖F‖$ decreases; if none decreases, the shortest trial is taken anyway, so the
residual can grow. This keeps the iteration moving instead of stopping at the first non-decreasing step; the docstring
warns about it. `maxDamping = 0` gives the undamped iteration that `newtonSystem_step` describes. The LU (`factor`,
`solve`) is shared with `LinearAlgebra/Internal/Impl/`; a pivot at most `machinePrec` times the largest entry is
reported as `singular`.

**Singularity thresholds for scalar Newton.** A step is refused when `|f' x| (1 + |x|) ≤ machinePrec |f x|`, i.e. when
it would dwarf `|x|`. A multiple root converges linearly and does not pass the relative step test; documented.

**Implementations are written for the proofs.** Loops recurse structurally on a `Nat` fuel and compare only through
the scalar helpers of `LinearAlgebra/Internal/Impl/Scalar.lean`, so that `Internal/Spec/` can unfold them into the
Mathlib-only recurrences of `Internal/Theory/` (`bisectStep`, `brentStep`, `newtonStep`). Brent's step is written so
that interpolation, secant and bisection all land inside the current bracket; the bracket invariant is then proved
once for every step, without following Brent's choice logic.

**Not built from the earlier plan.** A `SafeNewton` (Newton inside a bracket, falling back to bisection) and a
`SimplifiedNewton` with a frozen Jacobian for implicit ODE stages were planned and not built; the implicit ODE solvers
that needed the latter were removed. A matrix-free `newtonKrylov` (GMRES inner solves, Eisenstat–Walker forcing terms,
finite-difference Jacobian-vector products) was written as a skeleton and removed; its convergence theorem was kept
(below).

## What is proved, what is tested

Proved at `R := ℝ`, no `sorry` in the area (the axioms of the public theorems are pinned to `propext`,
`Classical.choice`, `Quot.sound` in `SciLeanTests/RootFinding.lean`):

- Brackets: `bisection_error_le` (a root within `(b - a) / 2^(iterations + 1)`, whatever the status),
  `bisection_converged`, `brent_converged` (within `xtol + rtol * |x|` of a root after `converged`; nothing after
  `maxIter`), `brent_noBracket_iff`. They assume a continuous `f` and `a ≤ b`.
- Newton: `newton_fx`, `newton_converged`, `newton_eq_iterate` (the textbook recurrence with the tolerances off),
  `newtonStep_quadratic` (one exact step squares the error near a simple root of a `C²` function; Taylor with Lagrange
  remainder).
- Systems: `newtonSystem_step` (with `maxDamping = 0` and invertible Jacobians, every step solves
  $J(x)(x' - x) = -F(x)$).
- `Theory.Roots.inexactNewton_local_convergence` (`Internal/Theory/NewtonKrylov.lean`): the Dembo–Eisenstat–Steihaug
  local convergence of inexact Newton methods, proved, used by no solver yet.

Not stated: convergence of the open methods from a given start (they may diverge), a convergence rate for Brent,
Newton–Kantorovich, that a nonsingular Jacobian always factors.

Tested only (`SciLeanTests/RootFinding.lean`): `Float` behaviour, rounding and `NaN`; `√2` by every scalar method, roots
at an endpoint, `noBracket`, divergence from a bad start, the circle–line system, against SciPy `brentq`, `newton` and
`fsolve` (`SciLeanTests/reference/plan_values.py`). Benchmarks `roots.{bisection,brent,secant,newton,system}` in
`SciLeanTests/bench/problems/`.

## Open

- A matrix-free Newton–Krylov solver on a general state `X`, built on `LinearAlgebra.gmres` and the proved
  inexact-Newton theorem.
- A safeguarded Newton with a bracket (the planned `SafeNewton`) as the default when a derivative is available.
- Rounding statements: the decisions of these methods are floating-point comparisons, so a bound conditional on a
  finite result says little; no Rounding category is planned for the area yet. The natural categories are convergence
  and the sensitivity of a root to the function.
- `newtonSystem` stays at `R^[I]` (dense Jacobian, LU); a general `X` needs a Jacobian representation.
