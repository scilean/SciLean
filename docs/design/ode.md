# ODE solvers: design

Explicit Runge–Kutta solvers for initial value problems `x' = f(t, x)`, `x(t0) = x0`, on a general state type `X`:
one-step, fixed-step, adaptive, dense output, events, and final-state and in-place forms. The design shared by all
areas (layout, Impl/Spec/Theory split, the scalar `R` and the state mixins) is in [overview.md](overview.md).

## What the area offers

The umbrella `SciLean/ODE.lean` has the table "you need / use"; `SciLean/ODE/Basic.lean` has the functions,
`SciLean/ODE/Types.lean` the options and results, `SciLean/ODE/ErrorNorm.lean` the error norms, and
`SciLean/ODE/Spec.lean` the guarantees.

- **One step:** `step`, `stepError` (embedded estimate or step doubling) and `errorNorm`, the acceptance measure.
- **Methods** (`Method`): `euler`, `midpoint`, `heun`, `ralston`, `heunEuler` (2(1), embedded), `rk4`, `dopri5`
  (SciPy's RK45), `tsit5`, and `custom tableau order`. Explicit only.
- **Fixed step:** `solveFixed` (default `rk4`), equal steps without error control.
- **Adaptive:** `solve` (default `dopri5`), error per step controlled by `Config.rtol`/`atol`.
- **Dense output:** `Result.eval`, cubic Hermite on the accepted points and their derivatives `dxs`.
- **Events:** `solveUntil` stops where `g t x` changes sign, located by Brent on the step's interpolant.
- **Final state, `O(state)` memory:** `solveFinal`, `solveFixedFinal`, `solveUntilFinal` return a `FinalResult`
  (no arrays).
- **In place:** `solveFinalInPlace`, `solveFixedFinalInPlace`, `solveUntilFinalInPlace` take `f t x dx`, which
  writes the derivative into a solver-owned buffer; the steps allocate no state-sized buffer.
- **Results:** `Result` (`t`, `x`, `ts`, `xs`, `dxs`, `status`, `steps`, `evals`) and `FinalResult`; `Status` is
  `success`, `event`, `maxSteps`, `stepTooSmall`, `nonFinite`. Failures are statuses, never exceptions.

The state is any `X` with `[AddGroupOps X] [SMul R X] [Axpy R X]`: `R^[I]`, products, `R^[I, J]`, nested tensors,
`Complex64^[I]` with real time. The final-state and in-place solvers add `[CopyInto X]`, the fixed-step solvers
`[RNorm X R]` (for the `NaN` test of the final state). Examples: `SciLeanExamples/Usage.lean` (Lotka–Volterra, the
1D heat equation by the method of lines) and `SciLeanExamples/UsageGeneral.lean` (a product state, a complex
Schrödinger model).

## Decisions

**The problem is plain arguments.** Every solver takes `(f, t0, t1, x0)`, then `method`, `cfg`, `errNorm`. There is
no `ODEProblem` structure and no `Problem / Algorithm / Solution` triple: with one problem form a structure adds a
name and nothing else. `t1 < t0` integrates backwards.

**Tableaus are data in the scalar type.** `Tableau R s` holds `a : R^[s, s]`, `b c : R^[s]` and
`bHat : Option (R^[s])`, built once from literals (`SciLean/ODE/Internal/Impl/Tableau.lean`), as the quadrature
rules are. A user method is `Method.custom` with a tableau, so new methods need no new code. `step` reads only
`a i j` with `j < i`, so a custom tableau is explicit whatever its other entries hold (`step_eq` says so).
Rejected: tableaus over `ℚ` converted at run time. The coefficients are only needed at `ℝ` in the proofs, where
the rational literals are exact; a second representation would need its own conversion lemmas.

**One method type, a closed list plus `custom`.** `Method.stages`, `order` and `tableau` are matches. The order of
a custom tableau is given by the user, because the adaptive controller and step doubling need it.

**Error estimate: embedded pair, else step doubling.** With `bHat` the estimate is `h ∑ (bᵢ − b̂ᵢ) kᵢ` and the
controller exponent is `−1/p`. Without it, the adaptive solvers use step doubling, factor `2ᵖ/(2ᵖ − 1)` and
exponent `−1/(p + 1)`; this costs `3s − 2` calls per attempt, documented on `Method`. So every method, including
`rk4` and custom tableaus, can run adaptively.

**SciPy's controller and initial step.** The step factor is `clamp (0.9 · err^(−1/q)) 0.2 10`, at most `1` after
a rejection (`SciLean/ODE/Internal/Impl/Control.lean`); the initial step is SciPy's `select_initial_step`
(Hairer's algorithm, two extra calls). `minStep` is tested on the controller's `|h|` before the last step is
shortened to end exactly at `t1`; `maxStep` caps every step including the first. The reason is comparability:
`dopri5` reproduces RK45's accepted and rejected counts and `nfev` (`2 + 6 · attempts`) on the test problems, so
a difference against SciPy is a bug, not a tuning question. Rejected for now: a PI controller (Hairer–Wanner IV.2);
it would break that parity, and no problem has needed it.

**FSAL by a run-time check.** `dopri5` and `tsit5` reuse the last stage as the next first stage. Whether a tableau
has the FSAL shape is an exact test of its entries (`fsalReady`), not a trusted flag, so the Spec can read the
shape off the check. Custom tableaus do not get FSAL. Stage 0 is also shared across retries and by the first half
step of step doubling.

**The error norm is an argument.** `ErrorNorm R X` (`eval rtol atol x xNew e : R`, accept when `≤ 1`) is the
trailing argument of the adaptive and event solvers, with the instance-search default `ErrorNorm.Default`.
`ErrorNorm.wrms` (component-wise weighted RMS, SciPy's norm) is the default on states with flat storage
(`HasFlatRepr`); `ErrorNorm.normwise` (`rnorm e / (atol + rtol · max (rnorm x) (rnorm xNew))`) works for any
`RNorm` state and must be passed explicitly, e.g. at `Complex64^[I]`. The tolerances are arguments of `eval`,
not fields of the norm, so `Config` is plain data and other solvers can share a norm. Rejected: a norm-wise
default for states without flat storage. It silently changes the meaning of the tolerances (a factor `√n`
against `wrms`) and overflows above about `1e154`; a compile error that asks for a norm is better. Rejected: a
norm field in `Config`, which would make `Config` depend on `X`.

**One loop per solver family, generic in an observer.** `fixedLoop` (`Impl/Fixed.lean`) and `adaptiveLoop`
(`Impl/Adaptive.lean`) are written once, in place, and take an observer of accepted steps: the unit observer for
the final-state solvers, `fixedStore` (push `t`, `x`, `dx`) for the storing ones. The state path does not depend
on the observer, which is what the `…Final_eq` theorems use. Events are one more argument of the same adaptive
loop (`EventStep`, `noEvent`), checked in the acceptance branch after the observer; another stop rule is a new
check, not a new loop.

**In place is the primitive; pure forms are defined from it.** Only the in-place final-state solvers have an
implementation. `solveFinal` is `solveFinalInPlace (fun t x _ => f t x)`, so `solveFinalInPlace_eq` and its
siblings are definitional. The pure `step`, `solveFixed`, `solve` and `solveUntil` need no `CopyInto`: they run
the same kernels with `Impl.ODE.copyByValue`, which shares the state and lets the first write copy. Buffers (one
per stage, the stage argument, the error estimate, one more for step doubling) are allocated once and threaded
uniquely. Rejected: an out-of-place right-hand side only. Measured on the heat equation (`n = 2001`), allocation
dominates: the out-of-place solver is 1.6–3.7 times slower, and the storing solver allocates 5 state-sized
buffers per RK4 step against 0 for the in-place final-state one. For small states the pure forms are fast (about
4 times faster than `solve_ivp` on the Lotka–Volterra problem) and stay the default.

**Fixed-step grid from the index.** The node is `t0 + n h`, computed from `n`, not accumulated, so the last node
is exactly `t1`.

**`dxs` and `evals`.** `dxs` is `f` at the stored points: the first stage when `c₀ = 0`, else one extra call.
Calls made only to fill `dxs` are not counted in `evals`, so `evals` is the same for the storing and final-state
forms (and `steps · stages` for fixed steps). Storage is one `Array X` entry per accepted point; a packed growable
buffer would need a growable tensor, which NumLean does not have.

**Dense output is cubic Hermite.** `Result.eval` interpolates `(tᵢ, xᵢ, dxsᵢ)` on the step found by a
direction-aware binary search, so backward runs work and the end pieces extend beyond the nodes. It needs no
method-specific stage data and has a proved error bound. Rejected for now: the 4th-order continuous extension of
`dopri5`. It is more accurate, and event times would gain from it (the Hermite interpolant is third order), but it
is method-specific and would need stored stages.

**Events.** `g` is evaluated at the ends of each accepted step; a sign change is located by
`Impl.Roots.brent` on `τ ↦ g τ (hermite … τ)`, and the located point becomes the last entry. End derivatives come
from the stages when possible, otherwise one counted call each. Brackets compare `|g|` with machine precision
times the scale of `g`, not with a bare constant. Limits (missed double crossings, restarting at an event) are in
the docstring of `solveUntil`.

**Statements at `ℝ`, implementation generic.** The Impl is generic in `[RealModelOps R Rs]`; the Spec proves that
the Impl at `ℝ` computes the Theory recurrence (`rkStages`, `rkStep` in `Internal/Theory/RungeKutta.lean`, Mathlib
only), so the Theory bounds hold for the code at `ℝ`. Floating-point accuracy is measured in tests, not proved.
The Spec is at a generic `X` in three levels (see "How to read the statements" in `SciLean/ODE/Spec.lean`):
structure with no laws, formulas with module laws, error bounds in `RNorm.rnorm` as a continuous seminorm.

## What is proved

All public theorems in `SciLean/ODE/Spec.lean` are proved; `grep -rn sorry SciLean/ODE*` finds nothing.

- One step: `step_eq`, the closed forms `step_euler` … `step_heunEuler`, `step_polynomial` (exactness on
  polynomials), `Method.quadrature_conditions` (`∑ bᵢ cᵢ^(k−1) = 1/k` up to the order, for all named methods but
  `tsit5`).
- Fixed steps: `solveFixed_eq_iterate`, `solveFixed_sizes`, and `solveFixed_error_le`, the discrete Grönwall bound
  `C (e^{Λ(t1−t0)} − 1)/Λ · hᵖ` with `Λ = Method.incrementLipschitz L`, the Lipschitz constant of the increment (not
  the `L` of `f`), via `iterate_error_le` (`Internal/Theory/Gronwall.lean`, a direct induction; Mathlib's
  `discrete_gronwall` gives a weaker `n δ exp(nq)`).
- Adaptive: `solve_accepted` (every accepted step is a `step` and passed the error test), `solve_ts_strictMono`,
  `solve_success_end`, `solve_sizes`, and `solve_error_le` (the global error is at most the sum of the true local
  errors of the accepted steps weighted by `e^{Λ(t1 − tᵢ₊₁)}`, by the variable-step `chain_error_le`).
- Dense output: `solve_eval_node`, `solve_eval_error_le` (the end errors, plus `h (4/27) L` times their sum, plus
  `h⁴/384 · M₄`). The remainder is proved by Cauchy's form with Rolle and a norming functional
  (`Internal/Theory/Hermite.lean`), not an integral Peano kernel: the bound is the same and needs no integration.
- Agreement: `solveFixedFinal_eq`, `solveFinal_eq`, `solveUntilFinal_eq`, and the three `…InPlace_eq` (at any `R`).

Not proved, by design of the statements:

- The local error `C h^{p+1}` is a hypothesis (`hloc`) of `solveFixed_error_le`; deriving it from smoothness and
  the full order conditions needs Butcher series. Only the quadrature conditions are proved.
- `tsit5`'s coefficients are 17-digit decimals that satisfy the order conditions only approximately; it has no
  coefficient theorem and is tested (observed order 5).
- `solve_error_le` holds for any error norm, so it does not say the local errors are within the tolerances; the
  tolerances bound the estimate, not the error. Convergence as the tolerances go to zero is not stated.

Tested (`SciLeanTests/ODE.lean`, `SciLeanTests/ODEGeneral.lean`): one step of every method against closed formulas,
observed orders, convergence tables, bitwise agreement of storing, final-state and in-place forms, `dopri5` against
SciPy `solve_ivp` (errors, accepted and rejected counts, `evals`), dense output against the exact solution and
against the bound, events, memory of the in-place path independent of the step count (`testHeatMemory`), and the
general states (product, nested tensor, `Complex64^[I]` with `normwise`). Benchmarks against SciPy RK45 are the
`ode.explicit*` problems in `SciLeanTests/bench/problems/`.

## Open

**Stiff and implicit solvers.** Not present: the explicit methods are stable on a stiff problem only with tiny
steps (the heat equation at `n = 2001` needs about 5000 `dopri5` steps for `t1 = 1e-3`). An API skeleton for
implicit solvers and Newton–Krylov existed with `sorry` bodies and was removed; what remains is the proved
`inexactNewton_local_convergence` (`SciLean/RootFinding/Internal/Theory/NewtonKrylov.lean`) and the
finite-difference `Derivatives.jvp` / `jvpInPlace` (`SciLean/FiniteDifferences/Derivatives.lean`). Ideas worth
keeping:

- Problem form `M x' = f(t, x)` with a constant, invertible, matrix-free mass operator (identity, an SPD FEM mass
  matrix, a lumped one). DAEs (singular `M`) and fully implicit `F(t, x, x') = 0` are a separate problem.
- A separate entry point and method type (`ImplicitMethod`), not new constructors of `Method`: θ-method (backward
  Euler, Crank–Nicolson, with Rannacher startup), SDIRK2 (L-stable, `γ = 1 − 1/√2`), stiffly accurate ESDIRK3(2)
  and 4(3) as tableau data, variable-step BDF1–2 (step ratio `< 1 + √2` for zero stability). Radau IIA,
  Rosenbrock, variable-order BDF and IMEX later; keep the method type open.
- `M` and the Jacobian live only in a **stage-solver oracle** passed as an argument, not in a config: it solves
  `W δ = r` with `W = M − hγ J` frozen at `(t, x)`, split into `applyMass` / `jacobian` / `factor` / `solve` so a
  Jacobian is kept across steps while Newton converges fast and one factorization serves all stages. Adapters:
  `dense` (LU on states with `HasFlatRepr`) and `krylov` (GMRES with a JVP, matrix-free; the only option for
  `Complex64^[I]`). A downstream FEM code plugs its own oracle.
- Stage equations by simplified Newton (Hairer–Wanner IV.8) with rate `Θ = ‖Δₖ‖/‖Δₖ₋₁‖`, divergence and
  slow-convergence tests; a Newton or oracle failure rejects the attempt and shrinks `h`.
- Error estimates: step doubling for the θ family; for DIRK the filtered embedded estimate `W⁻¹ ∑ (bᵢ − b̂ᵢ) gᵢ`,
  which needs no `M⁻¹` and damps stiff components; for BDF the predictor–corrector difference (Milne). The same
  `ErrorNorm`, the same controller with a dead zone that keeps `h` (and the factorization) for small ratios.
- The same final-state and in-place forms as the explicit area, since the target states are large.
- The theorem worth having: the stage residual bound `‖z − zs‖ ≤ ‖M⁻¹‖ r / (1 − |hγ| L ‖M⁻¹‖)`, where the
  Newton tolerance meets the ODE tolerance.

**Other open items.**

- Local error order from smoothness (Butcher series) and a certified `tsit5` tableau.
- Convergence of `solve` as the tolerances go to zero.
- A higher-order continuous extension for dense output and event location (`dopri5`'s order-4 one).
- Forward sensitivities of the solution with respect to parameters, as an augmented ODE.
- Small per-step allocations remain on the in-place path (layout and shape objects of NumLean), though no
  state-sized buffer is allocated per step.
