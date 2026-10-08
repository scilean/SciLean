# SciLeanReborn: implement the ODE area

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-08. **Start only after the fill plan (`ai/notes/scilean_reborn_fill_plan.md`,
PR #3) is merged into `master`.** It runs in parallel with the linear algebra plan (`ai/notes/scilean_reborn_linalg_plan.md`). Both append to the same
places (root imports, `Examples.lean`, test registration, `plan_values.py`, `README.md`,
`design.md`, `comparison.json` and its generated files): keep additions local to the area's own entries so that the second PR merges with small conflicts, and do not treat
timings measured while the other plan runs as final.

The fill plan's Phase 5 wrote the ODE public API as a skeleton and Tomáš reviewed it on
2026-10-08: `SciLeanReborn/ODE/Basic.lean` (`Tableau`, `Method`, `Config`, `Status`, `Result`,
`FinalResult`) and `SciLeanReborn/ODE.lean` (`step`, `stepError`, `errorNorm`, `solve`,
`solveFixed`, `Result.eval`, `solveUntil`, the final-state solvers and their in-place variants,
and the specification theorems). Every body and proof is `sorry`, except the pure final-state
solvers, which are defined from the in-place ones. This plan implements and proves it. **The
base files are the contract**: signatures, defaults and docstrings do not change; a needed change
is a decision for Tomáš.

## Conventions

- The fill plan's **Layout** and **What every phase delivers** sections apply unchanged, with
  `<Ns>` = `ODE`: `ODE/Theory/` Mathlib only, `ODE/Impl/` NumLean generic in
  `[RealModelOps R Rs]`, `ODE/Spec/` connecting them at `ℝ`, base entry points delegate in one
  line, proof tags as in the base file, tests against SciPy `solve_ivp` reference values, the
  comparison table, Findings, and the general exit criterion.
- **Import exception.** `ODE/Basic.lean` imports the data-only `ODE/Impl/Tableau.lean` (which
  imports only `SciLeanReborn.Basic`): the one exception to the Basic → Impl order, because
  `Method.tableau` lives in the base types file.
- **One loop per solver family.** Implement each adaptive and fixed-step loop once, in place
  and generic in what it records about accepted steps (nothing, for the final-state solvers;
  the arrays, for the storing ones). Then the `…Final_eq` theorems are about one loop with two
  observers, and the `…InPlace_eq` theorems are definitional, as the base file already makes
  them.
- **In place means unique buffers.** The in-place solvers allocate their stage buffers, stage
  argument and error buffer once and thread them uniquely through the loop; stage combinations
  use in-place updates on those buffers. No allocation per step in the final-state in-place path
  (checked by a test on a large state, see Phase 5).
- **Exact arithmetic at `ℝ`.** Spec proves that the Impl at `ℝ` is the Theory recurrence, so
  `step_eq`, the iterate theorems and the Grönwall bounds hold for the implementation at `ℝ`.
  Float accuracy (observed orders, errors against SciPy) is measured in tests and recorded in
  Findings.
- Event location reuses `Impl.Roots.brent`; dense output is the cubic Hermite interpolant the
  base docstring fixes.
- **GAP(N18): no bare tolerances in guards.** NumLean cannot yet provide machine precision times
  a scale to generic code (design §12, N18, high priority). Until it does, tests keep the exact
  comparisons (`req`, the ℝ behaviour of the future fix), and every test that guards a division
  or a breakdown (step-size or error ratios, controller denominators, zero error norms, root
  brackets) carries `-- GAP(N18): <the scale it should use>`, e.g. `|err| ≤ machinePrec · ‖x‖`.
  Never compare with a bare constant like `1e-12`. Tests that are correct as exact (point
  identity, empty interval, exact node hit) are not marked. A new gap starts at N19. The area is
  refactored around the field after NumLean adds it. Phase 1 had no such test.
- **Where Phase 1 left the shared pieces** (later phases build on them, not around them).
  `Impl/Vec.lean`: `axpy`, `copyInto` (one NumLean call each, GAP(N7)/N8). `Impl/Step.lean`:
  `stages` (the in-place stage kernel, with a start index `i0` so FSAL can pass stage 0 as
  given), `combine`, `stepWith` (allocates the stage buffers once and reuses the scratch buffer
  as the destination of the combination), `step`. `Impl/Error.lean`: `stepErrorEmbedded`,
  `stepErrorDoubling`, `stepError`, `errorNorm`. `Theory/RungeKutta.lean`: `rkStages`,
  `rkIncrement`, `rkStep`. `Spec/Step.lean` states `step_eq` and the other base theorems for
  `Impl.ODE.step`, because the Spec files cannot import `ODE.lean`; the base theorem is the
  one-term delegation. The `for_all_fast` sum lemmas (`rcoNatLoop_add_sum`,
  `forAllIn'_add_sum`) are local copies in `Spec/Step.lean`, so that ODE does not import the
  Quadrature Spec.

## Phase 1: Tableaux and the single step [done]

**Done.** Everything below is implemented and proved without `sorry`; the eight Phase 1
theorems (`step_eq`, `step_euler`, `step_midpoint`, `step_heun`, `step_ralston`,
`step_heunEuler`, `step_polynomial`, `Method.quadrature_conditions`) depend only on `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms` audits under `guard_msgs` in
`SciLeanRebornTests/ODE.lean`). Settled:

- `Method.tableau` is a match with one arm per constructor over the docstringed tables in
  `ODE/Impl/Tableau.lean`; rationals are integer quotients, the `tsit5` decimals are 17-digit
  literals (GAP(N4)). `step` is `Impl.ODE.step`, built on the in-place `stages` kernel (GAP(N7),
  N8, and N11 for the flat copy of `a`). `stepError` uses `b − bHat` when the tableau has `bHat`
  and otherwise step doubling with factor `2ᵖ/(2ᵖ−1)` (`p = method.order`, so `16/15` for `rk4`;
  a `custom` tableau without `bHat` needs order ≥ 1). `errorNorm` is one pass, `0` for `nI = 0`.
- Theory: `rkStages` (well-founded recursion on the stage index, reads only `a i j` with `j < i`)
  with `rkStages_eq`, `rkStages_unique`; `rkIncrement_zero`, `rkIncrement_zero_of_sum_eq_one`, `rkStep_zero`,
  `rkStep_one`, `rkStep_two`; `rk_quadrature_pow` and `rkStep_polynomial`.
- Spec: `stages_eq` (including the `i0` form FSAL needs), `stepWith_eq_rkStep`,
  `step_eq_rkStep`, and the coefficient lemmas at ℝ in `Spec/Tableau.lean` for euler, midpoint,
  heun, ralston, heunEuler, rk4, dopri5 (none for `tsit5`, as below). The coefficients enter
  `stageArg_eq_theory` as a plain function `a` with `ha : a = fun i j => tab.a[i, j]`
  (GAP(N14), elaboration timeout).
- Tests (`SciLeanRebornTests/ODE.lean`): `testTableaux`, `testVec`, `testStep` (all nine
  methods against closed formulas or an independent reference loop), `testStepError`,
  `testErrorNorm`, `testStepErrorScaling`, `testObservedOrder` (every observed order within
  ±0.15 of the expected one, on `x' = −x` and `x' = cos t`; the expected order on `cos t` is the
  quadrature order of `(b, c)`). Tolerance 1e-14 for one-step comparisons (largest observed
  difference ≈ 2e-16). Measured figures are in the test docstrings.

Original text:

Impl: `Method.tableau` for every method (`euler`, `midpoint`, `heun`, `ralston`, `heunEuler`,
`rk4`, `dopri5`, `tsit5`, `custom`) as `R^[…]` data built from literals; `step`, `stepError`
(embedded pairs, and step doubling for `rk4`), `errorNorm`. Theory: the explicit Runge–Kutta
step as a recurrence on the stages, consistency, polynomial exactness. Spec: `step_eq`,
`step_euler`, `step_midpoint`, `step_heun`, `step_ralston`, `step_heunEuler`,
`step_polynomial`, `Method.quadrature_conditions`.

`tsit5` gets no order guarantee in this plan (Tomáš, 2026-10-08): it stays excluded from
`Method.quadrature_conditions`, as the base file states, and no theorem about its coefficients is
added. Its decimal coefficients are only tested (observed order 5). A certified treatment, like
the Gauss–Legendre rule's, is later work.

Tests: one step of each method against the hand-computed formula; observed order of each
method on `x' = -x` and `x' = cos t`.

## Phase 2: Fixed-step solvers

Impl: the fixed-step loop, in place, with the two observers: `solveFixedFinalInPlace` and
`solveFixed`. Theory: the discrete Grönwall argument for a Lipschitz increment. Spec:
`solveFixed_eq_iterate`, `solveFixed_sizes`, `solveFixedFinalInPlace_eq`,
`solveFixedFinal_eq`, `solveFixed_error_le` (`Proof: planned`, with the explicit constant the
base file states).

Tests: convergence tables (error against step count) for every method on problems with known
solutions; agreement of the storing and final-state solvers to the bit.

## Phase 3: Adaptive solver

Impl: the adaptive loop, in place, with the two observers: initial step choice, acceptance by
`errorNorm`, the step-size controller and its clamps, shortening the last step to `t1`, FSAL for
`dopri5` and `tsit5`, step doubling for `rk4`, `maxSteps` and `minStep`, the `evals` count as the
docstring defines it, backward integration. Spec: `solve_accepted`, `solve_success_end`,
`solve_ts_strictMono`, `solve_sizes`, `solveFinalInPlace_eq`, `solveFinal_eq`,
`solve_error_le` (`Proof: planned`, Grönwall over the accepted steps). `solve_tendsto` stays
`Proof: hard`.

Tests: Lotka–Volterra, the Van der Pol oscillator at a non-stiff parameter, and a problem with a
known solution, against SciPy `solve_ivp` (`RK45`, and `DOP853` as a high-accuracy reference)
at matching tolerances: errors, accepted and rejected step counts, `evals`.

## Phase 4: Dense output and events

Impl: `Result.eval` (cubic Hermite on the accepted interval, the extension rules of the
docstring), `solveUntil` and the in-place final-state event solver (sign change test, Brent on
the Hermite interpolant, the located point as the last entry). Theory: the Hermite interpolation
error (Peano kernel). Spec: `solve_eval_node`, `solve_eval_error_le` (`Proof: planned`),
`solveUntilFinalInPlace_eq`, `solveUntilFinal_eq`.

Tests: a bouncing ball or projectile with a known impact time; dense output against the exact
solution between nodes.

## Phase 5: Large states, examples and benchmarks

The final-state in-place path on a large state: the method-of-lines heat equation in 1D (a
few thousand unknowns), with an in-place right-hand side; a test that the solver's memory does
not grow with the number of steps. Examples in `Examples.lean` for each entry point.
Benchmarks against SciPy `solve_ivp` on the Phase 3 problems and the heat equation
(`SciLeanRebornTests/bench/problems/`), timings in Findings. The comparison table rows for the
ODE area set to `done`. README status for the ODE area.

## Findings

- Phase 1. Embedded-pair local error rates (`stepError` against the true local error):
  heunEuler 2.000, dopri5 5.029, tsit5 5.026, BS3 `custom` 2.922. Step-doubling estimate over
  the true local error at `h = 0.02`: euler 1.0067, midpoint/heun/ralston 1.0025, rk4 1.0006.
  Observed orders on `x' = −x` and `x' = cos t` lie in 0.9989–5.0852 (ralston 2.998 on `cos t`;
  `tsit5` 5.08 on `x' = −x`). The `tsit5` digits are copied from the step's goal, not re-checked
  against OrdinaryDiffEq.jl; they agree with an independently typed copy within tolerance.
  Not measured: whether `axpy`/`copyInto` and the stage kernel really run in place on unique
  buffers (only the results are tested; the allocation test is Phase 5).
