# SciLeanReborn: implement the ODE area

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Phases 1–5 are done; what is left of the ODE area is `solve_tendsto` (`Proof: hard`) and the rows of
`comparison.json` outside this plan (`ode.stiff`, multistep and the rest).

Written 2026-10-08. **Start only after the fill plan (`ai/notes/scilean_reborn_fill_plan.md`,
PR #3) is merged into `master`.** It runs in parallel with the linear algebra plan (`ai/notes/scilean_reborn_linalg_plan.md`). Both append to the same
places (root imports, `Examples.lean`, test registration, `plan_values.py`, `README.md`,
`design.md`, `comparison.json` and its generated files): keep additions local to the area's own entries so that the second PR merges with small conflicts, and do not treat
timings measured while the other plan runs as final.

The fill plan's Phase 5 wrote the ODE public API as a skeleton and Tomáš reviewed it on
2026-10-08: `SciLeanReborn/ODE/Types.lean` (`Tableau`, `Method`, `Config`, `Status`, `Result`,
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
- **Where Phase 2 left the shared pieces.** `Impl/Fixed.lean`: the single in-place loop with an
  observer (`fixedLoop`), whose final-state and storing instances are the pattern for the
  adaptive loop of Phase 3. `Impl/Step.lean` also has `addCombination`. `Spec/Fixed.lean` proves
  that the loop state is the observer-independent iterate of `step`. Phase 3 reuses
  `Theory/Lipschitz.lean` (`rkStep_lipschitz`, `rkIncrementLipschitz`; the constant is the same
  `Method.incrementLipschitz`, and the step bound needs `0 ≤ h` and `h L ≤ 1`, matching the
  `hh` hypothesis of `solve_error_le`). `iterate_error_le` (`Theory/Gronwall.lean`) covers only
  equal steps, with one `q` and one `δ`; `solve_error_le` has variable steps `tᵢ₊₁ − tᵢ` and a
  sum of per-step local errors weighted by `exp(Λ(t1 − tᵢ₊₁))`, so Phase 3 needs a variable-step
  Grönwall lemma (per-step `qₖ`, `δₖ`) added to `Theory/Gronwall.lean`. In a Spec proof, state a local constant with
  `generalize`, not `set` (GAP(N14)).
- **Where Phase 3 left the shared pieces** (Phase 4 builds on them, not around them).
  `Impl/Adaptive.lean`: `adaptiveLoop` (structural recursion on the fuel; generic in the attempt
  kernel with its scratch, and in an observer with `fixedLoop`'s signature, called with the
  step's start point, state and stages before the state is overwritten). Its acceptance branch,
  `rle err 1`, is the single place for the event test: the observer has already seen the step
  there, and the state is replaced only after it. `adaptiveRun` chooses the initial step,
  `adaptiveSolve` allocates the buffers and returns `AdaptiveEnd` (result, observer state, `ks`,
  the `fresh` flag). `solveFinalInPlace` uses the unit observer, `solve` uses `fixedStore`.
  `Impl/Attempt.lean`: `attemptEmbedded`, `attemptDoubling`; `Impl/Control.lean`: `isFsal`,
  `Controller`, `stepFactor`, `capStep`, `stepDir`, `initialStep`. `Spec/Attempt.lean`: the
  contracts `attemptEmbedded_contract` and `attemptDoubling_contract` (candidate `= step`, estimate
  `= stepError`, stage 0 kept, FSAL post-condition). `Spec/Adaptive.lean`: observer independence
  (`adaptiveLoop_record`), the invariant principle `adaptiveLoop_inv`, and the induction
  principles `LoopPreserves`/`adaptiveLoop_induct` and `LoopPreservesUntil`/
  `adaptiveLoop_induct_until` (a separate predicate for the end state), with the examples
  `StoreChain` (`AcceptedChain`) and `TimeChain`. A Phase 4 event test adds a stopping branch
  there; a stop inside the loop needs a new `LoopPreservesUntil` case, not a new induction.
  `Theory/Gronwall.lean` has the variable-step `chain_error_le` and `chain_error_le_times`.

- **Where Phase 4 left the shared pieces** (Phase 5 builds on them, not around them).
  `Impl/Adaptive.lean`: the loop, `adaptiveRun` and `adaptiveSolve` take an event check (a constant
  `check : ε → R → R^[I] → R → R^[I] → Vector (R^[I]) s → EventStep R (R^[I]) ε`) and an event
  state; `noEvent` is the check that always continues. `solveWith` and `solveFinalInPlaceWith`
  are the two wrappers (the storing body and the unit-observer body); `solve` and
  `solveFinalInPlace` are their `noEvent ()` instances, `solveUntil` and `solveUntilFinalInPlace`
  (`Impl/Event.lean`) their `eventCheck` instances. A Phase 5 variant with another stop rule is a new
  check, not a new loop. `Impl/Dense.lean`: `hermite`, `findStep`, `Result.eval`. `Spec/Adaptive.lean`
  has the `LoopPreserves` stop clause and `solve_dxs` (`StoreDxs`); `Spec/Dense.lean` the dense
  output theorems; `Spec/Event.lean` `solveUntilFinal_eq`. `Theory/Hermite.lean` has the
  interpolant and its error bounds (Mathlib only).

- **Where Phase 5 left the shared pieces** (for later areas, e.g. `ode.stiff`). `Examples.lean`
  (`## ODE`) has the pure final-state and one-step examples and the heat equation; its heat
  examples are functions of `n`, never closed constants (the test executable imports `Examples`).
  `SciLeanRebornTests/Main.lean`'s `main` takes `List String` and hands `--ode-heat-memory`
  arguments to `heatMemoryProbe`: a measurement that needs a fresh process goes there. Run-time
  allocations are counted as page faults, not with `IO.getNumHeartbeats` (design §8, the note on counting allocations). A benchmark
  row may have several problem files, `<row id>.<problem>.json`, and `id` is the file stem.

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

## Phase 2: Fixed-step solvers [done]

**Done.** Everything below is implemented and proved without `sorry`; the five Phase 2 base
theorems (`solveFixed_eq_iterate`, `solveFixed_sizes`, `solveFixedFinal_eq`,
`solveFixed_error_le`, and `solveFixedFinalInPlace_eq`, still `rfl`) depend only on `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms` audits under `guard_msgs` in
`SciLeanRebornTests/ODE.lean`). `solveFixed`, `solveFixedFinalInPlace` and the five proofs in
`ODE.lean` are one-term delegations; signatures, docstrings and `ODE/Basic.lean` are unchanged.
Settled:

- Impl (`ODE/Impl/Fixed.lean`): one in-place `fixedLoop` (structural recursion on the fuel; the
  node `tₙ = t0 + n*h` is computed from `n`, not accumulated; the observer sees node, state and
  stages before the state is overwritten; buffers threaded uniquely). `solveFixedFinalInPlace`
  uses the unit observer, allocates the buffers once and consumes `x0`; `t` is `t0` for
  `steps = 0` and else exactly `t1`; `evals = steps * stages`. `solveFixed` uses the named
  observer `fixedStore`; `dxs` comes from the first stage when `firstStageIsDerivative` and else
  from one extra `f` call that is not counted in `evals`; the end node is pushed after the loop.
  `Impl.ODE.addCombination` (in `Impl/Step.lean`) is `combine` without the leading `copyInto`
  (same axpys, same order).
- Theory: `Theory/Lipschitz.lean` has `rkIncrementLipschitz a b L` (the body of
  `Method.incrementLipschitz`; `incrementLipschitz` unfolds to it by `rfl` once the tableau
  entries are written as `fun (i j : Fin method.stages) => method.tableau.a[i, j]`),
  `rkStages_lipschitz`, `rkIncrement_lipschitz`, `rkStep_lipschitz` (`rkStep` is
  `(1 + hΛ)`-Lipschitz for `0 ≤ h` and `h L ≤ 1`, the hypothesis `hhL` that `rkStages_lipschitz` and `rkIncrement_lipschitz` also need), over a general normed space. `Theory/Gronwall.lean` has
  `geom_sum_one_add_le_exp` and `iterate_error_le` (`‖Nat.rec (y 0) Φ n − y n‖ ≤ δ/q · (exp(nq) − 1)`
  from the recursion `e(k+1) ≤ (1+q)·e k + δ`), proved directly, not through Mathlib's
  `discrete_gronwall`.
- Spec (`ODE/Spec/Fixed.lean`, imports only `Impl/Fixed` and `Spec/Step`): `fixedLoop_fst_record`
  (general `R`), `fixedLoop_step_eq`, `fixedLoop_fst_eq` (the `Nat.rec` iterate; independent of
  the observer), `solveFixedFinal_eq`, the storing invariant `fixedLoop_fixedStore` (the `dxs`
  values are not tracked, only their count), `solveFixed_sizes`, `solveFixed_eq_iterate`,
  `solveFixed_error_le` (the base statement with the constant `rkIncrementLipschitz …`; `_hy` is
  unused; the case `h = 0` is covered, every step being the identity). Proof with the local
  constant `Λ`: `generalize hΛdef : rkIncrementLipschitz _ _ L = Λ`, not `set` (GAP(N14),
  timeout).
- Tests: `testSolveFixed` (steps = 0, backward integration, the `c₀ ≠ 0` derivative path, exact
  `==`), `testFixedConvergence` (all nine methods on P1 `x' = −x` on [0, 1], P2 the harmonic
  oscillator on [0, 5], P3 `x' = −2 t x²` on [0, 2]; `N, 2N, 4N, 8N` steps; `solveFixed.x` equals
  `solveFixedFinal.x` bitwise; errors strictly decrease; three observed orders within `tol` of
  `Method.order`, `tol = 0.2` except `dopri5`/P3 0.4, `tsit5`/P1 0.4, `tsit5`/P3 0.45),
  `testLotkaVolterraRK4` (`Examples.lotkaVolterraRK4`, now computable, against SciPy DOP853 at
  `rtol = atol = 1e-13` from `plan_values.py`, error below `1e-6`). The Lotka–Volterra order
  between 1500 and 3000 steps is pre-asymptotic (3.38), so that step is only required to lie in
  [3.2, 4.2] and order 4 ± 0.2 is checked between 6000 and 12000 steps. Measured tables are in
  the test docstrings.
- Not done here: the comparison-table rows and the allocation test (Phase 5). No new GAP.

Original text:

Impl: the fixed-step loop, in place, with the two observers: `solveFixedFinalInPlace` and
`solveFixed`. Theory: the discrete Grönwall argument for a Lipschitz increment. Spec:
`solveFixed_eq_iterate`, `solveFixed_sizes`, `solveFixedFinalInPlace_eq`,
`solveFixedFinal_eq`, `solveFixed_error_le` (`Proof: planned`, with the explicit constant the
base file states).

Tests: convergence tables (error against step count) for every method on problems with known
solutions; agreement of the storing and final-state solvers to the bit.

## Phase 3: Adaptive solver [done]

**Done.** Everything below is implemented and proved without `sorry`, except `solve_tendsto`
(`Proof: hard`, a direct `sorry` in the base file, see Findings). The proved base theorems
`solveFinal_eq`, `solve_sizes`, `solve_success_end`, `solve_accepted`, `solve_ts_strictMono`,
`solve_error_le` and `solveFinalInPlace_eq` depend only on `propext`, `Classical.choice`,
`Quot.sound` (`#print axioms` audits under `guard_msgs` in `SciLeanRebornTests/ODE.lean`). `solve`,
`solveFinalInPlace` and the proofs in `ODE.lean` are one-term delegations; signatures, docstrings
and `ODE/Basic.lean` are unchanged.

Modules: `ODE/Impl/Control.lean` (FSAL check, controller, cap, direction, initial step),
`ODE/Impl/Attempt.lean` (embedded and step-doubling attempt kernels), `ODE/Impl/Adaptive.lean`
(`adaptiveLoop`, `adaptiveRun`, `adaptiveSolve`, `solveFinalInPlace`, `solve`),
`ODE/Spec/Control.lean` (positivity of the controller), `ODE/Spec/Attempt.lean` (kernels compute
`step` and `stepError`), `ODE/Spec/Adaptive.lean` (the induction principles and the seven
theorems), and the variable-step lemma `chain_error_le` in `ODE/Theory/Gronwall.lean`.

Settled:

- FSAL for `dopri5` and `tsit5` is behind the run-time check `fsalReady` (exact `req` tests of
  `c₀`, `c_{s-1}`, `b_{s-1}` and the last row of `a` against `b`); `isFsal` is that check and the
  method being `dopri5` or `tsit5`. There is no theorem about `tsit5` coefficients; the Spec only
  reads the shape off the run-time check (`fsalReady_spec`).
- The initial step is SciPy's `select_initial_step`, with Hairer's constants kept. The exact
  `d1 = d2 = 0` test is marked GAP(N18).
- The zero error norm test in `stepFactor` is marked GAP(N18).
- `minStep` is checked on the controller's `|h|` before the step is shortened; `maxStep` caps the
  initial step and every step.
- The `evals` rule is the one in `Impl/Adaptive.lean`'s module docstring; `dopri5` gives
  `2 + 6 (accepted + rejected)`, SciPy RK45's `nfev`.
- Stage 0 is shared across retries and by the first half step of step doubling.
- The `dxs` rule: the first stage when it is `f t x`, else one uncounted extra call; the FSAL end
  point's derivative is the last stage taken at `t + h ≈ t1`.
- Observer independence is a general-`R` theorem; the Spec theorems at ℝ use `req_real` and
  `rle_real`.
- `solve_error_le` is proved in two theorems: `solve_error_le_of_lipschitz` (abstract rate
  `Λ ≥ 0`) and the base statement. One theorem with `generalize` timed out on heartbeats.
- Tests: `testControl`, `testAttempt`, `testSolveFinal` (an independent reference loop, bitwise),
  `testSolve`, `testSolveSciPy` (against SciPy 1.16.2 `solve_ivp`).
- Not done here: `solve_tendsto`, the comparison-table rows and benchmarks (Phase 5). The GAP(N18)
  sites are in `Impl/Control.lean`; no new GAP number.

Original text:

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

## Phase 4: Dense output and events [done]

**Done.** Everything below is implemented and proved without `sorry`. The proved base theorems
`solve_eval_node`, `solve_eval_error_le`, `solveUntilFinalInPlace_eq` and `solveUntilFinal_eq`
depend only on `propext`, `Classical.choice`, `Quot.sound` (`#print axioms` audits under
`guard_msgs` in `SciLeanRebornTests/ODE.lean`); `solveUntilFinalInPlace_eq` keeps its Phase 2
proof, which needs no loop. In `ODE.lean` the only `sorry` left is `solve_tendsto`. `Result.eval`,
`solveUntil`, `solveUntilFinalInPlace` and the proofs are one-term delegations; signatures,
docstrings and `ODE/Basic.lean` are unchanged.

Modules: `ODE/Theory/Hermite.lean` (the interpolant, basis bounds, the remainder),
`ODE/Impl/Dense.lean` (`hermite`, `findStep`, `Result.eval`), `ODE/Impl/Event.lean`
(`eventCheck`, `solveUntil`, `solveUntilFinalInPlace`), `ODE/Impl/Adaptive.lean` (the event hook:
`EventStep`, `noEvent`, `solveWith`, `solveFinalInPlaceWith`), `ODE/Spec/Dense.lean`
(`hermite_eq`, `findStep_spec`, `eval_eq_hermite`, `eval_node`, `solve_eval_node`,
`solve_eval_error_le`), `ODE/Spec/Event.lean` (`solveUntilFinal_eq` and the `_of_ne/_of_eq`
lemmas), and `solve_dxs` in `ODE/Spec/Adaptive.lean`.

Settled:

- Hermite form: the cubic on `[a, b]` in the basis of `s = (t − a)/(b − a)`:
  `h00 = (1 + 2s)(1 − s)²`, `h01 = s²(3 − 2s)`, `h10 = s(1 − s)²`, `h11 = s²(s − 1)`, with the
  derivative terms scaled by `h = b − a`. `Impl.hermite` uses the factored basis and fills one result
  buffer by `axpy`; it has no guard on `h = 0` (the docstring says why).
- `findStep` is a direction-aware binary search (structural recursion on fuel): the largest
  `i ≤ n − 2` with `dir·tᵢ ≤ dir·t`, and `0` before the first node, so backward runs work and the
  two end pieces extend beyond the nodes. `Result.eval` is `0` with no points and `x₀` with one.
  At a shared node both neighbouring pieces give the stored state.
- Event hook: the check is called in the single acceptance branch of `adaptiveLoop`, after
  `record` and `steps + 1` and before the FSAL swap and the `last` test, as
  `check ev t x (if last then t1 else t + h) xNew ks` (the stages of the attempt). `.stop tE xE n`
  returns status `.event`, `evals + n` and `fresh := false`; `.continue ev'` is the old code.
  The end point's `dx` rule is unchanged, so after a stop it is one uncounted `f tE xE`.
- The event state is `g` at the current point. A sign change is `g_prev ≠ 0` and
  `g_prev · g_new ≤ 0` (exact tests, GAP(N18) in `Impl/Event.lean`; an exact zero at `tNew` is
  located at `tNew`).
- Derivative and `evals` rule of the location: the end derivatives of the step's Hermite
  interpolant are `ks[0]` when stage 0 is reused and `ks[s − 1]` for an FSAL method; otherwise one
  counted call of `f` each, into a new buffer; the count is added to `evals`. The check allocates
  only at an event.
- The event time is Brent (`Impl.Roots.brent`, the default `Roots.Config`: `xtol = 0`,
  `rtol = 1e-12`, `maxIter = 100`) on `τ ↦ g τ (hermite … τ)` over `[t, tNew]`; the state is the
  interpolant at that time, and the located point is the last entry of `ts`, `xs` and `dxs`.
- Remainder: the proof of the Hermite error `M₄/24 (t − a)²(b − t)²` goes through Cauchy's
  remainder (generalized Rolle with double zeros and a norming functional), not an integral Peano
  kernel. The bound is the same, because the kernel has one sign, and no integration is needed.
- `solve_dxs`: the `dxs` of `solve` are `f` at the stored points. It is proved with a separate
  predicate `StoreDxs` beside `StoreChain` (a new conjunct would have changed the statements of
  `adaptiveRun_storeChain` and `adaptiveSolve_storeChain`); `solve_eval_error_le` needs it.
- `Examples.lotkaVolterraEvent` has the threshold 9, not 10: the predators peak at 9.32 on
  `[0, 15]` and `u₁ − 10` never fires (SciPy agrees).
- Tests: `testEval`, `testEvalError` (dense output against the exact solution and against the
  theorem's bound), `testSolveUntil` (bouncing ball, `ln 2`, backward runs, equality with `solve`
  when no event, `evals` against a reference loop, Lotka–Volterra against SciPy).
- GAP: the exact zero test of the bracket (`req gPrev 0`) is GAP(N18); no new GAP number.

Original text:

Impl: `Result.eval` (cubic Hermite on the accepted interval, the extension rules of the
docstring), `solveUntil` and the in-place final-state event solver (sign change test, Brent on
the Hermite interpolant, the located point as the last entry). Theory: the Hermite interpolation
error (Peano kernel). Spec: `solve_eval_node`, `solve_eval_error_le` (`Proof: planned`),
`solveUntilFinalInPlace_eq`, `solveUntilFinal_eq`.

Tests: a bouncing ball or projectile with a known impact time; dense output against the exact
solution between nodes.

## Phase 5: Large states, examples and benchmarks [done]

**Done.** Documentation, examples, tests and benchmarks only: no definition or theorem of the
ODE area changed (the memory test found nothing to fix), and `ODE/Basic.lean` and `ODE.lean` are
untouched. In `ODE.lean` the only `sorry` left is `solve_tendsto`.

Added:

- `Examples.lean` (`## ODE`): the pure final-state and one-step entry points on Lotka–Volterra
  (`lotkaVolterraFinal`, `lotkaVolterraRK4Final`, `lotkaVolterraEventFinal`, `lotkaVolterraStep`,
  `lotkaVolterraStepError`, `lotkaVolterraErrorNorm`) and the heat equation by the method of lines
  with an in-place right-hand side (`heatRhs`, `heatInit`, `heat`, `heatFixed`, `heatUntil`), with
  Smoke `example`s. Tests: `testExamples` (bitwise against the storing examples' `.final`, SciPy
  `rk_step`), `testHeat` (`n = 2001`; `heatRhs` bitwise against `Tensor.ofFn`, the exact
  semi-discrete solution, the event root, bitwise against the out-of-place and storing solvers,
  RK45's counts) and `testHeatMemory` (memory and buffer allocation, child processes).
- Benchmarks: `bench/problems/ode.explicit.json` (Lotka–Volterra), `ode.explicit.vdp.json`,
  `ode.explicit.decay.json`, `ode.explicit.heat.json`; catalogue entries in `Bench.lean` and
  `bench/run_scipy.py` (SciPy `RK45`); timings in Findings.
- The comparison rows `ode.explicit`, `ode.fixed`, `ode.step-control`, `ode.dense` and `ode.events`
  are `done` (`ode.fixed`'s note on `solveFixedFinalInPlace` now says what `testHeatMemory`
  measured); README status, `design.md` §5.5 and §8, and the root module table are updated.

Settled:

- The heat examples are functions of `n` (and `t1`), not closed constants: `Examples` is imported by
  the test executable, and a closed constant with a few thousand unknowns would be computed when
  that executable starts. `heatUntil m t1` has `n = 2m + 1` nodes, so that the middle node (index
  `m`, `x = 1/2`) has its index proof without a hypothesis. The right-hand side writes `du` element
  by element (`Tensor.set` in a `for_all_fast` loop), reads only `u` and allocates nothing on a
  unique `du`.
- Test sizes: a step of the final-state solver costs about `1 ms` at `n = 2001` and the system is
  stiff (`4/Δx² = 1.6e7`), so `testHeat` uses `t1 = 1e-5` (30 accepted steps, 7 rejected, `evals`
  224, `0.1 s` for the whole test); `t1 = 1e-4` takes 465 steps. `heatUntil` is tested at `n = 51`,
  because at `n = 2001` the event at `t ≈ 0.14` would need about `7·10⁵` steps. `heatFixed` uses
  100 RK4 steps (`h · 4/Δx² = 1.6 ≤ 2.78`); 20 steps blow up, as the stability condition says.
- Memory and allocation test (`testHeatMemory`, `Main.lean` hands the `--ode-heat-memory`
  arguments to a child process of the test executable): every measurement runs in a fresh child,
  because in-process measurements are masked (memory freed by an earlier run hides growth). Memory
  is `VmHWM` after `5` is written to `/proc/self/clear_refs`, minus `VmRSS` before; the bound is
  8 states plus 8 MiB, and the `N` and `10N` runs must agree within the slack. Buffers are page
  faults with `MIMALLOC_DISALLOW_ARENA_ALLOC=1 MIMALLOC_ALLOW_THP=0` (calibrated: `258.25` faults
  per `1 MiB` buffer), per step as the difference of `2m` and `m` steps after a warm-up. Positive
  controls: the storing `solveFixed` with the out-of-place `heatOut` grows by `65544 kB` (at least
  half of `steps·n·16` bytes is asserted) and allocates `5.00` buffers per step (within `0.1`).
  The test fails with a message naming the files it needs if `/proc` cannot be used.
- Multi-problem benchmark naming: a row may have several problem files, `<row id>.json` and
  `<row id>.<problem>.json`, and `id` is the file stem (`bench/README.md`); the Lean and SciPy
  runners print the stem. `dopri5` is the only method in the catalogue (it is RK45), so `evals`
  and `nfev` are comparable.
- Impl fix from the memory test: none. No new GAP.

Original text:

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
- Phase 2. Fixed-step convergence: the observed orders of all nine methods on P1–P3 agree with
  `Method.order` within 0.2, except the three pre-asymptotic rows above (`dopri5`/P3,
  `tsit5`/P1, `tsit5`/P3). Lotka–Volterra RK4 on [0, 15] from (10, 5): error against DOP853
  (SciPy 1.16.2, `rtol = atol = 1e-13`, `u(15) = (0.7137513780977714, 0.07540779624079567)`,
  good to about `1e-12`) is 2.9e-7 at 750 steps, 3.2e-7 at 1500; observed order 3.38 (1500→3000),
  3.77 (3000→6000), 3.90 (6000→12000). The 1500-step run is pre-asymptotic (confirmed against
  numpy RK4, Radau and LSODA).
- Phase 3. Measured against SciPy 1.16.2 `solve_ivp` (`testSolveSciPy`), rows
  `RK45 accepted/rejected/nfev; RK23 accepted/rejected/nfev`: LV `[0,15]` `1e-8`: 406/20/2558;
  5338/0/16016. LV defaults: 56/22/470; 170/27/593. LV backward `[15,0]` `1e-8`: 398/18/2498;
  5172/0/15518. VdP `μ = 1` `[0,20]` defaults: 52/20/434; 130/37/503. VdP `rtol = 1e-6`,
  `atol = 1e-9`: 176/63/1436; 1320/41/4085. `x' = −2tx²` `[0,2]` defaults: 8/1/56; 11/1/38; at
  `rtol = 1e-8`, `atol = 1e-10`: 32/3/212; 336/5/1025. `dopri5` reproduces RK45's accepted
  count, rejected count and `evals` exactly on all seven rows, and `bsMethod` RK23's
  (`evals = nfev + accepted − 1`, since the `custom` tableau is not FSAL). Final states differ from
  SciPy's by at most 1.5e-11 (VdP defaults; at most 6e-13 elsewhere). Errors against DOP853 or the
  exact solution, in units of `atol + rtol · max|ref|`: `dopri5` 0.6–185 (185 on LV defaults),
  `tsit5` 0.4–22, `rk4` (doubling) 1–513, `heunEuler` 0.6–8.4 (236274 steps at LV `1e-8`). The
  initial step agrees with `select_initial_step` bitwise on VdP and the backward case, to 1 ulp on
  LV.
- Phase 3, GAP(N18) sites (both in `Impl/Control.lean`; `design.md` §12 is not changed here, N18 is
  defined by the linalg plan): the `err = 0` test in `stepFactor` (should be
  `err ≤ machinePrec`) and the `d1 = 0 ∧ d2 = 0` test in `initialStep` (`max d1 d2 ≤ machinePrec`).
- Phase 4. Dense output against the exact solution at 11 points per step (`testEvalError`),
  maximum errors 9.7e-4 (`x' = −x`, defaults), 3.3e-7 (`rtol = atol = 1e-8`), 4.0e-3 and 2.9e-7
  (oscillator), 2.6e-3 and 4.3e-7; the ratio to the `solve_eval_error_le` bound (`L = 1`,
  `M₄ = max|y⁗|`) is 0.95–0.9993, so the bound is nearly attained. It is compared only where the
  bound is at least 1e-9; below that, in the first tiny steps, it is at the rounding level (slack
  1e-13). `eval` at every node is bitwise the stored state (36 runs, 233055 nodes);
  `lotkaVolterraAt` differs from DOP853 (`1e-13`) by 1.3e-7 at `t = 7.5`.
- Phase 4. Event times: the bouncing ball (three bounces, restarted from height 0) has time errors
  ≤ 1.8e-14, height ≤ 3.6e-15, velocity ≤ 6.4e-14 (a quadratic is reproduced exactly by the cubic).
  `x' = −x` against `ln 2`: 1.9e-4 to 2.4e-3 at the defaults for `dopri5`, `tsit5`, `rk4`,
  `heunEuler`, ≤ 3.3e-7 at `rtol = 1e-8`. Backward runs agree with `−ln 3` and `−π/2` within
  tolerance. Lotka–Volterra `u₁ = 9`: DOP853 at `1e-13` gives `t = 0.1399393840096231`, ours after 2
  steps `0.142195` (`|dt| = 2.3e-3`, state error 4.8e-2, about the time error times `|u₀'| ≈ 21`),
  SciPy's RK45 at the defaults `0.13971068247238316` (error 2.3e-4 after the same 2 steps). SciPy's
  RK45 dense output is of order 4 and the cubic Hermite interpolant of order 3, so for a coarse step
  the located time is worse than SciPy's; a higher-order continuous extension (`dopri5`'s) would
  close it.
- Phase 4, GAP: the exact bracket test `g tᵢ ≠ 0` in `Impl/Event.lean` is GAP(N18) (should compare
  with `machinePrec` times the scale of `g`); `design.md` §12 is not changed.
- Phase 4, questions for Tomáš (not changes): (a) Should `Result.eval` get the order-4 continuous
  extension of `dopri5` (as SciPy), at the cost of storing extra stage data per step? The base
  docstring says cubic Hermite, so this would change the contract. (b) `solveUntil` stops at the
  first sign change; an exact zero at the start (`g t0 x0 = 0`) never fires until `g` leaves zero
  and changes sign again, as with SciPy.
- Phase 5. Benchmarks (`lake exe scileanbench`, `python3 SciLeanRebornTests/bench/run_scipy.py`,
  SciPy 1.16.2 `solve_ivp(method='RK45')`, dopri5 on the Lean side, Float, one machine, 18 logical
  CPUs). **Not final**: `uptime` showed a load average of 6.6 → 5.9 (the other plans were
  running), and the heat row moved by a factor 2–3 between invocations. Median seconds per call
  (minimum in brackets), `evals` / `nfev`, error against the reference. The error is the max-norm
  distance of the final state from DOP853 at `1e-13` for the first three rows, and for the heat
  row the absolute error of the middle node `x_mid` alone against the exact semi-discrete value
  (the benchmark's output; the max-norm figures are in the next Finding):

  | problem | repetitions | Lean median (min) | SciPy median (min) | evals Lean / SciPy | error Lean / SciPy |
  | --- | --- | --- | --- | --- | --- |
  | `ode.explicit` (Lotka–Volterra, `1e-8`) | 100 | 8.5e-3 (7.4e-3) | 3.8e-2 (3.0e-2) | 2558 / 2558 | 1.44e-7 / 1.44e-7 |
  | `ode.explicit.vdp` (`μ = 1`, `1e-6`, `1e-9`) | 300 | 5.1e-3 (3.9e-3) | 2.1e-2 (2.0e-2) | 1436 / 1436 | 8.46e-6 / 8.46e-6 |
  | `ode.explicit.decay` (`1e-8`, `1e-10`) | 2000 | 6.2e-4 (5.6e-4) | 2.5e-3 (1.9e-3) | 212 / 212 | 1.16e-9 / 1.16e-9 |
  | `ode.explicit.heat` (`n = 2001`, `t1 = 1e-3`) | 3 | 1.10 (1.09) | 1.14 (1.12) | 33776 / 33776 | 4.0e-8 / 4.7e-8 |

  On the three small problems the storing `ODE.solve` is about 4 times faster than SciPy's
  `solve_ivp` (per-step Python overhead against compiled code), with the same steps and the same
  counts. On the heat problem the two are equal, because there SciPy's cost is vectorized numpy on
  `2001` elements (about `33 µs` per evaluation of `f`, all costs included, in both). The accuracy
  of the three small rows is that of Phase 3 (errors against DOP853 agree to 7 digits).
- Phase 5. Heat equation (`testHeat`, `n = 2001`, `rtol = 1e-6`, `atol = 1e-9`). Maximum error over
  all nodes against the exact semi-discrete solution `e^{−λ₁ t} sin πx + ½ e^{−λ₃ t} sin 3πx`:
  1.44e-7 at `t1 = 1e-5` (RK45: 1.33e-7), 1.00e-7 at `t1 = 1e-3` (RK45: 1.18e-7, 4822 accepted
  steps; the Lean figure was measured once with a temporary max-norm error in the runner, not kept).
  The error of the middle node alone, the benchmark's `x_mid`, at `t1 = 1e-3` is 4.0e-8 (RK45:
  4.7e-8); RK4 with 100 steps at `t1 = 1e-5`: 1.3e-15 (rounding level). Counts: 30 accepted, 7
  rejected, `evals` 224 at `t1 = 1e-5` and `evals` 33776 at `t1 = 1e-3`, equal to RK45's `nfev` (so
  `dopri5` reproduces RK45's step sequence on a 2001-dimensional state, as on the Phase 3 rows); at
  `t1 = 1e-5` the middle value differs from RK45's by 4.0e-9 (sums of the stages in a different
  order, amplified by the stiff modes). The step is limited by stability
  (`h ≲ 3.3 / λmax ≈ 2·10⁻⁷`): `t1 = 1e-4` takes 465 accepted steps. The event `u_mid = 1/4` at `n = 51`: 448 steps, time error against the root of
  `e^{−λ₁ t} − ½ e^{−λ₃ t} = 1/4` (`Roots.brent` at `Float`) 5.2e-8, RK45's event time has error
  3.5e-8 with the same 448 accepted steps.
- Phase 5. Memory and allocation (`testHeatMemory`, heat equation, child processes, `/proc`; closing
  the Phase 1 "not measured" item). The final-state in-place path runs in place on unique buffers:
  peak growth `2048 kB` for RK4 with 1000 and 10⁴ steps and Dormand–Prince with 464 and 4812 steps
  at `n = 4000` (116–308 kB without huge pages), against `65544 kB` for the storing `solveFixed`
  with the out-of-place right-hand side. `IO.getNumHeartbeats` does not count arrays or
  `FloatArray`s of any size (they come from `lean_alloc_object`, a plain `mi_malloc`), so buffers
  are counted as page faults with mimalloc's arenas off (`258.25` faults per `1 MiB` buffer): `0`
  buffers per RK4 step and per accepted or rejected attempt (at most one fault of noise, below
  `0.001` buffers), `5.00` per storing step. So `axpy`, `copyInto`, the stage kernel and the buffer
  swaps run in place; no Impl change was needed. Small allocations, printed not asserted: `99` per
  RK4 step, `286` per accepted and `283` per rejected Dormand–Prince attempt, `96` per storing step;
  six of them per `axpy`/`copyInto` (a `Layout` constructor in `Impl/Vec.lean` and five shape and
  stride objects in NumLean's kernels). The observer, the attempt kernel and the event check stay
  closures with boxed float arguments in the specialized loops. The `testHeatMemory` run adds
  2.4–4.0 s (under load) to the run of `lake exe scileantests`, `testHeat` about `0.1 s`.
- Phase 5. In-place against out-of-place on the heat benchmark (Q6). One temporary runner entry
  (`ODE.solveFinal` with a `Tensor.ofFn` right-hand side, not kept), same problem, same machine
  under load, five invocations: in place 0.60–1.54 s, out of place 2.02–4.30 s per call (minimum
  of 3), a factor 1.6–3.7 within an invocation; same `evals` and the same error to all printed
  digits. The out-of-place right-hand side allocates one state-sized tensor per `f` call, which is
  what the `5.00` buffers per step above measure for the storing solver.
- Phase 5, GAP: none used or added. The standing sites are GAP(N7)/(N8) (`axpy`, `copyInto` are
  one NumLean call each, `Impl/Vec.lean`; the per-call `Layout` constructor above is theirs) and
  the three GAP(N18) sites of Phases 3 and 4 (`stepFactor`, `initialStep`, the event bracket);
  `design.md` §12 is not changed.
- Phase 5, questions for Tomáš (not changes): (a) `testHeatMemory` reads `/proc/self/status`,
  `/proc/self/stat` and `/proc/self/clear_refs` and sets mimalloc environment variables, so it is
  Linux-only and fails (with a message) where `/proc` is missing. Should it skip with a notice
  instead, if another platform is ever tested? (b) Q6: the benchmark says an in-place right-hand
  side is worth 2–4 times at `n = 2001`, and the base API already has the in-place entry points;
  is the pure `solveFinal` (defined from `solveFinalInPlace` with an ignored `dx`) enough for
  small states, as the plan has it? (c) The remaining small allocations (`99` per RK4 step) are
  NumLean's per-call shape objects and boxed floats in closures: not state-sized, so left, but they
  are a NumLean gap if a kernel without them is wanted. (d) The heat problem is stiff, so the
  explicit solver takes `~5000` steps for `t1 = 1e-3` on a smooth solution; the `ode.stiff` row
  (implicit methods with a Jacobian oracle, as decided in the skeleton) is the next area, not
  this plan.

- Phase 3, questions for Tomáš (not changes):
  (a) Step doubling needs one buffer more (`aux`) than the `solveFinalInPlace` docstring lists.
  (b) At `Float`, a step below the resolution of `t` (SciPy's 10-ulp `min_step`) is not detected,
  because the docstring defines `.stepTooSmall` by `cfg.minStep` only; such a run stalls until
  `maxSteps`. The N18 fix could give it a `machinePrec · |t|` floor.
  (c) A `NaN` error norm is rejected until `maxSteps` (N5).
  (d) `solve_tendsto` stays a direct `sorry` in the base file (`Proof: hard`): its statement is
  about `solve` and has no Theory form.
