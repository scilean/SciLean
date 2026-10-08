# SciLeanReborn: fill in the thin API (Theory / Impl / Spec)

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Rewritten 2026-10-06. The first version of this plan (seven phases of "layout, signatures,
specs, theorem statements") ran to completion and produced PR #1: 166 files, 30 000 lines,
unreviewable. It was closed unmerged; its branch `plan/scilean-reborn-api-plan` is a quarry for
signatures and theorem statements, nothing more. The public API was then written by hand as a
thin skeleton, PR #2 (`api/thin-proposal`, ~1 000 lines, every body and proof `sorry`): four
base files, one per area, each with one `Config`, one `Status`, one `Result`, entry points with
natural arguments, and theorems at `R := ℝ`.

**Start only after PR #2 is approved and merged into `master`.** Review comments on PR #2 may
change names and signatures; this plan refers to the base files as merged. This plan does not
change the public API: it fills it in. Any change to a base file's types or signatures is a
decision for Tomáš (stop the run with a `decision`).

The layout follows the FMM architecture plan (`FastMultipoleMethod/ai/notes/fmm_architecture_plan.md`):
a human-readable public surface that delegates everything, **implementation-independent theory**
under `<Area>/Theory/` (Mathlib only), the **executable implementation** under `<Area>/Impl/`
(NumLean), and **conformance proofs** under `<Area>/Spec/` (the implementation satisfies the
theory, at `ℝ`). FMM has one area and puts the three directories at the top level; here they
are grouped by area, because an area is the unit of review and of the dependency graph.

`ai/notes/design.md` is still the reference for the algorithms themselves (§5 per-area choices,
§6 how areas use each other, §8 performance rules, §12 NumLean gaps). Its §2.1 layout, §4 core
abstractions (`Algorithm`, `Iteration`, `Retcode`, `Stats`, `Tol`, oracles, traces) and §4.5
problem/algorithm/options pattern are **superseded** by the base files: there is no shared solver
vocabulary, and an area's `Config`/`Status`/`Result` are the only option and result types.

## Layout

```
SciLeanReborn.lean                     root; imports Basic and the area files (not Examples)
SciLeanReborn/Basic.lean               scalar conventions: ℝ as a NumLean scalar, literals, ValueSpace
SciLeanReborn/<Area>.lean              the area's entry points and theorems: the public API
SciLeanReborn/<Area>/Basic.lean        the area's Config, Status, Result (imported by Impl and Spec)
SciLeanReborn/<Area>/Theory/*.lean     mathematics on Mathlib types; imports neither NumLean nor Impl
SciLeanReborn/<Area>/Impl/*.lean       NumLean implementation, generic in [RealModelOps R Rs]
SciLeanReborn/<Area>/Spec/*.lean       Impl ↔ Theory at ℝ; proves the statements the base file exports
SciLeanReborn/LinearAlgebra/Impl/      dense LU, tridiagonal solve: an area of its own, used by the
                                       Impl of other areas (Theory/Spec when it gets a public API);
                                       `Impl/Scalar.lean` holds the shared scalar comparison helpers
                                       `rle`/`rlt`/`rabs`/`rmax`/`rmin`
SciLeanReborn/LinearAlgebra/Spec/      the at-ℝ facts about the shared kernels that other areas' Spec
                                       use: scalar helpers (`Spec/Scalar.lean`) and the dense LU
                                       (`Spec/LU.lean`: `factor_spec`, `solveLower_spec`,
                                       `solveUpper_spec`, `mulVec_solve`) and the tridiagonal solves
                                       (`Spec/Tridiagonal.lean`: `solve_spec`, `solveCyclic_spec`,
                                       dominance ⇒ success)
SciLeanReborn/Examples.lean            usage at Float; built explicitly, not imported by the root
SciLeanRebornTests/<Area>.lean         runtime tests against SciPy reference values
```

Areas: `RootFinding` (namespace `Roots`), `Quadrature` (`Quad`), `Interpolation` (`Interp`),
`Optimization` (`Optim`), `ODE` (`ODE`; skeleton only, no Impl/Theory/Spec yet). Dependency order within an area: `Basic` → `<Area>/Basic` →
`<Area>/Impl`, `<Area>/Theory` → `<Area>/Spec` → `<Area>.lean` → root. `Theory` and `Impl` are
independent of each other. `Spec` may import both. An area's `Impl` may import another area's
`Impl` (quadrature uses root finding for Gauss nodes; several use `LinearAlgebra/Impl`), never
its base file. Nothing imports `Examples`.

**The base file delegates everything.** Each entry point is a `def` whose body is one call of its
`Impl` function (`def brent … := Impl.Roots.brent f a b cfg`). It is not an `abbrev`, so users,
`simp` and goal displays see only the base names and never the `Impl` namespace (review of PR #3).
A `Spec` statement about `Impl.Roots.brent` still proves the base theorem as a single term,
because the base `def` unfolds definitionally. Do not add `@[simp]`/`@[reducible]` to base entry
points. Each base theorem's proof is one application of a `Spec` theorem (for a
statement about a base function) or of a `Theory` theorem (for pure mathematics such as
`newtonStep_quadratic`, `gdStep_rate`, `integral_univ_eq_transformed`). The base file contains no
other definitions and no proof longer than one line. Its docstrings are the documentation of the
library; keep them as they are unless they become wrong.

**Theory is Mathlib only.** Statements on `ℝ`, `Fin n → ℝ`, `EuclideanSpace`, `Polynomial ℝ`,
`Matrix`; recurrences as `noncomputable def`s (`bisectStep`, `newtonStep`, `brentStep`,
`gaussLegendreNodes`, `splineMoments`, …); theorems about them. No NumLean, no `Impl`, no
`sorry` outside theorems tagged `Proof: hard` (see below). Every `Theory/` directory is Mathlib only.

**Impl is NumLean.** Generic in `{R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]`, runs at
`Float`, follows design §8 (no allocation in inner loops, flat storage in hot loops, no generic
`≤` on scalars in hot loops: use the direct comparison ops; see the `GAP(N<k>)` notes). Impl
never states theorems. A missing NumLean API is a gap: a local workaround marked `GAP(N<k>)`,
recorded in `design.md` §12; NumLean itself is never changed from here.

**Spec connects them at ℝ.** The pattern per algorithm: (1) an abstraction lemma that the Impl
iterate at `ℝ` equals the Theory recurrence (`Impl.Roots.bisection ... = ...bisectStep^[k] ...`,
proved by unfolding the loop and NumLean's lawful tensor lemmas); (2) the base theorem, derived
from (1) and the Theory theorem. Spec may use `sorry` only in the same place Theory may.

**Proof tags.** Every theorem's docstring ends with `Proof: routine.`, `Proof: planned (<route in
one sentence>).` or `Proof: hard (<why it is still worth stating>).` A `Proof: hard` theorem in
`Theory/` may stay `sorry`; everything else is proved in the phase that introduces it. The base
file keeps the tag of the theorem it delegates to.

**Names.** `<Ns>` is `Roots`, `Quad`, `Interp`, `Optim` or `LinearAlgebra`. Impl declarations
live in `SciLeanReborn.Impl.<Ns>` and mirror the base names (`Impl.Roots.brent`,
`Impl.Quad.Rule.apply`, `Impl.Interp.Interp1D.eval`, `Impl.LinearAlgebra.LU.factor`). Theory
theorems and new Theory definitions live in `SciLeanReborn.Theory.<Ns>`. Spec theorems live in
`SciLeanReborn.Spec.<Ns>` under the base theorem's name. Definitions moved out of a base file
keep their full names, so the base file re-exports them by `public import`: the Mathlib-only
ones (`Roots.newtonStep`, `Optim.StrictUnimodalOn`) go to `<Area>/Theory/`; the ones typed on
NumLean tensors (`Optim.gdStep`, `Interp.Nodes`, `Vals`, `span`, `meshSize`, `sample`) go to
`<Area>/Spec/Defs.lean`, defined through a Mathlib-only Theory counterpart where one exists. A
base entry point is a `def` with its signature written out unchanged, e.g.
`def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R := Impl.Roots.brent f a b cfg`.
Its declaration header, attributes included (`@[inline]` on `findZero` and `interp1D`), is
identical to `083c748`, so the signature diff is empty; `findZero` is `brent f a b cfg`. A base theorem's proof is a single term. `LinearAlgebra/Impl`
reports failure with `Option`, because design §5.1's `Retcode` is superseded. The baseline for
the "no API change" diff is commit `083c748` (PR #2 as merged plus `b4957a9`).

## What every phase delivers

1. **Impl** of the area's algorithms with the signatures the base file already fixes, no `sorry`,
   plus whatever shared implementation it needs under `LinearAlgebra/Impl/`.
2. **Theory** definitions and theorems for every base theorem of the area, with proofs, except
   theorems tagged `Proof: hard`, which stay `sorry` and are listed in the phase's Findings.
3. **Spec** abstraction lemmas and the proofs the base file delegates to, no `sorry` except by
   delegation to a `Proof: hard` theorem.
4. **Base file**: every `sorry` replaced by a one-line delegation. Signatures, binders, types,
   defaults and docstrings unchanged; a needed change is a decision.
5. **Tests** in `SciLeanRebornTests/<Area>.lean`: each entry point on at least the examples of
   `Examples.lean`, compared with SciPy reference values from
   `SciLeanRebornTests/reference/plan_values.py` (extend the script; record the values and the
   SciPy version in the test file). Tolerances are documented per test. `lake exe scileantests`
   must pass.
6. **Comparison table**: in `comparison.json` set the status of the rows the phase implements
   to `done`, then run `python3 scripts/comparison_site.py` (regenerates `COMPARISON.md` and
   the static site `docs/index.html`; both are committed, never edited by hand). Add the rows'
   benchmark problems to `SciLeanRebornTests/bench/problems/<id>.json`, with the Lean runner
   (`lake exe scileanbench`) and the SciPy runner only; Julia and GSL runners and the generated
   `bench/results.md` are outside this plan (see the Benchmarks section of `COMPARISON.md`).
   Timings are recorded in Findings, never asserted by tests.
7. **Findings** under the phase's heading (the plan updater writes them): the `Proof: hard`
   theorems left `sorry` and why; every `GAP(N<k>)` used or added; measured Float accuracy
   (never a theorem); any place where the base API turned out awkward (a question for Tomáš,
   not a change).

Exit criterion of every phase: `lake build SciLeanReborn SciLeanRebornTests scileantests
SciLeanReborn.Examples` succeeds; `lake exe scileantests` passes; stop immediately if a build
starts compiling Mathlib; no warnings except `sorry` warnings on `Proof: hard` theorems and their
one-line delegations; the base files of the phase's area contain no `sorry`; no `Theory/`
module imports NumLean; every public declaration has a docstring; a theorem-dependency audit (`#print axioms`)
of the base theorems shows only standard axioms plus `sorryAx` from the listed hard theorems.
The gate also judges whether the Impl matches the base docstrings (the docstring is the contract:
stopping tests, status values, evaluation counts, defaults) and whether Theory states what the
base theorem needs at the right generality.

## Phase 0: Layout [done]

Set up the directories and the delegation pattern without changing the public API.

1. Split each `SciLeanReborn/<Area>.lean` into `<Area>/Basic.lean` (Config, Status, Result,
   their helper defs such as `Result.converged`, and the area's small inductives:
   `Quad.Interval`, `Interp.Method`, `Interp.BoundaryCondition`, `Optim.LineSearch`,
   `Optim.Method`) and `<Area>.lean` (entry points and theorems, as they are).
2. Create `<Area>/Impl/` with one module per entry point family, each function with its final
   signature and body `sorry`; turn every base entry point into a one-line `def` calling it. Create
   `LinearAlgebra/Impl/LU.lean` and `Tridiagonal.lean` with signatures (design §5.1, GAP(N9)).
3. Create `<Area>/Theory/` with the recurrences and specifications the base theorems mention
   (`newtonStep`, `gdStep`, `StrictUnimodalOn`, `Quad.Rule.apply`'s formula, `Interp.meshSize`,
   `Interp.span`, `Interp.sample`, …) moved out of the base files where they are Mathlib-only,
   re-exported from the base file so that the base statements read as before.
4. Create `<Area>/Spec/` with the base theorems restated about the `Impl` functions, `sorry`;
   turn every base theorem's proof into a one-line delegation.
5. `Examples.lean` is no longer imported by the root; it is a build target. `SciLeanRebornTests`
   imports it explicitly. `SciLeanRebornTests/<Area>.lean` scaffolds exist (empty).
6. `README.md`: the layout above and the delegation rule, in ten lines; a link to
   `COMPARISON.md`. `SciLeanRebornTests/bench/` scaffold: `problems/` (empty), `run_scipy.py`
   and `Bench.lean` reading the problem files, printing one JSON line per problem.

Exit criterion: the general one, where `sorry` is still allowed everywhere in Impl, Theory and
Spec (this is the only phase where it is); the base files contain only one-line `def`s, one-line proofs
and re-exports; `git diff` of the base files against the merged PR #2 shows no changed
signature, type, default or docstring.

**Done (gate passed).** All six items are delivered; the state the later phases start from:

- Per area `<Area>/Basic.lean` holds Config, Status, Result, `Result.converged` and the small
  inductives, moved verbatim. Impl modules (all bodies `by sorry`, except `interp1D`, whose body
  is the record `{ method, nodes := xs, values := ys }`; docstring of each ends "Implements
  `<Ns>.<name>`; its docstring is the contract."):
  `RootFinding/Impl/{Bracketing,Open,System}` (bisection, brent / secant, newton / newtonSystem),
  `Quadrature/Impl/{Rule,Gauss,ClenshawCurtis,Adaptive}`,
  `Interpolation/Impl/{Interp1D,Chebyshev,Interp2D}`,
  `Optimization/Impl/{Minimize,Newton,NelderMead,Scalar}`,
  `LinearAlgebra/Impl/{LU,Tridiagonal}` (`LU.factor`, `LU.solveLower`, `LU.solveUpper`,
  `LU.solve`, `Tridiagonal.solve`; failure by `Option`; GAP(N9) in design §12).
- Theory (Mathlib only): `RootFinding/Theory/Newton` (`newtonStep`, `newtonStep_quadratic`);
  `Quadrature/Theory/{Rule,ChangeOfVariables}` (`ruleApply`, `ruleComposite`,
  `integral_univ_eq_transformed` for a general `E`); `Interpolation/Theory/Mesh` (`span`,
  `meshSize` on `Fin n → ℝ`); `Optimization/Theory/{GradientDescent,Unimodal}` (`gdStep`,
  `gdStep_rate` on a general inner product space `E`; `Optim.StrictUnimodalOn`, moved verbatim and
  keeping its full name, as `Roots.newtonStep` does). Phases 1–4 add the
  rest of Theory; `newtonStep_quadratic`, `integral_univ_eq_transformed` and `gdStep_rate` are
  `Proof: planned`, not yet proved. `Theory/Mesh.lean` imports
  `Mathlib.Algebra.Order.Archimedean.Real.Basic` (`Mathlib.Data.Real.Archimedean` is deprecated).
- Spec: one theorem per base theorem, in `SciLeanReborn.Spec.<Ns>` under the base name, stated
  about the Impl functions at `ℝ`, body `sorry`, proof tag `routine` or `planned (...)`. Files:
  `RootFinding/Spec/{Bracketing,Open,System}`, `Quadrature/Spec/{Rule,Adaptive}`,
  `Interpolation/Spec/{Interp1D,Chebyshev,Interp2D}`, `Optimization/Spec/{Minimize,Newton,Scalar}`.
  Spec statements keep the base phrasing (`Nodes`/`Vals`, no `GetElem` inside arithmetic).
  `Interpolation/Spec/Defs.lean` holds `Nodes`, `Vals` (GAP(N14)), `sample`, and `span`,
  `meshSize` (bodies `Theory.Interp.span (Nodes xs) hn`, `Theory.Interp.meshSize (Nodes xs)`);
  `Optimization/Spec/Defs.lean` holds the tensor `Optim.gdStep` (body `Theory.Optim.gdStep f α x`).
  `Nodes` and `Vals` stay plain `def`s.
- Base files: `bisection`, `brent`, `findZero`, `secant`, `newton`, `newtonSystem`, `Rule.apply`,
  `composite`, `gaussLegendre`, `gaussKronrod`, `clenshawCurtis`, `trapezoid`, `simpson`,
  `integrate`, `integrateOn`, `interp1D`, `Interp1D.uniform`/`eval`/`deriv`/`integral`,
  `chebyshevNodes`, `Interp2D.eval`, `minimize`, `minimizeNewton`, `nelderMead`, `minimize1D`,
  `goldenSection` are `def`s calling Impl (changed after the PR #3 review, which asked that Impl not be exposed to users); every theorem is one term on the line after `:=`, e.g.
  `Spec.Roots.bisection_error_le f a b cfg hab hs hc`; no `sorry` in the base files. The only
  non-signature difference from `083c748` is that `minimizeNewton_step` carries
  `set_option linter.unusedVariables false in` (its existential `αs` is unused in the statement). Every moved definition is re-exported by `public import`.
- `gdStep_rate` and `integral_univ_eq_transformed` delegate directly to the Theory theorem at
  `E := ℝ^[I]` / `ℝ^[J]`: the NumLean instance path typechecks with no specializing lemma.
- Examples is imported by `SciLeanRebornTests/Smoke.lean`, not by the root. Empty scaffolds
  `SciLeanRebornTests/{RootFinding,Quadrature,Interpolation,Optimization}.lean`, each with
  `SciLeanRebornTests.<Ns>.run : IO Unit := pure ()`, are called from `Main.lean`; a phase
  fills its `run` and keeps the call.
- README has the Design section (layout, delegation rule, link to `COMPARISON.md`, link to this
  plan and `design.md`). The bench scaffold: `SciLeanRebornTests/bench/{README.md,run_scipy.py,
  problems/.gitkeep}` and `SciLeanRebornTests/Bench.lean` (`lake exe scileanbench [dir]`). The
  problem-file schema (required: `id`, `entry`, `function`, `args`, `config`, `output`,
  `reference`, `tol`, `repetitions`) and the output line (`id`, `runner`, `status` ok /
  unsupported / error, `median_s`, `min_s`, `evals`, `error`, `repetitions`; an unparsable
  problem file gives `error` plus a `message`) are in `bench/README.md`. Both runners have an
  empty catalogue keyed by (`entry`, `function`): a phase registers its entry points there. Their
  timing helpers (`time_runs`, `timeRuns`) have not been executed yet.

**Findings (Phase 0).** No `Proof: hard` theorems and no new GAP markers (GAP(N9) now points at
`LinearAlgebra/Impl/LU.lean` and `Tridiagonal.lean`). No API question for Tomáš arose. Loose
ends for the phases: a few Impl and Spec docstring lines exceed 100 columns (re-wrap when the
file is touched); `lake exe scileantests` ran only with the empty scaffolds, so the first real
test run is Phase 1.

## Phase 1: Root finding [done]

Design §5.2 for the algorithms. Base file: `bisection`, `brent`, `findZero`, `secant`,
`newton`, `newtonSystem`.

1. Impl: bisection; Brent–Dekker (inverse quadratic / secant / bisection with Brent's
   safeguards, as in `Roots.jl`); secant; Newton with the `fdf` oracle; damped Newton for systems
   with dense LU (`LinearAlgebra/Impl/LU.lean`: partial pivoting, `factor`, `solve`, singular
   pivot reported, flat storage) and backtracking on `‖F‖`. Status, evaluation counts and
   stopping tests exactly as the base docstrings say.
2. Theory: `bisectStep` and its bracket/width invariants; IVT root in a bracket; Brent step as
   a recurrence with its nested-bracket invariant; `newtonStep`, `newtonStep_quadratic` (Taylor
   with Lagrange remainder); the Newton system step `x - (DF x)⁻¹ F x` on `Matrix`.
3. Spec: `bisection_error_le`, `bisection_converged`, `brent_converged`, `brent_noBracket_iff`,
   `newton_fx`, `newton_eq_iterate`, `newton_converged`, `newtonSystem_step` (through
   `Tensor.matrixEquiv` and the LU correctness lemma `A *ᵥ solve A b = b`).
4. Tests: `√2` by every scalar method, a function with a root at an endpoint, a bracket without
   sign change (`noBracket`), Newton from a bad start (`maxIter`), the circle–line system; SciPy
   `brentq`, `newton`, `fsolve` references.

Done: all four items, and the benchmarks and comparison rows (`roots.bisection`, `roots.brent`,
`roots.secant`, `roots.newton`, `roots.system` are `done`). No base file changed; the eight Spec
theorems keep their statements, and the axioms of the nine base theorems (the eight plus
`newtonStep_quadratic`, which delegates to Theory) are pinned to `propext`, `Classical.choice`,
`Quot.sound` by `#guard_msgs` in `SciLeanRebornTests/RootFinding.lean`. Settled in the phase
(later phases follow them):

- **Scalar helpers** (`LinearAlgebra/Impl/Scalar.lean`, at ℝ in `Spec/Scalar.lean`): `rle`, `rlt`,
  `rabs`, `rmax`, `rmin`, and `req a b := !(rlt a b || rlt b a)` (exact equality; write equality
  this way in Impl). The Spec lemmas are `@[simp]` `rle_real`, `rlt_real`, `rabs_real`,
  `rmax_real`, `rmin_real`, `req_real`. Impl loops recurse structurally on a `Nat` fuel and
  compare only through these helpers. Test helpers `expect`/`expectNear` are in
  `SciLeanRebornTests/Check.lean`.
- **Evaluation counts** (as the base docstrings): bisection `iterations + 3` (`noBracket`: 0
  iterations, 2 evals), Brent `iterations + 2`, secant `iterations + 2`, Newton `iterations + 1`,
  `newtonSystem` counts `fjac` calls (`evals ≥ iterations + 1`). Exit order of each loop is in its
  Impl docstring.
- **Step test of the open methods** (`secant`, `newton`, `newtonSystem`): `0 < thr ∧ |Δx| ≤ thr`
  with `thr := xtol + rtol * |x'|` (`‖·‖` instead of `|·|` for `newtonSystem`, on the damped step
  `t`: `0 < thr ∧ ‖t‖ ≤ thr`, `thr := xtol + rtol * ‖x'‖`); zero tolerances switch it off (this is what `newton_converged`
  needs).
- **Theory**: `Theory/Bracketing.lean` (`bisectStep`, the iterate lemmas, IVT root
  `exists_root_of_mul_nonpos(_uIcc)`, `bisectStep_iterate_error_le`), `Theory/Brent.lean`
  (`brentCandidate`, `brentChoice`, `brentStep`, `BrentInv`, `brentStep_inv`, `brentInit_inv`,
  `brentInv_exists_root`), `Theory/Newton.lean` (`newtonStep_quadratic` via
  `taylor_mean_remainder_lagrange_iteratedDeriv`; `newtonSystemStep`, `mulVec_newtonSystemStep_sub`,
  `eq_newtonSystemStep_iff`).
- **Spec**: abstraction lemmas `bisectionLoop_eq_iterate`, `bisection_eq_iterate`,
  `brentStateToTheory_*` with `brentLoop_spec`, `newtonLoop_fx`/`_converged`/`_maxIter`,
  `newtonSystemSeq` with `newtonSystemLoop_seq` (witness sequence for `newtonSystem_step`). LU:
  `lower`/`upper`/`rowPerm` through `Tensor.matrixEquiv` (`LinearAlgebra/Spec/LU.lean`), proved by an
  invariant principle on `forAllInRcoNatLoop` (`forAllIn'_rco_induction`, `forAllIn'_rco_result`,
  `forAllIn'_inv`) and the row-by-row invariant `FactorInv`. In Spec files write `Matrix.mulVec`
  (not `*ᵥ`) for Mathlib matrices and `Nat.iterate f k x` (not `f^[k] x`) under `open NumLean`,
  where those notations resolve to NumLean's.
- **LU**: the structure `Impl.LinearAlgebra.LU` has fields `lu : R^[I, I]` and
  `perm : Vector (Fin nI) nI` (`perm[i]` the original row now at row `i`); `factor` works on a
  flat `R^[nI * nI]` copy (entry `(i, j)` at `i * nI + j`, `GAP(N11)`); `factor` returns `none` on
  a zero pivot; pivot is the first row `i ≥ k` maximizing `|a[i,k]|`. Hot loops use `Tensor.get`/
  `Tensor.set`, not `a[i]`/`a[i] := v` (the bracket notation made nested `for_all_fast` elaborate
  in minutes; recorded in design N11).
- **Bench**: problem files `roots.{bisection,brent,secant,newton,system}` (tol 1e-9), registered in
  `Bench.lean` and `run_scipy.py`; `Bench.lean` has `floatJson` (full-precision Floats in the
  output). `problems/.gitkeep` is removed.

The exit criterion is met for the root-finding area. The build's remaining `sorry` warnings are
the Phase 2–4 skeletons and the Phase 3 `Impl.LinearAlgebra.Tridiagonal.solve` skeleton (see
Findings; the skeleton was filled in Phase 3).

Exit criterion: the general one. Expected `Proof: hard`: none.

## Phase 2: Quadrature [done]

Design §5.4. Base file: `Rule` constructors and `apply`/`composite`, `integrate`, `integrateOn`.

1. Impl: `Rule.apply`, `Rule.composite` (one batch of nodes per subinterval, weighted sum with
   `ValueSpace`); `gaussLegendre n` by Newton iteration on the Legendre recurrence (reuses
   `RootFinding/Impl`), `gaussKronrod n` (tabulated for `n = 7`, Laurie's algorithm otherwise or
   `n = 7` only with a documented restriction: decide in the planner, record in Findings),
   `clenshawCurtis n` by the DCT formula, `trapezoid`, `simpson`; adaptive Gauss–Kronrod with
   an array-backed max-heap of subintervals (GAP(N13) if NumLean lacks a sort/heap); `integrateOn`
   by the documented changes of variables.
2. Theory: the rule formulas; Gauss–Legendre nodes as roots of `Pₙ` with positive weights summing
   to `2`; exactness on degree `≤ 2n − 1`; the composite Gauss and trapezoid error bounds; the
   adaptive partition invariant; the whole-line change of variables
   (`integral_univ_eq_transformed`).
3. Spec: `Rule.apply_eq`, `Rule.composite_eq`, `gaussLegendre_nodes_weights`,
   `gaussLegendre_exact`, `gaussLegendre_composite_error_le`,
   `trapezoid_composite_error_le`, `integrate_converged`, `integrate_value_eq`,
   `integrateOn_univ`.
4. Tests: `∫₋₁¹ e^{−x²}`, `∫ℝ e^{−x²} = √π`, polynomial exactness at Float (to `1e-14`), a
   vector-valued integrand, an integrand with an integrable endpoint singularity (`x^{-1/2}`,
   measured accuracy only); SciPy `quad`, `fixed_quad` references.

API change (Tomáš, 2026-10-07): option (A) plus a tolerance knob. `Rule.gaussLegendre n δ`
returns a `CertifiedRule R n` (`rule : Rule R n`, `status : RuleStatus`, with `RuleStatus` =
`success | uncertified`, both in `Quadrature/Basic.lean`). `status = .success` iff `0 < δ`, `Pₙ`
changes sign on every `[xᵢ - δ, xᵢ + δ]`, these brackets are disjoint, increasing and inside
`(-1, 1)`, and every weight denominator `(1 - xᵢ²) Pₙ'(xᵢ)²` is positive (without `0 < δ` and the
positive denominators, positive weights would not follow from the check). The base theorems are
now `Rule.gaussLegendre_certified` (checked nodes within `δ` of the exact roots, weights by the
formula at the computed nodes), `gaussLegendre_nodes_weights` (`0 < n`; interior nodes and positive
weights from the check, `|∑ wᵢ - 2| ≤ C δ` for `δ < δ₀`), `gaussLegendre_exact` (`0 < n`,
`natDegree < 2n`; error `≤ C δ`) and `gaussLegendre_composite_error_le` (`0 < n`; the old bound plus
`C δ`); `C`, `δ₀` are existential. `n = 0` gives the empty rule with a vacuous `.success`. The
Spec statements live in `Quadrature/Spec/Gauss.lean` (skeletons, proved by later steps of this
phase); this step is the new "no API change" baseline for these declarations.

Design of the certified rule (same decision; binds later phases that need roots of orthogonal
polynomials): (1) the exact rule lives in Theory (`gaussLegendreNodes`/`Weights`, `ruleApply`/
`ruleComposite`), with `0 < n` and `p.natDegree < 2 * n` where needed. (2) Impl: node `i` by Newton
on `Pₙ` from the asymptotic guess `cos((i − ¼)π/(n + ½))`, then certified a posteriori (sign change
of `Pₙ` at `x̃ ± δ`, the `n` brackets disjoint and inside `(−1, 1)`), the outcome reported in the
status; weights `2/((1 − x²) Pₙ'(x)²)` at the computed nodes; no clamping, rescaling or tabulation.
(3) Theory: disjoint sign-changing brackets capture all `n` roots in order, and they are simple;
the perturbation theorems about the exact rule have existential `C, δ₀` (explicit constants would
be a separate `Proof: hard`). (4) Spec: the base theorems about the computed rule assume
`status = .success` and compose the certificate with the perturbation theorem; the composite bound
carries the extra `C δ` term. (5) Float accuracy is measured in tests only (exactness to `1e-14`).
Roadmap, not in this plan: Golub–Welsch nodes for large `n` (symmetric tridiagonal eigensolver in
NumLean, residual certificate via the spectral theorem).

`gaussKronrod` decision (item 1 of the phase, owner's guidance (5)): tabulated for `n = 7` only
(G7K15 from QUADPACK `qk15`, 17-digit constants, Gauss nodes are the odd-indexed Kronrod nodes). For
`n ≠ 7` it returns the `n`- and `(2n + 1)`-point Gauss–Legendre rules (internal `δ₀ = 1e-12`), which
is not a nested Kronrod extension; the base docstring says so. Laurie's algorithm needs a symmetric
tridiagonal eigensolver, which NumLean lacks (roadmap, with Golub–Welsch nodes for large `n`).

Done: all four items, and the benchmarks and comparison rows (`quad.adaptive`, `quad.infinite`,
`quad.vector`, `quad.gauss`, `quad.composite`; the seven quadrature rows are `done`). The axioms of
the eleven base theorems are pinned by `#guard_msgs` in `SciLeanRebornTests/Quadrature.lean`:
`propext`, `Classical.choice`, `Quot.sound`, plus `sorryAx` for `gaussLegendre_composite_error_le`.

### Done / settled in the phase

- **API change** (Tomáš, 2026-10-07): `Rule.gaussLegendre n δ` returns a `CertifiedRule`; the three
  old Gauss–Legendre theorems became `gaussLegendre_certified`, `_nodes_weights`, `_exact`,
  `_composite_error_le` (statements in the paragraph above). Base diff against `083c748`: Phase 0
  layout (definitions delegating to Impl), this change, and the `gaussKronrod` restriction sentence.
- **`CertifiedRule` and `RuleStatus`** (`Quadrature/Basic.lean`): `.success` iff `0 < δ`, `Pₙ`
  changes sign at `xᵢ ± δ`, the brackets are disjoint, increasing, inside `(-1, 1)`, and all weight
  denominators `(1 - xᵢ²) Pₙ'(xᵢ)²` are positive. The theory side: brackets capture all roots
  (`abs_sub_gaussLegendreNodes_lt_of_brackets`), perturbation theorems with existential `C, δ₀`
  (`gaussLegendre_perturb_*`).
- **Extra checks**: `a = b` in `integrate` gets status `.converged` iff `0 ≤ atol` (else
  `.maxSubintervals`) so that `integrate_converged` holds; `rnorm_eq_norm_tensor`
  (`LinearAlgebra/Spec/Norm.lean`, GAP(N16)); `Rule.apply_eq_real` scalar bridge; `integrateOn` is
  a `match` calling `integrate` with the transformed integrand (singular endpoints never evaluated);
  `integrate` re-sums the heap after each bisection (O(m)), evaluation count `15·(2m − 1)` at `n = 7`.
- **`gaussKronrod` restriction**: tabulated for `n = 7` only (G7K15); other `n` return the `n`- and
  `(2n + 1)`-point Gauss–Legendre rules (not nested). Laurie's algorithm and Golub–Welsch nodes
  need a symmetric tridiagonal eigensolver in NumLean (roadmap).
- **`Proof: hard`**: only `Theory.Quad.gaussLegendre_composite_error_le` (exact Peano-kernel bound).
  Explicit perturbation constants are not stated (`C, δ₀` existential). `gaussLegendre_nodes_weights`
  is proved (Mathlib's Legendre API was not needed; own `Theory/Legendre.lean`).
- **GAP markers** (those that occur in `Quadrature/`): N4 (generic literals via `RatCast`, hoisted
  constants), N13 (no sort/heap: array-backed segment heap), N16 (`rnorm_eq_norm_tensor`). The area
  uses the N3 comparison helpers `rle`/`rlt` through `LinearAlgebra/Impl/Scalar.lean`, but carries no
  N3/N10 marker. The `⊞[…]` rule tables need `Inhabited R`, which `RealModelOps` does not provide;
  the workaround `letI : Inhabited R := ⟨0⟩` is unmarked and has no §12 row yet (see Findings).
- **Measured Float accuracies** (tests): `gaussian` error 4.4e-16 (2 subintervals, 45 evals);
  whole line `∫ e^{-x²}` 2.0e-15 (8, 225); `x^{-1/2}` on `[0, 1]` 1.1e-8 (45 subintervals, 1335 evals,
  SciPy 231); polynomial exactness of Gauss–Legendre `n ≤ 20`, Clenshaw–Curtis, G7/K15 to 1e-14;
  `gaussLegendre 5` against `leggauss(5)` to 1e-15; composite trapezoid/Simpson rates ≈ 100 / 10⁴
  per decade of `m`.

Exit criterion: the general one. `Proof: hard`: `Theory.Quad.gaussLegendre_composite_error_le`
(Peano kernel with the explicit constant) only; see Findings.

## Phase 3: Interpolation [done]

Design §5.3. Base file: `interp1D`, `Interp1D.uniform`, `eval`, `deriv`, `integral`,
`chebyshevNodes`, `Interp2D.eval`.

1. Impl: interval search (binary search on the nodes); `nearest`, `linear`; cubic spline by the
   moment (tridiagonal) system with the four boundary conditions
   (`LinearAlgebra/Impl/Tridiagonal.lean`, Thomas algorithm); barycentric Lagrange (weights
   `O(n²)`, evaluation `O(n)`); `deriv` and `integral` of each piecewise polynomial;
   `chebyshevNodes`; `Interp2D.eval` by the column-then-row rule. The base `Interp1D` stores
   data only, so `eval` recomputes the spline system on every call: implement it that way (the
   contract) and record the cost in Findings as a question for Tomáš (a fit/eval split is the
   expected answer; it is an API change, so not in this plan).
2. Theory: piecewise linear interpolation and its `h²/8` error; the spline moment system and
   `C²`-ness; the clamped spline `5/384 h⁴` bound (Hall–Meyer); the barycentric formula equals
   `Lagrange.interpolate`; Chebyshev nodes and the nodal polynomial bound `2 ((b−a)/4)ⁿ`; the
   tensor-product rule.
3. Spec: `eval_node`, `eval_linear`, `linear_error_le`, `cubicSpline_smooth`,
   `cubicSpline_clamped_error_le`, `eval_lagrange`, `chebyshevNodes_eq`,
   `lagrange_chebyshev_error_le`, `Interp2D.eval_eq`.
4. Tests: node reproduction for every method, `sin` on 5/9/17 uniform nodes with the observed
   convergence rates (measured), Runge's function at Chebyshev versus uniform nodes, spline
   derivative and integral against closed forms, the 2D example; SciPy `interp1d`,
   `CubicSpline`, `BarycentricInterpolator`, `RegularGridInterpolator` references.

**API change (Tomáš, 2026-10-07).** `Interp1D.cubicSpline_clamped_error_le` (base file and Spec)
now takes the clamped end slopes as `derivWithin f (span xs _) xs[0]` and
`derivWithin f (span xs _) xs[n-1]` instead of `deriv f ...`: `f` is only `ContDiffOn ℝ 4` on the
closed span, so `deriv` at an endpoint can be 0 and the old statement was false. `hM` keeps
`iteratedDeriv` (true as stated: the proofs only use interior points). This is the new
no-API-change baseline for this declaration. Second decision: NumLean `ROps`/`RCOps` lack
`acos`/`atan` (high-priority gap N17); `chebyshevNodes` works around it locally, with no API
change; NumLean is not updated now.

Done: all four items, and the benchmarks and comparison rows (`interp.linear`, `interp.spline`,
`interp.lagrange`, `interp.calculus`, `interp.curves`, `interp.grid2d` are `done`). The axioms of
nine base theorems and of `Spec.LinearAlgebra.Tridiagonal.solve_spec` are pinned by `#guard_msgs` in
`SciLeanRebornTests/Interpolation.lean`: `propext`, `Classical.choice`, `Quot.sound`, plus `sorryAx`
for `cubicSpline_clamped_error_le`.

### Done / settled in the phase

- **API change** (Tomáš, 2026-10-07): the clamped end slopes of `cubicSpline_clamped_error_le` are
  `derivWithin f (span xs _) …` (paragraph above). Base diff against `4160d3e` (the phase base): this
  change only. Three base lines are over 100 characters from it; left as they are.
- **Tridiagonal** (`LinearAlgebra/Impl/Tridiagonal.lean`, `Spec/Tridiagonal.lean`): `solve` (Thomas)
  returns `none` iff some pivot is exactly zero; new `solveCyclic` (bordered, two `solve`s; `m = 1`
  one division). Spec: `solve_spec`/`solve_spec_real` and `solveCyclic_spec`/`_real` (value type
  `ℝ^[J]` or `ℝ`, because the row functions `triApply`/`cycApply` use Mathlib's module operations),
  `solve_isSome_of_dominant`, `solveCyclic_isSome_of_dominant` (generic over `ValueSpace`; strict row
  dominance). Loop principles `forAllIn'_rco_result₂`/`₃` carry `forAllIn'_rco_result` (`Spec/LU.lean`)
  to the 2- and 3-variable `for_all_fast` instances.
- **Conventions** (the contract): `findInterval` returns the largest `i ≤ n−2` with `xᵢ ≤ x` (0 if
  below, 0 for `n < 2`); `nearest` takes the left node on a tie (`x ≤ (xᵢ+xᵢ₊₁)/2`, as SciPy); outside
  the span `nearest` takes the end values and `linear` extends the end slopes; derivatives are
  right-sided at interior nodes and left-sided at the last node; `n = 0` gives 0 for every method and
  `n = 1` the constant `y₀` (derivative 0, integral `(b−a)·y₀`); `uniform` has nodes
  `lo + i (hi−lo)/(n−1)` and `lo` for `n ≤ 1`.
- **Spline** (`Impl/Spline.lean`, `Theory/Spline.lean`, `Spec/Spline.lean`): moment form
  (`momentCubic`, `splinePiece`, `splineEval`, `SplineMomentEq`, `ClampedMomentEq`); the assembled
  systems are named defs (`naturalLower/Diag/Upper/Rhs`, `clamped…`, `notAKnot…`, `periodic…`) so
  that Spec names them. Not-a-knot: zero moments for `n = 2`, the parabola for `n = 3`, reduced system
  on `M₁…Mₙ₋₂` for `n ≥ 4`; periodic: zero moments for `n = 2`, cyclic system of size `n−1`
  otherwise. If a solve returns `none` the moments are zero (the spline is the piecewise linear
  interpolant). `splineMoments_{natural,clamped,notAKnot,periodic}_eq` (the last two prove only the
  interior equations, all the base needs), `eval_cubicSpline_eq_splineEval`, `splineEval_contDiffOn`
  (needs `StrictMono x`, `2 ≤ n`), `cubicSpline_smooth`, `eval_node_cubicSpline`. The moments are
  recomputed on every call (the contract).
- **Lagrange** (`Impl/Barycentric.lean`, `Theory/Lagrange.lean`, `Spec/Lagrange.lean`): weights
  `1/∏_{j≠i}(xᵢ−xⱼ)` without a common factor (`baryWeights_eq_nodalWeight`), second barycentric form,
  the node's value returned when `x` equals a node by `req`; `derivWith` subtracts the nearest node's
  value inside the sum to avoid cancellation; `integral` is Gauss–Legendre with `(n+1)/2` points
  (`δ = 1e-12`, status ignored) on the barycentric formula, so exact only up to rounding. Theory:
  generalized Rolle, Cauchy's remainder `exists_lagrange_error_eq`, vector-valued `lagrangeVec` with
  `norm_sub_lagrangeVec_le`.
- **Errors**: `norm_sub_linear_le` (`Theory/Linear.lean`, `M h²/8`) gives `linear_error_le`;
  `Theory/Chebyshev.lean` (`chebyshevNode`, `prod_sub_chebyshevNode` needs `a < b`,
  `abs_prod_sub_chebyshevNode_le`, `lagrange_chebyshev_error_le`) gives the Spec
  `lagrange_chebyshev_error_le` (proved, routine). `cubicSpline_clamped_error_le` is the one
  `Proof: hard` (`Theory/SplineError.lean`, Hall–Meyer); the Spec `clamped_error_of_slopes` composes
  it with the moment equations.
- **`chebyshevNodes`** uses the local workaround `rcosPi` (`LinearAlgebra/Impl/Scalar.lean`, GAP(N17):
  `ROps.pow (-1) t` gives `NaN` at Float for non-integer `t`, so the `cos` branch is taken);
  `rcosPi_real`, `chebyshevNodes_eq`, `chebyshevNodes_strictMono`. N17 (high priority: `ROps`/`RCOps`
  lack `acos`/`atan`/`atan2`) is in `design.md` §12. NumLean is not changed.
- **`Interp2D.eval`**: the base column-then-row rule, with `letI : Inhabited Y := ⟨0⟩` (as in
  Quadrature); `eval_eq` is `rfl`, `eval_grid` needs strictly increasing nodes in both directions.
  SciPy's `RegularGridInterpolator(method='cubic')` is not the tensor not-a-knot spline, so the 2D
  spline tests compare with `CubicSpline` over columns then rows.
- **Impl refactor**: the `cubicSpline` and `lagrange` branches of `eval`/`deriv`/`integral` call
  separate defs (`cubicSplineEval`, `lagrangeEval`, …), so unfolding `eval` for another method has no
  `sorry` dependence.
- **Elaboration traps** (N14 cost): `get_elem_tactic` on large hypotheses and tensor `[·]` in statements
  make statements and proofs hit the heartbeat limit. Statements use plain functions
  (`fun i => ys[i]`, `Nodes xs`), proofs use `Tensor.get`, the hypothesis `h` goes after the conclusion,
  and long proofs are split into helper lemmas (`clamped_error_of_slopes`, `exists_splineEval_poly`,
  `Interp2D.eval_grid_col`).

Exit criterion: the general one. `Proof: hard`: `Theory.Interp.cubicSpline_clamped_error_le` only;
`lagrange_chebyshev_error_le` turned out routine. See Findings.

## Phase 4: Optimization [done]

Design §5.6. Base file: `minimize` (`gradientDescent`, `bfgs`, `lbfgs` × `fixed`,
`backtracking`, `strongWolfe`), `minimizeNewton`, `nelderMead`, `minimize1D`, `goldenSection`.

1. Impl: the three line searches (backtracking with the Armijo test; strong Wolfe with bracketing
   and zoom, Nocedal–Wright 3.5/3.6); gradient descent; BFGS with a dense inverse Hessian; L-BFGS
   two-loop recursion with ring buffers `R^[m, n]` (no allocation per iteration); Newton with LU
   and the descent-direction fallback; Nelder–Mead (standard reflection/expansion/contraction/
   shrink coefficients, initial simplex as documented); Brent's `fminbnd` and golden section.
   Stopping tests and `Status` exactly as the base docstrings say.
2. Theory: `gdStep`; the descent lemma and `gdStep_rate` (Nesterov 2.1.14); Armijo acceptance
   implies decrease; the Newton system step; `StrictUnimodalOn`, the golden-section bracket
   invariant and shrink factor; Brent-minimization bracket invariant.
3. Spec: `minimize_converged`, `minimize_f`, `minimize_antitone`,
   `minimize_gradientDescent_fixed_eq`, `minimizeNewton_step`, `goldenSection_error_le`,
   `minimize1D_converged`.
4. Tests: Rosenbrock by every method and line search (iterations and evaluations recorded, not
   asserted), a quadratic where BFGS/L-BFGS converge in `n` steps, Nelder–Mead on a nonsmooth
   function, `minimize1D` on the example; SciPy `minimize` (`BFGS`, `L-BFGS-B` unbounded,
   `Nelder-Mead`, `Newton-CG`), `minimize_scalar` references.

API change (Tomáš, 2026-10-08). (1) `minimizeNewton`: the docstring said that a non-descent
Newton direction always falls back to `-∇f x`, which contradicts `minimizeNewton_step`.
Counterexample: for `f x = -x²/2`, `H = -1` is invertible but `d = -x₀` goes uphill, so an
unconditional fallback breaks `H *ᵥ (x' - x) = -∇f x`. Decision (A): the fallback applies only
with the Armijo line searches (`backtracking`, `strongWolfe`); with `fixed α` the step is always
`x + α • d`. The statement of `minimizeNewton_step` is unchanged. (2) `nelderMead` now defaults
to `cfg := { xtol := 1e-4, ftol := 1e-4 }` (SciPy's `xatol = fatol = 1e-4`): with `Config`'s
defaults `xtol = ftol = 0` its two-part stopping test (both conditions, literal `≤`) passes only
on a collapsed simplex; the Config rule that a zero tolerance disables a test does not apply
to it. This is the new no-API-change baseline for `minimizeNewton` and `nelderMead`.

Done: all four items, and the benchmarks and comparison rows (`optim.1d`, `optim.neldermead`,
`optim.gd`, `optim.bfgs`, `optim.lbfgs`, `optim.newton`, `optim.linesearch` are `done`). No `sorry`
is left in `Optimization/`. The axioms of the eight Phase 4 base theorems (the seven Spec ones and
`gdStep_rate`) are pinned by `#guard_msgs` in `SciLeanRebornTests/Optimization.lean`: `propext`,
`Classical.choice`, `Quot.sound` only.

### Done / settled in the phase

- **API change** (Tomáš, 2026-10-08): option (A) for `minimizeNewton` and the SciPy default
  tolerances for `nelderMead` (paragraph above). Base diff against `17d2aa7` (the phase base): this
  change only (docstrings, and the `nelderMead` default `cfg`).
- **One descent loop** (`Impl/Descent.lean`): generic in the oracle output `O`, the method memory
  `M`, a direction function returning `Option` (`none` is `.singular`) and a memory update.
  `gradientDescent` (memory `Unit`, direction `-g`), `bfgs`, `lbfgs` and `minimizeNewton` are
  instances. Exit order of a pass: `gtol` test (`0 < gtol`, Euclidean norm), fuel (`.maxIter`),
  direction (`.singular`), line search (`.lineSearchFailed`, point kept), accept the step, then the
  `ftol` and `xtol` tests (`.converged`). `iterations` counts accepted steps, `evals` is 1 plus all
  line-search trials (oracle calls). `Spec/Descent.lean` proves the at-ℝ lemmas once (witness
  sequence `descentSeq`, `descentLoop_f`, `_converged`, `_antitone`, `_fixed`, `_fixed_iterations`);
  `Spec/Minimize.lean` bridges each method by `minimize_eq_descentLoop`.
- **Line searches** (`Impl/LineSearch.lean`): `lsFixed`, `lsBacktracking` (ρ-halving trials, at most
  1000), `lsStrongWolfe` (Nocedal–Wright 3.5 doubling capped at 65536, zoom 3.6 with the cubic
  3.59 or bisection, at most 30 + 30 trials). Result `LSResult` has `α`, `x'`, `o'`, `calls`, `ok`;
  every `ok = true` exit of an Armijo search passes `armijoOk c₁ φ0 dφ0 α φα` (Armijo and
  `φα ≤ φ0`). Extra argument `o0` (the oracle output at `x`): with `dφ0 ≥ 0` the result is `α = 0`,
  `ok = false`, `calls = 0`.
- **BFGS** (`Impl/BFGS.lean`): dense inverse Hessian, rank-2 update in O(n²), first-update scaling
  `sy / yy`, update skipped if `sy ≤ 0`. **L-BFGS** (`Impl/LBFGS.lean`): flat ring buffers, two-loop
  recursion with `γ = sy / yy`, pairs with `sy ≤ 0` not stored, `memory = 0` is gradient descent
  bitwise; in-place update checked in the generated C (not by a runtime allocation count); what
  still allocates per iteration: the direction, the `O(memory)` `alpha` array. **Newton**
  (`Impl/Newton.lean`): `newtonDirection` by `LU.factor`/`LU.solve`; `-g` fallback only for the
  Armijo line searches (`newtonFallback`), `.singular` on a zero pivot.
- **Nelder–Mead** (`Impl/NelderMead.lean`): flat simplex, reflection 1, expansion 2, contraction
  and shrink 1/2 (non-adaptive, SciPy); stops on diameter ≤ `xtol` and value spread ≤ `ftol`, both
  required. **`minimize1D`** (Brent's `fminbnd`; first point `a + (3 − √5)/2 (b − a)`, trial point
  clamped, `u = x` leaves the state unchanged, `evals = iterations + 1`) and **`goldenSection`**
  (`evals = iterations + 2`, one `f` call per step) are generic in `R` on `Nat` fuel; exit order
  width test, then fuel.
- **Theory**: `Theory/GradientDescent.lean` (`descent_lemma`, `convex_first_order`, `gdStep_le`,
  `gdStep_sub_le`, `gdStep_rate`; Mathlib has no descent lemma for `LipschitzWith L (gradient f)`, so
  it is proved locally), `LineSearch.lean` (`Armijo`), `Newton.lean` (`newtonMinStep`),
  `Unimodal.lean`, `Golden.lean` (`invPhi`, `goldenStep`, bracket invariant, shrink `1/φ`),
  `BrentMin.lean` (`brentMinUpdate`, `BrentMinInv`). Spec: `goldenSection_error_le` by an abstraction
  lemma `goldenSectionLoop_eq_iterate`; `minimize1D_converged` by the invariant
  `BrentMinInv` at every loop state, whatever the trial point (the Impl was written so that the
  proof never follows Brent's trial-point logic).
- **`Proof: hard`**: none. `gdStep_rate` and `minimize1D_converged` are both `Proof: routine`.
  Unused hypotheses kept for the contract: `hinv` and `αs` in `minimizeNewton_step`, `hz` in
  `gdStep_rate`.
- **GAP markers** (those that occur in `Optimization/`): N11 (flat-index access in BFGS, L-BFGS,
  Nelder–Mead), N16 (`rnorm_eq_norm_tensor` in the specs). `design.md` §5.6 has an "As built" note;
  §12 rows N11 and N16 list the Optimization files.
- **Measured Float accuracies** (tests, bench; never a theorem): Rosenbrock from (−1.2, 1), BFGS and
  L-BFGS within 1e-4 of (1, 1) at `gtol 1e-6`, Newton within 1e-6 at `gtol 1e-8`, Nelder–Mead within
  1e-3 (96 iterations, 176 evaluations); golden section and Brent 1e-7; bench errors 1d 7.3e-9,
  neldermead 3.9e-7, bfgs 2.4e-11, lbfgs 1.3e-10, newton 1.2e-10. Iteration and evaluation counts
  are recorded in the tests and `reference/plan_values.py`, not asserted.

Exit criterion: the general one. `Proof: hard`: none; `gdStep_rate` and `minimize1D_converged`
turned out routine, see Findings.

## Phase 5: ODE public API skeleton

The fifth area, written in the same style as the four base files and **stopped for review**:
this phase ends with a `decision` asking Tomáš to review the skeleton; it is not filled in by
this plan.

1. `SciLeanReborn/ODE/Basic.lean`: `Config` (`rtol`, `atol`, `maxSteps`, initial/min/max step),
   `Status`, `Result` (final state, the accepted times and states, the step count), the problem
   as plain arguments `(f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])`, `Method R` (explicit
   only: `euler`, `midpoint`, `heun`, `ralston`, `heunEuler`, `rk4`, `dopri5`, `tsit5`, `custom`;
   revised on 2026-10-08, see below), `Tableau R s` as data.
2. `SciLeanReborn/ODE.lean`: `solve`, `solveFixed`, dense output `Result.eval (t : R)`, event
   location `solveUntil (g : R → R^[I] → R)`; theorems at `ℝ`: the one-step map equals the
   Butcher-tableau formula, the global error bound `O(h^p)` for the fixed-step method with a
   Lipschitz `f` (`Proof: planned (discrete Grönwall)`), converged ⇒ every accepted step met the
   error estimate test, dense output interpolates the accepted states.
3. `Examples.lean`: the Lotka–Volterra example at Float; an ODE test scaffold.
4. Everything `sorry`; no `ODE/Impl`, `ODE/Theory`, `ODE/Spec` yet.

Exit criterion: the general one with `sorry` allowed in the new files; the gate judges the
skeleton against the four existing base files for style and size (≤ 300 lines for `ODE.lean`
and `ODE/Basic.lean` together); the phase ends with the review `decision`.

### Skeleton: settled details and questions for the review

Settled by the planner:

- `step`, `stepError` and `errorNorm` are in the public API.
- `rk4` is error-estimated by step doubling in `solve`.
- `solveFixed` takes a step count.
- The `Config` defaults are SciPy's `rtol`/`atol`.
- `Status` is `success | event | maxSteps | stepTooSmall`.
- `solve_accepted` is stated unconditionally.
- The global-error theorem takes consistency of order `p` (`hloc`) as a hypothesis.
- `solveFixed_error_le` takes `y` as the solution (`hy`) and `hloc` as the consistency assumption,
  and gives the explicit Grönwall constant `C (e^{Λ (t1 − t0)} − 1) / Λ`. Correction: the rate is
  the Lipschitz constant `Λ = Method.incrementLipschitz` of the increment, not that of `f`
  (`Λ = L * ∑ᵢ |bᵢ| * (1 + maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|) ^ (s - 1)`, valid for `h * L ≤ 1`); with `L` the
  constant would be false for RK methods (rk4: `Λ ≈ L (1 + hL/2 + …)`). The theorem assumes `0 < Λ`.
- Error theorems for `solve` (tolerance-driven; `Λ` as above): `solve_error_le` (global error ≤
  `∑ᵢ e^{Λ (t1 − tᵢ₊₁)} ·` true local error of accepted step `i`; `Proof: planned (Grönwall)`),
  `solve_tendsto` (convergence as `rtol, atol → 0` with `maxSteps` large and `minStep = 0`;
  `Proof: hard`), `solve_eval_error_le` (dense output: node error `+ hᵢ (4/27) L (eᵢ + eᵢ₊₁) +
  hᵢ⁴/384 · M4`; `Proof: planned`).
- Specification claims about what the functions return: the one-step formulas of `euler`,
  `midpoint`, `heun`, `ralston` (`step_euler` …, `step_heunEuler = step_heun`; `Proof: routine`),
  `solveFixed_eq_iterate` (the `steps`-fold iterate on the grid `t0 + n h`, ends at `t1`;
  `Proof: planned`), `solve_success_end`, `solve_ts_strictMono`, `solve_sizes`, `solveFixed_sizes`
  (`Proof: planned`). Correction: "every method is exact on polynomial solutions of degree ≤ its
  order" is false for `x`-dependent `f` (midpoint, `f t x = 2t + (x − t²)`, `y = t²`: error
  `h³/4`). The true statement is the quadrature case, `step_polynomial`: for `f t x = q t`, `q` a
  polynomial of degree `< p`, under `∑ᵢ bᵢ cᵢ^(k−1) = 1/k` for `k ≤ p` (`hord`); the named methods
  with rational coefficients satisfy `hord` (`Method.quadrature_conditions`; not `tsit5`, whose
  decimal coefficients satisfy it only approximately; `custom` assumes `hord`).
- Size: `ODE.lean` + `ODE/Basic.lean` are 542 lines (372 + 170), above the 300 of the exit
  criterion; the guidance of 2026-10-08 (more specification, final-state solvers) gives way.

Settled by the owner on 2026-10-08 (decision (B): accept the skeleton with these changes, then
stop again for a review of the revised skeleton; bodies still `sorry`, no Impl):

- Methods: explicit only. Added `euler`, `midpoint`, `heun`, `ralston` and `heunEuler` (Heun–Euler
  2(1), the lowest embedded pair for `solve`) to `rk4`, `dopri5`, `tsit5`. Implicit methods come
  later as a separate entry point with a Jacobian oracle; `Method` stays explicit-only.
- `Tableau R s` is public data in the scalar type (`a : R^[s, s]`, `b c : R^[s]`,
  `bHat : Option (R^[s])`), built once per method from literals; `Method.custom` takes a
  user-supplied tableau. Exact ℚ coefficients appear only in a future Theory statement of the order
  conditions.
- Dense output is cubic Hermite; backward integration (`t1 < t0`) is kept.
- Consistency (`hloc`) stays a hypothesis of the error theorems; deriving it from smoothness and the
  order conditions by Butcher series is a later `Proof: hard` theorem.
- Corrections made to the owner's statements while implementing them: the Grönwall rate is the
  increment constant `Λ`, not `L` (above); "exact on polynomial solutions" holds only for `f`
  independent of `x` (`step_polynomial`, above).
- Final-state solvers (14:01, 14:21): `FinalResult R X` (`t`, `x`, `status`, `steps`, `evals`, no
  arrays; `Result.final` drops the arrays) and the in-place entry points `solveFinalInPlace`,
  `solveFixedFinalInPlace`, `solveUntilFinalInPlace` with `f : R → R^[I] → R^[I] → R^[I]`, where
  `f t x dx` writes `f t x` into the scratch buffer `dx` owned by the solver (buffers allocated
  once, `x0` consumed; memory `O(state)`); bodies `sorry`, to be implemented later. The pure
  `solveFinal`, `solveFixedFinal`, `solveUntilFinal` are defined from them
  (`fun t x _ => f t x`), so `solveFinalInPlace_eq` etc. are proved now (`funext`, `rfl`, at a
  general `R`). `solveFinal_eq`, `solveFixedFinal_eq`, `solveUntilFinal_eq` relate them to the
  storing solvers (`= (solve …).final`, `Proof: planned`).
- Point for the review, the `evals` contract: for `solveFinal_eq` to be an equality on all five
  fields, `evals` counts only the calls of `f` the integration needs (stages; the first stage of a
  step is reused as the `dxs` entry; the initial step choice; rejected steps; the Hermite end
  derivatives of event location). The calls made only to fill the last `dxs` entry (the end of a
  non-FSAL method, `x0` without a step, the located event point) are not counted. The alternative
  is to count every call and state the exact `evals` difference in the three theorems.
- The rule (14:36) that the public API files carry no citations or library comparisons is applied
  to `ODE.lean` and `ODE/Basic.lean`.

Sources (for the future `ODE/Theory` and `ODE/Impl` files, which name them; the public API
docstrings do not): Butcher tableaus and order conditions, Hairer–Nørsett–Wanner, *Solving
Ordinary Differential Equations I*, II.1–II.2 and II.4 (initial step); step-size control, the same
book II.4 and Hairer–Wanner, *Solving ODEs II*, IV.2; Dormand–Prince 5(4), Dormand and Prince, J.
Comput. Appl. Math. 6 (1980); Tsitouras 5(4), Tsitouras, Comput. Math. Appl. 62 (2011); Heun's,
midpoint, Ralston's and Euler's methods, Ralston, Math. Comp. 16 (1962); step doubling and
extrapolation, HNW I II.4 and II.9; cubic Hermite interpolation and its remainder, Peano kernel
(any numerical analysis text); discrete Grönwall, Mathlib `discrete_gronwall`. Reference values
come from running SciPy, Julia packages and GSL as black boxes only; their source is not read.

Still open for the review:

- `Array` storage per step (design Q13, N13) and the out-of-place `f` (Q6).
- Tsit5's 17-digit constants (N4).
- The docstring of the base file `SciLeanReborn/Basic.lean` still names four areas; left unchanged.

## Decisions pending (not in this plan)

Raised on 2026-10-06, to be settled in the review of PR #2 or afterwards; each is an API change
and therefore outside this plan until Tomáš decides:

- `Quad.Rule` parametrized by the point type `X` with a `Domain` (reference domain, map,
  Jacobian), `integrate` over a `Domain`, `Config.order` replaced by a `Method` (Gauss–Kronrod,
  tanh-sinh, weighted rules). Needed for boxes, simplices, balls and singular integrands.
- Interpolation split into fit and eval: fitting returns a piecewise-polynomial / B-spline object
  with `eval`/`deriv`/`integral` defined once; nd grids by recursion on product index types.
- `Optim.minimize` over an inner-product type `X` (so `R`, `R^[n]`, `R^[n, m]` all work), plus
  `minimizeNewtonCG` with Hessian-vector products and nonlinear CG; later the stepper family
  (Adam, SGD; needs an elementwise class) and the composite family (proximal gradient, FISTA,
  ADMM; prox oracles, constraints as projections).

## Findings

Phase 0's findings are at the end of its section above.

**Phase 1 (root finding).**

- `Proof: hard` theorems left `sorry`: none. All eight Spec theorems, `newtonStep_quadratic` (Theory) and all
  other Theory theorems of the area are proved. `factor_isSome_of_isUnit` (optional: a nonsingular matrix factors) was not
  proved.
- Remaining `sorry` warnings in the build (at the end of Phase 1): Phases 2–4 skeletons and
  `Impl.LinearAlgebra.Tridiagonal.solve` (filled in Phase 3), so "no warnings at all" holds for the
  root-finding files, not for the whole build.
- GAP markers used: `GAP(N3)`, `GAP(N10)` (scalar helpers, now in `LinearAlgebra/Impl/Scalar.lean`),
  `GAP(N9)` and `GAP(N11)` (LU, flat storage, `Tensor.get`/`set` instead of bracket notation).
  N12 is closed: NumLean provides `forAllInRcoNatLoop_eq_foldl` and the `LawfulForAllIn'`
  instances, and the LU Spec reasons on `forAllInRcoNatLoop` directly. No new gap.
- Question for Tomáš (base API): `Roots.newtonSystem_step` has the hypothesis `hinv` (the Jacobian
  is invertible at every step), which the proof does not use: a step is taken only when
  `LU.factor` succeeds and `mulVec_solve` gives the linear equation without it. The statement
  carries `set_option linter.unusedVariables false in`. Drop `hinv`, or keep it for the reader?
  (`newtonSystem_step_eq`, the corollary giving `Theory.Roots.newtonSystemStep`, does use it.)
- Float accuracy and timings (Lean vs SciPy 1.16.2, `cos x - x` root `0.7390851332151607` and the
  circle–line system; `lake exe scileanbench`, median seconds, evals): bisection 4.5e-6 / 43
  evals vs 1.6e-4 / 42; Brent 2.1e-6 / 9 vs 3.5e-5 / 8; Newton 1.6e-6 / 5 vs 8.6e-5 / 9 (SciPy
  counts only `f`, ours `fdf` calls); secant 1.6e-6 / 8 vs 1.5e-4 / 8; system 2.7e-5 / 8 vs
  5.2e-5 / 13 (`nfev + njev`). All errors within the 1e-9 tolerance; counts for Newton and the
  system are not directly comparable. Never asserted by tests.
- Tests use tolerance 1e-11 on roots; SciPy `bisect` needs `xtol > 0`, so its references use
  `xtol = 1e-15, rtol = 1e-12` rather than our default `xtol = 0`.
- Loose ends: one over-long line remained at `Examples.lean:77` (the Chebyshev example); re-wrapped
  in Phase 3.

**Phase 2 (quadrature).**

- `Proof: hard` theorems left `sorry`: only `Theory.Quad.gaussLegendre_composite_error_le` (exact
  composite Gauss bound by the Peano kernel, stated for a normed space `E`), and so by delegation the
  base `Rule.gaussLegendre_composite_error_le` (`#print axioms` pinned by `#guard_msgs`; the other ten
  base theorems show only standard axioms). Not stated: explicit constants for the perturbation
  theorems (`C, δ₀` are existential). Everything else is proved, including `gaussLegendre_nodes_weights`
  and `gaussLegendre_exact`, with Mathlib only and an own `Theory/Legendre.lean` (recurrence,
  orthogonality, `∫ Pₙ² = 2/(2n+1)`, simple roots, weight formula).
- GAP markers occurring in `Quadrature/`: `GAP(N4)` (`Impl/Gauss.lean`: generic literals, hoisted
  constants), `GAP(N13)` (`Impl/Adaptive.lean`: no sort/heap, array-backed segment heap), `GAP(N16)`
  (`LinearAlgebra/Spec/Norm.lean`: `rnorm_eq_norm_tensor`). N13 and N16 are recorded in `design.md`
  §12. The area also uses the N3 helpers `rle`/`rlt` from `LinearAlgebra/Impl/Scalar.lean`, without
  its own N3/N10 marker.
- Float accuracy (tests; never a theorem): see the list in "Done / settled" above. Gauss–Legendre
  `n = 1…20, 50, 100` is `.success` at `δ = 1e-12`; `δ = 0`, `δ < 0`, `δ = 0.5` and (for `n = 5`)
  `δ = 0.1` give `.uncertified`. `x^{-1/2}` needs 45 subintervals and 1335 evaluations against
  SciPy's 231 (no QAGS extrapolation).
- Timings (Lean vs SciPy 1.16.2, `lake exe scileanbench`, error / evals / median seconds; never
  asserted): adaptive 4.4e-16 / 45 / 3.6e-6 vs 0 / 21 / 1.6e-5; infinite 4.4e-16 / 465 / 3.2e-5 vs
  2.2e-16 / 390 / 2.6e-4; vector 5.6e-17 / 15 / 9.7e-6 vs 1.1e-16 / 63 / 4.4e-4; gauss (n = 20)
  4.4e-16 / 20 / 2.4e-4 vs 0 / 20 / 5.7e-5; composite 1.43e-7 / 5000 / 4.3e-4 vs 1.43e-7 / 3002 /
  6.4e-5. `quad.composite` times trapezoid and Simpson together and reports the larger error; its
  evaluation counts are not comparable. SciPy is faster on `quad.gauss` (5.7e-5 vs 2.4e-4 s) and on
  `quad.composite` (6.4e-5 vs 4.3e-4 s); the causes were not investigated. (For `quad.gauss` the
  Lean `gaussLegendre` computes the nodes by Newton and runs the certificate on every call, which is
  a likely but unmeasured cost.)
- Impl changes forced by Spec: `integrate` at `a = b` has status `.converged` iff `0 ≤ atol`,
  else `.maxSubintervals`, so that `integrate_converged` holds.
- Questions for Tomáš (base API): `Rule.gaussKronrod n` for `n ≠ 7` is not a Kronrod extension (the
  `n`- and `(2n + 1)`-point Gauss–Legendre rules); either restrict the argument to `n = 7`,
  or settle on Laurie's algorithm once NumLean has a symmetric tridiagonal eigensolver.
  `integrate` re-sums the heap after every bisection (O(m) each); a running sum would be O(1) but
  drifts, so a compensated sum is the alternative.
- Loose end, NumLean gap without marker: the `⊞[…]` tensor literals (rule tables in `Impl/Rule.lean`,
  `Impl/Gauss.lean`, `Impl/ClenshawCurtis.lean`) need `Inhabited R`, which `RealModelOps` does not
  give, so they are built under `letI : Inhabited R := ⟨0⟩`. There is no `GAP(N<k>)` marker and no
  `design.md` §12 row for it yet; add both when a phase next touches these files.
- Loose ends: two lines over 100 characters remain (the module docstring of `Quadrature/Basic.lean`,
  a base file, and `Theory/Legendre.lean:81`); `Examples.gl5` has no test of its own (the rule it
  calls is tested).

**Phase 3 (interpolation).**

- `Proof: hard` theorems left `sorry`: only `Theory.Interp.cubicSpline_clamped_error_le` (clamped spline
  `5/384 h⁴`, Hall–Meyer 1976, stated at the generality the base needs: `ContDiffOn ℝ 4`, `derivWithin`
  end slopes, `ClampedMomentEq`), and so by delegation the base theorem (`#print axioms` pinned by
  `#guard_msgs`; the other eight pinned base theorems and `solve_spec` show only standard axioms).
  `lagrange_chebyshev_error_le` was routine. Everything else is proved, including the tridiagonal
  correctness and dominance theorems. The remaining `sorry` warnings of the build are this theorem,
  Phase 2's `Theory.Quad.gaussLegendre_composite_error_le`, and the Phase 4 skeletons.
- GAP markers used: `GAP(N17)` (new, `rcosPi`; high priority, recorded in `design.md` §12),
  `GAP(N9)` (extended in §12: `Tridiagonal.lean` holds `solve` and `solveCyclic`), `GAP(N14)`
  (tensor `[·]` elaboration cost, see above), `GAP(N11)` (product-index read in `Interp2D.eval`).
- Float accuracy (tests; never a theorem), `sin` on `[0, π]` with 5/9/17 uniform nodes, max errors
  (all within 2–5 % of SciPy): `linear` 0.070378, 0.018846, 0.004792 (rates 3.73, 3.93); clamped
  spline 1.124e-3, 6.32e-5, 3.89e-6 (rates ≈ 17.8, 16.3); not-a-knot 7.085e-3, 2.64e-4, 8.4e-6
  (rates 26.8, 31.3); barycentric values 1.81e-3, 4.17e-7, 1.8e-13 and derivatives 1.80e-2, 9.35e-6,
  7.3e-12. Runge at 10/20/40 nodes: Chebyshev 0.269, 0.0376, 7.07e-4 (decreasing); uniform 0.300,
  8.58, 1.45e4 (growing). Tolerances: spline vs SciPy relative 1e-13; barycentric outside the span at
  17 nodes needs 1e-9 (values) and 1e-5 (derivatives), rounding amplified by extrapolation.
- Timings (Lean vs SciPy, `lake exe scileanbench`, median, error against `sin(1)`, or
  `sin(1) sin(2)` for the grid; never asserted): `interp.linear` (100 nodes) 29.7 µs vs 13.6 µs;
  `interp.spline` (100 nodes, not-a-knot) 73.6 µs vs 262 µs; `interp.lagrange` (20 Chebyshev nodes)
  15.4 µs vs 302 µs; `interp.grid2d` (20×20, linear) 174 µs vs 186 µs; errors agree to all printed
  digits. Each timed call samples, builds and evaluates once. In `interp.grid2d` the `y` coordinate is
  read once before the timed loop (it could be hoisted).
- Question for Tomáš (base API): `Interp1D` stores data only, so every `eval`, `deriv` and `integral`
  recomputes the spline moments (O(n) tridiagonal solve) or the barycentric weights (O(n²)); `k`
  evaluations cost O(k·n) for splines and O(k·n²) for Lagrange. A fit/eval split (an interpolant
  that stores the moments or weights) would give O(n + k log n) and O(n² + k n). It is the first item
  of "Decisions pending".
- Loose ends: the Spec lemmas for periodic and not-a-knot moments prove only the interior moment
  equations; the three over-long lines of the base `Interpolation.lean` (131, 137, 138);
  `Examples.lean:77` (the Chebyshev example) was re-wrapped; the unmarked `letI : Inhabited`
  workaround now also occurs in `Interp2D.eval` (still no §12 row, see Phase 2).

**Phase 4 (optimization).**

- `Proof: hard` theorems left `sorry`: none. Expected hard items turned out routine:
  `gdStep_rate` (the descent lemma and first-order convexity were proved in `Theory/GradientDescent.lean`,
  since Mathlib has none for `LipschitzWith L (gradient f)`) and `minimize1D_converged` (the Impl was
  built so that the bracket-invariant proof does not follow Brent's trial point). All eight base
  theorems show only the standard axioms (`#guard_msgs`). Remaining `sorry` warnings of the build:
  Phase 2's `Gauss` and Phase 3's `SplineError` only.
- GAP markers used: `GAP(N11)` (flat-index access) and `GAP(N16)` (norm bridge); no new gap.
- Timings (Lean vs SciPy 1.16.2, `lake exe scileanbench`, error / evals / median; never asserted):
  `optim.1d` 7.3e-9 / 18 / 5.3 µs vs 5.9e-10 / 11 / 171 µs; `optim.neldermead` 3.92e-7 / 205 /
  346 µs vs 3.92e-7 / 203 / 7.6 ms; `optim.gd` 0 / 15 / 22.6 µs (no SciPy counterpart);
  `optim.bfgs` 2.4e-11 / 51 / 268 µs vs 1.1e-12 / 41 / 8.6 ms; `optim.lbfgs` 1.3e-10 / 51 / 180 µs
  vs 2.8e-11 / 46 / 4.6 ms; `optim.newton` 1.2e-10 / 29 / 118 µs vs 7.3e-10 / 107 / 25.8 ms. Lean's
  `evals` count oracle calls including line-search trials, so counts are not comparable with
  SciPy's `nfev`.
- Questions for Tomáš (base API): `minimizeNewton_step` keeps `hinv` and `αs` unused and
  `gdStep_rate` keeps `hz` unused (drop them, or keep them for the reader?); `Config`'s rule that a
  zero tolerance disables a test does not fit Nelder–Mead (its two-part test needs positive
  tolerances; the default `cfg` is now SciPy's).
- Loose ends: the base `Optimization.lean` has lines over 100 characters (pre-existing; the base
  file is not changed by a phase). `L-BFGS` still allocates the direction and an `O(memory)` array
  per iteration; BFGS's in-place update was not verified (it goes through a flat copy of `H`).
