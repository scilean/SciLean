# Schrödinger example: a computed ground-state energy derivative that provably converges (2026-11-16)

Workflow-allowed-escapes: sorry

Owner decisions of 2026-11-16 (Tomáš). SciLean gets examples in a top-level directory, and this is
the first one. It replaces `ai/notes/schrodinger_example_plan.md` (archived), whose theorem was
consistency only: after its Phase 1 the owner chose to prove **convergence of the method**, assuming
that a ground state exists, and to assume a smoother potential.

The problem: an electron in a 1D crystal, $-ψ''/2 + V_λ ψ = E ψ$ with periodic boundary conditions
on a cell of length `L`; the quantity is the derivative of the ground-state energy in the parameter
`lam` of the potential. The demo potential is `lam * cos (2 * π * x) + cos (4 * π * x)` on `L = 1`:
it has no closed-form solution (owner requirement: the result must not be reproducible from an
analytic formula). The single harmonic `lam * cos (2 * π * x)` is the Mathieu equation and is used
as a test against tabulated values only.

Read first: `README.md`, `CLAUDE.md` (documentation style), `ai/notes/design.md` §2.1–2.2,
`SciLean/FiniteDifferences/Operators.lean` and `OperatorsSpec.lean`, `SciLean/LinearAlgebra/Direct.lean`
(`solveCyclicTridiagonal`) and `DirectSpec.lean`, `SciLean/Quadrature/CompositeConvergence.lean`.

**Reference, read-only:** the skeleton of the archived plan is on the forge, branch of pull request
23 (`http://localhost:3000/lecopivo/SciLean/pulls/23`, last commit `1533b90`): the move of the usage
tour with all its reference updates, the human file as a module, and the statements
`laplacian1D_periodic_symm`, `laplacian1D_consistent_periodic`, `tendsto_riemannSum`. Copy from it
what fits; never base work on that branch. Its `laplacian1D_periodic_limit` is not wanted any more.

## Design rules (fixed by the owner)

1. **The human level is as small as possible and as readable as possible.** The whole public
   surface of the example is the one file `SciLeanExamples/Schrodinger.lean` given below (problem,
   program, guarantee; about 110 lines with docstrings). It is the contract: a step never changes
   it; a needed change is a `decision`. No `SchrodingerSpec.lean`. Everything else of the example is
   under `SciLeanExamples/Schrodinger/Internal/{Theory,Impl,Spec}/` (each example has its own
   `Internal`; there is no `SciLeanExamples/Internal/`).
2. **Examples are not in the library.** They live in the top-level directory `SciLeanExamples/`
   with the umbrella `SciLeanExamples.lean`, a Lake library `SciLeanExamples` of their own. The name
   is not `Examples` because Lake module roots are shared along the dependency chain (as with
   `SciLeanTests` and NumLean's `Tests`). Namespaces stay `SciLean.Examples.…`. `SciLeanTests` keeps
   its name.
3. **The specification states the problem as a physicist expects it; reductions are internal.**
   Wavefunctions are complex (`ℝ → ℂ`), a ground state is a state of least energy. That a ground
   state is a phase times a positive function is an internal lemma, never part of a public
   definition or hypothesis.
4. **Convergence of the method is proved; existence of the ground state is assumed.** The
   hypothesis is `∃ ψ, IsGroundState (V lam) L ψ`. No compactness argument, no existence proof.
   `hE` (the ground-state energy is differentiable at `lam`) stays a hypothesis of the derivative
   theorem: it rules out the degenerate cases; do not try to prove it.
5. **Consistency plus stability.** Consistency is the Taylor bound of the second difference on the
   samples of the ground state. Stability is the discrete ground-state transform (rule 8). The
   theorems about the discretization use the solver only through the facts of Phase 2 about the
   fields of the result (positive, normalized, what `energy` and `energyError` are); the theorem
   about the iteration is separate (Phase 6).
6. **Hypotheses on the potential:** `ContDiff ℝ 2 ↿V`, periodicity, and `HasDerivAt` linking `dV`
   to `V`. Integrability and domination follow from boundedness on the compact cell; no
   integrability hypothesis appears in a public statement.
7. **Reusable facts go to the library, not to the example** (project rule: reuse before define):
   the statements of Phase 3 are in `FiniteDifferences` and `Quadrature`, for general data. Search
   SciLean, NumLean and Mathlib before adding any of them. Scope limit: 1D, periodic, the second
   difference. Do not build a general framework.
8. **The ground-state transform.** For `φ : ℝ^[n]` with positive entries, any `u : ℝ^[n]`,
   `w i = u[i] / φ[i]`, `A = -laplacian1D .periodic h`, `n ≥ 3`:
   `∑ i, u[i] * (A u)[i] = ∑ i, (A φ)[i] / φ[i] * u[i] ^ 2 + (1 / h ^ 2) * ∑ i, φ[i] * φ[i+1] * (w (i+1) - w i) ^ 2`
   (indices modulo `n`). A diagonal term `V xᵢ` adds the same to both sides. Consequences used
   below: for `H = A / 2 + diag (V xᵢ)`, every `u` has
   `(min i, (H φ)[i] / φ[i]) * ∑ i, u[i] ^ 2 ≤ ∑ i, u[i] * (H u)[i]`, and
   `∑ i, φ[i] * (H φ)[i] ≤ (max i, (H φ)[i] / φ[i]) * ∑ i, φ[i] ^ 2`.
9. **Kernels, not flat loops** (project rule): the program is built from `FinDiff.laplacian1D`,
   `LinearAlgebra.solveCyclicTridiagonal` and NumLean array operations (sums, maximum, minimum); no
   hand-written index loop where a kernel exists; a missing NumLean operation is recorded as a gap
   (`design.md` §12). **Benchmark budget:** at `Float`, `n = 10⁵` nodes, the demo potential, 100
   iterations: record the time in `scileanbench` and compare with a NumPy/SciPy inverse iteration
   on `scipy.linalg.solve_banded` (reference script next to the other references); target within 3×.
10. Statements are readable (project rules): named binders before the colon, shared binders in
    `variable`, `let`-named constants, `R^[n]` with `x[i]`, full types.
11. Statements are at `R := ℝ`; the program is generic in `[RealModelOps R Rs]` and runs at `Float`.
    Nothing is claimed about rounding.
12. `sorry` is allowed in the skeleton of Phase 1 and afterwards only in theorems marked
    `Proof: hard` in this note (Phase 4 item 3). Every other statement is proved in its phase.

## The human-level file (contract)

`SciLeanExamples/Schrodinger.lean`, typechecked on 2026-11-16 against master as a plain file with
`import SciLean` (`sorry` bodies). Phase 1 turns it into a module in the style of the library's
public files; the declarations, their order and the docstrings stay.

````lean
import SciLean

/-!
# Example: how the ground-state energy of a crystal responds to its potential

An electron in a one-dimensional crystal with cell length `L` and potential `V lam`, where `lam` is
a parameter, for example the strength of one of the atoms. How fast does the ground-state energy
change with `lam`?

```lean
def V  (lam x : Float) : Float := lam * cos (2 * π * x) + cos (4 * π * x)
def dV (lam x : Float) : Float := cos (2 * π * x)

#eval (groundState (V 1) 1 1000).expect (dV 1) 1
```

The three theorems at the end say that this number converges to the derivative of the ground-state
energy: iterating drives the reported `energyError` to zero, and with a small `energyError` on a
fine grid both the energy and the number above are close to the exact ones.
-/

open MeasureTheory Filter Topology NumLean

namespace SciLean.Examples.Schrodinger

/-! ## The problem -/

noncomputable section

/-- The energy of the wavefunction `ψ` on one cell of the crystal, in units with $ħ = m = 1$. -/
def energy (V : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ‖deriv ψ x‖ ^ 2 / 2 + V x * ‖ψ x‖ ^ 2

/-- A state: a smooth wavefunction with the period of the crystal, normalized on one cell. -/
structure IsState (L : ℝ) (ψ : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  periodic : Function.Periodic ψ L
  normalized : ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2 = 1

/-- The ground-state energy: the least energy of a state. -/
def groundEnergy (V : ℝ → ℝ) (L : ℝ) : ℝ :=
  ⨅ ψ : {ψ : ℝ → ℂ // IsState L ψ}, energy V L ψ

/-- A ground state: a state of least energy. -/
structure IsGroundState (V : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℂ) : Prop extends IsState L ψ where
  energy_eq : energy V L ψ = groundEnergy V L

end

/-! ## The program -/

section
variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- A computed ground state on the `n` nodes $x_i = i L / n$. -/
structure GroundState (R : Type) {Rs : Type} [RealModelOps R Rs] (n : ℕ) where
  /-- The energy of `state` in the discrete problem. -/
  energy : R
  /-- The wavefunction at the nodes. It is real and positive: a ground state is determined up to a
  phase. -/
  state : R^[n]
  /-- A bound, computed from `state`, for how far `energy` is above the lowest energy of the
  discrete problem. -/
  energyError : R

/-- Computes the ground state of $-ψ''/2 + V ψ$ with period `L` on `n` nodes, by at most
`iterations` steps of inverse iteration. Stops early once `energyError` is at most `tol`. -/
def groundState (V : R → R) (L : R) (n : ℕ) (iterations : ℕ := 100) (tol : R := 0) :
    GroundState R n := sorry

/-- The expectation value $⟨ψ| f |ψ⟩$ of a function of the position. -/
def GroundState.expect {n : ℕ} (s : GroundState R n) (f : R → R) (L : R) : R := sorry

end

/-! ## The guarantee -/

variable (V dV : ℝ → ℝ → ℝ) (L lam : ℝ)

/-- The iteration converges: on a fixed grid, the error bound tends to zero as the number of
iterations grows. -/
theorem groundState_energyError_tendsto (hL : 0 < L) (n : ℕ) (hn : 3 ≤ n) :
    Tendsto (fun k => (groundState (V lam) L n k).energyError) atTop (𝓝 0) := sorry

/-- The computed energy is second order accurate: if a ground state exists, the error is at most a
constant times the square of the grid spacing, plus the reported error bound. -/
theorem groundState_energy_error (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L) (hgs : ∃ ψ, IsGroundState (V lam) L ψ) :
    ∃ C : ℝ, ∀ (n k : ℕ) (tol : ℝ), 3 ≤ n →
      let s := groundState (V lam) L n k tol
      |s.energy - groundEnergy (V lam) L| ≤ C * (L / n) ^ 2 + s.energyError := sorry

/-- The computed expectation value of `dV` converges to the derivative of the ground-state energy
in `lam`: it is as close as wanted once the grid is fine and the reported error bound is small. It
is assumed that a ground state exists and that the derivative exists. -/
theorem groundState_expect_error (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam)
    (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam) :
    ∀ ε > 0, ∃ δ > 0, ∀ (n k : ℕ) (tol : ℝ), 3 ≤ n →
      let s := groundState (V lam) L n k tol
      L / n < δ → s.energyError < δ →
      |s.expect (dV lam) L - deriv (fun lam => groundEnergy (V lam) L) lam| < ε := sorry

end SciLean.Examples.Schrodinger
````

Notes on the contract:

- `groundState_energyError_tendsto` is about the iteration alone: no hypothesis on `V`.
- In the two other theorems the solver appears only through its result, for every `n ≥ 3`, every
  number of iterations and every `tol`: they are bounds for whatever the program returned.
- `3 ≤ n`: every node has two distinct neighbours. Smaller grids are not covered.
- State convergence (the computed state is uniformly close to `‖ψ x‖` at the nodes) is proved
  internally and is not part of the human file; it is mentioned in the final report.

## Phase 1: Layout and skeleton

- **The examples directory.** `SciLean/Examples.lean` and `SciLean/ExamplesGeneral.lean` (the usage
  tour at `Float`) move to `SciLeanExamples/Usage.lean` and `SciLeanExamples/UsageGeneral.lean`;
  declaration names and namespaces do not change (`SciLean.Examples.sqrt2` stays).
  `SciLeanExamples.lean` is the umbrella: a short list of the examples with one line each.
  `lakefile.toml`: a `lean_lib` named `SciLeanExamples` (not a default target is fine if the tests
  import it; say which). Update `SciLeanTests`, `README.md`, the module doc of `SciLean.lean` and
  every other reference.
- `scripts/check_layout.py`: the rules for public files (line limit, no long proofs, the docs
  check) also apply to `SciLeanExamples/*.lean`; every such file is imported by
  `SciLeanExamples.lean`; files under an `Internal` directory are exempt as in the library.
- **The human file** as above, with `sorry` bodies, as a module.
- **Library statements** (`sorry`), each with a docstring:
  1. `laplacian1D_periodic_symm` and `laplacian1D_consistent_periodic` in
     `FiniteDifferences/OperatorsSpec.lean`, as on the reference branch.
  2. The Riemann-sum limit on the uniform periodic grid, in `Quadrature` (the file that fits, for
     example `CompositeConvergence.lean`), with a name that says which rule it is (left-endpoint
     composite rule); as `tendsto_riemannSum` on the reference branch.
  3. The ground-state transform of rule 8 and its two consequences, in `FiniteDifferences` (a new
     topic file if `OperatorsSpec.lean` gets near the line limit).
- Report in this note: the file map and the library statements as written.

## Phase 1 report

**File map.**

- `SciLeanExamples.lean` (18 lines): the umbrella, one line per example.
- `SciLeanExamples/Usage.lean` (392) and `SciLeanExamples/UsageGeneral.lean` (166): the usage tour,
  moved from `SciLean/Examples.lean` and `SciLean/ExamplesGeneral.lean`; names and the namespace
  `SciLean.Examples` unchanged.
- `SciLeanExamples/Schrodinger.lean` (130): the human file (the contract), as a module, with
  `sorry` bodies. Its guarantee section is the owner's of 2026-11-16 13:34. The docstrings of
  `groundState` and `GroundState.expect` end with "Not implemented yet.", those of the three
  theorems with "Not proved yet.".
- `lakefile.toml`: `[[lean_lib]] SciLeanExamples`, not a default target. `SciLeanTests/Smoke.lean`
  imports `SciLeanExamples`, so `lake build SciLeanTests` builds every example; the smoke test
  also has two `example`s of the Schrödinger program at `Float`.
- `scripts/check_layout.py` (90 lines) now also checks `SciLeanExamples.lean` and every
  `SciLeanExamples/*.lean`: at most 400 lines, no long proof, the docs check (banned wording), and
  that `SciLeanExamples.lean` imports each of them as `public import SciLeanExamples.<Name>`.
  Files under `SciLeanExamples/<Name>/Internal/` are exempt; any other nested `.lean` file under
  `SciLeanExamples/<Name>/` is reported.
- `SciLean/FiniteDifferences/OperatorsSpec.lean` (250 lines): the section `### Periodic grids`
  with the five statements below, and the import `Mathlib.Algebra.Ring.Periodic`.
- `SciLean/Quadrature/CompositeConvergence.lean` (102 lines): `tendsto_leftRiemannSum`.

**Library statements as written** (all proved by `sorry`, each with a docstring ending "Not proved
yet." and a `--` proof sketch; see the files for those).

In `SciLean/FiniteDifferences/OperatorsSpec.lean`, namespace `SciLean.FinDiff`:

```lean
theorem laplacian1D_periodic_symm {n : ℕ} (h : ℝ) (u v : ℝ^[n]) :
    ∑ i : Fin n, v[i] * (laplacian1D .periodic h u)[i] =
      ∑ i : Fin n, (laplacian1D .periodic h v)[i] * u[i] := by
  sorry

theorem laplacian1D_consistent_periodic {n : ℕ} (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (x₀ h M : ℝ) (hh : 0 < h) (hfp : Function.Periodic f (n * h))
    (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = f (x₀ + (i : ℕ) * h)) (i : Fin n) :
    |(laplacian1D .periodic h u)[i] - iteratedDeriv 2 f (x₀ + (i : ℕ) * h)| ≤
      h ^ 2 * M / 12 := by
  sorry

theorem laplacian1D_periodic_ground_state_transform {n : ℕ} [NeZero n] (h : ℝ) (φ u : ℝ^[n])
    (hφ : ∀ i : Fin n, 0 < φ[i]) :
    let w : Fin n → ℝ := fun i => u[i] / φ[i]
    ∑ i : Fin n, u[i] * -(laplacian1D .periodic h u)[i] =
      ∑ i : Fin n, -(laplacian1D .periodic h φ)[i] / φ[i] * u[i] ^ 2 +
        1 / h ^ 2 * ∑ i : Fin n, φ[i] * φ[i + 1] * (w (i + 1) - w i) ^ 2 := by
  sorry

theorem laplacian1D_periodic_form_ge {n : ℕ} (h : ℝ) (d φ u : ℝ^[n]) (c : ℝ)
    (hφ : ∀ i : Fin n, 0 < φ[i]) :
    let H : ℝ^[n] → Fin n → ℝ := fun v i => -(laplacian1D .periodic h v)[i] / 2 + d[i] * v[i]
    (∀ i : Fin n, c ≤ H φ i / φ[i]) →
      c * ∑ i : Fin n, u[i] ^ 2 ≤ ∑ i : Fin n, u[i] * H u i := by
  sorry

theorem laplacian1D_periodic_form_le {n : ℕ} (h : ℝ) (d φ : ℝ^[n]) (c : ℝ)
    (hφ : ∀ i : Fin n, 0 < φ[i]) :
    let H : ℝ^[n] → Fin n → ℝ := fun v i => -(laplacian1D .periodic h v)[i] / 2 + d[i] * v[i]
    (∀ i : Fin n, H φ i / φ[i] ≤ c) →
      ∑ i : Fin n, φ[i] * H φ i ≤ c * ∑ i : Fin n, φ[i] ^ 2 := by
  sorry
```

In `SciLean/Quadrature/CompositeConvergence.lean`, namespace `SciLean.Quad`:

```lean
open Filter Topology in
theorem tendsto_leftRiemannSum (f : ℝ → ℝ) (hf : Continuous f) (L : ℝ) :
    Tendsto (fun n : ℕ => L / n * ∑ i : Fin n, f (i * L / n)) atTop
      (𝓝 (∫ x in (0 : ℝ)..L, f x)) := by
  sorry
```

**Details settled in this phase.**

- The transform has no `3 ≤ n`: it holds for every `n ≥ 1` and every `h`, with `[NeZero n]` so
  that `i + 1` makes sense on `Fin n`. The two consequences state the bound `c` on the local energy
  `H φ i / φ[i]` (for `_ge` a lower bound, for `_le` an upper one) instead of `min`/`max`; `c` can
  be taken as the least or greatest local energy. `_le` needs neither `u` nor `NeZero`.
- The Riemann-sum statement is named `tendsto_leftRiemannSum` (after the rule) and is stated for
  every `L`, with no rate.
- No new FiniteDifferences topic file: `OperatorsSpec.lean` stays at 250 lines.
- The human file carries "Not implemented yet." / "Not proved yet." lines in its docstrings.

**For the owner.** The `Workflow-allowed-paths` header of the paused stiff plan
(`ai/notes/scilean_reborn_stiff_plan.md`) does not list `SciLeanExamples/`, but its examples phase
would edit `SciLeanExamples/UsageGeneral.lean`; add the path (and `SciLeanExamples.lean`) before
resuming it.

## Phase 2: The program

- `SciLeanExamples/Schrodinger/Internal/Impl/…`: `groundState` by inverse iteration. The matrix is
  `H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`, `h = L / n`, as band data for
  `solveCyclicTridiagonal`; the shift is `σ = (min i, V xᵢ) - 1`, fixed, so that `H - σ` is
  symmetric, strictly diagonally dominant and at least the identity; start from the constant
  vector; each step solves `(H - σ) y = u` and normalizes to `h * ∑ i, u[i] ^ 2 = 1`; if the solve
  returns `none`, the previous iterate is kept. Returned: `state = u`,
  `energy = h * ∑ i, u[i] * (H u)[i]`, and
  `energyError = (max i, |r[i]|) / (min i, u[i])` with `r = H u - energy • u`, all **recomputed
  from the returned state**. The loop runs at most `iterations` steps and stops once
  `energyError ≤ tol`.
- `GroundState.expect`: `h * ∑ i, f xᵢ * state[i] ^ 2`.
- `…/Internal/Spec/…`, at `ℝ`, for every `n ≥ 3`, `iterations`, `tol` (no hypothesis on `V`):
  the entries of `state` are positive; `h * ∑ i, state[i] ^ 2 = 1`; `energy` and `energyError`
  are the expressions above; `GroundState.expect_eq`. Positivity: the constant vector is positive,
  and `(H - σ) y = u` with `u > 0` gives `y > 0` (look at the node where `y` is least; Phase 3 item
  5 may be used here by moving it forward).
- Tests (`SciLeanTests`, run by `scileantests`), at `Float`:
  - Mathieu check: for `V = lam * cos (2 * π * x)`, `L = 1`, the energy is
    `π² * a₀(lam / π²) / 2` with `a₀` the Mathieu characteristic value
    (`scipy.special.mathieu_a(0, q)`; add the values to the SciPy reference script). Agreement to
    the discretization error, observed order 2 under refinement.
  - Demo potential: `expect (dV lam)` against a centred difference of the computed energy in `lam`;
    observed order 2 of both under refinement; `energyError` small after 100 iterations; entries
    positive.
- Benchmark of rule 9.
- Complete the docstrings of the program section of the human file in the style of `CLAUDE.md`
  without changing the declarations; run the module example before committing it.

## Phase 3: Discrete facts in the library

Proofs under `FiniteDifferences/Internal/` and `Quadrature/Internal/`.

1. `laplacian1D_periodic_symm` (reindexing a sum over `Fin n` modulo `n`).
2. `laplacian1D_consistent_periodic` (the existing Taylor bound at every node).
3. The Riemann-sum limit (uniform continuity on the compact cell, if Mathlib has no ready
   statement).
4. The ground-state transform and its two consequences (rule 8): expand both sides; the cross
   terms are `-(1 / h ^ 2) * ∑ i, u[i] * u[i+1]` twice on the left, and on the right
   `φ[i] * φ[i+1] * (w (i+1) - w i) ^ 2 = u[i+1] ^ 2 * φ[i] / φ[i+1] - 2 * u[i] * u[i+1] + u[i] ^ 2 * φ[i+1] / φ[i]`.
5. Discrete maximum principle for `M = A / 2 + diag d` with `d i > 0` (`A` as in rule 8): if
   `(M y)[i] ≥ 0` for all `i` then `y[i] ≥ 0` for all `i`, strictly if also some `(M y)[i] > 0`
   (`n ≥ 3`); hence `M` is injective.

## Phase 4: The continuum facts

`SciLeanExamples/Schrodinger/Internal/Theory/…`, Mathlib only (no NumLean).

1. **Real and complex.** For a `C²` periodic `u : ℝ → ℂ`, energy and squared norm are the sums of
   those of the real and imaginary parts.
2. **A ground state solves the equation.** If `IsGroundState V L ψ`, then
   `-ψ''/2 + V ψ = E ψ` with `E = groundEnergy V L` (first variation with `C²` periodic
   perturbations, integration by parts over the period, fundamental lemma). With `V` of class `C²`
   in `x`, the solution is `C⁴` (the equation gives `ψ''` as a `C²` function).
3. **A ground state is a phase times a positive function** (`Proof: hard` allowed). By 1 and 2 the
   real and imaginary parts are real solutions with the same `E`, each a least-energy function or
   zero. A real least-energy solution `u ≠ 0` has no zero. Sketch: at a zero `x₀` the derivative is
   not zero (otherwise `u = 0` by uniqueness for the linear ODE); `|u|` has the same energy and
   norm and a corner at `x₀`; replacing the corner on `[x₀ - ε, x₀ + ε]` by a `C²` blend lowers the
   kinetic term by an amount of order `ε` and changes the other terms by order `ε³`, which
   contradicts minimality (the other corners are treated the same way, so the trial function is
   `C²`). Two positive solutions with the same `E` are proportional (their Wronskian is constant
   and both are periodic; or the continuum form of rule 8). Result: `ψ = c • ρ` with `‖c‖ = 1`,
   `ρ : ℝ → ℝ` positive, `C⁴`, periodic, normalized, a solution with `E = groundEnergy V L`, and
   `‖ψ x‖ = ρ x`.
4. **Hellmann–Feynman** (`deriv_groundEnergy`). For a ground state `ψ` at `lam`:
   `groundEnergy (V mu) L ≤ energy (V mu) L ψ` for every `mu` (the energies are bounded below
   because `V mu` is bounded on the cell), with equality at `mu = lam`; the right side is
   differentiable at `lam` with derivative `∫ x in 0..L, dV lam x * ‖ψ x‖ ^ 2` (differentiation
   under the integral, dominated by a constant on a compact neighbourhood); with `hE`, the
   difference has a local minimum at `lam`, so the derivatives agree.

## Phase 5: Convergence of the discretization

`ρ` is the positive ground state of Phase 4, `φ` its samples on the grid, `c₀ = min ρ > 0`,
`τ = h² * M / 24` with `M` a bound of `ρ⁗` (`laplacian1D_consistent_periodic`), so that
`|(H φ)[i] / φ[i] - E| ≤ τ / c₀` at every node. `s` is a result of `groundState`, `u = s.state`.

1. `E - τ / c₀ ≤ s.energy` (rule 8, first consequence, with the normalization of `u`).
2. The lowest discrete energy is at most `E + τ / c₀` (second consequence), and
   `s.energy - s.energyError` is at most the lowest discrete energy (first consequence with `u` in
   the place of `φ`: `(H u)[i] / u[i] ≥ s.energy - s.energyError`). Together with 1:
   `groundState_energy_error` with `C = M / (24 * c₀)`.
3. State convergence. By the transform and 1–2,
   `(1 / (2 * h)) * ∑ i, φ[i] * φ[i+1] * (w (i+1) - w i) ^ 2 ≤ s.energyError + 2 * τ / c₀`, hence
   `|w i - w j| ≤ sqrt (2 * L * (s.energyError + 2 * τ / c₀)) / c₀` for all `i j` (Cauchy–Schwarz
   along the grid). So `u` is uniformly close to `k • φ` for a constant `k`, and `k` is close to
   `1` by the two normalizations (`h * ∑ i, φ[i] ^ 2 → 1` by the Riemann sums) and positivity.
   Stated in the `ε`–`δ` form of the contract.
4. `groundState_expect_error`: 3, the Riemann sum for `dV lam * ρ ^ 2`, and `deriv_groundEnergy`.

## Phase 6: Convergence of the iteration

`groundState_energyError_tendsto`, for a fixed grid with `n ≥ 3` and any values `V xᵢ`.

1. A unit vector of least discrete energy exists (finite dimension). Replacing its entries by
   their absolute values does not raise the energy (the off-diagonal entries of `H` are
   nonpositive), so there is a nonnegative one; it is an eigenvector, hence positive (a zero entry
   forces zero neighbours). By rule 8 with this vector as `φ`, the lowest eigenvalue is simple.
2. `H - σ` is symmetric positive definite; by the spectral theorem for real symmetric matrices
   (Mathlib) and 1, inverse iteration from the constant vector, which is not orthogonal to the
   positive eigenvector, converges to it after normalization.
3. Hence the residual tends to zero and the least entry of the iterate tends to the least entry of
   the positive eigenvector, so `energyError → 0`. The exact solve is
   `solveCyclicTridiagonal` at `ℝ` (its specification; strict diagonal dominance).

## Final report (end of Phase 6, in this note)

The file map; line counts of the human file and of `Internal/`; which library lemmas the example
used and how many lines its own proofs took; the `Proof: hard` items left, if any; test and
benchmark numbers.

## Out of scope

Existence of the ground state; differentiability of the ground-state energy; Dirichlet walls;
Bloch states at `k ≠ 0` and the band structure; the derivative in the lattice constant; higher
dimensions; a rate for the derivative; rounding.
