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
   surface of the example is two files in the owner's Topic/TopicSpec convention (owner decision of
   2026-11-16 21:07, which replaced the single file and "No `SchrodingerSpec.lean`"):
   `SciLeanExamples/Schrodinger.lean` (the problem and the program) and
   `SciLeanExamples/SchrodingerSpec.lean` (the guarantee: the two theorems, each proved by a
   one-line delegation to an internal theorem), both given below. They are the contract: a step
   never changes them; a needed change is a `decision`. The program file does not import the proof
   chain (only `Internal/Impl/GroundState`); the Theory files import `SciLeanExamples.Schrodinger`
   and use its `energy`, `IsState`, `groundEnergy` and `IsGroundState` directly, so there are no
   Theory copies of them. Everything else of the example is under
   `SciLeanExamples/Schrodinger/Internal/{Theory,Impl,Spec}/` (each example has its own `Internal`;
   there is no `SciLeanExamples/Internal/`).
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
   fields of the result (positive, normalized, what `energy` is); the
   statements about the iteration are separate (Phase 6), and the public energy and derivative
   theorems combine both through the uniform iteration bound (Phase 6 item 5).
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

## The human-level files (contract)

`SciLeanExamples/Schrodinger.lean` (the problem and the program) and
`SciLeanExamples/SchrodingerSpec.lean` (the guarantee), modules in the style of the library's public
files. The second holds the two theorems as one-line delegations to `Internal/Spec/Convergence.lean`
(written in Phase 1 with `sorry`, proved in Phase 6); the two program bodies were filled in
Phase 2. Until the owner's decision of 2026-11-16 21:07 they were one file.
The guarantee section is the owner's decision of 2026-11-16 13:34: Mathlib style (big-O and
`Tendsto` along a sequence of runs), stated in the grid size and the number of iterations only. The
owner's decision of 2026-11-16 14:55 made the contract smaller: `GroundState` has exactly the fields
`energy` and `state`, `groundState` has no `tol` and always runs exactly `iterations` steps (no
early stopping), and the theorem `groundState_energyError_isBigO` is gone, so the guarantee section
is exactly `groundState_energy_isBigO` and `groundState_expect_tendsto`. The residual bound
`(max i, |r[i]|) / (min i, u[i])` is an Internal definition (`energyError` in
`Internal/Impl/GroundState.lean`), computed from a state and not stored in the result. The files as
they stand, verbatim:

`SciLeanExamples/Schrodinger.lean`, verbatim:

````lean
module

public import SciLean
public import SciLeanExamples.Schrodinger.Internal.Impl.GroundState

/-!
# Example: how the ground-state energy of an electron on a ring responds to its potential

An electron on a ring of length `L` with potential `V lam`, where `lam` is a parameter. A function on
the ring is written as a function on the real line with period `L`. How fast does the ground-state
energy change with `lam`?

The same number is the ground-state energy of a crystal with cell length `L`: the lowest state of a
periodic potential has the period of the potential. That fact is not stated or proved here.

```lean
def V (lam x : Float) : Float :=
  lam * Float.cos (2 * 3.141592653589793 * x)
    + Float.cos (4 * 3.141592653589793 * x)

def dV (_lam x : Float) : Float :=
  Float.cos (2 * 3.141592653589793 * x)

#eval (groundState (V 1) 1 1000).expect (dV 1) 1
-- -0.048670
```

The guarantee is in `SciLeanExamples.SchrodingerSpec`: this number converges to the derivative of
the ground-state energy. The energy error is of the order of the squared grid spacing plus a term
that decays geometrically with the number of iterations, with the same rate on every grid. The
printed number converges to the derivative as the grid is refined and the iterations grow.
-/

@[expose] public section

open MeasureTheory Filter Topology NumLean

namespace SciLean.Examples.Schrodinger

/-! ## The problem -/

noncomputable section

/-- The energy of the wavefunction `ψ` on the ring, in units with $ħ = m = 1$. -/
def energy (V : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ‖deriv ψ x‖ ^ 2 / 2 + V x * ‖ψ x‖ ^ 2

/-- A state: a smooth wavefunction on the ring, that is, with period `L`, normalized over one
period. -/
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

/-- A computed ground state on the `n` nodes $x_i = i L / n$, $i = 0, …, n - 1$, of a ring of length
`L`. -/
structure GroundState (R : Type) {Rs : Type} [RealModelOps R Rs] (n : ℕ) where
  /-- The energy $h ∑_i ψ_i (Hψ)_i$ of `state` in the discrete problem, with $h = L / n$ and
  $H = -Δ_h / 2 + \mathrm{diag}(V(x_i))$, where $Δ_h$ is the periodic second difference. It is
  computed from `state` after the last iteration. -/
  energy : R
  /-- The wavefunction $ψ_i$ at the nodes. It is real and positive: a ground state is determined up
  to a phase. It is normalized, $h ∑_i ψ_i^2 = 1$. -/
  state : R^[n]

/-- Computes the ground state of $-ψ''/2 + V ψ$ with period `L` on `n` nodes, by exactly
`iterations` steps of inverse iteration.

* `V`: the potential, called once at each node $x_i = i L / n$.
* `L`: the length of the ring. It must be positive.
* `n`: the number of nodes. Use `n ≥ 3`, so that every node has two distinct neighbours.
* `iterations`: the number of steps, `100` by default. All of them are run; there is no
  convergence test.

Returns a `SciLean.Examples.Schrodinger.GroundState`: `state` is positive and normalized, and
`energy` is computed from `state`, not tracked during the iteration. In exact arithmetic this holds
for every `V`, `n ≥ 3` and number of iterations.

The method is inverse iteration with a fixed shift below the potential, started from the constant
function: each step solves a periodic tridiagonal system with the second difference on the ring
and normalizes. A step costs $O(n)$ time and memory, so the run costs $O(n \cdot k)$ for `k`
iterations. The energy error is of the order of $h^2$ plus a term that decays geometrically with
`iterations`, at a rate set by the gap between the two lowest energies; if the gap is small, raise
`iterations`.

For `n = 0` the state is empty and `energy` is `NaN`. For `n < 3`, or `L` not positive, nothing is
claimed. If a tridiagonal solve fails, which exact arithmetic excludes, the last iterate is kept and
the remaining steps are skipped.

```lean
def V (x : Float) : Float := Float.cos (2 * 3.141592653589793 * x)

#eval (groundState V 1 64).energy
-- -0.025322; the exact ground energy is -0.025302
```
-/
def groundState (V : R → R) (L : R) (n : ℕ) (iterations : ℕ := 100) : GroundState R n :=
  let u := Impl.Examples.Schrodinger.iterate V L n iterations
  { energy := Impl.Examples.Schrodinger.energy V L u, state := u }

/-- The expectation value $⟨ψ| f |ψ⟩$ of a function of the position, as the sum
$h ∑_i f(x_i) ψ_i^2$ with $h = L / n$ and $x_i = i L / n$.

* `s`: a result of `SciLean.Examples.Schrodinger.groundState`.
* `f`: the function, called once at each node.
* `L`: the length of the ring. It must be the `L` of the run that produced `s`; nothing checks it,
  and any other value gives the wrong nodes and the wrong weight.

Returns the sum, `NaN` for `n = 0`. It costs $O(n)$.

```lean
def V (x : Float) : Float := Float.cos (2 * 3.141592653589793 * x)

#eval (groundState V 1 64).expect V 1
-- -0.050588: the derivative of the ground energy of lam * V at lam = 1
```
-/
def GroundState.expect {n : ℕ} (s : GroundState R n) (f : R → R) (L : R) : R :=
  Impl.Examples.Schrodinger.expect s.state f L

end

end SciLean.Examples.Schrodinger
````

`SciLeanExamples/SchrodingerSpec.lean`, verbatim:

````lean
module

public import SciLeanExamples.Schrodinger
public import SciLeanExamples.Schrodinger.Internal.Spec.Convergence

/-!
# Convergence of the computed ground state

States when `SciLean.Examples.Schrodinger.groundState` and
`SciLean.Examples.Schrodinger.GroundState.expect` converge to the ground-state energy and to its
derivative in a parameter of the potential.

* `SciLean.Examples.Schrodinger.groundState_energy_isBigO`: the energy error is of the order of the
  squared grid spacing plus a geometrically decaying term in the number of iterations.
* `SciLean.Examples.Schrodinger.groundState_expect_tendsto`: the computed expectation value of the
  derivative of the potential converges to the derivative of the ground-state energy.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace SciLean.Examples.Schrodinger

open Asymptotics

variable (V dV : ℝ → ℝ → ℝ) (L lam : ℝ)

-- A sequence of runs: run `j` uses `n j` nodes and `k j` iterations.
variable (n k : ℕ → ℕ)

/-- The computed energy converges to the ground-state energy: along any sequence of runs on finer
and finer grids, the error is of the order of the squared grid spacing plus a term that decays
geometrically with the number of iterations, with a factor `q < 1` that is the same on every grid.
A ground state is assumed to exist. -/
theorem groundState_energy_isBigO (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L) (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hn : Tendsto n atTop atTop) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1,
      (fun j => (groundState (V lam) L (n j) (k j)).energy - groundEnergy (V lam) L)
        =O[atTop] fun j => (L / n j) ^ 2 + q ^ k j :=
  Spec.Examples.Schrodinger.groundState_energy_isBigO V L lam n k hV hL hVL hgs hn

/-- The computed expectation value of `dV` converges to the derivative of the ground-state energy
in `lam`, along any sequence of runs with finer and finer grids and more and more iterations. A
ground state and the derivative are assumed to exist. -/
theorem groundState_expect_tendsto (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam)
    (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam)
    (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => (groundState (V lam) L (n j) (k j)).expect (dV lam) L) atTop
      (𝓝 (deriv (fun lam => groundEnergy (V lam) L) lam)) :=
  Spec.Examples.Schrodinger.groundState_expect_tendsto V dV L lam n k hV hL hVL hdV hgs hE hn hk

end SciLean.Examples.Schrodinger
````

Notes on the contract:

- In the two theorems the solver appears only through its result along a sequence of runs
  (`n j` nodes, `k j` iterations; the run is exactly `k j` steps). `q < 1` in the energy theorem is
  the same on every grid (it is the square of the rate of Phase 6 item 5). Neither theorem has the
  residual bound `energyError` in its statement. The fixed-grid statement (the energy converges
  geometrically in the iterations on one grid) is implied by the `q ^ k j` term of
  `groundState_energy_isBigO`.
- Import structure: `Schrodinger.lean` imports `SciLean` and `Internal/Impl/GroundState` only. The
  Theory files of the proof chain import it for the four problem definitions; the Spec files import
  the Phase 2 facts `Internal/Spec/GroundState` about `iterate`, `energy` and `expect` (stated on
  the Impl objects), and keep their `open`s of `SciLean.Examples.Schrodinger` selective, because the
  discrete Impl `energy` must stay the one in scope. `SchrodingerSpec.lean` imports
  `Schrodinger.lean` and the end of the chain (`Internal/Spec/Convergence.lean`). The facts in
  the form of `groundState` and `GroundState.expect` are in `Internal/Spec/Result.lean`, imported
  only by `SciLeanExamples.lean`. Lemmas about `IsGroundState` stay in the Theory namespace, so
  they are applied explicitly (`IsGroundState.exists_pos hV hVL hL hψ`), not with dot notation.
- Only large `n` matters: `n j → ∞`, so `3 ≤ n j` eventually (every node has two distinct
  neighbours), and `=O[atTop]` absorbs the first runs.
- **Internal statements** (in `Internal/Spec/` or `Internal/Theory/`; the public ones follow from
  them and say less):
  - (a) fixed grid, `n ≥ 3`, any values `V xᵢ`:
    `∃ C q, 0 ≤ q ∧ q < 1 ∧ ∀ k, energyError (iterate k) ≤ C * q ^ k` (Phase 6 item 6), with
    `energyError` the Internal residual bound of the returned state;
  - (b) `∃ C, ∀ n k, 3 ≤ n → |energy - groundEnergy| ≤ C * (L / n) ^ 2 + energyError`
    (Phase 5 item 2, `C = M / (24 * c₀)`); only as far as Phases 5 and 6 use (a) and (b), so a
    version of the Internal residual lemmas may be dropped if the proofs do not need it;
  - (c) the uniform bound: `∃ q < 1, C', n₀, ∀ n ≥ n₀, ∀ k, energy - E₀ ≤ C' * q ^ (2 * k - 1)`,
    with `E₀` the lowest discrete energy (Phase 6 item 5).
- State convergence (the computed state is uniformly close to `‖ψ x‖` at the nodes) is proved
  internally and is not part of the human file; it is mentioned in the final report.

## Phase 1: Layout and skeleton [done]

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

## Phase 1 report [done]

**File map.**

- `SciLeanExamples.lean` (18 lines): the umbrella, one line per example.
- `SciLeanExamples/Usage.lean` (392) and `SciLeanExamples/UsageGeneral.lean` (166): the usage tour,
  moved from `SciLean/Examples.lean` and `SciLean/ExamplesGeneral.lean`; names and the namespace
  `SciLean.Examples` unchanged.
- `SciLeanExamples/Schrodinger.lean` (130 before the split into `Schrodinger.lean` and
  `SchrodingerSpec.lean`, see the Final report): the human file (the contract), as a module, with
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
    (hφ : ∀ i : Fin n, 0 < φ[i])
    (hc : ∀ i : Fin n, c ≤ (-(laplacian1D .periodic h φ)[i] / 2 + d[i] * φ[i]) / φ[i]) :
    c * ∑ i : Fin n, u[i] ^ 2 ≤
      ∑ i : Fin n, u[i] * (-(laplacian1D .periodic h u)[i] / 2 + d[i] * u[i]) := by
  sorry

theorem laplacian1D_periodic_form_le {n : ℕ} (h : ℝ) (d φ : ℝ^[n]) (c : ℝ)
    (hφ : ∀ i : Fin n, 0 < φ[i])
    (hc : ∀ i : Fin n, (-(laplacian1D .periodic h φ)[i] / 2 + d[i] * φ[i]) / φ[i] ≤ c) :
    ∑ i : Fin n, φ[i] * (-(laplacian1D .periodic h φ)[i] / 2 + d[i] * φ[i]) ≤
      c * ∑ i : Fin n, φ[i] ^ 2 := by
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

## Phase 2: The program [done]

- `SciLeanExamples/Schrodinger/Internal/Impl/…`: `groundState` by inverse iteration. The matrix is
  `H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`, `h = L / n`, as band data for
  `solveCyclicTridiagonal`; the shift is `σ = (min i, V xᵢ) - 1`, fixed, so that `H - σ` is
  symmetric, strictly diagonally dominant and at least the identity; start from the constant
  vector; each step solves `(H - σ) y = u` and normalizes to `h * ∑ i, u[i] ^ 2 = 1`; if the solve
  returns `none`, the previous iterate is kept. Returned: `state = u` and
  `energy = h * ∑ i, u[i] * (H u)[i]`, **recomputed from the returned state**. The loop runs exactly
  `iterations` steps (no early stopping). The residual bound
  `energyError = (max i, |r[i]|) / (min i, u[i])` with `r = H u - energy • u` is an Internal
  definition of a state, not a field of the result.
- `GroundState.expect`: `h * ∑ i, f xᵢ * state[i] ^ 2`.
- `…/Internal/Spec/GroundState.lean` (namespace `SciLean.Spec.Examples.Schrodinger`, imports only the
  Impl module, no `sorry`), at `ℝ`, for `0 < L`, every `n ≥ 3` and `iterations` (no hypothesis on
  `V`; `0 < L` is needed, since for `L ≤ 0` the normalization divides by `√` of a nonpositive number):
  the entries of `state` are positive (`iterate_pos`); `h * ∑ i, state[i] ^ 2 = 1`
  (`iterate_normalized`); `energy` is the expression above (`energy_eq`); `expect_eq`. They rest on
  the loop invariant `Good` (`loop_good`, `iterate_good`) and on `solve_pos` (a `some y` from
  `solveCyclicTridiagonal` with `u > 0` gives `y > 0`; via `solveCyclicTridiagonal_spec_real`, not
  through the `sorry` lemmas of `OperatorsSpec`). The forms for `groundState` and
  `GroundState.expect` (`groundState_state_pos`, `groundState_normalized`, `groundState_energy_eq`,
  `GroundState.expect_eq`) are one-line corollaries in `Internal/Spec/Result.lean`. There is no
  Spec lemma for `energyError` (the formula and its max/min lemmas were dropped as unused): Phase 5
  item 2 and Phase 6 item 6 prove what they need of it. Positivity: the constant vector is positive,
  and `(H - σ) y = u` with `u > 0` gives `y > 0` (look at the node where `y` is least; Phase 3 item
  5 may be used here by moving it forward).
- Tests (`SciLeanTests`, run by `scileantests`), at `Float`:
  - Mathieu check: for `V = lam * cos (2 * π * x)`, `L = 1`, the energy is
    `π² * a₀(lam / π²) / 2` with `a₀` the Mathieu characteristic value
    (`scipy.special.mathieu_a(0, q)`; add the values to the SciPy reference script). Agreement to
    the discretization error, observed order 2 under refinement.
  - Demo potential: `expect (dV lam)` against a centred difference of the computed energy in `lam`;
    observed order 2 of both under refinement; the energy after 100 and after 150 iterations agree
    (converged); entries positive.
- Done: the tests are in `SciLeanTests/Schrodinger.lean` (`SciLeanTests.Schrodinger.run`), `n = 16`,
  `32`, `64`, `128`, `L = 1`, default 100 iterations; the SciPy values (Mathieu at `lam = 1, 4`, and
  the demo-potential energy and `dE/dlam` at `lam = 1`, from a Fourier–Galerkin eigenproblem) are in
  `SciLeanTests/reference/plan_values.py`. The error bound is `K h²` (`K = 0.1` and `1.5` for
  Mathieu, `0.5` for the demo potential) and the observed order is `2`.
- Benchmark of rule 9 (`SciLeanTests/Bench.lean` problem `examples.schrodinger`, SciPy runner
  `schrodinger_demo` with `solve_banded`, Sherman–Morrison for the periodic corners). Measured:
  `n = 10⁵`, 100 iterations, `Float`, demo potential, 5 timed calls after a warm-up, two runs of
  both runners on the same machine: SciLean median `0.78 s` / `0.61 s` (min `0.61 s` / `0.58 s`),
  SciPy median `0.64 s` / `1.17 s` (min `0.63 s` / `0.88 s`). The ratio SciLean / SciPy is `0.5`–`1.2`
  (medians) and `0.7`–`1.0` (minima): within the `3×` target. Both energies differ from the
  continuum `-0.030692439159253963` by `1.57e-11` (the discretization error `h²`).
  The problem file is `SciLeanTests/bench/problems/examples.schrodinger.json` (tolerance `1e-9`).
- Complete the docstrings of the program section of the human file in the style of `CLAUDE.md`
  without changing the declarations; run the module example before committing it.
- Done: the docstrings of the program section are complete; the examples print `-0.048670`
  (module doc), `-0.025322` (`groundState`, exact `-0.025302`) and `-0.050588` (`expect`).
  Degenerate input: `n = 0` gives an empty state and a `NaN` energy, and a failed solve keeps the
  last iterate.
- Impl: `loop` is structurally recursive on a `fuel` counter (parameters before the colon);
  `energyErrorAt` and `energyError` are the Internal residual bound. The new `GAP(N8)` sites are
  listed in `design.md` §12.

## Phase 3: Discrete facts in the library [done]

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
   (for `h ≠ 0`, any `n ≥ 1`); hence `M` is injective.
- Done: items 1–5 are proved. The new Internal files are
  `FiniteDifferences/Internal/Theory/Periodic.lean`, `FiniteDifferences/Internal/Spec/Periodic.lean`
  and `Quadrature/Internal/Theory/RiemannSum.lean`. Items 1–4 and the Riemann-sum limit are the
  public theorems of the contract, now delegations. Item 5 has no public statement; later phases
  use the Internal names `Spec.FinDiff.laplacian1D_periodic_get` (entry formula),
  `Spec.FinDiff.laplacian1D_periodic_form_eq` (the form identity for `H = -Δ_h/2 + diag d`),
  `Spec.FinDiff.laplacian1D_periodic_maxPrinciple`, `Spec.FinDiff.laplacian1D_periodic_maxPrinciple_strict`
  and `Spec.FinDiff.laplacian1D_periodic_injective` (the example reaches them through
  `import SciLean`). Their statements, with `(M y)[i]` for
  `-(laplacian1D .periodic h y)[i] / 2 + d[i] * y[i]`, `d y z : ℝ^[n]`, `hd : ∀ i, 0 < d[i]`: the
  weak principle takes `h` and `hy : ∀ i, 0 ≤ (M y)[i]` and gives `0 ≤ y[i]`; the strict one also
  takes `hh : h ≠ 0` and `hpos : ∃ j, 0 < (M y)[j]` and gives `0 < y[i]`; injectivity takes
  `(M y)[i] = (M z)[i]` at every node and gives `y = z`. None of the three needs `NeZero n` (it
  comes from the index); `laplacian1D_periodic_form_eq` does. The condition `3 ≤ n` was not
  needed: the strict principle holds for every `n ≥ 1`, with `h ≠ 0`. The Theory counterparts are
  `Theory.FinDiff.periodic_maxPrinciple`, `periodic_maxPrinciple_strict` and
  `periodic_form_injective`, on `Fin n → ℝ` with `periodicSecondDiff`. `scripts/check_layout.py`
  still fails only on long proofs in `LinearAlgebra/DirectSpec.lean` and `EigenSpec.lean`, which
  this phase did not touch.

## Phase 4: The continuum facts [done]

`SciLeanExamples/Schrodinger/Internal/Theory/…`, Mathlib only (no NumLean).

1. **Real and complex.** For a `C²` periodic `u : ℝ → ℂ`, energy and squared norm are the sums of
   those of the real and imaginary parts (proved under `C¹`, which is weaker).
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
   `C²`). Proportionality of positive solutions is not needed and not proved: `ψ` is multiplied by
   a unit `c` so that `c * ψ 0` is purely imaginary; the real part of `c • ψ` is zero or a positive
   multiple of a real ground state, and the latter is excluded because it vanishes at `0` while a
   real ground state has no zero; so `c • ψ` is purely imaginary, its imaginary part is a real
   ground state of constant sign, and a further rotation by `±I` makes it positive. Result:
   `ψ = c • ρ` with `‖c‖ = 1`,
   `ρ : ℝ → ℝ` positive, `C⁴`, periodic, normalized, a solution with `E = groundEnergy V L`, and
   `‖ψ x‖ = ρ x`.
4. **Hellmann–Feynman** (`deriv_groundEnergy`). For a ground state `ψ` at `lam`:
   `groundEnergy (V mu) L ≤ energy (V mu) L ψ` for every `mu` (the energies are bounded below
   because `V mu` is bounded on the cell), with equality at `mu = lam`; the right side is
   differentiable at `lam` with derivative `∫ x in 0..L, dV lam x * ‖ψ x‖ ^ 2` (differentiation
   under the integral, dominated by a constant on a compact neighbourhood); with `hE`, the
   difference has a local minimum at `lam`, so the derivatives agree.
- Done: items 1–4 are proved, in `SciLeanExamples/Schrodinger/Internal/Theory/` (namespace
  `SciLean.Theory.Examples.Schrodinger`, Mathlib only). File map:
  - `Problem.lean`: the Theory copies of `energy`, `IsState`, `groundEnergy`, `IsGroundState`;
    scaling and phase invariance (`energy_const_mul`, `IsState.const_mul`, `IsGroundState.const_mul`),
    the Rayleigh bound (`mul_integral_le_energy`, `groundEnergy_mul_le_energy`), `bddBelow_energy`,
    `groundEnergy_le_energy`.
  - `RealParts.lean`: item 1 (`energy_eq_re_add_im`, `integral_norm_sq_eq_re_add_im`), `realEnergy`,
    `IsGroundState.realEnergy_re_and_im`, `isGroundState_ofReal`.
  - `PeriodicCalculus.lean`: periodic derivatives, integration by parts over a period
    (`integral_deriv_mul_deriv_of_periodic`), `periodicBump`, the fundamental lemma
    (`eq_zero_of_forall_integral_mul_eq_zero`).
  - `EulerLagrange.lean`: the first variation for real functions (`solution_of_isMin_real`) and the
    `C⁴` bootstrap (`contDiff_four_of_iteratedDeriv_two_eq`).
  - `GroundStateEquation.lean`: item 2 (`IsGroundState.eq`, `IsGroundState.contDiff_four`, and the
    real versions `IsGroundState.ofReal_eq`, `IsGroundState.ofReal_contDiff_four`).
  - `PositiveGroundState.lean`: item 3 (`IsGroundState.ofReal_ne_zero`, `ofReal_pos_or_neg`,
    `re_eq_zero_or`, `IsPosGroundState`, `IsGroundState.exists_pos`).
  - `HellmannFeynman.lean`: item 4 (`dV_eq_fderiv`, `continuous_dV`, `hasDerivAt_energy`,
    `deriv_groundEnergy`).

  Names Phase 5 uses. `IsGroundState.eq`: for `IsGroundState V L ψ` the equation
  `-iteratedDeriv 2 ψ x / 2 + V x * ψ x = groundEnergy V L * ψ x` holds for all `x`.
  `IsGroundState.contDiff_four`: `ψ` is `C⁴` when `V` is `C²`. `IsPosGroundState V L ρ`: a structure
  with fields `pos` (`0 < ρ x`), `contDiff` (`C⁴`), `periodic`, `normalized` (`∫ ρ² = 1` over a
  cell), `eq` (the equation with `groundEnergy V L`) and `isGroundState` (`ρ` as a complex function
  is a ground state). `IsGroundState.exists_pos` (`V` `C²`, periodic, `0 < L`): there are `c` with
  `‖c‖ = 1` and `ρ` with `IsPosGroundState V L ρ`, `ψ x = c * ρ x` and `‖ψ x‖ = ρ x`.
  `deriv_groundEnergy` (`V` jointly `C²`, `0 < L`, `dV` the partial derivative in `lam`, `ψ` a ground
  state at `lam`, `groundEnergy (V ·) L` differentiable at `lam`): its derivative is
  `∫ x in 0..L, dV lam x * ‖ψ x‖ ^ 2`. `groundEnergy_le_energy` (`V` continuous, `0 < L`,
  `IsState L φ`): `groundEnergy V L ≤ energy V L φ`.

  The one `Proof: hard` `sorry` is `IsGroundState.ofReal_ne_zero` (a real ground state has no zero),
  with the sketch under its docstring; `exists_pos` and everything that uses it depend on it.

  (Superseded by the owner's decision of 2026-11-16 21:07: the Theory copies were removed; the
  Theory files import `SciLeanExamples.Schrodinger` and use its four definitions directly. The
  paragraph below is the record before that.) The Theory definitions `energy`, `IsState`,
  `groundEnergy` and `IsGroundState` are Mathlib-only
  copies of the human file's, with identical bodies and fields, because the chain cannot import the
  human file. Connecting them to the human definitions (the human file's imports, and the conversion
  of `IsGroundState` and `groundEnergy` in the two delegated proofs) is left to Phase 6 and touches
  the contract. The two `IsState` structures are distinct types, so the two `groundEnergy` infima
  are equal only propositionally, and the hypotheses need a conversion. This is an owner decision
  for Phase 6: either the human file imports the proof chain and does a short conversion, or its
  definitions become `abbrev`s of the Theory ones. A step does not change the contract on its own.

## Phase 5: Convergence of the discretization [done]

`ρ` is the positive ground state of Phase 4, `φ` its samples on the grid, `c₀ = min ρ > 0`,
`τ = h² * M / 24` with `M` a bound of `ρ⁗` (`laplacian1D_consistent_periodic`), so that
`|(H φ)[i] / φ[i] - E| ≤ τ / c₀` at every node (`E = groundEnergy`). `⟨u, v⟩ = h * ∑ i, u[i] * v[i]`.
`s` is a result of `groundState`, `u = s.state`. The statements are in terms of the discrete energy
`R = ⟨u, H u⟩` of a normalized positive grid function, so that Phase 6 can use them for the
iterate, for the lowest eigenvector and for `s` alike. The residual bound `energyError` of `u` (the
Internal definition, not a field of `s`) appears only in (b).

1. Every normalized `u` has `⟨u, H u⟩ ≥ E - τ / c₀` (rule 8, first consequence, with the local
   energies of `φ`). So `E - τ / c₀ ≤ E₀ ≤ s.energy`, with `E₀` the lowest discrete energy.
2. `E₀ ≤ E + τ / c₀` (second consequence with `φ`, normalized, and minimality of `E₀`), and
   `s.energy - energyError u` is at most `E₀` (first consequence with `u` in the place of `φ`:
   `(H u)[i] / u[i] ≥ s.energy - energyError u`). Together with 1 this is the internal statement
   (b): `|s.energy - E| ≤ C * (L / n) ^ 2 + energyError u` with `C = M / (24 * c₀)`.
3. State convergence, in terms of `R`. By the transform with `φ` and 1, for a normalized positive
   `u` with `R = ⟨u, H u⟩`:
   `(1 / (2 * h)) * ∑ i, φ[i] * φ[i+1] * (w (i+1) - w i) ^ 2 ≤ R - E + τ / c₀`, `w = u / φ`.
   Hence `|w i - w j| ≤ sqrt (2 * L * (R - E + τ / c₀)) / c₀` for all `i j` (Cauchy–Schwarz along
   the grid). So `u` is uniformly close to `k • φ` for a constant `k`, and `k` is close to `1` by
   the two normalizations (`h * ∑ i, φ[i] ^ 2 → 1` by the Riemann sums) and positivity. Stated as:
   for every `ε > 0` there is `δ > 0` such that `L / n < δ` and `R - E < δ` imply
   `∀ i, |u[i] - ρ (x i)| < ε`. This is the only way the iteration enters the derivative theorem:
   through `R - E`, never through `energyError` or a maximum norm of the iterate.
4. The derivative, internal statement (d): `∀ ε > 0, ∃ δ > 0, ∀ n k, 3 ≤ n → L / n < δ →
   s.energy - E < δ → |s.expect (dV lam) L - deriv (fun lam => groundEnergy (V lam) L) lam| < ε`.
   By 3, the Riemann sum for `dV lam * ρ ^ 2` and `deriv_groundEnergy`.

- Done: items 1–4 are proved, as statements about a fixed positive ground state `ρ`. File map, in
  `SciLeanExamples/Schrodinger/Internal/`:
  - `Theory/Bounds.lean` (Mathlib only): `exists_forall_le_of_periodic`, `exists_abs_le_of_periodic`,
    and for `IsPosGroundState V L ρ` the bounds `exists_lower_bound` (`0 < c₀ ≤ ρ`),
    `exists_upper_bound` (`ρ ≤ c₁`) and `exists_iteratedDeriv_four_le` (`|ρ⁗| ≤ M`).
  - `Theory/GridSums.lean` (Mathlib only): `sq_sub_le_card_div_mul_sum_jumps` (Cauchy–Schwarz along
    the periodic grid, constant `n / c`) and `abs_sub_inv_sqrt_le` (a positive `w` with
    `h * ∑ (w φ)² = 1` and oscillation at most `D` is within `D` of `1 / √(h * ∑ φ²)`).
  - `Spec/Discretization.lean`: the local energies of the samples of `ρ` and items 1 and 2 in
    Rayleigh form.
  - `Spec/EnergyError.lean`: the entry lemmas for `energyError` and statement (b).
  - `Spec/StateConvergence.lean`: item 3.
  - `Spec/Derivative.lean`: item 4.

  Names Phase 6 uses, with `τ / c₀ = (L / n) ^ 2 * M / (24 * c₀)`, `c₀ ≤ ρ`, `|ρ⁗| ≤ M`, `0 < n`:
  - `groundEnergy_sub_mul_le_energy`: `(E - τ / c₀) * (h * ∑ u[i] ^ 2) ≤ energy u` for every `u`.
    `groundEnergy_sub_le_energy`: the same for `h * ∑ u[i] ^ 2 = 1`.
  - `le_groundEnergy_add`: if `c * (h * ∑ v[i] ^ 2) ≤ energy v` for every `v`, then
    `c ≤ E + τ / c₀`. Phase 6 applies it with `c = E₀`.
  - `abs_energy_sub_groundEnergy_le`: for a positive normalized `u`,
    `|energy u - E| ≤ M / (24 * c₀) * (L / n) ^ 2 + energyError u`.
    `exists_abs_energy_iterate_sub_groundEnergy_le`: the same for `iterate`, with one constant `C`
    for all `n ≥ 3` and `k`. The entry lemmas are `minEntry_pos`, `energyError_nonneg`,
    `energy_sub_energyError_le_localEnergy` and `energy_sub_energyError_mul_le_energy`.
  - `jumps_le`, `abs_ratio_sub_le`, `abs_sub_samples_le`: the fixed-grid estimates for a
    normalized `u`, in terms of the excess `T = energy u - E + τ / c₀`.
    `exists_delta_abs_sub_samples_lt`: for every `ε > 0` there is `δ > 0` such that, for every
    positive normalized `u` with `L / n < δ` and `energy u - E < δ`,
    `|u[i] - ρ (i L / n)| < ε` at every node. This is the statement Phase 6 uses for `φₕ` (item 4).
    `exists_delta_leftRiemannSum`: the Riemann sums of a continuous function converge, as a
    threshold on `L / n`.
  - `exists_posGroundState_deriv_eq`: a positive ground state `ρ` of `V lam` with
    `deriv (groundEnergy (V ·) L) lam = ∫ dV lam x * ρ x ^ 2`.
    `exists_delta_abs_expect_sub_deriv_lt`: statement (d) for every positive normalized `u`.
    `exists_delta_abs_expect_iterate_sub_deriv_lt`: statement (d) for `iterate`
    (`3 ≤ n`, `L / n < δ`, `energy - E < δ`). Only `energy - E` enters, never `energyError`.

  Settled details. No `E₀` is defined in Phase 5: items 1 and 2 are in Rayleigh form
  (`groundEnergy_sub_mul_le_energy`, `le_groundEnergy_add`), and Phase 6 applies
  `le_groundEnergy_add` with its own lowest discrete energy. `jumps_le` takes `[NeZero n]`
  (its statement uses `i + 1` on `Fin n`), and the other statements take `0 < n`.

  The statements use the Theory `groundEnergy`, `IsGroundState` and `IsPosGroundState` and the
  Impl `energy`, `expect` and `iterate`, so the conversion to the human definitions remains for
  Phase 6 (see the Phase 4 record; done by the owner's decision of 2026-11-16 21:07). The only `sorry` these statements reach is the Phase 4
  `Proof: hard` `IsGroundState.ofReal_ne_zero`, through `IsGroundState.exists_pos` (checked with
  `#print axioms`); `exists_delta_abs_sub_samples_lt` and the fixed-grid lemmas take `ρ` as a
  hypothesis and add no `sorry`. All six files are imported by `SciLeanExamples.lean`. When they
  were written none imported the human file; since the owner's decision of 2026-11-16 21:07 the
  Theory files import `SciLeanExamples.Schrodinger` and the Spec files reach it through them. For
  Phase 6, the discrete energy `R` of item 3 is `energy u` of the Impl,
  and a bound `energy u - E < δ` is obtained for `φₕ` from `le_groundEnergy_add` (`E₀ ≤ E + τ / c₀`).

## Phase 6: Convergence of the iteration [done]

`H`, `σ = (min i, V xᵢ) - 1`, `a = E₀ - σ`, `E₀` the lowest discrete energy, `φₕ` the positive
normalized discrete ground state, `⟨u, v⟩ = h * ∑ i, u[i] * v[i]`; `E`, `τ`, `c₀`, `ρ`, `φ` as in
Phase 5. At the end of the phase the two public theorems of the contract are proved from the
internal statements.

1. A unit vector of least discrete energy exists (finite dimension). Replacing its entries by
   their absolute values does not raise the energy (the off-diagonal entries of `H` are
   nonpositive), so there is a nonnegative one; it is an eigenvector, hence positive (a zero entry
   forces zero neighbours). This is `φₕ`, with `(H φₕ)[i] / φₕ[i] = E₀` exactly. By rule 8 with
   `φₕ` in the place of `φ`, the lowest eigenvalue is simple.
2. The spectral expansion. `H - σ` is symmetric positive definite (strictly diagonally dominant,
   at least the identity). Expand the start vector (the constant `1 / sqrt L`) in an orthonormal
   eigenbasis of `H` (spectral theorem for real symmetric matrices, Mathlib), with eigenvalues
   `E_j`, `E_0 = E₀`, coefficients `a_j`, and `μ_j = 1 / (E_j - σ)`. After `k` steps the
   normalized iterate has discrete energy
   `R - E₀ = (∑_{j≥1} (E_j - E₀) * a_j ^ 2 * μ_j ^ (2 * k)) / (∑_j a_j ^ 2 * μ_j ^ (2 * k))`.
   The exact solve is `solveCyclicTridiagonal` at `ℝ` (its specification; strict diagonal
   dominance), so the iterate is the exact inverse iteration.
3. The uniform gap. For `u` with `⟨u, φₕ⟩ = 0` and `⟨u, u⟩ = 1`, rule 8 with `φₕ` gives
   `⟨u, H u⟩ - E₀ = (1 / (2 * h)) * ∑ i, φₕ[i] * φₕ[i+1] * (w (i+1) - w i) ^ 2 ≥ (min φₕ) ^ 2 / 2 * D`,
   `w = u / φₕ`, `D = h * ∑ i, ((w (i+1) - w i) / h) ^ 2`. Orthogonality is
   `h * ∑ i, w i * φₕ[i] ^ 2 = 0`, so `w` takes both signs or vanishes somewhere, hence
   `max |w| ≤ sqrt (L * D)` (Cauchy–Schwarz along the grid), and
   `1 = h * ∑ i, φₕ[i] ^ 2 * w i ^ 2 ≤ L * D`. So every other discrete energy is at least
   `E₀ + (min φₕ) ^ 2 / (2 * L)`.
4. `min φₕ ≥ c₀ / 2` for all large `n`: `φₕ` is a normalized positive vector with `R = E₀ ≤ E + τ / c₀`
   (Phase 5 item 2), so the state-convergence estimate of Phase 5 item 3 applies to it. Hence the
   gap is at least `g = c₀ ^ 2 / (8 * L)` for all large `n`.
5. The uniform iteration bound, internal statement (c) (no `energyError`, no maximum norm).
   With `x = E_j - E₀ ≥ g`: `x * (a / (a + x)) ^ (2 * k) ≤ a * (a / (a + g)) ^ (2 * k - 1)`. So
   `R - E₀ ≤ a / a₀ ^ 2 * q ^ (2 * k - 1)` with `q = a / (a + g)` and
   `a₀ = ⟨start, φₕ⟩ ≥ sqrt L * min φₕ ≥ sqrt L * c₀ / 2`. `a` is bounded uniformly in `n`:
   `1 ≤ a ≤ E + τ / c₀ - min V + 1` (`E₀ ≥ min i, V xᵢ` since the kinetic term is nonnegative;
   `min i, V xᵢ ≥ min V`). So `q < 1` and the constant `C' = a / a₀ ^ 2` are uniform for large `n`.
6. The fixed grid, internal statement (a), for `n ≥ 3` and any values `V xᵢ`: by 1 the gap of this
   grid is positive; the iterate converges to `φₕ` at the geometric rate `q = a / (a + gap)` per
   step (item 2: `tan` of the angle contracts by `μ₁ / μ₀`), so the residual `max i, |r[i]|` is at
   most `C q ^ k` and the least entry of the iterate tends to `min φₕ > 0`; hence
   `energyError ≤ C' * q ^ k`. (a) is used only if Phase 5 item 2 (b) is; it is no longer a public
   theorem.
7. The public theorems: one-line delegations in `SciLeanExamples/SchrodingerSpec.lean` to internal
   theorems with the same statements (the internal theorems are proved from the items above).
   - `groundState_energy_isBigO`: for large `n`, Phase 5 items 1–2 and (c) give
     `E - τ / c₀ ≤ E₀ ≤ R ≤ E₀ + C' * q ^ (2 * k - 1) ≤ E + τ / c₀ + C' * q ^ (2 * k - 1)`, so
     `|R - E| ≤ h ^ 2 * M / 24 / c₀ + C'' * (q ^ 2) ^ k`; the public `q` is `q ^ 2`, and `=O[atTop]`
     absorbs the runs with small `n j`.
   - `groundState_expect_tendsto`: with `n j → ∞` and `k j → ∞` the bound of the previous item
     gives `R - E → 0`; Phase 5 item 4 (d) then gives the limit.
   - When the two theorems are proved, drop "Not proved yet." from their docstrings in
     `SciLeanExamples/SchrodingerSpec.lean` (the declarations stay as they are).

### Phase 6 record [done]

New files (all under `SciLeanExamples/Schrodinger/Internal/`, all imported by `SciLeanExamples.lean`):

- `Theory/InverseIteration.lean`: inverse iteration for a symmetric map with a gap, no eigenbasis:
  `inverseIteration_excess_mul_le`.
- `Theory/DiscreteHamiltonian.lean`: `discreteH` on `Fin n → ℝ` and its quadratic form.
- `Theory/DiscreteGroundState.lean`: item 1, `exists_pos_eigenvector`.
- `Theory/SpectralGap.lean`: item 3, `add_mul_sum_sq_le_of_orthogonal`, and simplicity
  `eq_smul_of_eigen`.
- `Spec/InverseIteration.lean`: the computed iterate is a positive multiple of the exact inverse
  iteration, `iterate_eq_smul`; `exactStep` and its lemmas; `energy_iterate_mul_eq`.
- `Spec/DiscreteGroundState.lean`: `exists_discreteGroundState`, `gap_of_discreteGroundState`,
  item 4 `exists_half_le_discreteGroundState`.
- `Spec/IterationBound.lean`: statement (c), `energy_iterate_sub_le` and
  `exists_energy_iterate_le`.
- `Spec/EnergyBound.lean`: `exists_abs_energy_iterate_sub_groundEnergy_le_pow`
  (`|R - E| ≤ C (L/n)² + K q^k` for every `k`, large `n`).
- `Spec/Convergence.lean`: the internal `groundState_energy_isBigO` and
  `groundState_expect_tendsto`, which the two public theorems delegate to.

Settled details:

- Item 2's eigenbasis expansion is replaced by splitting along `φₕ` and its orthogonal complement
  plus the gap (same bound).
- Simplicity of the lowest eigenvalue follows from the gap (`eq_smul_of_eigen`).
- Item 6, statement (a), is not proved: the public theorems use (c), not (b), as the item allows.
- The `k = 0` case goes through the energy of the start vector (`energy_iterate_zero_le`).

## Final report (end of Phase 6, in this note)

### File map

- `SciLeanExamples/Schrodinger.lean`: the problem and the program (`energy`, `IsState`,
  `groundEnergy`, `IsGroundState`, `GroundState`, `groundState`, `GroundState.expect`).
- `SciLeanExamples/SchrodingerSpec.lean`: the two public theorems, one-line delegations.
- `Internal/Impl/GroundState.lean`: the program (bands, inverse iteration, energy, expectation).
- `Internal/Theory/`: `Bounds` (bounds on the potential), `DiscreteGroundState`,
  `DiscreteHamiltonian`, `EulerLagrange`, `GridSums`, `GroundStateEquation`, `HellmannFeynman`,
  `InverseIteration`, `PeriodicCalculus`, `PositiveGroundState`, `Problem` (scaling, Rayleigh
  bound), `RealParts`, `SpectralGap`.
- `Internal/Spec/`: `GroundState` (Impl satisfies the specification), `Discretization`,
  `EnergyError`, `StateConvergence`, `Derivative`, `InverseIteration`, `DiscreteGroundState`,
  `IterationBound`, `EnergyBound`, `Convergence`, `Result`.

### Line counts (`wc -l`)

| Part | Lines |
| --- | --- |
| `Schrodinger.lean` | 134 |
| `SchrodingerSpec.lean` | 57 |
| `Internal/Theory` | 2068 |
| `Internal/Impl` | 107 |
| `Internal/Spec` | 2039 |

### Library lemmas used

`laplacian1D_periodic_get`, `laplacian1D_periodic_form_eq`, `laplacian1D_periodic_form_ge`,
`laplacian1D_periodic_injective`, the maximum principles (`periodic_maxPrinciple_strict`),
`laplacian1D_consistent_periodic`, `tendsto_leftRiemannSum`, `solveCyclicTridiagonal_spec_real`,
`solveCyclicTridiagonal_isSome_of_dominant`, `periodicSecondDiff_ground_state_transform`,
`sum_mul_periodicSecondDiff_comm`.

### Size of the example's own proofs

The two human files hold no proofs beyond the two one-line delegations. All proofs are in
`Internal/` (Theory and Spec): 4214 lines with statements and docstrings, of which Phase 6 added
1718 (Theory 754, Spec 964, from `wc -l` of the nine new files).

### `Proof: hard` items left

None. `IsGroundState.ofReal_ne_zero` (a real ground state has no zero;
`Internal/Theory/PositiveGroundState.lean`) was proved on 2026-11-17, after the plan finished. The
proof compares `a` with the positive test function `√(a² + δ)`: minimality bounds
`∫ a'² / (a² + δ)` independently of `δ` (`integral_deriv_sq_div_le`), while a zero of `a` makes
`log (a² + δ)` vary without bound as `δ → 0` (`log_sub_log_le`). No corner smoothing and no ODE
uniqueness. The hypothesis `Function.Periodic V L` was dropped from `ofReal_ne_zero`,
`ofReal_pos_or_neg`, `exists_phase_re_eq_zero` and `exists_phase_real_pos`, which do not need it.
`#print axioms` of both public theorems shows `propext`, `Classical.choice`, `Quot.sound` only.

### Tests

Fresh `lake exe scileantests`: all tests passed. Schrödinger checks: Mathieu at `lam = 1`: errors
`[3.27e-4, 8.1e-5, 2.0e-5, 5e-6]`, orders `[2.008, 2.002, 2.001]`; at `lam = 4`: errors
`[5.02e-3, 1.25e-3, 3.12e-4, 7.8e-5]`, orders `[2.008, 2.002, 2.001]`; demo energy errors
`[6.26e-4, 1.54e-4, 3.8e-5, 1.0e-5]`, orders `[2.021, 2.005, 2.001]`; demo expectation errors
`[5.79e-4, 1.44e-4, 3.6e-5, 9e-6]`, orders `[2.006, 2.001, 2.000]`.

### Benchmark

`lake exe scileanbench` on `examples.schrodinger` (`n = 10⁵`, 100 iterations, 5 timed calls) ran
here for SciLean only: median `1.79 s`, min `1.16 s`, error `1.57e-11`, 100 evals. The machine was
busy, so the timing is noisy. There is no SciPy runner here; for the comparison, Phase 2's
measurement above stands (SciLean / SciPy `0.5`–`1.2` on medians, within the `3×` target).

## Out of scope

Existence of the ground state; differentiability of the ground-state energy; Dirichlet walls;
Bloch states at `k ≠ 0` and the band structure; the derivative in the lattice constant; higher
dimensions; a rate for the derivative; rounding.
