# Schrödinger example: consistency of a ground-state energy derivative (2026-11-16)

Workflow-allowed-escapes: sorry
Workflow-archived: 2026-11-16, replaced by `schrodinger_convergence_plan.md` after its Phase 1 (the theorem changed from consistency to convergence, and the examples moved to the top-level `SciLeanExamples/`). Its Phase 1 skeleton is pull request 23 on the forge, kept as a read-only reference.

Owner decisions of 2026-11-16 (Tomáš). SciLean gets an `Examples` area, and this is its first
example. Its purpose is to show that SciLean makes **consistency** statements easy: a short
specification on Mathlib types, a short program, and one theorem saying that if the computed
results converge under grid refinement, they converge to the specified quantity.

The problem: an electron in a 1D crystal, $-ψ''/2 + V_λ ψ = E ψ$ with periodic boundary conditions
on a cell of length `L`; the quantity is the derivative of the ground-state energy in the parameter
`lam` of the potential. The demo potential is `lam * cos (2 * π * x) + cos (4 * π * x)` on `L = 1`:
it has no closed-form solution (owner requirement: the result must not be reproducible from an
analytic formula). The single harmonic `lam * cos (2 * π * x)` is the Mathieu equation and is used
as a test against tabulated values only.

Read first: `README.md`, `CLAUDE.md` (documentation style), `ai/notes/design.md` §2.1–2.2,
`SciLean/FiniteDifferences/Operators.lean` and `OperatorsSpec.lean`, `SciLean/LinearAlgebra/Direct.lean`
(`solveCyclicTridiagonal`), `SciLean/Quadrature/CompositeConvergence.lean`.

## Design rules (fixed by the owner)

1. **The human level is as small as possible and as readable as possible.** The whole public
   surface of the example is the one file `SciLean/Examples/Schrodinger.lean` given below (problem,
   program, guarantee; about 110 lines with docstrings). It is the contract: a step never changes
   it; a needed change is a `decision`. No `SchrodingerSpec.lean`: for an example one file reads
   better than a topic pair. Everything else is under `SciLean/Examples/Internal/`.
2. **The specification states the problem as a physicist expects it; reductions are internal.**
   Wavefunctions are complex (`ℝ → ℂ`), a ground state is a state of least energy. That the ground
   state can be taken real and positive, and that a positive eigenfunction is a ground state, are
   internal lemmas, never part of a public definition.
3. **Consistency only, no convergence proof.** Convergence of the computed energies and states is a
   hypothesis (`GroundState.ConvergesTo`). Nothing is proved about the convergence of the grid
   refinement, of the eigen-iteration, or about existence of a ground state.
4. **The theorem does not depend on the eigensolver.** The only fact about `groundState` used in
   the proofs is what its `residualNorm` field is (`groundState_residualNorm`, internal). No
   discrete spectral theory (no discrete Hellmann–Feynman, no convergence of inverse iteration).
5. **`hE` stays.** `groundState_expect_consistent` assumes that the ground-state energy is
   differentiable at `lam`. This rules out the degenerate cases (level crossings); do not try to
   prove it (it needs compactness and perturbation theory) and do not replace it by a hypothesis on
   a family of ground states.
6. **Hypotheses on the potential:** `ContDiff ℝ 1 ↿V`, periodicity, and `HasDerivAt` linking `dV`
   to `V`. Integrability and domination follow from boundedness on the compact cell; no
   integrability hypothesis appears in a public statement.
7. **Reusable facts go to the library, not to the example** (project rule: reuse before define).
   The summation by parts, the consistency at every node of a periodic grid, the Riemann sums and
   the limit lemma of Phase 3 are stated in `FiniteDifferences` (and `Quadrature` if a quadrature
   fact is missing), for general data; the example applies them in a few lines. Search SciLean,
   NumLean and Mathlib before adding any of them. Scope limit: 1D, periodic, linear operators with
   a symmetric stencil. Do not build a general consistency framework.
8. **Kernels, not flat loops** (project rule): the program is built from `FinDiff.laplacian1D`,
   `LinearAlgebra.solveCyclicTridiagonal` and NumLean array operations; no hand-written index loop
   where a kernel exists; a missing NumLean operation is recorded as a gap (`design.md` §12).
   **Benchmark budget:** at `Float`, `n = 10⁵` nodes, the demo potential, default configuration:
   record the time in `scileanbench` and compare with a NumPy/SciPy inverse iteration on
   `scipy.linalg.solve_banded` (reference script next to the other references); target within 3×.
9. Statements are readable (project rules): named binders before the colon, shared binders in
   `variable`, `let`-named constants, `R^[n]` with `x[i]`, full types.
10. Statements are at `R := ℝ`; the program is generic in `[RealModelOps R Rs]` and runs at `Float`.
    Nothing is claimed about rounding.

## The human-level file (contract)

`SciLean/Examples/Schrodinger.lean`, typechecked on 2026-11-16 against master `411534c` as a plain
file with `import SciLean` (`sorry` bodies). Phase 1 turns it into a module in the style of the
other public files; the declarations, their order and the docstrings stay.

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

`groundState_expect_consistent` says what this number is: if the computed states converge as the
grid is refined, the number converges to the derivative of the ground-state energy.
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
  /-- The energy. -/
  energy : R
  /-- The wavefunction at the nodes. It is real: a ground state is determined up to a phase. -/
  state : R^[n]
  /-- How far `state` and `energy` are from solving the discrete Schrödinger equation: the norm of
  $H ψ - E ψ$. -/
  residualNorm : R

/-- Computes the ground state of $-ψ''/2 + V ψ$ with period `L` on `n` nodes. -/
def groundState (V : R → R) (L : R) (n : ℕ) (cfg : LinearAlgebra.Config R := {}) :
    GroundState R n := sorry

/-- The expectation value $⟨ψ| f |ψ⟩$ of a function of the position. -/
def GroundState.expect {n : ℕ} (s : GroundState R n) (f : R → R) (L : R) : R := sorry

end

/-! ## The guarantee -/

/-- The computed ground states `s n` converge to the energy `E` and the wavefunction `ψ` as the
number of nodes grows. -/
structure GroundState.ConvergesTo (s : (n : ℕ) → GroundState ℝ n) (L E : ℝ) (ψ : ℝ → ℂ) :
    Prop where
  /-- The energies converge. -/
  energy : Tendsto (fun n => (s n).energy) atTop (𝓝 E)
  /-- The states converge, uniformly over the nodes. -/
  state : Tendsto (fun n => ⨆ i : Fin n, ‖((s n).state[i] : ℂ) - ψ (i * L / n)‖) atTop (𝓝 0)
  /-- The discrete equation is solved more and more accurately. -/
  residual : Tendsto (fun n => (s n).residualNorm) atTop (𝓝 0)
  /-- The states have no sign change. An excited state has one. -/
  nonneg : ∀ (n : ℕ) (i : Fin n), 0 ≤ (s n).state[i]

variable (V dV : ℝ → ℝ → ℝ) (L : ℝ) (lam E : ℝ) (ψ : ℝ → ℂ) (cfg : ℕ → LinearAlgebra.Config ℝ)

/-- If the computed ground states converge to a state, that state is a ground state and the
computed energies converge to the ground-state energy. -/
theorem groundState_consistent (hV : ContDiff ℝ 1 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L) (hψ : IsState L ψ)
    (h : GroundState.ConvergesTo (fun n => groundState (V lam) L n (cfg n)) L E ψ) :
    IsGroundState (V lam) L ψ ∧ groundEnergy (V lam) L = E := sorry

/-- If the computed ground states converge to a state, the computed expectation value of `dV`
converges to the derivative of the ground-state energy in `lam`, provided that derivative
exists. -/
theorem groundState_expect_consistent (hV : ContDiff ℝ 1 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam) (hψ : IsState L ψ)
    (h : GroundState.ConvergesTo (fun n => groundState (V lam) L n (cfg n)) L E ψ)
    (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam) :
    Tendsto (fun n => (groundState (V lam) L n (cfg n)).expect (dV lam) L) atTop
      (𝓝 (deriv (fun lam => groundEnergy (V lam) L) lam)) := sorry

end SciLean.Examples.Schrodinger
````

Notes on the contract:

- `GroundState.ConvergesTo.nonneg` is on the computed states, so that `ψ` can be complex-valued in
  every statement and no cast appears in a theorem. The limit is then real and nonnegative.
- `cfg : ℕ → LinearAlgebra.Config ℝ`: the configuration used with `n` nodes (the tolerance has to
  tighten with `n` for the residual to tend to zero).
- `GroundState` has no `status` field on purpose (minimal surface): `residualNorm` says how good the
  result is.
- The docstring of `groundState` is completed in Phase 2 in the style of `CLAUDE.md` (parameters,
  what `cfg` controls, traps), and the module example is run before it is committed.

## Phase 1: Layout and skeleton

Stops for the owner's review (a `decision`).

- **The `Examples` area.** `SciLean/Examples.lean` and `SciLean/ExamplesGeneral.lean` (the usage tour
  at `Float`) move to `SciLean/Examples/Usage.lean` and `SciLean/Examples/UsageGeneral.lean`;
  declaration names and namespaces do not change (`SciLean.Examples.sqrt2` stays). The new
  `SciLean/Examples.lean` is the umbrella: a short list of the examples with one line each. Update
  `SciLeanTests`, `README.md`, the module doc of `SciLean.lean` and every other reference.
- **The library still does not import the examples.** `scripts/check_layout.py`: exempt the area
  `Examples` from rule 2 (umbrella imported by `SciLean.lean`); rules 1 and 3 apply to it. Add
  `Examples` to `DOC_CHECKED_AREAS`. Make sure the examples are built by the checks
  (`SciLeanTests` imports them, as it does for the usage tour today).
- **The human file** as above, with `sorry` bodies, as a module.
- **Library additions, statements only** (`sorry`), each with a docstring; names can change at the
  review. In `FiniteDifferences/OperatorsSpec.lean` (or a new topic file if the line limit asks):
  1. `laplacian1D` with `Boundary.periodic` is symmetric (summation by parts):
     `∑ i, v[i] * (laplacian1D .periodic h u)[i] = ∑ i, (laplacian1D .periodic h v)[i] * u[i]`.
  2. `laplacian1D_consistent` at **every** node for samples of an `n h`-periodic `C⁴` function with
     `Boundary.periodic` (the existing statement excludes the end nodes).
  3. Riemann sums on a uniform periodic grid: `(L / n) * ∑ i, f (i * L / n)` tends to
     `∫ x in 0..L, f x` for continuous `f`. First look for it in Mathlib.
  4. The limit lemma (Phase 3), stated for the periodic 1D operator `u ↦ -a u'' + q u` with a
     continuous coefficient `q`: grid functions that converge uniformly to a `C²` periodic `u`, with
     discrete residual tending to zero in the discrete `L²` norm against right-hand sides that
     converge uniformly to a continuous `f`, give `-a u'' + q u = f` everywhere. If a statement
     over a general symmetric `Stencil` with a consistency order is as short, prefer it.
- Report in this note: the file map, the statements of 1–4 as written, and the questions below.

Questions for the review, each with a recommendation:

- Q1. Names: namespace `SciLean.Examples.Schrodinger`, `groundState`, `GroundState.expect`,
  `GroundState.ConvergesTo`. *Recommendation:* as in the contract.
- Q2. Is `deriv_groundEnergy` (Hellmann–Feynman in the continuum: with a ground state at `lam` and
  `hE`, the derivative of `groundEnergy` is `∫ x in 0..L, dV lam x * ‖ψ x‖ ^ 2`) public or
  internal? *Recommendation:* internal, mentioned in one line of the module doc; the owner asked
  for a minimal human level.
- Q3. Where the limit lemma lives and how general it is. *Recommendation:* `FiniteDifferences`,
  the form of item 4.

## Phase 2: The program

- `Internal/Impl/Schrodinger.lean`: `groundState` by inverse iteration. The matrix is
  `H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`, `h = L / n`, as band data for
  `solveCyclicTridiagonal`; shift `σ` strictly below `min V xᵢ`, so that `H - σ` is symmetric
  positive definite and strictly diagonally dominant (the solve cannot fail); start from the
  constant vector; normalize to `h * ∑ i, ψ[i] ^ 2 = 1` each step; energy = the Rayleigh quotient;
  stop when the residual norm is at most `cfg.tol` times a scale (`|E| + ‖V‖∞ + 1 / h²`, using
  `machinePrec` as the other areas do) or after `cfg.maxIter` steps (`0` = a default); fix the sign
  so that the entries sum to a nonnegative number. A shift updated from the Rayleigh quotient is
  allowed if it stays below the ground-state energy; say what was chosen and why in the Impl
  docstring. `residualNorm` is **recomputed from the returned `state` and `energy`** as
  `sqrt (h * ∑ i, r[i] ^ 2)`, `r = H state - energy • state`.
- `GroundState.expect`: `h * ∑ i, f xᵢ * state[i] ^ 2`.
- `Internal/Spec/Schrodinger.lean`: `groundState_residualNorm` (what the field is, at `ℝ`; by
  definition) and `GroundState.expect_eq`.
- Tests (`SciLeanTests`, run by `scileantests`), at `Float`:
  - Mathieu check: for `V = lam * cos (2 * π * x)`, `L = 1`, the energy is
    `π² * a₀(lam / π²) / 2` with `a₀` the Mathieu characteristic value
    (`scipy.special.mathieu_a(0, q)`; add the values to the SciPy reference script). Agreement to
    the discretization error, observed order 2 under refinement.
  - Demo potential: `expect (dV lam)` against a centred difference of the computed energy in `lam`;
    observed order 2 of both under refinement; `residualNorm` small; entries nonnegative.
- Benchmark of rule 8.
- Complete the docstrings of the human file's program section; run the module example.

## Phase 3: Consistency lemmas in the library

Prove the four library statements of Phase 1 (proofs under `FiniteDifferences/Internal/`).

- Items 1–3 are short (reindexing a sum over `Fin n` modulo `n`; the existing Taylor bound; uniform
  continuity on the compact cell, if Mathlib has no ready statement).
- Item 4, the limit lemma. Sketch: for a `C⁴` periodic test function `φ`, sum the discrete equation
  against `φ`, move the operator onto `φ` by item 1, replace the discrete operator on `φ` by the
  continuous one by item 2 (error `O(h²)` times `h ∑ |uₙ[i]|`, bounded), pass to the limit by item
  3 and the uniform convergence; this gives `∫ u (-a φ'' + q φ) = ∫ f φ`. Integrate by parts twice
  (`u` is `C²` and periodic). Conclude pointwise by the fundamental lemma of the calculus of
  variations (search Mathlib for the smooth-test-function form), with test functions supported
  inside one period and its translates, and continuity.

## Phase 4: The continuum facts

`Examples/Internal/Theory/Schrodinger*.lean`, Mathlib only (no NumLean).

1. **Real and complex.** For a `C²` periodic `u : ℝ → ℂ`, energy and squared norm are the sums of
   those of the real and imaginary parts.
2. **A nonnegative real eigenfunction is positive.** If `ψ` is real, `C²`, periodic, `0 ≤ ψ`, not
   identically zero, and solves `-ψ''/2 + V ψ = E ψ`, then `0 < ψ x` for all `x`: at a zero the
   derivative vanishes too (minimum), and the linear ODE with zero data has only the zero solution
   (Mathlib's ODE uniqueness, or Grönwall).
3. **A positive eigenfunction is a ground state.** With `ψ` as in 2 and normalized: for every real
   `C²` periodic `u`, `E * ∫ u² ≤ ∫ u'²/2 + V u²` (write `u = ψ w`; after one integration by parts
   over the period the difference is `∫ ψ² w'² / 2`). With 1: `E ≤ energy V L u` for every state
   `u`, and `energy V L ψ = E` by integrating the equation against `ψ`. Hence
   `IsGroundState V L ψ` and `groundEnergy V L = E`. `Proof: hard` is allowed here if needed.
4. **Hellmann–Feynman** (`deriv_groundEnergy`). For a ground state `ψ` at `lam`:
   `groundEnergy (V mu) L ≤ energy (V mu) L ψ` for every `mu` (the energies are bounded below
   because `V mu` is bounded on the cell), with equality at `mu = lam`; the right side is
   differentiable at `lam` with derivative `∫ dV lam x * ‖ψ x‖ ^ 2` (differentiation under the
   integral, dominated by a constant on a compact neighbourhood); with `hE`, the difference has a
   local minimum at `lam`, so the derivatives agree (`IsLocalMin.deriv_eq_zero`).

## Phase 5: The guarantee

- `groundState_consistent`: the limit `ψ` is real on the nodes of all grids, which are dense, so
  it is real (continuity, periodicity) and nonnegative; `groundState_residualNorm` and the limit
  lemma give the eigen-equation with `E`; Phase 4 items 2–3 conclude.
- `GroundState.ConvergesTo.tendsto_expect` (internal): the Riemann sum of item 3 of Phase 3 with
  the uniform convergence of the states.
- `groundState_expect_consistent`: the two above with `deriv_groundEnergy`.
- No `sorry` left in the example except `Proof: hard` items of Phase 4, listed in the report.
- Final report in this note: the file map, line counts of the human file and of `Internal/`, which
  library lemmas the example used and how many lines its own consistency proof took (this number
  is the point of the demo), open items.

## Out of scope

Dirichlet walls and the anharmonic oscillator; Bloch states at `k ≠ 0` and the band structure
(complex scalars); the derivative in the lattice constant (the parameter enters the kinetic term);
higher dimensions; convergence proofs; differentiability of the ground-state energy; rounding.
