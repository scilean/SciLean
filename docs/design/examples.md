# Examples: design

How the worked examples of SciLean are organized, and the design of the first proved one: the ground-state energy of
an electron on a ring and its derivative in a parameter of the potential, with convergence theorems. The general design
(layout, Theory/Impl/Spec, scalars, states) is in [overview.md](overview.md).

## Organization

**A library of its own.** Examples are not part of `SciLean`. They are the top-level Lake library `SciLeanExamples`
(umbrella `SciLeanExamples.lean`, one line per example), which `SciLean` does not import and which is not a default
target. `SciLeanTests/Smoke.lean` imports the umbrella, so `lake build SciLeanTests` builds every example;
`lake build SciLeanExamples` builds them alone. The library is not called `Examples` because Lake module roots are
shared along the dependency chain (as with `SciLeanTests` next to NumLean's `Tests`). Namespaces are
`SciLean.Examples.…`.

**Files per example.** One human file `SciLeanExamples/<Name>.lean` (the problem and the program), a guarantee file
`SciLeanExamples/<Name>Spec.lean` where the example has theorems, and the machine-written code under
`SciLeanExamples/<Name>/Internal/{Theory,Impl,Spec}/` (namespaces `SciLean.Theory.Examples.<Name>`,
`SciLean.Impl.Examples.<Name>`, `SciLean.Spec.Examples.<Name>`). Each example has its own `Internal/`; there is no
shared `SciLeanExamples/Internal/`. The human files follow the rules of public library files: at most 400 lines, no
long proofs (theorems are one-line delegations), the documentation checks, and each is imported by the umbrella.
`scripts/check_layout.py` checks this and reports any other `.lean` file under `SciLeanExamples/<Name>/`.

**Reusable facts go to the library.** A fact an example needs that holds for general data (a property of a stencil, a
Riemann-sum limit) is stated and proved in the library area it belongs to; the example applies it. The Schrödinger
example added the periodic Laplacian facts of `SciLean/FiniteDifferences/OperatorsSpec.lean` and
`Quad.tendsto_leftRiemannSum` (`SciLean/Quadrature/CompositeConvergence.lean`) this way.

**Kernels, not loops.** Example programs are built from library entry points and NumLean array operations, not from
hand-written index loops; a missing NumLean operation is recorded as a gap.

**Tests.** Run-time tests live in `SciLeanTests/` and are run by `lake exe scileantests`: the usage tour is checked by
the area test files (`SciLeanTests/ODE.lean`, `SciLeanTests/FiniteDifferences.lean`, …) and
`SciLeanTests/ExamplesGeneral.lean`; the Schrödinger example by `SciLeanTests/Schrodinger.lean`. Its benchmark is the
problem `examples.schrodinger` of `lake exe scileanbench`, with a SciPy runner in `SciLeanTests/bench/run_scipy.py`.

## Usage tour

- `SciLeanExamples/Usage.lean`: what calling each area looks like at `Float`, one short `def` per entry point, by
  area (root finding, quadrature, interpolation, optimization, linear algebra, ODE, finite differences). Larger items:
  the method-of-lines heat equation with an in-place right-hand side, finite-difference gradients and Jacobians passed
  to `Optim.minimize` and `Roots.newtonSystem`, `poisson2D` by `cg`, and the WENO and MUSCL conservation-law runs.
  Everything is computable except `gl5`, `chebyshev` and `advection`, which are not checked at run time.
- `SciLeanExamples/UsageGeneral.lean`: states that are not a single `Float^[n]`. Linear acoustics with viscosity on a
  staggered grid, with the product state `(u, p) : Float^[n] × Float^[n + 1]` (deliberately two sizes), through the
  explicit ODE solver and an implicit step by GMRES; and a Schrödinger toy model on `Complex64^[16]` with real time,
  by `ODE.solve` and a Crank–Nicolson step with `gmres (K := Complex64)`.

## The Schrödinger example

**Problem.** An electron on a ring of length `L` (equivalently, the lowest state of a 1D crystal with cell `L`) with a
potential `V lam` depending on a parameter: `-ψ''/2 + V ψ = E ψ`, periodic. The quantity is
`d/dlam` of the ground-state energy. The demo potential `lam cos 2πx + cos 4πx` on `L = 1` has no closed-form
solution, so the result cannot be read off a formula; the single harmonic (the Mathieu equation) is used only as a test
against tabulated values.

**Specification** (`SciLeanExamples/Schrodinger.lean`, noncomputable, on Mathlib types). Wavefunctions are complex,
`ℝ → ℂ`; `energy V L ψ = ∫₀ᴸ ‖ψ'‖²/2 + V ‖ψ‖²`; `IsState L ψ` is `C²`, `L`-periodic and normalized;
`groundEnergy V L` is the infimum of the energy over states; `IsGroundState` is a state attaining it. This is the
problem as a physicist states it. That a ground state is a phase times a positive function is an internal lemma, never
part of a public definition or hypothesis.

**Program** (same file, generic in `[RealModelOps R Rs]`, runs at `Float`; code in `Internal/Impl/GroundState.lean`).
`groundState V L n iterations` discretizes on the nodes `xᵢ = i L / n` with
`H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`, `h = L / n`, and runs exactly `iterations` steps (default 100) of
inverse iteration with the fixed shift `σ = minᵢ V xᵢ - 1`, from the normalized constant vector: each step solves
`(H - σ) y = u` by `solveCyclicTridiagonal` and normalizes to `h ∑ yᵢ² = 1`. The shift makes `H - σ` symmetric,
strictly diagonally dominant and at least the identity, so the solve exists and, by the discrete maximum principle,
keeps the iterate positive. The result `GroundState` has exactly two fields: `state` (positive, normalized) and
`energy = h ∑ uᵢ (H u)ᵢ`, recomputed from the returned state. `GroundState.expect s f L` is `h ∑ f(xᵢ) uᵢ²`. Each step
is `O(n)`.

**Theorems** (`SciLeanExamples/SchrodingerSpec.lean`), in Mathlib style along a sequence of runs with `n j` nodes and
`k j` iterations, stated in the grid size and the iteration count only:

- `groundState_energy_isBigO`: there is `q ∈ [0, 1)`, the same on every grid, with
  `energy - groundEnergy =O[atTop] (L / n j)² + q ^ k j`, for `n j → ∞`.
- `groundState_expect_tendsto`: `expect (dV lam) L → deriv (fun lam => groundEnergy (V lam) L) lam` for
  `n j → ∞` and `k j → ∞`.

Assumptions: `V` jointly `C²` (`ContDiff ℝ 2 ↿V`), `L`-periodic in `x`, `0 < L`; `dV` the partial derivative in `lam`
(`HasDerivAt`); a ground state exists (`∃ ψ, IsGroundState (V lam) L ψ`); for the derivative theorem, the ground
energy is differentiable at `lam` (`hE`). Integrability and domination follow from boundedness on the compact cell and
appear in no statement. Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Proof structure.** Convergence is consistency plus stability.

1. *Continuum* (`Internal/Theory/`, Mathlib only apart from the problem definitions): energy and norm split into real
   and imaginary parts; a ground state solves the equation with `E = groundEnergy` (first variation, integration by
   parts over the period, fundamental lemma) and is `C⁴` when `V` is `C²`; a real ground state has no zero, so a
   ground state is a phase times a positive `C⁴` function `ρ`; Hellmann–Feynman,
   `deriv groundEnergy = ∫ dV ‖ψ‖²` (the energy of a fixed ground state bounds `groundEnergy (V mu)` from above, with
   equality at `lam`, and `hE` gives equal derivatives).
2. *Discrete facts in the library*: symmetry of the periodic Laplacian, the consistency bound `h² M / 12` at every
   node, the ground-state transform
   `⟨u, -Δₕu⟩ = ∑ (-Δₕφ)ᵢ/φᵢ uᵢ² + h⁻² ∑ φᵢφᵢ₊₁ (wᵢ₊₁ - wᵢ)²` (`w = u/φ`, `φ > 0`) with its two form bounds, the
   discrete maximum principle, and the left Riemann-sum limit.
3. *Program facts* (`Internal/Spec/GroundState.lean`, `Result.lean`): the state is positive and normalized, the
   energy and expectation are the stated sums.
4. *Discretization*: with `φ` the samples of `ρ`, `c₀ = min ρ`, `τ = h² M / 24`, every normalized grid function has
   discrete energy `≥ E - τ/c₀`, and the lowest discrete energy `E₀ ≤ E + τ/c₀`. A normalized positive `u` whose
   energy is close to `E` is uniformly close to `ρ` at the nodes (the transform bounds the jumps of `u/φ`), and then
   `expect` converges by the Riemann sums and Hellmann–Feynman.
5. *Iteration*: a positive discrete ground state `φₕ` exists; by the transform with `φₕ`, every other discrete energy is
   at least `E₀ + (min φₕ)²/(2L)`, and `min φₕ ≥ c₀/2` for large `n` by step 4, so the gap is uniform. The computed
   iterate is a positive multiple of exact inverse iteration, and its energy excess decays like `q^(2k-1)` with
   `q = a/(a + g)` uniform in `n`. Step 4 and this bound give both public theorems (`Internal/Spec/Convergence.lean`).

## Decisions and rejected alternatives

- **Convergence, not consistency.** An earlier design proved only consistency: if the computed results converge, they
  converge to the right quantity, with convergence as a hypothesis on the runs. It was replaced because the hypothesis
  carries the content; the method's convergence is proved instead.
- **Existence of a ground state and `hE` are assumed**, not proved: existence needs a compactness argument and
  differentiability needs perturbation theory; `hE` also rules out level crossings.
- **`C²` potential.** The `h²` rate needs a `C⁴` ground state, which the equation gives from a `C²` potential.
- **Small contract.** `GroundState` has no residual or tolerance field and `groundState` no early stop: a convergence
  test would put a heuristic into the theorems. A residual bound `max |r| / min u` exists internally
  (`Impl…energyError`); the public theorems do not use it. A third public theorem on that residual was dropped.
- **Two human files** (`Schrodinger.lean` + `SchrodingerSpec.lean`) in the library's Topic/TopicSpec convention,
  rather than one file holding problem, program and guarantee. The program file imports only the Impl, not the proof
  chain.
- **No Theory copies of the problem definitions.** The Theory files import `SciLeanExamples.Schrodinger` and use its
  `energy`, `IsState`, `groundEnergy`, `IsGroundState`. Mathlib-only copies were tried and rejected: two distinct
  `IsState` structures make the two infima equal only propositionally, and every public hypothesis needs a
  conversion.
- **Proof routes.** The spectral step splits along `φₕ` and its orthogonal complement plus the gap, instead of an
  eigenbasis expansion (same bound, simplicity of `E₀` falls out). "A real ground state has no zero" compares `a` with
  the positive test function `√(a² + δ)`: minimality bounds `∫ a'²/(a² + δ)` independently of `δ`, while a zero makes
  `log (a² + δ)` unbounded; the sketched corner-smoothing argument with ODE uniqueness was not needed.
- **Statement scope.** Statements are at `ℝ`, nothing is claimed about rounding; the program runs at `Float`.

## Proved and tested

No `sorry` remains in `SciLeanExamples/` (`grep -rn sorry` finds nothing), including the library facts it added.
Proved internally but not public: uniform convergence of the computed state to `ρ` at the nodes
(`Internal/Spec/StateConvergence.lean`), and the a-posteriori bound `|energy - E| ≤ C h² + energyError`
(`Internal/Spec/EnergyError.lean`, imported only by the umbrella, not used by the public theorems).

Tested at `Float` in `SciLeanTests/Schrodinger.lean`, `n = 16 … 128`: the Mathieu energies at `lam = 1, 4` against
`scipy.special.mathieu_a`, and the demo energy and derivative against a Fourier–Galerkin reference
(`SciLeanTests/reference/plan_values.py`), each within `K h²` with observed order 2; `expect (dV lam)` against a
centred difference of computed energies; 100 against 150 iterations to `1e-12`; positivity and normalization. The
benchmark (`n = 10⁵`, 100 iterations) was within the 3× target of a SciPy inverse iteration with `solve_banded`.

## Open

- Not proved: the fixed-grid geometric decay of the residual bound `energyError` (the public theorems go through the
  energy excess instead), and a rate for the derivative.
- Out of scope: existence of the ground state and differentiability of the ground energy, Dirichlet walls, Bloch states
  at `k ≠ 0` and band structure, the derivative in the lattice constant, higher dimensions, rounding.
- The usage examples `gl5`, `chebyshev` and `advection` are not checked at run time.
