module

public import SciLean
public import SciLeanExamples.Schrodinger.Internal.Impl.GroundState
public import SciLeanExamples.Schrodinger.Internal.Spec.GroundState

/-!
# Example: how the ground-state energy of a crystal responds to its potential

An electron in a one-dimensional crystal with cell length `L` and potential `V lam`, where `lam` is
a parameter, for example the strength of one of the atoms. How fast does the ground-state energy
change with `lam`?

```lean
def V (lam x : Float) : Float :=
  lam * Float.cos (2 * 3.141592653589793 * x)
    + Float.cos (4 * 3.141592653589793 * x)

def dV (_lam x : Float) : Float :=
  Float.cos (2 * 3.141592653589793 * x)

#eval (groundState (V 1) 1 1000).expect (dV 1) 1
-- -0.048670
```

The two theorems at the end say that this number converges to the derivative of the ground-state
energy. The energy error is of the order of the squared grid spacing plus a term that decays
geometrically with the number of iterations, with the same rate on every grid. The printed number
converges to the derivative as the grid is refined and the iterations grow.
-/

@[expose] public section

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

/-- A computed ground state on the `n` nodes $x_i = i L / n$, $i = 0, …, n - 1$, of a cell of length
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
* `L`: the length of the cell. It must be positive.
* `n`: the number of nodes. Use `n ≥ 3`, so that every node has two distinct neighbours.
* `iterations`: the number of steps, `100` by default. All of them are run; there is no
  convergence test.

Returns a `SciLean.Examples.Schrodinger.GroundState`: `state` is positive and normalized, and
`energy` is computed from `state`, not tracked during the iteration. In exact arithmetic this holds
for every `V`, `n ≥ 3` and number of iterations.

The method is inverse iteration with a fixed shift below the potential, started from the constant
function: each step solves a periodic tridiagonal system with the second difference of the cell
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
* `L`: the length of the cell. It must be the `L` of the run that produced `s`; nothing checks it,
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

/-! ## The guarantee -/

open Asymptotics

variable (V dV : ℝ → ℝ → ℝ) (L lam : ℝ)

-- A sequence of runs: run `j` uses `n j` nodes and `k j` iterations.
variable (n k : ℕ → ℕ)

/-- The computed energy converges to the ground-state energy: along any sequence of runs on finer
and finer grids, the error is of the order of the squared grid spacing plus a term that decays
geometrically with the number of iterations, with a factor `q < 1` that is the same on every grid.
A ground state is assumed to exist.

Not proved yet. -/
theorem groundState_energy_isBigO (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L) (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hn : Tendsto n atTop atTop) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1,
      (fun j => (groundState (V lam) L (n j) (k j)).energy - groundEnergy (V lam) L)
        =O[atTop] fun j => (L / n j) ^ 2 + q ^ k j := sorry

/-- The computed expectation value of `dV` converges to the derivative of the ground-state energy
in `lam`, along any sequence of runs with finer and finer grids and more and more iterations. A
ground state and the derivative are assumed to exist.

Not proved yet. -/
theorem groundState_expect_tendsto (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam)
    (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam)
    (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => (groundState (V lam) L (n j) (k j)).expect (dV lam) L) atTop
      (𝓝 (deriv (fun lam => groundEnergy (V lam) L) lam)) := sorry

end SciLean.Examples.Schrodinger
