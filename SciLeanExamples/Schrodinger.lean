/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
