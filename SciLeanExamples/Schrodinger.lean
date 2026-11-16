module

public import SciLean
public import SciLeanExamples.Schrodinger.Internal.Impl.GroundState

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
energy. On a fixed grid the reported `energyError` decays geometrically with the number of
iterations. The energy error is of the order of the squared grid spacing plus a term that decays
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
    GroundState R n :=
  let u := Impl.Examples.Schrodinger.iterate V L n iterations tol
  { energy := Impl.Examples.Schrodinger.energy V L u, state := u,
    energyError := Impl.Examples.Schrodinger.energyError V L u }

/-- The expectation value $⟨ψ| f |ψ⟩$ of a function of the position. -/
def GroundState.expect {n : ℕ} (s : GroundState R n) (f : R → R) (L : R) : R :=
  Impl.Examples.Schrodinger.expect s.state f L

end

/-! ## The guarantee -/

open Asymptotics

variable (V dV : ℝ → ℝ → ℝ) (L lam : ℝ)

/-- The iteration converges geometrically: on a fixed grid, the error bound decays like `q ^ k`
with the number of iterations `k`, for some `q < 1`.

Not proved yet. -/
theorem groundState_energyError_isBigO (hL : 0 < L) (n : ℕ) (hn : 3 ≤ n) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1,
      (fun k => (groundState (V lam) L n k).energyError) =O[atTop] fun k => q ^ k := sorry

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
