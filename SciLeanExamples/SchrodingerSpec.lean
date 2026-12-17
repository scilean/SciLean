/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
