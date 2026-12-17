/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Types

/-!
# Strong stability preserving Runge–Kutta tableaus

The Butcher tableaus of the two- and three-stage SSP Runge–Kutta methods of Shu and Osher, for
`ODE.Method.custom`: `sspRK2` has the arrays of Heun's method (the Shu–Osher form
`u¹ = u + h L(u)`, `u⁺ = u/2 + (u¹ + h L(u¹)) / 2` is Heun's step), `sspRK3` is the third-order
method with `a = [[0, 0, 0], [1, 0, 0], [1/4, 1/4, 0]]`, `b = (1/6, 1/6, 2/3)`, `c = (0, 1, 1/2)`.

Sources (written from memory, unchecked): Shu and Osher, *Efficient implementation of essentially
non-oscillatory shock-capturing schemes*, J. Comput. Phys. 77 (1988); Gottlieb, Shu and Tadmor,
*Strong stability-preserving high-order time discretization methods*, SIAM Rev. 43 (2001).
-/

@[expose] public section

namespace SciLean.Impl.FinDiff

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The two-stage, second-order SSP Runge–Kutta method (Shu and Osher 1988, Gottlieb, Shu and
Tadmor 2001; unchecked, from memory): the arrays of Heun's method, so `ODE.step (.custom sspRK2 2)`
is `ODE.step .heun`. No embedded solution. -/
def sspRK2 : SciLean.ODE.Tableau R 2 :=
  ⟨SciLean.Impl.ODE.heunA, SciLean.Impl.ODE.heunB, SciLean.Impl.ODE.heunC, none⟩

/-- The matrix `a = [[0, 0, 0], [1, 0, 0], [1/4, 1/4, 0]]` of `sspRK3` (Shu and Osher 1988,
Gottlieb, Shu and Tadmor 2001; unchecked, from memory). -/
def sspRK3A : R^[3, 3] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0, 0], [1, 0, 0], [1 / 4, 1 / 4, 0]]

/-- The weights `b = (1/6, 1/6, 2/3)` of `sspRK3`. -/
def sspRK3B : R^[3] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1 / 6, 1 / 6, 2 / 3]

/-- The nodes `c = (0, 1, 1/2)` of `sspRK3`. -/
def sspRK3C : R^[3] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1, 1 / 2]

/-- The three-stage, third-order SSP Runge–Kutta method (Shu and Osher 1988, Gottlieb, Shu and
Tadmor 2001; unchecked, from memory), with `sspRK3A`, `sspRK3B`, `sspRK3C`. No embedded
solution. -/
def sspRK3 : SciLean.ODE.Tableau R 3 :=
  ⟨sspRK3A, sspRK3B, sspRK3C, none⟩

end SciLean.Impl.FinDiff
