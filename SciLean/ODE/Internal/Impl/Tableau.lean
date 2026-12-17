/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# ODE: coefficient tables

Butcher tableaux of the named methods as plain tensors built from literals; `Method.tableau`
(in `SciLean/ODE/Types.lean`, which imports this file) assembles them. This file is data
only: it imports just `SciLean.Basic`.

Rational coefficients are written as quotients of integer literals: exact at `ℝ`, one correctly
rounded division at `Float`. The `tsit5` coefficients are decimals with at most 17 significant
digits: correctly rounded at `Float`.

Tableaus are data in the scalar type `R` (like `Quad.Rule`): built once per method from literals,
so that `step` does no conversion. The exact rational coefficients appear only in a Theory statement
of the order conditions.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ### Euler -/

/-- Forward Euler, matrix `a` (one stage, no entries). -/
def eulerA : R^[1, 1] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0]]

/-- Forward Euler, weights `b = (1)`. -/
def eulerB : R^[1] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1]

/-- Forward Euler, nodes `c = (0)`. -/
def eulerC : R^[1] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0]

/-! ### Midpoint -/

/-- Explicit midpoint method, matrix `a` (`a₂₁ = 1/2`). -/
def midpointA : R^[2, 2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0], [1 / 2, 0]]

/-- Explicit midpoint method, weights `b = (0, 1)`. -/
def midpointB : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1]

/-- Explicit midpoint method, nodes `c = (0, 1/2)`. -/
def midpointC : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1 / 2]

/-! ### Heun -/

/-- Heun's method (explicit trapezoid), matrix `a` (`a₂₁ = 1`); also the propagated solution of
Heun–Euler 2(1). -/
def heunA : R^[2, 2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0], [1, 0]]

/-- Heun's method, weights `b = (1/2, 1/2)`; also used by Heun–Euler 2(1). -/
def heunB : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1 / 2, 1 / 2]

/-- Heun's method, nodes `c = (0, 1)`; also used by Heun–Euler 2(1). -/
def heunC : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1]

/-- Heun–Euler 2(1), embedded weights `b̂ = (1, 0)` (forward Euler); the pair's `a`, `b`, `c` are
`heunA`, `heunB`, `heunC`. -/
def heunEulerBHat : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1, 0]

/-! ### Ralston -/

/-- Ralston's second order method (Ralston 1962), matrix `a` (`a₂₁ = 2/3`). -/
def ralstonA : R^[2, 2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0], [2 / 3, 0]]

/-- Ralston's method (Ralston 1962), weights `b = (1/4, 3/4)`. -/
def ralstonB : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1 / 4, 3 / 4]

/-- Ralston's method (Ralston 1962), nodes `c = (0, 2/3)`. -/
def ralstonC : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 2 / 3]

/-! ### Classical Runge–Kutta -/

/-- The classical 4th order Runge–Kutta method (Kutta 1901), matrix `a`
(`a₂₁ = a₃₂ = 1/2`, `a₄₃ = 1`). -/
def rk4A : R^[4, 4] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0, 0, 0], [1 / 2, 0, 0, 0], [0, 1 / 2, 0, 0], [0, 0, 1, 0]]

/-- Classical Runge–Kutta (Kutta 1901), weights `b = (1/6, 1/3, 1/3, 1/6)`. -/
def rk4B : R^[4] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1 / 6, 1 / 3, 1 / 3, 1 / 6]

/-- Classical Runge–Kutta (Kutta 1901), nodes `c = (0, 1/2, 1/2, 1)`. -/
def rk4C : R^[4] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1 / 2, 1 / 2, 1]

/-! ### Dormand–Prince 5(4) -/

/-- Dormand–Prince 5(4) (Dormand & Prince, J. Comput. Appl. Math. 6 (1980); SciPy `RK45`),
matrix `a`. -/
def dopri5A : R^[7, 7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0, 0, 0, 0, 0, 0],
    [1 / 5, 0, 0, 0, 0, 0, 0],
    [3 / 40, 9 / 40, 0, 0, 0, 0, 0],
    [44 / 45, -56 / 15, 32 / 9, 0, 0, 0, 0],
    [19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729, 0, 0, 0],
    [9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656, 0, 0],
    [35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]]

/-- Dormand–Prince 5(4) (Dormand & Prince 1980), weights of the 5th order solution: the last row
of `dopri5A` (first same as last) and `b₇ = 0`. -/
def dopri5B : R^[7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]

/-- Dormand–Prince 5(4) (Dormand & Prince 1980), nodes `c`. -/
def dopri5C : R^[7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1]

/-- Dormand–Prince 5(4) (Dormand & Prince 1980), weights `b̂` of the embedded 4th order
solution. -/
def dopri5BHat : R^[7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[5179 / 57600, 0, 7571 / 16695, 393 / 640, -92097 / 339200, 187 / 2100, 1 / 40]

/-! ### Tsitouras 5(4) -/

/-- Tsitouras 5(4) (Tsitouras, Comput. Math. Appl. 62 (2011); OrdinaryDiffEq.jl
`Tsit5ConstantCache`), matrix `a`. Decimal literals with at most 17 significant digits. -/
def tsit5A : R^[7, 7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0, 0, 0, 0, 0, 0],
    [0.161, 0, 0, 0, 0, 0, 0],
    [-0.008480655492356989, 0.335480655492357, 0, 0, 0, 0, 0],
    [2.897153057105493, -6.359448489975075, 4.3622954328695815, 0, 0, 0, 0],
    [5.325864828439257, -11.748883564062828, 7.4955393428898365, -0.09249506636175525, 0, 0, 0],
    [5.86145544294642, -12.92096931784711, 8.159367898576159, -0.071584973281401,
      -0.028269050394068383, 0, 0],
    [0.09646076681806523, 0.01, 0.4798896504144996, 1.379008574103742, -3.290069515436081,
      2.324710524099774, 0]]

/-- Tsitouras 5(4) (Tsitouras 2011; OrdinaryDiffEq.jl), weights of the 5th order solution: the
last row of `tsit5A` (first same as last) and `b₇ = 0`. -/
def tsit5B : R^[7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0.09646076681806523, 0.01, 0.4798896504144996, 1.379008574103742, -3.290069515436081,
    2.324710524099774, 0]

/-- Tsitouras 5(4) (Tsitouras 2011; OrdinaryDiffEq.jl), nodes `c`. -/
def tsit5C : R^[7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 0.161, 0.327, 0.9, 0.9800255409045097, 1, 1]

/-- Tsitouras 5(4) (Tsitouras 2011; OrdinaryDiffEq.jl), weights `b̂ = b + b̃` of the embedded
solution, tabulated directly; `b̃` is OrdinaryDiffEq's `btilde`
`(-0.00178001105222577714, -0.0008164344596567469, 0.007880878010261995, -0.1447110071732629,
0.5823571654525552, -0.45808210592918697, 1/66)`. -/
def tsit5BHat : R^[7] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0.09468075576583945, 0.009183565540343254, 0.4877705284247616, 1.234297566930479,
    -2.7077123499835256, 1.866628418170587, 0.015151515151515152]

end SciLean.Impl.ODE
