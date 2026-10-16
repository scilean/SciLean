module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Compact
public import SciLeanReborn.LinearAlgebra.Direct

/-!
# Finite differences: compact (Padé) schemes

The tridiagonal schemes of Lele (JCP 103, 1992) for the first and second derivative, as
`Compact` data: the left coupling `α` and a right-hand `Stencil`.

* `Compact.first4`, `Compact.first6`, `Compact.second4`: the named schemes;
  `Compact.Closure.first3`, `Compact.Closure.second3`: the one-sided closures of the first row.
* `Compact.applyPeriodic`, `Compact.applyClosed`: the derivative of grid data, by one
  tridiagonal solve.

The left side `α v_{i-1} + v_i + α v_{i+1}` is solved by `LinearAlgebra.solveTridiagonal`
(`solveCyclicTridiagonal` for the periodic case). The statements about these functions are in
`SciLeanReborn.FiniteDifferences.CompactSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Compact

/-- Lele's one-sided closure of the first derivative at the end of the grid (Eq. 4.1.1,
unchecked): `v₀ + 2 v₁ = (-5/2 u₀ + 2 u₁ + 1/2 u₂) / h`, third order. -/
def Closure.first3 : Closure R :=
  letI : Inhabited R := ⟨0⟩
  ⟨2, { offsets := #v[0, 1, 2, 3], weights := ⊞[-5 / 2, 2, 1 / 2, 0], derivative := 1,
        order := 3 }⟩

/-- Lele's one-sided closure of the second derivative at the end of the grid (unchecked):
`v₀ + 11 v₁ = (13 u₀ - 27 u₁ + 15 u₂ - u₃) / h²`, third order. -/
def Closure.second3 : Closure R :=
  letI : Inhabited R := ⟨0⟩
  ⟨11, { offsets := #v[0, 1, 2, 3], weights := ⊞[13, -27, 15, -1], derivative := 2,
         order := 3 }⟩

/-- The fourth-order first derivative: `α = 1/4` and the right side `3/2 (u_{i+1} - u_{i-1}) / 2`
(Lele Eq. 2.1.1 with `a = 2 (α + 2) / 3`, `b = (4 α - 1) / 3`, unchecked), with the closure
`Closure.first3`. -/
def first4 : Compact R 2 :=
  letI : Inhabited R := ⟨0⟩
  { α := 1 / 4
    rhs := { offsets := #v[-1, 1], weights := ⊞[-3 / 4, 3 / 4], derivative := 1, order := 4 }
    closure := some Closure.first3 }

/-- The sixth-order first derivative: `α = 1/3` and the right side
`14/9 (u_{i+1} - u_{i-1}) / 2 + 1/9 (u_{i+2} - u_{i-2}) / 4` (unchecked), with the closure
`Closure.first3` (the global order is then limited by the closure). -/
def first6 : Compact R 4 :=
  letI : Inhabited R := ⟨0⟩
  { α := 1 / 3
    rhs := { offsets := #v[-2, -1, 1, 2], weights := ⊞[-1 / 36, -7 / 9, 7 / 9, 1 / 36],
             derivative := 1, order := 6 }
    closure := some Closure.first3 }

/-- The fourth-order second derivative: `α = 1/10` and the right side
`6/5 (u_{i+1} - 2 u_i + u_{i-1})` (Lele Eq. 2.2.1 with `a = 4 (1 - α) / 3`,
`b = (10 α - 1) / 3`, unchecked), with the closure `Closure.second3`. With this closure, the
system of `applyClosed` on `n = 4` nodes is singular (`(-11, 1, 1, -11)` is in the kernel of its
matrix), so `applyClosed second4` needs `n ≥ 5`; at `Float` the zero pivot is not detected exactly
and the result is meaningless. -/
def second4 : Compact R 3 :=
  letI : Inhabited R := ⟨0⟩
  { α := 1 / 10
    rhs := { offsets := #v[-1, 0, 1], weights := ⊞[6 / 5, -12 / 5, 6 / 5], derivative := 2,
             order := 4 }
    closure := some Closure.second3 }

/-- The periodic compact derivative of the grid data `u : R^[n]` with the spacing `h`: the
solution `v` of the cyclic tridiagonal system `α v_{i-1} + v_i + α v_{i+1} = (rhs.apply
.periodic u)_i`, an approximation of the `rhs.derivative`-th derivative at the nodes. The result
is `none` when the solver reports a zero pivot, which does not happen for `|α| < 1/2` (diagonal
dominance). The argument order is that of `Stencil.apply`. -/
def applyPeriodic {k n : ℕ} (c : Compact R k) (h : R) (u : R^[n]) : Option (R^[n]) :=
  let t := Impl.FinDiff.Compact.bands c true n
  LinearAlgebra.solveCyclicTridiagonal t.1 t.2.1 t.2.2 (Impl.FinDiff.Compact.rightSide c true h u)

/-- The compact derivative of the grid data `u : R^[n]` with the spacing `h` on a non-periodic
grid: the tridiagonal system with the closure rows `v₀ + α₀ v₁ = …` at the first and last node
(the closure is a one-sided formula, no ghost values are read, so this is the case of
`Boundary.oneSided`). Rows `1` and `n - 2` use the narrowest scheme of the same derivative
(`first4`, resp. `second4`), which reaches only the nearest neighbours; the other rows are the
interior equation. The result is `none` for a scheme without `closure`, when the solver reports
a zero pivot (which does not happen for `|α| < 1/2` and `|α₀| < 1`), and for `n < 4`. -/
def applyClosed {k n : ℕ} (c : Compact R k) (h : R) (u : R^[n]) : Option (R^[n]) :=
  if n < 4 then none else
  let t := Impl.FinDiff.Compact.bands c false n
  match c.closure with
  | none => none
  | some _ =>
    LinearAlgebra.solveTridiagonal t.1 t.2.1 t.2.2 (Impl.FinDiff.Compact.rightSide c false h u)

end Compact

end SciLeanReborn.FinDiff
