module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.LinearAlgebra.Direct

/-!
# Finite differences: compact (Padé) schemes

The tridiagonal schemes of Lele (JCP 103, 1992) for the first and second derivative.

* `Compact.Closure.first3`, `Compact.Closure.second3`: the one-sided closures of the first row.
* `Compact.first4`, `Compact.first6`, `Compact.second4`: the named schemes.
* `Compact.bands`, `Compact.rightSide`, `Compact.apply`: the system and its solution.

The left side `α v_{i-1} + v_i + α v_{i+1}` is solved by `LinearAlgebra.solveTridiagonal`
(`solveCyclicTridiagonal` for `periodic`). The statements about these functions are in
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
  ⟨2, ⊞[-5 / 2, 2, 1 / 2, 0]⟩

/-- Lele's one-sided closure of the second derivative at the end of the grid (unchecked):
`v₀ + 11 v₁ = (13 u₀ - 27 u₁ + 15 u₂ - u₃) / h²`, third order. -/
def Closure.second3 : Closure R :=
  letI : Inhabited R := ⟨0⟩
  ⟨11, ⊞[13, -27, 15, -1]⟩

/-- The fourth-order first derivative (`α = 1/4`, `a = 3/2`, `b = 0`; Lele Eq. 2.1.1 with
`a = 2 (α + 2) / 3`, `b = (4 α - 1) / 3`, unchecked), with the closure `Closure.first3`. -/
def first4 : Compact R := ⟨1, 1 / 4, 3 / 2, 0, some Closure.first3⟩

/-- The sixth-order first derivative (`α = 1/3`, `a = 14/9`, `b = 1/9`, unchecked), with the
closure `Closure.first3` (the global order is then limited by the closure). -/
def first6 : Compact R := ⟨1, 1 / 3, 14 / 9, 1 / 9, some Closure.first3⟩

/-- The fourth-order second derivative (`α = 1/10`, `a = 6/5`, `b = 0`; Lele Eq. 2.2.1 with
`a = 4 (1 - α) / 3`, `b = (10 α - 1) / 3`, unchecked), with the closure `Closure.second3`. -/
def second4 : Compact R := ⟨2, 1 / 10, 6 / 5, 0, some Closure.second3⟩

/-- The band data `(lower, diag, upper)` of the left side of the system on `n` nodes, in the
format of `LinearAlgebra.solveTridiagonal`: `diag = 1`, `lower = upper = α` in the interior; for
`periodic` also at the corners (the cyclic format); otherwise the first row has `upper[0] = α₀`
and the last row `lower[n - 1] = α₀` (the closure), and rows `1` and `n - 2` use the
fourth-order `α` of the derivative (`1/4` resp. `1/10`). -/
def bands (c : Compact R) (bc : Boundary R) (n : ℕ) : R^[n] × R^[n] × R^[n] :=
  sorry

/-- The right-hand side of the system for the grid data `u : R^[n]` and the spacing `h`:
`(a (u_{i+1} - u_{i-1}) / 2 + b (u_{i+2} - u_{i-2}) / 4) / h` for the first derivative,
`(a (u_{i+1} - 2 uᵢ + u_{i-1}) + b (u_{i+2} - 2 uᵢ + u_{i-2}) / 4) / h²` for the second, with
indices modulo `n` for `periodic`, and the closure rows `(∑ wⱼ uⱼ) / h ^ derivative` at the ends
(mirrored at the right end, with the sign `(-1) ^ derivative`) otherwise. -/
def rightSide (c : Compact R) (bc : Boundary R) (h : R) {n : ℕ} (u : R^[n]) : R^[n] :=
  sorry

/-- The compact derivative of the grid data `u : R^[n]`: the solution `v` of the tridiagonal
system `bands · v = rightSide · u`, an approximation of `u'` (or `u''`) at the nodes. `periodic`
uses the cyclic solver; `dirichlet`, `neumann` and `oneSided` all use the closure at both ends
(the ghost values are not read), so a scheme without a `closure` gives `none` for them. The
result is `none` also when the solver reports a zero pivot, which does not happen for
`|α| < 1/2` and `|α₀| < 1` (diagonal dominance), and when the closure needs `n ≥ 4` nodes. -/
def apply (c : Compact R) (bc : Boundary R) (h : R) {n : ℕ} (u : R^[n]) : Option (R^[n]) :=
  let t := c.bands bc n
  match bc, c.closure with
  | .periodic, _ => LinearAlgebra.solveCyclicTridiagonal t.1 t.2.1 t.2.2 (c.rightSide bc h u)
  | _, none => none
  | _, some _ => LinearAlgebra.solveTridiagonal t.1 t.2.1 t.2.2 (c.rightSide bc h u)

end Compact

end SciLeanReborn.FinDiff
