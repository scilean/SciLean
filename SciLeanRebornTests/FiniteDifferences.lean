import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# Finite differences tests

The area is a skeleton: the entry points `FinDiff.fornberg`, `Stencil.apply`,
`Derivatives.derivative`, `laplacian1D`, `reconstruct`, `rhs` and `Compact.applyPeriodic` have
`sorry` bodies and are not run. This module tests what is implemented, the data of `Types.lean`: the
`Reconstruction` accessors, the `Derivatives.Config` defaults and `Result.succeeded`,
`UniformGrid.node` and the named schemes of `Compact`.

Filled in by the phases of `ai/notes/scilean_reborn_findiff_plan.md`, each against reference
values of `reference/plan_values.py`:

* Stencils (Phase 2): Fornberg weights against the Vandermonde solve and the closed forms of the
  named stencils; the order of accuracy on `sin`.
* Derivatives (Phase 3): `derivative` against `scipy.differentiate.derivative`, `gradient` and
  `jacobian` against `optimize.approx_fprime`.
* Operators (Phase 4): the 1D Poisson problem against the exact solution `x (1 - x) / 2` and
  `scipy.linalg.solve_banded`, the eigenvalues of the Dirichlet Laplacian.
* Reconstruction (Phase 5): WENO5-JS and WENO-Z against NumPy implementations of the formulas,
  exactness on cell averages of polynomials.
* Conservation laws (Phase 6): the convergence order of WENO5 + SSP-RK3 on linear advection,
  the Burgers shock and rarefaction, `∑ uᵢ` conserved.
* Compact schemes (Phase 7): the order of the sixth-order derivative against NumPy and
  `scipy.linalg.solve_banded`.
-/

namespace SciLeanRebornTests.FinDiff

open NumLean SciLeanReborn SciLeanReborn.FinDiff

/-- The accessors of `Reconstruction`, the defaults of `Derivatives.Config`, the helpers of
`Derivatives.Result`, `UniformGrid.node` and the data of the named compact schemes. -/
def testTypes : IO Unit := do
  expect "order eno2" ((Reconstruction.eno2 : Reconstruction Float).order == 2)
  expect "order eno3" ((Reconstruction.eno3 : Reconstruction Float).order == 3)
  expect "order weno3" ((Reconstruction.weno3 (1e-6 : Float) 2).order == 3)
  expect "order weno5" ((Reconstruction.weno5 (1e-6 : Float) 2).order == 5)
  expect "order wenoZ5" ((Reconstruction.wenoZ5 (1e-40 : Float) 1).order == 5)
  expect "default weno5" ((Reconstruction.weno5 : Reconstruction Float).order == 5)
  let w5 : Reconstruction Float := .weno5
  let wz : Reconstruction Float := .wenoZ5
  match w5, wz with
  | .weno5 ε p, .wenoZ5 ε' p' =>
    expectNear "default weno5 eps" ε 1e-6 0
    expect "default weno5 p" (p == 2)
    expectNear "default wenoZ5 eps" ε' 1e-40 0
    expect "default wenoZ5 p" (p' == 1)
  | _, _ => throw <| IO.userError "test failed: default reconstruction"
  expect "ghostCells eno2" ((Reconstruction.eno2 : Reconstruction Float).ghostCells == 2)
  expect "ghostCells eno3" ((Reconstruction.eno3 : Reconstruction Float).ghostCells == 3)
  expect "ghostCells weno3" ((Reconstruction.weno3 (1e-6 : Float) 2).ghostCells == 2)
  expect "ghostCells weno5" ((Reconstruction.weno5 (1e-6 : Float) 2).ghostCells == 3)
  expect "ghostCells wenoZ5" ((Reconstruction.wenoZ5 (1e-40 : Float) 1).ghostCells == 3)
  let cfg : Derivatives.Config Float := {}
  expect "config step" (cfg.step == none)
  expect "config levels" (cfg.levels == 4)
  expect "config factor" (cfg.factor == 2)
  let sym : Stencil Float 2 :=
    { offsets := #v[-1, 1], weights := ⊞[-0.5, 0.5], derivative := 1, order := 2 }
  expect "stencil symmetric" sym.isSymmetric
  expect "stencil one-sided" (!{ sym with offsets := #v[0, 1] }.isSymmetric)
  let r : Derivatives.Result Float :=
    { value := 1, error := 0, evals := 2, levels := 0, status := .converged }
  expect "result succeeded" r.succeeded
  let r' : Derivatives.Result Float := { r with status := .maxLevels }
  expect "result not succeeded" (!r'.succeeded)
  let g : UniformGrid Float 5 := { x₀ := 1, h := 0.5 }
  expectNear "grid node" (g.node ⟨3, by omega⟩) 2.5 0
  let c : Compact Float 4 := Compact.first6
  expectNear "first6 alpha" c.α (1 / 3) 1e-15
  expectNear "first6 weight -2" c.rhs.weights[(0 : Fin 4)] (-1 / 36) 1e-15
  expectNear "first6 weight -1" c.rhs.weights[(1 : Fin 4)] (-7 / 9) 1e-15
  expectNear "first6 weight 1" c.rhs.weights[(2 : Fin 4)] (7 / 9) 1e-15
  expect "first6 derivative" (c.rhs.derivative == 1)
  expect "first6 symmetric" c.rhs.isSymmetric
  expect "first6 order" (c.rhs.order == 6)
  expect "second4 derivative" ((Compact.second4 : Compact Float 3).rhs.derivative == 2)
  match (Compact.first4 : Compact Float 2).closure with
  | some cl => expectNear "closure first3 alpha0" cl.α₀ 2 0
  | none => throw <| IO.userError "test failed: first4 has no closure"

/-- Runs the tests of this module. -/
def run : IO Unit := do
  testTypes

end SciLeanRebornTests.FinDiff
