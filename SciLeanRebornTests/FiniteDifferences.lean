import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# Finite differences tests

This module tests what is implemented (Phases 2–7): the data of `Types.lean` (`testTypes`: the
`Reconstruction` accessors, the `Derivatives.Config` defaults, `Result.succeeded` and the named
schemes of `Compact`), the stencil weights of `Stencils.lean` (`testFornberg`: `fornberg`,
`Stencil.uniform`, the named stencils and `Stencil.applyAt`), `Stencil.apply` with every
`Boundary` (`testApply`), `Stencil.applyAxis`, `laplacian2D` and their in-place variants on
`R^[n, m]` (`testAxis`: every line bitwise `Stencil.apply`, the Laplacian bitwise the sum of the
two axis operators), `Stencil.toMatrix`, `Stencil.tridiagonal` and `poisson1D` (`testOperators`:
the matrices against `scipy.sparse.diags` and the unit-vector model, the bands against the
matrices, the affine decomposition of `apply`, the Poisson solve against `solve_banded` and the
exact quadratic), the Poisson problems (`testPoisson`: the measured orders of `poisson1D` and
`Examples.poisson2D`, the `cg` counts against SciPy, the Laplacian eigenvalues),
`Derivatives.derivative` (`testDerivative`) and `Derivatives.gradient`,
`jacobian` and `hessian` (`testGradient`), the SciPy references and the measured accuracy of
the automatic step (`testSciPy`) and the examples `sinDerivative`, `jacobianExample`,
`rosenbrockFD` and `circleLineFD` (`testExamples`), and the reconstruction `reconstruct` and
`reconstructInPlace` for the five methods and the four boundaries against the NumPy model
(`testReconstruct`; the in-place variant bitwise the pure one, and the values of `wenoStep`), and
the accuracy of the reconstruction (`testReconstructAccuracy`: exact polynomials of degree `< r`,
the measured orders on `sin`, WENO-Z against WENO-JS at the critical point of `sin`, the overshoot
on steps), and the conservation laws (Phase 6, done): the limiters, numerical fluxes, global
speed and CFL step (`testFluxes`), the SSP tableaus (`testSSP`) and the semidiscrete right-hand
side `rhs` for the three laws, twelve schemes and four boundaries against the NumPy model
`rhs_model` (`testRhs`; the in-place variant bitwise the pure one), linear advection by WENO5 and
MUSCL-minmod with measured orders and conservation (`testAdvection`), and Burgers shocks and
rarefactions against the exact solutions, the balance, the total variation of MUSCL-minmod and the
overshoot (`testBurgers`), and the compact schemes (Phase 7: `testCompact`; `first4`, `first6`,
`second4` and a user-supplied scheme, periodic and closed, against the NumPy/SciPy model
`compact_model`, the `none` cases, `Examples.compactDerivative` and the measured orders), their
accuracy (`testCompactAccuracy`: orders on `sin` and `exp`, periodic and with Lele's closures, the
modified wavenumbers against their closed forms, the solvability of the closures at `Float`).

Filled in by the phases of `ai/notes/scilean_reborn_findiff_plan.md`, each against reference
values of `reference/plan_values.py`:

* Stencils (Phase 2, done): Fornberg weights against the Vandermonde solve and the closed forms of the
  named stencils; the order of accuracy on `sin`.
* Derivatives (Phase 3, done): `derivative` against `derivative_model` (NumPy, of the algorithm
  of `Impl/Derivatives.lean`: the table, the point reuse, the counts) and the exact derivatives;
  `gradient`, `jacobian` and `hessian` against the formulas of `gradient_model`, `jacobian_model`
  and `hessian_model` and the analytic derivatives; `testSciPy` against
  `scipy.differentiate.derivative` / `jacobian` / `hessian` and `optimize.approx_fprime`, with
  the measured accuracy of the automatic step and the increases of the error estimate (the
  Findings of the plan).
* Operators (Phase 4, done; `testOperators`, `testPoisson`): the matrices against `scipy.sparse.diags`,
  the 1D Poisson problem against the exact solutions and `scipy.linalg.solve_banded`, the 2D
  Poisson solve by `cg` against SciPy's iteration counts, the eigenvalues of the Dirichlet
  Laplacian.
* Reconstruction (Phase 5; `testReconstruct`): the five methods (default and non-default `ε`, `p`)
  and the four boundaries on `n = 1, 2, 3, 7` cells against `reconstruct_model` (NumPy, the
  formulas of `Impl/Reconstruction.lean` and the ghost rules of `Stencil.read bc 1`, itself
  checked in the script against the exact cell averages of polynomials), `reconstructInPlace`
  bitwise `reconstruct`, `Examples.wenoStep`; `testReconstructAccuracy`: exactness on the cell
  averages of polynomials of degree `< r`, the measured orders on `sin`, WENO-Z against WENO-JS at
  `x = π/2`, the overshoot on steps (Findings of Phase 5).
* Conservation laws (Phase 6, done; `testFluxes`, `testSSP`, `testRhs`, `testAdvection`, `testBurgers`): the convergence order of WENO5 + SSP-RK3 on linear advection,
  the Burgers shock and rarefaction, `∑ uᵢ` conserved.
* Compact schemes (Phase 7, done; `testCompact`, `testCompactAccuracy`): `applyPeriodic`
  and `applyClosed` against `compact_model` (NumPy assembly, `scipy.linalg.solve_circulant` /
  `solve_banded`, cross-checked with a dense solve), the measured orders, the modified
  wavenumbers and the solvability of Lele's closures (Findings of Phase 7); the benchmark `pde.compact` is in `bench/`.
-/

namespace SciLeanRebornTests.FinDiff

open NumLean SciLeanReborn SciLeanReborn.FinDiff

/-- The accessors of `Reconstruction`, the defaults of `Derivatives.Config`, the helpers of
`Derivatives.Result` and the data of the named compact schemes. -/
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

/-- Fornberg's 1988 tables, centred: `(m, k, den, nums)` is the weight vector `nums / den` of the
`m`-th derivative on the nodes `-(k-1)/2, …, (k-1)/2` at `0` (`k = p + 1` points,
`p = 2, 4, 6, 8`). Exact rationals, from `fornberg_exact` of `reference/plan_values.py`. -/
def centredTable : List (ℕ × ℕ × Int × List Int) :=
  [(1, 3, 2, [-1, 0, 1]),
   (1, 5, 12, [1, -8, 0, 8, -1]),
   (1, 7, 60, [-1, 9, -45, 0, 45, -9, 1]),
   (1, 9, 840, [3, -32, 168, -672, 0, 672, -168, 32, -3]),
   (2, 3, 1, [1, -2, 1]),
   (2, 5, 12, [-1, 16, -30, 16, -1]),
   (2, 7, 180, [2, -27, 270, -490, 270, -27, 2]),
   (2, 9, 5040, [-9, 128, -1008, 8064, -14350, 8064, -1008, 128, -9]),
   (3, 5, 2, [-1, 2, 0, -2, 1]),
   (3, 7, 8, [1, -8, 13, 0, -13, 8, -1]),
   (3, 9, 240, [-7, 72, -338, 488, 0, -488, 338, -72, 7]),
   (4, 5, 1, [1, -4, 6, -4, 1]),
   (4, 7, 6, [-1, 12, -39, 56, -39, 12, -1]),
   (4, 9, 240, [7, -96, 676, -1952, 2730, -1952, 676, -96, 7])]

/-- Fornberg's one-sided tables: `(m, k, den, nums)` for the nodes `0, …, k - 1` at `0`, `m = 1, 2`
up to order 8. -/
def forwardTable : List (ℕ × ℕ × Int × List Int) :=
  [(1, 2, 1, [-1, 1]),
   (1, 3, 2, [-3, 4, -1]),
   (1, 4, 6, [-11, 18, -9, 2]),
   (1, 5, 12, [-25, 48, -36, 16, -3]),
   (1, 6, 60, [-137, 300, -300, 200, -75, 12]),
   (1, 7, 60, [-147, 360, -450, 400, -225, 72, -10]),
   (1, 8, 420, [-1089, 2940, -4410, 4900, -3675, 1764, -490, 60]),
   (1, 9, 840, [-2283, 6720, -11760, 15680, -14700, 9408, -3920, 960, -105]),
   (1, 10, 2520, [-7129, 22680, -45360, 70560, -79380, 63504, -35280, 12960, -2835, 280]),
   (2, 3, 1, [1, -2, 1]),
   (2, 4, 1, [2, -5, 4, -1]),
   (2, 5, 12, [35, -104, 114, -56, 11]),
   (2, 6, 12, [45, -154, 214, -156, 61, -10]),
   (2, 7, 180, [812, -3132, 5265, -5080, 2970, -972, 137]),
   (2, 8, 180, [938, -4014, 7911, -9490, 7380, -3618, 1019, -126]),
   (2, 9, 5040, [29531, -138528, 312984, -448672, 435330, -284256, 120008, -29664, 3267]),
   (2, 10, 5040,
    [32575, -165924, 422568, -704368, 818874, -667800, 375704, -139248, 30663, -3044])]

/-- The largest `|wⱼ - want j|` of `fornberg` on `nodes` at `x₀` for the derivative `m`. -/
def fornbergError {k : ℕ} (nodes : Fin k → Float) (x₀ : Float) (m : ℕ) (want : Fin k → Float) :
    Float :=
  let w : Float^[k] := fornberg (Tensor.ofFn nodes) x₀ m
  (List.finRange k).foldl (fun e j => max e (w.get j - want j).abs) 0

/-- The largest error of `fornberg` against the rows of a table (nodes `nodeOf k j`, at `0`). -/
def tableError (table : List (ℕ × ℕ × Int × List Int)) (nodeOf : (k : ℕ) → Fin k → Float) :
    Float :=
  table.foldl (fun e (m, k, den, nums) =>
    max e (fornbergError (nodeOf k) 0 m fun j => Float.ofInt nums[j.1]! / Float.ofInt den)) 0

/-- Fornberg's weights at `Float`: the 1988 tables (centred and one-sided), the Vandermonde solve
of NumPy on nonuniform nodes (`fornberg_vandermonde` of `reference/plan_values.py`), the edge
cases `m ≥ k` and `m = 0`, the named stencils, the order rule of `Stencil.uniform`, and
`Stencil.applyAt` of the central stencils on `sin`. -/
def testFornberg : IO Unit := do
  -- Fornberg's tables. The largest errors measured are 2.2e-15 (centred, weights up to `2.9`:
  -- rounding of the recursion and of the rationals) and 2.8e-14 (one-sided, weights up to `65`)
  let ec := tableError centredTable fun k j => (j.1 : Float) - ((k - 1) / 2 : ℕ).toFloat
  expect "fornberg centred tables" (ec ≤ 1e-14) s!"error {ec}"
  let ef := tableError forwardTable fun _ j => (j.1 : Float)
  expect "fornberg forward tables" (ef ≤ 1e-12) s!"error {ef}"
  -- NumPy: `np.linalg.solve(V.T, c)`, nonuniform nodes; the weights reach `1.5e3` (`m = 4`) and
  -- the Vandermonde solve is itself ill-conditioned: the largest difference measured is 1.4e-12
  let nodes1 : Fin 5 → Float := ![0, 0.1, 0.35, 0.7, 1.2]
  let np1 : List (List Float) :=
    [[-0.12244897959183643, 0.3272727272727266, 0.8297719087635057, -0.036734693877551086,
      0.002139037433155085],
     [2.2789115646258526, -6.63636363636364, 3.918367346938777, 0.46938775510204067,
      -0.0303030303030303],
     [10.544217687074827, -2.424242424242422, -17.671068427370948, 10.068027210884354,
      -0.5169340463458113],
     [-234.69387755102045, 381.81818181818187, -184.3937575030012, 36.73469387755102,
      0.5347593582887701],
     [816.3265306122444, -1454.5454545454538, 921.9687875150057, -326.53061224489795,
      42.780748663101626]]
  let nodes2 : Fin 6 → Float := ![-1.3, -0.4, 0.05, 0.9, 1.1, 2.0]
  let np2 : List (List Float) :=
    [[0.006887052341597802, -0.1538461538461541, 0.5516052574876106, 1.2267678845218946,
      -0.6428571428571422, 0.011443102352193257],
     [-0.010330578512396684, 0.31623931623931617, -1.7467499820440997, 1.9083055981451704,
      -0.46428571428571425, -0.003178639542275888],
     [-0.0922524912423903, 1.6144349477682833, -0.5447953160371493, -8.93571668972738,
      8.134920634920631, -0.1765910856819948],
     [0.3486038839574192, -9.734093067426398, 19.238084597561713, -32.30993605325155,
      22.486772486772477, -0.029431847613666004],
     [1.3037218424423807, -3.1655587211142784, -4.539960966976215, 47.11865674432517,
      -44.0917107583774, 3.3748518597003447],
     [-5.668355836706003, 63.31117442228552, -113.49902417440539, 224.37455592535798,
      -176.3668430335096, 7.848492696977546]]
  let mut en : Float := 0
  for (m, row) in np1.zipIdx.map fun (r, m) => (m, r) do
    en := max en (fornbergError nodes1 0.3 m fun j => row[j.1]!)
  for (m, row) in np2.zipIdx.map fun (r, m) => (m, r) do
    en := max en (fornbergError nodes2 0.5 m fun j => row[j.1]!)
  expect "fornberg vs numpy vandermonde" (en ≤ 1e-10) s!"error {en}"
  -- `m ≥ k` gives exact zeros, `m = 0` at a node the unit vector
  for m in [3, 4, 7] do
    let w : Float^[3] := fornberg (⊞[-1.0, 0.0, 1.0] : Float^[3]) 0.2 m
    expect s!"fornberg m = {m} ≥ k is zero" (w.get 0 == 0 && w.get 1 == 0 && w.get 2 == 0)
  let e1 := fornbergError nodes1 0.35 0 fun j => if j.1 = 2 then 1 else 0
  expect "fornberg m = 0 at a node is the unit vector" (e1 ≤ 1e-15) s!"error {e1}"
  -- the named stencils
  let sameW {k : ℕ} (name : String) (s : Stencil Float k) (want : List Float) (der ord : ℕ) :
      IO Unit := do
    let err := (List.finRange k).foldl (fun e j => max e (s.weights.get j - want[j.1]!).abs) 0
    expect s!"{name} weights" (err ≤ 1e-15) s!"error {err}"
    expect s!"{name} derivative" (s.derivative == der)
    expect s!"{name} order" (s.order == ord)
  sameW "forward1" Stencil.forward1 [-1, 1] 1 1
  sameW "backward1" Stencil.backward1 [-1, 1] 1 1
  sameW "forward2" Stencil.forward2 [-1.5, 2, -0.5] 1 2
  sameW "backward2" Stencil.backward2 [0.5, -2, 1.5] 1 2
  sameW "central2" Stencil.central2 [-0.5, 0.5] 1 2
  sameW "central4" Stencil.central4 [1 / 12, -2 / 3, 2 / 3, -1 / 12] 1 4
  sameW "secondCentral2" Stencil.secondCentral2 [1, -2, 1] 2 2
  sameW "secondCentral4" Stencil.secondCentral4 [-1 / 12, 4 / 3, -5 / 2, 4 / 3, -1 / 12] 2 4
  -- the order rule of `Stencil.uniform`: `k - m`, one more if symmetric and `k - m` odd
  expect "uniform order #v[-1,1] 1" ((Stencil.uniform #v[-1, 1] 1 : Stencil Float 2).order == 2)
  expect "uniform order #v[0,1,2] 1" ((Stencil.uniform #v[0, 1, 2] 1 : Stencil Float 3).order == 2)
  expect "uniform order #v[-2,-1,0,1,2] 2"
    ((Stencil.uniform #v[-2, -1, 0, 1, 2] 2 : Stencil Float 5).order == 4)
  expect "uniform order #v[0,1] 3" ((Stencil.uniform #v[0, 1] 3 : Stencil Float 2).order == 0)
  expect "uniform keeps the offsets" ((Stencil.uniform #v[-1, 2] 1 : Stencil Float 2).offsets ==
    #v[-1, 2])
  -- `Stencil.applyAt` on `sin` at `x = 0.7`, `h = 0.1`: the closed forms, and the derivative
  let x : Float := 0.7
  let h : Float := 0.1
  let c2 := Stencil.central2.applyAt Float.sin x h
  expectNear "central2 applyAt closed form" c2 ((Float.sin (x + h) - Float.sin (x - h)) / (2 * h))
    1e-14
  -- the error of the second order formula is `h² cos x / 6` (up to `O(h⁴)`)
  expectNear "central2 applyAt error" (c2 - Float.cos x) (-h * h * Float.cos x / 6) 1e-5
  let c4 := Stencil.central4.applyAt Float.sin x h
  expectNear "central4 applyAt closed form" c4
    ((Float.sin (x - 2 * h) - 8 * Float.sin (x - h) + 8 * Float.sin (x + h) -
      Float.sin (x + 2 * h)) / (12 * h)) 1e-13
  -- the error of the fourth order formula is `-h⁴ cos x / 30` (up to `O(h⁶)`)
  expectNear "central4 applyAt error" (c4 - Float.cos x) (-(h * h * h * h) * Float.cos x / 30) 1e-7
  let s2 := Stencil.secondCentral2.applyAt Float.sin x h
  expectNear "secondCentral2 applyAt closed form" s2
    ((Float.sin (x - h) - 2 * Float.sin x + Float.sin (x + h)) / (h * h)) 1e-12

/-- The values of `stencil_apply_model` of `reference/plan_values.py` (10 significant digits),
`applyRef[stencil][bc][n - 5]`: the stencils `central2`, `secondCentral2`, `central4`, `forward2`
and `Stencil.uniform #v[-1, 0, 2] 1`, the boundaries `periodic`, `dirichlet 0.5 (-0.25)`,
`neumann 0.8 (-1.1)` and `oneSided`, the grids `n = 5 … 8` with
`uᵢ = ((7 i² + 3 i) mod 11) / 4 - 1` and the spacing `h = 0.3`. -/
def applyRef : List (List (List (List Float))) :=
  [
   -- central2
   [
    -- periodic, n = 5 … 8
    [[2.916666667, 0.4166666667, -1.666666667, 0.8333333333, -2.5],
     [2.916666667, 0.4166666667, -1.666666667, 0.8333333333, -1.25, -1.25],
     [1.666666667, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -1.25],
     [3.75, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -0.8333333333, -2.5]],
    -- dirichlet, n = 5 … 8
    [[1.666666667, 0.4166666667, -1.666666667, 0.8333333333, -1.25],
     [1.666666667, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 0],
     [1.666666667, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, 0],
     [1.666666667, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -0.8333333333, -1.25]],
    -- neumann, n = 5 … 8
    [[0.8, 0.4166666667, -1.666666667, 0.8333333333, -1.1],
     [0.8, 0.4166666667, -1.666666667, 0.8333333333, -1.25, -1.1],
     [0.8, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -1.1],
     [0.8, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -0.8333333333, -1.1]],
    -- oneSided, n = 5 … 8
    [[16.25, 0.4166666667, -1.666666667, 0.8333333333, -5.833333333],
     [16.25, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25],
     [16.25, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, 3.75],
     [16.25, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -0.8333333333, -7.5]]
   ],
   -- secondCentral2
   [
    -- periodic, n = 5 … 8
    [[36.11111111, -52.77777778, 38.88888889, -22.22222222, 0],
     [36.11111111, -52.77777778, 38.88888889, -22.22222222, 8.333333333, -8.333333333],
     [44.44444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -25],
     [30.55555556, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -22.22222222, 11.11111111]],
    -- dirichlet, n = 5 … 8
    [[44.44444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333],
     [44.44444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 0],
     [44.44444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -16.66666667],
     [44.44444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -22.22222222, 19.44444444]],
    -- neumann, n = 5 … 8
    [[50.22222222, -52.77777778, 38.88888889, -22.22222222, 9.333333333],
     [50.22222222, -52.77777778, 38.88888889, -22.22222222, 8.333333333, -7.333333333],
     [50.22222222, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -24],
     [50.22222222, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -22.22222222, 20.44444444]],
    -- oneSided, n = 5 … 8
    [[-144.4444444, -52.77777778, 38.88888889, -22.22222222, -83.33333333],
     [-144.4444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 38.88888889],
     [-144.4444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, 8.333333333],
     [-144.4444444, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -22.22222222, -52.77777778]]
   ],
   -- central4
   [
    -- periodic, n = 5 … 8
    [[4.236111111, 0.3472222222, -2.430555556, 1.805555556, -3.958333333],
     [4.027777778, 0.3472222222, -2.430555556, 1.597222222, -1.597222222, -1.944444444],
     [2.361111111, 0.5555555556, -2.430555556, 1.597222222, -2.013888889, 2.083333333, -2.152777778],
     [5.347222222, 0.2083333333, -2.430555556, 1.597222222, -2.013888889, 2.013888889, -0.9027777778, -3.819444444]],
    -- dirichlet, n = 5 … 8
    [[2.986111111, 0.5555555556, -2.430555556, 1.597222222, -1.805555556],
     [2.986111111, 0.5555555556, -2.430555556, 1.597222222, -1.805555556, 0.2083333333],
     [2.986111111, 0.5555555556, -2.430555556, 1.597222222, -2.013888889, 1.875, 0.2083333333],
     [2.986111111, 0.5555555556, -2.430555556, 1.597222222, -2.013888889, 2.013888889, -1.111111111, -1.805555556]],
    -- neumann, n = 5 … 8
    [[0.8, 0.7, -2.430555556, 1.572222222, -1.1],
     [0.8, 0.7, -2.430555556, 1.597222222, -1.622222222, -1.1],
     [0.8, 0.7, -2.430555556, 1.597222222, -2.013888889, 2.058333333, -1.1],
     [0.8, 0.7, -2.430555556, 1.597222222, -2.013888889, 2.013888889, -1.136111111, -1.1]],
    -- oneSided, n = 5 … 8
    [[36.875, -7.986111111, -2.430555556, 7.708333333, -23.40277778],
     [36.875, -7.986111111, -2.430555556, 1.597222222, -5.069444444, 11.18055556],
     [36.875, -7.986111111, -2.430555556, 1.597222222, -2.013888889, 2.013888889, 1.458333333],
     [36.875, -7.986111111, -2.430555556, 1.597222222, -2.013888889, 2.013888889, 1.458333333, -12.84722222]]
   ],
   -- forward2
   [
    -- periodic, n = 5 … 8
    [[16.25, -13.33333333, 7.5, -2.5, -7.916666667],
     [16.25, -13.33333333, 7.5, -3.75, 1.25, -7.916666667],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 6.25, -11.66666667],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 5.833333333, -5.833333333, -5.416666667]],
    -- dirichlet, n = 5 … 8
    [[16.25, -13.33333333, 7.5, -3.75, 0],
     [16.25, -13.33333333, 7.5, -3.75, 0, 0],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 5, -2.5],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 5.833333333, -7.083333333, 1.666666667]],
    -- neumann, n = 5 … 8
    [[16.25, -13.33333333, 7.5, -3.9, 3.633333333],
     [16.25, -13.33333333, 7.5, -3.75, 1.1, -3.45],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 6.1, -5.95],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 5.833333333, -7.233333333, 5.3]],
    -- oneSided, n = 5 … 8
    [[16.25, -13.33333333, 7.5, 0.8333333333, -5.833333333],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 1.25],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 1.25, 3.75],
     [16.25, -13.33333333, 7.5, -3.75, -1.25, 5.833333333, -0.8333333333, -7.5]]
   ],
   -- asymmetric
   [
    -- periodic, n = 5 … 8
    [[-1.527777778, 5, -4.722222222, 1.944444444, -0.6944444444],
     [-1.527777778, 5, -4.722222222, 2.361111111, -2.083333333, 0.9722222222],
     [-3.194444444, 5, -4.722222222, 2.361111111, -1.25, -0.4166666667, 2.222222222],
     [-0.4166666667, 5, -4.722222222, 2.361111111, -1.25, -0.2777777778, 0.8333333333, -1.527777778]],
    -- dirichlet, n = 5 … 8
    [[-3.194444444, 5, -4.722222222, 2.361111111, -1.666666667],
     [-3.194444444, 5, -4.722222222, 2.361111111, -1.666666667, -2.312964635e-17],
     [-3.194444444, 5, -4.722222222, 2.361111111, -1.25, -2.312964635e-17, 0.8333333333],
     [-3.194444444, 5, -4.722222222, 2.361111111, -1.25, -0.2777777778, 1.25, -2.222222222]],
    -- neumann, n = 5 … 8
    [[-4.35, 5, -4.722222222, 2.411111111, -2.677777778],
     [-4.35, 5, -4.722222222, 2.361111111, -2.033333333, -0.3166666667],
     [-4.35, 5, -4.722222222, 2.361111111, -1.25, -0.3666666667, 0.5166666667],
     [-4.35, 5, -4.722222222, 2.361111111, -1.25, -0.2777777778, 1.3, -3.233333333]],
    -- oneSided, n = 5 … 8
    [[16.25, 5, -4.722222222, 0.8333333333, -5.833333333],
     [16.25, 5, -4.722222222, 2.361111111, -1.25, 1.25],
     [16.25, 5, -4.722222222, 2.361111111, -1.25, 1.25, 3.75],
     [16.25, 5, -4.722222222, 2.361111111, -1.25, -0.2777777778, -0.8333333333, -7.5]]
   ]
  ]

/-- The grid data of `applyRef`. -/
def applyData (n : ℕ) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => (((7 * i.1 * i.1 + 3 * i.1) % 11 : ℕ).toFloat) / 4 - 1

/-- The boundaries of `applyRef`. -/
def applyBcs : List (Boundary Float) :=
  [.periodic, .dirichlet 0.5 (-0.25), .neumann 0.8 (-1.1), .oneSided]

/-- `s` on every boundary and `n = 5 … 8` against `want[bc][n - 5]` (the model; the error
relative to `1 + |want|`, the model has 10 significant digits); `apply` against
`applyInPlace` into a nonzero buffer, bit for bit; the interior nodes (every `i + oⱼ` inside the
grid) against the plain weighted sum. -/
def checkApply {k : ℕ} (name : String) (s : Stencil Float k) (want : List (List (List Float))) :
    IO Unit := do
  for (bc, bi) in applyBcs.zipIdx do
    for n in [5, 6, 7, 8] do
      let u := applyData n
      let y := s.apply bc 0.3 u
      let row := (want[bi]!)[n - 5]!
      let e := (List.finRange n).foldl
        (fun e i => max e ((y.get i - row[i.1]!).abs / (1 + (row[i.1]!).abs))) 0
      expect s!"apply {name} bc {bi} n = {n}" (e ≤ 1e-8) s!"relative error {e}"
      let z := s.applyInPlace bc 0.3 u (Tensor.ofFn fun _ => (7 : Float))
      expect s!"apply = applyInPlace {name} bc {bi} n = {n}"
        ((List.finRange n).all fun i => y.get i == z.get i)
      let uAt (p : ℤ) : Float :=
        if h : 0 ≤ p ∧ p < n then u.get ⟨p.toNat, by omega⟩ else 0
      for i in List.finRange n do
        if (List.finRange k).all (fun j => 0 ≤ (i.1 : ℤ) + s.offsets[j] &&
            (i.1 : ℤ) + s.offsets[j] < n) then
          let sum := (List.finRange k).foldl
            (fun acc j => acc + s.weights.get j * uAt ((i.1 : ℤ) + s.offsets[j])) 0
          expectNear s!"interior {name} bc {bi} n = {n} i = {i.1}" (y.get i)
            (sum / (0.3 : Float) ^ s.derivative) 1e-12

/-- The largest error of the periodic `s` on `sin` over `n` nodes of `[0, 2π)`. -/
def periodicSinError {k : ℕ} (s : Stencil Float k) (n : ℕ) : Float :=
  let h : Float := 2 * 3.141592653589793 / n.toFloat
  let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (i.1.toFloat * h)
  let y := s.apply .periodic h u
  (List.finRange n).foldl (fun e i => max e (y.get i - Float.cos (i.1.toFloat * h)).abs) 0

/-- The errors of the `oneSided` `s` at the boundary nodes `0` and `n - 1` on `sin` over the `n`
nodes `i / n` of `[0, 1)`, against the exact derivative `exact` (of the order `s.derivative`):
`(error at 0, error at n - 1)`. -/
def boundarySinError {k : ℕ} (s : Stencil Float k) (exact : Float → Float) (n : ℕ) :
    Float × Float :=
  let h : Float := 1 / n.toFloat
  let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (i.1.toFloat * h)
  let y := s.apply .oneSided h u
  if hn : 0 < n then
    ((y.get ⟨0, hn⟩ - exact 0).abs,
     (y.get ⟨n - 1, by omega⟩ - exact ((n - 1).toFloat * h)).abs)
  else (0, 0)

/-- The observed orders `log₂ (eᵢ / eᵢ₊₁)` of errors for halving steps. -/
def observedOrders (errs : List Float) : List Float :=
  (errs.zip errs.tail).map fun (a, b) => Float.log2 (a / b)

/-- Whether all `orders` lie in `[lo, hi]`. -/
def inBand (orders : List Float) (lo hi : Float) : Bool :=
  orders.all fun o => lo ≤ o && o ≤ hi

/-- `Stencil.apply` with every boundary against `stencil_apply_model` of `reference/plan_values.py`
(NumPy; the one-sided windows by `fornberg_vandermonde`), `apply` against `applyInPlace` into a
nonzero buffer, the interior nodes against the plain weighted sum, and the orders of convergence of
`central2` and `central4` on `sin`; the `oneSided` boundary rows keep the formal order (closed forms
on `applyData` and measured orders at the nodes `0` and `n - 1`).

Findings (measured; max error on the periodic grid of `[0, 2π)` with `n = 16, 32, …, 512` and
`applyAt` at `x = 1` with `h = 0.4 / 2ⁱ`, `i = 0 … 5`; the observed orders `log₂ (eₙ / e₂ₙ)`):

* `central2` periodic: errors `2.55e-2, 6.41e-3, 1.61e-3, 4.02e-4, 1.00e-4, 2.51e-5`, orders
  `1.992, 1.998, 1.999, 2.000, 2.000`;
* `central4` periodic: errors `7.78e-4, 4.93e-5, 3.09e-6, 1.93e-7, 1.21e-8, 7.56e-10`, orders
  `3.980, 3.995, 3.999, 4.000, 4.000`;
* `central2` `applyAt`: errors `1.43e-2, 3.59e-3, 9.00e-4, 2.25e-4, 5.63e-5, 1.41e-5`, orders
  `1.991, 1.998, 1.999, 2.000, 2.000`;
* `central4` `applyAt`: errors `4.52e-4, 2.87e-5, 1.80e-6, 1.13e-7, 7.03e-9, 4.40e-10`, orders
  `3.979, 3.995, 3.999, 4.000, 4.000`.

The orders approach 2 and 4 from below (the `h⁴`, `h⁶` terms); rounding is far below the errors
(`≈ 1e-16 / h`), so the bands are `[1.9, 2.1]` and `[3.8, 4.2]` over the whole range.

`oneSided` boundary rows (`sin` on the nodes `i / n` of `[0, 1)`, `n = 16, …, 512`, the error at
the node `0` / the node `n - 1` against `cos` resp. `-sin`; the window of `central2` is 3 nodes, of
`secondCentral2` 4 and of `central4` 5, `Stencil.windowWidth`):

* `central2`, node `0`: errors `1.30e-3, 3.25e-4, 8.14e-5, 2.03e-5, 5.09e-6, 1.27e-6`, orders
  `1.999, 2.000, 2.000, 2.000, 2.000`; node `n - 1`: errors `8.19e-4, 1.91e-4, 4.58e-5, 1.12e-5,
  2.78e-6, 6.91e-7`, orders `2.103, 2.056, 2.029, 2.015, 2.008`;
* `secondCentral2`, node `0`: errors `2.44e-4, 3.05e-5, 3.81e-6, 4.77e-7, 5.96e-8, 7.45e-9`, orders
  `2.999, 3.000, 3.000, 3.000, 3.000` (not 2: the leading error term is `h² f⁗(0)` and
  `sin⁗(0) = 0`); node `n - 1`: errors `2.73e-3, 7.20e-4, 1.84e-4, 4.66e-5, 1.17e-5, 2.93e-6`,
  orders `1.925, 1.966, 1.984, 1.992, 1.996`;
* `central4`, node `0`: errors `3.03e-6, 1.90e-7, 1.19e-8, 7.45e-10, 4.66e-11, 2.91e-12`, orders
  `3.993, 3.998, 4.000, 4.000, 4.000`; node `n - 1`: errors `2.05e-6, 1.16e-7, 6.85e-9, 4.16e-10,
  2.55e-11, 1.82e-12`, orders `4.143, 4.082, 4.043, 4.027, 3.804` (the last one is rounding,
  `≈ 1e-16 / h`).

So the bands are `[1.9, 2.2]` for `central2`, `[1.9, 2.2]` (`[1.9, 3.1]` at the node `0`) for
`secondCentral2` and `[3.7, 4.3]` for `central4`. With the old window of `k` nodes the boundary
rows of these three stencils were one order lower. -/
def testApply : IO Unit := do
  let c2 : Stencil Float 2 := Stencil.central2
  let c4 : Stencil Float 4 := Stencil.central4
  let ref := applyRef
  checkApply "central2" c2 ref[0]!
  checkApply "secondCentral2" (Stencil.secondCentral2 : Stencil Float 3) ref[1]!
  checkApply "central4" c4 ref[2]!
  checkApply "forward2" (Stencil.forward2 : Stencil Float 3) ref[3]!
  checkApply "asymmetric" (Stencil.uniform #v[-1, 0, 2] 1 : Stencil Float 3) ref[4]!
  -- `oneSided` with `n < k` is total: the window is the whole grid (the line `1 + 2 i`)
  let line : Float^[2] := ⊞[1.0, 3.0]
  let t := c4.apply .oneSided 1 line
  expectNear "oneSided n < k, start" (t.get 0) 2 1e-12
  expectNear "oneSided n < k, end" (t.get 1) 2 1e-12
  -- the boundary rows keep the formal order: closed forms on `applyData`
  let sc2 : Stencil Float 3 := Stencil.secondCentral2
  let n := 7
  let ud := applyData n
  let uv (i : ℕ) : Float := ud.get ⟨i % n, Nat.mod_lt _ (by decide)⟩
  let h := 0.3
  let y2 := c2.apply .oneSided h ud
  expectNear "central2 oneSided row 0" (y2.get 0) ((-3 * uv 0 + 4 * uv 1 - uv 2) / (2 * h)) 1e-12
  expectNear "central2 oneSided row n - 1" (y2.get 6)
    ((3 * uv 6 - 4 * uv 5 + uv 4) / (2 * h)) 1e-12
  let ys := sc2.apply .oneSided h ud
  expectNear "secondCentral2 oneSided row 0" (ys.get 0)
    ((2 * uv 0 - 5 * uv 1 + 4 * uv 2 - uv 3) / (h * h)) 1e-12
  expectNear "secondCentral2 oneSided row n - 1" (ys.get 6)
    ((2 * uv 6 - 5 * uv 5 + 4 * uv 4 - uv 3) / (h * h)) 1e-12
  -- one node, periodic: both neighbours are the node itself
  let one : Float^[1] := ⊞[2.0]
  expectNear "periodic n = 1" ((c2.apply .periodic 1 one).get 0) 0 1e-15
  -- the observed orders of convergence
  let ns : List ℕ := [16, 32, 64, 128, 256, 512]
  let hs : List Float := [0.4, 0.2, 0.1, 0.05, 0.025, 0.0125]
  let e2 := ns.map (periodicSinError c2)
  let e4 := ns.map (periodicSinError c4)
  let a2 := hs.map fun h => (c2.applyAt Float.sin 1 h - Float.cos 1).abs
  let a4 := hs.map fun h => (c4.applyAt Float.sin 1 h - Float.cos 1).abs
  expect "central2 periodic order" (inBand (observedOrders e2) 1.9 2.1) s!"{observedOrders e2}"
  expect "central4 periodic order" (inBand (observedOrders e4) 3.8 4.2) s!"{observedOrders e4}"
  expect "central2 applyAt order" (inBand (observedOrders a2) 1.9 2.1) s!"{observedOrders a2}"
  expect "central4 applyAt order" (inBand (observedOrders a4) 3.8 4.2) s!"{observedOrders a4}"
  -- the measured order of the `oneSided` boundary nodes `0` and `n - 1`
  let b2 := ns.map (boundarySinError c2 Float.cos)
  let bs := ns.map (boundarySinError sc2 fun x => -Float.sin x)
  let b4 := ns.map (boundarySinError c4 Float.cos)
  let ord (l : List (Float × Float)) : List Float × List Float :=
    (observedOrders (l.map (·.1)), observedOrders (l.map (·.2)))
  expect "central2 oneSided order, node 0" (inBand (ord b2).1 1.9 2.2) s!"{(ord b2).1}"
  expect "central2 oneSided order, node n - 1" (inBand (ord b2).2 1.9 2.2) s!"{(ord b2).2}"
  expect "secondCentral2 oneSided order, node 0" (inBand (ord bs).1 1.9 3.1) s!"{(ord bs).1}"
  expect "secondCentral2 oneSided order, node n - 1" (inBand (ord bs).2 1.9 2.2)
    s!"{(ord bs).2}"
  expect "central4 oneSided order, node 0" (inBand (ord b4).1 3.7 4.3) s!"{(ord b4).1}"
  expect "central4 oneSided order, node n - 1" (inBand (ord b4).2 3.7 4.3) s!"{(ord b4).2}"

/-- One row of `derivativeRef`: the function (`0`: `sin` at `1`, `1`: `exp` at `0.5`), the stencil
(`0`: `central2`, `1`: `central4`, `2`: `forward1`, `3`: `secondCentral2`), the `Config` (`step = 0`
is the automatic step), and the output of `derivative_model` (value, error estimate, evaluations,
levels used, status `0 converged`, `1 maxLevels`, `2 stepTooSmall`) with the exact derivative. -/
structure DerivativeCase where
  fn : ℕ
  st : ℕ
  step : Float
  levels : ℕ
  factor : Float
  rtol : Float
  atol : Float
  value : Float
  error : Float
  evals : ℕ
  usedLevels : ℕ
  status : ℕ
  exact : Float

/-- The rows of `derivative_model` of `reference/plan_values.py` (section 'Finite differences:
derivatives'; NumPy model of the algorithm of `Impl/Derivatives.lean`, not of SciPy). -/
def derivativeRef : List DerivativeCase := [
    ⟨0, 0, 0.1, 0, 2.0, 1e-08, 1e-12, 0.53940225216976, 0.0006749558766722119, 4, 0, 1, 0.5403023058681398⟩, -- h=0.1 levels=0: sin central2
    ⟨0, 0, 0.1, 1, 2.0, 1e-08, 1e-12, 0.5403021933386563, 0.0008999411688962455, 4, 1, 1, 0.5403023058681398⟩, -- h=0.1 levels=1: sin central2
    ⟨0, 0, 0.1, 2, 2.0, 1e-08, 1e-12, 0.5403023058664637, 1.1252780740544921e-07, 6, 2, 1, 0.5403023058681398⟩, -- h=0.1 levels=2: sin central2
    ⟨0, 0, 0.1, 3, 2.0, 1e-08, 1e-12, 0.5403023058681394, 1.6757706333692113e-12, 8, 3, 0, 0.5403023058681398⟩, -- h=0.1 levels=3: sin central2
    ⟨0, 0, 0.1, 4, 2.0, 1e-08, 1e-12, 0.5403023058681394, 1.6757706333692113e-12, 8, 3, 0, 0.5403023058681398⟩, -- h=0.1 levels=4: sin central2
    ⟨0, 0, 0.4, 0, 2.0, 1e-08, 1e-12, 0.5260090707417809, 0.01069841692747775, 4, 0, 1, 0.5403023058681398⟩, -- h=0.4 levels=0: sin central2
    ⟨0, 0, 0.4, 1, 2.0, 1e-08, 1e-12, 0.5402736266450846, 0.014264555903303666, 4, 1, 1, 0.5403023058681398⟩, -- h=0.4 levels=1: sin central2
    ⟨0, 0, 0.4, 2, 2.0, 1e-08, 1e-12, 0.5403022990271389, 2.8672382054284462e-05, 6, 2, 1, 0.5403023058681398⟩, -- h=0.4 levels=2: sin central2
    ⟨0, 0, 0.4, 3, 2.0, 1e-08, 1e-12, 0.540302305867903, 6.840764066318172e-09, 8, 3, 1, 0.5403023058681398⟩, -- h=0.4 levels=3: sin central2
    ⟨0, 0, 0.4, 4, 2.0, 1e-08, 1e-12, 0.5403023058681383, 2.353672812205332e-13, 10, 4, 0, 0.5403023058681398⟩, -- h=0.4 levels=4: sin central2
    ⟨0, 1, 0.1, 0, 2.0, 1e-08, 1e-12, 0.540300507003261, 1.6863353943241677e-06, 6, 0, 1, 0.5403023058681398⟩, -- h=0.1 levels=0: sin central4
    ⟨0, 1, 0.1, 1, 2.0, 1e-08, 1e-12, 0.540302305761015, 1.7987577539679833e-06, 6, 1, 1, 0.5403023058681398⟩, -- h=0.1 levels=1: sin central4
    ⟨0, 1, 0.1, 2, 2.0, 1e-08, 1e-12, 0.5403023058681349, 1.0711986853095823e-10, 8, 2, 0, 0.5403023058681398⟩, -- h=0.1 levels=2: sin central4
    ⟨0, 1, 0.1, 3, 2.0, 1e-08, 1e-12, 0.5403023058681349, 1.0711986853095823e-10, 8, 2, 0, 0.5403023058681398⟩, -- h=0.1 levels=3: sin central4
    ⟨0, 1, 0.1, 4, 2.0, 1e-08, 1e-12, 0.5403023058681349, 1.0711986853095823e-10, 8, 2, 0, 0.5403023058681398⟩, -- h=0.1 levels=4: sin central4
    ⟨0, 1, 0.4, 0, 2.0, 1e-08, 1e-12, 0.5398499484717217, 0.0004236781733628625, 6, 0, 1, 0.5403023058681398⟩, -- h=0.4 levels=0: sin central4
    ⟨0, 1, 0.4, 1, 2.0, 1e-08, 1e-12, 0.5403018718566421, 0.0004519233849203941, 6, 1, 1, 0.5403023058681398⟩, -- h=0.4 levels=1: sin central4
    ⟨0, 1, 0.4, 2, 2.0, 1e-08, 1e-12, 0.5403023058076235, 4.3395098137111177e-07, 8, 2, 1, 0.5403023058681398⟩, -- h=0.4 levels=2: sin central4
    ⟨0, 1, 0.4, 3, 2.0, 1e-08, 1e-12, 0.5403023058681383, 6.051481538094095e-11, 10, 3, 0, 0.5403023058681398⟩, -- h=0.4 levels=3: sin central4
    ⟨0, 1, 0.4, 4, 2.0, 1e-08, 1e-12, 0.5403023058681383, 6.051481538094095e-11, 10, 3, 0, 0.5403023058681398⟩, -- h=0.4 levels=4: sin central4
    ⟨0, 2, 0.1, 0, 2.0, 1e-08, 1e-12, 0.4973637525353891, 0.021681063187020122, 3, 0, 1, 0.5403023058681398⟩, -- h=0.1 levels=0: sin forward1
    ⟨0, 2, 0.1, 1, 2.0, 1e-08, 1e-12, 0.5407258789094294, 0.043362126374040244, 3, 1, 1, 0.5403023058681398⟩, -- h=0.1 levels=1: sin forward1
    ⟨0, 2, 0.1, 2, 2.0, 1e-08, 1e-12, 0.5403067837946455, 0.00041909511478388506, 4, 2, 1, 0.5403023058681398⟩, -- h=0.1 levels=2: sin forward1
    ⟨0, 2, 0.1, 3, 2.0, 1e-08, 1e-12, 0.5403022991793167, 4.484615328759212e-06, 5, 3, 1, 0.5403023058681398⟩, -- h=0.1 levels=3: sin forward1
    ⟨0, 2, 0.1, 4, 2.0, 1e-08, 1e-12, 0.5403023058565846, 6.677267849752866e-09, 6, 4, 1, 0.5403023058681398⟩, -- h=0.1 levels=4: sin forward1
    ⟨0, 2, 0.4, 0, 2.0, 1e-08, 1e-12, 0.3599468629514091, 0.09289364284523982, 3, 0, 1, 0.5403023058681398⟩, -- h=0.4 levels=0: sin forward1
    ⟨0, 2, 0.4, 1, 2.0, 1e-08, 1e-12, 0.5457341486418887, 0.18578728569047964, 3, 1, 1, 0.5403023058681398⟩, -- h=0.4 levels=1: sin forward1
    ⟨0, 2, 0.4, 2, 2.0, 1e-08, 1e-12, 0.5406046161515429, 0.005129532490345867, 4, 2, 1, 0.5403023058681398⟩, -- h=0.4 levels=2: sin forward1
    ⟨0, 2, 0.4, 3, 2.0, 1e-08, 1e-12, 0.5403008705930512, 0.00030374555849166374, 5, 3, 1, 0.5403023058681398⟩, -- h=0.4 levels=3: sin forward1
    ⟨0, 2, 0.4, 4, 2.0, 1e-08, 1e-12, 0.5403022934376901, 1.4228446388875327e-06, 6, 4, 1, 0.5403023058681398⟩, -- h=0.4 levels=4: sin forward1
    ⟨0, 3, 0.1, 0, 2.0, 1e-08, 1e-12, -0.8407699926874178, 0.000525700273501517, 5, 0, 1, -0.8414709848078965⟩, -- h=0.1 levels=0: sin secondCentral2
    ⟨0, 3, 0.1, 1, 2.0, 1e-08, 1e-12, -0.8414709263854199, 0.0007009336980020597, 5, 1, 1, -0.8414709848078965⟩, -- h=0.1 levels=1: sin secondCentral2
    ⟨0, 3, 0.1, 2, 2.0, 1e-08, 1e-12, -0.841470984807266, 5.8421846138578815e-08, 7, 2, 1, -0.8414709848078965⟩, -- h=0.1 levels=2: sin secondCentral2
    ⟨0, 3, 0.1, 3, 2.0, 1e-08, 1e-12, -0.841470984807975, 7.08988423525625e-13, 9, 3, 0, -0.8414709848078965⟩, -- h=0.1 levels=3: sin secondCentral2
    ⟨0, 3, 0.1, 4, 2.0, 1e-08, 1e-12, -0.841470984807975, 7.08988423525625e-13, 9, 3, 0, -0.8414709848078965⟩, -- h=0.1 levels=4: sin secondCentral2
    ⟨0, 3, 0.4, 0, 2.0, 1e-08, 1e-12, -0.8303110389518599, 0.008358779774238267, 5, 0, 1, -0.8414709848078965⟩, -- h=0.4 levels=0: sin secondCentral2
    ⟨0, 3, 0.4, 1, 2.0, 1e-08, 1e-12, -0.8414560786508443, 0.011145039698984394, 5, 1, 1, -0.8414709848078965⟩, -- h=0.4 levels=1: sin secondCentral2
    ⟨0, 3, 0.4, 2, 2.0, 1e-08, 1e-12, -0.8414709821427697, 1.490349192545537e-05, 7, 2, 1, -0.8414709848078965⟩, -- h=0.4 levels=2: sin secondCentral2
    ⟨0, 3, 0.4, 3, 2.0, 1e-08, 1e-12, -0.8414709848077871, 2.6650174289599704e-09, 9, 3, 0, -0.8414709848078965⟩, -- h=0.4 levels=3: sin secondCentral2
    ⟨0, 3, 0.4, 4, 2.0, 1e-08, 1e-12, -0.8414709848077871, 2.6650174289599704e-09, 9, 3, 0, -0.8414709848078965⟩, -- h=0.4 levels=4: sin secondCentral2
    ⟨1, 0, 0.1, 0, 2.0, 1e-08, 1e-12, 1.6514705137461927, 0.0020621899739292626, 4, 0, 1, 1.6487212707001282⟩, -- h=0.1 levels=0: exp central2
    ⟨1, 0, 0.1, 1, 2.0, 1e-08, 1e-12, 1.648720927114287, 0.0027495866319056095, 4, 1, 1, 1.6487212707001282⟩, -- h=0.1 levels=1: exp central2
    ⟨1, 0, 0.1, 2, 2.0, 1e-08, 1e-12, 1.6487212707052414, 3.435909543547666e-07, 6, 2, 1, 1.6487212707001282⟩, -- h=0.1 levels=2: exp central2
    ⟨1, 0, 0.1, 3, 2.0, 1e-08, 1e-12, 1.6487212707001342, 5.107247957880645e-12, 8, 3, 0, 1.6487212707001282⟩, -- h=0.1 levels=3: exp central2
    ⟨1, 0, 0.1, 4, 2.0, 1e-08, 1e-12, 1.6487212707001342, 5.107247957880645e-12, 8, 3, 0, 1.6487212707001282⟩, -- h=0.1 levels=4: exp central2
    ⟨1, 0, 0.4, 0, 2.0, 1e-08, 1e-12, 1.693040241351628, 0.03330549161544427, 4, 0, 1, 1.6487212707001282⟩, -- h=0.4 levels=0: exp central2
    ⟨1, 0, 0.4, 1, 2.0, 1e-08, 1e-12, 1.6486329191977023, 0.04440732215392562, 4, 1, 1, 1.6487212707001282⟩, -- h=0.4 levels=1: exp central2
    ⟨1, 0, 0.4, 2, 2.0, 1e-08, 1e-12, 1.6487212916974285, 8.83724997262636e-05, 6, 2, 1, 1.6487212707001282⟩, -- h=0.4 levels=2: exp central2
    ⟨1, 0, 0.4, 3, 2.0, 1e-08, 1e-12, 1.648721270699399, 2.0998029537366847e-08, 8, 3, 1, 1.6487212707001282⟩, -- h=0.4 levels=3: exp central2
    ⟨1, 0, 0.4, 4, 2.0, 1e-08, 1e-12, 1.6487212707001293, 7.30304705598428e-13, 10, 4, 0, 1.6487212707001282⟩, -- h=0.4 levels=4: exp central2
    ⟨1, 1, 0.1, 0, 2.0, 1e-08, 1e-12, 1.6487157684161953, 5.158698094698266e-06, 6, 0, 1, 1.6487212707001282⟩, -- h=0.1 levels=0: exp central4
    ⟨1, 1, 0.1, 1, 2.0, 1e-08, 1e-12, 1.6487212710274963, 5.502611301055893e-06, 6, 1, 1, 1.6487212707001282⟩, -- h=0.1 levels=1: exp central4
    ⟨1, 1, 0.1, 2, 2.0, 1e-08, 1e-12, 1.6487212707001286, 3.273676885129362e-10, 8, 2, 0, 1.6487212707001282⟩, -- h=0.1 levels=2: exp central4
    ⟨1, 1, 0.1, 3, 2.0, 1e-08, 1e-12, 1.6487212707001286, 3.273676885129362e-10, 8, 2, 0, 1.6487212707001282⟩, -- h=0.1 levels=3: exp central4
    ⟨1, 1, 0.1, 4, 2.0, 1e-08, 1e-12, 1.6487212707001286, 3.273676885129362e-10, 8, 2, 0, 1.6487212707001282⟩, -- h=0.1 levels=4: exp central4
    ⟨1, 1, 0.4, 0, 2.0, 1e-08, 1e-12, 1.6472873120235187, 0.0013456071741830833, 6, 0, 1, 1.6487212707001282⟩, -- h=0.4 levels=0: exp central4
    ⟨1, 1, 0.4, 1, 2.0, 1e-08, 1e-12, 1.6487226263426473, 0.0014353143191285778, 6, 1, 1, 1.6487212707001282⟩, -- h=0.4 levels=1: exp central4
    ⟨1, 1, 0.4, 2, 2.0, 1e-08, 1e-12, 1.6487212705125833, 1.355830063998198e-06, 8, 2, 1, 1.6487212707001282⟩, -- h=0.4 levels=2: exp central4
    ⟨1, 1, 0.4, 3, 2.0, 1e-08, 1e-12, 1.6487212707001346, 1.8755130781755724e-10, 10, 3, 0, 1.6487212707001282⟩, -- h=0.4 levels=3: exp central4
    ⟨1, 1, 0.4, 4, 2.0, 1e-08, 1e-12, 1.6487212707001346, 1.8755130781755724e-10, 10, 3, 0, 1.6487212707001282⟩, -- h=0.4 levels=4: exp central4
    ⟨1, 2, 0.1, 0, 2.0, 1e-08, 1e-12, 1.733975296903807, 0.04334035355846533, 3, 0, 1, 1.6487212707001282⟩, -- h=0.1 levels=0: exp forward1
    ⟨1, 2, 0.1, 1, 2.0, 1e-08, 1e-12, 1.6472945897868763, 0.08668070711693066, 3, 1, 1, 1.6487212707001282⟩, -- h=0.1 levels=1: exp forward1
    ⟨1, 2, 0.1, 2, 2.0, 1e-08, 1e-12, 1.6487301646999986, 0.001435574913122295, 4, 2, 1, 1.6487212707001282⟩, -- h=0.1 levels=2: exp forward1
    ⟨1, 2, 0.1, 3, 2.0, 1e-08, 1e-12, 1.6487212485489702, 8.916151028381947e-06, 5, 3, 1, 1.6487212707001282⟩, -- h=0.1 levels=3: exp forward1
    ⟨1, 2, 0.1, 4, 2.0, 1e-08, 1e-12, 1.648721270723027, 2.2174056812929166e-08, 6, 4, 1, 1.6487212707001282⟩, -- h=0.1 levels=4: exp forward1
    ⟨1, 2, 0.4, 0, 2.0, 1e-08, 1e-12, 2.027204601142054, 0.20204741729031195, 3, 0, 1, 1.6487212707001282⟩, -- h=0.4 levels=0: exp forward1
    ⟨1, 2, 0.4, 1, 2.0, 1e-08, 1e-12, 1.6231097665614302, 0.4040948345806239, 3, 1, 1, 1.6487212707001282⟩, -- h=0.4 levels=1: exp forward1
    ⟨1, 2, 0.4, 2, 2.0, 1e-08, 1e-12, 1.6493546244206854, 0.026244857859255122, 4, 2, 1, 1.6487212707001282⟩, -- h=0.4 levels=2: exp forward1
    ⟨1, 2, 0.4, 3, 2.0, 1e-08, 1e-12, 1.6487150342986194, 0.0006395901220659361, 5, 3, 1, 1.6487212707001282⟩, -- h=0.4 levels=3: exp forward1
    ⟨1, 2, 0.4, 4, 2.0, 1e-08, 1e-12, 1.6487212963094042, 6.262010784796601e-06, 6, 4, 1, 1.6487212707001282⟩, -- h=0.4 levels=4: exp forward1
    ⟨1, 3, 0.1, 0, 2.0, 1e-08, 1e-12, 1.6500956631522843, 0.0010308802291580932, 5, 0, 1, 1.6487212707001282⟩, -- h=0.1 levels=0: exp secondCentral2
    ⟨1, 3, 0.1, 1, 2.0, 1e-08, 1e-12, 1.6487211561800734, 0.001374506972210865, 5, 1, 1, 1.6487212707001282⟩, -- h=0.1 levels=1: exp secondCentral2
    ⟨1, 3, 0.1, 2, 2.0, 1e-08, 1e-12, 1.6487212707014909, 1.1452141746026712e-07, 7, 2, 1, 1.6487212707001282⟩, -- h=0.1 levels=2: exp secondCentral2
    ⟨1, 3, 0.1, 3, 2.0, 1e-08, 1e-12, 1.648721270698484, 3.006928039894774e-12, 9, 3, 0, 1.6487212707001282⟩, -- h=0.1 levels=3: exp secondCentral2
    ⟨1, 3, 0.1, 4, 2.0, 1e-08, 1e-12, 1.648721270698484, 3.006928039894774e-12, 9, 3, 0, 1.6487212707001282⟩, -- h=0.1 levels=4: exp secondCentral2
    ⟨1, 3, 0.4, 0, 2.0, 1e-08, 1e-12, 1.6708217989521321, 0.016597457796546644, 5, 0, 1, 1.6487212707001282⟩, -- h=0.4 levels=0: exp secondCentral2
    ⟨1, 3, 0.4, 1, 2.0, 1e-08, 1e-12, 1.6486918552234033, 0.022129943728728785, 5, 1, 1, 1.6487212707001282⟩, -- h=0.4 levels=1: exp secondCentral2
    ⟨1, 3, 0.4, 2, 2.0, 1e-08, 1e-12, 1.6487212759463694, 2.9420722966078117e-05, 7, 2, 1, 1.6487212707001282⟩, -- h=0.4 levels=2: exp secondCentral2
    ⟨1, 3, 0.4, 3, 2.0, 1e-08, 1e-12, 1.6487212707000252, 5.246344247922252e-09, 9, 3, 0, 1.6487212707001282⟩, -- h=0.4 levels=3: exp secondCentral2
    ⟨1, 3, 0.4, 4, 2.0, 1e-08, 1e-12, 1.6487212707000252, 5.246344247922252e-09, 9, 3, 0, 1.6487212707001282⟩, -- h=0.4 levels=4: exp secondCentral2
    ⟨0, 0, 0.1, 4, 2.0, 0.0, 0.0, 0.5403023058681485, 9.103828801926284e-15, 10, 4, 1, 0.5403023058681398⟩, -- rtol=atol=0: sin central2
    ⟨0, 0, 0.4, 3, 3.0, 0.0, 0.0, 0.5403023058681353, 6.008296082882225e-10, 8, 3, 1, 0.5403023058681398⟩, -- factor 3: sin central2
    ⟨0, 0, 0.4, 3, 1.5, 0.0, 0.0, 0.5403023058606377, 3.840157547507772e-08, 8, 3, 1, 0.5403023058681398⟩, -- factor 1.5: sin central2
    ⟨0, 0, 0.0, 4, 2.0, 1e-08, 1e-12, 0.5403023058631032, 0.0, 4, 1, 0, 0.5403023058681398⟩, -- automatic step: sin central2
    ⟨0, 0, 0.0, 0, 2.0, 1e-08, 1e-12, 0.5403023058631032, 0.0, 4, 0, 0, 0.5403023058681398⟩, -- automatic step, levels 0: sin central2
    ⟨0, 1, 0.1, 4, 2.0, 0.0, 0.0, 0.5403023058681332, 1.9984014443252818e-15, 12, 4, 1, 0.5403023058681398⟩, -- rtol=atol=0: sin central4
    ⟨0, 1, 0.4, 3, 3.0, 0.0, 0.0, 0.5403023058681437, 1.2295719997723609e-12, 16, 3, 1, 0.5403023058681398⟩, -- factor 3: sin central4
    ⟨0, 1, 0.4, 3, 1.5, 0.0, 0.0, 0.5403023058679527, 8.571583443028885e-10, 16, 3, 1, 0.5403023058681398⟩, -- factor 1.5: sin central4
    ⟨0, 1, 0.0, 4, 2.0, 1e-08, 1e-12, 0.5403023058680384, 1.000310945187266e-13, 6, 1, 0, 0.5403023058681398⟩, -- automatic step: sin central4
    ⟨0, 1, 0.0, 0, 2.0, 1e-08, 1e-12, 0.5403023058681384, 9.381384558082573e-14, 6, 0, 0, 0.5403023058681398⟩, -- automatic step, levels 0: sin central4
    ⟨0, 2, 0.1, 4, 2.0, 0.0, 0.0, 0.5403023058565846, 6.677267849752866e-09, 6, 4, 1, 0.5403023058681398⟩, -- rtol=atol=0: sin forward1
    ⟨0, 2, 0.4, 3, 3.0, 0.0, 0.0, 0.540302172992479, 8.867134378331976e-05, 5, 3, 1, 0.5403023058681398⟩, -- factor 3: sin forward1
    ⟨0, 2, 0.4, 3, 1.5, 0.0, 0.0, 0.5402948459267327, 0.0007331675824121531, 5, 3, 1, 0.5403023058681398⟩, -- factor 1.5: sin forward1
    ⟨0, 2, 0.0, 4, 2.0, 1e-08, 1e-12, 0.5403023003349229, 8.43926082350066e-08, 6, 4, 1, 0.5403023058681398⟩, -- automatic step: sin forward1
    ⟨0, 2, 0.0, 0, 2.0, 1e-08, 1e-12, 0.5403022989630699, 7.450580596923828e-09, 3, 0, 1, 0.5403023058681398⟩, -- automatic step, levels 0: sin forward1
    ⟨0, 3, 0.1, 4, 2.0, 0.0, 0.0, -0.8414709848029436, 5.031419725298747e-12, 11, 4, 1, -0.8414709848078965⟩, -- rtol=atol=0: sin secondCentral2
    ⟨0, 3, 0.4, 3, 3.0, 0.0, 0.0, -0.8414709848078695, 2.3404733706655634e-10, 9, 3, 1, -0.8414709848078965⟩, -- factor 3: sin secondCentral2
    ⟨0, 3, 0.4, 3, 1.5, 0.0, 0.0, -0.8414709848055723, 1.4963252192856658e-08, 9, 3, 1, -0.8414709848078965⟩, -- factor 1.5: sin secondCentral2
    ⟨0, 3, 0.0, 4, 2.0, 1e-08, 1e-12, -0.8414709866046906, 0.0, 5, 1, 0, -0.8414709848078965⟩, -- automatic step: sin secondCentral2
    ⟨0, 3, 0.0, 0, 2.0, 1e-08, 1e-12, -0.8414709866046906, 0.0, 5, 0, 0, -0.8414709848078965⟩, -- automatic step, levels 0: sin secondCentral2
    ⟨1, 0, 0.1, 4, 2.0, 0.0, 0.0, 1.648721270700111, 2.3092638912203256e-14, 10, 4, 1, 1.6487212707001282⟩, -- rtol=atol=0: exp central2
    ⟨1, 0, 0.4, 3, 3.0, 0.0, 0.0, 1.6487212707001224, 1.842614283376065e-09, 8, 3, 1, 1.6487212707001282⟩, -- factor 3: exp central2
    ⟨1, 0, 0.4, 3, 1.5, 0.0, 0.0, 1.648721270677121, 1.1808596012130579e-07, 8, 3, 1, 1.6487212707001282⟩, -- factor 1.5: exp central2
    ⟨1, 0, 0.0, 4, 2.0, 1e-08, 1e-12, 1.6487212707094125, 0.0, 4, 1, 0, 1.6487212707001282⟩, -- automatic step: exp central2
    ⟨1, 0, 0.0, 0, 2.0, 1e-08, 1e-12, 1.6487212707094125, 0.0, 4, 0, 0, 1.6487212707001282⟩, -- automatic step, levels 0: exp central2
    ⟨1, 1, 0.1, 4, 2.0, 0.0, 0.0, 1.648721270700132, 3.774758283725532e-15, 12, 4, 1, 1.6487212707001282⟩, -- rtol=atol=0: exp central4
    ⟨1, 1, 0.4, 3, 3.0, 0.0, 0.0, 1.64872127070013, 3.799183190267286e-12, 16, 3, 1, 1.6487212707001282⟩, -- factor 3: exp central4
    ⟨1, 1, 0.4, 3, 1.5, 0.0, 0.0, 1.6487212707007086, 2.667824627877735e-09, 16, 3, 1, 1.6487212707001282⟩, -- factor 1.5: exp central4
    ⟨1, 1, 0.0, 4, 2.0, 1e-08, 1e-12, 1.6487212706996643, 8.801848139228241e-13, 6, 1, 0, 1.6487212707001282⟩, -- automatic step: exp central4
    ⟨1, 1, 0.0, 0, 2.0, 1e-08, 1e-12, 1.6487212707005445, 8.251177519014163e-13, 6, 0, 0, 1.6487212707001282⟩, -- automatic step, levels 0: exp central4
    ⟨1, 2, 0.1, 4, 2.0, 0.0, 0.0, 1.648721270723027, 2.2174056812929166e-08, 6, 4, 1, 1.6487212707001282⟩, -- rtol=atol=0: exp forward1
    ⟨1, 2, 0.4, 3, 3.0, 0.0, 0.0, 1.6487207373525046, 0.0001836672543908957, 5, 3, 1, 1.6487212707001282⟩, -- factor 3: exp forward1
    ⟨1, 2, 0.4, 3, 1.5, 0.0, 0.0, 1.6486849633399363, 0.0015817803383637585, 5, 3, 1, 1.6487212707001282⟩, -- factor 1.5: exp forward1
    ⟨1, 2, 0.0, 4, 2.0, 1e-08, 1e-12, 1.6487212777137756, 0.0, 3, 1, 0, 1.6487212707001282⟩, -- automatic step: exp forward1
    ⟨1, 2, 0.0, 0, 2.0, 1e-08, 1e-12, 1.6487212777137756, 0.0, 3, 0, 0, 1.6487212707001282⟩, -- automatic step, levels 0: exp forward1
    ⟨1, 3, 0.1, 4, 2.0, 0.0, 0.0, 1.6487212706909344, 7.549516567451064e-12, 11, 4, 1, 1.6487212707001282⟩, -- rtol=atol=0: exp secondCentral2
    ⟨1, 3, 0.4, 3, 3.0, 0.0, 0.0, 1.648721270699376, 4.6101811257415193e-10, 9, 3, 1, 1.6487212707001282⟩, -- factor 3: exp secondCentral2
    ⟨1, 3, 0.4, 3, 1.5, 0.0, 0.0, 1.6487212706954892, 2.949885757885795e-08, 9, 3, 1, 1.6487212707001282⟩, -- factor 1.5: exp secondCentral2
    ⟨1, 3, 0.0, 4, 2.0, 1e-08, 1e-12, 1.648719372821451, 1.1581049941256083e-06, 11, 4, 1, 1.6487212707001282⟩, -- automatic step: exp secondCentral2
    ⟨1, 3, 0.0, 0, 2.0, 1e-08, 1e-12, 1.6487212628126144, 1.4901161193847656e-08, 5, 0, 0, 1.6487212707001282⟩, -- automatic step, levels 0: exp secondCentral2
    ⟨0, 0, 1e-300, 4, 2.0, 1e-08, 1e-12, 0.0, 0.0, 2, 0, 2, 0.5403023058681398⟩, -- step 1e-300: sin central2
    ⟨0, 0, 1e-300, 0, 2.0, 1e-08, 1e-12, 0.0, 0.0, 2, 0, 2, 0.5403023058681398⟩, -- step 1e-300, levels 0: sin central2
    ⟨0, 1, 1e-300, 4, 2.0, 1e-08, 1e-12, -1.3877787807814455e+283, 1.3877787807814455e+283, 4, 0, 2, 0.5403023058681398⟩, -- step 1e-300: sin central4
    ⟨0, 1, 1e-300, 0, 2.0, 1e-08, 1e-12, -1.3877787807814455e+283, 1.3877787807814455e+283, 4, 0, 2, 0.5403023058681398⟩, -- step 1e-300, levels 0: sin central4
    ⟨0, 2, 1e-300, 4, 2.0, 1e-08, 1e-12, 0.0, 0.0, 2, 0, 2, 0.5403023058681398⟩, -- step 1e-300: sin forward1
    ⟨0, 2, 1e-300, 0, 2.0, 1e-08, 1e-12, 0.0, 0.0, 2, 0, 2, 0.5403023058681398⟩, -- step 1e-300, levels 0: sin forward1
    ⟨0, 1, 1e-15, 4, 2.0, 1e-08, 1e-12, 0.7956010923557205, 0.23308809321230783, 8, 2, 2, 0.5403023058681398⟩, -- step 1e-15 (h3 <= tiny): sin central4
    ⟨0, 2, 1e-15, 4, 2.0, 1e-08, 1e-12, 0.48109664400423446, 0.1480297366166876, 4, 2, 2, 0.5403023058681398⟩, -- step 1e-15 (h3 <= tiny): sin forward1
]

/-- The function and the point of the row. -/
def derivativeFn (c : DerivativeCase) : (Float → Float) × Float :=
  if c.fn == 0 then (Float.sin, 1) else (Float.exp, 0.5)

/-- The `Config` of the row. -/
def derivativeCfg (c : DerivativeCase) : Derivatives.Config Float :=
  { step := if c.step == 0 then none else some c.step, levels := c.levels, factor := c.factor,
    rtol := c.rtol, atol := c.atol }

/-- `Derivatives.derivative` of the function, stencil and `Config` of the row. -/
def derivativeRun (c : DerivativeCase) : Derivatives.Result Float :=
  let (f, x) := derivativeFn c
  let cfg := derivativeCfg c
  match c.st with
  | 0 => Derivatives.derivative f x Stencil.central2 cfg
  | 1 => Derivatives.derivative f x Stencil.central4 cfg
  | 2 => Derivatives.derivative f x Stencil.forward1 cfg
  | _ => Derivatives.derivative f x Stencil.secondCentral2 cfg

/-- The status code of `DerivativeCase.status`. -/
def statusCode : Derivatives.Status → ℕ
  | .converged => 0
  | .maxLevels => 1
  | .stepTooSmall => 2

/-- `Derivatives.derivative` against the rows of `derivative_model` and the exact derivative, the
evaluation counts of the point reuse, and the stopping rules.

Rows: `sin` at `1` and `exp` at `0.5`; `central2`, `central4`, `forward1`, `secondCentral2`; the
steps `0.1` and `0.4` with `levels = 0 … 4`; `rtol = atol = 0` (`maxLevels`), `factor = 3` and
`1.5`, the automatic step (`levels = 4` and `0`), and the steps `1e-300` and `1e-15`
(`stepTooSmall`). `evals`, `levels` and `status` match exactly everywhere.

Tolerances. The values and error estimates of explicit steps match the model to `1e-12` relative to
the value (`1e-12` absolute for the error estimate): the Float operations are the same. With the
automatic step rounding dominates (the noise `machinePrec / h ^ m` is `≈ 1e-10` for the first and
`≈ 1e-8` for the second derivative, amplified by the Richardson combinations), so the value is
compared to `1e-6`. Where truncation dominates the value is also within `3 · error + 1e-12` of the
exact derivative (the estimate is above the true error, `|D₁ - D₀|` being `3/4` of the error of
`D₀` for `central2`); with the automatic step the bounds are those of rounding: `1e-9` for
`central2`, `central4`, `1e-6` for `forward1` and `1e-5` for `secondCentral2`. The steps `1e-300`
(`central4`: the weights do not cancel) and `1e-15` return rounding noise, which is not
compared. -/
def testDerivative : IO Unit := do
  let mut n : ℕ := 0
  for c in derivativeRef do
    n := n + 1
    let r := derivativeRun c
    let name := s!"derivative row {n} (fn {c.fn} st {c.st} step {c.step} levels {c.levels} factor {c.factor})"
    expect s!"{name} evals" (r.evals == c.evals) s!"got {r.evals}, want {c.evals}"
    expect s!"{name} levels" (r.levels == c.usedLevels) s!"got {r.levels}, want {c.usedLevels}"
    expect s!"{name} status" (statusCode r.status == c.status) s!"got {statusCode r.status}, want {c.status}"
    let noise : Bool := c.step == 1e-15 || (c.step == 1e-300 && c.st == 1)
    unless noise do
      let auto : Bool := c.step == 0
      let vtol := if auto then 1e-6 else 1e-12 * c.value.abs
      let etol := if auto then 1e-6 else 1e-12
      expectNear s!"{name} value" r.value c.value vtol
      expectNear s!"{name} error" r.error c.error etol
      if r.status != .stepTooSmall then
        let ctol : Float :=
          if !auto then 3 * r.error + 1e-12
          else if c.st ≤ 1 then 1e-9 else if c.st == 2 then 1e-6 else 1e-5
        expectNear s!"{name} exact" r.value c.exact ctol
  -- the evaluation counts of the task: `central2` 10, `central4` with `factor = 2` 12 (reused
  -- points), `forward1` 6, `central2` with `levels = 0` 4
  let cfg : Derivatives.Config Float := { step := some 0.1, rtol := 0, atol := 0 }
  let c2 := Derivatives.derivative Float.sin 1 Stencil.central2 cfg
  expect "central2 levels 4 evals" (c2.evals == 10 && c2.status == .maxLevels && c2.levels == 4)
  let c4 := Derivatives.derivative Float.sin 1 Stencil.central4 cfg
  expect "central4 factor 2 evals" (c4.evals == 12 && c4.status == .maxLevels)
  let f1 := Derivatives.derivative Float.sin 1 Stencil.forward1 cfg
  expect "forward1 evals" (f1.evals == 6)
  let c0 := Derivatives.derivative Float.sin 1 Stencil.central2 { cfg with levels := 0 }
  expect "central2 levels 0 evals" (c0.evals == 4 && c0.levels == 0)
  -- no reuse with `factor = 3` or `1.5` (`central4`: `2 ≠ 1 · 3 ^ d`), and with `factor = 1` the
  -- points repeat (no reuse, `3 · 2` evaluations)
  let c43 := Derivatives.derivative Float.sin 1 Stencil.central4 { cfg with factor := 3 }
  expect "central4 factor 3 evals" (c43.evals == 20)
  let c1 := Derivatives.derivative Float.sin 1 Stencil.central2 { cfg with factor := 1, levels := 2 }
  expect "central2 factor 1 evals" (c1.evals == 6)
  -- a chain of reuse: the offsets `1, 2, 4` with `factor = 2`: at level `j ≥ 1` the points `2` and
  -- `4` are `1` and `2` of the level `j - 1`, and the point `2` is itself a reused value (stored
  -- again), so the count is `3 + 3` and the value is that of evaluating every point directly
  let sc : Stencil Float 3 := { Stencil.uniform #v[1, 2, 4] 1 with order := 1 }
  let cc := Derivatives.derivative Float.sin 1 sc { step := some 0.4, levels := 3, rtol := 0, atol := 0 }
  expect "chain evals" (cc.evals == 6 && cc.status == .maxLevels && cc.levels == 3)
  expectNear "chain value (model)" cc.value 0.5403413462813009 1e-12
  expectNear "chain error (model)" cc.error 0.029373818141716468 1e-12
  let dq (j : ℕ) : Float := sc.applyAt Float.sin 1 (0.4 / 2 ^ j)
  -- the Richardson table by hand, `order 1`, not symmetric: exponents `1, 2, 3`
  let a1 := dq 1 + (dq 1 - dq 0) / (2 ^ 1 - 1)
  let b1 := dq 2 + (dq 2 - dq 1) / (2 ^ 1 - 1)
  let a2 := b1 + (b1 - a1) / (2 ^ 2 - 1)
  let c0 := dq 3
  let c1 := c0 + (c0 - dq 2) / (2 ^ 1 - 1)
  let c2 := c1 + (c1 - b1) / (2 ^ 2 - 1)
  let c3 := c2 + (c2 - a2) / (2 ^ 3 - 1)
  expectNear "chain value (direct)" cc.value c3 1e-13
  -- `central4` with `factor = 2` and the default tolerances converges at level 2 with 8 points
  let c42 := Derivatives.derivative Float.sin 1 Stencil.central4 { cfg with rtol := 1e-8, atol := 1e-12 }
  expect "central4 converged evals" (c42.evals == 8 && c42.status == .converged && c42.levels == 2)
  -- the defaults of the signature: `central2`, `Config {}`, the automatic step
  let d : Derivatives.Result Float := Derivatives.derivative Float.sin 1
  expect "default derivative" (d.evals == 4 && d.status == .converged && d.levels == 1)
  expectNear "default derivative value" d.value (Float.cos 1) 1e-9
  -- the automatic step: `machinePrec ^ (1 / (p + m)) * max 1 |x|`
  let eps : Float := 2.220446049250313e-16
  let a1 := Impl.FinDiff.Derivatives.autoStep (Stencil.central2 : Stencil Float 2) 1
  expectNear "autoStep central2" a1 (eps ^ (1 / 3 : Float)) 1e-18
  let a4 := Impl.FinDiff.Derivatives.autoStep (Stencil.central2 : Stencil Float 2) (-4)
  expectNear "autoStep scale" a4 (4 * a1) 1e-17
  let af := Impl.FinDiff.Derivatives.autoStep (Stencil.forward1 : Stencil Float 2) 0.5
  expectNear "autoStep forward1" af (eps ^ (1 / 2 : Float)) 1e-20
  let as := Impl.FinDiff.Derivatives.autoStep (Stencil.secondCentral2 : Stencil Float 3) 0.5
  expectNear "autoStep secondCentral2" as (eps ^ (1 / 4 : Float)) 1e-18
  -- the exponents: `central2` `2, 4, 6`, `forward1` `1, 2, 3`
  let ex := Impl.FinDiff.Derivatives.exponent (Stencil.central2 : Stencil Float 2)
  expect "exponent central2" (ex 0 == 2 && ex 1 == 4 && ex 2 == 6)
  let ef := Impl.FinDiff.Derivatives.exponent (Stencil.forward1 : Stencil Float 2)
  expect "exponent forward1" (ef 0 == 1 && ef 1 == 2 && ef 2 == 3)
  -- a non-finite quotient stops with `stepTooSmall` and the last diagonal entry: `f` is `NaN`
  -- within `0.15` of `1`, so the quotient with `h = 0.1` is `NaN`; the run is the `levels = 1` row
  let nanSin : Float → Float := fun t => if (t - 1).abs < 0.15 then 0 / 0 else Float.sin t
  let nd := Derivatives.derivative nanSin 1 Stencil.central2 { step := some 0.4 }
  expect "nonfinite status" (nd.status == .stepTooSmall && nd.levels == 1 && nd.evals == 6)
  expectNear "nonfinite value" nd.value 0.5402736266450846 1e-12
  expectNear "nonfinite error" nd.error 0.014264555903303666 1e-12
  -- a quotient that is `NaN` from the start: `levels = 0` returns it with `stepTooSmall`
  let nz := Derivatives.derivative (fun _ => 0 / 0 : Float → Float) 1 Stencil.central2
    { step := some 0.1, levels := 0 }
  expect "nonfinite levels 0" (nz.status == .stepTooSmall && nz.levels == 0 && nz.evals == 4)

/-- `gradient_model` rows `(stencil, step, [g₀, g₁])` of the Rosenbrock function at `(-1.2, 1)`;
stencil `0 = central2`, `1 = forward1`, `2 = central4`. -/
def gradRosenRef : List (ℕ × Float × List Float) := [
    (0, 0.01, [-215.6480000000002, -88.00000000000007]), -- central2
    (0, 0.001, [-215.60047999997423, -87.99999999999564]), -- central2
    (1, 0.01, [-208.9979000000003, -87.0000000000001]), -- forward1
    (1, 0.001, [-214.93547989998163, -87.89999999999054]), -- forward1
    (2, 0.01, [-215.59999999999988, -88.00000000000003]), -- central4
    (2, 0.001, [-215.59999999996404, -87.99999999999342]), -- central4
]

/-- `hessian_model` rows `(step, [h₀₀, h₀₁, h₁₀, h₁₁])` of the Rosenbrock function. -/
def hessRosenRef : List (Float × List Float) := [
    (0.01, [1330.019999999976, 480.00000000000927, 480.00000000000927, 199.99999999999574]),
    (0.001, [1330.000199985193, 480.00000000048004, 480.00000000048004, 200.00000001019203]),
]

/-- `jacobian_model` rows `(stencil, step, [J₀₀, J₀₁, J₁₀, J₁₁])` of `lotkaVolterraRhs` at
`(10, 5)`. -/
def jacLVRef : List (ℕ × Float × List Float) := [
    (0, 0.01, [-3.499999999999659, -9.999999999999432, 4.999999999999716, 6.999999999999318]), -- central2
    (0, 0.001, [-3.4999999999953957, -10.000000000005116, 4.9999999999954525, 7.000000000005002]), -- central2
    (1, 0.01, [-3.499999999999659, -9.999999999999432, 4.999999999999716, 6.999999999999318]), -- forward1
    (1, 0.001, [-3.4999999999953957, -10.000000000005116, 4.9999999999954525, 7.000000000005002]), -- forward1
    (2, 0.01, [-3.4999999999993037, -9.99999999999952, 4.999999999999849, 6.999999999999451]), -- central4
    (2, 0.001, [-3.499999999990955, -10.000000000008669, 4.9999999999919, 7.0000000000063345]), -- central4
]

/-- `jacobian_model` rows of `(x, y) ↦ (x y, x + sin y)` at `(1, 2)`. -/
def jacXYRef : List (ℕ × Float × List Float) := [
    (0, 0.01, [2.0000000000000018, 0.9999999999999898, 1.0000000000000009, -0.41613990080120455]), -- central2
    (0, 0.001, [1.9999999999998908, 0.9999999999998899, 1.0000000000000009, -0.4161467671892627]), -- central2
    (1, 0.01, [2.0000000000000018, 0.9999999999999787, 1.0000000000000009, -0.42068635004806065]), -- forward1
    (1, 0.001, [1.9999999999997797, 0.9999999999998899, 0.9999999999998899, -0.416601415864859]), -- forward1
    (2, 0.01, [2.000000000000018, 0.9999999999999898, 0.9999999999999842, -0.4161468364084264]), -- central4
    (2, 0.001, [1.9999999999998352, 0.9999999999997511, 1.000000000000112, -0.4161468365470322]), -- central4
]

/-- The Rosenbrock function (the value of `Examples.rosenbrock`). -/
def rosenF (x : Float^[2]) : Float := (Examples.rosenbrock x).1

/-- The analytic Hessian of the Rosenbrock function, row-major. -/
def rosenHess (x : Float^[2]) : List Float :=
  [2 - 400 * x[(1 : Fin 2)] + 1200 * x[(0 : Fin 2)] * x[(0 : Fin 2)], -400 * x[(0 : Fin 2)],
    -400 * x[(0 : Fin 2)], 200]

/-- `gradient` with the stencil of the index `si` (`0 = central2`, `1 = forward1`,
`2 = central4`). -/
def gradientWith (si : ℕ) (f : Float^[2] → Float) (x : Float^[2]) (step : Option Float) :
    Float^[2] :=
  match si with
  | 0 => Derivatives.gradient f x Stencil.central2 step
  | 1 => Derivatives.gradient f x Stencil.forward1 step
  | _ => Derivatives.gradient f x Stencil.central4 step

/-- `jacobian` with the stencil of the index `si`. -/
def jacobianWith (si : ℕ) (f : Float^[2] → Float^[2]) (x : Float^[2]) (step : Option Float) :
    Float^[2, 2] :=
  match si with
  | 0 => Derivatives.jacobian f x Stencil.central2 step
  | 1 => Derivatives.jacobian f x Stencil.forward1 step
  | _ => Derivatives.jacobian f x Stencil.central4 step

/-- The entries of a `2 × 2` matrix, row-major. -/
def entries2 (A : Float^[2, 2]) : List Float :=
  [A[(0 : Fin 2), (0 : Fin 2)], A[(0 : Fin 2), (1 : Fin 2)], A[(1 : Fin 2), (0 : Fin 2)],
    A[(1 : Fin 2), (1 : Fin 2)]]

/-- The entries of a vector of length `2`. -/
def entries1 (g : Float^[2]) : List Float := [g[(0 : Fin 2)], g[(1 : Fin 2)]]

/-- Checks `got` against the model `want` (`1e-12` relative) and the exact `exact` within
`2 |want - exact| + 1e-9` (the truncation error of the model, which `got` shares). -/
def checkVsModel (name : String) (got want exact : List Float) : IO Unit := do
  expect s!"{name} length" (got.length == want.length && got.length == exact.length)
  for ((g, w), e) in (got.zip want).zip exact do
    expectNear s!"{name} model" g w (1e-12 * w.abs + 1e-13)
    expectNear s!"{name} exact" g e (2 * (w - e).abs + 1e-9)

/-- The three-variable function of the symmetry test. -/
def sym3 (y : Float^[3]) : Float :=
  y[(0 : Fin 3)] * y[(1 : Fin 3)] * y[(1 : Fin 3)] + Float.exp y[(2 : Fin 3)] * y[(0 : Fin 3)] +
    Float.sin (y[(1 : Fin 3)] * y[(2 : Fin 3)])

/-- The same function counting its calls in `r` (the test for the evaluation counts: the
side effect is a hidden counter, so it needs `unsafe`). -/
unsafe def sym3CountedImpl (r : IO.Ref ℕ) (y : Float^[3]) : Float :=
  unsafeBaseIO (do r.modify (· + 1); pure (sym3 y))

@[implemented_by sym3CountedImpl] opaque sym3Counted (r : IO.Ref ℕ) (y : Float^[3]) : Float

/-- `gradient`, `jacobian` and `hessian` against `gradient_model`, `jacobian_model` and
`hessian_model` of `reference/plan_values.py`, the analytic derivatives, the automatic step, the
exact symmetry of the Hessian, `jacobian` of a scalar function against `gradient` and the
evaluation counts.

Cases: the gradient and Hessian of `Examples.rosenbrock` at `(-1.2, 1)`, the Jacobian of
`Examples.lotkaVolterraRhs` (time `0`) at `(10, 5)` and of `(x, y) ↦ (x y, x + sin y)` at `(1, 2)`;
`central2`, `forward1` and `central4`; the steps `1e-2` and `1e-3` (the Hessian has only the steps).

Tolerances. The model uses the same Float operations (only the `central4` weights may differ in
the last bit), so entries match to `1e-12` relative. The analytic values are compared at the
truncation level of the model: `|got - exact| ≤ 2 |model - exact| + 1e-9`. With the automatic step
the bounds are those of truncation plus rounding (`machinePrec |f| / h`): `1e-6` for `central2`
and `central4` (`h ≈ 6e-6` and `7e-4` times the scale), `1e-3` for `forward1` (`h ≈ 1.5e-8`, error
`h f'' / 2 ≈ 1e-5` on Rosenbrock) and for the Hessian (`h ≈ 1.2e-4`: `h² f'''' / 12 + 4 machinePrec
|f| / h² ≈ 3e-6 + 1e-6`). -/
def testGradient : IO Unit := do
  let xr : Float^[2] := ⊞[-1.2, 1.0]
  let xl : Float^[2] := ⊞[10.0, 5.0]
  let xs : Float^[2] := ⊞[1.0, 2.0]
  let gradExact := entries1 (Examples.rosenbrock xr).2
  -- gradient of Rosenbrock
  for (si, h, want) in gradRosenRef do
    checkVsModel s!"rosenbrock gradient {si} {h}" (entries1 (gradientWith si rosenF xr (some h)))
      want gradExact
  -- Hessian of Rosenbrock
  for (h, want) in hessRosenRef do
    checkVsModel s!"rosenbrock hessian {h}" (entries2 (Derivatives.hessian rosenF xr (some h)))
      want (rosenHess xr)
  -- Jacobians
  let lvExact : List Float := [-3.5, -10, 5, 7]
  for (si, h, want) in jacLVRef do
    checkVsModel s!"Lotka-Volterra jacobian {si} {h}"
      (entries2 (jacobianWith si (Examples.lotkaVolterraRhs 0) xl (some h))) want lvExact
  let xyF : Float^[2] → Float^[2] := fun u =>
    ⊞[u[(0 : Fin 2)] * u[(1 : Fin 2)], u[(0 : Fin 2)] + Float.sin u[(1 : Fin 2)]]
  let xyExact : List Float := [2, 1, 1, Float.cos 2]
  for (si, h, want) in jacXYRef do
    checkVsModel s!"xy jacobian {si} {h}" (entries2 (jacobianWith si xyF xs (some h))) want xyExact
  -- the automatic step against the analytic values
  for si in [0, 1, 2] do
    let tol : Float := if si == 1 then 1e-3 else 1e-6
    let name := s!"automatic step {si}"
    for (g, e) in (entries1 (gradientWith si rosenF xr none)).zip gradExact do
      expectNear s!"{name} rosenbrock gradient" g e tol
    for (g, e) in (entries2 (jacobianWith si (Examples.lotkaVolterraRhs 0) xl none)).zip lvExact do
      expectNear s!"{name} Lotka-Volterra jacobian" g e tol
    for (g, e) in (entries2 (jacobianWith si xyF xs none)).zip xyExact do
      expectNear s!"{name} xy jacobian" g e tol
  for (g, e) in (entries2 (Derivatives.hessian rosenF xr none)).zip (rosenHess xr) do
    expectNear "automatic step rosenbrock hessian" g e 1e-3
  -- the Hessian is exactly symmetric (bitwise), in three variables, with both kinds of step
  let x3 : Float^[3] := ⊞[0.3, -0.7, 1.1]
  for step in [some 1e-3, none] do
    let H := Derivatives.hessian sym3 x3 step
    for i in List.finRange 3 do
      for j in List.finRange 3 do
        expect s!"hessian symmetric {i} {j}" (H[i, j] == H[j, i])
  let H := Derivatives.hessian sym3 x3 (some 1e-3)
  let a3 : List (List Float) :=
    let (x0, x1, x2) := (0.3, -0.7, 1.1)
    [[0, 2 * x1, Float.exp x2],
     [2 * x1, 2 * x0 - x2 * x2 * Float.sin (x1 * x2),
       Float.cos (x1 * x2) - x1 * x2 * Float.sin (x1 * x2)],
     [Float.exp x2, Float.cos (x1 * x2) - x1 * x2 * Float.sin (x1 * x2),
       x0 * Float.exp x2 - x1 * x1 * Float.sin (x1 * x2)]]
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      expectNear s!"hessian sym3 {i} {j}" (H[i, j]) ((a3[i.1]!)[j.1]!) 1e-5
  -- the Jacobian of a one-component function is the gradient, bitwise, for every step
  for si in [0, 1, 2] do
    for step in [some 1e-2, some 1e-3, none] do
      let g := gradientWith si rosenF xr step
      let jf : Float^[2] → Float^[1] := fun y => ⊞[rosenF y]
      let J : Float^[1, 2] :=
        match si with
        | 0 => Derivatives.jacobian jf xr Stencil.central2 step
        | 1 => Derivatives.jacobian jf xr Stencil.forward1 step
        | _ => Derivatives.jacobian jf xr Stencil.central4 step
      for i in List.finRange 2 do
        expect s!"jacobian = gradient {si} {i}" (J[(0 : Fin 1), i] == g[i])
  -- the evaluation counts: `1 + 2 n²` for the Hessian, one gradient for the Jacobian of `f`
  -- (the result is used before the counter is read, so that the pure call is not dropped)
  let r ← IO.mkRef 0
  let hc := Derivatives.hessian (sym3Counted r) x3 (some 1e-3)
  expect "hessian counted value" (hc[(0 : Fin 3), (0 : Fin 3)] == H[(0 : Fin 3), (0 : Fin 3)])
  expect "hessian evals" ((← r.get) == 1 + 2 * 3 * 3) s!"{← r.get}"
  r.set 0
  let gc := Derivatives.gradient (sym3Counted r) x3 Stencil.central2 (some 1e-3)
  expect "gradient counted value" (gc[(0 : Fin 3)].isFinite)
  expect "gradient central2 evals" ((← r.get) == 6) s!"{← r.get}"
  r.set 0
  let gf := Derivatives.gradient (sym3Counted r) x3 Stencil.forward1 (some 1e-3)
  expect "gradient counted value" (gf[(0 : Fin 3)].isFinite)
  expect "gradient forward1 evals" ((← r.get) == 4) s!"{← r.get}"
  r.set 0
  let g4 := Derivatives.gradient (sym3Counted r) x3 Stencil.central4 (some 1e-3)
  expect "gradient counted value" (g4[(0 : Fin 3)].isFinite)
  expect "gradient central4 evals" ((← r.get) == 12) s!"{← r.get}"
  r.set 0
  let jc := Derivatives.jacobian (fun y => (⊞[sym3Counted r y] : Float^[1])) x3 Stencil.central2
    (some 1e-3)
  expect "jacobian counted value" (jc[(0 : Fin 1), (0 : Fin 3)].isFinite)
  expect "jacobian central2 evals" ((← r.get) == 6) s!"{← r.get}"

/-- The map `ℝ³ → ℝ²` of the JVP tests, `(y₀ y₁² + exp y₂, sin (y₀ y₂) + y₁³)`. -/
def jvpF (y : Float^[3]) : Float^[2] :=
  let (y0, y1, y2) := (y[(0 : Fin 3)], y[(1 : Fin 3)], y[(2 : Fin 3)])
  ⊞[y0 * y1 * y1 + Float.exp y2, Float.sin (y0 * y2) + y1 * y1 * y1]

/-- `jvpF` in place: the value is written into the buffer. -/
def jvpFInPlace (y : Float^[3]) (dst : Float^[2]) : Float^[2] :=
  let v := jvpF y
  (dst.set (0 : Fin 2) v[(0 : Fin 2)]).set (1 : Fin 2) v[(1 : Fin 2)]

/-- `jvpF` counting its calls in `r` (the side effect is a hidden counter, so it needs `unsafe`). -/
unsafe def jvpFCountedImpl (r : IO.Ref ℕ) (y : Float^[3]) : Float^[2] :=
  unsafeBaseIO (do r.modify (· + 1); pure (jvpF y))

@[implemented_by jvpFCountedImpl] opaque jvpFCounted (r : IO.Ref ℕ) (y : Float^[3]) : Float^[2]

/-- The exact Jacobian of `jvpF` times `v`, at `y`: the rows `(y₁², 2 y₀ y₁, exp y₂)` and
`(y₂ cos (y₀ y₂), 3 y₁², y₀ cos (y₀ y₂))`. -/
def jvpExact (y v : Float^[3]) : List Float :=
  let (y0, y1, y2) := (y[(0 : Fin 3)], y[(1 : Fin 3)], y[(2 : Fin 3)])
  let (v0, v1, v2) := (v[(0 : Fin 3)], v[(1 : Fin 3)], v[(2 : Fin 3)])
  [y1 * y1 * v0 + 2 * y0 * y1 * v1 + Float.exp y2 * v2,
   y2 * Float.cos (y0 * y2) * v0 + 3 * y1 * y1 * v1 + y0 * Float.cos (y0 * y2) * v2]

/-- The entries of a vector of length `2` of the JVP tests. -/
def jvpEntries (g : Float^[2]) : List Float := [g[(0 : Fin 2)], g[(1 : Fin 2)]]

/-- The largest relative error `|got - want| / |want|` of the entries. -/
def jvpRelError (got want : List Float) : Float :=
  (got.zip want).foldl (fun m (g, w) => max m ((g - w).abs / w.abs)) 0

/-- `Derivatives.jvp` and `jvpInPlace` on `jvpF` at `x = (0.3, -0.7, 1.1)`, `v = (1, -2, 1/2)`,
against the exact Jacobian times `v`.

* The automatic step: `forward1` is within `2e-7` relative (measured `7.3e-8`: the step
  `√machinePrec (1 + ‖x‖)/‖v‖` moves the argument by `3.5e-8`, so truncation and rounding are of
  the order `1e-8` to `1e-7`) and `central2` (`machinePrec ^ (1/3) (1 + ‖x‖)/‖v‖`) is closer,
  within `1e-9` (measured `1.9e-10`).
* `v = 0` gives `0` with no evaluation of `f`.
* The evaluations: `forward1` costs one with `fx = some (f x)` and two without, `central2`
  two, whatever `fx`; the value is bitwise the same with and without `fx`.
* An explicit step is used as given (`forward1`, `h = 1e-6`: the quotient of `f`).
* `jvpInPlace` with an in-place `f` and its own buffers is bitwise `jvp`, also when the buffers
  are reused for a second product. -/
def testJvp : IO Unit := do
  let x : Float^[3] := ⊞[0.3, -0.7, 1.1]
  let v : Float^[3] := ⊞[1.0, -2.0, 0.5]
  let want := jvpExact x v
  let fx := jvpF x
  -- accuracy of the automatic step
  let eF := jvpRelError (jvpEntries (Derivatives.jvp jvpF x v)) want
  let eC := jvpRelError (jvpEntries (Derivatives.jvp jvpF x v Stencil.central2)) want
  IO.println s!"jvp automatic step: forward1 relative error {eF * 1e9}e-9, central2 {eC * 1e9}e-9"
  expect "jvp forward1 automatic step" (eF < 2e-7) s!"{eF}"
  expect "jvp central2 automatic step" (eC < 1e-9) s!"{eC}"
  expect "jvp central2 closer than forward1" (eC < eF) s!"{eC} {eF}"
  -- the explicit step is the difference quotient of `f` along `v`
  let h : Float := 1e-6
  let q : Float^[2] := ⊞[(jvpF (x + h • v))[(0 : Fin 2)] - fx[(0 : Fin 2)],
    (jvpF (x + h • v))[(1 : Fin 2)] - fx[(1 : Fin 2)]]
  let g := Derivatives.jvp jvpF x v Stencil.forward1 (some h)
  for i in List.finRange 2 do
    expectNear s!"jvp forward1 quotient {i}" g[i] (q[i] / h) 1e-9
  -- `v = 0`
  let r ← IO.mkRef 0
  let g0 := Derivatives.jvp (jvpFCounted r) x 0
  expect "jvp zero direction" (g0[(0 : Fin 2)] == 0 && g0[(1 : Fin 2)] == 0)
  let g0' := Derivatives.jvp (jvpFCounted r) x 0 Stencil.central2 (some 1e-3)
  expect "jvp zero direction central2" (g0'[(0 : Fin 2)] == 0 && g0'[(1 : Fin 2)] == 0)
  expect "jvp zero direction evals" ((← r.get) == 0) s!"{← r.get}"
  -- the value is bitwise the same with `fx`, and the evaluations
  for (name, st) in [("forward1", some 1e-3), ("forward1 automatic", none)] do
    r.set 0
    let a := Derivatives.jvp (jvpFCounted r) x v Stencil.forward1 st
    expect s!"jvp {name} value" (a[(0 : Fin 2)].isFinite)
    expect s!"jvp {name} evals without fx" ((← r.get) == 2) s!"{← r.get}"
    r.set 0
    let b := Derivatives.jvp (jvpFCounted r) x v Stencil.forward1 st (some fx)
    expect s!"jvp {name} value with fx" (b[(0 : Fin 2)].isFinite)
    expect s!"jvp {name} evals with fx" ((← r.get) == 1) s!"{← r.get}"
    for i in List.finRange 2 do
      expect s!"jvp {name} fx bitwise {i}" (a[i] == b[i])
  for st in [some 1e-3, none] do
    r.set 0
    let a := Derivatives.jvp (jvpFCounted r) x v Stencil.central2 st
    expect "jvp central2 value" (a[(0 : Fin 2)].isFinite)
    expect "jvp central2 evals" ((← r.get) == 2) s!"{← r.get}"
    let b := Derivatives.jvp jvpF x v Stencil.central2 st (some fx)
    for i in List.finRange 2 do
      expect s!"jvp central2 fx bitwise {i}" (a[i] == b[i])
  -- `jvpInPlace` is bitwise `jvp`
  let xs : Float^[3] := 0
  let fxb : Float^[2] := 0
  let w : Float^[2] := 0
  let dst : Float^[2] := 0
  for st in [some 1e-3, none] do
    let a := Derivatives.jvp jvpF x v Stencil.forward1 st
    let b := Derivatives.jvpInPlace jvpFInPlace x v xs fxb w dst Stencil.forward1 st
    let c := Derivatives.jvpInPlace jvpFInPlace x v xs fxb w dst Stencil.forward1 st (some fx)
    let a2 := Derivatives.jvp jvpF x v Stencil.central4 st
    let b2 := Derivatives.jvpInPlace jvpFInPlace x v xs fxb w dst Stencil.central4 st
    for i in List.finRange 2 do
      expect s!"jvpInPlace = jvp forward1 {i}" (a[i] == b[i])
      expect s!"jvpInPlace = jvp forward1 fx {i}" (a[i] == c[i])
      expect s!"jvpInPlace = jvp central4 {i}" (a2[i] == b2[i])
  -- the buffers are reused for another product
  let v2 : Float^[3] := ⊞[-0.5, 0.25, 2.0]
  let b1 := Derivatives.jvpInPlace jvpFInPlace x v xs fxb w dst
  let b2 := Derivatives.jvpInPlace jvpFInPlace x v2 xs fxb w dst
  for i in List.finRange 2 do
    expect s!"jvpInPlace reused buffers {i}" (b2[i] == (Derivatives.jvp jvpF x v2)[i])
    expect s!"jvpInPlace first {i}" ((b1)[i] == (Derivatives.jvp jvpF x v)[i])

/-! ### The Jacobian-vector product on a general `X`, `Y`

`Derivatives.jvp_eq_applyAt`, `jvp_forward1`, `jvp_zero`, `jvp_forward1_tendsto` and `jvpInPlace_eq`
are stated at vector spaces `X`, `Y` with `[RNorm X ℝ]`, the laws of `rnorm` being hypotheses
(`hz : ‖0‖ = 0`, `hdef : ‖v‖ ≤ 0 → v = 0`). At `ℝ^[I] → ℝ^[J]` `rnorm = ‖·‖`
(`rnorm_eq_norm_tensor`), so the former statements follow: the component `j` is the linear
functional `coord j`, and `v ≠ 0` is `0 < ‖v‖` (`norm_pos_iff`). At a product `ℝ^[I] × ℝ^[J]` the
laws are those of NumLean's L2 `instRNormProd`. -/

section JvpGeneral

open SciLeanReborn.Spec.LinearAlgebra (rnorm_eq_norm_tensor)

variable {I : Type} {nI : ℕ} [IndexType I nI] {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The coordinate functional `y ↦ y[j]` of `ℝ^[J]`. -/
noncomputable def coord (j : J) : ℝ^[J] →ₗ[ℝ] ℝ where
  toFun y := y[j]
  map_add' y z := Tensor.getElem_add y z j
  map_smul' c y := Tensor.getElem_smul c y j

theorem rnorm_zero_tensor : RNorm.rnorm (0 : ℝ^[J]) = 0 := by
  rw [rnorm_eq_norm_tensor, norm_zero]

theorem rnorm_def_tensor (v : ℝ^[J]) (h : RNorm.rnorm v ≤ 0) : v = 0 := by
  rw [rnorm_eq_norm_tensor] at h
  exact norm_le_zero_iff.mp h

theorem rnorm_pos_tensor {v : ℝ^[J]} (hv : v ≠ 0) : 0 < RNorm.rnorm v := by
  rw [rnorm_eq_norm_tensor]
  exact norm_pos_iff.mpr hv

theorem rnorm_zero_prod : RNorm.rnorm (0 : ℝ^[I] × ℝ^[J]) = 0 := by
  rw [rnorm_prod_def]
  simp only [Prod.fst_zero, Prod.snd_zero, rnorm_zero_tensor, mul_zero, add_zero]
  exact Real.sqrt_zero

theorem rnorm_def_prod (v : ℝ^[I] × ℝ^[J]) (h : RNorm.rnorm v ≤ 0) : v = 0 := by
  rw [rnorm_prod_def] at h
  have hS := Real.sqrt_eq_zero'.mp (le_antisymm h (Real.sqrt_nonneg _))
  have h1 : RNorm.rnorm v.1 * RNorm.rnorm v.1 = 0 := by
    nlinarith [mul_self_nonneg (RNorm.rnorm v.1), mul_self_nonneg (RNorm.rnorm v.2)]
  have h2 : RNorm.rnorm v.2 * RNorm.rnorm v.2 = 0 := by
    nlinarith [mul_self_nonneg (RNorm.rnorm v.1), mul_self_nonneg (RNorm.rnorm v.2)]
  exact Prod.ext (rnorm_def_tensor _ (mul_self_eq_zero.mp h1).le)
    (rnorm_def_tensor _ (mul_self_eq_zero.mp h2).le)

/-- The component form of the former `Derivatives.jvp_eq_applyAt` at `ℝ^[I] → ℝ^[J]`. -/
example {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (hv : v ≠ 0) (s : Stencil ℝ k) (h : ℝ)
    (j : J) :
    (Derivatives.jvp f x v s (some h))[j] = s.applyAt (fun t => (f (x + t • v))[j]) 0 h :=
  Derivatives.jvp_eq_applyAt f x v (rnorm_pos_tensor hv) s h (coord j)

example (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (h : ℝ) (hh : h ≠ 0) :
    Derivatives.jvp f x v Stencil.forward1 (some h) = h⁻¹ • (f (x + h • v) - f x) :=
  Derivatives.jvp_forward1 rnorm_def_tensor f x v h hh

example {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I]) (s : Stencil ℝ k) (step : Option ℝ)
    (fx : Option (ℝ^[J])) : Derivatives.jvp f x 0 s step fx = 0 :=
  Derivatives.jvp_zero rnorm_zero_tensor f x s step fx

open Filter Topology in
example (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => Derivatives.jvp f x v Stencil.forward1 (some h)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x v)) :=
  Derivatives.jvp_forward1_tendsto rnorm_def_tensor f x v hf

example {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (fp : ℝ^[I] → ℝ^[J]) (hf : ∀ y b, f y b = fp y)
    (x v xs : ℝ^[I]) (fxb w dst : ℝ^[J]) (s : Stencil ℝ k) (step : Option ℝ)
    (fx : Option (ℝ^[J])) :
    Derivatives.jvpInPlace f x v xs fxb w dst s step fx = Derivatives.jvp fp x v s step fx :=
  Derivatives.jvpInPlace_eq f fp hf x v xs fxb w dst s step fx

/-! The domain a product, the values a product, and the matrices `ℝ^[I, J]`. -/

example (f : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (x v : ℝ^[I] × ℝ^[J]) (h : ℝ) (hh : h ≠ 0) :
    Derivatives.jvp f x v Stencil.forward1 (some h) = h⁻¹ • (f (x + h • v) - f x) :=
  Derivatives.jvp_forward1 rnorm_def_prod f x v h hh

example {k : ℕ} (f : ℝ^[I] × ℝ^[J] → ℝ^[J]) (x : ℝ^[I] × ℝ^[J]) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option (ℝ^[J])) : Derivatives.jvp f x 0 s step fx = 0 :=
  Derivatives.jvp_zero rnorm_zero_prod f x s step fx

example (f : ℝ^[I, J] → ℝ^[I, J]) (x v : ℝ^[I, J]) (h : ℝ) (hh : h ≠ 0) :
    Derivatives.jvp f x v Stencil.forward1 (some h) = h⁻¹ • (f (x + h • v) - f x) :=
  Derivatives.jvp_forward1 rnorm_def_tensor f x v h hh

/-! The axioms of the generalized public theorems: only `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvp_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvp_eq_sum

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvp_eq_applyAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvp_eq_applyAt

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvp_forward1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvp_forward1

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvp_fx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvp_fx

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvp_zero

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvp_forward1_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvp_forward1_tendsto

/--
info: 'SciLeanReborn.FinDiff.Derivatives.jvpInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Derivatives.jvpInPlace_eq

end JvpGeneral

/-! #### Call shapes (the types the skeleton of the generalization plan fixed)

`Float^[n]` (`testJvp`), a product domain, `Float^[I, J]` and `Complex64^[I]` over `Float` (a real
directional derivative of a complex function: the offsets and weights are real). -/

section JvpCalls

variable {I : Type} {nI : ℕ} [IndexType I nI] {J : Type} {nJ : ℕ} [IndexType J nJ]

example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] := Derivatives.jvp f x v
example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] :=
  Derivatives.jvp f x v Stencil.central2
example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] :=
  Derivatives.jvp f x v Stencil.forward1 (some 1e-6)
example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] :=
  Derivatives.jvp f x v Stencil.forward1 none (some (f x))
example (f : Float^[3] → Float^[2] → Float^[2]) (x v xs : Float^[3]) (fxb w dst : Float^[2]) :
    Float^[2] :=
  Derivatives.jvpInPlace f x v xs fxb w dst Stencil.forward1 (some 1e-3)
example (f : Float^[3] → Float^[2] → Float^[2]) (x v xs : Float^[3]) (fxb w dst : Float^[2]) :
    Float^[2] :=
  Derivatives.jvpInPlace f x v xs fxb w dst
example (f : Float^[I] × Float^[J] → Float^[J]) (x v : Float^[I] × Float^[J]) : Float^[J] :=
  Derivatives.jvp f x v
example (f : Float^[I] × Float^[J] → Float^[I] × Float^[J]) (x v : Float^[I] × Float^[J]) :
    Float^[I] × Float^[J] :=
  Derivatives.jvp f x v Stencil.central2
example (f : Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (x v xs : Float^[I] × Float^[J]) (fxb w dst : Float^[I] × Float^[J]) :
    Float^[I] × Float^[J] :=
  Derivatives.jvpInPlace f x v xs fxb w dst
example (f : Float^[I, J] → Float^[I, J]) (x v : Float^[I, J]) : Float^[I, J] :=
  Derivatives.jvp f x v
example (f : Complex64^[I] → Complex64^[I]) (x v : Complex64^[I]) : Complex64^[I] :=
  Derivatives.jvp f x v
example (f : Complex64^[I] → Complex64^[I] → Complex64^[I]) (x v xs fxb w dst : Complex64^[I]) :
    Complex64^[I] :=
  Derivatives.jvpInPlace f x v xs fxb w dst Stencil.central2

end JvpCalls

/-! #### Run-time tests of the general JVP -/

/-- A smooth map `ℝⁿ → ℝ²` of the entries `a 0, …, a (n-1)`: `(Σ sin(aₖ)(k+1), Σ aₖ a_{k+1 mod n})`. -/
def jvpG (n : ℕ) (a : ℕ → Float) : Float^[2] :=
  ⊞[(List.range n).foldl (fun s k => s + Float.sin (a k) * (k + 1).toFloat) 0,
    (List.range n).foldl (fun s k => s + a k * a ((k + 1) % n)) 0]

/-- `jvpG 5` on the flat `Float^[5]`. -/
def jvpG5 (y : Float^[5]) : Float^[2] :=
  jvpG 5 fun k => if h : k < 5 then y[(⟨k, h⟩ : Fin 5)] else 0

/-- `jvpG 5` on the product `Float^[3] × Float^[2]`, the same entries in the same order. -/
def jvpGP (y : Float^[3] × Float^[2]) : Float^[2] :=
  jvpG 5 fun k => if h : k < 3 then y.1[(⟨k, h⟩ : Fin 3)]
    else if h : k < 5 then y.2[(⟨k - 3, by omega⟩ : Fin 2)] else 0

/-- `jvpG 6` on the flat `Float^[6]`. -/
def jvpG6 (y : Float^[6]) : Float^[2] :=
  jvpG 6 fun k => if h : k < 6 then y[(⟨k, h⟩ : Fin 6)] else 0

/-- `jvpG 6` on the nested `Float^[2, 3]`, the entry `(i, j)` being the flat entry `3 i + j`. -/
def jvpGN (y : Float^[2, 3]) : Float^[2] :=
  jvpG 6 fun k => if h : k < 6 then y[(⟨k / 3, by omega⟩ : Fin 2), (⟨k % 3, by omega⟩ : Fin 3)]
    else 0

/-- A function counting its calls in `r` (the side effect is a hidden counter, so it needs
`unsafe`). -/
unsafe def jvpCountImpl {α β : Type} [Inhabited β] (r : IO.Ref ℕ) (f : α → β) (y : α) : β :=
  unsafeBaseIO (do r.modify (· + 1); pure (f y))

@[implemented_by jvpCountImpl] opaque jvpCount {α β : Type} [Inhabited β] (r : IO.Ref ℕ)
    (f : α → β) (y : α) : β

/-- `z ↦ z²` on `Complex64^[4]`, holomorphic. -/
def jvpSq (z : Complex64^[4]) : Complex64^[4] :=
  Tensor.ofFn fun j => (⟨z[j].re * z[j].re - z[j].im * z[j].im, 2 * z[j].re * z[j].im⟩ : Complex64)

/-- (d) of `testJvpGeneral`, for the stencil `st`: `jvpInPlace` at the product is bitwise `jvp`, with
the same buffers reused for a second direction. -/
def jvpInPlaceProduct {k : ℕ} (name : String) (st : Stencil Float k) : IO Unit := do
  let xP : Float^[3] × Float^[2] := (⊞[0.3, -0.7, 1.1], ⊞[0.4, -0.2])
  let vP : Float^[3] × Float^[2] := (⊞[1.0, -2.0, 0.5], ⊞[0.25, 1.5])
  let vP2 : Float^[3] × Float^[2] := (⊞[-0.5, 0.75, 2.0], ⊞[1.0, -1.25])
  let xs : Float^[3] × Float^[2] := (0, 0)
  let fxb : Float^[2] := 0
  let w0 : Float^[2] := 0
  let dst : Float^[2] := 0
  let fIn := fun (y : Float^[3] × Float^[2]) (d : Float^[2]) => CopyInto.copyInto (jvpGP y) d
  let a := Derivatives.jvp jvpGP xP vP st
  let b := Derivatives.jvpInPlace fIn xP vP xs fxb w0 dst st
  let a2 := Derivatives.jvp jvpGP xP vP2 st
  let b2 := Derivatives.jvpInPlace fIn xP vP2 xs fxb w0 dst st
  for i in List.finRange 2 do
    expect s!"jvpInPlace product {name} = jvp {i}" (a[i] == b[i])
    expect s!"jvpInPlace product {name} reused buffers {i}" (a2[i] == b2[i])

/-- `Derivatives.jvp` at a product, a nested tensor and `Complex64^[4]` (over `Float`).

* (a) `jvpGP` on `Float^[3] × Float^[2]` against `jvpG5` on the flat `Float^[5]`: with an explicit
  step the values are bitwise equal for `forward1` and `central2`, with the automatic step they
  agree within `1e-12` relative (the product `rnorm` sums in a different order);
* (b) `jvpGN` on `Float^[2, 3]` against `jvpG6` on `Float^[6]`, the same way;
* (c) `z ↦ z²` on `Complex64^[4]` in a real direction `v`: `2 z v`, `central2` is exact for a
  quadratic up to rounding;
* (d) `jvpInPlace` at the product is bitwise `jvp`, also with reused buffers;
* (e) the zero direction makes no evaluation of `f`. -/
def testJvpGeneral : IO Unit := do
  let x5 : Float^[5] := ⊞[0.3, -0.7, 1.1, 0.4, -0.2]
  let v5 : Float^[5] := ⊞[1.0, -2.0, 0.5, 0.25, 1.5]
  let xP : Float^[3] × Float^[2] := (⊞[0.3, -0.7, 1.1], ⊞[0.4, -0.2])
  let vP : Float^[3] × Float^[2] := (⊞[1.0, -2.0, 0.5], ⊞[0.25, 1.5])
  -- (a)
  for (name, st) in [("forward1", Stencil.forward1), ("central2", Stencil.central2)] do
    let a := Derivatives.jvp jvpG5 x5 v5 st (some 1e-6)
    let b := Derivatives.jvp jvpGP xP vP st (some 1e-6)
    for i in List.finRange 2 do
      expect s!"jvp product {name} explicit step bitwise {i}" (a[i] == b[i])
    let a := jvpEntries (Derivatives.jvp jvpG5 x5 v5 st)
    let b := jvpEntries (Derivatives.jvp jvpGP xP vP st)
    let e := jvpRelError b a
    IO.println s!"jvp product {name} automatic step: relative difference to flat {e}"
    expect s!"jvp product {name} automatic step" (e < 1e-12) s!"{e}"
  -- (b)
  let x6 : Float^[6] := ⊞[0.3, -0.7, 1.1, 0.4, -0.2, 0.9]
  let v6 : Float^[6] := ⊞[1.0, -2.0, 0.5, 0.25, 1.5, -1.0]
  let xN : Float^[2, 3] := Tensor.ofFn fun ij : Fin 2 × Fin 3 => x6[(⟨3 * ij.1.val + ij.2.val, by omega⟩ : Fin 6)]
  let vN : Float^[2, 3] := Tensor.ofFn fun ij : Fin 2 × Fin 3 => v6[(⟨3 * ij.1.val + ij.2.val, by omega⟩ : Fin 6)]
  for (name, st) in [("forward1", Stencil.forward1), ("central2", Stencil.central2)] do
    let a := Derivatives.jvp jvpG6 x6 v6 st (some 1e-6)
    let b := Derivatives.jvp jvpGN xN vN st (some 1e-6)
    for i in List.finRange 2 do
      expect s!"jvp nested {name} explicit step bitwise {i}" (a[i] == b[i])
    let e := jvpRelError (jvpEntries (Derivatives.jvp jvpGN xN vN st))
      (jvpEntries (Derivatives.jvp jvpG6 x6 v6 st))
    IO.println s!"jvp nested {name} automatic step: relative difference to flat {e}"
    expect s!"jvp nested {name} automatic step" (e < 1e-12) s!"{e}"
  -- (c)
  let z : Complex64^[4] := Tensor.ofFn fun j : Fin 4 =>
    (⟨0.3 + 0.2 * j.val.toFloat, 0.5 - 0.1 * j.val.toFloat⟩ : Complex64)
  let w : Complex64^[4] := Tensor.ofFn fun j : Fin 4 =>
    (⟨1.0 - 0.3 * j.val.toFloat, 0.25 + 0.4 * j.val.toFloat⟩ : Complex64)
  let g := Derivatives.jvp jvpSq z w Stencil.central2
  for j in List.finRange 4 do
    let (zr, zi, wr, wi) := (z[j].re, z[j].im, w[j].re, w[j].im)
    expectNear s!"jvp complex re {j}" g[j].re (2 * (zr * wr - zi * wi)) 1e-7
    expectNear s!"jvp complex im {j}" g[j].im (2 * (zr * wi + zi * wr)) 1e-7
  -- (d)
  jvpInPlaceProduct "forward1" Stencil.forward1
  jvpInPlaceProduct "central4" Stencil.central4
  -- (e)
  let r ← IO.mkRef 0
  let g0 := Derivatives.jvp (jvpCount r jvpGP) xP 0
  expect "jvp product zero direction" (g0[(0 : Fin 2)] == 0 && g0[(1 : Fin 2)] == 0)
  let g0' := Derivatives.jvp (jvpCount r jvpGP) xP 0 Stencil.central2 (some 1e-3)
  expect "jvp product zero direction central2" (g0'[(0 : Fin 2)] == 0 && g0'[(1 : Fin 2)] == 0)
  expect "jvp product zero direction evals" ((← r.get) == 0) s!"{← r.get}"
  let gc := Derivatives.jvp (jvpCount r jvpGP) xP vP Stencil.central2
  expect "jvp product value" gc[(0 : Fin 2)].isFinite
  expect "jvp product evals" ((← r.get) == 2) s!"{← r.get}"

/-- One row of `sciDerRef` (`scipy.differentiate.derivative` at `x`). -/
structure SciDerCase where
  fn : ℕ
  order : ℕ
  x : Float
  df : Float
  err : Float
  nfev : ℕ
  nit : ℕ
  status : Int

/-- `scipy.differentiate.derivative` rows of `reference/plan_values.py` (SciPy 1.16.2). -/
def sciDerRef : List SciDerCase := [
    ⟨0, 8, 0.1, 0.995004165278015, 2.5969226769007037e-12, 11, 2, 0⟩, -- sin
    ⟨0, 8, 0.5, 0.8775825618903639, 2.2923885012460232e-12, 11, 2, 0⟩, -- sin
    ⟨0, 8, 1.0, 0.5403023058681313, 1.4086509736443986e-12, 11, 2, 0⟩, -- sin
    ⟨0, 8, 2.0, -0.416146836547135, 1.085354028873553e-12, 11, 2, 0⟩, -- sin
    ⟨0, 2, 0.1, 0.9950040071263757, 4.744548398605275e-07, 21, 10, -2⟩, -- sin
    ⟨0, 2, 0.5, 0.8775824224023836, 4.184638697779519e-07, 21, 10, -2⟩, -- sin
    ⟨0, 2, 1.0, 0.5403022199893712, 2.576361168848962e-07, 21, 10, -2⟩, -- sin
    ⟨0, 2, 2.0, -0.4161467704024062, 1.9843426457555324e-07, 21, 10, -2⟩, -- sin
    ⟨1, 8, 0.1, 1.105170918075629, 2.8972380050618085e-12, 11, 2, 0⟩, -- exp
    ⟨1, 8, 0.5, 1.6487212707001007, 4.32365254710021e-12, 11, 2, 0⟩, -- exp
    ⟨1, 8, 1.0, 2.7182818284590198, 7.137401780710206e-12, 11, 2, 0⟩, -- exp
    ⟨1, 8, 2.0, 7.389056098930581, 1.942623839568114e-11, 11, 2, 0⟩, -- exp
    ⟨1, 2, 0.1, 1.1051710937379084, 5.269866392154654e-07, 21, 10, -2⟩, -- exp
    ⟨1, 2, 0.5, 1.6487215327573495, 7.861717108426092e-07, 21, 10, -2⟩, -- exp
    ⟨1, 2, 1.0, 2.718282260518208, 1.2961781976628117e-06, 21, 10, -2⟩, -- exp
    ⟨1, 2, 2.0, 7.389057273389426, 3.5233774724474642e-06, 21, 10, -2⟩, -- exp
]

/-- The status name. -/
def statusName : Derivatives.Status → String
  | .converged => "converged" | .maxLevels => "maxLevels" | .stepTooSmall => "stepTooSmall"

/-- `x` in scientific notation with three digits (for the printed measurements). -/
def sci (x : Float) : String :=
  if x.isNaN then "NaN" else if x.isInf then "inf" else if x == 0 then "0" else
    let e := (Float.log10 x.abs).floor
    let m := x / (10 : Float) ^ e
    s!"{(m * 100).round / 100}e{e.toInt64}"

/-- The function of the index (`0`: `sin`, `1`: `exp`) and its derivative. -/
def calcFn (i : ℕ) : (Float → Float) × (Float → Float) :=
  if i == 0 then (Float.sin, Float.cos) else (Float.exp, Float.exp)

/-- The stencil of the index (`0`: `central2`, `1`: `central4`, `2`: `forward1`) applied by
`derivative`. -/
def derivWith (si : ℕ) (f : Float → Float) (x : Float) (cfg : Derivatives.Config Float) :
    Derivatives.Result Float :=
  match si with
  | 0 => Derivatives.derivative f x Stencil.central2 cfg
  | 1 => Derivatives.derivative f x Stencil.central4 cfg
  | _ => Derivatives.derivative f x Stencil.forward1 cfg

/-- The measured behaviour of `derivative` (`central2`, default tolerances, automatic step) for
`levels = L` on `sin` (`fi = 0`) and `exp` (`fi = 1`) at `x = 1e-3, 1, 1e3` (`xi = 0, 1, 2`): an
upper bound of the relative error, the status code (`0 converged`, `1 maxLevels`, `2 stepTooSmall`),
the levels used and the evaluations. The bounds are about three times the measured values. -/
def autoExpect (fi xi L : ℕ) : Float × ℕ × ℕ × ℕ :=
  match fi, xi with
  | 0, 0 => if L == 0 then (2e-11, 0, 0, 4) else (1e-13, 0, 1, 4)
  | 0, 1 => if L == 0 then (3e-11, 0, 0, 4) else (3e-11, 0, 1, 4)
  | 0, _ =>
    if L == 0 then (2e-5, 1, 0, 4) else if L == 1 then (1e-10, 1, 1, 4) else (1e-10, 0, 2, 6)
  | _, 0 => if L == 0 then (6e-11, 0, 0, 4) else (2e-11, 0, 1, 4)
  | _, 1 => if L == 0 then (2e-11, 0, 0, 4) else (4e-11, 0, 1, 4)
  | _, _ => (0, 2, 0, 4)

/-- The accuracy of the automatic step of `derivative` at `Float`: the table `autoExpect` (the
error, the status, the levels and the evaluations for `levels = 0 … 4`), and a printed summary.
`exp` at `1e3` overflows: the quotient is `NaN` and the run stops with `stepTooSmall` after the
first quotient and its two further evaluations (`evals = 4`). -/
def measureAutoStep : IO Unit := do
  for fi in [0, 1] do
    let (f, df) := calcFn fi
    for (xi, x) in [(0, 1e-3), (1, 1.0), (2, 1e3)] do
      let mut line := s!"FD auto fn={fi} x={x}:"
      for L in [0, 1, 2, 3, 4] do
        let r := Derivatives.derivative f x Stencil.central2 { levels := L }
        let ex := df x
        let rel := (r.value - ex).abs / ex.abs
        line := line ++ s!" L{L} rel={sci rel} est={sci r.error} {statusName r.status} {r.levels}/{r.evals};"
        let (bound, st, lv, ev) := autoExpect fi xi L
        let name := s!"auto step fn {fi} x {x} L {L}"
        if st != 2 then expect s!"{name} error" (rel ≤ bound) s!"rel {rel} > {bound}"
        else expect s!"{name} NaN" r.value.isNaN
        expect s!"{name} status" (statusCode r.status == st) s!"{statusName r.status}"
        expect s!"{name} levels" (r.levels == lv) s!"{r.levels}"
        expect s!"{name} evals" (r.evals == ev) s!"{r.evals}"
      IO.println line

/-- How often the error estimate increases before `converged`. For `levels = 1 … 4` the run with
`rtol = atol = 0` has the estimates `e₁ … e₄` (the loop sees `e₁ … e_J` and stops at the first `J`
within the default tolerances). Cases: `sin`, `exp` at `x = 1e-3, 1, 1e3`; `central2`,
`central4`, `forward1`; the automatic step and the steps `0.5, 0.1, 0.01`; the 12 cases of `exp`
at `1e3` overflow and are skipped. Measured: of the 60 cases 48 converge within 4 levels, in none
of them did the estimate increase before `converged`; all 12 that did not converge are `forward1`,
and 2 of them (the automatic step, where rounding `machinePrec / h` dominates) have an increase. -/
def measureIncreases : IO Unit := do
  let mut total := 0
  let mut conv := 0
  let mut incrBefore := 0
  let mut notConv := 0
  let mut notConvIncr := 0
  let mut notConvNonForward := 0
  let mut skipped := 0
  for fi in [0, 1] do
    let (f, _) := calcFn fi
    for x in [1e-3, 1.0, 1e3] do
      for si in [0, 1, 2] do
        for step in [none, some 0.5, some 0.1, some 0.01] do
          let runs := [1, 2, 3, 4].map fun L =>
            derivWith si f x { step := step, levels := L, rtol := 0, atol := 0 }
          if runs.any fun r => r.status == .stepTooSmall || !r.error.isFinite then
            skipped := skipped + 1
          else
            total := total + 1
            let es := runs.map (·.error)
            let vs := runs.map (·.value)
            -- the first level within the default tolerances (`rtol = 1e-8`, `atol = 1e-12`)
            let J? : Option ℕ := (List.range 4).find? fun j => es[j]! ≤ 1e-12 + 1e-8 * vs[j]!.abs
            let incr (n : ℕ) : Bool := (List.range n).any fun j => j ≥ 1 && es[j]! > es[j - 1]!
            match J? with
            | some J =>
              conv := conv + 1
              if incr (J + 1) then incrBefore := incrBefore + 1
            | none =>
              notConv := notConv + 1
              if si != 2 then notConvNonForward := notConvNonForward + 1
              if incr 4 then notConvIncr := notConvIncr + 1
  IO.println s!"FD incr: cases={total} skipped={skipped} converged={conv} incrBeforeConverged={incrBefore} notConverged={notConv} (non-forward1: {notConvNonForward}) incrNotConverged={notConvIncr}"
  expect "increase cases" (total == 60 && skipped == 12)
  expect "no increase before converged" (incrBefore == 0) s!"{incrBefore}"
  expect "converged cases" (44 ≤ conv && conv ≤ 52) s!"{conv}"
  expect "non-converged are forward1" (notConvNonForward == 0) s!"{notConvNonForward}"
  expect "increases when not converged" (1 ≤ notConvIncr && notConvIncr ≤ 4) s!"{notConvIncr}"

/-- `scipy.differentiate.jacobian` of the Rosenbrock function at `(-1.2, 1)` and its error
estimates. -/
def sciJacRosen : List Float := [-215.59999999999974, -88.00000000000003]
def sciJacRosenErr : List Float := [5.684341886080802e-14, 5.684341886080802e-14]
/-- `scipy.differentiate.jacobian` of `lotkaVolterraRhs` at `(10, 5)`, row-major `[j, i]`. -/
def sciJacLV : List Float :=
  [-3.500000000000017, -9.999999999999991, 4.999999999999985, 7.000000000000055]
def sciJacLVErr : List Float :=
  [1.0658141036401503e-14, 4.618527782440651e-14, 1.0658141036401503e-14, 4.618527782440651e-14]
/-- `scipy.differentiate.hessian` of the Rosenbrock function at `(-1.2, 1)`, row-major. -/
def sciHessRosen : List Float :=
  [1329.9999999999934, 479.99999999999864, 480.00000000000045, 199.9999999999995]
def sciHessRosenErr : List Float :=
  [6.139089236967266e-12, 5.684341886080802e-14, 2.2737367544323206e-13, 6.536993168992922e-13]
/-- `scipy.differentiate.hessian` of the two components of `lotkaVolterraRhs` at `(10, 5)`. -/
def sciHessLV0 : List Float :=
  [-4.999323950701015e-10, -1.000000000001422, -0.9999999999995852, -1.0795056481089703e-11]
def sciHessLV0Err : List Float :=
  [2.8271378136841123e-10, 3.0513369608797802e-12, 1.887379141862766e-13, 1.0362455005381991e-11]
def sciHessLV1 : List Float :=
  [-5.137692662055529e-12, 0.9999999999986129, 0.9999999999999477, -1.8982814614742324e-11]
def sciHessLV1Err : List Float :=
  [5.300829264068319e-12, 1.3176126856251358e-12, 1.952993322618113e-12, 2.1427442536353012e-11]
/-- `optimize.approx_fprime` (`epsilon = 1.4901161193847656e-8`): the Rosenbrock gradient and the
Jacobian of `lotkaVolterraRhs`. -/
def approxRosen : List Float := [-215.59999060630798, -87.99999856948853]
def approxLV : List Float := [-3.5, -10.0, 5.0, 7.0]

/-- The largest `|a - b|` of two lists. -/
def maxDiff (a b : List Float) : Float :=
  (a.zip b).foldl (fun m (x, y) => max m (x - y).abs) 0

/-- The Lotka–Volterra right-hand side at time `0`, component `c`. -/
def lvComp (c : Fin 2) (u : Float^[2]) : Float := (Examples.lotkaVolterraRhs 0 u)[c]

/-- `gradient`, `jacobian` and `hessian` against `optimize.approx_fprime`,
`scipy.differentiate.jacobian` / `hessian` and the analytic values; the accuracy of their automatic
step (printed, and the measured ranges are checked).

* `forward1` with `some 1.4901161193847656e-8` is the formula of `approx_fprime`
  (`(f (x + ε eᵢ) - f x) / ε`, the same operations): the entries agree to `1e-13`; measured `0`.
* `central2` with `h = 1e-5` against the analytic values and SciPy's: the bound is the truncation
  `h² M₃ / 6` (Rosenbrock: `M₃ = |∂³f/∂x₀³| ≤ 3000`; the Lotka–Volterra right-hand side is
  bilinear, `M₃ = 0`) plus the rounding `8 machinePrec max |f| / h`, and SciPy's error estimate
  where it is compared with SciPy. Measured: Rosenbrock `4.9e-8` (bound `5.4e-8`), Lotka–Volterra
  `6.2e-10`.
* `hessian` with `h = 1e-4`: truncation `h² M₄ / 12` (`M₄ = 2400`) plus rounding
  `8 machinePrec max |f| / h²`. Measured: Rosenbrock `6.2e-7` (bound `6.3e-6`).
* The automatic step against the analytic values, Rosenbrock gradient (measured / bound):
  `central2` `2.2e-8 / 1e-7`, `forward1` `1.1e-5 / 1e-4`, `central4` `4.2e-12 / 1e-10`;
  Lotka–Volterra Jacobian `4.8e-11`, `0`, `1.6e-12` (bound `1e-8`); Hessian of Rosenbrock
  `3.5e-6` (bound `1e-4`), of the Lotka–Volterra components `0` (bound `1e-5`). -/
def testSciPyGradient : IO Unit := do
  let xr : Float^[2] := ⊞[-1.2, 1.0]
  let xl : Float^[2] := ⊞[10.0, 5.0]
  let eps : Float := 1.4901161193847656e-08
  let machEps : Float := 2.220446049250313e-16
  let gr := entries1 (Derivatives.gradient rosenF xr Stencil.forward1 (some eps))
  let jl := entries2 (Derivatives.jacobian (Examples.lotkaVolterraRhs 0) xl Stencil.forward1
    (some eps))
  IO.println s!"FD approx_fprime: rosenbrock {sci (maxDiff gr approxRosen)}, lotkaVolterra {sci (maxDiff jl approxLV)}"
  expect "approx_fprime rosenbrock" (maxDiff gr approxRosen ≤ 1e-13) s!"{maxDiff gr approxRosen}"
  expect "approx_fprime lotkaVolterra" (maxDiff jl approxLV ≤ 1e-13) s!"{maxDiff jl approxLV}"
  -- central differences with the step `1e-5`
  let h : Float := 1e-5
  let g := entries1 (Derivatives.gradient rosenF xr Stencil.central2 (some h))
  let j := entries2 (Derivatives.jacobian (Examples.lotkaVolterraRhs 0) xl Stencil.central2 (some h))
  let tolR := h * h * 3000 / 6 + 8 * machEps * 25 / h
  let tolL := 8 * machEps * 40 / h
  IO.println s!"FD central2 h=1e-5: rosenbrock gradient |sci| {sci (maxDiff g sciJacRosen)} |exact| {sci (maxDiff g [-215.6, -88])} (bound {sci tolR}); lotkaVolterra |sci| {sci (maxDiff j sciJacLV)} |exact| {sci (maxDiff j [-3.5, -10, 5, 7])} (bound {sci tolL})"
  expect "central2 rosenbrock exact" (maxDiff g [-215.6, -88] ≤ tolR)
  expect "central2 rosenbrock sci" (maxDiff g sciJacRosen ≤ tolR + 1e-13)
  expect "central2 lotkaVolterra exact" (maxDiff j [-3.5, -10, 5, 7] ≤ tolL)
  expect "central2 lotkaVolterra sci" (maxDiff j sciJacLV ≤ tolL + 1e-13)
  -- the Hessian with the step `1e-4`
  let hh : Float := 1e-4
  let H := entries2 (Derivatives.hessian rosenF xr (some hh))
  let tolH := hh * hh * 2400 / 12 + 8 * machEps * 25 / (hh * hh)
  let tolHL := 8 * machEps * 40 / (hh * hh)
  let H0 := entries2 (Derivatives.hessian (lvComp 0) xl (some hh))
  let H1 := entries2 (Derivatives.hessian (lvComp 1) xl (some hh))
  IO.println s!"FD hessian h=1e-4: rosenbrock |sci| {sci (maxDiff H sciHessRosen)} |exact| {sci (maxDiff H [1330, 480, 480, 200])} (bound {sci tolH}); lotkaVolterra |exact| {sci (maxDiff H0 [0, -1, -1, 0])}, {sci (maxDiff H1 [0, 1, 1, 0])} (bound {sci tolHL})"
  expect "hessian rosenbrock exact" (maxDiff H [1330, 480, 480, 200] ≤ tolH)
  expect "hessian rosenbrock sci" (maxDiff H sciHessRosen ≤ tolH + 1e-9)
  expect "hessian lotkaVolterra 0 exact" (maxDiff H0 [0, -1, -1, 0] ≤ tolHL)
  expect "hessian lotkaVolterra 0 sci" (maxDiff H0 sciHessLV0 ≤ tolHL + 1e-8)
  expect "hessian lotkaVolterra 1 exact" (maxDiff H1 [0, 1, 1, 0] ≤ tolHL)
  expect "hessian lotkaVolterra 1 sci" (maxDiff H1 sciHessLV1 ≤ tolHL + 1e-8)
  -- SciPy against the analytic values (its own error estimates)
  expect "sci jacobian rosenbrock" (maxDiff sciJacRosen [-215.6, -88] ≤ 1e-12)
  expect "sci hessian rosenbrock" (maxDiff sciHessRosen [1330, 480, 480, 200] ≤ 1e-10)
  -- the automatic step
  let boundsG : List Float := [1e-7, 1e-4, 1e-10]
  let boundsJ : List Float := [1e-8, 1e-8, 1e-8]
  for si in [0, 1, 2] do
    let ga := entries1 (gradientWith si rosenF xr none)
    let ja := entries2 (jacobianWith si (Examples.lotkaVolterraRhs 0) xl none)
    IO.println s!"FD auto stencil {si}: rosenbrock gradient {sci (maxDiff ga [-215.6, -88])}; lotkaVolterra jacobian {sci (maxDiff ja [-3.5, -10, 5, 7])}"
    expect s!"auto gradient {si}" (maxDiff ga [-215.6, -88] ≤ boundsG[si]!)
    expect s!"auto jacobian {si}" (maxDiff ja [-3.5, -10, 5, 7] ≤ boundsJ[si]!)
  let Ha := entries2 (Derivatives.hessian rosenF xr none)
  let H0a := entries2 (Derivatives.hessian (lvComp 0) xl none)
  let H1a := entries2 (Derivatives.hessian (lvComp 1) xl none)
  IO.println s!"FD auto hessian: rosenbrock {sci (maxDiff Ha [1330, 480, 480, 200])}; lotkaVolterra {sci (maxDiff H0a [0, -1, -1, 0])}, {sci (maxDiff H1a [0, 1, 1, 0])}"
  expect "auto hessian rosenbrock" (maxDiff Ha [1330, 480, 480, 200] ≤ 1e-4)
  expect "auto hessian lotkaVolterra" (maxDiff H0a [0, -1, -1, 0] ≤ 1e-5 && maxDiff H1a [0, 1, 1, 0] ≤ 1e-5)

/-- `derivative` against `scipy.differentiate.derivative` (`order = 8` and `order = 2`) and the
exact derivatives, on `sin` and `exp` at `x = 0.1, 0.5, 1, 2`.

* Explicit step `0.5` (SciPy's initial step), `levels = 4`: the Richardson table converges in 10
  evaluations (SciPy: 11) with `error ≤ 3e-11`; the value is within `2 error + 1e-14` of the
  exact one and within `error + sciError + 1e-14` of SciPy's.
* The automatic step (`≈ 6e-6 max 1 |x|`): rounding dominates, and the estimate can be `0` (`sin`
  at `1`: both quotients agree to the last bit, the true error is `5e-12`), so the bound is the
  rounding bound `4 machinePrec max 1 |f| / h` plus the estimates, not the estimate.
* SciPy with `order = 2` hits `maxiter` (status `-2`): its own error estimate is `≈ 4e-7`, and its
  value is within that of the exact one; ours agrees with it to that estimate. -/
def testSciPyDerivative : IO Unit := do
  let machEps : Float := 2.220446049250313e-16
  let mut maxAuto : Float := 0
  let mut maxExplicit : Float := 0
  let mut maxEst : Float := 0
  for c in sciDerRef do
    let (f, df) := calcFn c.fn
    let ex := df c.x
    let name := s!"sci fn {c.fn} order {c.order} x {c.x}"
    -- SciPy against the exact value, with its estimate
    expect s!"{name} sci vs exact" ((c.df - ex).abs ≤ c.err) s!"{(c.df - ex).abs} > {c.err}"
    -- the automatic step
    let r := Derivatives.derivative f c.x
    let h0 := Impl.FinDiff.Derivatives.autoStep (Stencil.central2 : Stencil Float 2) c.x
    let noise := 4 * machEps * max 1 (f c.x).abs / h0
    maxAuto := max maxAuto (r.value - ex).abs
    expect s!"{name} auto vs exact" ((r.value - ex).abs ≤ r.error + noise)
    expect s!"{name} auto vs sci" ((r.value - c.df).abs ≤ r.error + c.err + noise)
    expect s!"{name} auto status" (r.status == .converged && r.evals == 4)
    -- the step `0.5`
    let r5 := Derivatives.derivative f c.x Stencil.central2 { step := some 0.5 }
    maxExplicit := max maxExplicit (r5.value - ex).abs
    expect s!"{name} h0.5 vs exact" ((r5.value - ex).abs ≤ 2 * r5.error + 1e-14)
    expect s!"{name} h0.5 vs sci" ((r5.value - c.df).abs ≤ r5.error + c.err + 1e-14)
    expect s!"{name} h0.5 converged" (r5.status == .converged && r5.levels == 4 && r5.evals == 10)
    maxEst := max maxEst r5.error
    expect s!"{name} h0.5 error" (r5.error ≤ 3e-11) s!"{r5.error}"
    expect s!"{name} sci status" ((c.order == 8 && c.status == 0 && c.nfev == 11) ||
      (c.order == 2 && c.status == -2))
  IO.println s!"FD sci derivative: max |auto - exact| {sci maxAuto}, max |h0.5 - exact| {sci maxExplicit}, max h0.5 estimate {sci maxEst}"
  expect "auto max error" (maxAuto ≤ 3e-10) s!"{maxAuto}"
  expect "h0.5 max error" (maxExplicit ≤ 1e-14) s!"{maxExplicit}"

/-- The SciPy references: `derivative`, `gradient` / `jacobian` / `hessian`, and the measured
accuracy of the automatic step and the increases of the error estimate (the Findings of Phase 3 of
`ai/notes/scilean_reborn_findiff_plan.md`). -/
def testSciPy : IO Unit := do
  testSciPyDerivative
  testSciPyGradient
  measureAutoStep
  measureIncreases

/-- The finite-difference examples of `Examples.lean`: the derivative of `sin`, the Jacobian, an
L-BFGS run on Rosenbrock with the FD gradient and Newton on the circle–line system with the FD
Jacobian. The FD gradient is compared with the analytic one through `rosenbrockMin`. -/
def testExamples : IO Unit := do
  let d := Examples.sinDerivative
  IO.println s!"sinDerivative: {d.value}, error {d.error}, status {repr d.status}"
  expectNear "sinDerivative value" d.value (Float.cos 1) 1e-8
  expect "sinDerivative status" (d.status != .stepTooSmall)
  let J := Examples.jacobianExample
  let e (i j : Fin 2) : Float := J[i, j]
  expectNear "jacobianExample [0,0]" (e 0 0) 2 1e-6
  expectNear "jacobianExample [0,1]" (e 0 1) 1 1e-6
  expectNear "jacobianExample [1,0]" (e 1 0) 1 1e-6
  expectNear "jacobianExample [1,1]" (e 1 1) (Float.cos 2) 1e-6
  let r := Examples.rosenbrockFD
  let m := Examples.rosenbrockMin
  IO.println s!"rosenbrockFD: status {repr r.status}, x ({r.x[0]}, {r.x[1]}), iterations \
    {r.iterations}, evals {r.evals}; rosenbrockMin: status {repr m.status}, iterations \
    {m.iterations}, evals {m.evals}"
  expect "rosenbrockFD status" (r.status == m.status)
  expectNear "rosenbrockFD x0" r.x[0] 1 1e-4
  expectNear "rosenbrockFD x1" r.x[1] 1 1e-4
  expect "rosenbrockFD iterations" (r.iterations ≤ 2 * m.iterations + 10)
  let c := Examples.circleLineFD
  let s2 := 1 / Float.sqrt 2
  expect "circleLineFD status" (c.status == .converged)
  expectNear "circleLineFD x" c.x[(0 : Fin 2)] s2 1e-10
  expectNear "circleLineFD y" c.x[(1 : Fin 2)] s2 1e-10

/-- The grid data of `testAxis`: values in `[-1, 1.5]` as `applyData`, mixing both indices. -/
def axisData (n m : ℕ) : Float^[n, m] :=
  Tensor.ofFn fun ij : Fin n × Fin m =>
    let i := ij.1.1
    let j := ij.2.1
    (((7 * i * i + 3 * j * j + 5 * i * j + 2 * i + j) % 11 : ℕ).toFloat) / 4 - 1

/-- Bitwise equality of two grids. -/
def sameBits {n m : ℕ} (a b : Float^[n, m]) : Bool :=
  (List.finRange n).all fun i => (List.finRange m).all fun j =>
    (a[i, j]).toBits == (b[i, j]).toBits

/-- `applyAxis s 0` against `apply` on every column and `applyAxis s 1` against `apply` on every
row, bit for bit; `applyAxisInPlace` into a nonzero buffer against `applyAxis`, bit for bit. -/
def checkAxis {k : ℕ} (name : String) (s : Stencil Float k) (n m : ℕ) : IO Unit := do
  let u := axisData n m
  let h : Float := 0.3
  for (bc, bi) in applyBcs.zipIdx do
    let a0 := s.applyAxis 0 bc h u
    let a1 := s.applyAxis 1 bc h u
    for j in List.finRange m do
      let col := s.apply bc h (Tensor.ofFn fun i : Fin n => u[i, j])
      expect s!"applyAxis 0 {name} bc {bi} {n}x{m} column {j.1}"
        ((List.finRange n).all fun i => (a0[i, j]).toBits == (col.get i).toBits)
    for i in List.finRange n do
      let row := s.apply bc h (Tensor.ofFn fun j : Fin m => u[i, j])
      expect s!"applyAxis 1 {name} bc {bi} {n}x{m} row {i.1}"
        ((List.finRange m).all fun j => (a1[i, j]).toBits == (row.get j).toBits)
    let buf : Float^[n, m] := Tensor.ofFn fun _ => 7
    expect s!"applyAxisInPlace 0 {name} bc {bi} {n}x{m}"
      (sameBits (s.applyAxisInPlace 0 bc h u buf) a0)
    expect s!"applyAxisInPlace 1 {name} bc {bi} {n}x{m}"
      (sameBits (s.applyAxisInPlace 1 bc h u buf) a1)

/-- `laplacian2D` against the sum of the two axis operators of `secondCentral2` with `hx ≠ hy`,
bit for bit, and `laplacian2DInPlace` into a nonzero buffer against `laplacian2D`. -/
def checkLaplacian2D (n m : ℕ) : IO Unit := do
  let u := axisData n m
  let hx : Float := 0.3
  let hy : Float := 0.7
  let s2 : Stencil Float 3 := Stencil.secondCentral2
  for (bc, bi) in applyBcs.zipIdx do
    let l := laplacian2D bc hx hy u
    expect s!"laplacian2D = axis sum bc {bi} {n}x{m}"
      (sameBits l (s2.applyAxis 0 bc hx u + s2.applyAxis 1 bc hy u))
    let buf : Float^[n, m] := Tensor.ofFn fun _ => 7
    expect s!"laplacian2DInPlace bc {bi} {n}x{m}" (sameBits (laplacian2DInPlace bc hx hy u buf) l)

/-- The axis operators of `Operators.lean` on `5 × 7`, `7 × 5` and the degenerate grids `1 × 6`,
`6 × 1`, `1 × 1`, with every boundary of `applyBcs` and `h = 0.3`: every line along the axis is
bitwise `Stencil.apply`, `laplacian2D` is bitwise the sum of the two axis operators, and the
in-place variants into a nonzero buffer are bitwise the pure ones. -/
def testAxis : IO Unit := do
  let c2 : Stencil Float 2 := Stencil.central2
  let s2 : Stencil Float 3 := Stencil.secondCentral2
  let c4 : Stencil Float 4 := Stencil.central4
  for (n, m) in [(5, 7), (7, 5), (1, 6), (6, 1), (1, 1)] do
    checkAxis "central2" c2 n m
    checkAxis "secondCentral2" s2 n m
    checkAxis "central4" c4 n m
    checkLaplacian2D n m

/-- The values of the `toMatrix` block of `reference/plan_values.py` (15 significant digits),
`matRef[stencil][bc][i][j]`: the matrices of `central2`, `secondCentral2` and `central4` with the
homogeneous part of the boundaries `periodic`, `dirichlet 0 0`, `neumann 0 0` and `oneSided` at
`n = 7`, `h = 0.5`. The interior rows are `scipy.sparse.diags` (asserted in the script), the
boundary rows are `stencil_apply_model` on the unit vectors. -/
def matRef : List (List (List (List Float))) :=
  [
   -- central2
   [
    -- periodic
    [[0, 1, 0, 0, 0, 0, -1],
     [-1, 0, 1, 0, 0, 0, 0],
     [0, -1, 0, 1, 0, 0, 0],
     [0, 0, -1, 0, 1, 0, 0],
     [0, 0, 0, -1, 0, 1, 0],
     [0, 0, 0, 0, -1, 0, 1],
     [1, 0, 0, 0, 0, -1, 0]],
    -- dirichlet 0 0
    [[0, 1, 0, 0, 0, 0, 0],
     [-1, 0, 1, 0, 0, 0, 0],
     [0, -1, 0, 1, 0, 0, 0],
     [0, 0, -1, 0, 1, 0, 0],
     [0, 0, 0, -1, 0, 1, 0],
     [0, 0, 0, 0, -1, 0, 1],
     [0, 0, 0, 0, 0, -1, 0]],
    -- neumann 0 0
    [[0, 0, 0, 0, 0, 0, 0],
     [-1, 0, 1, 0, 0, 0, 0],
     [0, -1, 0, 1, 0, 0, 0],
     [0, 0, -1, 0, 1, 0, 0],
     [0, 0, 0, -1, 0, 1, 0],
     [0, 0, 0, 0, -1, 0, 1],
     [0, 0, 0, 0, 0, 0, 0]],
    -- oneSided
    [[-3, 4, -1, 0, 0, 0, 0],
     [-1, 0, 1, 0, 0, 0, 0],
     [0, -1, 0, 1, 0, 0, 0],
     [0, 0, -1, 0, 1, 0, 0],
     [0, 0, 0, -1, 0, 1, 0],
     [0, 0, 0, 0, -1, 0, 1],
     [0, 0, 0, 0, 1, -4, 3]]
   ],
   -- secondCentral2
   [
    -- periodic
    [[-8, 4, 0, 0, 0, 0, 4],
     [4, -8, 4, 0, 0, 0, 0],
     [0, 4, -8, 4, 0, 0, 0],
     [0, 0, 4, -8, 4, 0, 0],
     [0, 0, 0, 4, -8, 4, 0],
     [0, 0, 0, 0, 4, -8, 4],
     [4, 0, 0, 0, 0, 4, -8]],
    -- dirichlet 0 0
    [[-8, 4, 0, 0, 0, 0, 0],
     [4, -8, 4, 0, 0, 0, 0],
     [0, 4, -8, 4, 0, 0, 0],
     [0, 0, 4, -8, 4, 0, 0],
     [0, 0, 0, 4, -8, 4, 0],
     [0, 0, 0, 0, 4, -8, 4],
     [0, 0, 0, 0, 0, 4, -8]],
    -- neumann 0 0
    [[-8, 8, 0, 0, 0, 0, 0],
     [4, -8, 4, 0, 0, 0, 0],
     [0, 4, -8, 4, 0, 0, 0],
     [0, 0, 4, -8, 4, 0, 0],
     [0, 0, 0, 4, -8, 4, 0],
     [0, 0, 0, 0, 4, -8, 4],
     [0, 0, 0, 0, 0, 8, -8]],
    -- oneSided
    [[8, -20, 16, -4, 0, 0, 0],
     [4, -8, 4, 0, 0, 0, 0],
     [0, 4, -8, 4, 0, 0, 0],
     [0, 0, 4, -8, 4, 0, 0],
     [0, 0, 0, 4, -8, 4, 0],
     [0, 0, 0, 0, 4, -8, 4],
     [0, 0, 0, -4, 16, -20, 8]]
   ],
   -- central4
   [
    -- periodic
    [[0, 1.33333333333333, -0.166666666666667, 0, 0, 0.166666666666667, -1.33333333333333],
     [-1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0, 0, 0.166666666666667],
     [0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0, 0],
     [0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0],
     [0, 0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667],
     [-0.166666666666667, 0, 0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333],
     [1.33333333333333, -0.166666666666667, 0, 0, 0.166666666666667, -1.33333333333333, 0]],
    -- dirichlet 0 0
    [[-0.166666666666667, 1.33333333333333, -0.166666666666667, 0, 0, 0, 0],
     [-1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0, 0, 0],
     [0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0, 0],
     [0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0],
     [0, 0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667],
     [0, 0, 0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333],
     [0, 0, 0, 0, 0.166666666666667, -1.33333333333333, 0.166666666666667]],
    -- neumann 0 0
    [[0, 0, 0, 0, 0, 0, 0],
     [-1.33333333333333, 0.166666666666667, 1.33333333333333, -0.166666666666667, 0, 0, 0],
     [0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0, 0],
     [0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0],
     [0, 0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667],
     [0, 0, 0, 0.166666666666667, -1.33333333333333, -0.166666666666667, 1.33333333333333],
     [0, 0, 0, 0, 0, 0, 0]],
    -- oneSided
    [[-4.16666666666666, 7.99999999999998, -5.99999999999998, 2.66666666666665, -0.499999999999997, 0, 0],
     [-0.5, -1.66666666666667, 3, -1, 0.166666666666667, 0, 0],
     [0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0, 0],
     [0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667, 0],
     [0, 0, 0.166666666666667, -1.33333333333333, 0, 1.33333333333333, -0.166666666666667],
     [0, 0, -0.166666666666667, 1, -3, 1.66666666666667, 0.5],
     [0, 0, 0.499999999999999, -2.66666666666666, 5.99999999999999, -7.99999999999999, 4.16666666666666]]
   ]
  ]

/-- `scipy.linalg.solve_banded((1, 1), …)` for the Poisson system of `testOperators`: `n = 99`,
`h = 0.01`, `f = sin (x + 1)` at `xᵢ = (i + 1) h`, `left = 1`, `right = 2`. -/
def poissonRef : List Float :=
  [1.01468263441176, 1.02928058563907, 1.04379332606417, 1.05822033659036, 1.07256110669383, 1.08681513447473, 1.1009819267074, 1.11506099888964, 1.1290518752912, 1.14295408900131, 1.15676718197541, 1.17049070508094, 1.18412421814226, 1.19766728998464, 1.21111949847741, 1.22448043057615, 1.23774968236402, 1.25092685909211, 1.26401157521896, 1.27700345444908, 1.28990212977061, 1.30270724349199, 1.31541844727773, 1.32803540218328, 1.34055777868888, 1.35298525673255, 1.36531752574206, 1.37755428466601, 1.38969524200393, 1.40174011583543, 1.41368863384839, 1.42554053336619, 1.43729556137397, 1.44895347454397, 1.46051403925979, 1.47197703163983, 1.48334223755963, 1.49460945267329, 1.50577848243391, 1.51684914211305, 1.52782125681919, 1.53869466151523, 1.54946920103499, 1.56014473009871, 1.57072111332761, 1.58119822525741, 1.59157595035087, 1.60185418300934, 1.61203282758337, 1.62211179838219, 1.63209101968235, 1.64197042573526, 1.65174996077378, 1.66142957901776, 1.67100924467869, 1.68048893196319, 1.68986862507568, 1.69914831821987, 1.70832801559941, 1.71740773141744, 1.72638748987516, 1.73526732516944, 1.74404728148938, 1.75272741301187, 1.76130778389624, 1.76978846827775, 1.77816955026028, 1.78645112390783, 1.79463329323515, 1.80271617219737, 1.81069988467854, 1.8185845644793, 1.82637035530345, 1.83405741074364, 1.84164589426594, 1.84913597919355, 1.85652784868946, 1.86382169573808, 1.87101772312602, 1.87811614342176, 1.88511717895442, 1.89202106179149, 1.89882803371567, 1.90553834620068, 1.91215226038606, 1.91867004705115, 1.92509198658793, 1.93141836897303, 1.9376494937387, 1.94378566994288, 1.94982721613829, 1.95577446034058, 1.96162773999549, 1.96738740194518, 1.97305380239346, 1.97862730687024, 1.98410829019494, 1.98949713643902, 1.99479423888758]

/-- `toMatrix s bc 0.5 7` against `matRef[si][bi]`, relative error `≤ 1e-12`. -/
def checkMatrix {k : ℕ} (name : String) (s : Stencil Float k) (si : ℕ) : IO Unit := do
  for (bc, bi) in applyBcs.zipIdx do
    let M := s.toMatrix bc 0.5 7
    for i in List.finRange 7 do
      for j in List.finRange 7 do
        let row := (matRef[si]!)[bi]!
        let want := (row[i.1]!)[j.1]!
        expect s!"toMatrix {name} bc {bi} ({i.1}, {j.1})"
          ((M[i, j] - want).abs ≤ 1e-12 * (1 + want.abs)) s!"got {M[i, j]}, want {want}"

/-- The band data of the three-point stencil `s` against the entries of `toMatrix`, for `n = 1, 2,
3, 4, 7`: bit for bit for `dirichlet`, `neumann` and `oneSided` (`lower[0]` and `upper[n - 1]` are
`0`); for `periodic` the cyclic matrix of the three bands (the wrap-around entries added where
they meet, `n < 3`) within `1e-12`. -/
def checkBands (name : String) (s : Stencil Float 3) : IO Unit := do
  let h : Float := 0.5
  for (bc, bi) in applyBcs.zipIdx do
    for n in [1, 2, 3, 4, 7] do
      let M := s.toMatrix bc h n
      let (lo, di, up) := s.tridiagonal bc h n
      if bi == 0 then
        for i in List.finRange n do
          for j in List.finRange n do
            let c : Float :=
              (if j.1 == (i.1 + n - 1) % n then lo.get i else 0) +
              (if j.1 == i.1 then di.get i else 0) +
              (if j.1 == (i.1 + 1) % n then up.get i else 0)
            expect s!"tridiagonal {name} periodic n = {n} ({i.1}, {j.1})"
              ((M[i, j] - c).abs ≤ 1e-12 * (1 + c.abs)) s!"got {c}, want {M[i, j]}"
      else
        for i in List.finRange n do
          expect s!"tridiagonal {name} bc {bi} n = {n} diag {i.1}"
            ((di.get i).toBits == (M[i, i]).toBits)
          if h1 : 0 < i.1 then
            expect s!"tridiagonal {name} bc {bi} n = {n} lower {i.1}"
              ((lo.get i).toBits == (M[i, (⟨i.1 - 1, by omega⟩ : Fin n)]).toBits)
          else expect s!"tridiagonal {name} bc {bi} n = {n} lower 0" (lo.get i == 0)
          if h2 : i.1 + 1 < n then
            expect s!"tridiagonal {name} bc {bi} n = {n} upper {i.1}"
              ((up.get i).toBits == (M[i, (⟨i.1 + 1, h2⟩ : Fin n)]).toBits)
          else expect s!"tridiagonal {name} bc {bi} n = {n} upper {n - 1}" (up.get i == 0)

/-- `apply s bc h u` against `toMatrix s bc h n *ᵥ u + apply s bc h 0` for the four boundaries of
`applyBcs` with the nonzero boundary values, `n = 5 … 8`, within `1e-10` (relative). -/
def checkAffine {k : ℕ} (name : String) (s : Stencil Float k) : IO Unit := do
  let h : Float := 0.3
  for (bc, bi) in applyBcs.zipIdx do
    for n in [5, 6, 7, 8] do
      let u := applyData n
      let y := s.apply bc h u
      let b := s.apply bc h (0 : Float^[n])
      let M := s.toMatrix bc h n
      for i in List.finRange n do
        let mv := (List.finRange n).foldl (fun acc j => acc + M[i, j] * u.get j) 0
        let want := mv + b.get i
        expect s!"affine {name} bc {bi} n = {n} i = {i.1}"
          ((y.get i - want).abs ≤ 1e-10 * (1 + want.abs)) s!"got {y.get i}, want {want}"

/-- The grid operators of `Operators.lean` that are not axis operators: `toMatrix` against the
`scipy.sparse.diags` / unit-vector model (`matRef`), `tridiagonal` against the band of `toMatrix`
(three-point stencils with ordered, permuted and repeated offsets), the affine decomposition of
`apply`, and `poisson1D` against `scipy.linalg.solve_banded` (`poissonRef`), against the exact
`x (1 - x) / 2` (second differences are exact on quadratics) and for the `some` result. -/
def testOperators : IO Unit := do
  checkMatrix "central2" (Stencil.central2 : Stencil Float 2) 0
  checkMatrix "secondCentral2" (Stencil.secondCentral2 : Stencil Float 3) 1
  checkMatrix "central4" (Stencil.central4 : Stencil Float 4) 2
  checkBands "secondCentral2" Stencil.secondCentral2
  checkBands "central diff" (Stencil.uniform #v[-1, 0, 1] 1 : Stencil Float 3)
  checkBands "permuted" (Stencil.uniform #v[1, 0, -1] 1 : Stencil Float 3)
  checkBands "repeated"
    { offsets := #v[-1, 0, 0], weights := ⊞[1.0, 2.0, 3.0], derivative := 1, order := 1 }
  checkAffine "central2" (Stencil.central2 : Stencil Float 2)
  checkAffine "secondCentral2" (Stencil.secondCentral2 : Stencil Float 3)
  checkAffine "central4" (Stencil.central4 : Stencil Float 4)
  -- `poisson1D` against `solve_banded`
  let f : Float^[99] := Tensor.ofFn fun i : Fin 99 => Float.sin ((i.1 + 1).toFloat * 0.01 + 1)
  match poisson1D 0.01 f 1 2 with
  | none => expect "poisson1D solve_banded returns some" false
  | some u =>
    let e := (List.finRange 99).foldl
      (fun e i => max e (u.get i - poissonRef[i.1]!).abs) 0
    IO.println s!"poisson1D n = 99 against solve_banded: max difference {e}"
    expect "poisson1D against solve_banded" (e ≤ 1e-10) s!"max difference {e}"
  -- the exact solution of `-u'' = 1`, `u(0) = u(1) = 0`
  match poisson1D 0.01 (Tensor.ofFn fun _ : Fin 99 => (1 : Float)) with
  | none => expect "poisson1D exact returns some" false
  | some u =>
    let e := (List.finRange 99).foldl (fun e i =>
      let x := (i.1 + 1).toFloat * 0.01
      max e (u.get i - x * (1 - x) / 2).abs) 0
    IO.println s!"poisson1D n = 99 against x (1 - x) / 2: max difference {e}"
    expect "poisson1D exact quadratic" (e ≤ 1e-11) s!"max difference {e}"
  expect "Examples.poisson is some" Examples.poisson.isSome
  -- `some` in every case: sizes `0 … 4`, `10`, `99`, spacings, boundary values
  for h in [1.0, 0.01, 100] do
    for (l, r) in [(0, 0), (1, 2), (-3, 0.5)] do
      expect s!"poisson1D n = 0 some h = {h}" (poisson1D h (0 : Float^[0]) l r).isSome
      expect s!"poisson1D n = 1 some h = {h}" (poisson1D h (1 : Float^[1]) l r).isSome
      expect s!"poisson1D n = 2 some h = {h}" (poisson1D h (1 : Float^[2]) l r).isSome
      expect s!"poisson1D n = 3 some h = {h}" (poisson1D h (1 : Float^[3]) l r).isSome
      expect s!"poisson1D n = 4 some h = {h}" (poisson1D h (1 : Float^[4]) l r).isSome
      expect s!"poisson1D n = 10 some h = {h}" (poisson1D h (1 : Float^[10]) l r).isSome
      expect s!"poisson1D n = 99 some h = {h}" (poisson1D h (1 : Float^[99]) l r).isSome

/-- The max errors `max |u_h − u|` of `scipy.linalg.solve_banded` for `−u'' = π² sin (π x)` (`u = sin π x`,
`left = right = 0`), `n = 2ᵏ − 1`, `k = 4 … 10`, `h = 1 / (n + 1)` (SciPy 1.16.2, NumPy 2.3.3). -/
def poissonSinRef : List Float :=
  [0.003218964440079519, 0.0008035776793697824, 0.00020082180969560604, 5.020091591312337e-05,
   1.254994550148325e-05, 3.1374687126106693e-06, 7.843656864015003e-07]

/-- The same for `−u'' = −eˣ` (`u = eˣ`, `left = 1`, `right = e`). -/
def poissonExpRef : List Float :=
  [6.882733511859307e-05, 1.7233852460440957e-05, 4.309849688910461e-06, 1.0775847747446221e-06,
   2.693995238001179e-07, 6.735067170637876e-08, 1.6837348404408203e-08]

/-- The max error of `poisson1D` with `n` nodes, `h = 1 / (n + 1)`, the right-hand side `f x` at
`xᵢ = (i + 1) h` and the exact solution `u`; `none` if the solver fails. -/
def poisson1DError (n : ℕ) (f u : Float → Float) (left right : Float) : Option Float :=
  let h : Float := 1 / (n + 1).toFloat
  (poisson1D h (Tensor.ofFn fun i : Fin n => f ((i.1 + 1).toFloat * h)) left right).map fun v =>
    (List.finRange n).foldl (fun e i => max e (v.get i - u ((i.1 + 1).toFloat * h)).abs) 0

/-- The observed orders `log (eᵢ / eᵢ₊₁) / log (hᵢ / hᵢ₊₁)` for the sizes `ns` (`h = 1 / (n + 1)`). -/
def orderOfSizes (ns : List ℕ) (errs : List Float) : List Float :=
  ((ns.zip errs).zip (ns.zip errs).tail).map fun ((n₁, e₁), (n₂, e₂)) =>
    Float.log (e₁ / e₂) / Float.log ((n₂ + 1).toFloat / (n₁ + 1).toFloat)

/-- The iteration counts of `scipy.sparse.linalg.cg` (`rtol = 1e-10`) on `kron (I, T) + kron (T, I)`
with `b = 1` for `n = 16, 32, 64, 128`. -/
def cgOnesRef : List ℕ := [31, 66, 132, 266]

/-- `cgInPlace` on the matrix-free negative 2D Dirichlet Laplacian of `n × n` nodes with `b = 1`,
`x₀ = 0`, `rtol = 1e-10`: the operator of `Examples.poisson2D`. -/
def cgOnes (n : ℕ) : LinearAlgebra.Result Float (Float^[n, n]) :=
  let h : Float := 1 / (n + 1).toFloat
  LinearAlgebra.cgInPlace (K := Float)
    (fun u dst => (-1 : Float) • laplacian2DInPlace (.dirichlet 0 0) h h u dst)
    (Tensor.ofFn fun _ : Fin n × Fin n => (1 : Float)) 0
    { LinearAlgebra.KrylovConfig.ofDim (n * n) with rtol := 1e-10 }

/-- The Poisson problems of `Operators.lean` and `Examples.lean`.

* `poisson1D` against the max errors of `solve_banded` (`poissonSinRef`, `poissonExpRef`, to
  `1e-10 + 1e-6 e`), with the observed orders in `[1.9, 2.1]`, for `u = sin π x` and `u = eˣ` with
  the ghost values `left = 1`, `right = e`.
* `Examples.poisson2D n` (`−Δu = 2 π² sin π x sin π y` by `cgInPlace`), `n = 16, 32, 64, 128`: the
  status is `converged`, the iteration count is that of SciPy (`1`: the right-hand side is an
  eigenvector of the discrete Laplacian), the recomputed residual is within `10×` the
  tolerance `1e-10 ‖b‖`, and the max error against `sin π x sin π y` has the observed orders in
  `[1.9, 2.1]`.
* The `cg` iteration counts with `b = 1` on the same operator against SciPy (`cgOnesRef`): equal.
* The eigenvalues of `−toMatrix secondCentral2 (.dirichlet 0 0) h 10`, `h = 1 / 11`, by `schur` and
  `Schur.eigenvalues` (`tol = 1e-14`, the default `tol = 0` does not deflate at `Float`), sorted, against `(4 / h²) sin² (k π / (2 (n + 1)))`, relative `1e-10`.

Findings (measured; SciPy 1.16.2, NumPy 2.3.3):

* `poisson1D`, `u = sin π x`, errors for `n = 15, 31, …, 1023`: `3.22e-3, 8.04e-4, 2.01e-4, 5.02e-5,
  1.25e-5, 3.14e-6, 7.84e-7`, orders `2.002, 2.001, 2.000, 2.000, 2.000, 2.000`; `u = eˣ`: errors
  `6.88e-5, 1.72e-5, 4.31e-6, 1.08e-6, 2.69e-7, 6.74e-8, 1.68e-8`, orders `1.998, 2.000, 2.000,
  2.000, 2.000, 2.000`.
* `poisson2D`, `n = 16, 32, 64, 128`: max errors `2.83e-3, 7.54e-4, 1.95e-4, 4.94e-5` (SciPy), orders
  (against `log h`) `1.992, 1.998, 1.999`; SciPy takes `1` iteration for every `n`.
* `cg` with `b = 1`: SciPy needs `31, 66, 132, 266` iterations for `n = 16, 32, 64, 128`, about
  `2 n`. -/
def testPoisson : IO Unit := do
  let ks := [4, 5, 6, 7, 8, 9, 10]
  let ns := ks.map fun k => 2 ^ k - 1
  let pi : Float := 3.141592653589793
  for (name, f, u, left, right, ref) in
      [("sin", fun x => pi * pi * Float.sin (pi * x), fun x => Float.sin (pi * x), 0, 0, poissonSinRef),
       ("exp", fun x => -Float.exp x, Float.exp, 1, Float.exp 1, poissonExpRef)] do
    let errs := ← ns.mapM fun n => do
      match poisson1DError n f u left right with
      | none => throw <| IO.userError s!"test failed: poisson1D {name} n = {n} returns none"
      | some e => pure e
    for ((e, r), n) in (errs.zip ref).zip ns do
      expect s!"poisson1D {name} n = {n} against solve_banded" ((e - r).abs ≤ 1e-10 + 1e-6 * r)
        s!"got {e}, want {r}"
    let ords := orderOfSizes ns errs
    IO.println s!"poisson1D {name}: errors {errs}, orders {ords}"
    expect s!"poisson1D {name} order" (inBand ords 1.9 2.1) s!"{ords}"
  -- the 2D problem by `cgInPlace`
  let n2 := [16, 32, 64, 128]
  let mut errs2 : List Float := []
  for n in n2 do
    let r := Examples.poisson2D n
    let h : Float := 1 / (n + 1).toFloat
    let xs (i : Fin n) : Float := (i.1 + 1).toFloat * h
    let bnorm := Float.sqrt <| (List.finRange n).foldl (fun a i => (List.finRange n).foldl (fun a j =>
      let f := 2 * pi * pi * Float.sin (pi * xs i) * Float.sin (pi * xs j)
      a + f * f) a) 0
    let e := (List.finRange n).foldl (fun e i => (List.finRange n).foldl (fun e j =>
      max e (r.x[i, j] - Float.sin (pi * xs i) * Float.sin (pi * xs j)).abs) e) 0
    IO.println s!"poisson2D n = {n}: status {repr r.status}, iterations {r.iterations}, matvecs \
      {r.matvecs}, residual {r.residualNorm} (‖b‖ {bnorm}), max error {e}"
    expect s!"poisson2D n = {n} converged" (r.status == .converged)
    expect s!"poisson2D n = {n} iterations" (r.iterations == 1) s!"{r.iterations}"
    expect s!"poisson2D n = {n} residual" (r.residualNorm ≤ 10 * 1e-10 * bnorm)
      s!"{r.residualNorm} vs {1e-10 * bnorm}"
    errs2 := errs2 ++ [e]
  let ords2 := orderOfSizes n2 errs2
  IO.println s!"poisson2D: errors {errs2}, orders {ords2}"
  expect "poisson2D order" (inBand ords2 1.9 2.1) s!"{ords2}"
  -- the iteration counts with `b = 1`
  for (n, want) in n2.zip cgOnesRef do
    let r := cgOnes n
    IO.println s!"cg b = 1, n = {n}: status {repr r.status}, iterations {r.iterations} (SciPy {want})"
    expect s!"cg b = 1 n = {n} converged" (r.status == .converged)
    expect s!"cg b = 1 n = {n} iterations" (r.iterations == want) s!"{r.iterations} vs SciPy {want}"
  -- the eigenvalues of the negative Dirichlet Laplacian
  let n := 10
  let h : Float := 1 / 11
  let M : Float^[n, n] := -(Stencil.secondCentral2 : Stencil Float 3).toMatrix (.dirichlet 0 0) h n
  let S := LinearAlgebra.schur M { tol := 1e-14 }
  IO.println s!"schur of the Laplacian (n = 10, tol = 1e-14): status {repr S.status}, iterations \
    {S.iterations}"
  expect "schur of the Laplacian converged" (S.status == .converged)
  let (re, im) := S.eigenvalues
  let got := (List.finRange n).map (fun i => re.get i) |>.toArray.qsort (· < ·) |>.toList
  for (g, k) in got.zip (List.range n) do
    let s := Float.sin ((k + 1).toFloat * pi / (2 * 11))
    let want := 4 / (h * h) * s * s
    expect s!"Laplacian eigenvalue {k + 1}" ((g - want).abs ≤ 1e-10 * want) s!"got {g}, want {want}"
  expect "Laplacian eigenvalues real" ((List.finRange n).all fun i => (im.get i).abs ≤ 1e-12)

/-- The methods of `reconstructRef`, in its order: every method with the default and a
non-default `ε` and `p`. -/
def reconstructConfigs : List (Reconstruction Float) :=
  [.eno2, .eno3, .weno3 1e-6 2, .weno3 1e-2 1, .weno5 1e-6 2, .weno5 1e-2 3, .weno5 1e-12 1,
   .wenoZ5 1e-40 1, .wenoZ5 1e-6 2]

/-- The sizes of `reconstructRef`. -/
def reconstructSizes : List ℕ := [1, 2, 3, 7]

/-- The values of `reconstruct_model` of `reference/plan_values.py` (shortest round-trip
representation), `reconstructRef[method][bc][size]` the entries of `u⁻` and then of `u⁺`
(`2 n` values) for `reconstructConfigs`, `applyBcs`, `reconstructSizes` and the data `applyData n`
(`uᵢ = ((7 i² + 3 i) mod 11) / 4 - 1`). -/
def reconstructRef : List (List (List (List Float))) :=
  [
   -- eno2 ε 0 p 0
   [
    [
     [-1.0, -1.0],
     [-2.25, 2.75, 2.75, -2.25],
     [-1.125, 0.375, -0.875, 2.625, -0.625, -0.875],
     [-1.75, 0.375, -0.125, 0.125, -0.25, -0.25, 0.875, 2.625, -1.375, 0.875, -0.25, -0.25, 0.125,
      -0.25]
    ],
    [
     [-0.625, -0.625],
     [-1.75, 0.625, 2.375, 0.625],
     [-1.75, 0.375, -0.5, 2.625, -1.0, -0.5],
     [-1.75, 0.375, -0.125, 0.125, -0.25, -0.25, 0.875, 2.625, -1.375, 0.875, -0.25, -0.25, 0.875,
      0.125]
    ],
    [
     [-0.19999999999999996, -2.1000000000000005],
     [-1.45, 2.75, 0.25, -2.1000000000000005],
     [-1.45, 0.375, -0.7250000000000001, 2.625, -0.7749999999999999, -0.7250000000000001],
     [-1.45, 0.375, -0.125, 0.125, -0.25, -0.25, 0.875, 2.625, -1.375, 0.875, -0.25, -0.25, 0.125,
      -1.35]
    ],
    [
     [-1.0, -1.0],
     [-1.0, 1.5, 1.5, 1.5],
     [-1.0, 0.375, -0.75, 2.625, -0.75, -0.75],
     [-1.0, 0.375, -0.125, 0.125, -0.25, -0.25, 0.5, 2.625, -1.375, 0.875, -0.25, -0.25, 0.5, 0.5]
    ]
   ],
   -- eno3 ε 0 p 0
   [
    [
     [-1.0, -1.0],
     [-3.9166666666666665, 4.416666666666667, 4.416666666666667, -3.9166666666666665],
     [-0.4583333333333333, 0.041666666666666664, -1.2083333333333333, 3.2916666666666665,
      0.041666666666666664, -1.2083333333333333],
     [-2.5, -0.20833333333333334, 0.20833333333333334, 0.0, -0.375, 0.0, 1.125, 3.7916666666666665,
      -2.0416666666666665, 1.125, 0.0, -0.375, 0.0, 0.125]
    ],
    [
     [-0.625, -0.625],
     [-1.75, 0.625, 2.375, 0.625],
     [-1.75, -0.08333333333333333, -0.5, 3.5416666666666665, -1.0, -0.5],
     [-1.75, -0.20833333333333334, 0.20833333333333334, 0.0, -0.375, 0.0, 1.125, 3.7916666666666665,
      -2.0416666666666665, 1.125, 0.0, -0.375, 0.875, 0.125]
    ],
    [
     [-0.20000000000000018, -2.1],
     [-2.283333333333333, 3.8833333333333333, -0.31666666666666665, -2.1],
     [-0.3166666666666667, -0.008333333333333304, -1.1083333333333334, 3.391666666666667,
      -0.008333333333333304, -1.1083333333333334],
     [-0.3166666666666667, -0.20833333333333334, 0.20833333333333334, 0.0, -0.375, 0.0, 1.125,
      3.7916666666666665, -2.0416666666666665, 1.125, 0.0, -0.375, 0.0, -1.1000000000000003]
    ],
    [
     [-1.0, -1.0],
     [-1.0, 1.5, 1.5, 1.5],
     [-1.0, 0.0, -0.75, 3.375, -0.75, -0.75],
     [-1.0, -0.20833333333333334, 0.20833333333333334, 0.0, -0.375, 0.0, 0.5, 3.7916666666666665,
      -2.0416666666666665, 1.125, 0.0, -0.375, 0.5, 0.5]
    ]
   ],
   -- weno3 ε 1e-06 p 2
   [
    [
     [-1.0, -1.0],
     [-0.5833333333333334, 1.0833333333333333, 1.0833333333333333, -0.5833333333333334],
     [-1.1247250462804184, 0.9616637506388959, -0.8750762044961345, 1.2771602364972061,
      -0.6246952516850374, -0.8750687487404711],
     [-1.338309852123719, 0.9616637506388959, -0.20456288091191588, 0.18585662892779406,
      -0.25000000000059264, -0.24999999999762965, 0.7499997037037256, 1.2771602364972061,
      -1.0949460215062856, 0.6691546470684265, -0.24999999999762965, -0.25000000000059264,
      0.15909099724519152, -0.37171306277344895]
    ],
    [
     [-0.6590909972451916, -0.625],
     [-1.338309852123719, 0.8527633372252174, 1.685616653420641, 0.6249999999999999],
     [-1.338309852123719, 0.9616637506388959, -0.5016745446114454, 1.2771602364972061,
      -0.9933262046119021, -0.5],
     [-1.338309852123719, 0.9616637506388959, -0.20456288091191588, 0.18585662892779406,
      -0.25000000000059264, -0.24999999999762965, 0.37499999999999994, 1.2771602364972061,
      -1.0949460215062856, 0.6691546470684265, -0.24999999999762965, -0.25000000000059264,
      0.37499999999999994, 0.125]
    ],
    [
     [-0.8816801853931935, -2.1000000000000005],
     [-1.3947489482683046, 2.2531734963214562, 0.38854700604656156, -1.9904975619948329],
     [-1.3947489482683046, 0.9616637506388959, -0.7250001403346551, 1.2771602364972061,
      -0.7749994386615856, -0.7249999847780768],
     [-1.3947489482683046, 0.9616637506388959, -0.20456288091191588, 0.18585662892779406,
      -0.25000000000059264, -0.24999999999762965, 0.859669851770358, 1.2771602364972061,
      -1.0949460215062856, 0.6691546470684265, -0.24999999999762965, -0.25000000000059264,
      0.12885650494625145, -1.2066770478292679]
    ],
    [
     [-1.0, -1.0],
     [-0.9999999999999359, 1.500000000000016, 1.499999999999936, 1.5],
     [-0.9999999999999359, 0.9616637506388959, -0.750000000000022, 1.2771602364972061,
      -0.7499999999999123, -0.75],
     [-0.9999999999999359, 0.9616637506388959, -0.20456288091191588, 0.18585662892779406,
      -0.25000000000059264, -0.24999999999762965, 0.5000000000005926, 1.2771602364972061,
      -1.0949460215062856, 0.6691546470684265, -0.24999999999762965, -0.25000000000059264,
      0.4999999999976296, 0.5]
    ]
   ],
   -- weno3 ε 0.01 p 1
   [
    [
     [-1.0, -1.0],
     [-0.5833333333333334, 1.0833333333333333, 1.0833333333333333, -0.5833333333333334],
     [-1.093871975019516, 1.0597911041637063, -0.8820956691950085, 1.1562785736056078,
      -0.5972089123143268, -0.8829164185030771],
     [-0.9114100185528756, 1.0597911041637063, -0.3598517175165351, 0.2790013449899126,
      -0.2532467532467532, -0.23734177215189878, 0.4966960352422907, 1.1562785736056078,
      -0.7052403407362337, 0.4536568537258509, -0.23734177215189878, -0.2532467532467532,
      0.25147275405007363, -0.5558186738836265]
    ],
    [
     [-0.7514727540500736, -0.6250000000000001],
     [-0.9114100185528756, 1.0437309603976272, 1.322349858927852, 0.6250000000000001],
     [-0.9114100185528756, 1.0597911041637063, -0.5343584814992791, 1.1562785736056078,
      -0.8721502011622708, -0.5],
     [-0.9114100185528756, 1.0597911041637063, -0.3598517175165351, 0.2790013449899126,
      -0.2532467532467532, -0.23734177215189878, 0.375, 1.1562785736056078, -0.7052403407362337,
      0.4536568537258509, -0.23734177215189878, -0.2532467532467532, 0.375, 0.125]
    ],
    [
     [-1.1775775775775779, -2.1],
     [-1.0970886075949364, 1.448093587521664, 0.6966111771700356, -1.7187106918238997],
     [-1.0970886075949364, 1.0597911041637063, -0.7264152104356387, 1.1562785736056078,
      -0.7693599803825404, -0.7243285270002828],
     [-1.0970886075949364, 1.0597911041637063, -0.3598517175165351, 0.2790013449899126,
      -0.2532467532467532, -0.23734177215189878, 0.6601128582297743, 1.1562785736056078,
      -0.7052403407362337, 0.4536568537258509, -0.23734177215189878, -0.2532467532467532,
      0.18384845117377413, -1.1524439918533604]
    ],
    [
     [-1.0, -1.0],
     [-0.9960191082802548, 1.5009976057462089, 1.4960191082802548, 1.5],
     [-0.9960191082802548, 1.0597911041637063, -0.7511078286558345, 1.1562785736056078,
      -0.7455817378497791, -0.75],
     [-0.9960191082802548, 1.0597911041637063, -0.3598517175165351, 0.2790013449899126,
      -0.2532467532467532, -0.23734177215189878, 0.5032467532467533, 1.1562785736056078,
      -0.7052403407362337, 0.4536568537258509, -0.23734177215189878, -0.2532467532467532,
      0.48734177215189883, 0.5]
    ]
   ],
   -- weno5 ε 1e-06 p 2
   [
    [
     [-1.0, -1.0],
     [-0.5196942291476642, 1.019694229147664, 1.019694229147664, -0.5196942291476642],
     [-0.2884249084143847, 0.7506747500782533, -1.2298104254248103, 1.1997351906573521,
      0.06213585874533893, -1.2577111286204785],
     [-0.8471730865085169, 0.9735651176775654, -0.26478670138130084, 0.12603227832442648,
      -0.3760462182940609, 0.0014836831412345715, 0.7132146249032087, 1.0501011800761184,
      -0.6209026281352992, 0.63295394740682, 0.002011148475189636, -0.37577101190636936,
      0.09363676274836774, -0.4309276520500485]
    ],
    [
     [-0.6547238587154923, -0.6256267430327217],
     [-1.6095559647678819, 0.6648491289840902, 2.151052434793778, 0.6273725890348757],
     [-1.6149163052597648, 0.810349668585794, -0.5007420808006948, 1.2086112865698513,
      -0.9955443982637266, -0.5000895391707643],
     [-1.6149163052597648, 0.9735651176775654, -0.26478670138130084, 0.12603227832442648,
      -0.3760462182940609, 0.004069645010727017, 0.1748256981552112, 1.0501011800761184,
      -0.6209026281352992, 0.63295394740682, 0.002011148475189636, -0.3771272871483368,
      0.6258604469795107, 0.12653339868025223]
    ],
    [
     [-1.0987651568834387, -2.0940199114032234],
     [-0.6574417720785375, 0.6009633312908743, 0.7447948055164358, -1.8535373166550675],
     [-0.328731396965393, 0.7506439769150942, -1.0871700869154286, 1.2444834131501248,
      -0.015241093182865135, -0.9570125481079409],
     [-0.328731396965393, 1.0416804327128828, -0.26478670138130084, 0.12603227832442648,
      -0.3760462182940609, 0.0003833471837767884, 0.8713879869536045, 0.954102622261691,
      -0.6209026281352992, 0.63295394740682, 0.002011148475189636, -0.375198848746751,
      0.0380611309808578, -1.0885620127943574]
    ],
    [
     [-1.0, -1.0],
     [-0.9999999999999165, 1.5000000000000138, 1.4999999999999165, 1.5000000000000027],
     [-0.9999999999999254, 0.87269499223228, -0.7500000000000169, 1.0339356342920005,
      -0.7499999999998985, -0.7500000000000034],
     [-0.9999999999999254, 1.2142481179638336, -0.26478670138130084, 0.12603227832442648,
      -0.3760462182940609, 0.016042804769933427, 0.5000000000005037, 0.7577033679706331,
      -0.6209026281352992, 0.63295394740682, 0.002011148475189636, -0.38373363818386164,
      0.49999999999690664, 0.5000000000000953]
    ]
   ],
   -- weno5 ε 0.01 p 3
   [
    [
     [-1.0, -1.0],
     [-0.5476056364575504, 1.0476056364575503, 1.0476056364575503, -0.5476056364575504],
     [-0.3422208145997314, 0.5794579089656425, -1.2184150576789297, 1.440933046734094,
      0.04938521238011187, -1.236252396359999],
     [-1.0557324886542883, 0.9669669437738768, -0.16569648978348267, 0.062456799164096785,
      -0.3751100615834032, 0.00012857245365075019, 0.9404195674792452, 1.0954262567709243,
      -0.7994215765425086, 0.8300592469578035, 0.00021218883394812958, -0.37506667989922376,
      0.035029796505985714, -0.3148008358602282]
    ],
    [
     [-0.6318309962422998, -0.6250412248265125],
     [-1.731917268508302, 0.6309429009589226, 2.339142811932095, 0.6252126321571819],
     [-1.7324089784082348, 0.7177973677122336, -0.500022514325512, 1.3488989175145976,
      -0.999864820876022, -0.5000021454832407],
     [-1.7324089784082348, 0.9669669437738768, -0.16569648978348267, 0.062456799164096785,
      -0.3751100615834032, 0.0006793715977242517, 0.14020637171293518, 1.0954262567709243,
      -0.7994215765425086, 0.8300592469578035, 0.00021218883394812958, -0.37535274012053704,
      0.7785737231172897, 0.12519379944786654]
    ],
    [
     [-0.7984260147059723, -2.0990961814990765],
     [-0.7162739460616732, 0.9419722156374711, 0.478719892405499, -2.0204681151635606],
     [-0.3264092131936944, 0.5992150701903287, -1.102666921146635, 1.4707510277519737,
      -0.010988238683591285, -1.0708436174140974],
     [-0.3264092131936944, 1.0509770960504394, -0.16569648978348267, 0.062456799164096785,
      -0.3751100615834032, 1.3843730227264081e-05, 1.0834194887024458, 0.9722145059429494,
      -0.7994215765425086, 0.8300592469578035, 0.00021218883394812958, -0.37500717832973907,
      0.005498628748921419, -1.0977783045735656]
    ],
    [
     [-1.0, -1.0],
     [-0.9999999908388651, 1.5000000015115178, 1.499999990838865, 1.500000000307463],
     [-0.9999999913363947, 0.764136992534004, -0.7500000024372164, 1.1306196049418786,
      -0.7499999853732414, -0.7500000005202527],
     [-0.9999999913363947, 1.3270478238891124, -0.16569648978348267, 0.062456799164096785,
      -0.3751100615834032, 0.006830293999680069, 0.500000600609056, 0.6692156980335436,
      -0.7994215765425086, 0.8300592469578035, 0.00021218883394812958, -0.37861478970783874,
      0.49999635905493484, 0.5000001220371416]
    ]
   ],
   -- weno5 ε 1e-12 p 1
   [
    [
     [-1.0, -1.0],
     [-0.47607260726072476, 0.9760726072607246, 0.9760726072607246, -0.47607260726072476],
     [-0.17866839859688854, 0.924010322248359, -1.2719201723325018, 1.0178254701519298,
      0.12394573045008916, -1.3138222785999212],
     [-0.5769041158156121, 0.9975491161227661, -0.411872215646404, 0.2420376423785945,
      -0.38521355617457104, 0.017241379310365172, 0.37637969094913276, 0.9791625980263565,
      -0.3790844406678501, 0.38807501026407376, 0.019089857308159215, -0.38417431192661666,
      0.22983310152995534, -0.5989564935225076]
    ],
    [
     [-0.7564935064936531, -0.634782608695668],
     [-0.989338665455721, 0.8597423890596947, 1.4547210986679977, 0.6508995937318705],
     [-1.0085250878701928, 0.9286919346797162, -0.5292731113155573, 1.0437620724804895,
      -0.8403936136009305, -0.5041561712846508],
     [-1.0085250878701928, 0.9975491161227661, -0.411872215646404, 0.2420376423785945,
      -0.38521355617457104, 0.024064171123019874, 0.2629310344828726, 0.9791625980263565,
      -0.3790844406678501, 0.38807501026407376, 0.019089857308159215, -0.3881004366812371,
      0.4244730679155176, 0.13722826086958342]
    ],
    [
     [-1.393216074475427, -2.0619517846306556],
     [-0.5178993281630712, 0.3602380097018634, 1.015135592978458, -1.508355389133013],
     [-0.3033423339283338, 0.9148801280037794, -1.0423829738407029, 1.0436844207380587,
      -0.008945023448853406, -0.6086228314111898],
     [-0.3033423339283338, 1.0331613471157652, -0.411872215646404, 0.2420376423785945,
      -0.38521355617457104, 0.010879427152673484, 0.15720080383185966, 0.9330797957170169,
      -0.3790844406678501, 0.38807501026407376, 0.019089857308159215, -0.3807031540364306,
      0.2272865916362006, -1.0438350393254614]
    ],
    [
     [-1.0, -1.0],
     [-0.9999999999991599, 1.5000000000001334, 1.4999999999991598, 1.5000000000000213],
     [-0.9999999999992728, 0.9726340252910708, -0.7500000000001308, 0.9620179096684722,
      -0.749999999999208, -0.7500000000000238],
     [-0.9999999999992728, 1.1036932650171838, -0.411872215646404, 0.2420376423785945,
      -0.38521355617457104, 0.036585365853683514, 0.5000000000004444, 0.852637581449858,
      -0.3790844406678501, 0.38807501026407376, 0.019089857308159215, -0.39627659574469715,
      0.49999999999719996, 0.5000000000000714]
    ]
   ],
   -- wenoZ5 ε 1e-40 p 1
   [
    [
     [-1.0, -1.0],
     [-0.41666666666666674, 0.9166666666666665, 0.9166666666666665, -0.41666666666666674],
     [-0.11331778472271392, 1.0342733353783318, -1.3073933026203945, 0.9255483416207635,
      0.17874053812738527, -1.3495632227379302],
     [-0.43454171008004344, 1.034372680955932, -0.4886783243773083, 0.2787565595226448,
      -0.3941991464744163, 0.03203342618384401, 0.2952012214325816, 0.9021638369489049,
      -0.2557768704840094, 0.3175257852402981, 0.03493628575647117, -0.3924374526156179,
      0.2685596871050763, -0.6927337512409647]
    ],
    [
     [-0.8520881670533642, -0.6435013262599469],
     [-0.7923700574495696, 0.9567823395359362, 1.2325774802243898, 0.6729090417557239],
     [-0.8255447209025976, 1.021269953824783, -0.5384751065797203, 0.9255988115302012,
      -0.7943273527306999, -0.5081512612508552],
     [-0.8255447209025976, 1.034372680955932, -0.4886783243773083, 0.2787565595226448,
      -0.3941991464744163, 0.04201339557540085, 0.3164737228959941, 0.9021638369489049,
      -0.2557768704840094, 0.3175257852402981, 0.03493628575647117, -0.39875624031674983,
      0.3610828857599071, 0.14704043351396415]
    ],
    [
     [-1.497049976123331, -2.033002647443572],
     [-0.424435545645799, 0.246791902472854, 1.194320367934092, -1.424086783283232],
     [-0.23180861452133722, 1.022955316835077, -1.0219918843480702, 0.9287382884935662,
      0.03842414015817234, -0.43499601602798477],
     [-0.23180861452133722, 1.0260742972775139, -0.4886783243773083, 0.2787565595226448,
      -0.3941991464744163, 0.021082422888344964, -0.11834710727516184, 0.9099489553868704,
      -0.2557768704840094, 0.3175257852402981, 0.03493628575647117, -0.38616675502412817,
      0.3732209418344913, -1.0042709455265173]
    ],
    [
     [-1.0, -1.0],
     [-1.0, 1.5, 1.5, 1.5],
     [-1.0, 1.0448642530050498, -0.75, 0.9199666512346009, -0.75, -0.75],
     [-1.0, 1.022836412130119, -0.4886783243773083, 0.2787565595226448, -0.3941991464744163,
      0.05381165919282511, 0.5, 0.9274392579136517, -0.2557768704840094, 0.3175257852402981,
      0.03493628575647117, -0.40819502074688796, 0.5, 0.5]
    ]
   ],
   -- wenoZ5 ε 1e-06 p 2
   [
    [
     [-1.0, -1.0],
     [-0.41666666666666674, 0.9166666666666665, 0.9166666666666665, -0.41666666666666674],
     [-0.2685599104153533, 1.0301100833976773, -1.2393241831341149, 0.9292459847736692,
      0.07677558401743573, -1.2654683435279928],
     [-0.7004509215771655, 1.0393597579709828, -0.30944270088562914, 0.13367161210989345,
      -0.3773092576857354, 0.003211584333042742, 0.6919531025712566, 0.8935741540615918,
      -0.5298901116079189, 0.6095719151928826, 0.004421742081545805, -0.37667322700176215,
      0.09936235481468414, -0.507613170763692]
    ],
    [
     [-0.735499902891639, -0.6263313982620522],
     [-1.565968440597319, 0.6826592009146688, 2.058422341655593, 0.6301592655798104],
     [-1.5830134348788945, 0.9976311266111518, -0.5007991459218305, 0.9515732624962361,
      -0.9951865954063738, -0.5001829037850116],
     [-1.5830134348788945, 1.0393597579709828, -0.30944270088562914, 0.13367161210989345,
      -0.3773092576857354, 0.009357543266392957, 0.24490757840433858, 0.8935741540615918,
      -0.5298901116079189, 0.6095719151928826, 0.004421742081545805, -0.37994343408546655,
      0.45787539259612836, 0.1284231355318573]
    ],
    [
     [-1.471002348882485, -2.0863530439643525],
     [-0.6347280382438542, 0.24218412736615794, 1.205566122026573, -1.8422820367069768],
     [-0.23768961092744514, 0.9988074022710348, -1.0635928330890336, 0.9504074300043882,
      0.015427022757152749, -0.8560554059324007],
     [-0.23768961092744514, 1.0258517800785443, -0.30944270088562914, 0.13367161210989345,
      -0.3773092576857354, 0.0007933149761830501, 0.5580309762812968, 0.909218488150729,
      -0.5298901116079189, 0.6095719151928826, 0.004421742081545805, -0.37541167468613784,
      0.10450939025217208, -1.0731850894921642]
    ],
    [
     [-1.0, -1.0],
     [-0.9999999999998934, 1.5000000000000173, 1.4999999999998932, 1.500000000000005],
     [-0.9999999999999205, 1.0519116576579994, -0.7500000000000177, 0.9162708608781027,
      -0.7499999999998938, -0.750000000000007],
     [-0.9999999999999205, 1.0179615799744806, -0.30944270088562914, 0.13367161210989345,
      -0.3773092576857354, 0.03801719539750345, 0.500000000000634, 0.9317308557990195,
      -0.5298901116079189, 0.6095719151928826, 0.004421742081545805, -0.39721499562685625,
      0.4999999999960534, 0.5000000000001905]
    ]
   ]
  ]

/-- The values of `Examples.wenoStep` by `reconstruct_model` (`weno5`, `ε = 1e-6`, `p = 2`,
`dirichlet 0 1`, the step `0, 0, 0, 0, 1, 1, 1, 1`): `u⁻` and `u⁺`. -/
def wenoStepRef : List Float × List Float :=
  ([0.0, 0.0, -4.017851116077241e-14, 1.3049982044971907e-12, 1.0000000000002125,
    0.9999999999999791, 1.0, 1.0],
   [0.0, 2.0833302083367193e-14, -2.1249970375007774e-13, 0.9999999999986953,
    1.0000000000000402, 1.0, 1.0, 1.0])

/-- The entries of a grid as a list. -/
def entries {n : ℕ} (u : Float^[n]) : List Float := (List.finRange n).map fun i => u.get i

/-- The largest error of `got` against `want`, relative to `1 + |want|`. -/
def relError (got want : List Float) : Float :=
  (got.zip want).foldl (fun e (g, w) => max e ((g - w).abs / (1 + w.abs))) 0

/-- `reconstruct` against `reconstruct_model` (`want`, `u⁻` then `u⁺`; the error relative to
`1 + |want|`, at most `1e-14`), and `reconstructInPlace` into nonzero buffers against
`reconstruct`, bit for bit. -/
def checkReconstruct {n : ℕ} (name : String) (method : Reconstruction Float) (bc : Boundary Float)
    (u : Float^[n]) (want : List Float) : IO Unit := do
  let (um, up) := reconstruct method bc u
  let e := relError (entries um ++ entries up) want
  expect s!"reconstruct {name}" (e ≤ 1e-14) s!"relative error {e}"
  let (vm, vp) := reconstructInPlace method bc u (Tensor.ofFn fun _ => (7 : Float))
    (Tensor.ofFn fun _ => (-3 : Float))
  expect s!"reconstruct = reconstructInPlace {name}"
    ((List.finRange n).all fun i => um.get i == vm.get i && up.get i == vp.get i)
  expect s!"reconstruct {name} finite"
    ((entries um ++ entries up).all fun x => !x.isNaN && !x.isInf)

/-- ENO and WENO reconstruction: `reconstruct` for the five methods (default and non-default `ε`,
`p`) and the four boundaries on `n = 1, 2, 3, 7` cells (the cases `n ≤ 3` have ghost cells beyond
the grid, `n = 7` has interior interfaces) against the NumPy model `reconstruct_model`; the in-place
variant into nonzero buffers bitwise the pure one; `n = 0` (nothing is read); `Examples.wenoStep`. -/
def testReconstruct : IO Unit := do
  for (method, mi) in reconstructConfigs.zipIdx do
    for (bc, bi) in applyBcs.zipIdx do
      for (n, si) in reconstructSizes.zipIdx do
        checkReconstruct s!"method {mi} bc {bi} n = {n}" method bc (applyData n)
          (((reconstructRef[mi]!)[bi]!)[si]!)
  -- no cell at all
  for method in reconstructConfigs do
    for bc in applyBcs do
      let (um, up) := reconstruct method bc (applyData 0)
      let (vm, vp) := reconstructInPlace method bc (applyData 0) 0 0
      expect "reconstruct n = 0" ((entries um).isEmpty && (entries up).isEmpty &&
        (entries vm).isEmpty && (entries vp).isEmpty)
  -- `wenoStep`
  let (sm, sp) := Examples.wenoStep
  let e := relError (entries sm ++ entries sp) (wenoStepRef.1 ++ wenoStepRef.2)
  IO.println s!"wenoStep: u⁻ {entries sm}, u⁺ {entries sp} (relative error to the model {e})"
  expect "wenoStep" (e ≤ 1e-14) s!"relative error {e}"

/-- The maximum errors of `u⁻` and `u⁺` against `sin` at the interfaces for the periodic cell averages
of `sin` on `[0, 2π)` (`sin_errors` of `reference/plan_values.py`), `n = 16, 32, …, 1024`, for the
methods `eno2`, `eno3`, `weno3`, `weno5`, `wenoZ5` with the default parameters
(`accuracyMethods`). -/
def sinErrRef : List (List Float) :=
  [
   [0.05061582589314706, 0.012801570740976542, 0.0032096663634227918, 0.0008029969445078056,
    0.00020078551993418792, 5.019864793820439e-05, 1.2549803721118025e-05],
   [0.004918376301124087, 0.0006267826373746365, 7.87264627539684e-05, 9.852672245725286e-06,
    1.2319550440947533e-06, 1.540059794315881e-07, 1.925111234664638e-08],
   [0.050615825586931784, 0.012801552802135241, 0.003208565593552426, 0.0007530639003852091,
    8.565949356886815e-05, 5.235909883438694e-06, 3.137330830682572e-07],
   [0.001052273114729083, 3.4078141496813704e-05, 1.0649036549226417e-06, 3.3247749381377257e-08,
    1.0376721732742875e-09, 3.229020502740855e-11, 1.0061118604909325e-12],
   [0.00016452621598880607, 4.852146535286597e-06, 1.517057816093622e-07, 4.747327966716055e-09,
    1.484167489772729e-10, 4.6434904532599575e-12, 1.633831958613996e-13]
  ]

/-- The same restricted to the interfaces within `3 h` of the critical point `x = π / 2`, for
`n = 16, …, 512` (`sin_errors` with `near = 3`): `weno5` (`ε = 1e-6`, `p = 2`), `wenoZ5` (`ε = 1e-40`,
`p = 1`), `weno5` with `ε = 1e-12`, `wenoZ5` with `ε = 1e-6`, `p = 2`. -/
def critErrRef : List (List Float) :=
  [
   [0.0010449278669746875, 1.7960885589030084e-05, 2.767044479101699e-07, 4.257104224691943e-09,
    5.7742921555359317e-11, 2.0194956817931597e-13],
   [0.00016262456638804768, 3.2153842431936752e-06, 5.103259481664679e-08, 7.990059724960474e-10,
    1.2492784584594574e-11, 1.417754802446325e-13],
   [0.0010449334941706745, 1.7961784860243135e-05, 2.768955580378929e-07, 4.302312395232377e-09,
    6.712363997962711e-11, 5.642153411145046e-13],
   [0.0001490549989379697, 3.0255537657453146e-06, 5.014082049559221e-08, 7.953723235587518e-10,
    1.2478684752181834e-11, 1.4166445794216997e-13]
  ]

/-- The overshoot `max u - 1` and the undershoot `-min u` of the two steps of `testReconstructAccuracy`
for the nine methods of `reconstructConfigs` (the pairs `(over, under)` one after the other),
`dirichlet 0 1`, the jump cell `1` and `1/2` (`STEP_OVER` of `reference/plan_values.py`). -/
def stepOverRef : List (List Float) :=
  [
   [0.0, 0.0, 0.0, 0.0, 2.5002222514558525e-13, 2.4999950000062504e-13, 0.0024630541871921707,
    0.0024630541871921187, 2.1249668691325496e-13, 2.1249970375007774e-13, 1.4494059397129888e-07,
    1.449405938890864e-07, 3.33510996597397e-13, 3.3333333333258755e-13, 0.0, 5.166666666666667e-41,
    2.6756374893466273e-13, 2.67499703749934e-13],
   [0.0, 0.0, 0.0, 0.0, 1.999955756559757e-12, 1.99998400008e-12, 0.004716981132075526,
    0.0047169811320754715, 2.8335112034483245e-12, 2.8333136667050565e-12, 8.858845586434683e-06,
    8.858845586402346e-06, 8.333334022836425e-13, 8.333333333243889e-13, 0.0,
    1.8333333333333334e-40, 6.8332006719629135e-12, 6.8333136662472794e-12]
  ]

/-- The five methods of the accuracy tests with the default parameters, in the order of
`sinErrRef`. -/
def accuracyMethods : List (Reconstruction Float) :=
  [.eno2, .eno3, .weno3 1e-6 2, .weno5 1e-6 2, .wenoZ5 1e-40 1]

/-- The names of `accuracyMethods`. -/
def accuracyNames : List String := ["eno2", "eno3", "weno3", "weno5", "wenoZ5"]

/-- The coefficients `c_k` of the test polynomial `∑ₖ cₖ yᵏ` (the polynomial of degree `d` uses the
first `d + 1`; `POLY_C` of `reference/plan_values.py`). -/
def polyCoeffs : List Float := [1.5, -2.25, 0.8, 1.2, -0.6, 0.9]

/-- The number of cells of the polynomial data: the cells `[-1 + i / 2, -1 + (i + 1) / 2]`. -/
abbrev polyN : ℕ := 12

/-- The polynomial `∑ₖ cₖ xᵏ`. -/
def polyEval (c : List Float) (x : Float) : Float :=
  c.zipIdx.foldl (fun acc (ck, k) => acc + ck * x ^ k) 0

/-- The scale `1 + ∑ₖ |cₖ| |x|ᵏ` the errors are measured in. -/
def polyScale (c : List Float) (x : Float) : Float :=
  1 + c.zipIdx.foldl (fun acc (ck, k) => acc + ck.abs * x.abs ^ k) 0

/-- The exact cell averages of `∑ₖ cₖ yᵏ`: `(P b - P a) / h` with the antiderivative
`P t = ∑ₖ cₖ t^{k+1} / (k + 1)`. -/
def polyCells (c : List Float) : Float^[polyN] :=
  let P (t : Float) : Float :=
    c.zipIdx.foldl (fun acc (ck, k) => acc + ck * t ^ (k + 1) / (k + 1 : ℕ).toFloat) 0
  Tensor.ofFn fun i : Fin polyN => (P (-1 + (i.1 + 1).toFloat * 0.5) - P (-1 + i.1.toFloat * 0.5)) / 0.5

/-- The interfaces `i = 2, …, n - 4` whose windows (`ū_{i-2}, …, ū_{i+3}`) lie inside the grid, with
the interface point `xᵢ₊₁/₂ = -1 + (i + 1) / 2`. -/
def polyInterfaces : List ℕ := List.range' 2 (polyN - 5)

/-- The largest error of the interface values `v i` (one per `i ∈ polyInterfaces`) against the
polynomial `c`, relative to `polyScale c x`. -/
def polyError (c : List Float) (v : ℕ → Float) : Float :=
  polyInterfaces.foldl (fun e i =>
    let x : Float := -1 + (i + 1).toFloat * 0.5
    max e ((v i - polyEval c x).abs / polyScale c x)) 0

/-- The linear 5-cell combination `(2 v₀ - 13 v₁ + 47 v₂ + 27 v₃ - 3 v₄) / 60` (the substencil
values with the linear weights `d = (1/10, 3/5, 3/10)`) of the cells `l`, at the interface `i`. -/
def linear5 (l : List Float) (i : ℕ) : Float :=
  (2 * l[i - 2]! - 13 * l[i - 1]! + 47 * l[i]! + 27 * l[i + 1]! - 3 * l[i + 2]!) / 60

/-- The periodic cell averages `(cos a - cos (a + h)) / h` of `sin` on the `n` cells of `[0, 2π)`. -/
def sinCells (n : ℕ) : Float^[n] :=
  let h : Float := 6.283185307179586 / n.toFloat
  Tensor.ofFn fun i : Fin n =>
    (Float.cos (i.1.toFloat * h) - Float.cos (i.1.toFloat * h + h)) / h

/-- The largest error of `u⁻` and `u⁺` of `method` against `sin` at the interfaces
`x = (i + 1) h`, on `sinCells n` for each `n` of `ns`; with `near = some k` only the interfaces
within `k h` of `π / 2`. -/
def sinErrors (method : Reconstruction Float) (ns : List ℕ) (near : Option Float := none) :
    List Float :=
  ns.map fun n =>
    let h : Float := 6.283185307179586 / n.toFloat
    let (um, up) := reconstruct method .periodic (sinCells n)
    (List.finRange n).foldl (fun e i =>
      let x : Float := (i.1 + 1).toFloat * h
      let used : Bool := match near with
        | none => true
        | some k => (x - 1.5707963267948966).abs ≤ k * h
      if used then max e (max (um.get i - Float.sin x).abs (up.get i - Float.sin x).abs) else e) 0

/-- `got` against `want` entrywise, `|g - w| ≤ 1e-6 w + 1e-13` (the errors near rounding are not
reproduced to more than the absolute floor). -/
def closeErrors (got want : List Float) : Bool :=
  (got.zip want).all fun (g, w) => (g - w).abs ≤ 1e-6 * w.abs + 1e-13

/-- The largest overshoot bound `max u - 1` and undershoot bound `-min u` allowed for the nine
methods of `reconstructConfigs` on the steps: rounding-level (`ε` small) for most, larger for
the large `ε` (measured `2.5e-3` / `4.7e-3` for `weno3 1e-2 1` and `1.4e-7` / `8.9e-6` for
`weno5 1e-2 3`). -/
def stepBounds : List Float := [1e-12, 1e-12, 1e-10, 1e-2, 1e-10, 1e-4, 1e-10, 1e-12, 1e-10]

/-- The accuracy of `reconstruct`.

(a) Exactness: the cell averages of a polynomial of degree `d` (`polyCells`, `12` cells of width
`1/2`) are reconstructed to `p (xᵢ₊₁/₂)` at the interfaces whose windows are inside the grid, for
every `d < r = ghostCells` and both `u⁻` and `u⁺` (error relative to `polyScale` at most `1e-13`);
at `d = r` the error is far above rounding (`≥ 1e-5`, the nonlinear weights, and for ENO the
stencil, do not reproduce it), while the linear 5-cell combination reproduces `d ≤ 4`.

(b) The periodic cell averages of `sin` (`n = 16, …, 1024`): the maximal errors against the model
(`sinErrRef`, `1e-6` relative), the observed orders (`eno2` 2, `eno3` 3, `weno3` at least 3 at
the finest sizes, `weno5` and `wenoZ5` 5 for `n = 16, …, 512`), `wenoZ5` not worse than `weno5`.
At the critical point of `sin`, `x = π / 2` (the interfaces within `3 h`), `wenoZ5` is not worse than
`weno5` (for `ε = 1e-6` and `1e-12`), and both keep order `≥ 5.5`.

(c) Two steps with the ghost values `0` and `1` (`0 0 0 0 1 1 1 1`, and the jump cell `1/2`): the
overshoot and the undershoot of all interface values of the nine methods, against the model and
`stepBounds`. -/
def testReconstructAccuracy : IO Unit := do
  -- (a) exact polynomials
  for (method, name) in accuracyMethods.zip accuracyNames do
    let r := method.ghostCells
    let mut errs : List Float := []
    for d in List.range (r + 1) do
      let c := polyCoeffs.take (d + 1)
      let (um, up) := reconstruct method .oneSided (polyCells c)
      errs := errs ++ [max (polyError c fun i => um.get ⟨i % polyN, Nat.mod_lt _ (by decide)⟩)
        (polyError c fun i => up.get ⟨i % polyN, Nat.mod_lt _ (by decide)⟩)]
    IO.println s!"polynomial exactness {name} (r = {r}): errors for degrees 0 … {r}: {errs.map sci}"
    expect s!"polynomial exactness {name} degree < r" ((errs.take r).all (· ≤ 1e-13)) s!"{errs}"
    expect s!"polynomial {name} degree r is not reproduced" (errs[r]! ≥ 1e-5) s!"{errs}"
  let linErrs := (List.range 6).map fun d =>
    let c := polyCoeffs.take (d + 1)
    let l := entries (polyCells c)
    polyError c (linear5 l)
  IO.println s!"linear 5-cell combination: errors for degrees 0 … 5: {linErrs.map sci}"
  expect "linear 5-cell combination exact for degree ≤ 4" ((linErrs.take 5).all (· ≤ 1e-13))
    s!"{linErrs}"
  expect "linear 5-cell combination not exact for degree 5" (linErrs[5]! ≥ 1e-5) s!"{linErrs}"
  -- (b) orders on sin
  let sinNs : List ℕ := [16, 32, 64, 128, 256, 512, 1024]
  let mut allErrs : List (List Float) := []
  for ((method, name), mi) in (accuracyMethods.zip accuracyNames).zipIdx do
    let errs := sinErrors method sinNs
    let ords := observedOrders errs
    allErrs := allErrs ++ [errs]
    IO.println s!"sin {name}: errors {errs.map sci}, orders {ords}"
    expect s!"sin {name} against the model" (closeErrors errs (sinErrRef[mi]!)) s!"{errs}"
    match mi with
    | 0 => expect "sin eno2 order" (inBand ords 1.9 2.1) s!"{ords}"
    | 1 => expect "sin eno3 order" (inBand ords 2.9 3.1) s!"{ords}"
    | 2 => expect "sin weno3 order" (inBand (ords.drop 4) 3.0 5.0) s!"{ords}"
    | _ => expect s!"sin {name} order" (inBand (ords.take 5) 4.8 5.3) s!"{ords}"
  expect "sin wenoZ5 not worse than weno5"
    (((allErrs[4]!).zip (allErrs[3]!)).all fun (z, js) => z ≤ js) s!"{allErrs}"
  -- (b') the critical point of sin
  let critNs : List ℕ := [16, 32, 64, 128, 256, 512]
  let critMethods : List (Reconstruction Float) :=
    [.weno5 1e-6 2, .wenoZ5 1e-40 1, .weno5 1e-12 2, .wenoZ5 1e-6 2]
  let crit := critMethods.map fun m => sinErrors m critNs (some 3)
  for (errs, ci) in crit.zipIdx do
    IO.println s!"sin near π/2, method {ci}: errors {errs.map sci}, orders {observedOrders errs}"
    expect s!"sin near π/2 {ci} against the model" (closeErrors errs (critErrRef[ci]!)) s!"{errs}"
    expect s!"sin near π/2 {ci} order" (inBand ((observedOrders errs).take 4) 5.5 6.5)
      s!"{observedOrders errs}"
  IO.println s!"sin near π/2: weno5 / wenoZ5 error ratios {((crit[0]!).zipWith (· / ·) (crit[1]!))}"
  for (js, zi) in [(0, 1), (0, 3), (2, 1), (2, 3)] do
    expect s!"wenoZ5 {zi} not worse than weno5 {js} near π/2"
      (((crit[zi]!).zip (crit[js]!)).all fun (z, e) => z ≤ e) s!"{crit}"
  -- (c) steps
  let steps : List (Float^[8]) := [⊞[0.0, 0, 0, 0, 1, 1, 1, 1], ⊞[0.0, 0, 0, 0, 0.5, 1, 1, 1]]
  for (u, si) in steps.zipIdx do
    for (method, mi) in reconstructConfigs.zipIdx do
      let (um, up) := reconstruct method (.dirichlet 0 1) u
      let a := entries um ++ entries up
      let hi := a.foldl max (a[0]!) - 1
      let lo := -(a.foldl min (a[0]!))
      IO.println s!"step {si} method {mi}: overshoot {sci hi}, undershoot {sci lo}"
      let want := (stepOverRef[si]!)
      expect s!"step {si} method {mi} against the model"
        ((hi - want[2 * mi]!).abs ≤ 1e-14 && (lo - want[2 * mi + 1]!).abs ≤ 1e-14)
        s!"{hi}, {lo} vs {want[2 * mi]!}, {want[2 * mi + 1]!}"
      expect s!"step {si} method {mi} overshoot" (hi ≤ stepBounds[mi]!) s!"{hi}"
      expect s!"step {si} method {mi} undershoot" (lo ≤ stepBounds[mi]!) s!"{lo}"

/-- Burgers' law `f(u) = u² / 2`, `f' = id`. -/
def burgersLaw : ConservationLaw Float := { flux := fun u => u * u / 2, speed := fun u => u }

/-- Linear advection with speed `1`: `f = id`, `f' = 1`. -/
def advectionLaw : ConservationLaw Float := { flux := fun u => u, speed := fun _ => 1 }

/-- The limiters at `r = -1, 0, 0.5, 1, 2, 3` against the closed forms, the fluxes of Burgers'
law and of linear advection against the formula `(f a + f b) / 2 - s (b - a) / 2`, `globalSpeed`
(also for `n = 0`) and `cflStep` (also for the speed `0`). -/
def testFluxes : IO Unit := do
  let rs : List Float := [-1, 0, 0.5, 1, 2, 3]
  let limiters : List (String × Limiter × List Float) :=
    [("minmod", .minmod, [0, 0, 0.5, 1, 1, 1]),
     ("vanLeer", .vanLeer, [0, 0, 1 / 1.5, 1, 4 / 3, 1.5]),
     ("superbee", .superbee, [0, 0, 1, 1, 2, 2]),
     ("mc", .mc, [0, 0, 0.75, 1, 1.5, 2]),
     ("none", .none, [0, 0, 0, 0, 0, 0])]
  for (name, lim, want) in limiters do
    for (r, w) in rs.zip want do
      expectNear s!"phi {name} {r}" (Limiter.phi lim r) w 1e-15
  -- Burgers' law, the states (0.5, 2) and (3, -2)
  let bf : Flux Float → Float → Float → Float → Float := fun fl α a b => fl.eval burgersLaw α a b
  expectNear "burgers laxFriedrichs" (bf (.laxFriedrichs 0.7) 99 0.5 2) 0.5375 1e-15
  expectNear "burgers globalLaxFriedrichs" (bf .globalLaxFriedrichs 3 0.5 2) (-1.1875) 1e-15
  expectNear "burgers rusanov" (bf .rusanov 99 0.5 2) (-0.4375) 1e-15
  expectNear "burgers rusanov 2" (bf .rusanov 99 3 (-2)) 10.75 1e-15
  expectNear "burgers consistent" (bf .rusanov 99 1.5 1.5) 1.125 1e-15
  expectNear "burgers globalLaxFriedrichs consistent" (bf .globalLaxFriedrichs 3 1.5 1.5) 1.125 1e-15
  -- linear advection with speed 1
  let lf : Flux Float → Float → Float → Float → Float := fun fl α a b => fl.eval advectionLaw α a b
  expectNear "advection laxFriedrichs" (lf (.laxFriedrichs 0.7) 99 0.5 2) 0.725 1e-15
  expectNear "advection globalLaxFriedrichs" (lf .globalLaxFriedrichs 3 0.5 2) (-1) 1e-15
  expectNear "advection rusanov" (lf .rusanov 99 0.5 2) 0.5 1e-15
  expectNear "advection rusanov 2" (lf .rusanov 99 3 (-2)) 3 1e-15
  expectNear "advection upwind" (lf .rusanov 99 2 7) 2 1e-15
  -- the global speed and the CFL step
  let u3 : Float^[3] := ⊞[-3.0, 1.0, 2.0]
  let u0 : Float^[0] := 0
  let z2 : Float^[2] := ⊞[0.0, 0.0]
  expectNear "globalSpeed burgers" (burgersLaw.globalSpeed u3) 3 0
  expectNear "globalSpeed advection" (advectionLaw.globalSpeed u3) 1 0
  expectNear "globalSpeed n = 0" (burgersLaw.globalSpeed u0) 0 0
  expectNear "globalSpeed zero data" (burgersLaw.globalSpeed z2) 0 0
  expectNear "cflStep burgers" (cflStep burgersLaw u3 0.1 0.9) 0.03 1e-15
  expectNear "cflStep advection" (cflStep advectionLaw u3 0.1 0.9) 0.09 1e-15
  expectNear "cflStep zero speed" (cflStep burgersLaw z2 0.1 0.9) 0.09 1e-15
  expectNear "cflStep n = 0" (cflStep burgersLaw u0 0.1 0.9) 0.09 1e-15
  for i in [0, 1, 2] do
    let v : Float := [-3.0, 1.0, 2.0][i]!
    expect s!"cflStep bound {i}" (cflStep burgersLaw u3 0.1 0.9 * v.abs ≤ 0.9 * 0.1 + 1e-15)

/-- The linear system `y' = A y`, `A = [[0, 1], [-2, -1/2]]` (a damped oscillator). -/
def sspSystem (_ : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[u[(1 : Fin 2)], -2 * u[(0 : Fin 2)] - 0.5 * u[(1 : Fin 2)]]

/-- `a x + b y` on `Float^[2]`. -/
def comb2 (a : Float) (x : Float^[2]) (b : Float) (y : Float^[2]) : Float^[2] :=
  ⊞[a * x[(0 : Fin 2)] + b * y[(0 : Fin 2)], a * x[(1 : Fin 2)] + b * y[(1 : Fin 2)]]

/-- The largest relative difference `|u - v| / max 1 |v|` of the two components. -/
def relDiff2 (u v : Float^[2]) : Float :=
  max ((u[(0 : Fin 2)] - v[(0 : Fin 2)]).abs / max 1 v[(0 : Fin 2)].abs)
    ((u[(1 : Fin 2)] - v[(1 : Fin 2)]).abs / max 1 v[(1 : Fin 2)].abs)

/-- The final value on `[0, 1]` of `y' = f t y`, `y(0) = y0`, in `n` equal steps of `m`. -/
def sspFinal (m : ODE.Method Float) (f : Float → Float^[1] → Float^[1]) (y0 : Float) (n : ℕ) :
    Float :=
  (ODE.solveFixed f 0 1 (⊞[y0] : Float^[1]) n m).x[(0 : Fin 1)]

/-- The observed order `log₂ (e_N / e_{2N})` of `m` against the exact value `want`. -/
def sspOrder (m : ODE.Method Float) (f : Float → Float^[1] → Float^[1]) (y0 want : Float)
    (n : ℕ) : Float :=
  Float.log ((sspFinal m f y0 n - want).abs / (sspFinal m f y0 (2 * n) - want).abs) / Float.log 2

/-- The SSP tableaus: the entries at `Float`, one step of `.custom sspRK2 2` and `.custom sspRK3 3`
on a linear system against the Shu–Osher forms built from `ODE.step .euler` (relative difference
`≤ 1e-14`), and the measured orders by `ODE.solveFixed` on `y' = -y` and on `y' = cos t`, whose
right-hand side depends on `t` and so checks the stage times `t, t + h, t + h/2`: the rule
`(b, c)` of SSP-RK3 is Simpson's, so the order there is 4 (the method order 3 on `y' = -y`). -/
def testSSP : IO Unit := do
  let t3 : ODE.Tableau Float 3 := sspRK3
  let t2 : ODE.Tableau Float 2 := sspRK2
  expectNear "sspRK3 a10" t3.a[((1 : Fin 3), (0 : Fin 3))] 1 0
  expectNear "sspRK3 a20" t3.a[((2 : Fin 3), (0 : Fin 3))] 0.25 0
  expectNear "sspRK3 a21" t3.a[((2 : Fin 3), (1 : Fin 3))] 0.25 0
  expectNear "sspRK3 a00" t3.a[((0 : Fin 3), (0 : Fin 3))] 0 0
  expectNear "sspRK3 b0" t3.b[(0 : Fin 3)] (1 / 6) 1e-16
  expectNear "sspRK3 b1" t3.b[(1 : Fin 3)] (1 / 6) 1e-16
  expectNear "sspRK3 b2" t3.b[(2 : Fin 3)] (2 / 3) 1e-16
  expectNear "sspRK3 c0" t3.c[(0 : Fin 3)] 0 0
  expectNear "sspRK3 c1" t3.c[(1 : Fin 3)] 1 0
  expectNear "sspRK3 c2" t3.c[(2 : Fin 3)] 0.5 0
  expect "sspRK3 no bHat" t3.bHat.isNone
  expectNear "sspRK2 a10" t2.a[((1 : Fin 2), (0 : Fin 2))] 1 0
  expectNear "sspRK2 b0" t2.b[(0 : Fin 2)] 0.5 0
  expectNear "sspRK2 b1" t2.b[(1 : Fin 2)] 0.5 0
  expectNear "sspRK2 c1" t2.c[(1 : Fin 2)] 1 0
  expect "sspRK2 no bHat" t2.bHat.isNone
  -- one step against the Shu–Osher forms
  let euler : Float → Float → Float^[2] → Float^[2] := fun t h y => ODE.step .euler sspSystem t h y
  let y : Float^[2] := ⊞[1.0, -0.5]
  for (t, h) in [(0.0, 0.1), (0.3, 0.05), (1.0, 0.2)] do
    let u1 := euler t h y
    let sh2 := comb2 0.5 y 0.5 (euler (t + h) h u1)
    let got2 := ODE.step (.custom t2 2) sspSystem t h y
    expect s!"sspRK2 step {t} {h} (rel {relDiff2 got2 sh2})" (relDiff2 got2 sh2 ≤ 1e-14)
    let u2 := comb2 0.75 y 0.25 (euler (t + h) h u1)
    let sh3 := comb2 (1 / 3) y (2 / 3) (euler (t + h / 2) h u2)
    let got3 := ODE.step (.custom t3 3) sspSystem t h y
    expect s!"sspRK3 step {t} {h} (rel {relDiff2 got3 sh3})" (relDiff2 got3 sh3 ≤ 1e-14)
  -- measured orders
  let fDecay : Float → Float^[1] → Float^[1] := fun _ y => ⊞[-y[(0 : Fin 1)]]
  let fCosT : Float → Float^[1] → Float^[1] := fun t _ => ⊞[Float.cos t]
  let o2a := sspOrder (.custom t2 2) fDecay 1 (Float.exp (-1)) 20
  let o2b := sspOrder (.custom t2 2) fCosT 0 (Float.sin 1) 20
  let o3a := sspOrder (.custom t3 3) fDecay 1 (Float.exp (-1)) 10
  let o3b := sspOrder (.custom t3 3) fCosT 0 (Float.sin 1) 10
  expect s!"sspRK2 order on y' = -y ({o2a})" (1.9 ≤ o2a && o2a ≤ 2.1)
  expect s!"sspRK2 order on y' = cos t ({o2b})" (1.9 ≤ o2b && o2b ≤ 2.1)
  expect s!"sspRK3 order on y' = -y ({o3a})" (2.9 ≤ o3a && o3a ≤ 3.1)
  -- on `y' = cos t` the method is the quadrature rule `(b, c)`, here Simpson's rule: order 4
  expect s!"sspRK3 order on y' = cos t ({o3b})" (3.9 ≤ o3b && o3b ≤ 4.1)

/-- The conservation laws of `testRhs`: advection with speed `1` and `-1`, and Burgers. -/
def rhsLaws : List (ConservationLaw Float) :=
  [advectionLaw, { flux := fun u => -u, speed := fun _ => -1 }, burgersLaw]

/-- The schemes of `testRhs`: WENO with the five reconstructions (default parameters), MUSCL with
the five limiters and the Rusanov flux, minmod with `laxFriedrichs 1.5` and with
`globalLaxFriedrichs`. -/
def rhsSchemes : List (Scheme Float) :=
  [.weno .eno2, .weno .eno3, .weno (.weno3 1e-6 2), .weno (.weno5 1e-6 2),
   .weno (.wenoZ5 1e-40 1),
   .muscl .minmod .rusanov, .muscl .vanLeer .rusanov, .muscl .superbee .rusanov,
   .muscl .mc .rusanov, .muscl .none .rusanov, .muscl .minmod (.laxFriedrichs 1.5),
   .muscl .minmod .globalLaxFriedrichs]

/-- `rhsRef[law][scheme][bc][size]`: `rhs_model` of `reference/plan_values.py` (NumPy, the formulas
and ghost rules of `Impl/ConservationLaws.lean`) for `rhsLaws`, `rhsSchemes`, `applyBcs` and
`reconstructSizes`, `h = 0.1`, the data `applyData n`. Full precision. -/
def rhsRef : List (List (List (List (List Float)))) :=
  [
  [
   [
    [[-0.0],
     [50.0, -50.0],
     [2.5, -15.0, 12.5],
     [26.25, -21.25, 5.0, -2.5, 3.75, -0.0, -11.25]],
    [[3.75],
     [15.0, -23.75],
     [15.0, -21.25, 8.75],
     [15.0, -21.25, 5.0, -2.5, 3.75, -0.0, -11.25]],
    [[-1.6000000000000014],
     [35.9, -49.199999999999996],
     [23.4, -25.45, 1.0999999999999999],
     [23.4, -25.45, 5.0, -2.5, 3.75, -0.0, -11.25]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -13.75, 11.25],
     [-0.0, -13.75, 5.0, -2.5, 3.75, -0.0, -7.5]],
   ],
   [
    [[-0.0],
     [83.33333333333333, -83.33333333333333],
     [-7.5, -5.0, 12.5],
     [36.25, -22.916666666666664, -4.166666666666667, 2.0833333333333335, 3.75, -3.75, -11.25]],
    [[3.75],
     [15.0, -23.75],
     [15.0, -16.666666666666668, 4.166666666666667],
     [15.0, -15.416666666666666, -4.166666666666667, 2.0833333333333335, 3.75, -3.75, -11.25]],
    [[-1.6000000000000036],
     [44.233333333333334, -73.66666666666667],
     [47.15, -34.15, 1.0999999999999992],
     [47.15, -35.449999999999996, -4.166666666666667, 2.0833333333333335, 3.75, -3.75, -11.25]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -10.0, 7.5],
     [-0.0, -7.916666666666666, -4.166666666666667, 2.0833333333333335, 3.75, -3.75, -5.0]],
   ],
   [
    [[-0.0],
     [16.666666666666664, -16.666666666666664],
     [2.496488417842838, -20.86388796919314, 18.367399551350303],
     [20.88309555827444, -22.999736027626145, 11.662266315508116, -3.9041950983970994, 4.358566289283867, -2.9629909636952334e-11, -9.999997037013552]],
    [[4.090909972451915],
     [10.883098521237189, -21.910731893489363],
     [10.883098521237189, -22.999736027626145, 14.633382952503412],
     [10.883098521237189, -22.999736027626145, 11.662266315508116, -3.9041950983970994, 4.358566289283867, -2.9629909636952334e-11, -6.249999999976295]],
    [[-0.9183038891380824],
     [21.24547145101066, -19.19871818315596],
     [16.053102055817057, -16.662655433650286, 12.292148621407177],
     [16.053102055817057, -16.662655433650286, 11.662266315508116, -3.9041950983970994, 4.358566289283867, -2.9629909636952334e-11, -7.665141952091617]],
    [[-0.0],
     [-6.405986852087153e-13, -24.99999999999952],
     [-6.405986852087153e-13, -19.616637506388315, 17.11663750638918],
     [-6.405986852087153e-13, -19.616637506388315, 11.662266315508116, -3.9041950983970994, 4.358566289283867, -2.9629909636952334e-11, -7.499999999982223]],
   ],
   [
    [[-0.0],
     [15.39388458295328, -15.39388458295328],
     [-9.413855170104256, -10.390996584926379, 19.804851755030636],
     [15.603877114117255, -18.20738204186082, 12.383518190588662, -3.908189797057273, 5.020784966184873, -3.7752990143529543, -7.117309417619741]],
    [[3.994852053662392],
     [13.579073172745817, -22.74405093751972],
     [13.632676577664645, -24.252659738455588, 13.110917493864887],
     [13.632676577664645, -25.8848142293733, 12.383518190588662, -3.908189797057273, 5.020784966184873, -3.801158633047879, -1.7075605314448419]],
    [[-0.6989393819859302],
     [23.42269871372075, -14.595054536602973],
     [18.204859500634814, -15.363354378177577, 14.287973471494787],
     [15.340285654402514, -14.173324565811855, 11.793160791963656, -3.908189797057273, 5.020784966184873, -3.789783031724867, -3.1545992746495863]],
    [[-0.0],
     [-8.615330671091215e-13, -24.9999999999993],
     [-7.72715225139109e-13, -18.726949922322053, 16.226949922322966],
     [-7.72715225139109e-13, -22.142481179637592, 14.790348193451344, -3.908189797057273, 5.020784966184873, -3.9208902306399427, -4.839571952305703]],
   ],
   [
    [[-0.0],
     [13.333333333333332, -13.333333333333332],
     [-11.940755178976804, -11.475911201010458, 23.416666379987262],
     [7.29742931512625, -14.689143910359753, 15.230510053332402, -7.6743488389995305, 6.72955705997061, -4.262325726582603, -2.6316779524873755]],
    [[5.555524897007272],
     [5.030291735223504, -17.491523969855056],
     [5.362038369753785, -18.468146747273803, 15.597450604045031],
     [5.362038369753785, -18.59917401858529, 15.230510053332402, -7.6743488389995305, 6.72955705997061, -4.362125420498171, -2.7446032732059327]],
    [[-0.25873270132509285],
     [18.909752098896693, -13.370734435966037],
     [12.868245263020347, -14.301143052120068, 13.321730171326665],
     [12.223911777544178, -14.244517324283903, 15.133458803768645, -7.6743488389995305, 6.72955705997061, -4.328849491585289, -2.2536404326079453]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -20.448642530050495, 17.948642530050495],
     [-0.0, -20.22836412130119, 15.115147365074272, -7.6743488389995305, 6.72955705997061, -4.480108056672414, -4.461883408071749]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [1.25, -25.0, 23.75],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[7.5],
     [7.5, -25.0],
     [7.5, -25.0, 22.5],
     [7.5, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.8000000000000007],
     [23.4, -25.0],
     [23.4, -25.0, 22.5],
     [23.4, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -25.0, 22.5],
     [-0.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [0.2499999999999991, -25.0, 24.75],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[7.5],
     [7.5, -25.0],
     [7.5, -25.0, 22.5],
     [7.5, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.8000000000000007],
     [23.4, -25.0],
     [23.4, -25.0, 22.5],
     [23.4, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -25.0, 22.5],
     [-0.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [-0.0, -25.0, 25.0],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[7.5],
     [7.5, -25.0],
     [7.5, -25.0, 22.5],
     [7.5, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.8000000000000007],
     [23.4, -25.0],
     [23.4, -25.0, 22.5],
     [23.4, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -25.0, 22.5],
     [-0.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [-0.0, -25.0, 25.0],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[7.5],
     [7.5, -25.0],
     [7.5, -25.0, 22.5],
     [7.5, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.8000000000000007],
     [23.4, -25.0],
     [23.4, -25.0, 22.5],
     [23.4, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -25.0, 22.5],
     [-0.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [2.5, -25.0, 22.5],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[15.0],
     [15.0, -25.0],
     [15.0, -25.0, 22.5],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-1.6000000000000025],
     [23.4, -25.0],
     [23.4, -25.0, 22.5],
     [23.4, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -25.0, 22.5],
     [-0.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [7.8125, -36.5625, 28.75],
     [25.0, -36.875, 31.25, -17.5, 9.375, 1.875, -13.125]],
    [[10.3125],
     [15.625, -33.4375],
     [15.625, -36.875, 28.75],
     [15.625, -36.875, 31.25, -17.5, 9.375, 1.875, -10.3125]],
    [[-1.2750000000000006],
     [35.49999999999999, -37.775],
     [35.49999999999999, -36.875, 33.2],
     [35.49999999999999, -36.875, 31.25, -17.5, 9.375, 1.875, -11.525]],
    [[-0.0],
     [6.25, -31.25],
     [6.25, -36.875, 28.125],
     [6.25, -36.875, 31.25, -17.5, 9.375, 1.875, -9.375]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [1.25, -25.0, 23.75],
     [15.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[7.5],
     [7.5, -25.0],
     [7.5, -25.0, 22.5],
     [7.5, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.8000000000000007],
     [23.4, -25.0],
     [23.4, -25.0, 22.5],
     [23.4, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
    [[-0.0],
     [-0.0, -25.0],
     [-0.0, -25.0, 22.5],
     [-0.0, -25.0, 22.5, -12.5, 7.5, -0.0, -7.5]],
   ],
  ],
  [
   [
    [[-0.0],
     [50.0, -50.0],
     [35.0, -32.5, -2.5],
     [28.75, -40.0, 22.5, -11.25, -0.0, 3.75, -3.75]],
    [[7.5],
     [26.25, -17.5],
     [28.75, -36.25, 5.0],
     [28.75, -40.0, 22.5, -11.25, -0.0, 11.25, -7.5]],
    [[-0.30000000000000027],
     [0.8000000000000007, -13.6],
     [24.55, -43.900000000000006, 20.3],
     [24.55, -40.0, 22.5, -11.25, -0.0, 3.75, -4.8500000000000005]],
    [[-0.0],
     [25.0, -0.0],
     [36.25, -33.75, -0.0],
     [36.25, -40.0, 22.5, -11.25, -0.0, 7.5, -0.0]],
   ],
   [
    [[-0.0],
     [83.33333333333333, -83.33333333333333],
     [45.0, -32.5, -12.5],
     [36.666666666666664, -58.33333333333333, 31.666666666666664, -11.25, -3.75, 3.75, 1.25]],
    [[7.5],
     [26.25, -17.5],
     [37.916666666666664, -45.41666666666666, 5.0],
     [40.41666666666666, -58.33333333333333, 31.666666666666664, -11.25, -3.75, 12.5, -7.5]],
    [[-0.30000000000000027],
     [-11.43333333333333, -5.533333333333334],
     [30.900000000000002, -43.900000000000006, -1.0999999999999992],
     [28.3, -58.33333333333333, 31.666666666666664, -11.25, -3.75, 3.75, -1.1000000000000003]],
    [[-0.0],
     [25.0, -0.0],
     [43.75, -41.25, -0.0],
     [47.91666666666666, -58.33333333333333, 31.666666666666664, -11.25, -3.75, 8.75, -0.0]],
   ],
   [
    [[-0.0],
     [16.666666666666664, -16.666666666666664],
     [21.522289852376773, -19.018554881822432, -2.5037349705543375],
     [16.48873299270655, -23.721062580034918, 17.64100668574712, -9.191546470660562, -2.9629909636952334e-11, 4.090909972457841, -5.308040600186404]],
    [[6.249997037037258],
     [20.5732971619409, -10.60616653420641],
     [16.48873299270655, -22.704864411091084, 4.933262046119021],
     [16.48873299270655, -23.721062580034918, 17.64100668574712, -9.191546470660562, -2.9629909636952334e-11, 6.250000000005926, -2.499999999999999]],
    [[-0.533167093949587],
     [14.375477407143661, -20.462836209315665],
     [17.78317368107027, -18.22507928892613, 11.292911429871259],
     [17.78317368107027, -23.721062580034918, 17.64100668574712, -9.191546470660562, -2.9629909636952334e-11, 5.053836919632989, -6.134094986211891]],
    [[-0.0],
     [24.99999999999952, 6.394884621840902e-13],
     [22.77160236497222, -20.27160236497118, -8.770761894538737e-13],
     [22.77160236497222, -23.721062580034918, 17.64100668574712, -9.191546470660562, -2.9629909636952334e-11, 7.499999999982223, 2.3703816687259405e-11]],
   ],
   [
    [[-0.0],
     [15.39388458295328, -15.39388458295328],
     [24.574463192778307, -11.375993319120132, -13.198469873658173],
     [14.810288321261668, -16.710038082114174, 12.53856575542119, -6.309427989316303, -3.77782160381559, 4.694077746547371, -5.245644147984163]],
    [[5.4421248379780955],
     [24.254966068276165, -15.23679845758902],
     [14.822541384777418, -22.041556848335777, 4.954548590929623],
     [13.23744031984009, -16.710038082114174, 12.53856575542119, -6.309427989316303, -3.7913843562352643, 10.029877341278475, -4.9932704829925845]],
    [[-0.47786600161835],
     [15.733006516595752, -25.300410893638254],
     [16.054940787829054, -13.474115727110204, 14.677848440713614],
     [17.055015652625166, -17.639905879632398, 12.53856575542119, -6.309427989316303, -3.7853955249880715, 6.569558717538438, -3.8665010407005145]],
    [[-0.0],
     [24.999999999999297, 8.615330671091215e-13],
     [20.33935634292013, -17.83935634291899, -1.049160758270773e-12],
     [17.577033679706453, -13.786059961059323, 12.53856575542119, -6.309427989316303, -3.8574478665905123, 8.837336381807683, 3.188616037874681e-11]],
   ],
   [
    [[-0.0],
     [13.333333333333332, -13.333333333333332],
     [22.75111564358694, -7.468078034933782, -15.283037608653153],
     [15.948975881898697, -11.579407074329142, 5.7330265572430745, -2.8258949948382694, -4.27373738372089, 6.609971397206942, -9.61293438346041]],
    [[0.41982544707795055],
     [17.393108630547925, -5.596684384686659],
     [14.196384990131628, -17.19926164260901, 2.8617609147984466],
     [13.962035244318667, -11.579407074329142, 5.7330265572430745, -2.8258949948382694, -4.33692526073221, 7.598391260766569, -2.1404245224594294]],
    [[-0.7429580032992078],
     [14.441031430160937, -20.746740577152696],
     [13.728017652548491, -10.86944118778431, 11.004791204867567],
     [13.964141808807744, -11.731725030786377, 5.7330265572430745, -2.8258949948382694, -4.3149639157055555, 7.599440929612413, -4.303506554398131]],
    [[-0.0],
     [25.0, -0.0],
     [19.19966651234601, -16.69966651234601, -0.0],
     [19.274392579136517, -11.832161283976609, 5.7330265572430745, -2.8258949948382694, -4.431313065033591, 9.081950207468878, -0.0]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [25.0, -21.25, -3.75],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -15.0]],
    [[3.75],
     [25.0, -8.75],
     [25.0, -22.5, 2.5],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -3.75]],
    [[-1.0999999999999988],
     [25.0, -26.099999999999998],
     [25.0, -22.5, 20.3],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -8.6]],
    [[-0.0],
     [25.0, -0.0],
     [25.0, -22.5, -0.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -0.0]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [25.0, -20.249999999999996, -4.750000000000001],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -15.0]],
    [[3.75],
     [25.0, -8.75],
     [25.0, -22.5, 2.5],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -3.75]],
    [[-1.0999999999999988],
     [25.0, -25.164625850340137],
     [25.0, -22.5, 20.3],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -7.90672268907563]],
    [[-0.0],
     [25.0, -0.0],
     [25.0, -22.5, -0.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -0.0]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [25.0, -20.0, -5.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -15.0]],
    [[3.75],
     [25.0, -8.75],
     [25.0, -22.5, 2.5],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -3.75]],
    [[-1.0999999999999988],
     [25.0, -25.0],
     [25.0, -22.5, 20.3],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -7.5]],
    [[-0.0],
     [25.0, -0.0],
     [25.0, -22.5, -0.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -0.0]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [25.0, -20.0, -5.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -15.0]],
    [[3.75],
     [25.0, -8.75],
     [25.0, -22.5, 2.5],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -3.75]],
    [[-1.0999999999999988],
     [25.0, -25.0],
     [25.0, -22.5, 20.3],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -7.5]],
    [[-0.0],
     [25.0, -0.0],
     [25.0, -22.5, -0.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -0.0]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [25.0, -22.5, -2.5],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -15.0]],
    [[7.5],
     [25.0, -17.5],
     [25.0, -22.5, 5.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -7.5]],
    [[-2.1999999999999975],
     [25.0, -27.199999999999996],
     [25.0, -22.5, 20.3],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -9.7]],
    [[-0.0],
     [25.0, -0.0],
     [25.0, -22.5, -0.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -0.0]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [31.5625, -32.8125, 1.25],
     [35.0, -34.375, 21.25, -12.5, 1.875, 9.375, -20.625]],
    [[6.5625],
     [33.125, -17.1875],
     [33.125, -34.375, 8.75],
     [33.125, -34.375, 21.25, -12.5, 1.875, 9.375, -6.5625]],
    [[-1.5749999999999975],
     [37.099999999999994, -38.875],
     [37.099999999999994, -34.375, 31.0],
     [37.099999999999994, -34.375, 21.25, -12.5, 1.875, 9.375, -12.624999999999998]],
    [[-0.0],
     [31.25, -6.25],
     [31.25, -34.375, 5.625],
     [31.25, -34.375, 21.25, -12.5, 1.875, 9.375, -1.875]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [25.0, -21.25, -3.75],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -15.0]],
    [[3.75],
     [25.0, -8.75],
     [25.0, -22.5, 2.5],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -3.75]],
    [[-1.0999999999999988],
     [25.0, -26.099999999999998],
     [25.0, -22.5, 20.3],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -8.6]],
    [[-0.0],
     [25.0, -0.0],
     [25.0, -22.5, -0.0],
     [25.0, -22.5, 12.5, -7.5, -0.0, 7.5, -0.0]],
   ],
  ],
  [
   [
    [[-0.0],
     [75.0, -75.0],
     [21.25, -29.21875, 7.96875],
     [32.5, -40.078125, 24.0625, -8.984375, 3.046875, 2.578125, -13.125]],
    [[9.609375],
     [22.265625, -24.921875],
     [24.765625, -37.5, 14.921875],
     [24.765625, -40.078125, 24.0625, -8.984375, 3.046875, 7.734375, -14.296875]],
    [[-0.26449999999999974],
     [30.444499999999994, -51.708999999999996],
     [33.71162499999999, -46.349625, 14.124749999999999],
     [33.71162499999999, -45.160125, 24.0625, -8.984375, 3.046875, 2.578125, -12.62075]],
    [[-0.0],
     [15.625, -21.875],
     [21.953125, -30.3125, 10.546875],
     [21.953125, -35.390625, 24.0625, -8.984375, 3.046875, 5.15625, -6.09375]],
   ],
   [
    [[-0.0],
     [125.0, -125.0],
     [15.9375, -19.0625, 3.125],
     [44.244791666666664, -52.994791666666664, 23.489583333333332, -5.520833333333332, 0.46875, -0.46875, -9.21875]],
    [[8.90625],
     [9.661458333333332, -10.963541666666664],
     [23.151041666666668, -36.119791666666664, 11.197916666666664],
     [24.869791666666668, -44.088541666666664, 23.489583333333332, -5.520833333333332, 0.46875, 4.609375, -12.890625]],
    [[-0.30950000000000033],
     [29.912999999999997, -67.64566666666667],
     [66.92683333333332, -52.928458333333325, -11.176875],
     [66.13383333333333, -66.00079166666666, 23.489583333333332, -5.520833333333332, 0.46875, -0.46875, -10.123291666666667]],
    [[-0.0],
     [15.625, -21.875],
     [26.171875, -31.015625, 7.03125],
     [29.557291666666668, -43.151041666666664, 23.489583333333332, -5.520833333333332, 0.46875, 2.96875, -4.0625]],
   ],
   [
    [[-0.0],
     [25.0, -25.0],
     [14.714050305308888, -29.132146116274622, 14.41809581096574],
     [25.80081041368622, -33.86194687949505, 24.679598546872235, -9.112219525955402, 3.871014092411731, 2.6857084311310464, -14.062965078650784]],
    [[7.344493754594545],
     [22.822283336011477, -26.872036432433177],
     [19.983702343220788, -36.04485955842677, 20.755243720083058],
     [19.983702343220788, -33.86194687949505, 24.679598546872235, -9.112219525955402, 3.871014092411731, 4.296874999962997, -6.683551304130947]],
    [[-0.47985416739680264],
     [27.44730947465361, -29.221913923183173],
     [27.10963501377251, -26.406046699986348, 17.27784574494227],
     [27.10963501377251, -28.334327618768693, 24.679598546872235, -9.112219525955402, 3.871014092411731, 3.295544109750944, -10.02175450597947]],
    [[-0.0],
     [15.624999999997078, -21.874999999996664],
     [15.41116765801958, -30.255085342730837, 17.031417684712178],
     [15.41116765801958, -30.16206077135468, 24.679598546872235, -9.112219525955402, 3.871014092411731, 5.156249999890052, -6.0937499998939115]],
   ],
   [
    [[-0.0],
     [23.0908268269222, -23.0908268269222],
     [5.651127289287397, -16.919099156473084, 11.267971867185688],
     [19.29629612059628, -25.837455107890648, 22.333188686485, -6.346709884963411, 1.7247750153060792, -0.09122620619672592, -11.078868623336575]],
    [[6.434006134698082],
     [10.250207186910872, -12.664765663635356],
     [11.31894556488219, -29.44221386895747, 19.140327807137304],
     [10.306331832521254, -26.001711552326817, 22.333188686485, -6.346709884963411, 1.7135480353218406, 3.47824069591305, -4.261444516851991]],
    [[-0.49216148447367436],
     [29.531845390461402, -29.957436612852113],
     [25.227418612457114, -20.7535353679463, 21.531930266497426],
     [24.07819271998088, -20.90357648664132, 21.35888894315098, -6.346709884963411, 1.718754354683194, 1.3580775807290812, -5.402536374700586]],
    [[-0.0],
     [15.624999999995852, -21.874999999995428],
     [13.446530475114562, -27.10464585863012, 15.84561538351604],
     [11.008162880862523, -25.772885281157194, 24.23798597706532, -6.346709884963411, 1.6681293030864501, 2.8874691157823307, -3.932152110682011]],
   ],
   [
    [[-0.0],
     [20.0, -20.0],
     [1.1619564824564539, -12.85557204562616, 11.693615563169706],
     [12.52141316015956, -18.70035737402422, 20.476748168184137, -6.56123095673921, 2.5450519718165165, 0.9598316354984227, -11.241456604895205]],
    [[2.78234953738537],
     [6.04390655264768, -9.679472957756165],
     [7.114154344438679, -21.938574739248477, 17.78832905170682],
     [6.866673546626165, -19.296168605899425, 20.476748168184137, -6.56123095673921, 2.4855764294230074, 1.5632881428150291, -3.2229799797165493]],
    [[-0.7648744352335124],
     [24.433606543043716, -25.17073104791772],
     [18.518910066574477, -17.830659988664785, 20.739305915984716],
     [18.271095980824516, -17.98685311403757, 20.421065433661187, -6.56123095673921, 2.50548811134422, 1.7354786715589643, -5.131639412320346]],
    [[-0.0],
     [15.625, -21.875],
     [11.880740428181946, -26.337162200809114, 16.643921772627166],
     [11.88031376387437, -23.362646680509176, 20.407182835604484, -6.56123095673921, 2.4206848139658077, 2.5909764928620165, -3.6252802690582957]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.6640625, -33.1640625, 17.5],
     [21.25, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -11.71875]],
    [[4.8046875],
     [17.03125, -23.7890625],
     [17.03125, -34.53125, 22.8125],
     [17.03125, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.6953125]],
    [[-1.2067499999999987],
     [33.29199999999999, -38.90525],
     [33.29199999999999, -34.53125, 31.396],
     [33.29199999999999, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -4.19275]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.34375]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.6265625, -32.1265625, 16.499999999999996],
     [21.25, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -11.71875]],
    [[4.8046875],
     [17.03125, -23.7890625],
     [17.03125, -34.53125, 22.8125],
     [17.03125, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.6953125]],
    [[-1.2067499999999987],
     [33.29199999999999, -37.70645985469017],
     [33.29199999999999, -34.53125, 31.396],
     [33.29199999999999, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -3.906656592048584]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.34375]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.625, -31.875, 16.25],
     [21.25, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -11.71875]],
    [[4.8046875],
     [17.03125, -23.7890625],
     [17.03125, -34.53125, 22.8125],
     [17.03125, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.6953125]],
    [[-1.2067499999999987],
     [33.29199999999999, -37.5],
     [33.29199999999999, -34.53125, 31.396],
     [33.29199999999999, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -3.75]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.34375]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.625, -31.875, 16.25],
     [21.25, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -11.71875]],
    [[4.8046875],
     [17.03125, -23.7890625],
     [17.03125, -34.53125, 22.8125],
     [17.03125, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.6953125]],
    [[-1.2067499999999987],
     [33.29199999999999, -37.5],
     [33.29199999999999, -34.53125, 31.396],
     [33.29199999999999, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -3.75]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.34375]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.78125, -34.53125, 18.75],
     [21.25, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -11.71875]],
    [[11.71875],
     [21.25, -29.53125],
     [21.25, -34.53125, 24.21875],
     [21.25, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -3.75]],
    [[-2.6270000000000002],
     [33.29199999999999, -40.371],
     [33.29199999999999, -34.53125, 31.396],
     [33.29199999999999, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -4.696]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 26.5625, -5.3125, 2.34375, 1.40625, -2.34375]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.9765625, -33.1640625, 17.1875],
     [25.0, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -19.21875]],
    [[7.6171875],
     [18.90625, -23.7890625],
     [18.90625, -34.53125, 23.75],
     [18.90625, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -8.3203125]],
    [[-1.5892499999999987],
     [35.163999999999994, -38.90525],
     [35.163999999999994, -34.53125, 33.629],
     [35.163999999999994, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -12.24275]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -6.09375]],
   ],
   [
    [[-0.0],
     [37.5, -37.5],
     [15.9765625, -33.1640625, 17.1875],
     [25.0, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -19.21875]],
    [[4.8046875],
     [18.90625, -23.7890625],
     [18.90625, -34.53125, 23.75],
     [18.90625, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -8.3203125]],
    [[-1.1142499999999989],
     [35.163999999999994, -38.90525],
     [35.163999999999994, -34.53125, 33.629],
     [35.163999999999994, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -12.24275]],
    [[-0.0],
     [15.625, -21.875],
     [15.625, -34.53125, 21.09375],
     [15.625, -34.53125, 31.25, -13.75, 6.09375, 5.15625, -6.09375]],
   ],
  ],
  ]

/-- `rhs` against `rhs_model` (the error relative to `1 + |want|`, at most `1e-13`) for the three
laws, the twelve schemes, the four boundaries (the ghost values at the spacing `h = 0.1`) and
`n = 1, 2, 3, 7`; `rhsInPlace` into a nonzero buffer bitwise `rhs`; `n = 0`. -/
def testRhs : IO Unit := do
  let h : Float := 0.1
  for (law, li) in rhsLaws.zipIdx do
    for (scheme, mi) in rhsSchemes.zipIdx do
      for (bc, bi) in applyBcs.zipIdx do
        for (n, si) in reconstructSizes.zipIdx do
          let name := s!"law {li} scheme {mi} bc {bi} n = {n}"
          let u := applyData n
          let want := (((((rhsRef[li]!)[mi]!)[bi]!)[si]!))
          expect s!"rhsRef {name}" (want.length == n)
          let r := rhs law scheme bc h u
          let e := relError (entries r) want
          expect s!"rhs {name}" (e ≤ 1e-13) s!"relative error {e}"
          let r' := rhsInPlace law scheme bc h u (Tensor.ofFn fun _ => (7 : Float))
          expect s!"rhsInPlace = rhs {name}"
            ((List.finRange n).all fun i => (r.get i).toBits == (r'.get i).toBits)
          expect s!"rhs {name} finite" ((entries r).all fun x => !x.isNaN && !x.isInf)
  -- no cell at all
  for law in rhsLaws do
    for scheme in rhsSchemes do
      for bc in applyBcs do
        expect "rhs n = 0" ((entries (rhs law scheme bc h (applyData 0))).isEmpty)

/-- The initial data `sin (2 π xᵢ)`, `xᵢ = i / n`, of the advection tests. -/
def advectionData (n : ℕ) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => Float.sin (6.283185307179586 * i.val.toFloat * (1 / n.toFloat))

/-- Linear advection of `advectionData n` to `t1` with `scheme` and SSP-RK3 in `steps` fixed steps. -/
def advectionRun (scheme : Scheme Float) (n steps : ℕ) (t1 : Float) : Float^[n] :=
  let h : Float := 1 / n.toFloat
  (ODE.solveFixedFinalInPlace (fun _ x dx => rhsInPlace advectionLaw scheme .periodic h x dx)
    0 t1 (advectionData n) steps (.custom sspRK3 3)).x

/-- The steps `⌈t1 / τ⌉` for `τ = 0.5 h` (the Courant number `0.5`). -/
def advectionCflSteps (n : ℕ) (t1 : Float) : ℕ :=
  (t1 / cflStep advectionLaw (advectionData n) (1 / n.toFloat) 0.5).ceil.toUInt64.toNat

/-- The steps `⌈t1 / τ⌉` for `τ = (0.5 / 32) (32 / n)^(5/3)`, the time step that makes the third-order
time error `O(τ³) = O(h⁵)` as small as the fifth-order space error. -/
def advectionFineSteps (n : ℕ) (t1 : Float) : ℕ :=
  (t1 / ((0.5 / 32) * Float.pow (32 / n.toFloat) (5 / 3))).ceil.toUInt64.toNat

/-- The maximum and the `L¹` norm (`h ∑ |uᵢ - vᵢ|`) of the difference of two grids of spacing `h`. -/
def diffNorms {n : ℕ} (u v : Float^[n]) (h : Float) : Float × Float :=
  (List.finRange n).foldl (fun (m, l) i =>
    let d := (u.get i - v.get i).abs
    (max m d, l + h * d)) (0, 0)

/-- The observed orders `log₂ (e_N / e_{2N})` of consecutive errors. -/
def orders (errs : List Float) : List Float :=
  (errs.zip errs.tail).map fun (a, b) => Float.log (a / b) / Float.log 2

/-- `advectionWENO 32 0.25` (`n = 32`, `16` steps): `ssprk3_model` of `reference/plan_values.py`. -/
def advWenoRef : List Float :=
  [-0.9999499101227305, -0.9807210373214468, -0.923773924540725, -0.8313526274070615, -0.707006917931029, -0.555495753055467, -0.382633916193611, -0.19506495754842562, 1.1383258877867286e-06, 0.1950661030665176, 0.3826344689797322, 0.5555011223697115, 0.7070177703867971, 0.831352863187381, 0.923745872164222, 0.9806834870728939, 0.9999499101227304, 0.980721037321447, 0.9237739245407252, 0.8313526274070616, 0.7070069179310289, 0.5554957530554666, 0.3826339161936109, 0.19506495754842543, -1.138325887897751e-06, -0.19506610306651737, -0.3826344689797319, -0.5555011223697113, -0.7070177703867971, -0.8313528631873808, -0.9237458721642217, -0.9806834870728939]

/-- `burgersMUSCL 32 1 0 0.5` (`n = 32`, `16` steps): `ssprk3_model` of `reference/plan_values.py`. -/
def burgersMusclRef : List Float :=
  [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.999999999999989, 0.9999999972279277, 0.9999987764528253, 0.9999482316599977, 0.9988128184853433, 0.9807020538102735, 0.800078252540698, 0.21760570515735214, 0.0028539727784933962, 1.918871004810339e-07, 1.8193480985658805e-16, 8.748873883248149e-36, 1.5759920148098525e-77, 4.158837918088396e-166, 0.0, 0.0, 0.0, 0.0, 0.0]

/-- Linear advection to `t1 = 1` (one period: the exact solution is the initial data) on
`n = 32, …, 512`: the max and `L¹` errors and the measured orders of WENO5 (the example
`advectionWENO`, Courant number `0.5`, and the time step `τ ∝ h^(5/3)`) and MUSCL-minmod
(Courant number `0.5`); `∑ uᵢ` conserved to rounding; agreement with the NumPy model
`ssprk3_model` on `n = 32`. -/
def testAdvection : IO Unit := do
  let ns : List ℕ := [32, 64, 128, 256, 512]
  let rows (name : String) (run : (n : ℕ) → Float^[n]) : IO (List Float × List Float) := do
    let mut mx : List Float := []
    let mut l1 : List Float := []
    for n in ns do
      let u := run n
      let (m, l) := diffNorms u (advectionData n) (1 / n.toFloat)
      mx := mx ++ [m]
      l1 := l1 ++ [l]
    IO.println s!"{name}: max {mx.map sci}\n  orders {(orders mx).map sci}\n  L1 {l1.map sci}\n  orders {(orders l1).map sci}"
    return (mx, l1)
  let (wm, wl) ← rows "advectionWENO (tau = 0.5 h)" fun n => (Examples.advectionWENO n 1).x
  let (fm, fl) ← rows "WENO5 (tau ~ h^(5/3))" fun n =>
    advectionRun .weno n (advectionFineSteps n 1) 1
  let (mm, ml) ← rows "MUSCL-minmod (tau = 0.5 h)" fun n =>
    advectionRun (.muscl .minmod .rusanov) n (advectionCflSteps n 1) 1
  -- the bands are taken from the measurements (Findings of Phase 6)
  let inBand (name : String) (xs : List Float) (lo hi : Float) : IO Unit :=
    for x in xs do
      expect s!"advection {name} ({sci x} in [{lo}, {hi}])" (lo ≤ x && x ≤ hi)
  -- WENO5 with `τ = 0.5 h`: the third-order time error dominates
  inBand "WENO5 tau = 0.5 h max order" (orders wm).tail 2.9 3.3
  inBand "WENO5 tau = 0.5 h L1 order" (orders wl).tail 2.9 3.3
  -- WENO5 with `τ ∝ h^(5/3)`: the spatial order 5
  inBand "WENO5 fine max order" (orders fm) 4.7 5.3
  inBand "WENO5 fine L1 order" (orders fl) 4.7 5.3
  expect "advection WENO5 fine error at n = 512" (fm.getLast! ≤ 1e-9) s!"{sci fm.getLast!}"
  -- MUSCL-minmod: second order in `L¹`, less in the max norm (clipping at the extrema)
  inBand "MUSCL L1 order" (orders ml).tail 1.7 2.05
  inBand "MUSCL max order" (orders mm) 1.1 1.5
  expect "advection MUSCL L1 order grows towards 2"
    ((orders ml).getLast! > (orders ml).head!)
  -- conservation
  let sumOf {n : ℕ} (u : Float^[n]) : Float := (entries u).foldl (· + ·) 0
  for (name, u, u0) in [("WENO5", advectionRun .weno 64 (advectionCflSteps 64 1) 1, advectionData 64),
      ("MUSCL", advectionRun (.muscl .minmod .rusanov) 64 (advectionCflSteps 64 1) 1,
        advectionData 64)] do
    IO.println s!"{name} |sum u - sum u0| = {sci (sumOf u - sumOf u0).abs}"
    expectNear s!"advection {name} conserves the sum" (sumOf u) (sumOf u0) 1e-12
  -- the NumPy model
  let w := (Examples.advectionWENO 32 0.25).x
  let eW := relError (entries w) advWenoRef
  IO.println s!"advectionWENO 32 0.25 against ssprk3_model: {sci eW}"
  expect "advectionWENO against ssprk3_model" (eW ≤ 1e-12) s!"relative error {eW}"
  let b := (Examples.burgersMUSCL 32 1 0 0.5).x
  let eB := relError (entries b) burgersMusclRef
  IO.println s!"burgersMUSCL 32 1 0 0.5 against ssprk3_model: {sci eB}"
  expect "burgersMUSCL against ssprk3_model" (eB ≤ 1e-12) s!"relative error {eB}"

/-- `MUSCL-minmod, shock uL = 1, uR = 0`: `ssprk3_model` of `reference/plan_values.py` (`n = 32`, `t1 = 0.5`, 16 steps). -/
def burgersShockMusclRef : List Float :=
  [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.999999999999989, 0.9999999972279277, 0.9999987764528253, 0.9999482316599977, 0.9988128184853433, 0.9807020538102735, 0.800078252540698, 0.21760570515735214, 0.0028539727784933962, 1.918871004810339e-07, 1.8193480985658805e-16, 8.748873883248149e-36, 1.5759920148098525e-77, 4.158837918088396e-166, 0.0, 0.0, 0.0, 0.0, 0.0]

/-- `WENO5, shock uL = 1, uR = 0`: `ssprk3_model` of `reference/plan_values.py` (`n = 32`, `t1 = 0.5`, 16 steps). -/
def burgersShockWenoRef : List Float :=
  [0.9999999495618211, 1.0000000029821607, 0.9999999699451412, 1.0000000085184932, 1.00000006194319, 0.9999997552172768, 1.000000590717983, 0.9999989369734226, 1.0000013859878152, 0.9999991153543688, 0.9999985300741496, 1.0000064090160268, 0.9999872776827359, 1.0000149020003908, 0.9999979962823053, 0.9999643666153694, 1.0001097090713018, 0.9996573160469648, 0.9870606596978082, 0.793783548385357, 0.19731023127323655, 0.020299655352638807, 0.0018028438027619105, 2.321813305987103e-05, -2.981044894926397e-05, 1.210229164077851e-05, 2.4324391135815352e-06, -1.407955152014942e-06, 6.75821386206936e-08, 1.4564636108393005e-07, -3.075119976050749e-08, -1.0050828352935812e-08]

/-- `MUSCL-minmod, rarefaction uL = 0, uR = 1`: `ssprk3_model` of `reference/plan_values.py` (`n = 32`, `t1 = 0.5`, 16 steps). -/
def burgersRarefMusclRef : List Float :=
  [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.848700178510507e-234, 3.0520693503725656e-116, 2.0236431895537286e-57, 3.387414030543955e-28, 9.457067924615505e-14, 1.06254102417103e-06, 0.002241881352612405, 0.053884392524015355, 0.13617947327065952, 0.23513818298413036, 0.343531468866556, 0.45812707308417044, 0.5763263991257888, 0.687110571300892, 0.7847402003325937, 0.8646966787718455, 0.9235861610404335, 0.9616441988395039, 0.9829498030227737, 0.9932688846247342, 0.997623931886855, 0.9992444142404253, 0.9997793727452489, 0.9999510386566317]

/-- `WENO5, rarefaction uL = 0, uR = 1`: `ssprk3_model` of `reference/plan_values.py` (`n = 32`, `t1 = 0.5`, 16 steps). -/
def burgersRarefWenoRef : List Float :=
  [6.48167300524926e-09, 1.2381489786176657e-09, -4.990744189715201e-08, 1.4139173916006497e-08, 4.036975631181856e-07, -2.2318667094340462e-07, -2.844860910390581e-06, 2.1257496378707945e-06, 2.041018935838338e-05, -1.8105478043949993e-06, -9.314786336125104e-05, 6.748456460180999e-05, 0.0014897378063608812, 0.006649090342794823, 0.022352829619749767, 0.06241768544435583, 0.13458841765756122, 0.229747227883838, 0.33625744961933846, 0.44677905052941397, 0.557404594739835, 0.6657582064226666, 0.7690640148159527, 0.8619972744740165, 0.935685169735862, 0.9784418544285227, 0.9934426364950967, 0.9982184502106266, 0.9996551316915044, 1.0000265879378492, 1.0000422127694206, 1.0000005069859144]

/-- The cell-centre data of the Riemann problem `uL` (`x < 0`), `uR` on `[-1, 1]` with `n` cells. -/
def burgersData (n : ℕ) (uL uR : Float) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    if -1 + (i.val.toFloat + 0.5) * (2 / n.toFloat) < 0 then uL else uR

/-- The exact solution of Burgers' Riemann problem at time `t > 0` and the point `x`: the shock
(`uL > uR`, speed `(uL + uR) / 2`) or the rarefaction fan (`uL < uR`, `u = x / t`). -/
def burgersExact (uL uR t x : Float) : Float :=
  if uL > uR then (if x < (uL + uR) / 2 * t then uL else uR)
  else if x / t ≤ uL then uL else if x / t ≥ uR then uR else x / t

/-- `n` fixed steps of `scheme` and SSP-RK3 at the Courant number `0.5` of the data `u0` on the
grid of spacing `h` with the boundary `bc`: the final state. -/
def burgersRun {n : ℕ} (scheme : Scheme Float) (bc : Boundary Float) (h t1 : Float)
    (u0 : Float^[n]) : Float^[n] :=
  let steps : ℕ := (t1 / cflStep burgersLaw u0 h 0.5).ceil.toUInt64.toNat
  (ODE.solveFixedFinalInPlace (fun _ x dx => rhsInPlace burgersLaw scheme bc h x dx)
    0 t1 u0 steps (.custom sspRK3 3)).x

/-- The final state of the Riemann problem `uL`, `uR` on `n` cells by `scheme` (outflow
boundaries). -/
def burgersRiemann (scheme : Scheme Float) (n : ℕ) (uL uR t1 : Float) : Float^[n] :=
  burgersRun scheme .oneSided (2 / n.toFloat) t1 (burgersData n uL uR)

/-- `h ∑ |uᵢ - exact(xᵢ)|` at the cell centres `xᵢ`. -/
def burgersL1 {n : ℕ} (u : Float^[n]) (uL uR t1 : Float) : Float :=
  (2 / n.toFloat) * (List.finRange n).foldl (fun a i =>
    a + (u.get i - burgersExact uL uR t1 (-1 + (i.val.toFloat + 0.5) * (2 / n.toFloat))).abs) 0

/-- The total variation of periodic data, `∑ |u_{i+1} - uᵢ|`. -/
def periodicTV {n : ℕ} (u : Float^[n]) : Float :=
  (List.finRange n).foldl (fun a i => a + (u.get (finRotate n i) - u.get i).abs) 0

/-- The data `0.5 + 0.4 sin (2 π x)` on the periodic unit interval (a shock forms at
`t = 1 / (0.4 · 2 π) ≈ 0.4`). -/
def burgersPeriodicData (n : ℕ) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => 0.5 + 0.4 * Float.sin (6.283185307179586 * i.val.toFloat * (1 / n.toFloat))

/-- The square wave `1` on `[0.25, 0.75)`, `0` elsewhere, on the periodic unit interval. -/
def burgersSquareData (n : ℕ) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    if 0.25 ≤ i.val.toFloat * (1 / n.toFloat) ∧ i.val.toFloat * (1 / n.toFloat) < 0.75 then 1 else 0

/-- Largest increase of the total variation over the steps, `max (TV(xs[k+1]) - TV(xs[k]))`, of
`ODE.solveFixed` with `scheme`, periodic boundaries and SSP-RK3 at the Courant number `0.5` of the
data, to `t1`. -/
def maxTVIncrease {n : ℕ} (scheme : Scheme Float) (u0 : Float^[n]) (t1 : Float) : Float × ℕ :=
  let h : Float := 1 / n.toFloat
  let steps : ℕ := (t1 / cflStep burgersLaw u0 h 0.5).ceil.toUInt64.toNat
  let r := ODE.solveFixed (fun _ x => rhs burgersLaw scheme .periodic h x) 0 t1 u0 steps
    (.custom sspRK3 3)
  ((List.range steps).foldl (fun m k => max m (periodicTV r.xs[k + 1]! - periodicTV r.xs[k]!))
    (-1e300), steps)

/-- Burgers' Riemann problems against the exact solutions (shock `1, 0` and rarefaction `0, 1`, `t1 =
0.5` and `1`, `n = 50 … 800`, MUSCL-minmod by `Examples.burgersMUSCL` and WENO5): `L¹` errors and
orders; the NumPy model on `n = 32`; the balance `h ∑ uᵢ` against `t (f uL - f uR)` for outflow
boundaries and conservation for periodic data; the total variation of MUSCL-minmod nonincreasing
at every step, and the same measured for WENO5. -/
def testBurgers : IO Unit := do
  let ns : List ℕ := [50, 100, 200, 400, 800]
  -- `Examples.burgersMUSCL` is the MUSCL run
  for n in [50, 200] do
    let u := (Examples.burgersMUSCL n 1 0 0.5).x
    let v := burgersRiemann (.muscl .minmod .rusanov) n 1 0 0.5
    expect s!"burgersMUSCL = burgersRiemann n = {n}"
      ((List.finRange n).all fun i => (u.get i).toBits == (v.get i).toBits)
  -- L¹ errors against the exact solutions
  for ((name, uL, uR), t1) in [("shock", (1.0, 0.0)), ("rarefaction", (0.0, 1.0))].flatMap
      fun c => [0.5, 1.0].map (c, ·) do
    for (sname, scheme) in [("MUSCL", (.muscl .minmod .rusanov : Scheme Float)),
        ("WENO5", (.weno : Scheme Float))] do
      let errs := ns.map fun n => match n with
        | 50 => burgersL1 (burgersRiemann scheme 50 uL uR t1) uL uR t1
        | 100 => burgersL1 (burgersRiemann scheme 100 uL uR t1) uL uR t1
        | 200 => burgersL1 (burgersRiemann scheme 200 uL uR t1) uL uR t1
        | 400 => burgersL1 (burgersRiemann scheme 400 uL uR t1) uL uR t1
        | _ => burgersL1 (burgersRiemann scheme 800 uL uR t1) uL uR t1
      IO.println s!"{name} t1 = {t1} {sname}: L1 {errs.map sci}\n  orders {(orders errs).map sci}"
      -- first order in `L¹` for both waves (bands from the measurements)
      let os := if name == "shock" then (orders errs).drop 2 else (orders errs).drop 1
      for o in os do
        expect s!"burgers {name} t1 = {t1} {sname} L1 order {sci o}" (0.9 ≤ o && o ≤ 1.05)
      expect s!"burgers {name} t1 = {t1} {sname} error at n = 800" (errs.getLast! ≤ 1.3e-3)

  -- the NumPy model, n = 32, t1 = 0.5
  for (name, uL, uR, scheme, ref) in
      [("shock MUSCL", 1.0, 0.0, (.muscl .minmod .rusanov : Scheme Float), burgersShockMusclRef),
       ("shock WENO5", 1.0, 0.0, (.weno : Scheme Float), burgersShockWenoRef),
       ("rarefaction MUSCL", 0.0, 1.0, (.muscl .minmod .rusanov : Scheme Float),
        burgersRarefMusclRef),
       ("rarefaction WENO5", 0.0, 1.0, (.weno : Scheme Float), burgersRarefWenoRef)] do
    let e := relError (entries (burgersRiemann scheme 32 uL uR 0.5)) ref
    IO.println s!"{name} n = 32 against ssprk3_model: {sci e}"
    expect s!"burgers {name} against ssprk3_model" (e ≤ 1e-12) s!"relative error {e}"
  expect "burgersMUSCL 32 1 0 0.5 is the shock MUSCL run"
    (relError (entries (Examples.burgersMUSCL 32 1 0 0.5).x) burgersShockMusclRef ≤ 1e-12)
  -- the balance `h ∑ uᵢ` for outflow boundaries before the waves reach the ends
  for (name, uL, uR, t1) in [("shock", 1.0, 0.0, 0.5), ("shock", 1.0, 0.0, 1.0),
      ("rarefaction", 0.0, 1.0, 0.5)] do
    for (sname, scheme) in [("MUSCL", (.muscl .minmod .rusanov : Scheme Float)),
        ("WENO5", (.weno : Scheme Float))] do
      let n := 200
      let h : Float := 2 / n.toFloat
      let sumOf (u : Float^[n]) : Float := h * (entries u).foldl (· + ·) 0
      let d := sumOf (burgersRiemann scheme n uL uR t1) - sumOf (burgersData n uL uR) -
        t1 * (burgersLaw.flux uL - burgersLaw.flux uR)
      IO.println s!"balance {name} t1 = {t1} {sname}: {sci d.abs}"
      expect s!"burgers balance {name} t1 = {t1} {sname}" (d.abs ≤ 1e-13) s!"{d}"
  -- conservation for periodic data, past the formation of the shock
  for (sname, scheme) in [("MUSCL", (.muscl .minmod .rusanov : Scheme Float)),
      ("WENO5", (.weno : Scheme Float))] do
    let n := 100
    let h : Float := 1 / n.toFloat
    let sumOf (u : Float^[n]) : Float := h * (entries u).foldl (· + ·) 0
    let u0 := burgersPeriodicData n
    let d := sumOf (burgersRun scheme .periodic h 0.5 u0) - sumOf u0
    IO.println s!"periodic conservation {sname}: {sci d.abs}"
    expect s!"burgers periodic conservation {sname}" (d.abs ≤ 1e-13) s!"{d}"
  -- the total variation of MUSCL-minmod is nonincreasing at every step (a numerical check);
  -- measured for WENO5
  for (dname, u0) in [("sin", burgersPeriodicData 100), ("square", burgersSquareData 100)] do
    let (mm, steps) := maxTVIncrease (.muscl .minmod .rusanov) u0 1
    let (mw, _) := maxTVIncrease (.weno : Scheme Float) u0 1
    IO.println s!"max TV increase over {steps} steps, {dname} data: MUSCL {sci mm}, WENO5 {sci mw}"
    expect s!"burgers TV of MUSCL-minmod nonincreasing ({dname})" (mm ≤ 1e-12) s!"{mm}"
  -- the overshoot at the shock `1, 0` (n = 200, t1 = 1)
  for (sname, scheme) in [("MUSCL", (.muscl .minmod .rusanov : Scheme Float)),
      ("WENO5", (.weno : Scheme Float))] do
    let a := entries (burgersRiemann scheme 200 1 0 1)
    let ovr := a.foldl max (a[0]!) - 1
    let und := -(a.foldl min (a[0]!))
    IO.println s!"shock overshoot {sname}: max u - 1 = {sci ovr}, -min u = {sci und}"
    -- MUSCL-minmod is monotone here, WENO5 oscillates at the `1e-4` level
    let tol : Float := if sname == "MUSCL" then 1e-12 else 1e-3
    expect s!"burgers shock overshoot {sname}" (ovr ≤ tol && und ≤ tol) s!"{ovr}, {und}"

/-- The compact schemes against `compact_model` (`reference/plan_values.py`): the solution `v` of the
system of `applyPeriodic` / `applyClosed` for the data `applyData n` and `h = 0.1`, by
`scipy.linalg.solve_circulant` / `solve_banded`, in the order of `compactSchemes`, periodic
(`compactPeriodicNs`) then closed (`compactClosedNs`; `second4` starts at `n = 5`, its `n = 4`
system is singular). -/
def compactRef : List (List (List (List Float))) :=
  [
   [
    [
     [0.0],
     [0.0, 0.0],
     [22.5, 2.4999999999999973, -25.0],
     [21.160714285714285, -1.0714285714285712, -9.375, 8.571428571428573, -9.910714285714285,
      8.571428571428571, -1.875, -16.071428571428573],
     [14.972962501263435, 0.5955830329166812, -9.855294632930155, 8.82559549880395,
      -10.447087362285636, 10.462753950338598, -8.903928439068766, 10.152959805936456,
      -1.7079107846770658, -10.821316667228192, -0.006822546410162163, 10.848606852868837,
      1.6123951349348062, -9.798187392608062, 7.580354435497459, -5.523230349381758,
      -7.987433037970419]
    ],
    [
     [76.25, -12.5, -18.75, 57.5],
     [87.70833333333334, -18.229166666666668, -7.291666666666666, 17.395833333333332,
      -47.291666666666664],
     [90.6359649122807, -19.69298245614035, -4.364035087719298, 7.149122807017543,
      -9.232456140350875, 7.280701754385964, 2.6096491228070207, -32.71929824561404],
     [90.57250891435564, -19.661254457177822, -4.427491085644356, 7.371218799755248,
      -10.057384113376639, 10.358317653751314, -8.875886501628619, 10.14522835276316,
      -1.7050269094240227, -10.825120715067067, 0.0055097696922853665, 10.803081636297923,
      1.7821636851160203, -10.431736376762005, 9.944781821932002, -14.347390910966002,
      24.944781821932004]
    ]
   ],
   [
    [
     [8.326672684688675e-17],
     [-2.164934898019055e-15, 1.7902346272080645e-15],
     [25.312499999999993, 2.8125, -28.124999999999993],
     [24.196428571428577, -2.271825396825399, -10.505952380952383, 11.081349206349213,
      -12.529761904761907, 10.049603174603176, -1.1607142857142847, -18.859126984126988],
     [16.235389271550822, 0.6877478605719076, -11.840299519933206, 12.124817365894385,
      -14.32581924441661, 14.394307034022118, -12.398768524316424, 12.593665205593819,
      -2.6738937591317002, -10.821983928198705, -0.06848778960550937, 11.027447297015234,
      2.194479231893131, -11.360884992694633, 9.179842412857441, -5.970308912544352,
      -8.977249008557708]
    ],
    [
     [76.25, -12.5, -18.75, 57.5],
     [87.70833333333333, -18.229166666666664, -7.291666666666669, 17.395833333333332,
      -47.291666666666664],
     [91.33680555555554, -20.043402777777775, -3.663194444444448, 8.32465277777778,
      -11.102430555555555, 8.524305555555554, 1.9878472222222232, -31.475694444444446],
     [91.01730786180151, -19.883653930900756, -3.982692138198488, 9.12339701216288,
      -13.179165564956815, 13.955766349374228, -12.229800149832538, 12.525300766790055,
      -2.6377688172042997, -10.861994315177155, 0.015418429402433756, 10.815739026969855,
      2.7456978230213305, -12.802832496033849, 12.954466331746875, -15.852233165873438,
      27.954466331746875]
    ]
   ],
   [
    [
     [0.0],
     [749.9999999999998, -749.9999999999999],
     [366.6666666666666, -633.333333333333, 266.66666666666646],
     [385.25510204081627, -660.1530612244896, 516.2755102040815, -302.60204081632645,
      109.74489795918365, 105.15306122448982, -261.2755102040815, 107.60204081632651],
     [471.9670135701696, -668.9123117614874, 517.1561040447069, -302.64872868558393,
      109.33118281113333, 109.33690057424953, -302.70018855362815, 517.6649849620321,
      -673.9496610666939, 521.8316257049086, -344.3665959823924, 521.8343341190161,
      -673.9767452077696, 517.933117958683, -305.354434379061, 135.611225831927,
      -150.75782394020982]
    ],
    [
     [-2560.416666666646, -360.41666666666845, 464.5833333333335, -85.41666666666715,
      -2010.4166666666608],
     [-2774.430272108822, -340.9608843537434, 484.03911564625855, -299.43027210884344,
      110.26360544217684, 96.79421768707483, -178.20578231292546, -714.7363945578195],
     [-2774.302055984973, -340.9725403650024, 484.02745963499956, -299.3020559849946,
      108.99310021494716, 109.3710538355228, -302.7036385701754, 517.6653318662322,
      -673.9496800921478, 521.8314690552456, -344.3650104603104, 521.8186355478582,
      -673.8213450182727, 516.3948146348714, -290.12680133044273, -15.12680133044271,
      1341.3948146348696]
    ]
   ],
   [
    [
     [-3.469446951953614e-16],
     [-6.071532165918825e-16, 8.673617379884035e-17],
     [24.107142857142854, 2.678571428571428, -26.785714285714285],
     [22.843495934959346, -1.7256097560975618, -10.008130081300814, 9.947154471544717,
      -11.343495934959353, 9.39227642276423, -1.4918699186991873, -17.61382113821138],
     [15.72970008256558, 0.5867434988441457, -10.879956189823845, 10.540888245013116,
      -12.450782404664333, 12.489497548312439, -10.70865386748825, 11.4004597877595,
      -2.153989869487856, -10.88716022279998, -0.027698276734416456, 10.979487811914705,
      1.9016277925742742, -10.651580453828961, 8.464751497966708, -5.758702317171185,
      -8.57463266295165]
    ],
    [
     [76.25, -12.5, -18.749999999999996, 57.499999999999986],
     [76.25, -15.364583333333334, -7.291666666666664, 14.531249999999998, -35.83333333333333],
     [76.25, -15.874397474009506, -5.252410103961974, 8.243542264993868, -10.4205085571287,
      8.019264036546245, 2.161850657530105, -31.666666666666664],
     [76.25, -15.836080403531195, -5.405678385875217, 8.716119467559698, -11.842497617101557,
      12.286650367223269, -10.640781384753787, 11.3770653597338, -2.1438809254699933,
      -10.897462274833817, -0.0034670473061605856, 10.909019099187685, 2.1122922722360955,
      -11.283326673308004, 10.359907749901694, -11.44414360414209, 12.916666666666666]
    ]
   ]
  ]

/-- The sizes of the periodic cases of `compactRef`. -/
def compactPeriodicNs : List ℕ := [1, 2, 3, 8, 17]

/-- The sizes of the closed cases of `compactRef`. -/
def compactClosedNs : List ℕ := [4, 5, 8, 17]

/-- The spacing of `compactRef`. -/
def compactH : Float := 0.1

/-- The user-supplied scheme of the test: the fourth-order member of Lele's family with
`α = 3/10`, `a = 2 (α + 2) / 3`, `b = (4 α - 1) / 3`, offsets `-2, -1, 1, 2` with the weights
`-b/4, -a/2, a/2, b/4`, and the closure `α₀ = 0` with the explicit third-order one-sided
difference `(-11/6, 3, -3/2, 1/3)` on the nodes `0 … 3`. -/
def lele4 : Compact Float 4 :=
  let α : Float := 0.3
  let a : Float := 2 * (α + 2) / 3
  let b : Float := (4 * α - 1) / 3
  { α := α
    rhs := { offsets := #v[-2, -1, 1, 2], weights := ⊞[-b / 4, -a / 2, a / 2, b / 4],
             derivative := 1, order := 4 }
    closure := some
      ⟨0, { offsets := #v[0, 1, 2, 3], weights := ⊞[-11 / 6, 3, -3 / 2, 1 / 3], derivative := 1,
            order := 3 }⟩ }

/-- `applyPeriodic` and `applyClosed` of `c` against `compactRef[si]` (the error relative to
`1 + |want|`, at most `1e-12`). -/
def checkCompact {k : ℕ} (name : String) (c : Compact Float k) (si : ℕ) : IO Unit := do
  for (n, i) in compactPeriodicNs.zipIdx do
    let want := ((compactRef[si]!)[0]!)[i]!
    match c.applyPeriodic compactH (applyData n) with
    | none => throw <| IO.userError s!"test failed: compact {name} periodic n = {n}: none"
    | some v =>
      let e := relError (entries v) want
      expect s!"compact {name} periodic n = {n}" (want.length == n && e ≤ 1e-12)
        s!"relative error {e}"
  let ns := if name == "second4" then compactClosedNs.drop 1 else compactClosedNs
  for (n, i) in ns.zipIdx do
    let want := ((compactRef[si]!)[1]!)[i]!
    match c.applyClosed compactH (applyData n) with
    | none => throw <| IO.userError s!"test failed: compact {name} closed n = {n}: none"
    | some v =>
      let e := relError (entries v) want
      expect s!"compact {name} closed n = {n}" (want.length == n && e ≤ 1e-12)
        s!"relative error {e}"

/-- The maximum error of the periodic compact derivative of `sin (2 π x)` on `n` nodes. -/
def compactSinError {k : ℕ} (c : Compact Float k) (n : ℕ) : Float :=
  let h : Float := 1 / n.toFloat
  let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (6.283185307179586 * i.val.toFloat * h)
  match c.applyPeriodic h u with
  | none => 1.0
  | some v => (List.finRange n).foldl (fun e i =>
      max e ((v.get i - 6.283185307179586 * Float.cos (6.283185307179586 * i.val.toFloat * h)).abs)) 0

/-- The compact schemes: `first4`, `first6`, `second4` and the user scheme `lele4` against
`compact_model`, periodic on `n = 1, 2, 3, 8, 17` and closed on `n = 4, 5, 8, 17` (`second4` from
`n = 5`); `applyClosed` is `none` for `n < 4` and for a scheme without closure;
`Examples.compactDerivative`; the measured orders on `sin (2 π x)`. -/
def testCompact : IO Unit := do
  checkCompact "first4" (Compact.first4 : Compact Float 2) 0
  checkCompact "first6" (Compact.first6 : Compact Float 4) 1
  checkCompact "second4" (Compact.second4 : Compact Float 3) 2
  checkCompact "lele4" lele4 3
  -- `none`: fewer than four nodes, no closure
  for n in [0, 1, 2, 3] do
    expect s!"compact closed n = {n} is none"
      ((Compact.first4 : Compact Float 2).applyClosed compactH (applyData n)).isNone
  let periodicOnly : Compact Float 2 := { (Compact.first4 : Compact Float 2) with closure := none }
  expect "compact no closure is none" (periodicOnly.applyClosed compactH (applyData 8)).isNone
  expect "compact no closure periodic" (periodicOnly.applyPeriodic compactH (applyData 8)).isSome
  -- `n = 0` periodic: nothing to solve
  expect "compact periodic n = 0"
    (match (Compact.first6 : Compact Float 4).applyPeriodic compactH (applyData 0) with
      | some v => (entries v).isEmpty
      | none => true)
  -- the example: sixth order, `n = 64`
  match Examples.compactDerivative 64 with
  | none => throw <| IO.userError "test failed: compactDerivative 64: none"
  | some v =>
    let e := (List.finRange 64).foldl (fun e i =>
      max e ((v.get i - 6.283185307179586 *
        Float.cos (6.283185307179586 * i.val.toFloat / 64)).abs)) 0
    IO.println s!"compactDerivative 64: max error {sci e}"
    expect "compactDerivative 64" (e ≤ 1e-6) s!"max error {e}"
  -- measured orders on `sin (2 π x)`, periodic, `n = 16, 32, 64`
  let e4 := [16, 32, 64].map fun n => compactSinError (Compact.first4 : Compact Float 2) n
  let e6 := [16, 32, 64].map fun n => compactSinError (Compact.first6 : Compact Float 4) n
  IO.println s!"compact first4 errors {e4.map sci}, first6 errors {e6.map sci}"
  let o4 := orders e4
  let o6 := orders e6
  IO.println s!"compact first4 orders {o4}, first6 orders {o6}"
  expect "compact first4 order" (o4.all (· > 3.8)) s!"{o4}"
  expect "compact first6 order" (o6.all (· > 5.8)) s!"{o6}"

/-! ### Accuracy and modified wavenumbers of the compact schemes -/

/-- The sizes of the accuracy tables. -/
def accuracySizesCA : List ℕ := [16, 32, 64, 128, 256, 512]

/-- `2 π`. -/
def twoPiCA : Float := 6.283185307179586

/-- `π`. -/
def piCA : Float := 3.141592653589793

/-- The maximum errors of the periodic compact derivative of `sin (2 π x)` for `first4`, `first6`
(first derivative) and `second4` (second derivative) on `accuracySizesCA` (`CA_PER` of
`reference/plan_values.py`, `compact_model`). -/
def compactPeriodicRef : List (List Float) :=
  [
   [0.0008455085396796846, 5.212188192338374e-05, 3.2464240913299136e-06, 2.0272701650725367e-07,
     1.266772287067397e-08, 7.917133615364946e-10],
   [1.1172929923475294e-05, 1.7222468606803432e-07, 2.681953326089115e-09, 4.192290958826561e-11,
     7.238654120556021e-13, 4.298783551348606e-13],
   [0.003935579197978711, 0.0002448669496359912, 1.5286711366968575e-05, 9.551499147164577e-07,
     5.969123861859771e-08, 3.812537840985897e-09]
  ]

/-- The maximum errors of the non-periodic compact derivative of `exp` and `sin` on `[0, 1]`
(`first4` `exp`, `first4` `sin`, `first6` `exp`, …, `second4` `sin`): over all nodes, then over the
nodes `5 ≤ i ≤ n - 6` (`CA_CLOSED` of `reference/plan_values.py`). -/
def compactClosedRef : List (List (List Float)) :=
  [
   [
    [0.00013559054716916208, 1.588008982889022e-05, 1.9222133267327024e-06,
      2.3647005953364442e-07, 2.9324634276406414e-08, 3.651096758261474e-09],
    [2.503285196908678e-07, 1.9344122748066184e-08, 1.7681793806900714e-09, 2.707127855217095e-10,
      3.693090278034106e-11, 5.089706434091568e-12]
   ],
   [
    [4.281327730670803e-05, 4.967352574825057e-06, 5.982151494166033e-07, 7.33984675260757e-08,
      9.089878627577264e-09, 1.1309089220645774e-09],
    [1.0873074784978343e-07, 6.206783420559248e-09, 6.125232543396919e-10, 8.911982263271057e-11,
      1.1791234655333938e-11, 1.503241975342462e-12]
   ],
   [
    [0.0001402453430330297, 1.645272442285517e-05, 1.9931718155952183e-06, 2.452997822643965e-07,
      3.0425661545763205e-08, 3.7885183878927364e-09],
    [8.182017317004409e-07, 9.623974728256712e-08, 1.1693282786495729e-08, 1.4411223325794253e-09,
      1.7877210822803136e-10, 2.2018831202785805e-11]
   ],
   [
    [4.430913017772209e-05, 5.148787128872456e-06, 6.204589754199574e-07, 7.614963648538975e-08,
      9.431909475665634e-09, 1.1735019622705067e-09],
    [2.5856084384656697e-07, 3.017144245553993e-08, 3.643502610728433e-09, 4.47583081708558e-10,
      5.549538606430815e-11, 6.855627177060342e-12]
   ],
   [
    [0.0005465426238564497, 6.515482873448164e-05, 7.954625859341036e-06, 9.8113798907562e-07,
      1.2220851797195564e-07, 1.2539314919735034e-08],
    [1.5453139390331216e-07, 1.0175268183587605e-08, 6.635443305924582e-10, 5.773603817260664e-11,
      9.526202049414678e-11, 4.244804507891331e-10]
   ],
   [
    [0.00022076161856776633, 2.51167584683909e-05, 2.995401052169333e-06, 3.657334244899779e-07,
      4.518256889463057e-08, 5.613855436070736e-09],
    [5.235460520669477e-08, 3.5094700479021412e-09, 2.2833324120341558e-10,
      1.7594592449654556e-11, 2.4607982318514132e-11, 1.4625722855043932e-10]
   ]
  ]

/-- The maximum error of the periodic compact `m`-th derivative (`m = 1, 2`) of `sin (2 π x)` on
`n` nodes of `[0, 1)`; `1e30` if the solve fails. -/
def compactPeriodicError {k : ℕ} (c : Compact Float k) (m n : ℕ) : Float :=
  let h : Float := 1 / n.toFloat
  let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (twoPiCA * i.val.toFloat * h)
  match c.applyPeriodic h u with
  | none => 1e30
  | some v => (List.finRange n).foldl (fun e i =>
      let x := i.val.toFloat * h
      let want := if m == 1 then twoPiCA * Float.cos (twoPiCA * x)
        else -(twoPiCA * twoPiCA) * Float.sin (twoPiCA * x)
      max e ((v.get i - want).abs)) 0

/-- The maximum errors of the non-periodic compact derivative of `f` (the `m`-th derivative `g`) on
`n` nodes `xᵢ = i / (n - 1)` of `[0, 1]`: over all nodes and over the nodes `5 ≤ i ≤ n - 6`;
`1e30` if the solve fails. -/
def compactClosedError {k : ℕ} (c : Compact Float k) (f g : Float → Float) (n : ℕ) :
    Float × Float :=
  let h : Float := 1 / (n - 1).toFloat
  let u : Float^[n] := Tensor.ofFn fun i : Fin n => f (i.val.toFloat * h)
  match c.applyClosed h u with
  | none => (1e30, 1e30)
  | some v =>
    let d (i : Fin n) : Float := (v.get i - g (i.val.toFloat * h)).abs
    ((List.finRange n).foldl (fun e i => max e (d i)) 0,
     (List.finRange n).foldl (fun e i => if 5 ≤ i.val && i.val + 6 ≤ n then max e (d i) else e) 0)

/-- Fails unless every entry of `errs` is within `1e-6` relative and `absTol` absolute of `ref`. -/
def checkErrorsRef (name : String) (errs ref : List Float) (absTol : Float) : IO Unit :=
  expect s!"compact accuracy {name} against the model"
    (errs.length == ref.length && (errs.zip ref).all fun (e, r) => (e - r).abs ≤ 1e-6 * r + absTol)
    s!"{errs.map sci} against {ref.map sci}"

/-- Fails unless the observed orders `log₂ (eₙ / e₂ₙ)` with `e₂ₙ > floor` lie in `[lo, hi]`. -/
def checkOrderBand (name : String) (errs : List Float) (lo hi floor : Float) : IO Unit := do
  let pairs := (errs.zip errs.tail).filter fun (_, b) => b > floor
  expect s!"compact order {name} has pairs above the floor" (pairs.length ≥ 2)
  for (a, b) in pairs do
    let o := Float.log (a / b) / Float.log 2
    expect s!"compact order {name}" (lo ≤ o && o ≤ hi) s!"order {o} (errors {sci a}, {sci b})"

/-- Orders of the compact schemes on smooth data:

* periodic `sin (2 π x)`, `n = 16 … 512`, `first4`/`first6` (first derivative) and `second4`
  (second derivative): orders 4, 6 until the rounding floor, 4;
* non-periodic `exp` and `sin` on `[0, 1]`, `n = 16 … 512`, max error over all nodes and over the nodes
  `5 ≤ i ≤ n - 6`: the third-order closures limit the global order to 3.

The errors are those of `compact_model` (`reference/plan_values.py`, "Compact schemes: accuracy"). -/
def testCompactOrders : IO Unit := do
  let first4 : Compact Float 2 := Compact.first4
  let first6 : Compact Float 4 := Compact.first6
  let second4 : Compact Float 3 := Compact.second4
  let per := [accuracySizesCA.map (compactPeriodicError first4 1),
              accuracySizesCA.map (compactPeriodicError first6 1),
              accuracySizesCA.map (compactPeriodicError second4 2)]
  let names := ["first4", "first6", "second4"]
  for (errs, i) in per.zipIdx do
    IO.println s!"compact periodic {names[i]!} sin(2πx): errors {errs.map sci}, orders {orders errs}"
    checkErrorsRef s!"periodic {names[i]!}" errs (compactPeriodicRef[i]!) 1e-12
  checkOrderBand "periodic first4" per[0]! 3.8 4.3 0
  checkOrderBand "periodic first6" per[1]! 5.7 6.3 2e-11
  checkOrderBand "periodic second4" per[2]! 3.8 4.3 0
  -- non-periodic
  let fs : List (String × (Float → Float) × (Float → Float) × (Float → Float)) :=
    [("exp", Float.exp, Float.exp, Float.exp), ("sin", Float.sin, Float.cos, fun x => -Float.sin x)]
  let mut idx := 0
  for (name, i) in names.zipIdx do
    for (fname, f, g1, g2) in fs do
      let g := if i == 2 then g2 else g1
      let errs : List (Float × Float) := accuracySizesCA.map fun n =>
        match i with
        | 0 => compactClosedError first4 f g n
        | 1 => compactClosedError first6 f g n
        | _ => compactClosedError second4 f g n
      let eall := errs.map (·.1)
      let eint := errs.map (·.2)
      IO.println s!"compact closed {name} {fname}: all {eall.map sci} orders {orders eall}"
      IO.println s!"compact closed {name} {fname}: interior {eint.map sci} orders {orders eint}"
      let abs := if i == 2 then 2e-8 else 1e-12
      checkErrorsRef s!"closed {name} {fname} all" eall ((compactClosedRef[idx]!)[0]!) abs
      checkErrorsRef s!"closed {name} {fname} interior" eint ((compactClosedRef[idx]!)[1]!) abs
      checkOrderBand s!"closed {name} {fname}" eall 2.8 3.4 (if i == 2 then 5e-8 else 1e-9)
      idx := idx + 1

/-- The first derivative of the stencil `s` (the modified wavenumber `w' = w1 w`) on `sin (k x)`,
`xᵢ = i / 16`, `k = 2 π j`, `w = π j / 8`, `j = 1, 2, 4, 6`, against `(w1 w / h) cos (k xᵢ)` to `1e-12`;
prints `w' / w`. -/
def centralWavenumbers {k : ℕ} (name : String) (s : Stencil Float k) (w1 : Float → Float) :
    IO Unit := do
  let n : ℕ := 16
  let h : Float := 1 / 16
  let mut ratios : List Float := []
  for j in [1, 2, 4, 6] do
    let w : Float := piCA * j.toFloat / 8
    let kk : Float := twoPiCA * j.toFloat
    let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (kk * i.val.toFloat * h)
    let v := s.apply .periodic h u
    let want : List Float := (List.finRange n).map fun i =>
      w1 w / h * Float.cos (kk * i.val.toFloat * h)
    let e := relError (entries v) want
    expect s!"{name} modified wavenumber j = {j}" (e ≤ 1e-12) s!"relative error {e}"
    ratios := ratios ++ [w1 w / w]
  IO.println s!"modified wavenumber {name}: w'/w at w = π/8, π/4, π/2, 3π/4: {ratios}"

/-- The compact schemes on `sin (k x)`, `k = 2 π j`, on the periodic grid `xᵢ = i / 16` (`w = k h =
π j / 8`, `j = 1, 2, 4, 6`): `applyPeriodic` gives `(w' / h) cos (k xᵢ)` with
`w' = (a sin w + (b/2) sin 2 w) / (1 + 2 α cos w)` (first derivative) and
`-(w''² / h²) sin (k xᵢ)` with `w''² = (2 a (1 - cos w) + (b/2) (1 - cos 2 w)) / (1 + 2 α cos w)`
(second derivative), to `1e-12`; the ratios `w' / w` and `w''² / w²` are printed, also those of
`central2`, `central4` and `secondCentral2`, computed from `Stencil.apply`. -/
def testCompactWavenumbers : IO Unit := do
  let n : ℕ := 16
  let h : Float := 1 / 16
  let js : List ℕ := [1, 2, 4, 6]
  -- (name, α, a, b, is second derivative)
  let schemes : List (String × Float × Float × Float × Bool) :=
    [("first4", 1 / 4, 3 / 2, 0, false), ("first6", 1 / 3, 14 / 9, 1 / 9, false),
     ("second4", 1 / 10, 6 / 5, 0, true)]
  for (name, α, a, b, second) in schemes do
    let mut ratios : List Float := []
    for j in js do
      let w : Float := piCA * j.toFloat / 8
      let k : Float := twoPiCA * j.toFloat
      let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (k * i.val.toFloat * h)
      let res : Option (Float^[n]) :=
        if name == "first4" then (Compact.first4 : Compact Float 2).applyPeriodic h u
        else if name == "first6" then (Compact.first6 : Compact Float 4).applyPeriodic h u
        else (Compact.second4 : Compact Float 3).applyPeriodic h u
      let den := 1 + 2 * α * Float.cos w
      let (factor, ratio) : Float × Float :=
        if second then
          let w2 := (2 * a * (1 - Float.cos w) + b / 2 * (1 - Float.cos (2 * w))) / den
          (-(w2 / (h * h)), w2 / (w * w))
        else
          let w1 := (a * Float.sin w + b / 2 * Float.sin (2 * w)) / den
          (w1 / h, w1 / w)
      match res with
      | none => throw <| IO.userError s!"test failed: compact {name} wavenumber j = {j}: none"
      | some v =>
        let want : List Float := (List.finRange n).map fun i =>
          let x := k * i.val.toFloat * h
          factor * (if second then Float.sin x else Float.cos x)
        let e := relError (entries v) want
        expect s!"compact {name} modified wavenumber j = {j}" (e ≤ 1e-12) s!"relative error {e}"
      ratios := ratios ++ [ratio]
    IO.println s!"modified wavenumber {name}: {if second then "w''²/w²" else "w'/w"} at w = π/8, π/4, π/2, 3π/4: {ratios}"
  -- the stencils for comparison
  centralWavenumbers "central2" (Stencil.central2 : Stencil Float 2) Float.sin
  centralWavenumbers "central4" (Stencil.central4 : Stencil Float 4)
    fun w => 4 / 3 * Float.sin w - Float.sin (2 * w) / 6
  let mut ratios : List Float := []
  for j in js do
    let w : Float := piCA * j.toFloat / 8
    let k : Float := twoPiCA * j.toFloat
    let u : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (k * i.val.toFloat * h)
    let v := (Stencil.secondCentral2 : Stencil Float 3).apply .periodic h u
    let w2 := 2 * (1 - Float.cos w)
    let want : List Float := (List.finRange n).map fun i =>
      -(w2 / (h * h)) * Float.sin (k * i.val.toFloat * h)
    let e := relError (entries v) want
    expect s!"secondCentral2 modified wavenumber j = {j}" (e ≤ 1e-12) s!"relative error {e}"
    ratios := ratios ++ [w2 / (w * w)]
  IO.println s!"modified wavenumber secondCentral2: w''²/w² at w = π/8, π/4, π/2, 3π/4: {ratios}"

/-- The largest scaled residual of the system of `applyClosed c h u` for the solution `v`:
`|lᵢ vᵢ₋₁ + dᵢ vᵢ + uᵢ vᵢ₊₁ - bᵢ| / (1 + |bᵢ| + |lᵢ vᵢ₋₁| + |dᵢ vᵢ| + |uᵢ vᵢ₊₁|)`, and the largest
`|vᵢ|`, over the rows `i < n`. -/
def closedResidual {k n : ℕ} (c : Compact Float k) (h : Float) (u v : Float^[n]) : Float × Float :=
  let (lo, di, up) := SciLeanReborn.Impl.FinDiff.Compact.bands c false n
  let b := SciLeanReborn.Impl.FinDiff.Compact.rightSide c false h u
  let getv (w : Float^[n]) (i : ℤ) : Float :=
    if h : 0 ≤ i ∧ i < n then w.get ⟨i.toNat, by omega⟩ else 0
  let res := (List.finRange n).foldl (fun e i =>
    let t1 := (lo.get i) * getv v ((i.val : ℤ) - 1)
    let t2 := (di.get i) * v.get i
    let t3 := (up.get i) * getv v ((i.val : ℤ) + 1)
    max e ((t1 + t2 + t3 - b.get i).abs / (1 + (b.get i).abs + t1.abs + t2.abs + t3.abs))) 0
  (res, (List.finRange n).foldl (fun e i => max e (v.get i).abs) 0)

/-- Lele's closures at `Float`: `applyClosed first4` and `first6` are `some` for `n = 4 … 64`,
`second4` for `n = 5 … 64`, and every equation of the system holds to `1e-12` (scaled residual of
`closedResidual`, on the data `applyData n`, `h = 0.1`). `second4` at `n = 4`, whose matrix is singular
at `ℝ`, is printed without an assertion. -/
def testCompactClosures : IO Unit := do
  let first4 : Compact Float 2 := Compact.first4
  let first6 : Compact Float 4 := Compact.first6
  let second4 : Compact Float 3 := Compact.second4
  for (name, first, lastN, run) in
      [("first4", 4, 64, fun n => (first4.applyClosed compactH (applyData n)).map
          (closedResidual first4 compactH (applyData n))),
       ("first6", 4, 64, fun n => (first6.applyClosed compactH (applyData n)).map
          (closedResidual first6 compactH (applyData n))),
       ("second4", 5, 64, fun n => (second4.applyClosed compactH (applyData n)).map
          (closedResidual second4 compactH (applyData n)))] do
    let mut worst : Float := 0
    let mut big : Float := 0
    for n in List.range' first (lastN - first + 1) do
      match run n with
      | none => throw <| IO.userError s!"test failed: compact {name} closed n = {n}: none"
      | some (r, m) =>
        expect s!"compact {name} closed n = {n} residual" (r ≤ 1e-12) s!"scaled residual {r}"
        worst := max worst r
        big := max big m
    IO.println s!"compact {name} closed n = {first} … {lastN}: some, largest scaled residual {sci worst}, largest |v| {sci big}"
  -- `second4`, `n = 4`: singular at ℝ
  match second4.applyClosed compactH (applyData 4) with
  | none => IO.println "compact second4 closed n = 4: none"
  | some v =>
    let (r, m) := closedResidual second4 compactH (applyData 4) v
    IO.println s!"compact second4 closed n = 4: some {entries v}, scaled residual {sci r}, largest |v| {sci m}"
  -- the same on smooth data (`exp` on `[0, 1]`, `h = 1/3`): `Float` does not detect the singularity
  let ue : Float^[4] := Tensor.ofFn fun i : Fin 4 => Float.exp (i.val.toFloat / 3)
  match second4.applyClosed (1 / 3) ue with
  | none => IO.println "compact second4 closed n = 4, exp data: none"
  | some v =>
    let (r, m) := closedResidual second4 (1 / 3) ue v
    IO.println s!"compact second4 closed n = 4, exp data: some {entries v}, scaled residual {sci r}, largest |v| {sci m} (the exact second derivative is at most {sci (Float.exp 1)})"

/-- The accuracy of the compact schemes: `testCompactOrders`, `testCompactWavenumbers` and
`testCompactClosures`. -/
def testCompactAccuracy : IO Unit := do
  testCompactOrders
  testCompactWavenumbers
  testCompactClosures

/-- Runs the tests of this module. -/
def run : IO Unit := do
  testTypes
  testFornberg
  testApply
  testAxis
  testOperators
  testPoisson
  testDerivative
  testGradient
  testJvp
  testJvpGeneral
  testSciPy
  testExamples
  testReconstruct
  testReconstructAccuracy
  testFluxes
  testSSP
  testRhs
  testAdvection
  testBurgers
  testCompact
  testCompactAccuracy

end SciLeanRebornTests.FinDiff
