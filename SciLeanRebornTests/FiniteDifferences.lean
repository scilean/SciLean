import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# Finite differences tests

The area is a skeleton: the entry points `Derivatives.derivative`,
`laplacian1D`, `reconstruct`, `rhs` and `Compact.applyPeriodic` have `sorry` bodies and are not
run. This module tests what is implemented: the data of `Types.lean` (`testTypes`: the
`Reconstruction` accessors, the `Derivatives.Config` defaults, `Result.succeeded` and the named
schemes of `Compact`), the stencil weights of `Stencils.lean` (`testFornberg`: `fornberg`,
`Stencil.uniform`, the named stencils and `Stencil.applyAt`) and `Stencil.apply` with every
`Boundary` (`testApply`).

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
    [[8.333333333, 0.4166666667, -1.666666667, 0.8333333333, -2.5],
     [8.333333333, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 0],
     [8.333333333, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, 2.5],
     [8.333333333, 0.4166666667, -1.666666667, 0.8333333333, -1.25, 1.25, -0.8333333333, -4.166666667]]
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
    [[-52.77777778, -52.77777778, 38.88888889, -22.22222222, -22.22222222],
     [-52.77777778, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333],
     [-52.77777778, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, 8.333333333],
     [-52.77777778, -52.77777778, 38.88888889, -22.22222222, 8.333333333, 8.333333333, -22.22222222, -22.22222222]]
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
    [[25.41666667, -4.166666667, -2.430555556, 3.888888889, -11.94444444],
     [25.41666667, -4.166666667, -2.430555556, 1.597222222, -2.777777778, 4.305555556],
     [25.41666667, -4.166666667, -2.430555556, 1.597222222, -2.013888889, 1.25, 3.75],
     [25.41666667, -4.166666667, -2.430555556, 1.597222222, -2.013888889, 2.013888889, 0.6944444444, -10.55555556]]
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

/-- `s` on every boundary and `n = 5 … 8` against `want[bc][n - 5]` (the model); `apply` against
`applyInPlace` into a nonzero buffer, bit for bit; the interior nodes (every `i + oⱼ` inside the
grid) against the plain weighted sum. -/
def checkApply {k : ℕ} (name : String) (s : Stencil Float k) (want : List (List (List Float))) :
    IO Unit := do
  for (bc, bi) in applyBcs.zipIdx do
    for n in [5, 6, 7, 8] do
      let u := applyData n
      let y := s.apply bc 0.3 u
      let row := (want[bi]!)[n - 5]!
      let e := (List.finRange n).foldl (fun e i => max e (y.get i - row[i.1]!).abs) 0
      expect s!"apply {name} bc {bi} n = {n}" (e ≤ 1e-8) s!"error {e}"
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

/-- The observed orders `log₂ (eᵢ / eᵢ₊₁)` of errors for halving steps. -/
def observedOrders (errs : List Float) : List Float :=
  (errs.zip errs.tail).map fun (a, b) => Float.log2 (a / b)

/-- Whether all `orders` lie in `[lo, hi]`. -/
def inBand (orders : List Float) (lo hi : Float) : Bool :=
  orders.all fun o => lo ≤ o && o ≤ hi

/-- `Stencil.apply` with every boundary against `stencil_apply_model` of `reference/plan_values.py`
(NumPy; the one-sided windows by `fornberg_vandermonde`), `apply` against `applyInPlace` into a
nonzero buffer, the interior nodes against the plain weighted sum, and the orders of convergence of
`central2` and `central4` on `sin`.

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
(`≈ 1e-16 / h`), so the bands are `[1.9, 2.1]` and `[3.8, 4.2]` over the whole range. -/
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

/-- Runs the tests of this module. -/
def run : IO Unit := do
  testTypes
  testFornberg
  testApply

end SciLeanRebornTests.FinDiff
