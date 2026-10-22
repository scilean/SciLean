import SciLeanReborn
import SciLeanRebornTests.Check
import SciLeanReborn.Examples

/-!
# Quadrature tests

Fixed rules: `Quad.Rule.apply`, `Quad.Rule.composite`, `Quad.Rule.trapezoid`, `Quad.Rule.simpson`,
`Quad.Rule.gaussLegendre`, `Quad.Rule.clenshawCurtis`, `Quad.Rule.gaussKronrod`. Adaptive
integration: `Quad.integrate` (`integrateOn` is tested by a later step of the phase).
References: SciPy `quad`, `fixed_quad`.
-/

open SciLeanReborn SciLeanRebornTests

namespace SciLeanRebornTests.Quad

/-- Exactness on polynomials of degree `≤ 1` (trapezoid) and `≤ 3` (Simpson), on `[0, 1]` and
`[-2, 3]`. The exact values are dyadic or sums of few terms, so the tolerance `1e-14` is rounding
only. -/
def testExactness : IO Unit := do
  let tol := 1e-14
  -- ∫₀¹ (2x + 1) = 2 and ∫₋₂³ (3x - 1) = 3 (9 - 4) / 2 - 5 = 5/2
  let lin := fun x : Float => 2 * x + 1
  let lin' := fun x : Float => 3 * x - 1
  expectNear "trapezoid ∫₀¹ 2x+1" (Quad.Rule.trapezoid.apply lin 0 1) 2 tol
  expectNear "trapezoid ∫₋₂³ 3x-1" (Quad.Rule.trapezoid.apply lin' (-2) 3) 2.5 tol
  expectNear "simpson ∫₀¹ 2x+1" (Quad.Rule.simpson.apply lin 0 1) 2 tol
  expectNear "simpson ∫₋₂³ 3x-1" (Quad.Rule.simpson.apply lin' (-2) 3) 2.5 tol
  -- ∫₀¹ x³ = 1/4, ∫₋₂³ x³ = (81 - 16)/4, ∫₀¹ x² = 1/3, ∫₋₂³ x² = 35/3
  let cube := fun x : Float => x * x * x
  let sq := fun x : Float => x * x
  expectNear "simpson ∫₀¹ x³" (Quad.Rule.simpson.apply cube 0 1) 0.25 tol
  expectNear "simpson ∫₋₂³ x³" (Quad.Rule.simpson.apply cube (-2) 3) 16.25 tol
  expectNear "simpson ∫₀¹ x²" (Quad.Rule.simpson.apply sq 0 1) (1 / 3) tol
  expectNear "simpson ∫₋₂³ x²" (Quad.Rule.simpson.apply sq (-2) 3) (35 / 3) (10 * tol)
  -- trapezoid is not exact on x²: ∫₀¹ x² ≈ 1/2, the error 1/6 is the expected size
  expectNear "trapezoid ∫₀¹ x² (inexact)" (Quad.Rule.trapezoid.apply sq 0 1) 0.5 tol

/-- Composite trapezoid and Simpson on `∫₀¹ eˣ = e - 1`, `m = 10, 100`. Errors must lie within the
bounds `(b - a) h² / 12 · max |f''|` and `(b - a) h⁴ / 180 · max |f⁗|` with `h = (b - a)/m` and
`max = e` (for Simpson this `h` is the subinterval length, so the bound is loose by the factor
`16`); the slack `1e-15` covers rounding in the sum. Observed errors (`m = 10`, `m = 100`):
trapezoid `1.4317e-3`, `1.4319e-5` (rate `99.98`, order 2); Simpson `5.96e-8`, `5.97e-12` (rate
`≈ 9996`, order 4). The rates are checked within `±10%` of `100` and `10⁴`. -/
def testComposite : IO Unit := do
  let want := Float.exp 1 - 1
  let slack := 1e-15
  let e := Float.exp 1
  let err {n : Nat} (r : Quad.Rule Float n) (m : Nat) : Float :=
    ((r.composite m Float.exp 0 1) - want).abs
  let trap10 := err Quad.Rule.trapezoid 10
  let trap100 := err Quad.Rule.trapezoid 100
  let simp10 := err Quad.Rule.simpson 10
  let simp100 := err Quad.Rule.simpson 100
  let bound2 (m : Float) := (1 / m) ^ 2 / 12 * e
  let bound4 (m : Float) := (1 / m) ^ 4 / 180 * e
  expect "trapezoid composite m=10 within bound" (trap10 ≤ bound2 10 + slack)
    s!"{trap10} > {bound2 10}"
  expect "trapezoid composite m=100 within bound" (trap100 ≤ bound2 100 + slack)
    s!"{trap100} > {bound2 100}"
  expect "simpson composite m=10 within bound" (simp10 ≤ bound4 10 + slack)
    s!"{simp10} > {bound4 10}"
  expect "simpson composite m=100 within bound" (simp100 ≤ bound4 100 + slack)
    s!"{simp100} > {bound4 100}"
  let rate2 := trap10 / trap100
  expect "trapezoid rate ≈ 100" (rate2 ≥ 90 && rate2 ≤ 110) s!"rate {rate2}"
  let rate4 := simp10 / simp100
  expect "simpson rate ≈ 10⁴" (rate4 ≥ 9000 && rate4 ≤ 11000)
    s!"rate {rate4} (errors {simp10}, {simp100})"

/-- A vector-valued integrand `x ↦ (x, x²)` in `Float^[2]`: the first two moments on `[0, 1]`,
`(1/2, 1/3)`, by the (exact on degree `≤ 3`) Simpson rule, tolerance `1e-14`; and the same by the
composite trapezoid with `m = 1000`, tolerance `1e-6` (error `h² / 12 · 2 = 1.7e-7` in the second
component). -/
def testVector : IO Unit := do
  let f : Float → Float^[2] := fun x => ⊞[x, x * x]
  let v : Float^[2] := Quad.Rule.simpson.apply f 0 1
  expectNear "simpson vector [0]" v[0] 0.5 1e-14
  expectNear "simpson vector [1]" v[1] (1 / 3) 1e-14
  let w : Float^[2] := Quad.Rule.trapezoid.composite 1000 f 0 1
  expectNear "trapezoid composite vector [0]" w[0] 0.5 1e-6
  expectNear "trapezoid composite vector [1]" w[1] (1 / 3) 1e-6

/-- Edge cases: `m = 0` gives `0` (also on a nonempty interval) and the empty rule (`n = 0`) gives
`0`; both are exact, tolerance `0`. -/
def testEdge : IO Unit := do
  expectNear "composite m = 0" (Quad.Rule.simpson.composite 0 Float.exp 0 1) 0 0
  let empty : Quad.Rule Float 0 := { nodes := 0, weights := 0 }
  expectNear "empty rule apply" (empty.apply Float.exp 0 1) 0 0
  expectNear "empty rule composite" (empty.composite 5 Float.exp 0 1) 0 0

/-- `Quad.Rule.gaussLegendre 5` against `numpy.polynomial.legendre.leggauss(5)` (NumPy 2.3.3,
SciPy 1.16.2, `reference/plan_values.py`), tolerance `1e-15`: the nodes
`-0.906179845938664, -0.5384693101056831, 0, 0.5384693101056831, 0.906179845938664` and the weights
`0.23692688505618928, 0.4786286704993663, 0.5688888888888887, 0.4786286704993663,
0.23692688505618928`; and `scipy.integrate.fixed_quad(np.exp, 0, 1, n=5) = 1.7182818284583916`
(the exact value is `e - 1 = 1.718281828459045`), tolerance `1e-15`. -/
def testGaussLegendre5 : IO Unit := do
  let tol := 1e-15
  let c := Quad.Rule.gaussLegendre 5 1e-12
  expect "gaussLegendre 5 success" (decide (c.status = .success))
  let xs : Array Float :=
    #[-0.906179845938664, -0.5384693101056831, 0, 0.5384693101056831, 0.906179845938664]
  let ws : Array Float :=
    #[0.23692688505618928, 0.4786286704993663, 0.5688888888888887, 0.4786286704993663,
      0.23692688505618928]
  for j in [0:5] do
    expectNear s!"gaussLegendre 5 node {j}" c.rule.nodes[j]! xs[j]! tol
    expectNear s!"gaussLegendre 5 weight {j}" c.rule.weights[j]! ws[j]! tol
  expectNear "fixed_quad(exp, 0, 1, n=5)" (c.rule.apply Float.exp 0 1) 1.7182818284583916 tol

/-- `.success` at `δ = 1e-12` for `n = 1, …, 20, 50, 100`. -/
def testGaussLegendreStatus : IO Unit := do
  for n in (List.range 20).map (· + 1) ++ [50, 100] do
    let c := Quad.Rule.gaussLegendre n 1e-12
    expect s!"gaussLegendre {n} success" (decide (c.status = .success))
  -- `δ = 0` and `δ < 0` fail the first condition `0 < δ`
  expect "gaussLegendre 5 δ = 0 uncertified"
    (decide ((Quad.Rule.gaussLegendre 5 (0 : Float)).status = .uncertified))
  expect "gaussLegendre 5 δ < 0 uncertified"
    (decide ((Quad.Rule.gaussLegendre 5 (-1e-3 : Float)).status = .uncertified))
  -- `δ = 0.5`: the brackets `[xⱼ - δ, xⱼ + δ]` overlap and leave `(-1, 1)`
  expect "gaussLegendre 5 δ = 0.5 uncertified"
    (decide ((Quad.Rule.gaussLegendre 5 (0.5 : Float)).status = .uncertified))
  -- `δ = 0.1`: the nodes `-0.906 … 0.906` give brackets reaching `-1.006 < -1`
  expect "gaussLegendre 5 δ = 0.1 uncertified"
    (decide ((Quad.Rule.gaussLegendre 5 (0.1 : Float)).status = .uncertified))

/-- Exactness of `gaussLegendre n` on the monomials `xᵏ`, `k ≤ 2n - 1`, `n = 1, …, 20`, on
`[-1, 1]` (`∫ = 0` for odd `k`, `2/(k+1)` for even `k`) and `[0, 1]` (`1/(k+1)`), tolerance
`1e-14`. -/
def testGaussLegendreExact : IO Unit := do
  let tol := 1e-14
  for n in [1:21] do
    let r := (Quad.Rule.gaussLegendre n 1e-12).rule
    for k in [0:2 * n] do
      let f : Float → Float := fun x => Float.pow x k.toFloat
      let kf := k.toFloat
      let full := if k % 2 == 0 then 2 / (kf + 1) else 0
      expectNear s!"gaussLegendre {n} ∫₋₁¹ x^{k}" (r.apply f (-1) 1) full tol
      expectNear s!"gaussLegendre {n} ∫₀¹ x^{k}" (r.apply f 0 1) (1 / (kf + 1)) tol

/-- `n = 0` gives the empty rule: it integrates everything to `0`, and the (vacuous) check
passes. -/
def testGaussLegendreEmpty : IO Unit := do
  let c := Quad.Rule.gaussLegendre 0 1e-12
  expect "gaussLegendre 0 success" (decide (c.status = .success))
  expectNear "gaussLegendre 0 apply" (c.rule.apply Float.exp 0 1) 0 0

/-- `Quad.Rule.clenshawCurtis` against the direct cosine-sum formula of
`reference/plan_values.py` (SciPy has no Clenshaw–Curtis rule; same NumPy 2.3.3), tolerance
`1e-14`: `n = 3` has Simpson's weights `1/3, 4/3, 1/3`, `n = 5` has the weights
`1/15, 8/15, 4/5, 8/15, 1/15`; the weights sum to `2` and the nodes are symmetric for
`n = 1, …, 20`; and `∫₋₁¹ eˣ = e - 1/e = 2.3504023872876028` with `n = 17`. -/
def testClenshawCurtis : IO Unit := do
  let tol := 1e-14
  let r3 : Quad.Rule Float 3 := Quad.Rule.clenshawCurtis 3
  let w3 : Array Float := #[1 / 3, 4 / 3, 1 / 3]
  for j in [0:3] do
    expectNear s!"clenshawCurtis 3 weight {j}" r3.weights[j]! w3[j]! tol
  let r5 : Quad.Rule Float 5 := Quad.Rule.clenshawCurtis 5
  let w5 : Array Float := #[1 / 15, 8 / 15, 4 / 5, 8 / 15, 1 / 15]
  for j in [0:5] do
    expectNear s!"clenshawCurtis 5 weight {j}" r5.weights[j]! w5[j]! tol
  expectNear "clenshawCurtis 1 node" (Quad.Rule.clenshawCurtis 1 : Quad.Rule Float 1).nodes[0]! 0 0
  expectNear "clenshawCurtis 1 weight"
    (Quad.Rule.clenshawCurtis 1 : Quad.Rule Float 1).weights[0]! 2 0
  for n in [2:21] do
    let r := (Quad.Rule.clenshawCurtis n : Quad.Rule Float n)
    let mut total : Float := 0
    for j in [0:n] do
      total := total + r.weights[j]!
      expectNear s!"clenshawCurtis {n} node symmetry {j}" r.nodes[j]! (-r.nodes[n - 1 - j]!) tol
    expectNear s!"clenshawCurtis {n} weights sum" total 2 tol
  let r17 : Quad.Rule Float 17 := Quad.Rule.clenshawCurtis 17
  expectNear "clenshawCurtis 17 ∫₋₁¹ eˣ" (r17.apply Float.exp (-1) 1) 2.3504023872876028 tol

/-- Exactness of `clenshawCurtis n` on the monomials `xᵏ` for `k ≤ n - 1`, and `k = n` when `n` is
odd, `n = 1, …, 20`, on `[-1, 1]` (`∫ = 0` for odd `k`, `2/(k+1)` for even `k`), tolerance
`1e-14`. -/
def testClenshawCurtisExact : IO Unit := do
  let tol := 1e-14
  for n in [1:21] do
    let r := (Quad.Rule.clenshawCurtis n : Quad.Rule Float n)
    let top := if n % 2 == 1 then n else n - 1
    for k in [0:top + 1] do
      let f : Float → Float := fun x => Float.pow x k.toFloat
      let want := if k % 2 == 0 then 2 / (k.toFloat + 1) else 0
      expectNear s!"clenshawCurtis {n} ∫₋₁¹ x^{k}" (r.apply f (-1) 1) want tol

/-- `Quad.Rule.gaussKronrod 7`, the tabulated G7K15 pair. Against `numpy.polynomial.legendre.
leggauss(7)` (NumPy 2.3.3, `reference/plan_values.py`) and against `Quad.Rule.gaussLegendre 7`,
tolerance `1e-15` (the tabulated constants and the Newton nodes differ by rounding, `≤ 5e-16`).
The Gauss nodes are the odd-indexed Kronrod nodes, bitwise. K15 is exact for degree `≤ 22`
(tolerance `1e-14`) and G7 for degree `≤ 13`; the weights sum to `2` and the nodes are
symmetric (tolerance `1e-15`). -/
def testGaussKronrod7 : IO Unit := do
  let (g, k) := (Quad.Rule.gaussKronrod 7 : Quad.Rule Float 7 × Quad.Rule Float 15)
  let xs : Array Float := #[-0.9491079123427586, -0.7415311855993945, -0.4058451513773972, 0,
    0.4058451513773972, 0.7415311855993945, 0.9491079123427586]
  let ws : Array Float := #[0.12948496616886973, 0.27970539148927687, 0.3818300505051187,
    0.4179591836734693, 0.3818300505051187, 0.27970539148927687, 0.12948496616886973]
  let gl := (Quad.Rule.gaussLegendre 7 (1e-12 : Float)).rule
  for j in [0:7] do
    expectNear s!"G7 node {j} vs leggauss" g.nodes[j]! xs[j]! 1e-15
    expectNear s!"G7 weight {j} vs leggauss" g.weights[j]! ws[j]! 1e-15
    expectNear s!"G7 node {j} vs gaussLegendre 7" g.nodes[j]! gl.nodes[j]! 1e-15
    expectNear s!"G7 weight {j} vs gaussLegendre 7" g.weights[j]! gl.weights[j]! 1e-15
    expect s!"Gauss node {j} is Kronrod node {2 * j + 1}" (g.nodes[j]! == k.nodes[2 * j + 1]!)
  let mut total : Float := 0
  for j in [0:15] do
    total := total + k.weights[j]!
    expectNear s!"K15 node symmetry {j}" k.nodes[j]! (-k.nodes[14 - j]!) 1e-15
    expectNear s!"K15 weight symmetry {j}" k.weights[j]! k.weights[14 - j]! 1e-15
  expectNear "K15 weights sum" total 2 1e-15
  for d in [0:23] do
    let f : Float → Float := fun x => Float.pow x d.toFloat
    let want := if d % 2 == 0 then 2 / (d.toFloat + 1) else 0
    expectNear s!"K15 ∫₋₁¹ x^{d}" (k.apply f (-1) 1) want 1e-14
    if d ≤ 13 then expectNear s!"G7 ∫₋₁¹ x^{d}" (g.apply f (-1) 1) want 1e-14

/-- The fallback of `Quad.Rule.gaussKronrod n` for `n ≠ 7`: `n = 3` gives the 3-point and the
7-point Gauss–Legendre rules, exact to degree `5` and `13` respectively (tolerance `1e-14`). -/
def testGaussKronrodFallback : IO Unit := do
  let (g, k) := (Quad.Rule.gaussKronrod 3 : Quad.Rule Float 3 × Quad.Rule Float 7)
  for d in [0:14] do
    let f : Float → Float := fun x => Float.pow x d.toFloat
    let want := if d % 2 == 0 then 2 / (d.toFloat + 1) else 0
    expectNear s!"gaussKronrod 3 second rule ∫₋₁¹ x^{d}" (k.apply f (-1) 1) want 1e-14
    if d ≤ 5 then expectNear s!"gaussKronrod 3 first rule ∫₋₁¹ x^{d}" (g.apply f (-1) 1) want 1e-14

/-- The bookkeeping of a `Quad.integrate` result on `a < b` with `perSeg` evaluations per segment:
`m` segments come from `m - 1` bisections, so `evals = perSeg * (2m - 1)`. -/
def expectEvals {Y : Type} (name : String) (r : Quad.Result Float Y) (perSeg : Nat) : IO Unit :=
  expect s!"{name} evals" (r.evals == perSeg * (2 * r.subintervals - 1))
    s!"evals {r.evals}, subintervals {r.subintervals}"

/-- `Examples.gaussian`: `∫₋₁¹ e^{−x²}` with `rtol = 1e-10` against SciPy 1.16.2
`quad(lambda x: np.exp(-x*x), -1, 1, epsabs=0, epsrel=1e-10) = 1.493648265624854` (21 evaluations,
1 subinterval: QUADPACK's G10K21; `reference/plan_values.py`), tolerance `1e-12`. Observed:
error `4.4e-16`,
estimate `1.58e-12`, `.converged`, 2 subintervals, 45 evaluations. -/
def testIntegrateGaussian : IO Unit := do
  let r := Examples.gaussian
  expect "integrate e^{-x²} converged" (r.status == .converged)
  expectNear "integrate e^{-x²}" r.value 1.493648265624854 1e-12
  expect "integrate e^{-x²} estimate ≤ tolerance" (r.errorEstimate ≤ 1e-10 * r.value.abs)
  expectEvals "integrate e^{-x²}" r 15

/-- `Examples.moments`: the vector-valued integrand `x ↦ (x, x²)` on `[0, 1]` with the default
configuration; K15 is exact on it, so one segment converges, tolerance `1e-14`. -/
def testIntegrateMoments : IO Unit := do
  let r := Examples.moments
  expect "integrate moments converged" (r.status == .converged)
  expectNear "integrate moments [0]" r.value[0] 0.5 1e-14
  expectNear "integrate moments [1]" r.value[1] (1 / 3) 1e-14
  expect "integrate moments one segment" (r.subintervals == 1 && r.evals == 15)
    s!"subintervals {r.subintervals}, evals {r.evals}"

/-- `∫₀¹ x^{−1/2} = 2`, an integrable endpoint singularity (the Kronrod nodes are interior, so
`f 0` is never evaluated); measured accuracy only: the value must be finite and within `1e-2` of
`2`. Observed with the default configuration (`rtol = 1e-8`, G7K15): error `1.09e-8`, estimate
`1.68e-8`, `.converged`, 45 subintervals, 1335 evaluations. SciPy 1.16.2 `quad(lambda x: x**-0.5, 0,
1)` gives `1.9999999999999991` in 231 evaluations (6 subintervals), using QUADPACK's QAGS
extrapolation, which `integrate` does not have. -/
def testIntegrateSingular : IO Unit := do
  let r := Quad.integrate (fun x : Float => 1 / Float.sqrt x) 0 1
  expect "integrate x^{-1/2} finite" (!r.value.isNaN && !r.value.isInf) s!"{r.value}"
  expectNear "integrate x^{-1/2} (measured accuracy)" r.value 2 1e-2
  expectEvals "integrate x^{-1/2}" r 15

/-- `Quad.integrateOn` on improper domains against SciPy 1.16.2 `quad` with infinite limits (default
tolerances; `reference/plan_values.py`), with the default configuration (`rtol = 1e-8`, G7K15).
`Examples.gaussianLine` is `∫ℝ e^{−x²} = √π`: SciPy `1.7724538509055159` (270 evaluations, 5
subintervals), tolerance `1e-7`. `∫₀^∞ e^{−x²} = √π/2`: SciPy `0.8862269254527579` (135
evaluations, 5 subintervals). `∫_{−∞}^0 eˣ = 1`: SciPy `1.0000000000000002` (135 evaluations, 5
subintervals). The tolerance is `1e-7` (the stopping test is the relative `1e-8` on an estimate, not
an error bound). `.Icc` agrees exactly with `integrate`: same value, estimate, status and
statistics. Each result also checks `evals = 15 · (2m − 1)` for `m` subintervals. Observed with the
default configuration: `∫ℝ e^{−x²}`: error `-2.0e-15`, estimate `6.4e-9`, 8 subintervals, 225
evaluations; `∫₀^∞ e^{−x²}`: error `0` (to the last digit), estimate `8.6e-9`, 5 subintervals, 135
evaluations; `∫_{−∞}^0 eˣ`: error `2.2e-16`, estimate `4.5e-11`, 5 subintervals, 135 evaluations.
SciPy's QUADPACK reports 270 evaluations for the whole line (21 points per subinterval). -/
def testIntegrateOn : IO Unit := do
  let line := Examples.gaussianLine
  expect "integrateOn univ converged" (line.status == .converged)
  expectNear "integrateOn ∫ℝ e^{-x²}" line.value 1.7724538509055159 1e-7
  expectEvals "integrateOn univ" line 15
  let half := Quad.integrateOn (fun x : Float => Float.exp (-x * x)) (.Ici 0)
  expect "integrateOn Ici converged" (half.status == .converged)
  expectNear "integrateOn ∫₀^∞ e^{-x²}" half.value 0.8862269254527579 1e-7
  expectEvals "integrateOn Ici" half 15
  let neg := Quad.integrateOn (fun x : Float => Float.exp x) (.Iic 0)
  expect "integrateOn Iic converged" (neg.status == .converged)
  expectNear "integrateOn ∫_{-∞}^0 eˣ" neg.value 1 1e-7
  expectEvals "integrateOn Iic" neg 15
  let direct := Quad.integrate (fun x : Float => Float.exp (-x * x)) (-1) 1
  let icc := Quad.integrateOn (fun x : Float => Float.exp (-x * x)) (.Icc (-1) 1)
  expect "integrateOn Icc = integrate"
    (icc.value == direct.value && icc.errorEstimate == direct.errorEstimate &&
      icc.status == direct.status && icc.subintervals == direct.subintervals &&
      icc.evals == direct.evals)
  -- shifted half-lines: `∫_a^∞ e^{-(x-a)} = 1` and `∫_{-∞}^b e^{x-b} = 1`
  let shifted := Quad.integrateOn (fun x : Float => Float.exp (-(x - 2))) (.Ici 2)
  expectNear "integrateOn ∫₂^∞ e^{-(x-2)}" shifted.value 1 1e-7
  let shifted' := Quad.integrateOn (fun x : Float => Float.exp (x - 3)) (.Iic 3)
  expectNear "integrateOn ∫_{-∞}^3 e^{x-3}" shifted'.value 1 1e-7

/-- Edge cases. `a = b` gives exactly `0`, `.converged`, no segments and no evaluations. `a > b`
negates the value of `[b, a]` and keeps its statistics: `∫₁⁰ eˣ = 1 - e`, tolerance `1e-14`.
`maxSubintervals := 1` on the oscillating `sin (50 x)` over `[0, 1]` stops with
`.maxSubintervals` after the first segment (15 evaluations). -/
def testIntegrateEdge : IO Unit := do
  let z := Quad.integrate Float.exp 1 1
  expect "integrate a = b" (z.value == 0 && z.errorEstimate == 0 && z.status == .converged &&
    z.subintervals == 0 && z.evals == 0)
  let fwd := Quad.integrate Float.exp 0 1
  let bwd := Quad.integrate Float.exp 1 0
  expectNear "integrate a > b" bwd.value (1 - Float.exp 1) 1e-14
  expect "integrate a > b negates [b, a]" (bwd.value == -fwd.value &&
    bwd.errorEstimate == fwd.errorEstimate && bwd.status == fwd.status &&
    bwd.subintervals == fwd.subintervals && bwd.evals == fwd.evals)
  let h := Quad.integrate (fun x : Float => Float.sin (50 * x)) 0 1 { maxSubintervals := 1 }
  expect "integrate maxSubintervals := 1" (h.status == .maxSubintervals && h.subintervals == 1 &&
    h.evals == 15) s!"subintervals {h.subintervals}, evals {h.evals}"

/-- `order := 3`: the fallback pair (3- and 7-point Gauss–Legendre, no shared nodes, so `3n + 1 =
10` evaluations per segment) still reaches `1e-10` on `∫₋₁¹ e^{−x²}` with `rtol = 1e-10`.
Observed: error `< 2.2e-16`,
estimate `1.38e-10`, `.converged`, 21 subintervals, 410 evaluations (the estimate `‖K - G‖` is
the error of the 3-point rule, so it is pessimistic). -/
def testIntegrateOrder3 : IO Unit := do
  let r := Quad.integrate (fun x : Float => Float.exp (-x * x)) (-1) 1 { rtol := 1e-10, order := 3 }
  expect "integrate order 3 converged" (r.status == .converged)
  expectNear "integrate order 3 e^{-x²}" r.value 1.493648265624854 1e-10
  expectEvals "integrate order 3" r 10


/-- The segment heap of `integrate` (GAP(N13)): after pushing the estimates `(7 k) mod 31`,
`k < 31` (a permutation of `0, …, 30`), the pops return them in decreasing order. -/
def testSegmentHeap : IO Unit := do
  let mut heap : Array (Impl.Quad.Segment Float Float) := #[]
  for k in [0:31] do
    heap := Impl.Quad.SegmentHeap.push heap
      { l := 0, r := 1, K := 0, err := ((7 * k) % 31).toFloat }
  let mut got : Array Float := #[]
  for _ in [0:31] do
    if h : 0 < heap.size then
      let p := Impl.Quad.SegmentHeap.popMax heap h
      got := got.push p.1.err
      heap := p.2
  let want : Array Float := (Array.range 31).reverse.map (·.toFloat)
  expect "segment heap pops in decreasing order" (got == want && heap.size == 0) s!"{got}"

/-! ## Axiom audit

The base theorems of the area depend only on the three standard axioms, except
`Rule.gaussLegendre_composite_error_le`, which also depends on `sorryAx` through the one
`Proof: hard` Theory bound (`Theory.Quad.gaussLegendre_composite_error_le_within`). -/

/--
info: 'SciLeanReborn.Quad.Rule.apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.apply_eq

/--
info: 'SciLeanReborn.Quad.Rule.composite_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.composite_eq

/--
info: 'SciLeanReborn.Quad.Rule.gaussLegendre_certified' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.gaussLegendre_certified

/--
info: 'SciLeanReborn.Quad.Rule.gaussLegendre_nodes_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.gaussLegendre_nodes_weights

/--
info: 'SciLeanReborn.Quad.Rule.gaussLegendre_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.gaussLegendre_exact

/--
info: 'SciLeanReborn.Quad.Rule.gaussLegendre_composite_error_le' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.gaussLegendre_composite_error_le

/--
info: 'SciLeanReborn.Quad.Rule.trapezoid_composite_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.trapezoid_composite_error_le

/--
info: 'SciLeanReborn.Quad.integrate_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integrate_converged

/--
info: 'SciLeanReborn.Quad.integrate_value_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integrate_value_eq

/--
info: 'SciLeanReborn.Quad.integrateOn_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integrateOn_univ

/--
info: 'SciLeanReborn.Quad.integral_univ_eq_transformed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integral_univ_eq_transformed

end SciLeanRebornTests.Quad

/-- Runs the Quadrature tests; throws on failure. -/
def SciLeanRebornTests.Quad.run : IO Unit := do
  testExactness
  testComposite
  testVector
  testEdge
  testGaussLegendre5
  testGaussLegendreStatus
  testGaussLegendreExact
  testGaussLegendreEmpty
  testClenshawCurtis
  testClenshawCurtisExact
  testGaussKronrod7
  testGaussKronrodFallback
  testSegmentHeap
  testIntegrateGaussian
  testIntegrateMoments
  testIntegrateSingular
  testIntegrateEdge
  testIntegrateOrder3
  testIntegrateOn
