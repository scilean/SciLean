import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# Interpolation tests

`Interp.chebyshevNodes` (through `Impl.Interp.chebyshevNodes` and the GAP(N17) cosine `rcosPi`) at
`Float`, against NumPy `(a + b) / 2 - (b - a) / 2 * cos((2 k + 1) π / (2 n))`
(`reference/plan_values.py`), to `1e-15`; the nodes increase and `n = 0`, `n = 1` are the empty
tensor and the midpoint.

`Interp1D` with `nearest` and `linear` (`eval`, `deriv`, `integral`, `uniform`) on the non-uniform
nodes `[0, 0.5, 1.5, 2, 3.5]` with values `[1, 2, -1, 0.5, 3]`: node reproduction, off-node, tie
and outside values against SciPy `interp1d(fill_value='extrapolate')` (and `numpy.interp` inside the
span), the slopes of the pieces (right-sided at interior nodes, left-sided at the last), exact
integrals of the extended functions, and `Float^[2]` values `(y, 2 y + 1)`. `sin` on `[0, π]` with
5/9/17 uniform nodes: the measured linear max errors and rates (about 4 per halving, NumPy gives
0.07038, 0.01885, 0.004792 and rates 3.73, 3.93). `Examples.uniformLinear` is `5.5`.

Entry points still to test: `cubicSpline`, `lagrange`, `Interp2D.eval`.
References: SciPy `CubicSpline`, `BarycentricInterpolator`, `RegularGridInterpolator`.
-/

open NumLean SciLeanReborn SciLeanRebornTests

/-- Compares the Chebyshev nodes `x` with the NumPy reference `ref` and checks that they increase. -/
def SciLeanRebornTests.Interp.checkNodes {n : ℕ} (name : String) (x : Float^[n])
    (ref : List Float) : IO Unit := do
  for h : i in 0...n do
    have hi : i < n := (Std.Rco.mem_iff.mp h).2
    expectNear s!"{name} node {i}" x[(⟨i, hi⟩ : Fin n)] ref[i]! 1e-15
    if h1 : i + 1 < n then
      expect s!"{name} nodes increase at {i}" (x[(⟨i, hi⟩ : Fin n)] < x[(⟨i + 1, h1⟩ : Fin n)])

namespace SciLeanRebornTests.Interp

/-- The queries, the SciPy `interp1d` references (`linear` with extrapolation, `nearest`), and the
slopes of the linear pieces (right-sided at interior nodes, left-sided at the last node). -/
def queries : List Float :=
  [-1.0, 0.0, 0.1, 0.25, 0.5, 1.0, 1.2, 1.5, 1.75, 2.0, 2.8, 3.5, 4.5]
def linRef : List Float :=
  [-1.0, 1.0, 1.2, 1.5, 2.0, 0.5, -0.09999999999999964, -1.0, -0.25, 0.5, 1.833333333333333, 3.0,
    4.666666666666667]
def nnRef : List Float := [1.0, 1.0, 1.0, 1.0, 2.0, 2.0, -1.0, -1.0, -1.0, 0.5, 3.0, 3.0, 3.0]
def slopeRef : List Float :=
  [2.0, 2.0, 2.0, 2.0, -3.0, -3.0, -3.0, 3.0, 3.0, 1.6666666666666667, 1.6666666666666667,
    1.6666666666666667, 1.6666666666666667]

/-- The test nodes and values. -/
def tx : Float^[5] := ⊞[0.0, 0.5, 1.5, 2.0, 3.5]
def ty : Float^[5] := ⊞[1.0, 2.0, -1.0, 0.5, 3.0]
/-- The same data with values in `Float^[2]`: `(y, 2 y + 1)`. -/
def ty2 : (Float^[2])^[5] :=
  Tensor.ofFn fun i : Fin 5 => ⊞[ty[i], 2 * ty[i] + 1]

/-- The integration intervals and the exact integrals of the extended `linear` and `nearest`
interpolants. -/
def intervals : List (Float × Float × Float × Float) :=
  [(0.0, 3.5, 3.75, 3.75), (0.2, 2.9, 2.0100000000000002, 1.7499999999999998),
    (-1.0, 0.3, 0.39, 1.35), (3.0, 5.0, 7.666666666666667, 6.0),
    (-0.5, 4.5, 7.833333333333334, 7.25), (1.0, 1.0, 0.0, 0.0)]

/-- Max error of the linear interpolant of `sin` on `[0, π]` with `m` uniform nodes, on a dense
grid. -/
def sinError (m : ℕ) : Float :=
  let xs : Float^[m] := Tensor.ofFn fun i : Fin m => 3.141592653589793 * i.val.toFloat / (m - 1).toFloat
  let ys : Float^[m] := Tensor.ofFn fun i : Fin m => Float.sin xs[i]
  let p := Interp.interp1D (.linear : Interp.Method Float) xs ys
  (List.range 2001).foldl (fun e k =>
    let x := 3.141592653589793 * k.toFloat / 2000.0
    max e (p.eval x - Float.sin x).abs) 0

end SciLeanRebornTests.Interp

/-- Runs the Interpolation tests; throws on failure. -/
def SciLeanRebornTests.Interp.run : IO Unit := do
  -- `nearest` and `linear` against SciPy
  let pl := Interp.interp1D (.linear : Interp.Method Float) Interp.tx Interp.ty
  let pn := Interp.interp1D (.nearest : Interp.Method Float) Interp.tx Interp.ty
  for (q, l, nn, d) in List.zip Interp.queries (List.zip Interp.linRef (List.zip Interp.nnRef
      Interp.slopeRef)) |>.map (fun (q, l, nn, d) => (q, l, nn, d)) do
    expectNear s!"linear eval {q} (interp1d)" (pl.eval q) l 1e-14
    expectNear s!"nearest eval {q} (interp1d)" (pn.eval q) nn 1e-15
    expectNear s!"linear deriv {q}" (pl.deriv q) d 1e-14
    expectNear s!"nearest deriv {q}" (pn.deriv q) 0 0
  -- node reproduction (both methods) and `numpy.interp` inside the span
  for h : i in 0...5 do
    have hi : i < 5 := (Std.Rco.mem_iff.mp h).2
    expectNear s!"linear node {i}" (pl.eval Interp.tx[(⟨i, hi⟩ : Fin 5)]) Interp.ty[(⟨i, hi⟩ : Fin 5)] 1e-15
    expectNear s!"nearest node {i}" (pn.eval Interp.tx[(⟨i, hi⟩ : Fin 5)]) Interp.ty[(⟨i, hi⟩ : Fin 5)] 0
  expectNear "numpy.interp 1.2" (pl.eval 1.2) (-0.09999999999999964) 1e-14
  -- integrals
  for (a, b, l, nn) in Interp.intervals do
    expectNear s!"linear integral [{a}, {b}]" (pl.integral a b) l 1e-13
    expectNear s!"nearest integral [{a}, {b}]" (pn.integral a b) nn 1e-13
  -- `Float^[2]` values `(y, 2 y + 1)`
  let pl2 := Interp.interp1D (.linear : Interp.Method (Float^[2])) Interp.tx Interp.ty2
  let pn2 := Interp.interp1D (.nearest : Interp.Method (Float^[2])) Interp.tx Interp.ty2
  for (q, l, nn, d) in List.zip Interp.queries (List.zip Interp.linRef (List.zip Interp.nnRef
      Interp.slopeRef)) |>.map (fun (q, l, nn, d) => (q, l, nn, d)) do
    let v := pl2.eval q
    expectNear s!"linear eval {q} Float^[2] [0]" v[(0 : Fin 2)] l 1e-14
    expectNear s!"linear eval {q} Float^[2] [1]" v[(1 : Fin 2)] (2 * l + 1) 1e-13
    let w := pn2.eval q
    expectNear s!"nearest eval {q} Float^[2] [0]" w[(0 : Fin 2)] nn 1e-15
    expectNear s!"nearest eval {q} Float^[2] [1]" w[(1 : Fin 2)] (2 * nn + 1) 1e-14
    expectNear s!"linear deriv {q} Float^[2] [1]" (pl2.deriv q)[(1 : Fin 2)] (2 * d) 1e-13
  for (a, b, l, nn) in Interp.intervals do
    expectNear s!"linear integral [{a}, {b}] Float^[2] [1]" (pl2.integral a b)[(1 : Fin 2)]
      (2 * l + (b - a)) 1e-12
    expectNear s!"nearest integral [{a}, {b}] Float^[2] [1]" (pn2.integral a b)[(1 : Fin 2)]
      (2 * nn + (b - a)) 1e-12
  -- `n = 0` and `n = 1`, every method
  let e : Float^[0] := Tensor.ofFn fun i : Fin 0 => i.elim0
  let one : Float^[1] := ⊞[2.0]
  let oney : Float^[1] := ⊞[7.0]
  for (name, m) in [("nearest", Interp.Method.nearest), ("linear", .linear),
      ("cubicSpline", .cubicSpline), ("lagrange", .lagrange)] do
    let p0 := Interp.interp1D m e e
    expectNear s!"{name} n=0 eval" (p0.eval 1.0) 0 0
    expectNear s!"{name} n=0 deriv" (p0.deriv 1.0) 0 0
    expectNear s!"{name} n=0 integral" (p0.integral 0.0 3.0) 0 0
    let p1 := Interp.interp1D m one oney
    expectNear s!"{name} n=1 eval" (p1.eval (-5.0)) 7 0
    expectNear s!"{name} n=1 deriv" (p1.deriv 2.0) 0 0
    expectNear s!"{name} n=1 integral" (p1.integral 1.0 4.0) 21 1e-14
  -- uniform nodes
  let u := Interp.Interp1D.uniform (.linear : Interp.Method Float) 0 1 (⊞[0.0, 1, 4, 9, 16] : Float^[5])
  for h : i in 0...5 do
    have hi : i < 5 := (Std.Rco.mem_iff.mp h).2
    expectNear s!"uniform node {i}" u.nodes[(⟨i, hi⟩ : Fin 5)] (i.toFloat / 4) 1e-15
  let u1 := Interp.Interp1D.uniform (.linear : Interp.Method Float) 3 9 (⊞[1.0] : Float^[1])
  expectNear "uniform n=1 node" u1.nodes[(0 : Fin 1)] 3 0
  expectNear "Examples.uniformLinear" Examples.uniformLinear 5.5 1e-12
  -- `sin` on `[0, π]`, 5/9/17 uniform nodes: measured max errors and rates
  let e5 := Interp.sinError 5
  let e9 := Interp.sinError 9
  let e17 := Interp.sinError 17
  IO.println s!"linear sin max errors: {e5} {e9} {e17}; rates {e5 / e9} {e9 / e17}"
  expect "linear sin rate 5→9" (3.5 ≤ e5 / e9 && e5 / e9 ≤ 4.2) s!"{e5 / e9}"
  expect "linear sin rate 9→17" (3.7 ≤ e9 / e17 && e9 / e17 ≤ 4.2) s!"{e9 / e17}"
  expect "linear sin errors" (e5 ≤ 0.0704 && e17 ≤ 0.0048)
  Interp.checkNodes "chebyshevNodes 5 (-1) 1" (Interp.chebyshevNodes 5 (-1.0) 1.0)
    [-0.9510565162951535, -0.5877852522924731, -6.123233995736766e-17, 0.587785252292473,
      0.9510565162951535]
  Interp.checkNodes "chebyshevNodes 20 0 3" (Interp.chebyshevNodes 20 0.0 3.0)
    [0.00462399940030811, 0.041445119403485275, 0.11418070123307, 0.22103975346886173,
      0.35939105159995366, 0.5258279275047244, 0.7162521529260766, 0.9259748514523652,
      1.149831954216142, 1.3823113564082325, 1.6176886435917672, 1.850168045783858,
      2.0740251485476344, 2.283747847073923, 2.4741720724952754, 2.6406089484000463,
      2.7789602465311383, 2.88581929876693, 2.9585548805965147, 2.995376000599692]
  -- n = 1: the midpoint `(a + b) / 2` (the cosine of `π / 2`, about `6e-17`)
  let one : Float^[1] := Interp.chebyshevNodes 1 2.0 6.0
  expectNear "chebyshevNodes 1 2 6" one[(0 : Fin 1)] 4 1e-15
  -- n = 0: the empty tensor
  let none : Float^[0] := Interp.chebyshevNodes 0 0.0 1.0
  expect "chebyshevNodes 0" (decide (none.size = 0))
