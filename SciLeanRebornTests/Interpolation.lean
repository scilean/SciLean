import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# Interpolation tests

`Interp.chebyshevNodes` (through `Impl.Interp.chebyshevNodes` and the GAP(N17) cosine `rcosPi`) at
`Float`, against NumPy `(a + b) / 2 - (b - a) / 2 * cos((2 k + 1) π / (2 n))`
(`reference/plan_values.py`), to `1e-15`; the nodes increase and `n = 0`, `n = 1` are the empty
tensor and the midpoint.

Entry points still to test: `Interp.interp1D`, `Interp1D.eval`/`deriv`/`integral`, `Interp2D.eval`.
References: SciPy `interp1d`, `CubicSpline`, `BarycentricInterpolator`, `RegularGridInterpolator`.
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

/-- Runs the Interpolation tests; throws on failure. -/
def SciLeanRebornTests.Interp.run : IO Unit := do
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
