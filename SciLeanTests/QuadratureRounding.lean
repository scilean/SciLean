/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanTests.Check

/-!
# Quadrature: rounding bounds at `Float`

Run-time check of `Quad.Rule.composite_rounding_integral_le` (`SciLean/Quadrature/CompositeRounding.lean`)
at `R := Float`: the observed error `|r.composite m f a b - ∫ₐᵇ g|` of the composite trapezoid rule
(`d = 1`) and of the composite 5-point Gauss–Legendre rule (`d = 9`) is at most `safety` times the
bound `convergence + ruleData + rounding`, which `headlineBound` evaluates in `Float`.

`headlineBound` mirrors, term by term, the `let` constants of the theorem (`E₀, Ex, Eh, ρ, S, Es,
Ep` and the three terms). Inputs:
* `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁴`, an upper bound of `2⁻¹⁰⁷⁵` (not representable), so `η ≤ u`;
* `εf` for `exp`: an accuracy assumed for libm, `|fl (exp x) - exp x| ≤ 2 u eˣ` (libm is not
  correctly rounded; this is an assumption of the test, not a theorem); for a polynomial, the
  Horner bound `γ_{2d} ∑ |cᵢ| |x|ⁱ`;
* `G`, `L`, `M` from the maxima of `g`, `g'`, `g^{(d+1)}` over the interval widened by a relative
  `1e-9` (the evaluation points lie within `Ex ≈ 1e-14` of `[a, b]`); `M = 0` for a polynomial of
  degree `≤ d`;
* `W₀ = 2` (positive weights summing to `2`), and `W = 2 + n δ` (`|ŵᵢ| ≤ wᵢ + δ`);
* `δ = 0` for the trapezoid rule (nodes and weights are exact in `Float`); for
  `(Rule.gaussLegendre 5 1e-12).rule`, `δ` is the measured distance of its nodes and weights to
  the NumPy values of `testGaussLegendre5` in `SciLeanTests/Quadrature.lean`, plus a margin of
  `5e-16` (the NumPy values are themselves rounded).

References: for a polynomial, `∑ cᵢ (b^{i+1} - a^{i+1}) / (i + 1)` computed in `Float` (error a few
`u` times the integral); for `exp`, `exp b - exp a` (error about `u eᵇ`). Both reference errors are
far below the bounds, and are covered by the safety factor `2`.

The grid finiteness (`Rule.CompositeFinite`) is checked by computing `ROps.isFinite` of `b - a`,
`(m : Float)`, `2`, of `a_k + b_k`, `b_k - a_k` and every evaluation point, for every panel, and the
result is checked finite. For the polynomial cases with an exact rule (the trapezoid, and the
Gauss–Legendre rule with a tiny `δ`) the bound is pure rounding plus a tiny rule-data term, so it
is also checked not to be vacuous: below `1e-10` for the trapezoid polynomial and `1e-8` for the
Gauss–Legendre polynomial, for `m ≤ 100` (it grows linearly in `m`, as
`m u A W G`, and is `3e-10` at `m = 1000`).

Observed error / bound (printed by the test under `rounding …`; `m = 1, 10, 100, 1000`):
* trapezoid, `3 + 2x` on `[2, 3]`: observed `0, 0, 9e-16, 0`; bound `3.9e-13, 3.0e-12, 2.9e-11,
  2.9e-10` (pure rounding; it grows like `m u A W G`);
* trapezoid, `exp` on `[0.5, 1.5]`: observed `2.3e-1, 2.4e-3, 2.4e-5, 2.4e-7`; bound `9.0, 9.0e-2,
  9.0e-4, 9.0e-6` (the generic convergence term with `d = 1`, `(W₀/2 + 1) H h² M`; the sharper
  constant is `1/12`), rounding part `1.8e-13 … 7.4e-11`;
* Gauss–Legendre 5, degree-9 polynomial on `[1, 2]`: observed `1.4e-14` (all `m`); bound
  `7.6e-11, 1.8e-10, 1.3e-9, 1.2e-8` (`δ = 7.2e-16`, rule-data part `1e-12 … 2e-12`);
* Gauss–Legendre 5, `exp` on `[0.5, 1.5]`: observed `1.1e-12, 8.9e-16, 8.9e-16, 4.4e-15`; bound
  `2.5e-5, 8.6e-13, 7.5e-12, 7.4e-11`.
The bounds are crude (the constants are those of the proof), so the observed errors are far below
them.
-/

namespace SciLeanTests.QuadRounding

open NumLean SciLean SciLeanTests

/-- `x` in scientific notation with three significant digits (`Float.toString` prints six decimals
only, which hides the sizes here). -/
def sci (x : Float) : String :=
  if x == 0 then "0" else if x.isNaN || x.isInf then toString x else
    let e := (Float.log10 x.abs).floor
    let mant := x / Float.pow 10 e
    -- rounding to three digits may give `10.0`
    let mant := (mant * 100).round / 100
    s!"{mant}e{e.toInt64}"

/-- The unit roundoff `2⁻⁵³` of `Float`. -/
def uF : Float := Float.pow 2 (-53)

/-- An upper bound `2⁻¹⁰⁷⁴` of the underflow bound `2⁻¹⁰⁷⁵` of `Float`. -/
def ηF : Float := Float.ofBits 1

/-- `γₖ = k u / (1 - k u)`. -/
def gammaF (u : Float) (k : Float) : Float := k * u / (1 - k * u)

/-- `k!` in `Float`. -/
def factF : Nat → Float
  | 0 => 1
  | k + 1 => (k + 1).toFloat * factF k

/-- `x ^ k` by repeated multiplication. -/
def powF (x : Float) : Nat → Float
  | 0 => 1
  | k + 1 => x * powF x k

/-- The bound of `Rule.composite_rounding_integral_le` in `Float`, as the triple
`(convergence, ruleData, rounding)`. The `let`s are those of the theorem: `H = b - a`,
`A = |a| + |b|`, `E₀`, `Ex`, `Eh`, `ρ`, `S`, `Es`, `Ep` and `h = H / m`; `W₀` is the weight sum of
the exact rule, `W` that of the rule, `M` the bound of the `(d+1)`-th derivative, `δ` the distance of
the rule data. -/
def headlineBound (n m d : Nat) (u η a b W₀ W εf L G M δ : Float) : Float × Float × Float :=
  let mf := m.toFloat
  let nf := n.toFloat
  let H := b - a
  let A := a.abs + b.abs
  let γ := gammaF u
  let E₀ := γ 20 * (A + H) + 3 * (mf * η)
  let Ex := 3 * E₀ + 4 * u * (2 * A + H) + 4 * η
  let Eh := 6 / 5 * E₀ + 2 * u * H + η
  let ρ := H / (2 * mf)
  let S := (1 + u) * W * (εf + L * Ex) + u * (W * G) + nf * η
  let Es := γ (n - 1).toFloat * (W * G + S) + S
  let Ep := (1 + u) * (Eh * (W * G + Es) + ρ * Es) + u * (ρ * (W * G)) + η
  let h := H / mf
  let convergence := (W₀ / 2 + 1) / factF d * H * powF h (d + 1) * M
  let ruleData := H / 2 * (nf * G + W * L * (h / 2)) * δ
  let rounding := γ (m - 1).toFloat * (H * W * G / 2 + mf * Ep) + mf * Ep
  (convergence, ruleData, rounding)

/-- `Rule.CompositeFinite`, by computing `ROps.isFinite` of the grid values of the `Float`
computation: `b - a`, `(m : Float)`, `2`, and for each panel `a_k + b_k`, `b_k - a_k` and every
evaluation point. -/
def gridFinite {n : Nat} (r : Quad.Rule Float n) (m : Nat) (a b : Float) : Bool := Id.run do
  let h := (b - a) / m.toFloat
  let mut ok := ROps.isFinite (b - a) && ROps.isFinite m.toFloat && ROps.isFinite (2 : Float)
  for k in [0:m] do
    let ak := a + k.toFloat * h
    let bk := a + (k.toFloat + 1) * h
    ok := ok && ROps.isFinite (ak + bk) && ROps.isFinite (bk - ak)
    for i in [0:n] do
      ok := ok && ROps.isFinite ((ak + bk) / 2 + (bk - ak) / 2 * r.nodes[i]!)
  return ok

/-- The safety factor on the bound. The bound is an upper bound with crude constants, so the
observed error is far below it (see the table in the output); `2` only absorbs the error of the
reference values. -/
def safety : Float := 2

/-- One case: the observed error `|r.composite m f a b - ref|` is at most `safety` times the bound,
the grid and the result are finite, and (if `cap` is given) the bound is below `cap` for `m ≤ 100`. Prints
`rounding <name> m=<m> observed=<..> bound=<..>`. -/
def checkCase {n : Nat} (name : String) (r : Quad.Rule Float n) (d : Nat) (f : Float → Float)
    (a b ref W₀ W εf L G M δ : Float) (ms : List Nat) (cap : Option Float) : IO Unit := do
  for m in ms do
    let got := r.composite m f a b
    let observed := (got - ref).abs
    let (c, rd, rn) := headlineBound n m d uF ηF a b W₀ W εf L G M δ
    let bound := c + rd + rn
    IO.println s!"rounding {name} m={m} observed={sci observed} bound={sci bound} \
      (convergence {sci c}, ruleData {sci rd}, rounding {sci rn})"
    expect s!"{name} m={m}: grid finite" (gridFinite r m a b)
    expect s!"{name} m={m}: result finite" (ROps.isFinite got)
    expect s!"{name} m={m}: observed ≤ {safety} * bound" (observed ≤ safety * bound)
      s!"observed {sci observed}, bound {sci bound}"
    if let some cap := cap then
      if m ≤ 100 then
        expect s!"{name} m={m}: bound not vacuous" (bound < cap) s!"bound {sci bound}"

/-- Horner evaluation of `∑ cᵢ xⁱ` (`cs` is the list of coefficients `c₀, c₁, …`). -/
def horner (cs : List Float) (x : Float) : Float :=
  cs.reverse.foldl (fun acc c => acc * x + c) 0

/-- The exact integral of `∑ cᵢ xⁱ` on `[a, b]`, computed in `Float`. -/
def polyIntegral (cs : List Float) (a b : Float) : Float :=
  (cs.zipIdx.map fun (c, i) => c * (powF b (i + 1) - powF a (i + 1)) / (i + 1).toFloat).foldl
    (· + ·) 0

/-- The constants `(εf, L, G)` of the Horner evaluation of a polynomial on `[a, b]` widened by a
relative `1e-9`: `εf = γ_{2d} ∑ |cᵢ| xₘⁱ`, `L = ∑ i |cᵢ| xₘⁱ⁻¹` and `G = ∑ |cᵢ| xₘⁱ`, with
`xₘ = max |a| |b| (1 + 1e-9)`. -/
def polyConstants (cs : List Float) (d : Nat) (a b : Float) : Float × Float × Float :=
  let xm := (if a.abs ≤ b.abs then b.abs else a.abs) * (1 + 1e-9)
  let G := (cs.zipIdx.map fun (c, i) => c.abs * powF xm i).foldl (· + ·) 0
  let L := (cs.zipIdx.map fun (c, i) =>
    if i = 0 then 0 else i.toFloat * c.abs * powF xm (i - 1)).foldl (· + ·) 0
  (gammaF uF (2 * d).toFloat * G, L, G)

/-- The composite trapezoid rule (`d = 1`, `δ = 0`) on a linear polynomial on `[2, 3]` and on `exp`
on `[0.5, 1.5]`, `m = 1, 10, 100, 1000`. -/
def testTrapezoid : IO Unit := do
  let r : Quad.Rule Float 2 := Quad.Rule.trapezoid
  let ms := [1, 10, 100, 1000]
  -- polynomial: `3 + 2x`, exact integral `8` on `[2, 3]`
  let cs : List Float := [3, 2]
  let (εf, L, G) := polyConstants cs 1 2 3
  checkCase "trapezoid poly" r 1 (horner cs) 2 3 (polyIntegral cs 2 3) 2 2 εf L G 0 0 ms (some 1e-10)
  -- `exp` on `[0.5, 1.5]`: libm accuracy assumed `2 u eˣ`
  let b : Float := 1.5
  let eb := Float.exp b * (1 + 1e-9)
  checkCase "trapezoid exp" r 1 Float.exp 0.5 b (Float.exp b - Float.exp 0.5) 2 2 (2 * uF * eb)
    eb eb eb 0 ms none

/-- The composite 5-point Gauss–Legendre rule (`d = 9`) on a polynomial of degree `9` on `[1, 2]`
and on `exp` on `[0.5, 1.5]`, `m = 1, 10, 100, 1000`; `δ` is the measured distance to the NumPy
nodes and weights plus a margin. -/
def testGaussLegendre : IO Unit := do
  let r := (Quad.Rule.gaussLegendre 5 1e-12).rule
  let xs : Array Float :=
    #[-0.906179845938664, -0.5384693101056831, 0, 0.5384693101056831, 0.906179845938664]
  let ws : Array Float :=
    #[0.23692688505618928, 0.4786286704993663, 0.5688888888888887, 0.4786286704993663,
      0.23692688505618928]
  let mut dist : Float := 0
  for j in [0:5] do
    dist := max dist (r.nodes[j]! - xs[j]!).abs
    dist := max dist (r.weights[j]! - ws[j]!).abs
  let δ := dist + 5e-16
  IO.println s!"rounding gaussLegendre 5: measured distance {sci dist}, δ = {sci δ}"
  let W := 2 + 5 * δ
  let ms := [1, 10, 100, 1000]
  -- polynomial of degree 9 with exactly representable coefficients
  let cs : List Float := [1, -2, 0.5, 0.25, -1, 2, 0.125, -0.5, 1, 0.25]
  let (εf, L, G) := polyConstants cs 9 1 2
  checkCase "gaussLegendre 5 poly" r 9 (horner cs) 1 2 (polyIntegral cs 1 2) 2 W εf L G 0 δ ms (some 1e-8)
  let b : Float := 1.5
  let eb := Float.exp b * (1 + 1e-9)
  checkCase "gaussLegendre 5 exp" r 9 Float.exp 0.5 b (Float.exp b - Float.exp 0.5) 2 W
    (2 * uF * eb) eb eb eb δ ms none

/-- Run-time tests of the rounding bound. -/
def run : IO Unit := do
  testTrapezoid
  testGaussLegendre

end SciLeanTests.QuadRounding
