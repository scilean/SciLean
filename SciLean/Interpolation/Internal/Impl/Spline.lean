/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Impl.Piecewise
public import SciLean.LinearAlgebra.Internal.Impl.Tridiagonal

/-!
# Cubic splines

The cubic spline of `Interp1D` in moment form: the second derivatives `Mᵢ` (the moments) at the
nodes solve a tridiagonal system, and on `[xᵢ, xᵢ₊₁]`, with `h = xᵢ₊₁ − xᵢ`, `A = (xᵢ₊₁ − x)/h` and
`B = (x − xᵢ)/h`, the spline is
`A • yᵢ + B • yᵢ₊₁ + (h²/6) • ((A³ − A) • Mᵢ + (B³ − B) • Mᵢ₊₁)`.

The moment rows are scaled as in `Theory.Interp.SplineMomentEq`: with `hᵢ = xᵢ₊₁ − xᵢ` and the
divided differences `δᵢ = (yᵢ₊₁ − yᵢ)/hᵢ`, row `i` is
`hᵢ₋₁ Mᵢ₋₁ + 2 (hᵢ₋₁ + hᵢ) Mᵢ + hᵢ Mᵢ₊₁ = 6 (δᵢ − δᵢ₋₁)`. The boundary conditions give
(`splineMoments`):

* `natural`: `M₀ = Mₙ₋₁ = 0`, and the interior rows `1 … n − 2` (size `n − 2`) by
  `Tridiagonal.solve`.
* `clamped d0 dn`: all `n` rows, with the end rows `2 h₀ M₀ + h₀ M₁ = 6 (δ₀ − d0)` and
  `hₙ₋₂ Mₙ₋₂ + 2 hₙ₋₂ Mₙ₋₁ = 6 (dn − δₙ₋₂)` (the missing divided difference is replaced by the end
  slope).
* `notAKnot`: for `n = 2` zero moments (the interpolant is linear, as SciPy), for `n = 3` the
  parabola `Mᵢ = 2 (δ₁ − δ₀)/(h₀ + h₁)`, for `n ≥ 4` the system for `M₁ … Mₙ₋₂` with `M₀`, `Mₙ₋₁`
  eliminated by the not-a-knot conditions (the first row `(h₀+h₁)(h₀+2h₁) M₁ + (h₁²−h₀²) M₂ =
  h₁ r₁`, the last `(hₙ₋₃²−hₙ₋₂²) Mₙ₋₃ + (hₙ₋₃+hₙ₋₂)(2hₙ₋₃+hₙ₋₂) Mₙ₋₂ = hₙ₋₃ rₙ₋₂`, with
  `rᵢ = 6 (δᵢ − δᵢ₋₁)`), then `M₀ = ((h₀+h₁) M₁ − h₀ M₂)/h₁` and
  `Mₙ₋₁ = ((hₙ₋₃+hₙ₋₂) Mₙ₋₂ − hₙ₋₂ Mₙ₋₃)/hₙ₋₃`.
* `periodic`: for `n = 2` zero moments, for `n ≥ 3` the cyclic system of size `n − 1` for
  `M₀ … Mₙ₋₂` by `Tridiagonal.solveCyclic` (row `0` couples to `Mₙ₋₂`), and `Mₙ₋₁ = M₀`. The values
  are used as given (`yₙ₋₁ = y₀` is expected).

If a solve returns `none` (never for strictly increasing nodes) the moments are zero, that is the
piecewise linear interpolant, which still interpolates the data.

The base `Interp1D` stores data only, so `eval`, `deriv` and `integral` recompute the moments at
every call: `O(n)` per call. Question for Tomáš: a fit/eval split (compute the moments once) is
the expected answer; it is an API change.
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Interp SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

namespace Spline

variable {n : ℕ}

/-- The node `xᵢ` as a function of a natural index (`0` outside the nodes). -/
def nodeN (xs : R^[n]) (i : ℕ) : R := if h : i < n then xs.get ⟨i, h⟩ else 0

/-- The value `yᵢ` as a function of a natural index (`0` outside the nodes). -/
def valN (ys : Y^[n]) (i : ℕ) : Y := if h : i < n then ys.get ⟨i, h⟩ else 0

/-- The spacing `hᵢ = xᵢ₊₁ − xᵢ`. -/
def spacing (xs : R^[n]) (i : ℕ) : R := nodeN xs (i + 1) - nodeN xs i

/-- The divided difference `δᵢ = (yᵢ₊₁ − yᵢ)/hᵢ`. -/
def divDiff (xs : R^[n]) (ys : Y^[n]) (i : ℕ) : Y :=
  (1 / spacing xs i) • (valN ys (i + 1) - valN ys i)

/-- The spacing to the left of the node `i`, `0` for the first node (the clamped system). -/
def hPrev (xs : R^[n]) (i : ℕ) : R := if i = 0 then 0 else spacing xs (i - 1)

/-- The spacing to the right of the node `i`, `0` for the last node (the clamped system). -/
def hNext (xs : R^[n]) (i : ℕ) : R := if i + 1 < n then spacing xs i else 0

/-- The zero moments: the piecewise linear interpolant. -/
def zeroMoments : Y^[n] :=
  letI : Inhabited Y := ⟨0⟩
  Tensor.ofFn fun _ => 0

/-- The sub-diagonal of the natural system (the interior rows `1 … n - 2`, row `k` for node
`k + 1`): `hₖ`. -/
def naturalLower (xs : R^[n]) : R^[n - 2] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) => spacing xs k.1

/-- The diagonal of the natural system: `2 (hₖ + hₖ₊₁)`. -/
def naturalDiag (xs : R^[n]) : R^[n - 2] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) => 2 * (spacing xs k.1 + spacing xs (k.1 + 1))

/-- The super-diagonal of the natural system: `hₖ₊₁`. -/
def naturalUpper (xs : R^[n]) : R^[n - 2] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) => spacing xs (k.1 + 1)

/-- The right-hand side of the natural system: `6 (δₖ₊₁ − δₖ)`. -/
def naturalRhs (xs : R^[n]) (ys : Y^[n]) : Y^[n - 2] :=
  letI : Inhabited Y := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) => (6 : R) • (divDiff xs ys (k.1 + 1) - divDiff xs ys k.1)

/-- Natural moments: `M₀ = Mₙ₋₁ = 0` and the interior rows by the Thomas algorithm. -/
def naturalMoments (xs : R^[n]) (ys : Y^[n]) : Y^[n] :=
  letI : Inhabited Y := ⟨0⟩
  match Tridiagonal.solve (naturalLower xs) (naturalDiag xs) (naturalUpper xs)
      (naturalRhs xs ys) with
  | some z => Tensor.ofFn fun i : Fin n => if i.1 = 0 ∨ i.1 + 1 = n then 0 else valN z (i.1 - 1)
  | none => zeroMoments

/-- The sub-diagonal of the clamped system (all `n` rows): the spacing to the left, `0` for the
first node. -/
def clampedLower (xs : R^[n]) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin n => hPrev xs i.1

/-- The diagonal of the clamped system: `2 (hᵢ₋₁ + hᵢ)`, with the missing spacing `0` at the
ends. -/
def clampedDiag (xs : R^[n]) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin n => 2 * (hPrev xs i.1 + hNext xs i.1)

/-- The super-diagonal of the clamped system: the spacing to the right, `0` for the last node. -/
def clampedUpper (xs : R^[n]) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin n => hNext xs i.1

/-- The right-hand side of the clamped system: `6 (δᵢ − δᵢ₋₁)`, with `δₙ₋₁ := dn` and
`δ₋₁ := d0`. -/
def clampedRhs (d0 dn : Y) (xs : R^[n]) (ys : Y^[n]) : Y^[n] :=
  letI : Inhabited Y := ⟨0⟩
  Tensor.ofFn fun i : Fin n =>
    (6 : R) • ((if i.1 + 1 < n then divDiff xs ys i.1 else dn) -
      (if i.1 = 0 then d0 else divDiff xs ys (i.1 - 1)))

/-- Clamped moments with end slopes `d0`, `dn`: the full system. -/
def clampedMoments (d0 dn : Y) (xs : R^[n]) (ys : Y^[n]) : Y^[n] :=
  match Tridiagonal.solve (clampedLower xs) (clampedDiag xs) (clampedUpper xs)
      (clampedRhs d0 dn xs ys) with
  | some z => z
  | none => zeroMoments

/-- The sub-diagonal of the reduced not-a-knot system (`n ≥ 4`; row `k` for the node `k + 1`):
`hₖ`, and `hₙ₋₃² − hₙ₋₂²` in the last row. -/
def notAKnotLower (xs : R^[n]) : R^[n - 2] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) =>
    if k.1 + 1 = n - 2 then spacing xs (n - 3) ^ 2 -
      spacing xs (n - 2) ^ 2 else spacing xs k.1

/-- The diagonal of the reduced not-a-knot system: `(h₀+h₁)(h₀+2h₁)` in the first row,
`(hₙ₋₃+hₙ₋₂)(2hₙ₋₃+hₙ₋₂)` in the last, `2 (hₖ + hₖ₊₁)` otherwise. -/
def notAKnotDiag (xs : R^[n]) : R^[n - 2] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) =>
    if k.1 = 0 then (spacing xs 0 + spacing xs 1) * (spacing xs 0 + 2 * spacing xs 1)
    else if k.1 + 1 = n - 2 then
      (spacing xs (n - 3) + spacing xs (n - 2)) * (2 * spacing xs (n - 3) + spacing xs (n - 2))
    else 2 * (spacing xs k.1 + spacing xs (k.1 + 1))

/-- The super-diagonal of the reduced not-a-knot system: `h₁² − h₀²` in the first row, `hₖ₊₁`
otherwise. -/
def notAKnotUpper (xs : R^[n]) : R^[n - 2] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) =>
    if k.1 = 0 then spacing xs 1 ^ 2 - spacing xs 0 ^ 2
    else spacing xs (k.1 + 1)

/-- The right-hand side of the reduced not-a-knot system: `6 (δₖ₊₁ − δₖ)`, scaled by `h₁` in the
first row and by `hₙ₋₃` in the last. -/
def notAKnotRhs (xs : R^[n]) (ys : Y^[n]) : Y^[n - 2] :=
  letI : Inhabited Y := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 2) =>
    if k.1 = 0 then spacing xs 1 • ((6 : R) • (divDiff xs ys 1 - divDiff xs ys 0))
    else if k.1 + 1 = n - 2 then
      spacing xs (n - 3) • ((6 : R) • (divDiff xs ys (n - 2) - divDiff xs ys (n - 3)))
    else (6 : R) • (divDiff xs ys (k.1 + 1) - divDiff xs ys k.1)

/-- Not-a-knot moments: zero for `n < 3`, the parabola for `n = 3`, and for `n ≥ 4` the reduced
system on `M₁ … Mₙ₋₂` with `M₀` and `Mₙ₋₁` eliminated. -/
def notAKnotMoments (xs : R^[n]) (ys : Y^[n]) : Y^[n] :=
  letI : Inhabited R := ⟨0⟩
  letI : Inhabited Y := ⟨0⟩
  if n < 3 then zeroMoments
  else if n = 3 then
    Tensor.ofFn fun _ : Fin n =>
      (2 / (spacing xs 0 + spacing xs 1)) • (divDiff xs ys 1 - divDiff xs ys 0)
  else
    match Tridiagonal.solve (notAKnotLower xs) (notAKnotDiag xs) (notAKnotUpper xs)
        (notAKnotRhs xs ys) with
    | some z =>
      Tensor.ofFn fun i : Fin n =>
        if i.1 = 0 then
          (1 / spacing xs 1) • ((spacing xs 0 + spacing xs 1) • valN z 0 - spacing xs 0 • valN z 1)
        else if i.1 + 1 = n then
          (1 / spacing xs (n - 3)) • ((spacing xs (n - 3) + spacing xs (n - 2)) • valN z (n - 3) -
            spacing xs (n - 2) • valN z (n - 4))
        else valN z (i.1 - 1)
    | none => zeroMoments

/-- The sub-diagonal of the periodic cyclic system (size `n − 1`, row `k` for the node `k`): the
spacing to the left, `hₙ₋₂` for row `0`. -/
def periodicLower (xs : R^[n]) : R^[n - 1] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 1) => spacing xs (if k.1 = 0 then n - 2 else k.1 - 1)

/-- The diagonal of the periodic cyclic system: `2 (hₖ₋₁ + hₖ)`, with `h₋₁ = hₙ₋₂`. -/
def periodicDiag (xs : R^[n]) : R^[n - 1] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 1) =>
    2 * (spacing xs (if k.1 = 0 then n - 2 else k.1 - 1) + spacing xs k.1)

/-- The super-diagonal of the periodic cyclic system: `hₖ`. -/
def periodicUpper (xs : R^[n]) : R^[n - 1] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 1) => spacing xs k.1

/-- The right-hand side of the periodic cyclic system: `6 (δₖ − δₖ₋₁)`, with `δ₋₁ = δₙ₋₂`. -/
def periodicRhs (xs : R^[n]) (ys : Y^[n]) : Y^[n - 1] :=
  letI : Inhabited Y := ⟨0⟩
  Tensor.ofFn fun k : Fin (n - 1) =>
    (6 : R) • (divDiff xs ys k.1 - divDiff xs ys (if k.1 = 0 then n - 2 else k.1 - 1))

/-- Periodic moments: zero for `n < 3`; otherwise the cyclic system of size `n - 1`, and
`Mₙ₋₁ = M₀`. -/
def periodicMoments (xs : R^[n]) (ys : Y^[n]) : Y^[n] :=
  letI : Inhabited Y := ⟨0⟩
  if n < 3 then zeroMoments
  else
    match Tridiagonal.solveCyclic (periodicLower xs) (periodicDiag xs) (periodicUpper xs)
        (periodicRhs xs ys) with
    | some z => Tensor.ofFn fun i : Fin n => valN z (if i.1 + 1 = n then 0 else i.1)
    | none => zeroMoments

/-- The moments (second derivatives at the nodes) of the cubic spline with boundary condition `bc`;
see the module docstring. -/
def splineMoments (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) : Y^[n] :=
  match bc with
  | .natural => naturalMoments xs ys
  | .clamped d0 dn => clampedMoments d0 dn xs ys
  | .notAKnot => notAKnotMoments xs ys
  | .periodic => periodicMoments xs ys

/-- The spline with moments `M` at `x`, on `n ≥ 2` nodes: the moment-form cubic of the piece of
`x`, extended outside the span. -/
def splineEvalWith (xs : R^[n]) (ys M : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => firstValue ys
  | some (i, j) =>
    let h : R := xs.get j - xs.get i
    let A : R := (xs.get j - x) / h
    let B : R := (x - xs.get i) / h
    A • ys.get i + B • ys.get j +
      (h ^ 2 / 6) • ((A ^ 3 - A) • M.get i + (B ^ 3 - B) • M.get j)

/-- The derivative of the spline with moments `M` at `x`, on `n ≥ 2` nodes:
`(yⱼ − yᵢ)/h + (h/6) • ((3B² − 1) • Mⱼ − (3A² − 1) • Mᵢ)`. -/
def splineDerivWith (xs : R^[n]) (ys M : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => 0
  | some (i, j) =>
    let h : R := xs.get j - xs.get i
    let A : R := (xs.get j - x) / h
    let B : R := (x - xs.get i) / h
    (1 / h) • (ys.get j - ys.get i) +
      (h / 6) • ((3 * B ^ 2 - 1) • M.get j - (3 * A ^ 2 - 1) • M.get i)

/-- The integrals of the first `k` pieces: `hᵢ (yᵢ + yᵢ₊₁)/2 − hᵢ³ (Mᵢ + Mᵢ₊₁)/24` summed. -/
def splineCumulative (xs : R^[n]) (ys M : Y^[n]) (k : ℕ) : Y := Id.run do
  let mut acc : Y := 0
  for_all_fast hk : j in 0...k do
    if h : j + 1 < n then
      let hj : R := xs.get ⟨j + 1, h⟩ - xs.get ⟨j, by omega⟩
      acc := acc + (hj / 2) • (ys.get ⟨j, by omega⟩ + ys.get ⟨j + 1, h⟩) -
        (hj ^ 3 / 24) • (M.get ⟨j, by omega⟩ + M.get ⟨j + 1, h⟩)
  return acc

/-- The antiderivative `∫_{x₀}^{x}` of the spline with moments `M`, on `n ≥ 2` nodes: the
cumulated integrals of the pieces before the piece of `x`, plus the integral from the left node of
the piece to `x`, `s = x − xᵢ`, of the (extended) piece. -/
def splineAntiWith (xs : R^[n]) (ys M : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => 0
  | some (i, j) =>
    let h : R := xs.get j - xs.get i
    let A : R := (xs.get j - x) / h
    let B : R := (x - xs.get i) / h
    let s : R := x - xs.get i
    splineCumulative xs ys M i.1 + (s - s ^ 2 / (2 * h)) • ys.get i +
      (s ^ 2 / (2 * h)) • ys.get j +
      (h ^ 3 / 6) • ((A ^ 2 / 2 - (A ^ 2) ^ 2 / 4 - 1 / 4) • M.get i +
        ((B ^ 2) ^ 2 / 4 - B ^ 2 / 2) • M.get j)

end Spline

namespace Interp1D

variable {n : ℕ}

/-- Cubic spline value on `n ≥ 2` nodes: the moment-form piece (`Spline.splineEvalWith`) with the
moments of `Spline.splineMoments bc`, recomputed at every call (`O(n)`; a fit/eval split is a
question for Tomáš). -/
def cubicSplineEval (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  Spline.splineEvalWith xs ys (Spline.splineMoments bc xs ys) x

/-- Derivative of the cubic spline on `n ≥ 2` nodes (the piece derivative), with the moments
recomputed at every call. -/
def cubicSplineDeriv (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  Spline.splineDerivWith xs ys (Spline.splineMoments bc xs ys) x

/-- Exact integral of the cubic spline over `[a, b]` on `n ≥ 2` nodes: `F b − F a` for the exact
antiderivative `F` (`Spline.splineAntiWith`), with the moments computed once per call. -/
def cubicSplineIntegral (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) (a b : R) : Y :=
  let M := Spline.splineMoments bc xs ys
  Spline.splineAntiWith xs ys M b - Spline.splineAntiWith xs ys M a

end Interp1D

end SciLean.Impl.Interp
