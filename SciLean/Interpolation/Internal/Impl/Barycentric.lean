/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar
public import SciLean.Quadrature.Internal.Impl.Gauss
public import SciLean.Quadrature.Internal.Impl.Rule

/-!
# Barycentric Lagrange interpolation

The polynomial of degree `< n` through the data `(xᵢ, yᵢ)` in the second barycentric form
`p(x) = (∑ wᵢ/(x − xᵢ) • yᵢ) / ∑ wᵢ/(x − xᵢ)` with the weights `wᵢ = 1/∏_{j≠i} (xᵢ − xⱼ)`
(`Bary.weights`: `O(n²)`, recomputed at every call, because the data-only `Interp1D` stores
nothing; no common factor is used). Evaluation is `O(n)`, and the same formula is used outside the
span. At a node (`x` equal to `xᵢ` by `req`, the first such `i`) the value is `yᵢ`.

* `Bary.derivWith`: at the node `xⱼ`, `∑_{i≠j} ((wᵢ/wⱼ)/(xⱼ − xᵢ)) • (yᵢ − yⱼ)`; elsewhere
  `(∑ ωᵢ • ((p(x) − yᵢ)/(x − xᵢ))) / ∑ ωᵢ` with `ωᵢ = wᵢ/(x − xᵢ)`. For the node `x_k` nearest to
  `x` (the largest `|ωᵢ|`) the difference `p(x) − y_k` is computed as
  `(∑_{i≠k} ωᵢ • (yᵢ − y_k)) / ∑ ωᵢ`, which is the same number but does not cancel when `x` is
  within rounding of `x_k`.
* `Bary.integralWith`: the exact integral of the polynomial over `[a, b]`, by the
  `m = ⌈n/2⌉`-point Gauss–Legendre rule (exact for degree `≤ 2m − 1 ≥ n − 1`) of
  `Impl.Quad.Rule.gaussLegendre m 1e-12` (its status is ignored, exactness is only measured),
  applied to the barycentric formula at the mapped nodes.
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Interp SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

namespace Bary

variable {n : ℕ}

/-- The barycentric weights `wᵢ = 1/∏_{j≠i} (xᵢ − xⱼ)`, `O(n²)`. -/
def weights (xs : R^[n]) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin n =>
    1 / (Id.run do
      let mut p : R := 1
      for_all_fast hj : j in 0...n do
        have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
        if j ≠ i.1 then p := p * (xs.get i - xs.get ⟨j, hj'⟩)
      return p)

/-- The first node exactly equal to `x` (by `reqStrict`), if any; none for a `NaN` `x`. -/
def findNode (xs : R^[n]) (x : R) : Option (Fin n) := Id.run do
  let mut r : Option (Fin n) := none
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    if r.isNone && reqStrict x (xs.get ⟨i, hi'⟩) then r := some ⟨i, hi'⟩
  return r

/-- The interpolation polynomial at `x` by the second barycentric form with the weights `w`
(the value `yᵢ` if `x` is the node `xᵢ`). -/
def evalWith (xs : R^[n]) (ys : Y^[n]) (w : R^[n]) (x : R) : Y :=
  match findNode xs x with
  | some i => ys.get i
  | none =>
    let s : Y × R := Id.run do
      let mut num : Y := 0
      let mut den : R := 0
      for_all_fast hi : i in 0...n do
        have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
        let c : R := w.get ⟨i, hi'⟩ / (x - xs.get ⟨i, hi'⟩)
        den := den + c
        num := num + c • ys.get ⟨i, hi'⟩
      return (num, den)
    (1 / s.2) • s.1

/-- The derivative of the interpolation polynomial at `x`. -/
def derivWith (xs : R^[n]) (ys : Y^[n]) (w : R^[n]) (x : R) : Y :=
  match findNode xs x with
  | some j => Id.run do
    let mut acc : Y := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      if i ≠ j.1 then
        acc := acc + ((w.get ⟨i, hi'⟩ / w.get j) / (xs.get j - xs.get ⟨i, hi'⟩)) •
          (ys.get ⟨i, hi'⟩ - ys.get j)
    return acc
  | none =>
    let p : Y := evalWith xs ys w x
    -- the node `k` nearest to `x` (the largest `|ωᵢ|`) and `D = ∑ ωᵢ`
    let kd : ℕ × R := Id.run do
      let mut k : ℕ := 0
      let mut best : R := 0
      let mut den : R := 0
      for_all_fast hi : i in 0...n do
        have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
        let c : R := w.get ⟨i, hi'⟩ / (x - xs.get ⟨i, hi'⟩)
        den := den + c
        if best < ROps.abs c then
          k := i
          best := ROps.abs c
      return (k, den)
    -- `p − y_k = ∑_{i≠k} ωᵢ (yᵢ − y_k) / D` exactly (the term `i = k` vanishes): this avoids the
    -- cancellation `p − y_k` when `x` is within rounding of the node `x_k`
    let s : Y := Id.run do
      let mut num : Y := 0
      for_all_fast hi : i in 0...n do
        have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
        let c : R := w.get ⟨i, hi'⟩ / (x - xs.get ⟨i, hi'⟩)
        if i ≠ kd.1 then
          num := num + c • ((1 / (x - xs.get ⟨i, hi'⟩)) • (p - ys.get ⟨i, hi'⟩))
        else
          let q : Y := (1 / kd.2) • (Id.run do
            let mut t : Y := 0
            for_all_fast hj : j in 0...n do
              have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
              if j ≠ i then
                t := t + (w.get ⟨j, hj'⟩ / (x - xs.get ⟨j, hj'⟩)) •
                  (ys.get ⟨j, hj'⟩ - ys.get ⟨i, hi'⟩)
            return t)
          num := num + c • ((1 / (x - xs.get ⟨i, hi'⟩)) • q)
      return num
    (1 / kd.2) • s

/-- The exact integral over `[a, b]` of the interpolation polynomial, by the `⌈n/2⌉`-point
Gauss–Legendre rule applied to `evalWith`. -/
def integralWith (xs : R^[n]) (ys : Y^[n]) (w : R^[n]) (a b : R) : Y :=
  Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussLegendre ((n + 1) / 2) (1e-12 : R)).rule
    (evalWith xs ys w) a b

end Bary

namespace Interp1D

variable {n : ℕ}

/-- Barycentric Lagrange value on `n ≥ 2` nodes (weights recomputed at every call, `O(n²)`; the
evaluation itself is `O(n)`). -/
def lagrangeEval (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  Bary.evalWith xs ys (Bary.weights xs) x

/-- Derivative of the Lagrange polynomial on `n ≥ 2` nodes (weights recomputed at every call). -/
def lagrangeDeriv (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  Bary.derivWith xs ys (Bary.weights xs) x

/-- Exact integral of the Lagrange polynomial over `[a, b]` on `n ≥ 2` nodes (weights recomputed
at every call). -/
def lagrangeIntegral (xs : R^[n]) (ys : Y^[n]) (a b : R) : Y :=
  Bary.integralWith xs ys (Bary.weights xs) a b

end Interp1D

end SciLean.Impl.Interp
