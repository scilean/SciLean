module

public import SciLeanReborn.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Interpolation

Data `(xᵢ, yᵢ)` on strictly increasing nodes, with values in `R` or in a tensor `R^[J]`.

* `Interp1D R Y n` is **data**: nodes, values, the method. `eval`, `deriv` and `integral` are
  functions of that data; nothing is precomputed or hidden in closures, so the theorems are
  about plain functions of the inputs.
* Methods: `nearest`, `linear`, `cubicSpline` (with a boundary condition), `lagrange`
  (one polynomial through all nodes, evaluated by the barycentric formula; use it with
  `chebyshevNodes`).
* Uniform grids are the special case `Interp1D.uniform lo hi values`.
* `Interp2D` is the tensor product on a rectangular grid `xs × ys`.

Scattered data, radial basis functions and non-uniform multidimensional grids are out of scope
for this proposal.
-/

@[expose] public section

namespace SciLeanReborn.Interp

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Boundary conditions for `cubicSpline`. -/
inductive BoundaryCondition (Y : Type) where
  /-- Third derivative continuous across the second and the second-to-last node (SciPy's
  default). -/
  | notAKnot
  /-- Zero second derivative at both ends. -/
  | natural
  /-- Prescribed first derivatives at both ends. -/
  | clamped (d0 dn : Y)
  /-- Periodic: matching first and second derivatives at the two ends (`y₀ = yₙ₋₁` expected). -/
  | periodic

/-- One-dimensional interpolation methods. -/
inductive Method (Y : Type) where
  /-- Value of the nearest node. -/
  | nearest
  /-- Piecewise linear. -/
  | linear
  /-- `C²` piecewise cubic. -/
  | cubicSpline (bc : BoundaryCondition Y := .notAKnot)
  /-- The polynomial of degree `< n` through all nodes (barycentric evaluation). -/
  | lagrange

-- Value types are tensor-storable (`Y^[n]`) and linear (`ValueSpace`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [ValueSpace Y R]

/-- An interpolant: nodes `x₀ < x₁ < ⋯ < xₙ₋₁`, values, method. Build with `interp1D`,
`Interp1D.uniform` or directly. The nodes must be strictly increasing; nothing is checked. -/
structure Interp1D (R Y : Type) (n : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] {nY : ℕ}
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] where
  /-- Interpolation method. -/
  method : Method Y
  /-- Strictly increasing nodes. -/
  nodes : R^[n]
  /-- Values at the nodes. -/
  values : Y^[n]

/-- Interpolate the data `(xs[i], ys[i])` with `method`. -/
@[inline] def interp1D {n : ℕ} (method : Method Y) (xs : R^[n]) (ys : Y^[n]) :
    Interp1D R Y n :=
  { method, nodes := xs, values := ys }

namespace Interp1D

variable {n : ℕ}

/-- Data on the uniform grid `xᵢ = lo + i * (hi - lo) / (n - 1)`. -/
def uniform (method : Method Y) (lo hi : R) (ys : Y^[n]) : Interp1D R Y n := by
  sorry

/-- Evaluate the interpolant at `x`. Outside `[x₀, xₙ₋₁]` the first or last piece is extended
(`lagrange`: the polynomial is evaluated as is). -/
def eval (p : Interp1D R Y n) (x : R) : Y := by
  sorry

/-- Derivative of the interpolant at `x` (one-sided at the nodes for `linear`; `nearest`
gives `0`). -/
def deriv (p : Interp1D R Y n) (x : R) : Y := by
  sorry

/-- `∫ t in a..b, p.eval t`, computed exactly from the piecewise polynomial. -/
def integral (p : Interp1D R Y n) (a b : R) : Y := by
  sorry

end Interp1D

/-- Chebyshev nodes of the first kind on `[a, b]`: `(a + b)/2 + (b - a)/2 * cos ((2i + 1)π / 2n)`,
sorted increasingly. The right nodes for `Method.lagrange`. -/
def chebyshevNodes (n : ℕ) (a b : R) : R^[n] := by
  sorry

/-- Tensor-product interpolant on the grid `xs × ys` with values `values[i, j]` at
`(xs[i], ys[j])`. The same method is used in both directions. -/
structure Interp2D (R Y : Type) (n m : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] {nY : ℕ}
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] where
  /-- Interpolation method, used in both directions. -/
  method : Method Y
  /-- Strictly increasing nodes in the first coordinate. -/
  xs : R^[n]
  /-- Strictly increasing nodes in the second coordinate. -/
  ys : R^[m]
  /-- Values on the grid. -/
  values : Y^[n, m]

namespace Interp2D

variable {n m : ℕ}

/-- Evaluate at `(x, y)`: interpolate every column in `x`, then the results in `y`. -/
def eval (p : Interp2D R Y n m) (x y : R) : Y := by
  sorry

end Interp2D

/-! ## Specification

All statements are at `R := ℝ`, with values in a tensor `ℝ^[J]` (`J := Unit` is the scalar
case). Interpolation data is stored as `Y^[n]`, so `Y` must be tensor-storable and an abstract
normed space cannot be used here; `ℝ^[J]` is a real normed space (NumLean) and covers every
storable value type. `h` denotes the largest node spacing. -/

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The nodes as a function. -/
def Nodes {n : ℕ} (xs : ℝ^[n]) : Fin n → ℝ := fun i => xs[i]

/-- The interval `[x₀, xₙ₋₁]` spanned by the nodes. -/
def span {n : ℕ} (xs : ℝ^[n]) (hn : 0 < n) : Set ℝ :=
  Set.Icc xs[(⟨0, hn⟩ : Fin n)] xs[(⟨n - 1, by omega⟩ : Fin n)]

/-- The largest node spacing. -/
noncomputable def meshSize {n : ℕ} (xs : ℝ^[n]) : ℝ :=
  ⨆ i : Fin n, ⨆ j : Fin n, (if i.val + 1 = j.val then xs[j] - xs[i] else 0)

/-- The values as a function of node and component. -/
-- GAP(N14): `Nodes`/`Vals` keep `GetElem` out of the arithmetic of statements, see design.md §12.
def Vals {n : ℕ} (ys : (ℝ^[J])^[n]) (i : Fin n) (k : J) : ℝ := ys[i][k]

/-- The data `f xᵢ` sampled at the nodes. -/
noncomputable def sample {n : ℕ} (f : ℝ → ℝ^[J]) (xs : ℝ^[n]) : (ℝ^[J])^[n] :=
  Tensor.ofFn fun i : Fin n => f xs[i]

/-- Every method interpolates the data. Proof: case on the method; `lagrange` is
`Lagrange.eval_interpolate_at_node`. -/
theorem Interp1D.eval_node {n : ℕ} (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (i : Fin n) : p.eval p.nodes[i] = p.values[i] := by
  sorry

/-- What `linear` computes between two consecutive nodes, componentwise. Proof: by definition. -/
theorem Interp1D.eval_linear {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (i j : Fin n) (hij : i.val + 1 = j.val) (x : ℝ) (hxi : xs[i] ≤ x) (hxj : x ≤ xs[j]) (k : J) :
    ((interp1D .linear xs ys).eval x)[k] =
      Vals ys i k + (x - Nodes xs i) / (Nodes xs j - Nodes xs i) * (Vals ys j k - Vals ys i k) := by
  sorry

/-- Piecewise linear interpolation error: `h² / 8 * M` for `‖f''‖ ≤ M`.
Proof: on each piece, the error is `(x - xᵢ)(x - xᵢ₊₁) f''(ξ) / 2`. -/
theorem Interp1D.linear_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 2 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 2 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - (interp1D .linear xs (sample f xs)).eval x‖ ≤ meshSize xs ^ 2 / 8 * M := by
  sorry

/-- The cubic spline is `C²` on `[x₀, xₙ₋₁]` and a cubic polynomial on every piece.
Proof: by construction (the moments solve the tridiagonal continuity system). -/
theorem Interp1D.cubicSpline_smooth {n : ℕ} (bc : BoundaryCondition (ℝ^[J])) (xs : ℝ^[n])
    (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) :
    ContDiffOn ℝ 2 (interp1D (.cubicSpline bc) xs ys).eval (span xs (by omega)) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → ∃ c₀ c₁ c₂ c₃ : ℝ^[J],
      ∀ x ∈ Set.Icc xs[i] xs[j],
        (interp1D (.cubicSpline bc) xs ys).eval x = c₀ + x • c₁ + x ^ 2 • c₂ + x ^ 3 • c₃ := by
  sorry

/-- Clamped cubic spline error with exact end slopes: `5/384 * h⁴ * M` for `‖f⁗‖ ≤ M`
(Hall–Meyer 1976). Proof: via the bound on the spline's second-derivative error. -/
theorem Interp1D.cubicSpline_clamped_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 4 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 4 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - (interp1D (.cubicSpline (.clamped (_root_.deriv f xs[(⟨0, by omega⟩ : Fin n)])
        (_root_.deriv f xs[(⟨n - 1, by omega⟩ : Fin n)]))) xs (sample f xs)).eval x‖ ≤
      5 / 384 * meshSize xs ^ 4 * M := by
  sorry

/-- `lagrange` evaluates Mathlib's Lagrange interpolation polynomial, componentwise.
Proof: the barycentric formula is an algebraic rewriting of `Lagrange.interpolate` away from the
nodes (`Lagrange.eval_interpolate_not_at_node'`); at the nodes both give the data. -/
theorem Interp1D.eval_lagrange {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n])
    (hx : StrictMono (Nodes xs)) (x : ℝ) (j : J) :
    ((interp1D .lagrange xs ys).eval x)[j] =
      (Lagrange.interpolate Finset.univ (Nodes xs) (fun i => ys[i][j])).eval x := by
  sorry

/-- The Chebyshev nodes, explicitly. Proof: by definition. -/
theorem chebyshevNodes_eq (n : ℕ) (a b : ℝ) (i : Fin n) :
    (chebyshevNodes n a b)[i] =
      (a + b) / 2 - (b - a) / 2 * Real.cos ((2 * i + 1) * Real.pi / (2 * n)) := by
  sorry

/-- Polynomial interpolation error at Chebyshev nodes:
`(b - a)ⁿ / (2^(2n - 1) * n!) * M` for `‖f⁽ⁿ⁾‖ ≤ M` on `[a, b]`.
Proof: Cauchy's interpolation error `f⁽ⁿ⁾(ξ)/n! ∏ (x - xᵢ)` and `|∏ (x - xᵢ)| ≤ 2 ((b-a)/4)ⁿ`
for the Chebyshev nodal polynomial. -/
theorem Interp1D.lagrange_chebyshev_error_le (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ n f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv n f x‖ ≤ M) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖f x - (interp1D .lagrange (chebyshevNodes n a b)
        (sample f (chebyshevNodes n a b))).eval x‖ ≤
      (b - a) ^ n / (2 ^ (2 * n - 1) * n.factorial) * M := by
  sorry

/-- What `Interp2D.eval` computes: the `x`-interpolants of the columns, interpolated in `y`.
Proof: by definition. -/
theorem Interp2D.eval_eq {n m : ℕ} (p : Interp2D ℝ (ℝ^[J]) n m) (x y : ℝ) :
    p.eval x y =
      (interp1D p.method p.ys
        (Tensor.ofFn fun j : Fin m =>
          (interp1D p.method p.xs (Tensor.ofFn fun i : Fin n => p.values[i, j])).eval x)).eval y := by
  sorry

end SciLeanReborn.Interp
