/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Basic
public import SciLean.Interpolation.Internal.Theory.Mesh
public import SciLean.Interpolation.Internal.Spec.Defs
public import SciLean.Interpolation.Internal.Spec.Interp1D
public import SciLean.Interpolation.Internal.Spec.Chebyshev
public import SciLean.Interpolation.Internal.Spec.Interp2D
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Interpolation: guarantees

What the functions of `SciLean.Interpolation.Basic` are proved to do.

* **The interpolant passes through the data:** `Interp1D.eval_node`.
* **What is computed:** `Interp1D.eval_linear`, `Interp1D.eval_lagrange`, `chebyshevNodes_eq`,
  `Interp2D.eval_eq`.
* **Smoothness:** `Interp1D.cubicSpline_smooth`.
* **Error bounds:** `Interp1D.linear_error_le`, `Interp1D.lagrange_chebyshev_error_le`, and
  `Interp1D.cubicSpline_clamped_error_le`.
-/

@[expose] public section

namespace SciLean.Interp

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## How to read the statements

All statements are at `R := ℝ`, with values in a tensor `ℝ^[J]`, where `J := Unit` gives scalars.
They describe exact arithmetic, so at `Float` they hold up to rounding, and not when the weights of
`lagrange` overflow (see `SciLean.Interp.Method.lagrange`).

* `StrictMono (Nodes xs)` says the nodes are strictly increasing; see `SciLean.Interp.Nodes`. The
  `Interp1D` statements about nodes you supply all assume it, even where the text does not say so.
* `SciLean.Interp.span` is the interval $[x_0, x_{n-1}]$ from the first to the last node.
* `SciLean.Interp.meshSize` is the largest node spacing, written $h$ below.
* `SciLean.Interp.sample` gives the values of a function at the nodes.
* `SciLean.Interp.Vals` gives one component of one value. -/

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- Every method passes through the data: with strictly increasing nodes,
`SciLean.Interp.Interp1D.eval` at a node gives the value of that node. -/
-- Proof: case on the method; `lagrange` is `Lagrange.eval_interpolate_at_node`.
theorem Interp1D.eval_node {n : ℕ} (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (i : Fin n) : p.eval p.nodes[i] = p.values[i] :=
    Spec.Interp.Interp1D.eval_node p hx i

/-- Between two consecutive nodes $x_i ≤ x ≤ x_j$, the `linear` method is the straight line through
them: each component of `SciLean.Interp.Interp1D.eval` is
$y_i + (x - x_i)/(x_j - x_i) · (y_j - y_i)$. -/
theorem Interp1D.eval_linear {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (i j : Fin n) (hij : i.val + 1 = j.val) (x : ℝ) (hxi : xs[i] ≤ x) (hxj : x ≤ xs[j]) (k : J) :
    ((interp1D .linear xs ys).eval x)[k] =
      Vals ys i k + (x - Nodes xs i) / (Nodes xs j - Nodes xs i) * (Vals ys j k - Vals ys i k) :=
    Spec.Interp.Interp1D.eval_linear xs ys hx i j hij x hxi hxj k

/-- If you sample a twice continuously differentiable function at two or more nodes, the `linear`
interpolant differs from it by at most $h^2 M / 8$ anywhere between the first and the last node,
where $M$ bounds the norm of the second derivative there. Outside the nodes there is no such bound.
-/
-- Proof: on each piece, the error is `(x - xᵢ)(x - xᵢ₊₁) f''(ξ) / 2`.
theorem Interp1D.linear_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 2 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 2 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - (interp1D .linear xs (sample f xs)).eval x‖ ≤ meshSize xs ^ 2 / 8 * M :=
    Spec.Interp.Interp1D.linear_error_le xs hx hn f hf M hM x hxx

/-- With at least two strictly increasing nodes and any `SciLean.Interp.BoundaryCondition`, the
cubic spline is twice continuously differentiable between the first and the last node, and is a
single cubic polynomial on each piece. This does not state that the boundary condition itself holds.
-/
-- Proof: by construction (the moments solve the tridiagonal continuity system).
theorem Interp1D.cubicSpline_smooth {n : ℕ} (bc : BoundaryCondition (ℝ^[J])) (xs : ℝ^[n])
    (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) :
    ContDiffOn ℝ 2 (interp1D (.cubicSpline bc) xs ys).eval (span xs (by omega)) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → ∃ c₀ c₁ c₂ c₃ : ℝ^[J],
      ∀ x ∈ Set.Icc xs[i] xs[j],
        (interp1D (.cubicSpline bc) xs ys).eval x = c₀ + x • c₁ + x ^ 2 • c₂ + x ^ 3 • c₃ :=
    Spec.Interp.Interp1D.cubicSpline_smooth bc xs ys hx hn

/-- If you sample a function that is four times continuously differentiable at two or more nodes,
and clamp the spline with the exact end slopes (one-sided, from inside the node interval), the
spline differs from the function by at most $5/384 · h^4 M$ anywhere between the first and the last
node, where $M$ bounds the norm of the fourth derivative there (Hall and Meyer, 1976).
-/
-- Proof: `Theory.Interp.cubicSpline_clamped_error_le` (Hall–Meyer 1976).
theorem Interp1D.cubicSpline_clamped_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 4 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 4 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - (interp1D (.cubicSpline (.clamped (derivWithin f (span xs (by omega)) xs[(⟨0, by omega⟩ : Fin n)])
        (derivWithin f (span xs (by omega)) xs[(⟨n - 1, by omega⟩ : Fin n)]))) xs (sample f xs)).eval x‖ ≤
      5 / 384 * meshSize xs ^ 4 * M :=
    Spec.Interp.Interp1D.cubicSpline_clamped_error_le xs hx hn f hf M hM x hxx

/-- The `lagrange` method computes Mathlib's interpolation polynomial `Lagrange.interpolate`, in
each component and at every point, also outside the nodes. -/
-- Proof: the barycentric formula is an algebraic rewriting of `Lagrange.interpolate` away from the
-- nodes (`Lagrange.eval_interpolate_not_at_node'`); at the nodes both give the data.
theorem Interp1D.eval_lagrange {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n])
    (hx : StrictMono (Nodes xs)) (x : ℝ) (j : J) :
    ((interp1D .lagrange xs ys).eval x)[j] =
      (Lagrange.interpolate Finset.univ (Nodes xs) (fun i => ys[i][j])).eval x :=
    Spec.Interp.Interp1D.eval_lagrange xs ys hx x j

/-- The explicit formula of `SciLean.Interp.chebyshevNodes`, which increases with `i` when
`a < b`. -/
theorem chebyshevNodes_eq (n : ℕ) (a b : ℝ) (i : Fin n) :
    (chebyshevNodes n a b)[i] =
      (a + b) / 2 - (b - a) / 2 * Real.cos ((2 * i + 1) * Real.pi / (2 * n)) :=
    Spec.Interp.chebyshevNodes_eq n a b i

/-- If you sample a function that is `n` times continuously differentiable at `n ≥ 1` Chebyshev
nodes of $[a, b]$ with $a < b$, the `lagrange` interpolant differs from it by at most
$(b - a)^n M / (2^{2n - 1} n!)$ anywhere on $[a, b]$, where $M$ bounds the norm of the `n`-th
derivative there. -/
-- Proof: Cauchy's interpolation error `f⁽ⁿ⁾(ξ)/n! ∏ (x - xᵢ)` and `|∏ (x - xᵢ)| ≤ 2 ((b-a)/4)ⁿ`
-- for the Chebyshev nodal polynomial.
theorem Interp1D.lagrange_chebyshev_error_le (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ n f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv n f x‖ ≤ M) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖f x - (interp1D .lagrange (chebyshevNodes n a b)
        (sample f (chebyshevNodes n a b))).eval x‖ ≤
      (b - a) ^ n / (2 ^ (2 * n - 1) * n.factorial) * M :=
    Spec.Interp.Interp1D.lagrange_chebyshev_error_le n hn a b hab f hf M hM x hx

/-- `SciLean.Interp.Interp2D.eval` interpolates each column at `x` with
`SciLean.Interp.interp1D`, then interpolates those results at `y`, with the same method. -/
theorem Interp2D.eval_eq {n m : ℕ} (p : Interp2D ℝ (ℝ^[J]) n m) (x y : ℝ) :
    p.eval x y =
      (interp1D p.method p.ys
        (Tensor.ofFn fun j : Fin m =>
          (interp1D p.method p.xs (Tensor.ofFn fun i : Fin n => p.values[i, j])).eval x)).eval y :=
    Spec.Interp.Interp2D.eval_eq p x y

end SciLean.Interp
