module

public import SciLeanReborn.Interpolation.Basic
public import SciLeanReborn.Interpolation.Impl.Interp1D
public import SciLeanReborn.Interpolation.Impl.Chebyshev
public import SciLeanReborn.Interpolation.Spec.Defs
public import SciLeanReborn.Interpolation.Spec.Piecewise
public import SciLeanReborn.Interpolation.Theory.Lagrange
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Spec: one-dimensional interpolation

`Impl.Interp.interp1D` and `Impl.Interp.Interp1D.eval` satisfy the theorems of
`SciLeanReborn.Interpolation`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Interp

open NumLean SciLeanReborn.Interp

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- Every method interpolates the data.
Proof: planned (case on the method; `lagrange` is `Lagrange.eval_interpolate_at_node`). -/
theorem Interp1D.eval_node {n : ℕ} (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (i : Fin n) : Impl.Interp.Interp1D.eval p p.nodes[i] = p.values[i] := by
  sorry

/-- What `linear` computes between two consecutive nodes, componentwise.
Proof: routine (`eval_linear_vec`, then the components of `+`, `-` and `•`). -/
theorem Interp1D.eval_linear {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (i j : Fin n) (hij : i.val + 1 = j.val) (x : ℝ) (hxi : xs[i] ≤ x) (hxj : x ≤ xs[j]) (k : J) :
    (Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs ys) x)[k] =
      Vals ys i k + (x - Nodes xs i) / (Nodes xs j - Nodes xs i) * (Vals ys j k - Vals ys i k) := by
  rw [Interp1D.eval_linear_vec xs ys hx i j hij x hxi hxj]
  simp only [Tensor.getElem_add, Tensor.getElem_sub, Tensor.getElem_smul, smul_eq_mul]
  simp [Vals, Nodes, Tensor.getElem_eq_get]

/-- Piecewise linear interpolation error: `h² / 8 * M` for `‖f''‖ ≤ M`.
Proof: planned (on each piece, the error is `(x - xᵢ)(x - xᵢ₊₁) f''(ξ) / 2`). -/
theorem Interp1D.linear_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 2 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 2 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs (sample f xs)) x‖ ≤
      meshSize xs ^ 2 / 8 * M := by
  sorry

/-- The cubic spline is `C²` on `[x₀, xₙ₋₁]` and a cubic polynomial on every piece.
Proof: planned (by construction: the moments solve the tridiagonal continuity system). -/
theorem Interp1D.cubicSpline_smooth {n : ℕ} (bc : BoundaryCondition (ℝ^[J])) (xs : ℝ^[n])
    (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) :
    ContDiffOn ℝ 2 (Impl.Interp.Interp1D.eval (Impl.Interp.interp1D (.cubicSpline bc) xs ys))
      (span xs (by omega)) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → ∃ c₀ c₁ c₂ c₃ : ℝ^[J],
      ∀ x ∈ Set.Icc xs[i] xs[j],
        Impl.Interp.Interp1D.eval (Impl.Interp.interp1D (.cubicSpline bc) xs ys) x =
          c₀ + x • c₁ + x ^ 2 • c₂ + x ^ 3 • c₃ := by
  sorry

/-- Clamped cubic spline error with exact end slopes (one-sided end slopes within `[x₀, xₙ₋₁]`): `5/384 * h⁴ * M` for `‖f⁗‖ ≤ M`
(Hall–Meyer 1976). Proof: planned (via the bound on the spline's second-derivative error). -/
theorem Interp1D.cubicSpline_clamped_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 4 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 4 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - Impl.Interp.Interp1D.eval
        (Impl.Interp.interp1D (.cubicSpline (.clamped (derivWithin f (span xs (by omega)) xs[(⟨0, by omega⟩ : Fin n)])
          (derivWithin f (span xs (by omega)) xs[(⟨n - 1, by omega⟩ : Fin n)]))) xs (sample f xs)) x‖ ≤
      5 / 384 * meshSize xs ^ 4 * M := by
  sorry

/-- `lagrange` evaluates Mathlib's Lagrange interpolation polynomial, componentwise.
Proof: planned (the barycentric formula is an algebraic rewriting of `Lagrange.interpolate` away
from the nodes (`Lagrange.eval_interpolate_not_at_node'`); at the nodes both give the data). -/
theorem Interp1D.eval_lagrange {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n])
    (hx : StrictMono (Nodes xs)) (x : ℝ) (j : J) :
    (Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .lagrange xs ys) x)[j] =
      (Lagrange.interpolate Finset.univ (Nodes xs) (fun i => ys[i][j])).eval x := by
  sorry

/-- Polynomial interpolation error at Chebyshev nodes:
`(b - a)ⁿ / (2^(2n - 1) * n!) * M` for `‖f⁽ⁿ⁾‖ ≤ M` on `[a, b]`.
Proof: planned (Cauchy's interpolation error `f⁽ⁿ⁾(ξ)/n! ∏ (x - xᵢ)` and
`|∏ (x - xᵢ)| ≤ 2 ((b-a)/4)ⁿ` for the Chebyshev nodal polynomial). -/
theorem Interp1D.lagrange_chebyshev_error_le (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ n f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv n f x‖ ≤ M) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖f x - Impl.Interp.Interp1D.eval
        (Impl.Interp.interp1D .lagrange (Impl.Interp.chebyshevNodes n a b)
          (sample f (Impl.Interp.chebyshevNodes n a b))) x‖ ≤
      (b - a) ^ n / (2 ^ (2 * n - 1) * n.factorial) * M := by
  sorry

end SciLeanReborn.Spec.Interp
