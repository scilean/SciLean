module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Theory: finite difference stencils

Mathlib-only definitions (no NumLean), the reference for `fornberg` and the stencil truncation
error of `SciLeanReborn.FiniteDifferences.Stencils`. Theorems come with the stencils phase.

* `fornbergWeights`: the weights of the `m`-th derivative on distinct nodes, as the solution of
  the Vandermonde system `∑ⱼ wⱼ (xⱼ - x₀)^q = m! δ_{qm}` (`Matrix.vandermonde`), so that
  uniqueness is the invertibility of the Vandermonde matrix of distinct nodes.
* `fornbergWeights_moments`, `fornbergWeights_unique`, `fornbergWeights_of_le`: the weights
  satisfy the moment equations, they are the only solution (for distinct nodes), and they vanish
  for `m ≥ k`.
* `taylorRemainder`: the remainder of the Taylor polynomial of order `k` in the form that the
  truncation bounds use.
* `truncationError`: the error of a stencil on a function.
-/

@[expose] public section

namespace SciLeanReborn.Theory.FinDiff

open Finset Matrix

/-- The weights of the finite difference formula for the `m`-th derivative at `x₀` on the nodes
`x`: the solution `w` of the Vandermonde system `∑ⱼ wⱼ (xⱼ - x₀)^q = m!` for `q = m` and `0` for
the other `q < k`, namely `w = (Vᵀ)⁻¹ c` with `V = Matrix.vandermonde (x - x₀)` and
`c q = if q = m then m! else 0`. For distinct nodes `V` is invertible and `w` is unique; `m ≥ k`
gives `c = 0` and `w = 0`. -/
noncomputable def fornbergWeights {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m : ℕ) : Fin k → ℝ :=
  ((Matrix.vandermonde fun j => x j - x₀)ᵀ)⁻¹ *ᵥ
    fun q => if (q : ℕ) = m then (m.factorial : ℝ) else 0

/-- The vector `Vᵀ w` for the Vandermonde matrix `V` of `v` is the vector of the moments
`q ↦ ∑ⱼ wⱼ vⱼ ^ q`.
Proof: routine (unfold `mulVec`, `Matrix.vandermonde_apply`). -/
theorem vandermonde_transpose_mulVec {k : ℕ} (v w : Fin k → ℝ) (q : Fin k) :
    ((Matrix.vandermonde v)ᵀ *ᵥ w) q = ∑ j, w j * v j ^ (q : ℕ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The transposed Vandermonde matrix of the shifted distinct nodes is invertible.
Proof: routine (`Matrix.det_vandermonde_ne_zero_iff`, `Matrix.det_transpose`). -/
theorem isUnit_det_vandermonde_transpose {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x)
    (x₀ : ℝ) : IsUnit ((Matrix.vandermonde fun j => x j - x₀)ᵀ).det := by
  rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  exact hx (sub_left_injective hij)

/-- The weights satisfy the moment equations of the Vandermonde system:
`∑ⱼ wⱼ (xⱼ - x₀)^q = m!` for `q = m` and `0` for the other `q < k`. The nodes are pairwise
distinct.
Proof: medium (`Vᵀ ((Vᵀ)⁻¹ c) = c`, `Matrix.mul_nonsing_inv`). -/
theorem fornbergWeights_moments {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) (x₀ : ℝ)
    (m : ℕ) (q : Fin k) :
    ∑ j, fornbergWeights x x₀ m j * (x j - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0 := by
  rw [← vandermonde_transpose_mulVec (fun j => x j - x₀) _ q, fornbergWeights,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_vandermonde_transpose x hx x₀),
    Matrix.one_mulVec]

/-- The weights are the only solution of the moment equations: a `w` with
`∑ⱼ wⱼ (xⱼ - x₀)^q = m!` for `q = m` and `0` for the other `q < k` is `fornbergWeights x x₀ m`.
Proof: medium (`(Vᵀ)⁻¹ (Vᵀ w) = w`, `Matrix.nonsing_inv_mul`). -/
theorem fornbergWeights_unique {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) (x₀ : ℝ)
    (m : ℕ) (w : Fin k → ℝ)
    (hw : ∀ q : Fin k, ∑ j, w j * (x j - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0) :
    w = fornbergWeights x x₀ m := by
  have h : (Matrix.vandermonde fun j => x j - x₀)ᵀ *ᵥ w =
      fun q : Fin k => if (q : ℕ) = m then (m.factorial : ℝ) else 0 := by
    funext q
    rw [vandermonde_transpose_mulVec]
    exact hw q
  rw [fornbergWeights, ← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_vandermonde_transpose x hx x₀), Matrix.one_mulVec]

/-- For `m ≥ k` the weights vanish: the right-hand side of the Vandermonde system is zero (no
`q < k` equals `m`). No injectivity is needed.
Proof: routine. -/
theorem fornbergWeights_of_le {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m : ℕ) (hmk : k ≤ m) :
    fornbergWeights x x₀ m = 0 := by
  have hc : (fun q : Fin k => if (q : ℕ) = m then (m.factorial : ℝ) else 0) = 0 := by
    funext q
    have : (q : ℕ) ≠ m := by have := q.2; omega
    simp [this]
  rw [fornbergWeights, hc, Matrix.mulVec_zero]

/-- The Taylor remainder of order `k` of `f` at `x` with increment `t`:
`f (x + t) - ∑_{q < k} f⁽ᵠ⁾ x · t^q / q!`. By Lagrange, it is `f⁽ᵏ⁾ ξ · t^k / k!` for a `ξ`
between `x` and `x + t` (`taylor_mean_remainder_lagrange`). -/
noncomputable def taylorRemainder (f : ℝ → ℝ) (x t : ℝ) (k : ℕ) : ℝ :=
  f (x + t) - ∑ q ∈ range k, iteratedDeriv q f x * t ^ q / (q.factorial : ℝ)

/-- The truncation error at `x` with spacing `h` of the stencil with integer offsets `o` and
unit-spacing weights `w` for the `m`-th derivative:
`(∑ⱼ wⱼ f (x + oⱼ h)) / h^m - f⁽ᵐ⁾ x`. -/
noncomputable def truncationError {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (∑ j, w j * f (x + (o j : ℝ) * h)) / h ^ m - iteratedDeriv m f x

end SciLeanReborn.Theory.FinDiff
