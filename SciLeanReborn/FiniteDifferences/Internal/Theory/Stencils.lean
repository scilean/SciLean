module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import SciLeanReborn.Interpolation.Internal.Theory.Lagrange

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
* `fornbergWeights_eq_lagrange`: the weights are the `m`-th derivatives at `x₀` of the Lagrange
  basis polynomials of the nodes.
* `truncationError_eq_zero_of_moments`, `truncationError_fornbergWeights_poly`: a formula whose
  weights satisfy the moment equations (in particular `fornbergWeights`) has no truncation error
  on polynomials of degree `< k`.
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

/-- The `m`-th derivative of `(X - x₀)^q`, evaluated at `x₀`, is `m!` for `q = m` and `0`
otherwise.
Proof: routine (`Polynomial.iterate_derivative_X_sub_pow`, `Nat.descFactorial`). -/
theorem eval_iterate_derivative_X_sub_pow (x₀ : ℝ) (m q : ℕ) :
    (Polynomial.derivative^[m] ((Polynomial.X - Polynomial.C x₀) ^ q)).eval x₀ =
      if q = m then (m.factorial : ℝ) else 0 := by
  rw [Polynomial.iterate_derivative_X_sub_pow]
  rcases lt_trichotomy q m with h | h | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h, h.ne]
  · subst h
    simp [Nat.descFactorial_self]
  · have : q - m ≠ 0 := by omega
    simp [h.ne', this]

/-- The Fornberg weights are the `m`-th derivatives at `x₀` of the Lagrange basis polynomials of
the nodes: `wⱼ = ℓⱼ⁽ᵐ⁾(x₀)`, so that `∑ⱼ wⱼ p(xⱼ) = p⁽ᵐ⁾(x₀)` for `p` of degree `< k`.
Proof: medium (`fornbergWeights_unique`: the Lagrange basis interpolates `(X - x₀)^q`, whose
`m`-th derivative at `x₀` is `eval_iterate_derivative_X_sub_pow`). -/
theorem fornbergWeights_eq_lagrange {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) (x₀ : ℝ)
    (m : ℕ) (j : Fin k) :
    fornbergWeights x x₀ m j =
      (Polynomial.derivative^[m] (Lagrange.basis Finset.univ x j)).eval x₀ := by
  have hw : ∀ q : Fin k, ∑ i, (Polynomial.derivative^[m] (Lagrange.basis Finset.univ x i)).eval x₀ *
      (x i - x₀) ^ (q : ℕ) = if (q : ℕ) = m then (m.factorial : ℝ) else 0 := by
    intro q
    have hdeg : ((Polynomial.X - Polynomial.C x₀) ^ (q : ℕ)).degree <
        ((Finset.univ : Finset (Fin k)).card : WithBot ℕ) := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, Finset.card_univ, Fintype.card_fin]
      simp
    have hint := Lagrange.eq_interpolate (v := x) (s := Finset.univ)
      (f := (Polynomial.X - Polynomial.C x₀) ^ (q : ℕ)) hx.injOn hdeg
    rw [Lagrange.interpolate_apply] at hint
    have h2 := congrArg (fun p => (Polynomial.derivative^[m] p).eval x₀) hint
    simp only [Polynomial.iterate_derivative_sum, Polynomial.iterate_derivative_C_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow] at h2
    rw [eval_iterate_derivative_X_sub_pow] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact (congrFun (fornbergWeights_unique x hx x₀ m _ hw) j).symm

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

/-- The Taylor expansion of a polynomial of degree `< k`:
`p (x + t) = ∑_{q<k} (hasseDeriv q p) (x) · t ^ q`.
Proof: routine (`Polynomial.taylor_eval`, `eval_eq_sum_range'`, `taylor_coeff`). -/
theorem eval_add_eq_sum_hasseDeriv (p : Polynomial ℝ) (k : ℕ) (hp : p.natDegree < k) (x t : ℝ) :
    p.eval (x + t) = ∑ q ∈ range k, (Polynomial.hasseDeriv q p).eval x * t ^ q := by
  rw [add_comm, ← Polynomial.taylor_eval,
    Polynomial.eval_eq_sum_range' (by rwa [Polynomial.natDegree_taylor]) t]
  exact Finset.sum_congr rfl fun q _ => by rw [Polynomial.taylor_coeff]

/-- A formula whose weights satisfy the moment equations `∑ⱼ wⱼ oⱼ^q = m!` for `q = m` and `0`
for the other `q < k` has no truncation error on polynomials of degree `< k` (for `m ≥ k` the
moments all vanish and so does the `m`-th derivative).
Proof: medium (Taylor expansion of `p (x + oⱼ h)`, exchange of the sums, `factorial_smul_hasseDeriv`). -/
theorem truncationError_eq_zero_of_moments {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (hw : ∀ q : Fin k, ∑ j, w j * (o j : ℝ) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0)
    (p : Polynomial ℝ) (hp : p.natDegree < k) (x h : ℝ) (hh : h ≠ 0) :
    truncationError o w m (fun y => p.eval y) x h = 0 := by
  have hd : iteratedDeriv m (fun y => p.eval y) x = (Polynomial.derivative^[m] p).eval x := by
    rw [SciLeanReborn.Theory.Interp.iteratedDeriv_eval]
  have hsum : ∑ j, w j * p.eval (x + (o j : ℝ) * h) =
      ∑ q : Fin k, (Polynomial.hasseDeriv (q : ℕ) p).eval x * h ^ (q : ℕ) *
        (if (q : ℕ) = m then (m.factorial : ℝ) else 0) := by
    have h1 : ∀ j, p.eval (x + (o j : ℝ) * h) =
        ∑ q : Fin k, (Polynomial.hasseDeriv (q : ℕ) p).eval x * ((o j : ℝ) * h) ^ (q : ℕ) := by
      intro j
      rw [eval_add_eq_sum_hasseDeriv p k hp, Fin.sum_univ_eq_sum_range
        (fun q => (Polynomial.hasseDeriv q p).eval x * ((o j : ℝ) * h) ^ q) k]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hw q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold truncationError
  simp only [hd]
  rw [hsum, sub_eq_zero]
  by_cases hmk : m < k
  · rw [Finset.sum_eq_single (⟨m, hmk⟩ : Fin k)]
    · simp only [ite_true]
      have := congrArg (fun f => f.eval x)
        (congrArg (fun F => F p) (Polynomial.factorial_smul_hasseDeriv (R := ℝ) m))
      rw [LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul] at this
      rw [← this]
      field_simp
    · intro q _ hq
      have : (q : ℕ) ≠ m := fun e => hq (Fin.ext e)
      simp [this]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · have hz : Polynomial.derivative^[m] p = 0 :=
      Polynomial.iterate_derivative_eq_zero (by omega)
    rw [hz, Polynomial.eval_zero, Finset.sum_eq_zero, zero_div]
    intro q _
    have : (q : ℕ) ≠ m := by have := q.2; omega
    simp [this]

/-- The Fornberg weights have no truncation error on polynomials of degree `< k`: for distinct
integer offsets `o` and every `m`, `truncationError o (fornbergWeights (o : ℝ) 0 m) m p x h = 0`.
Proof: routine (`fornbergWeights_moments` for `m < k`, `fornbergWeights_of_le` otherwise, then
`truncationError_eq_zero_of_moments`). -/
theorem truncationError_fornbergWeights_poly {k : ℕ} (o : Fin k → ℤ) (ho : Function.Injective o)
    (m : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < k) (x h : ℝ) (hh : h ≠ 0) :
    truncationError o (fornbergWeights (fun j => (o j : ℝ)) 0 m) m (fun y => p.eval y) x h = 0 := by
  refine truncationError_eq_zero_of_moments o _ m (fun q => ?_) p hp x h hh
  by_cases hmk : m < k
  · have := fornbergWeights_moments (fun j => (o j : ℝ))
      (fun i j hij => ho (Int.cast_injective hij)) 0 m q
    simpa only [sub_zero] using this
  · rw [fornbergWeights_of_le _ 0 m (by omega)]
    have : (q : ℕ) ≠ m := by have := q.2; omega
    simp [this]

end SciLeanReborn.Theory.FinDiff
