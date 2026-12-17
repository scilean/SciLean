/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.CG
public import SciLean.LinearAlgebra.Internal.Theory.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Theory: the condition-number bound of conjugate gradients

Mathlib only: no NumLean, no `Impl`. For a symmetric `A` with `μ ‖x‖² ≤ ⟪x, A x⟫ ≤ L ‖x‖²`,
`0 < μ`, on a finite-dimensional real inner product space, the result of `cgT A id` after `k`
iterations has `‖x - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ ‖x₀ - x⋆‖_A`, `κ = L / μ`
(`cgT_error_le`).

* `aeval_mem_krylov`: `q(A) b ∈ Kₖ(A, b)` for `deg q < k`.
* `repr_aeval_eigenvectorBasis`: in an orthonormal eigenvector basis of a symmetric `A`, `p(A)`
  acts on the coordinates as multiplication by `p(λᵢ)`; `inner_self_apply_eq_sum`:
  `⟪x, A x⟫ = Σᵢ λᵢ xᵢ²`.
* `energyNorm_aeval_le`, the spectral reduction: if `|p| ≤ c` on `[μ, L]`, `0 ≤ μ`, `0 ≤ c`, then
  `‖p(A) e‖_A ≤ c ‖e‖_A` (the eigenvalues lie in `[μ, L]`).
* `cgT_error_le`: `cgT_minimizes` over `x₀ + Kₖ` at `y = -q(A) r₀` for the Chebyshev polynomial
  `p = 1 + X q` of `exists_poly_chebyshev_bound`, where `x₀ + y - x⋆ = p(A) (x₀ - x⋆)`, then the
  spectral reduction. `L < μ` forces `E = 0`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Krylov

open Polynomial
open SciLean.LinearAlgebra (krylov energyNorm mem_krylov_iterate)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `q(A) b ∈ Kₖ(A, b)` for a linear `A` and `deg q < k`.
Proof: routine (`aeval_eq_sum_range`: `q(A) b = Σ_{i ≤ deg q} qᵢ Aⁱ b`, each `Aⁱ b ∈ Kₖ`). -/
theorem aeval_mem_krylov (A : E →ₗ[ℝ] E) (b : E) {q : ℝ[X]} {k : ℕ} (hq : q.natDegree < k) :
    aeval A q b ∈ krylov (⇑A) b k := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [LinearMap.smul_apply, pow_apply_eq_iterate]
  exact Submodule.smul_mem _ _
    (mem_krylov_iterate (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hq)))

section Spectral

variable [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}

/-- In the orthonormal eigenvector basis of a symmetric `A`, `p(A)` multiplies the coordinate
`i` by `p(λᵢ)`.
Proof: routine (`Polynomial.induction_on`; `eigenvectorBasis_apply_self_apply` for `X`). -/
theorem repr_aeval_eigenvectorBasis (hA : A.IsSymmetric) (p : ℝ[X]) (v : E)
    (i : Fin (Module.finrank ℝ E)) :
    (hA.eigenvectorBasis rfl).repr (aeval A p v) i =
      p.eval (hA.eigenvalues rfl i) * (hA.eigenvectorBasis rfl).repr v i := by
  induction p using Polynomial.induction_on generalizing v with
  | C a =>
    simp [Module.algebraMap_end_apply]
  | add p q hp hq =>
    simp [hp, hq, add_mul]
  | monomial n a ih =>
    have e : (C a * X ^ (n + 1) : ℝ[X]) = C a * X ^ n * X := by ring
    rw [e, aeval_mul, aeval_X, mul_apply_eq_comp, ih,
      hA.eigenvectorBasis_apply_self_apply]
    simp only [eval_mul, eval_X, eval_C, eval_pow, RCLike.ofReal_real_eq_id, id]
    ring

/-- `⟪x, A x⟫ = Σᵢ λᵢ xᵢ²` in the orthonormal eigenvector basis of a symmetric `A`.
Proof: routine (`OrthonormalBasis.sum_inner_mul_inner`, `repr_apply_apply`,
`eigenvectorBasis_apply_self_apply`). -/
theorem inner_self_apply_eq_sum (hA : A.IsSymmetric) (x : E) :
    inner ℝ x (A x) = ∑ i, hA.eigenvalues rfl i * (hA.eigenvectorBasis rfl).repr x i ^ 2 := by
  rw [← (hA.eigenvectorBasis rfl).sum_inner_mul_inner x (A x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply,
    hA.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  ring

/-- The eigenvalues of a symmetric `A` with `μ ‖x‖² ≤ ⟪x, A x⟫ ≤ L ‖x‖²` lie in `[μ, L]`.
Proof: routine (the two bounds at the unit eigenvector, `⟪vᵢ, A vᵢ⟫ = λᵢ`). -/
theorem eigenvalues_mem_Icc (hA : A.IsSymmetric) {μ L : ℝ}
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2)
    (i : Fin (Module.finrank ℝ E)) : hA.eigenvalues rfl i ∈ Set.Icc μ L := by
  have hv : inner ℝ (hA.eigenvectorBasis rfl i) (A (hA.eigenvectorBasis rfl i)) =
      hA.eigenvalues rfl i := by
    rw [hA.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hA.eigenvectorBasis rfl).orthonormal.1 i]
    simp
  have hn : ‖hA.eigenvectorBasis rfl i‖ = 1 := (hA.eigenvectorBasis rfl).orthonormal.1 i
  have h1 := hlow (hA.eigenvectorBasis rfl i)
  have h2 := hup (hA.eigenvectorBasis rfl i)
  rw [hv, hn] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **The spectral reduction**: for a symmetric `A` with `μ ‖x‖² ≤ ⟪x, A x⟫ ≤ L ‖x‖²`, `0 ≤ μ`,
and a polynomial with `|p| ≤ c` on `[μ, L]`, `0 ≤ c`: `‖p(A) e‖_A ≤ c ‖e‖_A`.
Proof: medium. In the orthonormal eigenvector basis, `‖p(A) e‖²_A = Σᵢ λᵢ p(λᵢ)² eᵢ²` and
`‖e‖²_A = Σᵢ λᵢ eᵢ²` (`inner_self_apply_eq_sum`, `repr_aeval_eigenvectorBasis`); termwise
`λᵢ p(λᵢ)² ≤ c² λᵢ` since `λᵢ ∈ [μ, L]` (`eigenvalues_mem_Icc`) and `λᵢ ≥ 0`; then `Real.sqrt`. -/
theorem energyNorm_aeval_le (hA : A.IsSymmetric) {μ L c : ℝ} (hμ : 0 ≤ μ) (hc : 0 ≤ c)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2)
    (p : ℝ[X]) (hp : ∀ t ∈ Set.Icc μ L, |p.eval t| ≤ c) (e : E) :
    energyNorm A (aeval A p e) ≤ c * energyNorm A e := by
  unfold energyNorm
  have hsum : inner ℝ (aeval A p e) (A (aeval A p e)) ≤ c ^ 2 * inner ℝ e (A e) := by
    rw [inner_self_apply_eq_sum hA, inner_self_apply_eq_sum hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [repr_aeval_eigenvectorBasis hA]
    have hi := eigenvalues_mem_Icc hA hlow hup i
    have hl : 0 ≤ hA.eigenvalues rfl i := hμ.trans hi.1
    have hpi : (p.eval (hA.eigenvalues rfl i)) ^ 2 ≤ c ^ 2 := by
      have := hp _ hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hx : 0 ≤ (hA.eigenvectorBasis rfl).repr e i ^ 2 := sq_nonneg _
    calc hA.eigenvalues rfl i *
          (p.eval (hA.eigenvalues rfl i) * (hA.eigenvectorBasis rfl).repr e i) ^ 2
        = (hA.eigenvalues rfl i * (hA.eigenvectorBasis rfl).repr e i ^ 2) *
            (p.eval (hA.eigenvalues rfl i)) ^ 2 := by ring
      _ ≤ (hA.eigenvalues rfl i * (hA.eigenvectorBasis rfl).repr e i ^ 2) * c ^ 2 :=
          mul_le_mul_of_nonneg_left hpi (mul_nonneg hl hx)
      _ = c ^ 2 * (hA.eigenvalues rfl i * (hA.eigenvectorBasis rfl).repr e i ^ 2) := by ring
  calc Real.sqrt (inner ℝ (aeval A p e) (A (aeval A p e)))
      ≤ Real.sqrt (c ^ 2 * inner ℝ e (A e)) := Real.sqrt_le_sqrt hsum
    _ = c * Real.sqrt (inner ℝ e (A e)) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end Spectral

/-- **The condition-number bound of CG** without preconditioner: on a finite-dimensional `E`,
for a symmetric `A` with `μ ‖x‖² ≤ ⟪x, A x⟫ ≤ L ‖x‖²`, `0 < μ`, and `A x⋆ = b`, the result `x`
and the iteration count `k` of `cgT A id b x₀ rtol atol maxIt` satisfy
`‖x - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ ‖x₀ - x⋆‖_A` with `κ = L / μ`, for every outcome.
Proof: medium. `L < μ` forces `E = 0`. Otherwise take `p` of `exists_poly_chebyshev_bound` and
write `p = (divX p) X + 1` (`divX_mul_X_add`, `p(0) = 1`); with `r₀ = b - A x₀ = -A (x₀ - x⋆)`,
`y = -(divX p)(A) r₀ ∈ Kₖ` (`aeval_mem_krylov`, `deg divX p < k`, or `divX p = 0`) and
`x₀ + y - x⋆ = p(A) (x₀ - x⋆)`; then `cgT_minimizes` and `energyNorm_aeval_le`. -/
theorem cgT_error_le [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {μ L : ℝ}
    (hμ : 0 < μ) (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x))
    (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) (b x₀ xs : E) (hxs : A xs = b)
    (rtol atol : ℝ) (maxIt : ℕ) :
    energyNorm A ((cgT (⇑A) id b x₀ rtol atol maxIt).1 - xs) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^
          (cgT (⇑A) id b x₀ rtol atol maxIt).2.2 * energyNorm A (x₀ - xs) := by
  have hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y) := fun y hy =>
    lt_of_lt_of_le (mul_pos hμ (pow_pos (norm_pos_iff.mpr hy) 2)) (hlow y)
  rcases lt_or_ge L μ with hLμ | hμL
  · -- `L < μ`: every vector is zero
    have hzero : ∀ y : E, y = 0 := fun y => by
      have h := (hlow y).trans (hup y)
      have h2 : ‖y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖y‖]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))
    rw [hzero ((cgT (⇑A) id b x₀ rtol atol maxIt).1 - xs), hzero (x₀ - xs)]
    simp [energyNorm]
  set k := (cgT (⇑A) id b x₀ rtol atol maxIt).2.2 with hk
  obtain ⟨p, hp0, hpdeg, hpb⟩ := exists_poly_chebyshev_bound hμ hμL k
  have hs : 1 ≤ Real.sqrt (L / μ) := by
    rw [Real.one_le_sqrt]
    exact (one_le_div hμ).mpr hμL
  have hc : 0 ≤ 2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k :=
    mul_nonneg zero_le_two (pow_nonneg (div_nonneg (by linarith) (by linarith)) k)
  -- `y = -(divX p)(A) r₀ ∈ Kₖ`
  set y : E := -(aeval A (divX p) (b - A x₀)) with hy
  have hymem : y ∈ krylov (⇑A) (b - A x₀) k := by
    refine Submodule.neg_mem _ ?_
    by_cases hd : divX p = 0
    · rw [hd, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · refine aeval_mem_krylov A _ ?_
      have hpn : p.natDegree ≠ 0 := by
        intro h0
        exact hd (divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero h0))
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
  -- `x₀ + y - x⋆ = p(A) (x₀ - x⋆)`
  have hyp : x₀ + y - xs = aeval A p (x₀ - xs) := by
    have hcoeff : p.coeff 0 = 1 := by rw [← hp0, coeff_zero_eq_eval_zero]
    have hr0 : b - A x₀ = -(A (x₀ - xs)) := by rw [map_sub, hxs]; abel
    rw [hy, hr0, map_neg, neg_neg]
    conv_rhs => rw [← divX_mul_X_add p, hcoeff]
    rw [aeval_add, aeval_mul, aeval_X, aeval_C, LinearMap.add_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply, one_smul]
    abel
  calc energyNorm A ((cgT (⇑A) id b x₀ rtol atol maxIt).1 - xs)
      ≤ energyNorm A (x₀ + y - xs) := cgT_minimizes hA hpos xs hxs rtol atol maxIt y hymem
    _ = energyNorm A (aeval A p (x₀ - xs)) := by rw [hyp]
    _ ≤ 2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k * energyNorm A (x₀ - xs) :=
        energyNorm_aeval_le hA hμ.le hc hlow hup p hpb _

end SciLean.Theory.LinearAlgebra.Krylov
