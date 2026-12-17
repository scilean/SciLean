/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.SVD
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Theory: the Eckart–Young upper bound

Mathlib only: no NumLean, no `Impl`. In the spectral norm `‖·‖₂` (Mathlib's `Matrix.l2OpNorm`,
through the scoped instances of `Matrix.Norms.L2Operator`, the norm of the base `eckart_young`),
the truncation error of an SVD is at most the first dropped singular value:
`‖A - svdTruncate U σ V k‖₂ ≤ σₖ`, and `0` for `k ≥ n` (`opNorm_sub_svdTruncate_le`).

* `svdTail σ k`: `σ` with the entries `i < k` set to `0`; `sub_svdTruncate`:
  `U diag σ Vᵀ - svdTruncate U σ V k = U diag (svdTail σ k) Vᵀ`.
* `mulVec_dot_of_orthonormal`: for `M = U diag τ Vᵀ` with `τ ≥ 0` and orthonormal columns of `U`
  where `τᵢ > 0`, `(M x) ⬝ (M x) = Σᵢ τᵢ² ((Vᵀ x)ᵢ)²` (`transpose_mul_self_of_orthonormal`);
  `IsSVD.mulVec_dot` for `A` and `IsSVD.sub_svdTruncate_mulVec_dot` for `A - Aₖ`.
* `dot_transpose_mulVec`: `(Vᵀ x) ⬝ (Vᵀ x) = x ⬝ x` for `V Vᵀ = 1`.
* `sub_svdTruncate_mulVec_dot_le`: `((A - Aₖ) x) ⬝ ((A - Aₖ) x) ≤ c² (x ⬝ x)` with `c = σₖ` (or
  `0`), since `σ` is antitone; then the operator norm by `ContinuousLinearMap.opNorm_le_bound` and
  `EuclideanSpace.norm_eq`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.SVD

open Matrix SciLean.LinearAlgebra

variable {m n : ℕ}

/-- `σ` with the first `k` entries set to `0`: `σᵢ` for `i ≥ k`, else `0`.
Proof: not applicable (definition). -/
def svdTail (σ : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ := if k ≤ (i : ℕ) then σ i else 0

/-- The truncation error `U diag σ Vᵀ - svdTruncate U σ V k` is `U diag (svdTail σ k) Vᵀ`.
Proof: routine (`Matrix.mul_sub`, `Matrix.sub_mul`, `diagonal_sub`, entry by entry). -/
theorem sub_svdTruncate (U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    U * diagonal σ * Vᵀ - svdTruncate U σ V k = U * diagonal (svdTail σ k) * Vᵀ := by
  have hd : diagonal σ - diagonal (fun i : Fin n => if (i : ℕ) < k then σ i else 0) =
      diagonal (svdTail σ k) := by
    rw [diagonal_sub]
    congr 1
    funext i
    unfold svdTail
    split_ifs with h1 h2 <;> first | omega | ring
  unfold svdTruncate
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]

/-- `(M x) ⬝ (M x) = ((Mᵀ M) x) ⬝ x`.
Proof: routine (`Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`, `Matrix.mulVec_mulVec`). -/
theorem mulVec_dot_self (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ((Mᵀ * M) *ᵥ x) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]

/-- For `M = U diag τ Vᵀ` with `τ ≥ 0` and the columns of `U` with `τᵢ > 0` orthonormal,
`(M x) ⬝ (M x) = Σᵢ τᵢ² ((Vᵀ x)ᵢ)²`.
Proof: routine (`mulVec_dot_self`, `transpose_mul_self_of_orthonormal`; then `Vᵀ x` is moved
across the dot product). -/
theorem mulVec_dot_of_orthonormal {U : Matrix (Fin m) (Fin n) ℝ} {τ : Fin n → ℝ}
    (V : Matrix (Fin n) (Fin n) ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (hU : ∀ i j, 0 < τ i → 0 < τ j → (Uᵀ * U) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (x : Fin n → ℝ) :
    ((U * diagonal τ * Vᵀ) *ᵥ x) ⬝ᵥ ((U * diagonal τ * Vᵀ) *ᵥ x) =
      ∑ i, τ i ^ 2 * ((Vᵀ *ᵥ x) i) ^ 2 := by
  rw [mulVec_dot_self, transpose_mul_self_of_orthonormal V hτ hU, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For an `IsSVD`, `(A x) ⬝ (A x) = Σᵢ σᵢ² ((Vᵀ x)ᵢ)²`.
Proof: routine (`mulVec_dot_of_orthonormal` with `h.eq`, `h.nonneg`, `h.orthonormal`). -/
theorem IsSVD.mulVec_dot {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i, σ i ^ 2 * ((Vᵀ *ᵥ x) i) ^ 2 := by
  rw [h.eq]
  exact mulVec_dot_of_orthonormal V h.nonneg h.orthonormal x

/-- For an `IsSVD`, the truncation error has `((A - Aₖ) x) ⬝ ((A - Aₖ) x) =
Σᵢ (svdTail σ k)ᵢ² ((Vᵀ x)ᵢ)²`.
Proof: routine (`sub_svdTruncate`, `mulVec_dot_of_orthonormal`: `svdTail σ k ≥ 0`, and
`(svdTail σ k)ᵢ > 0` gives `σᵢ > 0`). -/
theorem IsSVD.sub_svdTruncate_mulVec_dot {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) (x : Fin n → ℝ) :
    ((A - svdTruncate U σ V k) *ᵥ x) ⬝ᵥ ((A - svdTruncate U σ V k) *ᵥ x) =
      ∑ i, svdTail σ k i ^ 2 * ((Vᵀ *ᵥ x) i) ^ 2 := by
  have hpos : ∀ i, 0 < svdTail σ k i → 0 < σ i := fun i hi => by
    unfold svdTail at hi; split_ifs at hi; exacts [hi, absurd hi (lt_irrefl 0)]
  rw [h.eq, sub_svdTruncate]
  refine mulVec_dot_of_orthonormal V (fun i => ?_) (fun i j hi hj => h.orthonormal i j
    (hpos i hi) (hpos j hj)) x
  unfold svdTail; split_ifs; exacts [h.nonneg i, le_rfl]

/-- An orthogonal `V` (`V Vᵀ = 1`) keeps the dot product: `(Vᵀ x) ⬝ (Vᵀ x) = x ⬝ x`.
Proof: routine (`mulVec_dot_self` with `Vᵀᵀ Vᵀ = V Vᵀ = 1`). -/
theorem dot_transpose_mulVec {V : Matrix (Fin n) (Fin n) ℝ} (hV : V * Vᵀ = 1) (x : Fin n → ℝ) :
    (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [mulVec_dot_self, transpose_transpose, hV, one_mulVec]

/-- The bound `c = σₖ` (or `0` for `k ≥ n`) of the truncation error.
Proof: not applicable (definition). -/
def tailBound (σ : Fin n → ℝ) (k : ℕ) : ℝ := if hk : k < n then σ ⟨k, hk⟩ else 0

/-- Every entry of `svdTail σ k` is at most `tailBound σ k` in square, for an `IsSVD`.
Proof: routine (`σ` antitone and nonnegative; for `k ≥ n` every entry is `0`). -/
theorem svdTail_sq_le {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) (i : Fin n) :
    svdTail σ k i ^ 2 ≤ tailBound σ k ^ 2 := by
  unfold svdTail tailBound
  split_ifs with h1 h2
  · exact pow_le_pow_left₀ (h.nonneg i) (h.antitone (Fin.mk_le_of_le_val h1)) 2
  · exact absurd (lt_of_le_of_lt h1 i.2) h2
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  · exact le_rfl

/-- The truncation error in a vector: `((A - Aₖ) x) ⬝ ((A - Aₖ) x) ≤ c² (x ⬝ x)` with
`c = tailBound σ k`.
Proof: routine (`IsSVD.sub_svdTruncate_mulVec_dot`, `svdTail_sq_le` term by term, and
`dot_transpose_mulVec`). -/
theorem sub_svdTruncate_mulVec_dot_le {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) (x : Fin n → ℝ) :
    ((A - svdTruncate U σ V k) *ᵥ x) ⬝ᵥ ((A - svdTruncate U σ V k) *ᵥ x) ≤
      tailBound σ k ^ 2 * (x ⬝ᵥ x) := by
  have hV : V * Vᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h.orthogonal
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [IsSVD.sub_svdTruncate_mulVec_dot h, ← dot_transpose_mulVec hV x, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (svdTail_sq_le h k i) (sq_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young, upper bound**: in the spectral norm, the truncation error of an SVD is at most
the first dropped singular value, `‖A - svdTruncate U σ V k‖₂ ≤ σₖ`, and `0` for `k ≥ n`.
Proof: routine (`ContinuousLinearMap.opNorm_le_bound` on `Matrix.l2_opNorm_def`;
`‖(A - Aₖ) x‖ = √((A - Aₖ) x ⬝ (A - Aₖ) x) ≤ √(c² (x ⬝ x)) = c ‖x‖` by `EuclideanSpace.norm_eq`
and `sub_svdTruncate_mulVec_dot_le`). -/
theorem opNorm_sub_svdTruncate_le {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) :
    ‖A - svdTruncate U σ V k‖ ≤ if hk : k < n then σ ⟨k, hk⟩ else 0 := by
  have hc : 0 ≤ tailBound σ k := by
    unfold tailBound; split_ifs; exacts [h.nonneg _, le_rfl]
  show ‖A - svdTruncate U σ V k‖ ≤ tailBound σ k
  rw [Matrix.l2_opNorm_def]
  have key : ∀ {p : ℕ} (y : EuclideanSpace ℝ (Fin p)), ‖y‖ = Real.sqrt (y.ofLp ⬝ᵥ y.ofLp) := by
    intro p y
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [key, key x]
  rw [show ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - svdTruncate U σ V k) x).ofLp =
      (A - svdTruncate U σ V k) *ᵥ x.ofLp from rfl, ← Real.sqrt_sq hc,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (sub_svdTruncate_mulVec_dot_le h k _)

/-! ### The lower bound -/

/-- The Euclidean norm as the square root of the dot product.
Proof: routine (`EuclideanSpace.norm_eq`). -/
theorem norm_euclidean_eq_sqrt_dot {p : ℕ} (y : EuclideanSpace ℝ (Fin p)) :
    ‖y‖ = Real.sqrt (y.ofLp ⬝ᵥ y.ofLp) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

/-- For `Vᵀ V = 1`, `k < n` and `rank B ≤ k`, some `x ≠ 0` has `B x = 0` and lies in the span of
the first `k + 1` columns of `V`: `(Vᵀ x)ᵢ = 0` for `i > k`.
Proof: routine (with `W` the first `k + 1` columns of `V`, `rank (B W) ≤ rank B ≤ k < k + 1`, so
the kernel of `B W` is nonzero by `LinearMap.finrank_range_add_finrank_ker`; for `c ≠ 0` in it,
`x = W c`, `Wᵀ W = 1` gives `x ⬝ x = c ⬝ c ≠ 0`, and `(Vᵀ W)ᵢⱼ = 0` for `i > k`). -/
theorem exists_ker_mem_span_cols {V : Matrix (Fin n) (Fin n) ℝ} (hVV : Vᵀ * V = 1) {k : ℕ}
    (hk : k < n) (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ k) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ B *ᵥ x = 0 ∧ ∀ i : Fin n, k < (i : ℕ) → (Vᵀ *ᵥ x) i = 0 := by
  let W : Matrix (Fin n) (Fin (k + 1)) ℝ := V.submatrix id (Fin.castLE hk)
  have hrank : (B * W).rank ≤ k := (Matrix.rank_mul_le_left B W).trans hB
  have h1 := LinearMap.finrank_range_add_finrank_ker (B * W).mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : 0 < Module.finrank ℝ (LinearMap.ker (B * W).mulVecLin) := by
    have : Module.finrank ℝ (LinearMap.range (B * W).mulVecLin) ≤ k :=
      (Matrix.finrank_range_mulVecLin _).trans_le hrank
    omega
  obtain ⟨⟨c, hc⟩, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h2
  have hc0' : c ≠ 0 := fun e => hc0 (Subtype.ext e)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  have hWW : Wᵀ * W = 1 := by
    ext a b
    have := congrFun (congrFun hVV (Fin.castLE hk a)) (Fin.castLE hk b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this ⊢
    simpa [W, Fin.castLE_inj] using this
  refine ⟨W *ᵥ c, fun e => hc0' ?_, by rw [mulVec_mulVec]; exact hc, fun i hi => ?_⟩
  · have := mulVec_dot_self W c
    rw [e, hWW, one_mulVec] at this
    exact dotProduct_self_eq_zero.mp (by simpa using this.symm)
  · have hVW : ∀ j, (Vᵀ * W) i j = 0 := fun j => by
      have e : (Vᵀ * W) i j = (Vᵀ * V) i (Fin.castLE hk j) := by simp [W, Matrix.mul_apply]
      rw [e, hVV, Matrix.one_apply_ne]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega
    rw [mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, hVW]

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young, lower bound**: for an SVD and `rank B ≤ k < n`, `σₖ ≤ ‖A - B‖₂`.
Proof: routine (`exists_ker_mem_span_cols` gives `x ≠ 0` with `B x = 0` and `Vᵀ x` supported on
`i ≤ k`; then `(A - B) x = A x` and `‖A x‖² = Σ_{i ≤ k} σᵢ² ((Vᵀ x)ᵢ)² ≥ σₖ² ‖x‖²` by
`IsSVD.mulVec_dot`, the antitone `σ` and `dot_transpose_mulVec`; and
`‖(A - B) x‖ ≤ ‖A - B‖ ‖x‖`, `ContinuousLinearMap.le_opNorm`). -/
theorem le_opNorm_sub_of_rank_le {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) {k : ℕ} (hk : k < n)
    (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ k) : σ ⟨k, hk⟩ ≤ ‖A - B‖ := by
  have hVV : Vᵀ * V = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.orthogonal
    simpa [Matrix.star_eq_conjTranspose] using this
  have hV' : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hVV
  obtain ⟨x, hx0, hBx, hsupp⟩ := exists_ker_mem_span_cols hVV hk B hB
  have hAx : (A - B) *ᵥ x = A *ᵥ x := by rw [sub_mulVec, hBx, sub_zero]
  have hdot : σ ⟨k, hk⟩ ^ 2 * (x ⬝ᵥ x) ≤ ((A - B) *ᵥ x) ⬝ᵥ ((A - B) *ᵥ x) := by
    rw [hAx, IsSVD.mulVec_dot h, ← dot_transpose_mulVec hV' x, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq]
    by_cases hi : k < (i : ℕ)
    · rw [hsupp i hi]; simp
    · have hle : i ≤ ⟨k, hk⟩ := Fin.le_iff_val_le_val.mpr (by simp only; omega)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h.nonneg _) (h.antitone hle) 2) (sq_nonneg _)
  have hxpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (fun e => hx0 (dotProduct_self_eq_zero.mp e.symm))
  have hσ := h.nonneg ⟨k, hk⟩
  rw [Matrix.l2_opNorm_def]
  have hle := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - B)).le_opNorm
    (WithLp.toLp 2 x)
  rw [norm_euclidean_eq_sqrt_dot, norm_euclidean_eq_sqrt_dot] at hle
  rw [show ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A - B)
      (WithLp.toLp 2 x)).ofLp = (A - B) *ᵥ x from rfl, WithLp.ofLp_toLp] at hle
  have hs : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hxpos
  refine le_of_mul_le_mul_right ?_ hs
  calc σ ⟨k, hk⟩ * Real.sqrt (x ⬝ᵥ x)
      = Real.sqrt (σ ⟨k, hk⟩ ^ 2 * (x ⬝ᵥ x)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]
    _ ≤ Real.sqrt (((A - B) *ᵥ x) ⬝ᵥ ((A - B) *ᵥ x)) := Real.sqrt_le_sqrt hdot
    _ ≤ _ := hle

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young** (Eckart–Young–Mirsky) in the spectral norm: for an SVD `A = U diag σ Vᵀ`,
the truncation `svdTruncate U σ V k` is a best approximation of `A` among the matrices of rank at
most `k`.
Proof: routine (for `k < n`, `‖A - Aₖ‖₂ ≤ σₖ ≤ ‖A - B‖₂` by `opNorm_sub_svdTruncate_le` and
`le_opNorm_sub_of_rank_le`; for `k ≥ n`, `‖A - Aₖ‖₂ ≤ 0`). -/
theorem eckart_young {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : B.rank ≤ k) : ‖A - svdTruncate U σ V k‖ ≤ ‖A - B‖ := by
  have hup := opNorm_sub_svdTruncate_le h k
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte] at hup
    exact hup.trans (le_opNorm_sub_of_rank_le h hk B hB)
  · simp only [hk, ↓reduceDIte] at hup
    exact hup.trans (norm_nonneg _)

end SciLean.Theory.LinearAlgebra.SVD
