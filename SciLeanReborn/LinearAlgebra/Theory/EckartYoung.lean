module

public import SciLeanReborn.LinearAlgebra.Theory.SVD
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

namespace SciLeanReborn.Theory.LinearAlgebra.SVD

open Matrix SciLeanReborn.LinearAlgebra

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

end SciLeanReborn.Theory.LinearAlgebra.SVD
