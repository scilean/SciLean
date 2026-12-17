/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Impl.QR
public import SciLean.LinearAlgebra.Internal.Theory.LeastSquares
public import SciLean.LinearAlgebra.Internal.Spec.QR
public import SciLean.LinearAlgebra.Internal.Spec.Triangular
public import SciLean.LinearAlgebra.Internal.Spec.Norm

/-!
# Spec: least squares by QR at `ℝ`

`lstsq A b = some x` (`Impl.LinearAlgebra.QR.lstsq`) holds iff `nJ ≤ nI`, the diagonal of `R` is
nonzero (`hasZeroDiag_eq`, `hasZeroDiag_false_iff`: the exact zero test on the copy of the
packed factor) and `x` is the back substitution with `R` of the first `nJ` entries of `Qᵀ b`
(`lstsq_some`, `lstsq_isSome_of`). With `solveUpperTriangular_spec`, `applyQT_eq_q` and
`factor_spec` this gives `R x = Qᵀ b` for the thin `Q`, `R` of `factor A` (`A = Q R`, `Qᵀ Q = 1`),
hence the normal equations (`lstsq_normal`, `Theory.LinearAlgebra.LeastSquares.normal_of_qr`).
`norm_sq_resid` moves the tensor norms of the residual to dot products of Mathlib vectors, and
`lstsq_isMin`, `lstsq_isSome_iff` and `lstsq_unique` follow from `Theory/LeastSquares.lean`.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.QR

open NumLean SciLean.Impl.LinearAlgebra SciLean.Theory.LinearAlgebra.QR
  SciLean.Theory.LinearAlgebra.LeastSquares Matrix

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- `hasZeroDiag` is true iff some diagonal entry `a[j, j]`, `j < n`, of the `m × n` matrix is
zero.
Proof: routine (`forAllIn'_rco_result` with the invariant `z = true` iff a zero was found among
the columns `< k`; `req_real`). -/
theorem hasZeroDiag_eq (m n : ℕ) (hle : n ≤ m) (s : ℝ) (a : ℝ^[m, n]) :
    QR.hasZeroDiag m n hle s a = true ↔
      ∃ j : Fin n, ent a ⟨j, lt_of_lt_of_le j.2 hle⟩ j = 0 := by
  unfold QR.hasZeroDiag
  simp only [Id.run]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) _ _
    (fun k z => z = true ↔ ∃ j : Fin n, (j : ℕ) < k ∧ ent a ⟨j, lt_of_lt_of_le j.2 hle⟩ j = 0)
    (fun z => z = true ↔ ∃ j : Fin n, ent a ⟨j, lt_of_lt_of_le j.2 hle⟩ j = 0) ?_ ?_ ?_
  · simp
  · intro k hk z hz
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    simp only [get_pair, isTiny_real, decide_eq_true_eq]
    by_cases h : ent a ⟨k, lt_of_lt_of_le hk' hle⟩ ⟨k, hk'⟩ = 0
    · simp only [h, ↓reduceIte, pure]
      exact iff_of_true trivial ⟨⟨k, hk'⟩, Nat.lt_succ_self k, h⟩
    · simp only [h, ↓reduceIte, pure, hz]
      constructor
      · rintro ⟨j, hj, hj0⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hj0⟩
      · rintro ⟨j, hj, hj0⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact ⟨j, hj, hj0⟩
        · exfalso
          apply h
          have : j = ⟨k, hk'⟩ := Fin.ext hj
          subst this
          exact hj0
  · intro z hz
    rw [hz]
    simp

/-- The diagonal of `R` read from the copy: `hasZeroDiag` fails iff every diagonal entry of
`matrixEquiv (QR.r f)` is nonzero. -/
theorem hasZeroDiag_false_iff (f : QR ℝ I J) (hle : nJ ≤ nI) (s : ℝ) :
    QR.hasZeroDiag nI nJ hle s (f.qr.reindex (J := Fin nI × Fin nJ)) = false ↔
      ∀ j : Fin nJ, (Tensor.matrixEquiv (K := ℝ) (QR.r f)).submatrix fromFin fromFin j j ≠ 0 := by
  rw [← Bool.not_eq_true, hasZeroDiag_eq, not_exists]
  refine forall_congr' fun j => ?_
  rw [matrixEquiv_r]
  have hj : (j : ℕ) < nI := lt_of_lt_of_le j.2 hle
  simp only [Matrix.of_apply, le_refl, hj, and_self, ↓reduceDIte]
  rw [← get_reindex_pair f.qr ⟨j, hj⟩ j]
  rfl

/-- If `lstsq A b = some x`, then `nJ ≤ nI`, the diagonal of `R` is nonzero, and `R x` is the first
`nJ` entries of `Qᵀ b`. -/
theorem lstsq_some (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : QR.lstsq A b = some x) :
    nJ ≤ nI ∧
        (∀ j : Fin nJ,
        (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin fromFin j j ≠ 0) ∧
      (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin fromFin *ᵥ
          (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) =
        ((Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))).submatrix fromFin fromFin)ᵀ *ᵥ
            (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) := by
  unfold QR.lstsq at h
  by_cases h1 : nI < nJ
  · simp [h1] at h
  · simp only [h1, ↓reduceDIte] at h
    have hle : nJ ≤ nI := Nat.le_of_not_lt h1
    by_cases h2 : QR.hasZeroDiag nI nJ hle (LU.maxAbs (A.reindex (J := Fin (nI * nJ))))
        ((QR.factor A).qr.reindex (J := Fin nI × Fin nJ)) = true
    · simp [h2] at h
    · have h2' := Bool.eq_false_iff.mpr h2
      have hd := (hasZeroDiag_false_iff (QR.factor A) hle _).mp h2'
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      have hx := Option.some.inj h
      refine ⟨hle, hd, ?_⟩
      have hU := (factor_spec A hle).2.2
      have key : ∀ c : ℝ^[J], x = LU.solveUpperTriangular (QR.r (QR.factor A)) c →
          (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin fromFin *ᵥ
              (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) =
            (Tensor.linearEquivFun (K := ℝ) c ∘ fromFin) := by
        intro c hc
        have hsolve := solveUpperTriangular_spec (QR.r (QR.factor A)) c hU hd
        rw [← hc] at hsolve
        rw [← linearEquivFun_mulVec_comp, hsolve]
      rw [key _ hx.symm]
      funext k
      rw [Function.comp_apply, LU.linearEquivFun_reindex]
      refine ((Tensor.Lemmas.getElem_eq_get _ _).symm.trans (Tensor.Lemmas.getElem_ofFn _ _)).trans ?_
      rw [LU.get_reindex_fin]
      exact applyQT_eq_q (QR.factor A) hle b k

/-- If `nJ ≤ nI` and the diagonal of `R` is nonzero, `lstsq` succeeds. -/
theorem lstsq_isSome_of (A : ℝ^[I, J]) (b : ℝ^[I]) (hle : nJ ≤ nI)
    (hd : ∀ j : Fin nJ,
        (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin fromFin j j ≠ 0) :
    (QR.lstsq A b).isSome = true := by
  unfold QR.lstsq
  have h1 : ¬ nI < nJ := not_lt.mpr hle
  have h2' := (hasZeroDiag_false_iff (QR.factor A) hle
    (LU.maxAbs (A.reindex (J := Fin (nI * nJ))))).mpr hd
  simp only [h1, ↓reduceDIte, h2', Bool.false_eq_true, ↓reduceIte, Option.isSome_some]

/-- The squared residual norm of the tensors is the dot product of the residual of the matrices. -/
theorem norm_sq_resid (A : ℝ^[I, J]) (x : ℝ^[J]) (b : ℝ^[I]) :
    ‖A *ᵥ x - b‖ ^ 2 =
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
          (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) -
          (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ⬝ᵥ
        ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
            (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) -
          (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) := by
  rw [norm_sq_eq_dotProduct, linearEquivFun_sub_comp, linearEquivFun_mulVec_comp]

/-- `lstsq A b = some x` gives the normal equations for `x`, and `nJ ≤ nI` with a nonzero diagonal
of `R`. -/
theorem lstsq_normal (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : QR.lstsq A b = some x) :
    nJ ≤ nI ∧
        (∀ j : Fin nJ,
        (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin fromFin j j ≠ 0) ∧
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin)ᵀ *ᵥ
          ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
        (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) -
            (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) = 0 := by
  obtain ⟨hle, hd, hx⟩ := lstsq_some A b x h
  obtain ⟨hA, hQ, -⟩ := factor_spec A hle
  exact ⟨hle, hd, normal_of_qr hQ hA hx⟩

/-- `lstsq` returns a least squares solution: it minimizes `‖A x - b‖`.
Proof: routine (`lstsq_some`: `R x = Qᵀ b`; `normal_of_qr` and `isMin_of_normal`; square roots). -/
theorem lstsq_isMin (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : QR.lstsq A b = some x)
    (y : ℝ^[J]) : ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖ := by
  obtain ⟨-, -, hn⟩ := lstsq_normal A b x h
  have := isMin_of_normal hn (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin)
  rw [← norm_sq_resid, ← norm_sq_resid] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

/-- `lstsq` succeeds iff `A` has full column rank (injective `A *ᵥ`), whatever `b` is.
Proof: routine (`nJ ≤ nI` and a nonzero diagonal of `R` give injectivity by
`injective_iff_diag_ne_zero`; conversely injectivity forces `nJ ≤ nI` by `not_injective_of_lt`
and then a nonzero diagonal). -/
theorem lstsq_isSome_iff (A : ℝ^[I, J]) (b : ℝ^[I]) :
    (QR.lstsq A b).isSome ↔
        Function.Injective ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).mulVec := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hle, hd, -⟩ := lstsq_normal A b x hx
    obtain ⟨hA, hQ, hR⟩ := factor_spec A hle
    exact (injective_iff_diag_ne_zero hQ hA hR).mpr hd
  · intro hinj
    have hle : nJ ≤ nI := by
      by_contra hlt
      exact not_injective_of_lt _ (not_le.mp hlt) hinj
    obtain ⟨hA, hQ, hR⟩ := factor_spec A hle
    exact lstsq_isSome_of A b hle ((injective_iff_diag_ne_zero hQ hA hR).mp hinj)

/-- The least squares solution is the unique minimizer.
Proof: routine (`lstsq_normal`, injectivity by `injective_iff_diag_ne_zero`,
`eq_of_normal_of_injective`). -/
theorem lstsq_unique (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : QR.lstsq A b = some x)
    (y : ℝ^[J]) (hy : ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ x - b‖) : y = x := by
  obtain ⟨hle, hd, hn⟩ := lstsq_normal A b x h
  obtain ⟨hA, hQ, hR⟩ := factor_spec A hle
  have hinj := (injective_iff_diag_ne_zero hQ hA hR).mpr hd
  have hy' : ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
      (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) -
        (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ⬝ᵥ
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
          (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) -
        (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ≤
    ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
        (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) -
        (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ⬝ᵥ
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
          (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) -
        (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) := by
    rw [← norm_sq_resid, ← norm_sq_resid]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  exact eq_of_linearEquivFun_comp_fromFin (eq_of_normal_of_injective hn hinj hy')

end SciLean.Spec.LinearAlgebra.QR
