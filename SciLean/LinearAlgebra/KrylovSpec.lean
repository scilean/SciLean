/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Krylov
public import SciLean.LinearAlgebra.Internal.Spec.Arnoldi
public import SciLean.LinearAlgebra.Internal.Spec.Lanczos
public import SciLean.LinearAlgebra.Internal.Spec.Ritz
public import SciLean.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLean.LinearAlgebra.Internal.Theory.Lanczos
public import SciLean.LinearAlgebra.Internal.Theory.Ritz
public import SciLean.LinearAlgebra.Internal.Theory.Krylov
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear algebra: guarantees of the Krylov decompositions

What the functions of `SciLean.LinearAlgebra.Krylov` are proved to do.

* **Arnoldi:** `arnoldi_orthonormal`, `arnoldi_span`, `arnoldi_relation`, `arnoldi_breakdown`.
* **Lanczos:** `lanczos_eq_arnoldi`.
* **Ritz values:** `Arnoldi.ritzValues_spec`, `Arnoldi.ritzValues_charpoly`,
  `LanczosCoeffs.ritzValues_spec`, `LanczosCoeffs.ritzValues_charpoly`.
* **Exact at a breakdown:** `Arnoldi.ritzValues_exact_of_breakdown`,
  `Lanczos.ritzValues_exact_of_breakdown`.

All statements are in exact arithmetic at `ℝ`, so they do not cover the loss of orthogonality at
`Float`.

The operator is a linear map on a state type `X` at the level `Krylov` of `SciLean/Basic.lean`, with
the inner product `inner ℝ` of `X`. `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` are instances. Symmetry
of the operator is stated as $⟪A u, v⟫ = ⟪u, A v⟫$, and the characteristic polynomial is
`LinearMap.charpoly A` on a finite dimensional `X`. A matrix is read as `Tensor.matrixEquiv (K := ℝ)
A`, a Mathlib `Matrix (Fin m) (Fin n) ℝ`. -/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

/-! ### Krylov subspaces: Arnoldi and Lanczos

`SciLean.LinearAlgebra.krylov A b j` is $span \{b, A b, …, A^{j-1} b\}$. The vectors
$v_0, …, v_{steps}$ exist whether or not a breakdown happens, and `steps < k` means that step
`steps`
broke down. -/

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- The vectors of `SciLean.LinearAlgebra.arnoldi` are orthonormal for the inner product of `X`, for
`b ≠ 0`: $v_0, …, v_{steps}$ are orthonormal, `steps ≤ k`, and the vectors after them are zero. -/
-- Proof: `arnoldi` at `ℝ` is the mirror `arnoldiT`, and
-- `Theory.LinearAlgebra.Krylov.arnoldiT_orthonormal` by the loop invariant `ArnoldiInv`, on `WithLp
-- 2 X`: `w` is orthogonal to `v₀, …, vⱼ` after the modified Gram–Schmidt pass, which for
-- orthonormal `vᵢ` subtracts the projections `⟪vᵢ, A vⱼ⟫ vᵢ` (`mgsT_eq`); `vⱼ₊₁ = w / ‖w‖₂` with
-- `‖w‖₂ > 0`.
theorem arnoldi_orthonormal (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ X k) (ha : arnoldi A b k = a) :
    a.steps ≤ k ∧
      (∀ i j : Fin (k + 1), (i : ℕ) ≤ a.steps → (j : ℕ) ≤ a.steps →
        inner ℝ (a.vec i) (a.vec j) = if i = j then 1 else 0) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → a.vec j = 0 :=
  Spec.LinearAlgebra.arnoldi_orthonormal A b hb k a ha

/-- The vectors of `SciLean.LinearAlgebra.arnoldi` span the Krylov spaces: $v_0, …, v_j$ span
`krylov A b (j + 1)`, for `j ≤ steps`. -/
-- Proof: from `Theory.LinearAlgebra.Krylov.arnoldiT_span`: induction on `j`, `vⱼ₊₁ ∈ span {A vⱼ,
-- v₀, …, vⱼ}` and, as `hⱼ₊₁ⱼ ≠ 0`, `A vⱼ ∈ span {v₀, …, vⱼ₊₁}`; `A Kⱼ₊₁ ⊆ Kⱼ₊₂`.
theorem arnoldi_span (A : X →ₗ[ℝ] X) (b : X) (k : ℕ) (a : Arnoldi ℝ X k)
    (ha : arnoldi A b k = a) (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (a.vec '' Set.Iic j) = krylov A b ((j : ℕ) + 1) :=
  Spec.LinearAlgebra.arnoldi_span A b k a ha j hj

/-- The result of `SciLean.LinearAlgebra.arnoldi` satisfies the Arnoldi relation
$A V_k = V_{k+1} H̄_k$,
column by column: $A v_j = ∑_i h_{ij} v_i$ for every `j < k`. $H̄_k$ is upper Hessenberg, with a
positive
subdiagonal before a breakdown. The relation still holds after a breakdown. -/
-- Proof: from `Theory.LinearAlgebra.Krylov.arnoldiT_relation`: the Gram–Schmidt step gives `‖w‖
-- vⱼ₊₁ = A vⱼ - ∑ᵢ≤ⱼ hᵢⱼ vᵢ`; `A 0 = 0`.
theorem arnoldi_relation (A : X →ₗ[ℝ] X) (b : X) (k : ℕ) (a : Arnoldi ℝ X k)
    (ha : arnoldi A b k = a) :
    (∀ j : Fin k, A (a.vec j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • a.vec i) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → Tensor.matrixEquiv (K := ℝ) a.h i j = 0) ∧
      ∀ j : Fin k, (j : ℕ) < a.steps → 0 < Tensor.matrixEquiv (K := ℝ) a.h j.succ j :=
  Spec.LinearAlgebra.arnoldi_relation A b k a ha

/-- A breakdown of `SciLean.LinearAlgebra.arnoldi` (`steps < k`, for `b ≠ 0`) on a finite
dimensional `X` finds an invariant subspace: the subdiagonal entry is zero, the Krylov space `krylov
A b (steps + 1)` is mapped into itself, and the characteristic polynomial of the leading block of
$H̄_k$ of size `steps + 1` divides that of `A`. So the Ritz values there are eigenvalues of `A`,
with
multiplicity. -/
-- Proof: the entry by `Theory.LinearAlgebra.Krylov.arnoldiT_h_breakdown`, invariance from the
-- relation and the span (`arnoldiT_invariant`); the block is the matrix of `A` restricted to
-- `K_{steps+1}` in the orthonormal basis `v₀, …, v_steps`, and in a basis that extends it the
-- matrix of `A` is block upper triangular, so `Matrix.charpoly_fromBlocks_zero₂₁` and
-- `LinearMap.charpoly_toMatrix` give the divisibility (`charpoly_dvd_of_invariant`, on `WithLp 2 X`
-- for the conjugated operator, whose polynomial is that of `A` by `LinearEquiv.charpoly_conj`).
theorem arnoldi_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ X k) (ha : arnoldi A b k = a) (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣ A.charpoly :=
  Spec.LinearAlgebra.arnoldi_breakdown A b hb k a ha hs

/-- For a symmetric operator, `SciLean.LinearAlgebra.lanczos` agrees with
`SciLean.LinearAlgebra.arnoldi`: the same `steps` and basis, `alpha` is the diagonal and `beta` the
subdiagonal of $H̄_k$, and its square part is symmetric and tridiagonal. Also,
`SciLean.LinearAlgebra.lanczosCoeffs` gives the same coefficients as
`SciLean.LinearAlgebra.lanczos`. -/
-- Proof: `lanczosT_eq_arnoldiT`: along the Arnoldi invariant, `hᵢⱼ = ⟪vᵢ, A vⱼ⟫ = ⟪A vᵢ, vⱼ⟫ = 0`
-- for `i + 1 < j`, since `A vᵢ ∈ span {v₀, …, vᵢ₊₁}`, and `hⱼ₋₁ⱼ = hⱼⱼ₋₁ = βⱼ₋₁`, so the
-- Gram–Schmidt pass is the three-term recurrence; `lanczos` and `lanczosCoeffs` at `ℝ` transfer to
-- `lanczosT` and `lanczosCoeffsT` on `WithLp 2 X`, and the storage-free recurrence gives the same
-- coefficients.
theorem lanczos_eq_arnoldi (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (b : X) (k : ℕ) (l : Lanczos ℝ X k) (hl : lanczos A b k = l) (a : Arnoldi ℝ X k)
    (ha : arnoldi A b k = a) :
    l.steps = a.steps ∧ l.basis = a.basis ∧
      (∀ j : Fin k, Tensor.linearEquivFun (K := ℝ) l.alpha j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc j) ∧
      (∀ j : Fin k, Tensor.linearEquivFun (K := ℝ) l.beta j =
        Tensor.matrixEquiv (K := ℝ) a.h j.succ j) ∧
      (∀ i j : Fin k, Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc i) ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < j → Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j = 0) ∧
      lanczosCoeffs A b k = l.toLanczosCoeffs :=
  Spec.LinearAlgebra.lanczos_eq_arnoldi A hA b k l hl a ha

end Krylov

/-! ### Ritz values

These statements read only the numbers in a result, so they hold at any `X`. -/

section Ritz

variable {X : Type}

/-- `SciLean.LinearAlgebra.Arnoldi.ritzValues` returns the output of
`SciLean.LinearAlgebra.Schur.eigenvalues` for the Ritz block in its first `ritzSize` entries, and
`0` after them. No condition on `cfg` is needed. -/
theorem Arnoldi.ritzValues_spec {k : ℕ} (a : Arnoldi ℝ X k) (cfg : Config ℝ) :
    (∀ i : Fin a.ritzSize,
      Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i) =
        Tensor.linearEquivFun (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.1 i ∧
      Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i) =
        Tensor.linearEquivFun (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.2 i) ∧
    ∀ i : Fin k, a.ritzSize ≤ i →
      Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).1 i = 0 ∧
        Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).2 i = 0 :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_spec a cfg

/-- With `cfg.tol ≤ 0` and a converged Schur iteration of the block, the Ritz values of
`SciLean.LinearAlgebra.Arnoldi.ritzValues` are the eigenvalues of
`SciLean.LinearAlgebra.Arnoldi.ritzBlock`, with multiplicity. -/
theorem Arnoldi.ritzValues_charpoly {k : ℕ} (a : Arnoldi ℝ X k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) a.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin a.ritzSize, (Polynomial.X - Polynomial.C
        (⟨Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩
          : ℂ)) :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_charpoly a cfg htol hc

/-- `SciLean.LinearAlgebra.LanczosCoeffs.ritzValues` returns the real parts of
`SciLean.LinearAlgebra.Schur.eigenvalues` for the Ritz block, reordered to be ascending, in its
first `ritzSize` entries, and `0` after them. No condition on `cfg` is needed. -/
-- Proof: unfold `LanczosCoeffs.ritzValues`; the sort is `SVD.perm` of the negated values, that is
-- `sortPerm` (`perm_real`), whose sorted values are monotone (`sortPerm_antitone`); the entries
-- from `m` on are `0`.
theorem LanczosCoeffs.ritzValues_spec {k : ℕ} (c : LanczosCoeffs ℝ k) (cfg : Config ℝ) :
    (∃ σ : Equiv.Perm (Fin c.ritzSize), ∀ i : Fin c.ritzSize,
      Tensor.linearEquivFun (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i) =
        Tensor.linearEquivFun (K := ℝ) (schur c.ritzBlock cfg).eigenvalues.1 (σ i)) ∧
    Monotone (fun i : Fin c.ritzSize =>
      Tensor.linearEquivFun (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) ∧
    ∀ i : Fin k, c.ritzSize ≤ i → Tensor.linearEquivFun (K := ℝ) (c.ritzValues cfg) i = 0 :=
  Spec.LinearAlgebra.LanczosCoeffs.ritzValues_spec c cfg

/-- With `cfg.tol ≤ 0` and a converged Schur iteration of the block, the Ritz values of
`SciLean.LinearAlgebra.LanczosCoeffs.ritzValues` are the real eigenvalues of
`SciLean.LinearAlgebra.LanczosCoeffs.ritzBlock`, with multiplicity. -/
-- Proof: `schur_eigenvalues` for the block; the block is symmetric (`isSymm_lanczos_ritzBlock`), so
-- its Schur factor `T = Qᵀ B Q` (`schur_spec_exact`) is symmetric and quasi-triangular, and every
-- `blockEigs` reading is real (`blockEigs_im_of_isSymm`: a `2 × 2` block has `b = c`, so `δ = p² +
-- c² ≥ 0`); the sort permutation of `LanczosCoeffs.ritzValues_spec` does not change the product,
-- `Equiv.prod_comp`.
theorem LanczosCoeffs.ritzValues_charpoly {k : ℕ} (c : LanczosCoeffs ℝ k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur c.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) c.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin c.ritzSize, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
        (Tensor.linearEquivFun (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)))) :=
  Spec.LinearAlgebra.LanczosCoeffs.ritzValues_charpoly c cfg htol hc

end Ritz

section KrylovRitz

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- Ritz values are exact at a breakdown of `SciLean.LinearAlgebra.arnoldi`: on a finite dimensional
`X`, if `steps < k`, `b ≠ 0`, `cfg.tol ≤ 0` and the Schur iteration of the block converged, each of
the first `steps + 1` values of `SciLean.LinearAlgebra.Arnoldi.ritzValues` is an eigenvalue of `A`.
-/
-- Proof: `Arnoldi.ritzValues_charpoly` makes the Ritz value a root of the mapped characteristic
-- polynomial of the block, which at a breakdown (`steps < k`, so `min (steps + 1) k = steps + 1`)
-- is that of the leading block of `H̄ₖ` (`charpoly_arnoldi_ritzBlock`, `Matrix.charpoly_reindex`);
-- by `arnoldi_breakdown` it divides that of `A`, and the mapped polynomials keep the divisibility.
theorem Arnoldi.ritzValues_exact_of_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) (b : X)
    (hb : b ≠ 0) (k : ℕ) (a : Arnoldi ℝ X k) (ha : arnoldi A b k = a) (hs : a.steps < k)
    (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged)
    (i : Fin a.ritzSize) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot
        ⟨Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.linearEquivFun (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩ :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_exact_of_breakdown A b hb k a ha hs cfg htol hc i

/-- Ritz values are exact at a breakdown of `SciLean.LinearAlgebra.lanczos`: for a symmetric
operator on a finite dimensional `X`, if `steps < k`, `b ≠ 0`, `cfg.tol ≤ 0` and the Schur iteration
of the block converged, each of the first `steps + 1` values of
`SciLean.LinearAlgebra.Lanczos.ritzValues` is an eigenvalue of `A`. -/
-- Proof: `LanczosCoeffs.ritzValues_charpoly` makes the Ritz value a root of the mapped
-- characteristic polynomial of the block; `lanczos_eq_arnoldi` (`α` and `β` are the diagonal and
-- subdiagonal of the symmetric tridiagonal `H̄ₖ`) with the Hessenberg zeros of `arnoldi_relation`
-- identify the block, at a breakdown, with the leading block of `H̄ₖ`
-- (`charpoly_lanczos_ritzBlock`), whose polynomial divides that of `A` by `arnoldi_breakdown`; a
-- root over `ℂ` of a mapped real polynomial at a real point is a real root,
-- `Polynomial.isRoot_map_iff`.
theorem Lanczos.ritzValues_exact_of_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (b : X) (hb : b ≠ 0) (k : ℕ)
    (l : Lanczos ℝ X k) (hl : lanczos A b k = l)
    (hs : l.steps < k) (cfg : Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (schur l.toLanczosCoeffs.ritzBlock cfg).status = .converged)
    (i : Fin l.toLanczosCoeffs.ritzSize) :
    A.charpoly.IsRoot
      (Tensor.linearEquivFun (K := ℝ) (l.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) :=
  Spec.LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown A hA b hb k l hl hs cfg htol hc i

end KrylovRitz

end SciLean.LinearAlgebra
