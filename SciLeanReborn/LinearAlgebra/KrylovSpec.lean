module

public import SciLeanReborn.LinearAlgebra.Krylov
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Lanczos
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Ritz
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Lanczos
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Ritz
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Krylov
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
# Linear algebra: Krylov, specification

All statements are at `R := ℝ`, `K := ℝ`, on a state type in the level `Krylov` of
`SciLeanReborn/Basic.lean`, the sections `Krylov` and `KrylovRitz`: `{X} [NormedAddCommGroup X]
[NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` (generalization plan,
settled 1); the section `Ritz` reads only the result, at any `X`: orthonormality is stated with `inner ℝ` of
`X`, the symmetry of `A` as `∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫`, and the characteristic polynomial is
`LinearMap.charpoly A` on a finite dimensional `X`. The norm of `X` is only its topology (the max
norm at a product). `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` are instances
(`SciLeanRebornTests/LinearAlgebraGeneral.lean`, which also derives the former `ℝ^[I]` statements:
`Orthonormal`, `A.IsSymmetric` and the charpoly in the coordinates of `Tensor.finvecEquiv`).
Matrices go through `Tensor.matrixEquiv (K := ℝ)`, which reads a `ℝ^[m, n]` as a
`Matrix (Fin m) (Fin n) ℝ`, and through Mathlib's predicates.

Each statement delegates to `LinearAlgebra/Internal/Spec` or `LinearAlgebra/Internal/Theory`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

/-! ### Krylov subspaces: Arnoldi and Lanczos

Exact arithmetic at `ℝ` only: the loss of orthogonality at `Float` is measured in tests, never
stated. The statements are at `K := ℝ` on a generic `X` (see the module docstring). `krylov A b j`
(`Internal/Theory/Krylov.lean`) is `span {b, A b, …, Aʲ⁻¹ b}`. The indexing at a breakdown is that
of `Arnoldi`: `v₀, …, v_steps` exist in both cases, and `steps < k` means that step `steps` broke
down, `h[steps + 1, steps] = 0`. Mathlib's `Orthonormal` needs an `InnerProductSpace`, which `X`
is not, so orthonormality is stated entry by entry. -/

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- The Arnoldi vectors `v₀, …, v_steps` are orthonormal for the inner product of `X` (for
`b ≠ 0`), `steps ≤ k`, and the vectors after `steps` are zero.
Proof: routine (`Spec.LinearAlgebra.arnoldi_orthonormal`: `arnoldi` at `ℝ` is the Theory mirror
`arnoldiT`, and `Theory.LinearAlgebra.Krylov.arnoldiT_orthonormal` by the loop invariant
`ArnoldiInv`, on `WithLp 2 X`: `w` is orthogonal to `v₀, …, vⱼ` after the modified Gram–Schmidt
pass, which for orthonormal `vᵢ` subtracts the projections `⟪vᵢ, A vⱼ⟫ vᵢ` (`mgsT_eq`);
`vⱼ₊₁ = w / ‖w‖₂` with `‖w‖₂ > 0`). -/
theorem arnoldi_orthonormal (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ X k) (ha : arnoldi A b k = a) :
    a.steps ≤ k ∧
      (∀ i j : Fin (k + 1), (i : ℕ) ≤ a.steps → (j : ℕ) ≤ a.steps →
        inner ℝ (a.vec i) (a.vec j) = if i = j then 1 else 0) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → a.vec j = 0 :=
  Spec.LinearAlgebra.arnoldi_orthonormal A b hb k a ha

/-- The Arnoldi vectors span the Krylov spaces: `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for
`j ≤ steps`.
Proof: routine (`Spec.LinearAlgebra.arnoldi_span`, from `Theory.LinearAlgebra.Krylov.arnoldiT_span`:
induction on `j`, `vⱼ₊₁ ∈ span {A vⱼ, v₀, …, vⱼ}` and, as `hⱼ₊₁ⱼ ≠ 0`,
`A vⱼ ∈ span {v₀, …, vⱼ₊₁}`; `A Kⱼ₊₁ ⊆ Kⱼ₊₂`). -/
theorem arnoldi_span (A : X →ₗ[ℝ] X) (b : X) (k : ℕ) (a : Arnoldi ℝ X k)
    (ha : arnoldi A b k = a) (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (a.vec '' Set.Iic j) = krylov A b ((j : ℕ) + 1) :=
  Spec.LinearAlgebra.arnoldi_span A b k a ha j hj

/-- The Arnoldi relation `A Vₖ = Vₖ₊₁ H̄ₖ`, column by column: `A vⱼ = ∑ᵢ hᵢⱼ vᵢ` for every
`j < k`, with `H̄ₖ` upper Hessenberg (`hᵢⱼ = 0` for `i > j + 1`) and a positive subdiagonal
before the breakdown. After a breakdown the relation still holds: at `j = steps` because
`h[steps + 1, steps] = 0`, and for `j > steps` because `vⱼ = 0` and column `j` is zero.
Proof: routine (`Spec.LinearAlgebra.arnoldi_relation`, from
`Theory.LinearAlgebra.Krylov.arnoldiT_relation`: the Gram–Schmidt step gives
`‖w‖ vⱼ₊₁ = A vⱼ - ∑ᵢ≤ⱼ hᵢⱼ vᵢ`; `A 0 = 0`). -/
theorem arnoldi_relation (A : X →ₗ[ℝ] X) (b : X) (k : ℕ) (a : Arnoldi ℝ X k)
    (ha : arnoldi A b k = a) :
    (∀ j : Fin k, A (a.vec j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • a.vec i) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → Tensor.matrixEquiv (K := ℝ) a.h i j = 0) ∧
      ∀ j : Fin k, (j : ℕ) < a.steps → 0 < Tensor.matrixEquiv (K := ℝ) a.h j.succ j :=
  Spec.LinearAlgebra.arnoldi_relation A b k a ha

/-- A breakdown (`steps < k`, for `b ≠ 0`) on a finite dimensional `X` means an invariant
subspace, and the Ritz values of the invariant block are exact: `h[steps + 1, steps] = 0`, the
Krylov space `K_{steps+1}(A, b)` is `A`-invariant, and the characteristic polynomial of the leading
`(steps + 1) × (steps + 1)` block of `H̄ₖ` divides `LinearMap.charpoly A`, so its eigenvalues (the
Ritz values of `Arnoldi.ritzValues`) are eigenvalues of `A` with multiplicity.
Proof: routine (`Spec.LinearAlgebra.arnoldi_breakdown`: the entry by
`Theory.LinearAlgebra.Krylov.arnoldiT_h_breakdown`, invariance from the relation and the span
(`arnoldiT_invariant`); the block is the matrix of `A` restricted to `K_{steps+1}` in the
orthonormal basis `v₀, …, v_steps`, and in a basis that extends it the matrix of `A` is block upper
triangular, so `Matrix.charpoly_fromBlocks_zero₂₁` and `LinearMap.charpoly_toMatrix` give the
divisibility (`charpoly_dvd_of_invariant`, on `WithLp 2 X` for the conjugated operator, whose
polynomial is that of `A` by `LinearEquiv.charpoly_conj`)). -/
theorem arnoldi_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ X k) (ha : arnoldi A b k = a) (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣ A.charpoly :=
  Spec.LinearAlgebra.arnoldi_breakdown A b hb k a ha hs

/-- For a symmetric `A` (`⟪A u, v⟫ = ⟪u, A v⟫`), Lanczos is Arnoldi: the same `steps` and basis,
`α` is the diagonal and `β` the subdiagonal of `H̄ₖ`, and the square block `Hₖ` of `H̄ₖ` is
symmetric and tridiagonal.
The storage-free `lanczosCoeffs` gives the same `α`, `β` and `steps` as `lanczos`.
Proof: routine (`Internal/Theory/Lanczos.lean`, `lanczosT_eq_arnoldiT`: along the Arnoldi invariant,
`hᵢⱼ = ⟪vᵢ, A vⱼ⟫ = ⟪A vᵢ, vⱼ⟫ = 0` for `i + 1 < j`, since `A vᵢ ∈ span {v₀, …, vᵢ₊₁}`, and
`hⱼ₋₁ⱼ = hⱼⱼ₋₁ = βⱼ₋₁`, so the Gram–Schmidt pass is the three-term recurrence; `Internal/Spec/Lanczos.lean`
transfers `lanczos` and `lanczosCoeffs` at `ℝ` to `lanczosT` and `lanczosCoeffsT` on `WithLp 2 X`, and the
storage-free recurrence gives the same coefficients). -/
theorem lanczos_eq_arnoldi (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (b : X) (k : ℕ) (l : Lanczos ℝ X k) (hl : lanczos A b k = l) (a : Arnoldi ℝ X k)
    (ha : arnoldi A b k = a) :
    l.steps = a.steps ∧ l.basis = a.basis ∧
      (∀ j : Fin k, Tensor.finvecEquiv (K := ℝ) l.alpha j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc j) ∧
      (∀ j : Fin k, Tensor.finvecEquiv (K := ℝ) l.beta j =
        Tensor.matrixEquiv (K := ℝ) a.h j.succ j) ∧
      (∀ i j : Fin k, Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc i) ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < j → Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j = 0) ∧
      lanczosCoeffs A b k = l.toLanczosCoeffs :=
  Spec.LinearAlgebra.lanczos_eq_arnoldi A hA b k l hl a ha

end Krylov

/-! ### Ritz values

The statements about the Ritz values of a given result read only its `h` (or `α`, `β`) and
`steps`, at any `X`. -/

section Ritz

variable {X : Type}

/-- The Ritz values of `a` are those of its Ritz block: the entries `i < m` of
`a.ritzValues cfg` are the real and imaginary parts of `(schur a.ritzBlock cfg).eigenvalues`
(the entries of `Fin m` sent into `Fin k` by `Fin.castLE`), and the entries from `m` on are `0`.
Proof: routine (`Internal/Spec/Ritz.lean`: unfold `Arnoldi.ritzValues`; the entries `i < m` are read
through the padding, the others are `0`; no hypothesis on `cfg`). -/
theorem Arnoldi.ritzValues_spec {k : ℕ} (a : Arnoldi ℝ X k) (cfg : Config ℝ) :
    (∀ i : Fin a.ritzSize,
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.1 i ∧
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.2 i) ∧
    ∀ i : Fin k, a.ritzSize ≤ i →
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 i = 0 ∧
        Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 i = 0 :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_spec a cfg

/-- The Ritz values of `a` are the eigenvalues of its Ritz block, with multiplicity: with
`cfg.tol ≤ 0` and a converged Schur iteration of the block, the characteristic polynomial of the
block, mapped to `ℂ`, is `∏ᵢ (X - (re i + im i * I))` over the first `m` Ritz values.
Proof: routine (`Internal/Spec/Ritz.lean`: `schur_eigenvalues` for the block, and the first clause of
`Arnoldi.ritzValues_spec` rewrites the eigenvalues as the Ritz values). -/
theorem Arnoldi.ritzValues_charpoly {k : ℕ} (a : Arnoldi ℝ X k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) a.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin a.ritzSize, (Polynomial.X - Polynomial.C
        (⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩
          : ℂ)) :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_charpoly a cfg htol hc

/-- The Ritz values of the coefficients `c` are the sorted eigenvalues of its Ritz block: the
entries `i < m` of `c.ritzValues cfg` are a permutation of the real parts of
`(schur c.ritzBlock cfg).eigenvalues`, in ascending order, and the entries from `m` on are `0`.
Proof: routine (`Internal/Spec/Ritz.lean`: unfold `LanczosCoeffs.ritzValues`; the sort is `SVD.perm` of
the negated values, that is `sortPerm` (Phase 5's `perm_real`), whose sorted values are
monotone (`sortPerm_antitone`); the entries from `m` on are `0`; no hypothesis on `cfg`). -/
theorem LanczosCoeffs.ritzValues_spec {k : ℕ} (c : LanczosCoeffs ℝ k) (cfg : Config ℝ) :
    (∃ σ : Equiv.Perm (Fin c.ritzSize), ∀ i : Fin c.ritzSize,
      Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur c.ritzBlock cfg).eigenvalues.1 (σ i)) ∧
    Monotone (fun i : Fin c.ritzSize =>
      Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) ∧
    ∀ i : Fin k, c.ritzSize ≤ i → Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) i = 0 :=
  Spec.LinearAlgebra.LanczosCoeffs.ritzValues_spec c cfg

/-- The Ritz values of the coefficients `c` are the real eigenvalues of its Ritz block, with
multiplicity: with `cfg.tol ≤ 0` and a converged Schur iteration of the block (a symmetric
matrix, so the imaginary parts are zero), the characteristic polynomial of the block, mapped to
`ℂ`, is `∏ᵢ (X - ritzᵢ)` over the first `m` Ritz values.
Proof: routine (`Internal/Spec/Ritz.lean`: `schur_eigenvalues` for the block; the block is symmetric
(`isSymm_lanczos_ritzBlock`), so its Schur factor `T = Qᵀ B Q` (`schur_spec_exact`) is symmetric
and quasi-triangular, and every `blockEigs` reading is real (`blockEigs_im_of_isSymm`: a `2 × 2`
block has `b = c`, so `δ = p² + c² ≥ 0`); the sort permutation of `LanczosCoeffs.ritzValues_spec`
does not change the product, `Equiv.prod_comp`). -/
theorem LanczosCoeffs.ritzValues_charpoly {k : ℕ} (c : LanczosCoeffs ℝ k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur c.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) c.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin c.ritzSize, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
        (Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)))) :=
  Spec.LinearAlgebra.LanczosCoeffs.ritzValues_charpoly c cfg htol hc

end Ritz

section KrylovRitz

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- Ritz values exact at a breakdown, for Arnoldi: on a finite dimensional `X`, if the recurrence
breaks down (`steps < k`,
`b ≠ 0`), `cfg.tol ≤ 0` and the Schur iteration of the block converged, every Ritz value
`re + im * I` of `a` (the first `m = steps + 1` entries) is an eigenvalue of `A`, i.e. a root of
its characteristic polynomial mapped to `ℂ`.
Proof: routine (`Internal/Spec/Ritz.lean`: `Arnoldi.ritzValues_charpoly` makes the Ritz value a root of
the mapped characteristic polynomial of the block, which at a breakdown (`steps < k`, so
`min (steps + 1) k = steps + 1`) is that of the leading block of `H̄ₖ`
(`charpoly_arnoldi_ritzBlock`, `Matrix.charpoly_reindex`); by `arnoldi_breakdown` it divides that of
`A`, and the mapped polynomials keep the divisibility). -/
theorem Arnoldi.ritzValues_exact_of_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) (b : X)
    (hb : b ≠ 0) (k : ℕ) (a : Arnoldi ℝ X k) (ha : arnoldi A b k = a) (hs : a.steps < k)
    (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged)
    (i : Fin a.ritzSize) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot
        ⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩ :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_exact_of_breakdown A b hb k a ha hs cfg htol hc i

/-- Ritz values exact at a breakdown, for Lanczos: for a symmetric `A` on a finite dimensional `X`,
if the recurrence breaks down (`steps < k`, `b ≠ 0`), `cfg.tol ≤ 0` and the Schur iteration of the block converged, every
Ritz value of `l` (the first `m = steps + 1` entries) is an eigenvalue of `A`.
Proof: routine (`Internal/Spec/Ritz.lean`: `LanczosCoeffs.ritzValues_charpoly` makes the Ritz value a root
of the mapped characteristic polynomial of the block; `lanczos_eq_arnoldi` (`α` and `β` are the
diagonal and subdiagonal of the symmetric tridiagonal `H̄ₖ`) with the Hessenberg zeros of
`arnoldi_relation` identify the block, at a breakdown, with the leading block of `H̄ₖ`
(`charpoly_lanczos_ritzBlock`), whose polynomial divides that of `A` by `arnoldi_breakdown`; a
root over `ℂ` of a mapped real polynomial at a real point is a real root,
`Polynomial.isRoot_map_iff`). -/
theorem Lanczos.ritzValues_exact_of_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (b : X) (hb : b ≠ 0) (k : ℕ)
    (l : Lanczos ℝ X k) (hl : lanczos A b k = l)
    (hs : l.steps < k) (cfg : Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (schur l.toLanczosCoeffs.ritzBlock cfg).status = .converged)
    (i : Fin l.toLanczosCoeffs.ritzSize) :
    A.charpoly.IsRoot
      (Tensor.finvecEquiv (K := ℝ) (l.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) :=
  Spec.LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown A hA b hb k l hl hs cfg htol hc i

end KrylovRitz

end SciLeanReborn.LinearAlgebra
