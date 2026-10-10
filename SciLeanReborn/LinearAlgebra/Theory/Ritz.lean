module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Theory: the characteristic polynomial on an invariant span

Mathlib only: no NumLean, no `Impl`. Mathlib has no lemma that the characteristic polynomial of
the restriction of a linear map to an invariant subspace divides that of the map. The statement
used for the Ritz values at a breakdown (Phase 6) is in coordinates: if linearly independent
vectors `v₀, …, v_{m-1}` satisfy `A vⱼ = Σᵢ Hᵢⱼ vᵢ`, then `H.charpoly ∣ A.charpoly`.

* `charpoly_dvd_of_invariant`: the lemma, for a finite-dimensional real vector space. The proof
  extends `v` to a basis `b` (`Module.Basis.sumExtend`, indexed by `Fin m ⊕ _`), shows that the matrix of
  `A` in `b` is `fromBlocks H B 0 D`, and uses `Matrix.charpoly_fromBlocks_zero₂₁` with
  `LinearMap.charpoly_toMatrix`.
* `charpoly_dvd_of_invariant_conj`: the transport along a linear equivalence `e`: the data live in
  the target of `e` and the map is `e.conj A` (the use case: `e` the coordinates
  `ℝ^[I] ≃ₗ (Fin n → ℝ)`).
* `charpoly_map_dvd`, `isRoot_of_charpoly_dvd`, `rootMultiplicity_le_of_charpoly_dvd`: over `ℂ`,
  every root of `H.charpoly` is a root of `A.charpoly`, with multiplicity.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.Krylov

open Matrix

/-- **The characteristic polynomial of `H` divides that of `A`**: if the linearly independent
vectors `v₀, …, v_{m-1}` of a finite-dimensional real vector space satisfy
`A vⱼ = Σᵢ Hᵢⱼ vᵢ` (the span of the `vᵢ` is invariant and `H` is the matrix of `A` on it in the
basis `v`), then `H.charpoly ∣ A.charpoly`.
Proof: routine (extend `v` to the basis `Module.Basis.sumExtend`; the matrix of `A` in it has the
blocks `H`, any, `0`, any, so `charpoly_fromBlocks_zero₂₁` gives the product, and
`LinearMap.charpoly_toMatrix` identifies it with `A.charpoly`). -/
theorem charpoly_dvd_of_invariant {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    (A : M →ₗ[ℝ] M) {m : ℕ} (v : Fin m → M) (hv : LinearIndependent ℝ v)
    (H : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, A (v j) = ∑ i, H i j • v i) :
    H.charpoly ∣ A.charpoly := by
  classical
  let b := Module.Basis.sumExtend hv
  have hfin : Finite (Fin m ⊕ Module.Basis.sumExtendIndex hv) := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hv) :=
    Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hv → Fin m ⊕ _) Sum.inr_injective
  let _ : Fintype (Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
  have hb : ∀ i, b (Sum.inl i) = v i := fun i => by
    simp only [b, Module.Basis.sumExtend, Equiv.Set.sumDiffSubset, Module.Basis.reindex_apply,
      Module.Basis.coe_extend]
    rfl
  have hrepr : ∀ x : Fin m, b.repr (v x) = Finsupp.single (Sum.inl x) 1 := fun x => by
    rw [← hb x, Module.Basis.repr_self]
  set T := LinearMap.toMatrix b b A with hT
  have h11 : T.toBlocks₁₁ = H := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hT, LinearMap.toMatrix_apply, hb, hA,
      map_sum, map_smul, hrepr]
    simp [Finsupp.single_apply]
  have h21 : T.toBlocks₂₁ = 0 := by
    ext t j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, hT, LinearMap.toMatrix_apply, hb, hA,
      map_sum, map_smul, hrepr]
    simp
  have hT' : T = Matrix.fromBlocks H T.toBlocks₁₂ 0 T.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks T]
    rw [h11, h21]
  have hc : A.charpoly = H.charpoly * T.toBlocks₂₂.charpoly :=
    calc A.charpoly = T.charpoly := (LinearMap.charpoly_toMatrix A b).symm
      _ = (Matrix.fromBlocks H T.toBlocks₁₂ 0 T.toBlocks₂₂).charpoly := by rw [← hT']
      _ = H.charpoly * T.toBlocks₂₂.charpoly := Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  exact ⟨_, hc⟩

/-- Transport along a linear equivalence `e : M ≃ₗ[ℝ] N`: if the vectors `v` of `N` satisfy the
invariance relation for `e.conj A` (the map `A` read in the coordinates of `N`), then
`H.charpoly ∣ A.charpoly`. The use case is `N = Fin n → ℝ` for `ℝ^[I]` (`Tensor.finvecEquiv`),
which has the `Module.Finite` instance that `ℝ^[I]` lacks.
Proof: routine (`LinearEquiv.charpoly_conj`, then `charpoly_dvd_of_invariant` for `e.conj A`). -/
theorem charpoly_dvd_of_invariant_conj {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] [AddCommGroup N] [Module ℝ N] [Module.Finite ℝ N] (e : M ≃ₗ[ℝ] N)
    (A : M →ₗ[ℝ] M) {m : ℕ} (v : Fin m → N) (hv : LinearIndependent ℝ v)
    (H : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, e.conj A (v j) = ∑ i, H i j • v i) :
    H.charpoly ∣ A.charpoly := by
  rw [← e.charpoly_conj A]
  exact charpoly_dvd_of_invariant (e.conj A) v hv H hA

/-- Over `ℂ`: `H.charpoly` (mapped along `ℝ → ℂ`) divides `A.charpoly` (mapped).
Proof: routine (`Polynomial.map_dvd`, `charpoly_dvd_of_invariant`). -/
theorem charpoly_map_dvd {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    (A : M →ₗ[ℝ] M) {m : ℕ} (v : Fin m → M) (hv : LinearIndependent ℝ v)
    (H : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, A (v j) = ∑ i, H i j • v i) :
    H.charpoly.map (algebraMap ℝ ℂ) ∣ A.charpoly.map (algebraMap ℝ ℂ) :=
  Polynomial.map_dvd _ (charpoly_dvd_of_invariant A v hv H hA)

/-- Every complex root of `H.charpoly` is a root of `A.charpoly`: the eigenvalues of the matrix of
`A` on an invariant span are eigenvalues of `A`.
Proof: routine (`charpoly_map_dvd`, `Polynomial.eval_dvd`). -/
theorem isRoot_of_charpoly_dvd {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    (A : M →ₗ[ℝ] M) {m : ℕ} (v : Fin m → M) (hv : LinearIndependent ℝ v)
    (H : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, A (v j) = ∑ i, H i j • v i) {z : ℂ}
    (hz : (H.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
  have h := Polynomial.eval_dvd (x := z) (charpoly_map_dvd A v hv H hA)
  rw [Polynomial.IsRoot.def] at hz ⊢
  rw [hz] at h
  exact zero_dvd_iff.mp h

/-- The multiplicity of a complex root in `H.charpoly` is at most that in `A.charpoly`: the
eigenvalues of the matrix of `A` on an invariant span are eigenvalues of `A` with multiplicity.
Proof: routine (`charpoly_map_dvd`, `Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd`;
`A.charpoly` is monic, so nonzero, also after the map). -/
theorem rootMultiplicity_le_of_charpoly_dvd {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] (A : M →ₗ[ℝ] M) {m : ℕ} (v : Fin m → M) (hv : LinearIndependent ℝ v)
    (H : Matrix (Fin m) (Fin m) ℝ) (hA : ∀ j, A (v j) = ∑ i, H i j • v i) (z : ℂ) :
    (H.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity z ≤
      (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity z :=
  Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
    ((LinearMap.charpoly_monic A).map _).ne_zero (charpoly_map_dvd A v hv H hA) z

end SciLeanReborn.Theory.LinearAlgebra.Krylov
