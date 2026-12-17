/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Impl.Ritz
public import SciLean.LinearAlgebra.Internal.Spec.SVD
public import SciLean.LinearAlgebra.Internal.Spec.Schur
public import SciLean.LinearAlgebra.Internal.Spec.QR
public import SciLean.LinearAlgebra.Internal.Theory.Ritz
public import SciLean.LinearAlgebra.Internal.Spec.Arnoldi
public import SciLean.LinearAlgebra.Internal.Spec.Lanczos

/-!
# Spec: Ritz blocks and Ritz values at `ℝ`

The statements on the Ritz values of a given result read only its `h` (or `α`, `β`) and `steps`,
so they are at any `X`; the breakdown statements are on a finite dimensional `AdjointSpace` `X`
(as `Spec/Arnoldi.lean`), with `LinearMap.charpoly A`.

The Impl of `Impl/Ritz.lean` read through `matrixEquiv` and `linearEquivFun`:

* `matrixEquiv_arnoldi_ritzBlock`: entry `(i, j)` of `Arnoldi.ritzBlock a` is the entry
  `(castLE i, castLE j)` of `a.h`, for every `a`;
* `matrixEquiv_lanczos_ritzBlock`: entry `(i, j)` of `LanczosCoeffs.ritzBlock c` is `αᵢ` on the
  diagonal, `βᵢ` at `(i, i + 1)` and `(i + 1, i)` and `0` elsewhere (read through `linearEquivFun`),
  and the block is symmetric (`IsSymm`), for every `c`;
* `Ritz.pad_get`, `Ritz.sortAsc_get`: the padding and the sort read entry by entry. The sort is
  `SVD.perm m (-x)`, so that Phase 5's `perm_real` and `sortPerm_antitone` apply to the negated
  vector: `sortAsc_get_eq` (entry `i` is `x[sortPerm (-x) i]`) and `sortAsc_monotone`;
* `Spec.LinearAlgebra.Arnoldi.ritzValues_spec` and `Spec.LinearAlgebra.LanczosCoeffs.ritzValues_spec`
  are the base theorems (stated with `Impl.LinearAlgebra.…` for the base accessors, which are
  their one-line delegations): the first `m` Ritz values are the eigenvalues of the block as read
  by `Schur.eigenvalues` (unchanged for Arnoldi, sorted through a permutation for Lanczos), the
  rest are `0`. No `tol` hypothesis and no hypothesis on `a`, `c` or `cfg`;
* `Spec.LinearAlgebra.Arnoldi.ritzValues_charpoly` (from `schur_eigenvalues` of the block and the
  first clause of `ritzValues_spec`) and `Spec.LinearAlgebra.LanczosCoeffs.ritzValues_charpoly`: with
  `cfg.tol ≤ 0` and a converged Schur iteration the characteristic polynomial of the block, mapped
  to `ℂ`, is the product of `X - λ` over the first `m` Ritz values. For Lanczos the block is
  symmetric (`isSymm_lanczos_ritzBlock`), so `T = Qᵀ B Q` is symmetric (`schur_spec_exact`,
  `isSymm_of_orthogonal_conj`) and every `blockEigs` reading is real
  (`blockEigs_im_of_isSymm`); the product over the real parts is reindexed by the sort permutation
  (`Equiv.prod_comp`);
* `Spec.LinearAlgebra.Arnoldi.ritzValues_exact_of_breakdown` and
  `Spec.LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown`: at a breakdown (`steps < k`) the Ritz
  block is the submatrix of `arnoldi_breakdown` up to the size cast `min (steps + 1) k = steps + 1`
  (`charpoly_arnoldi_ritzBlock`, by `Matrix.charpoly_reindex`; for Lanczos
  `charpoly_lanczos_ritzBlock`, the entries of the tridiagonal block being those of the
  symmetric tridiagonal `H̄` by `lanczos_eq_arnoldi` and the Hessenberg zeros of
  `arnoldi_relation`). Its characteristic polynomial divides that of `A`, so every Ritz value is
  a root of the characteristic polynomial of `A` over `ℂ` (a real root for Lanczos,
  `Polynomial.isRoot_map_iff`).
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.Ritz

open NumLean SciLean.Impl.LinearAlgebra
open SciLean.Spec.LinearAlgebra.QR (vec)

variable {k : ℕ}

/-! ### Reading the helpers -/

/-- `linearEquivFun` of a vector reads its entries.
Proof: routine (unfold). -/
theorem linearEquivFun_get {n : ℕ} (x : ℝ^[n]) (j : Fin n) :
    Tensor.linearEquivFun (K := ℝ) x j = x.get j := by
  simp [Tensor.Lemmas.linearEquivFun_apply, Tensor.Lemmas.getElem_eq_get]

/-- `matrixEquiv` of a tensor built by `ofFn` on `Fin m × Fin m` reads the function.
Proof: routine (`Tensor.Lemmas.getElem_ofFn`). -/
theorem matrixEquiv_ofFn {m : ℕ} (f : Fin m × Fin m → ℝ) (i j : Fin m) :
    Tensor.matrixEquiv (K := ℝ) (Tensor.ofFn f) i j = f (i, j) :=
  Tensor.Lemmas.getElem_ofFn f (i, j)

/-- The padding reads the vector below `m` and `0` from `m` on.
Proof: routine (`Tensor.Lemmas.getElem_ofFn`). -/
theorem pad_get {m : ℕ} (x : ℝ^[m]) (j : Fin k) :
    (Ritz.pad k m x).get j = if h : (j : ℕ) < m then x.get ⟨j, h⟩ else 0 := by
  have := Tensor.Lemmas.getElem_ofFn (X := ℝ) (I := Fin k) (fun i : Fin k =>
    if h : i.1 < m then x.get ⟨i.1, h⟩ else 0) j
  simpa [Ritz.pad, Tensor.Lemmas.getElem_eq_get] using this

/-- The sort reads `x` through the permutation `SVD.perm m (-x)`.
Proof: routine (`Tensor.Lemmas.getElem_ofFn`). -/
theorem sortAsc_get {m : ℕ} (x : ℝ^[m]) (i : Fin m) :
    (Ritz.sortAsc m x).get i = x.get (SVD.perm m (-x) i) := by
  have := Tensor.Lemmas.getElem_ofFn (X := ℝ) (I := Fin m) (fun i : Fin m =>
    x.get (SVD.perm m (-x) i)) i
  simpa [Ritz.sortAsc, Tensor.Lemmas.getElem_eq_get] using this

/-- The negated vector, read as a function.
Proof: routine (`Tensor.Lemmas.getElem_neg`). -/
theorem vec_neg {m : ℕ} (x : ℝ^[m]) : vec (-x) = fun i => -(x.get i) := by
  funext i
  show (-x).get i = _
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_neg, Tensor.Lemmas.getElem_eq_get]

/-! ### The Ritz blocks -/

section Block

variable {X : Type}

/-- **The Arnoldi Ritz block is the leading block of `h`**: entry `(i, j)` of
`Arnoldi.ritzBlock a` is entry `(castLE i, castLE j)` of `a.h`, for every `a`.
Proof: routine (`matrixEquiv_ofFn`; the entries of `hessBlock` are `h.get (i, j)`). -/
theorem matrixEquiv_arnoldi_ritzBlock (a : SciLean.LinearAlgebra.Arnoldi ℝ X k)
    (i j : Fin (Ritz.size a.steps k)) :
    Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzBlock a) i j =
      Tensor.matrixEquiv (K := ℝ) a.h
        (Fin.castLE (Nat.le_succ_of_le (Ritz.size_le a.steps k)) i)
        (Fin.castLE (Ritz.size_le a.steps k) j) := by
  unfold Impl.LinearAlgebra.Arnoldi.ritzBlock Impl.LinearAlgebra.Ritz.hessBlock
  rw [matrixEquiv_ofFn]
  rfl

/-- **The Lanczos Ritz block is the symmetric tridiagonal matrix of `α` and `β`**: entry
`(i, j)` of `LanczosCoeffs.ritzBlock c` is `αᵢ` for `i = j`, `βᵢ` for `i + 1 = j`, `βⱼ` for
`j + 1 = i` and `0` otherwise (read through `linearEquivFun`), for every `c`.
Proof: routine (`matrixEquiv_ofFn`, `linearEquivFun_get`). -/
theorem matrixEquiv_lanczos_ritzBlock (c : SciLean.LinearAlgebra.LanczosCoeffs ℝ k)
    (i j : Fin (Ritz.size c.steps k)) :
    Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) i j =
      if (i : ℕ) = j then
        Tensor.linearEquivFun (K := ℝ) c.alpha (Fin.castLE (Ritz.size_le c.steps k) i)
      else if (i : ℕ) + 1 = j then
        Tensor.linearEquivFun (K := ℝ) c.beta (Fin.castLE (Ritz.size_le c.steps k) i)
      else if (j : ℕ) + 1 = i then
        Tensor.linearEquivFun (K := ℝ) c.beta (Fin.castLE (Ritz.size_le c.steps k) j)
      else 0 := by
  unfold Impl.LinearAlgebra.LanczosCoeffs.ritzBlock Impl.LinearAlgebra.Ritz.tridiagBlock
  rw [matrixEquiv_ofFn]
  simp only [linearEquivFun_get]
  rfl

/-- The Lanczos Ritz block is symmetric, for every `c`.
Proof: routine (`matrixEquiv_lanczos_ritzBlock`; the three tridiagonal cases are exchanged by the
transposition, and `i + 1 = j` excludes `j + 1 = i`). -/
theorem isSymm_lanczos_ritzBlock (c : SciLean.LinearAlgebra.LanczosCoeffs ℝ k) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrixEquiv_lanczos_ritzBlock]
  by_cases h1 : (j : ℕ) = i
  · have : i = j := Fin.ext h1.symm
    subst this
    rfl
  · have h1' : (i : ℕ) ≠ j := fun h => h1 h.symm
    by_cases h2 : (j : ℕ) + 1 = i
    · have h3 : ¬ (i : ℕ) + 1 = j := by omega
      simp [h1, h1', h2, h3]
    · by_cases h4 : (i : ℕ) + 1 = j
      · simp [h1, h1', h2, h4]
      · simp [h1, h1', h2, h4]

end Block

/-! ### The sort -/

/-- Entry `i` of the sorted vector is `x[sortPerm (-x) i]`: `SVD.perm` at `ℝ` is `sortPerm` of
the negated vector.
Proof: routine (`sortAsc_get`, `perm_real`). -/
theorem sortAsc_get_eq {m : ℕ} (x : ℝ^[m]) (i : Fin m) :
    (Ritz.sortAsc m x).get i =
      x.get (SciLean.Theory.LinearAlgebra.SVD.sortPerm (vec (-x)) i) := by
  rw [sortAsc_get, SciLean.Spec.LinearAlgebra.SVD.perm_real]

/-- The sorted vector is nondecreasing.
Proof: routine (`sortPerm_antitone` of `-x`, `neg_le_neg_iff`). -/
theorem sortAsc_monotone {m : ℕ} (x : ℝ^[m]) : Monotone fun i : Fin m => (Ritz.sortAsc m x).get i := by
  intro i j hij
  show (Ritz.sortAsc m x).get i ≤ (Ritz.sortAsc m x).get j
  rw [sortAsc_get_eq, sortAsc_get_eq]
  have h := SciLean.Theory.LinearAlgebra.SVD.sortPerm_antitone (vec (-x)) hij
  simp only [Function.comp_apply, vec_neg] at h ⊢
  linarith

end SciLean.Spec.LinearAlgebra.Ritz

/-! ### The base theorems -/

namespace SciLean.Spec.LinearAlgebra.Arnoldi

open NumLean SciLean.Impl.LinearAlgebra

variable {X : Type}

/-- The base `Arnoldi.ritzValues_spec`: the Ritz values of `a` are those of its Ritz block, the
entries `i < m` of `a.ritzValues cfg` are the real and imaginary parts of
`(schur a.ritzBlock cfg).eigenvalues`, and the entries from `m` on are `0`. No hypothesis on `cfg`.
Proof: routine (unfold `Arnoldi.ritzValues`; `Ritz.pad_get`, `Ritz.linearEquivFun_get`). -/
theorem ritzValues_spec {k : ℕ} (a : SciLean.LinearAlgebra.Arnoldi ℝ X k)
    (cfg : SciLean.LinearAlgebra.Config ℝ) :
    (∀ i : Fin (Ritz.size a.steps k),
      Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1
          (Fin.castLE (Ritz.size_le a.steps k) i) =
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues
          (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg)).1 i ∧
      Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2
          (Fin.castLE (Ritz.size_le a.steps k) i) =
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues
          (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg)).2 i) ∧
    ∀ i : Fin k, Ritz.size a.steps k ≤ i →
      Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1 i = 0 ∧
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2 i = 0 := by
  simp only [Impl.LinearAlgebra.Arnoldi.ritzValues, Ritz.linearEquivFun_get, Ritz.pad_get]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · simp [i.2]
  · simp [i.2]
  · simp [Nat.not_lt.mpr hi]
  · simp [Nat.not_lt.mpr hi]

end SciLean.Spec.LinearAlgebra.Arnoldi

namespace SciLean.Spec.LinearAlgebra.LanczosCoeffs

open NumLean SciLean.Impl.LinearAlgebra

/-- The base `LanczosCoeffs.ritzValues_spec`: the entries `i < m` of `c.ritzValues cfg` are a
permutation of the real parts of `(schur c.ritzBlock cfg).eigenvalues`, in ascending order, and
the entries from `m` on are `0`. No hypothesis on `cfg`.
Proof: routine (unfold `LanczosCoeffs.ritzValues`; `Ritz.pad_get`, `Ritz.sortAsc_get_eq` with the
permutation `sortPerm (vec (-re))`, `Ritz.sortAsc_monotone`). -/
theorem ritzValues_spec {k : ℕ} (c : SciLean.LinearAlgebra.LanczosCoeffs ℝ k)
    (cfg : SciLean.LinearAlgebra.Config ℝ) :
    (∃ σ : Equiv.Perm (Fin (Ritz.size c.steps k)), ∀ i : Fin (Ritz.size c.steps k),
      Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
          (Fin.castLE (Ritz.size_le c.steps k) i) =
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues
          (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) cfg)).1
          (σ i)) ∧
    Monotone (fun i : Fin (Ritz.size c.steps k) =>
      Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
        (Fin.castLE (Ritz.size_le c.steps k) i)) ∧
    ∀ i : Fin k, Ritz.size c.steps k ≤ i →
      Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg) i = 0 := by
  simp only [Impl.LinearAlgebra.LanczosCoeffs.ritzValues, Ritz.linearEquivFun_get, Ritz.pad_get]
  refine ⟨⟨SciLean.Theory.LinearAlgebra.SVD.sortPerm (SciLean.Spec.LinearAlgebra.QR.vec
    (-(Impl.LinearAlgebra.Schur.eigenvalues
      (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) cfg)).1)),
    fun i => ?_⟩, ?_, ?_⟩
  · simp [i.2, Ritz.sortAsc_get_eq]
  · intro i j hij
    have h := Ritz.sortAsc_monotone (Impl.LinearAlgebra.Schur.eigenvalues
      (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) cfg)).1 hij
    simpa [Fin.val_castLE, i.2, j.2] using h
  · intro i hi
    simp [Nat.not_lt.mpr hi]

end SciLean.Spec.LinearAlgebra.LanczosCoeffs

/-! ### The characteristic polynomial of the block -/

namespace SciLean.Spec.LinearAlgebra.Arnoldi

open NumLean SciLean.Impl.LinearAlgebra

variable {X : Type}

/-- The base `Arnoldi.ritzValues_charpoly`: with `cfg.tol ≤ 0` and a converged Schur iteration of
the block, the characteristic polynomial of the Ritz block, mapped to `ℂ`, is
`∏ᵢ (X - (re i + im i * I))` over the first `m` Ritz values.
Proof: routine (`schur_eigenvalues` for the block, then the first clause of `ritzValues_spec`
rewrites the eigenvalues as the Ritz values). -/
theorem ritzValues_charpoly {k : ℕ} (a : SciLean.LinearAlgebra.Arnoldi ℝ X k)
    (cfg : SciLean.LinearAlgebra.Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg).status =
      .converged) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzBlock a)).charpoly.map
        (algebraMap ℝ ℂ) =
      ∏ i : Fin (Ritz.size a.steps k), (Polynomial.X - Polynomial.C
        (⟨Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1
            (Fin.castLE (Ritz.size_le a.steps k) i),
          Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2
            (Fin.castLE (Ritz.size_le a.steps k) i)⟩ : ℂ)) := by
  refine (SciLean.Spec.LinearAlgebra.schur_eigenvalues _ cfg _ rfl htol hc).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := (ritzValues_spec a cfg).1 i
  rw [h1, h2]
  rfl

end SciLean.Spec.LinearAlgebra.Arnoldi

namespace SciLean.Spec.LinearAlgebra.LanczosCoeffs

open NumLean SciLean.Impl.LinearAlgebra

/-- The base `LanczosCoeffs.ritzValues_charpoly`: with `cfg.tol ≤ 0` and a converged Schur
iteration of the (symmetric) block, the characteristic polynomial of the Ritz block, mapped to
`ℂ`, is `∏ᵢ (X - ritzᵢ)` over the first `m` (real) Ritz values.
Proof: routine (`schur_eigenvalues` for the block; the Schur factor `T = Qᵀ B Q` of the
symmetric block is symmetric, so every `blockEigs` reading is real, `blockEigs_im_of_isSymm`;
the sort permutation of `ritzValues_spec` does not change the product, `Equiv.prod_comp`). -/
theorem ritzValues_charpoly {k : ℕ} (c : SciLean.LinearAlgebra.LanczosCoeffs ℝ k)
    (cfg : SciLean.LinearAlgebra.Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) cfg).status =
      .converged) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c)).charpoly.map
        (algebraMap ℝ ℂ) =
      ∏ i : Fin (Ritz.size c.steps k), (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
        (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
          (Fin.castLE (Ritz.size_le c.steps k) i)))) := by
  set B := Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c with hB
  set s := Impl.LinearAlgebra.schur B cfg with hs
  refine (SciLean.Spec.LinearAlgebra.schur_eigenvalues B cfg s rfl htol hc).trans ?_
  obtain ⟨σ, hσ⟩ := (ritzValues_spec c cfg).1
  -- the Schur factor is symmetric, so every eigenvalue is real
  have hsymm : (Tensor.matrixEquiv (K := ℝ) s.t).IsSymm := by
    refine SciLean.Theory.LinearAlgebra.Schur.isSymm_of_orthogonal_conj
      (SciLean.Spec.LinearAlgebra.Ritz.isSymm_lanczos_ritzBlock c)
      (SciLean.Spec.LinearAlgebra.schur_spec B cfg s rfl).1 ?_
    exact SciLean.Spec.LinearAlgebra.schur_spec_exact B cfg s rfl htol
  have him : ∀ i, Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 i = 0 :=
      by
    intro i
    have h := SciLean.Spec.LinearAlgebra.eigenvalues_eq s i
    have h0 := SciLean.Theory.LinearAlgebra.Schur.blockEigs_im_of_isSymm hsymm i
    exact (congrArg Complex.im h).trans h0
  have hre : ∀ i, (⟨Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 i,
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 i⟩ : ℂ) =
      algebraMap ℝ ℂ (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1
          i) := by
    intro i
    refine Complex.ext ?_ ?_
    · rfl
    · simp [him i]
  calc ∏ i, (Polynomial.X - Polynomial.C (⟨Tensor.linearEquivFun (K := ℝ)
          (Impl.LinearAlgebra.Schur.eigenvalues s).1 i,
          Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 i⟩ : ℂ))
      = ∏ i, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
          (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 i))) :=
        Finset.prod_congr rfl fun i _ => by rw [hre i]
    _ = ∏ i, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
          (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 (σ i)))) :=
        (Equiv.prod_comp σ (fun j => Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
          (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 j)))).symm
    _ = _ := Finset.prod_congr rfl fun i _ => by rw [hσ i]

end SciLean.Spec.LinearAlgebra.LanczosCoeffs

/-! ### Ritz values at a breakdown are eigenvalues of `A` -/

namespace SciLean.Spec.LinearAlgebra.Ritz

open NumLean SciLean.Impl.LinearAlgebra

variable {k : ℕ}

/-- Roots transport along divisibility: a root of `p` is a root of `q` when `p ∣ q`.
Proof: routine (`Polynomial.eval_dvd`). -/
theorem isRoot_of_dvd {p q : Polynomial ℂ} (h : p ∣ q) {z : ℂ} (hz : p.IsRoot z) :
    q.IsRoot z := by
  have h' := Polynomial.eval_dvd (x := z) h
  rw [Polynomial.IsRoot.def] at hz ⊢
  rw [hz] at h'
  exact zero_dvd_iff.mp h'

/-- Each `z j` is a root of `∏ᵢ (X - z i)`.
Proof: routine (`Finset.prod_eq_zero`). -/
theorem isRoot_prod_X_sub_C {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    (∏ i, (Polynomial.X - Polynomial.C (z i))).IsRoot (z j) := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- After a breakdown the Ritz size is `steps + 1`.
Proof: routine (`min`). -/
theorem size_eq_of_lt {steps k : ℕ} (hs : steps < k) : Ritz.size steps k = steps + 1 := by
  unfold Ritz.size
  omega

/-- At a breakdown the characteristic polynomial of the Arnoldi Ritz block is that of the
submatrix of `arnoldi_breakdown` (the leading `(steps + 1) × (steps + 1)` block of `H̄ₖ`).
Proof: routine (the block is that submatrix reindexed by `finCongr` along
`min (steps + 1) k = steps + 1`; `Matrix.charpoly_reindex`). -/
theorem charpoly_arnoldi_ritzBlock {X : Type} (a : SciLean.LinearAlgebra.Arnoldi ℝ X k)
    (hs : a.steps < k) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzBlock a)).charpoly =
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
        (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly := by
  have hsz := size_eq_of_lt hs
  have h : Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzBlock a) =
      Matrix.reindex (finCongr hsz.symm) (finCongr hsz.symm)
        (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))) := by
    ext i j
    rw [matrixEquiv_arnoldi_ritzBlock]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    congr 1
  rw [h, Matrix.charpoly_reindex]

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- At a breakdown, for a symmetric `A`, the characteristic polynomial of the Lanczos Ritz block
is that of the same submatrix of `H̄ₖ`.
Proof: routine (the block is that submatrix reindexed by `finCongr`; entry by entry
`matrixEquiv_lanczos_ritzBlock`, `lanczos_eq_arnoldi` (`α` is the diagonal, `β` the subdiagonal,
`H̄` symmetric and tridiagonal) and the Hessenberg zeros of `arnoldi_relation`;
`Matrix.charpoly_reindex`). -/
theorem charpoly_lanczos_ritzBlock (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (b : X)
    (l : SciLean.LinearAlgebra.Lanczos ℝ X k) (hl : Impl.LinearAlgebra.lanczos (R := ℝ) A b k = l)
    (a : SciLean.LinearAlgebra.Arnoldi ℝ X k) (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a)
    (hs : a.steps < k) :
    (Tensor.matrixEquiv (K := ℝ)
        (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock l.toLanczosCoeffs)).charpoly =
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
        (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly := by
  obtain ⟨hst, -, hα, hβ, hsym, htri, -⟩ :=
    SciLean.Spec.LinearAlgebra.lanczos_eq_arnoldi A hA b k l hl a ha
  obtain ⟨-, hhess, -⟩ := SciLean.Spec.LinearAlgebra.arnoldi_relation A b k a ha
  have hsz : Ritz.size l.toLanczosCoeffs.steps k = a.steps + 1 := by
    show Ritz.size l.steps k = _
    rw [hst]
    exact size_eq_of_lt hs
  have h : Tensor.matrixEquiv (K := ℝ)
        (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock l.toLanczosCoeffs) =
      Matrix.reindex (finCongr hsz.symm) (finCongr hsz.symm)
        (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))) := by
    ext i j
    rw [matrixEquiv_lanczos_ritzBlock]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hi : (i : ℕ) < k := lt_of_lt_of_le i.2 (Ritz.size_le _ _)
    have hj : (j : ℕ) < k := lt_of_lt_of_le j.2 (Ritz.size_le _ _)
    let ik : Fin k := ⟨i, hi⟩
    let jk : Fin k := ⟨j, hj⟩
    have e1 : Fin.castLE (Nat.le_succ_of_le hs) ((finCongr hsz.symm).symm i) = ik.castSucc :=
      Fin.ext (by simp [ik])
    have e2 : Fin.castLE (Nat.succ_le_of_lt hs) ((finCongr hsz.symm).symm j) = jk :=
      Fin.ext (by simp [jk])
    have e3 : Fin.castLE (Ritz.size_le l.toLanczosCoeffs.steps k) i = ik := Fin.ext rfl
    have e4 : Fin.castLE (Ritz.size_le l.toLanczosCoeffs.steps k) j = jk := Fin.ext rfl
    rw [e1, e2, e3, e4]
    split_ifs with h1 h2 h3
    · have : jk = ik := Fin.ext h1.symm
      rw [this]
      exact hα ik
    · have h' : ik.succ = jk.castSucc := Fin.ext (by simp [ik, jk]; omega)
      rw [hβ ik, hsym ik jk, h']
    · have h' : jk.succ = ik.castSucc := Fin.ext (by simp [ik, jk]; omega)
      rw [hβ jk, h']
    · by_cases h4 : (j : ℕ) + 1 < i
      · exact (hhess ik.castSucc jk (by simpa [ik, jk] using h4)).symm
      · have h5 : (i : ℕ) + 1 < j := by omega
        exact (htri ik jk (by simpa [ik, jk] using h5)).symm
  rw [h, Matrix.charpoly_reindex]

end Krylov

end SciLean.Spec.LinearAlgebra.Ritz

namespace SciLean.Spec.LinearAlgebra.Arnoldi

open NumLean SciLean.Impl.LinearAlgebra

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- The base `Arnoldi.ritzValues_exact_of_breakdown`: at a breakdown (`steps < k`, `b ≠ 0`) with
`cfg.tol ≤ 0` and a converged Schur iteration of the block, every Ritz value `re + im * I` of `a`
(the first `m = steps + 1` entries) is a root over `ℂ` of the characteristic polynomial of `A`.
Proof: routine (`ritzValues_charpoly`: it is a root of the mapped block polynomial;
`charpoly_arnoldi_ritzBlock` and the divisibility of `arnoldi_breakdown`, mapped to `ℂ`). -/
theorem ritzValues_exact_of_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0)
    (k : ℕ)
    (a : SciLean.LinearAlgebra.Arnoldi ℝ X k) (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a)
    (hs : a.steps < k) (cfg : SciLean.LinearAlgebra.Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg).status =
      .converged)
    (i : Fin (Ritz.size a.steps k)) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot
        ⟨Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1
            (Fin.castLE (Ritz.size_le a.steps k) i),
          Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2
            (Fin.castLE (Ritz.size_le a.steps k) i)⟩ := by
  have hch := ritzValues_charpoly a cfg htol hc
  have hroot := Ritz.isRoot_prod_X_sub_C (fun i : Fin (Ritz.size a.steps k) =>
    (⟨Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1
          (Fin.castLE (Ritz.size_le a.steps k) i),
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2
          (Fin.castLE (Ritz.size_le a.steps k) i)⟩ : ℂ)) i
  rw [← hch] at hroot
  obtain ⟨-, -, hdvd⟩ := SciLean.Spec.LinearAlgebra.arnoldi_breakdown A b hb k a ha hs
  rw [Ritz.charpoly_arnoldi_ritzBlock a hs] at hroot
  exact Ritz.isRoot_of_dvd (Polynomial.map_dvd _ hdvd) hroot

end SciLean.Spec.LinearAlgebra.Arnoldi

namespace SciLean.Spec.LinearAlgebra.Lanczos

open NumLean SciLean.Impl.LinearAlgebra

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- The base `Lanczos.ritzValues_exact_of_breakdown`: for a symmetric `A`, at a breakdown
(`steps < k`, `b ≠ 0`) with `cfg.tol ≤ 0` and a converged Schur iteration of the block, every Ritz
value of `l` (the first `m = steps + 1` entries) is a (real) root of the characteristic polynomial
of `A`.
Proof: routine (`LanczosCoeffs.ritzValues_charpoly`: it is a root of the mapped block polynomial;
`charpoly_lanczos_ritzBlock` and the divisibility of `arnoldi_breakdown`, mapped to `ℂ`; a root
over `ℂ` of a mapped real polynomial at a real point is a real root,
`Polynomial.isRoot_map_iff`). -/
theorem ritzValues_exact_of_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (b : X) (hb : b ≠ 0) (k : ℕ)
    (l : SciLean.LinearAlgebra.Lanczos ℝ X k)
    (hl : Impl.LinearAlgebra.lanczos (R := ℝ) A b k = l) (hs : l.steps < k)
    (cfg : SciLean.LinearAlgebra.Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock
      l.toLanczosCoeffs) cfg).status = .converged)
    (i : Fin (Ritz.size l.toLanczosCoeffs.steps k)) :
    A.charpoly.IsRoot
      (Tensor.linearEquivFun (K := ℝ)
        (Impl.LinearAlgebra.LanczosCoeffs.ritzValues l.toLanczosCoeffs cfg)
        (Fin.castLE (Ritz.size_le l.toLanczosCoeffs.steps k) i)) := by
  obtain ⟨a, ha⟩ : ∃ a, Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a := ⟨_, rfl⟩
  have hst := (SciLean.Spec.LinearAlgebra.lanczos_eq_arnoldi A hA b k l hl a ha).1
  have hs' : a.steps < k := by rw [← hst]; exact hs
  have hch := LanczosCoeffs.ritzValues_charpoly l.toLanczosCoeffs cfg htol hc
  have hroot := Ritz.isRoot_prod_X_sub_C (fun i : Fin (Ritz.size l.toLanczosCoeffs.steps k) =>
    algebraMap ℝ ℂ (Tensor.linearEquivFun (K := ℝ)
      (Impl.LinearAlgebra.LanczosCoeffs.ritzValues l.toLanczosCoeffs cfg)
      (Fin.castLE (Ritz.size_le l.toLanczosCoeffs.steps k) i))) i
  rw [← hch] at hroot
  obtain ⟨-, -, hdvd⟩ := SciLean.Spec.LinearAlgebra.arnoldi_breakdown A b hb k a ha hs'
  rw [Ritz.charpoly_lanczos_ritzBlock A hA b l hl a ha hs'] at hroot
  exact (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective).mp
    (Ritz.isRoot_of_dvd (Polynomial.map_dvd _ hdvd) hroot)

end SciLean.Spec.LinearAlgebra.Lanczos
