module

public import SciLeanReborn.LinearAlgebra.Impl.Ritz
public import SciLeanReborn.LinearAlgebra.Spec.SVD
public import SciLeanReborn.LinearAlgebra.Spec.Schur
public import SciLeanReborn.LinearAlgebra.Spec.QR
public import SciLeanReborn.LinearAlgebra.Theory.Ritz

/-!
# Spec: Ritz blocks and Ritz values at `ℝ`

The Impl of `Impl/Ritz.lean` read through `matrixEquiv` and `finvecEquiv`:

* `matrixEquiv_arnoldi_ritzBlock`: entry `(i, j)` of `Arnoldi.ritzBlock a` is the entry
  `(castLE i, castLE j)` of `a.h`, for every `a`;
* `matrixEquiv_lanczos_ritzBlock`: entry `(i, j)` of `LanczosCoeffs.ritzBlock c` is `αᵢ` on the
  diagonal, `βᵢ` at `(i, i + 1)` and `(i + 1, i)` and `0` elsewhere (read through `finvecEquiv`),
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
  (`Equiv.prod_comp`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Ritz

open NumLean SciLeanReborn.Impl.LinearAlgebra
open SciLeanReborn.Spec.LinearAlgebra.QR (vec)

variable {k : ℕ}

/-! ### Reading the helpers -/

/-- `finvecEquiv` of a vector reads its entries.
Proof: routine (unfold). -/
theorem finvecEquiv_get {n : ℕ} (x : ℝ^[n]) (j : Fin n) :
    Tensor.finvecEquiv (K := ℝ) x j = x.get j := by
  simp [Tensor.finvecEquiv, Tensor.getElem_eq_get]
  rfl

/-- `matrixEquiv` of a tensor built by `ofFn` on `Fin m × Fin m` reads the function.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem matrixEquiv_ofFn [Inhabited ℝ] {m : ℕ} (f : Fin m × Fin m → ℝ) (i j : Fin m) :
    Tensor.matrixEquiv (K := ℝ) (Tensor.ofFn f) i j = f (i, j) :=
  Tensor.getElem_ofFn f (i, j)

/-- The padding reads the vector below `m` and `0` from `m` on.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem pad_get {m : ℕ} (x : ℝ^[m]) (j : Fin k) :
    (Ritz.pad k m x).get j = if h : (j : ℕ) < m then x.get ⟨j, h⟩ else 0 := by
  have := Tensor.getElem_ofFn (X := ℝ) (I := Fin k) (fun i : Fin k =>
    if h : i.1 < m then x.get ⟨i.1, h⟩ else 0) j
  simpa [Ritz.pad, Tensor.getElem_eq_get] using this

/-- The sort reads `x` through the permutation `SVD.perm m (-x)`.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem sortAsc_get {m : ℕ} (x : ℝ^[m]) (i : Fin m) :
    (Ritz.sortAsc m x).get i = x.get (SVD.perm m (-x) i) := by
  have := Tensor.getElem_ofFn (X := ℝ) (I := Fin m) (fun i : Fin m =>
    x.get (SVD.perm m (-x) i)) i
  simpa [Ritz.sortAsc, Tensor.getElem_eq_get] using this

/-- The negated vector, read as a function.
Proof: routine (`Tensor.getElem_neg`). -/
theorem vec_neg {m : ℕ} (x : ℝ^[m]) : vec (-x) = fun i => -(x.get i) := by
  funext i
  show (-x).get i = _
  rw [← Tensor.getElem_eq_get, Tensor.getElem_neg, Tensor.getElem_eq_get]

/-! ### The Ritz blocks -/

section Block

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- **The Arnoldi Ritz block is the leading block of `h`**: entry `(i, j)` of
`Arnoldi.ritzBlock a` is entry `(castLE i, castLE j)` of `a.h`, for every `a`.
Proof: routine (`matrixEquiv_ofFn`; the entries of `hessBlock` are `h.get (i, j)`). -/
theorem matrixEquiv_arnoldi_ritzBlock (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k)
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
`j + 1 = i` and `0` otherwise (read through `finvecEquiv`), for every `c`.
Proof: routine (`matrixEquiv_ofFn`, `finvecEquiv_get`). -/
theorem matrixEquiv_lanczos_ritzBlock (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs ℝ k)
    (i j : Fin (Ritz.size c.steps k)) :
    Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) i j =
      if (i : ℕ) = j then
        Tensor.finvecEquiv (K := ℝ) c.alpha (Fin.castLE (Ritz.size_le c.steps k) i)
      else if (i : ℕ) + 1 = j then
        Tensor.finvecEquiv (K := ℝ) c.beta (Fin.castLE (Ritz.size_le c.steps k) i)
      else if (j : ℕ) + 1 = i then
        Tensor.finvecEquiv (K := ℝ) c.beta (Fin.castLE (Ritz.size_le c.steps k) j)
      else 0 := by
  unfold Impl.LinearAlgebra.LanczosCoeffs.ritzBlock Impl.LinearAlgebra.Ritz.tridiagBlock
  rw [matrixEquiv_ofFn]
  simp only [finvecEquiv_get]
  rfl

/-- The Lanczos Ritz block is symmetric, for every `c`.
Proof: routine (`matrixEquiv_lanczos_ritzBlock`; the three tridiagonal cases are exchanged by the
transposition, and `i + 1 = j` excludes `j + 1 = i`). -/
theorem isSymm_lanczos_ritzBlock (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs ℝ k) :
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
      x.get (SciLeanReborn.Theory.LinearAlgebra.SVD.sortPerm (vec (-x)) i) := by
  rw [sortAsc_get, SciLeanReborn.Spec.LinearAlgebra.SVD.perm_real]

/-- The sorted vector is nondecreasing.
Proof: routine (`sortPerm_antitone` of `-x`, `neg_le_neg_iff`). -/
theorem sortAsc_monotone {m : ℕ} (x : ℝ^[m]) : Monotone fun i : Fin m => (Ritz.sortAsc m x).get i := by
  intro i j hij
  show (Ritz.sortAsc m x).get i ≤ (Ritz.sortAsc m x).get j
  rw [sortAsc_get_eq, sortAsc_get_eq]
  have h := SciLeanReborn.Theory.LinearAlgebra.SVD.sortPerm_antitone (vec (-x)) hij
  simp only [Function.comp_apply, vec_neg] at h ⊢
  linarith

end SciLeanReborn.Spec.LinearAlgebra.Ritz

/-! ### The base theorems -/

namespace SciLeanReborn.Spec.LinearAlgebra.Arnoldi

open NumLean SciLeanReborn.Impl.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The base `Arnoldi.ritzValues_spec`: the Ritz values of `a` are those of its Ritz block, the
entries `i < m` of `a.ritzValues cfg` are the real and imaginary parts of
`(schur a.ritzBlock cfg).eigenvalues`, and the entries from `m` on are `0`. No hypothesis on `cfg`.
Proof: routine (unfold `Arnoldi.ritzValues`; `Ritz.pad_get`, `Ritz.finvecEquiv_get`). -/
theorem ritzValues_spec {k : ℕ} (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k)
    (cfg : SciLeanReborn.LinearAlgebra.Config ℝ) :
    (∀ i : Fin (Ritz.size a.steps k),
      Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1
          (Fin.castLE (Ritz.size_le a.steps k) i) =
        Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues
          (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg)).1 i ∧
      Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2
          (Fin.castLE (Ritz.size_le a.steps k) i) =
        Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues
          (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg)).2 i) ∧
    ∀ i : Fin k, Ritz.size a.steps k ≤ i →
      Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1 i = 0 ∧
        Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2 i = 0 := by
  simp only [Impl.LinearAlgebra.Arnoldi.ritzValues, Ritz.finvecEquiv_get, Ritz.pad_get]
  refine ⟨fun i => ⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · simp [i.2]
  · simp [i.2]
  · simp [Nat.not_lt.mpr hi]
  · simp [Nat.not_lt.mpr hi]

end SciLeanReborn.Spec.LinearAlgebra.Arnoldi

namespace SciLeanReborn.Spec.LinearAlgebra.LanczosCoeffs

open NumLean SciLeanReborn.Impl.LinearAlgebra

/-- The base `LanczosCoeffs.ritzValues_spec`: the entries `i < m` of `c.ritzValues cfg` are a
permutation of the real parts of `(schur c.ritzBlock cfg).eigenvalues`, in ascending order, and
the entries from `m` on are `0`. No hypothesis on `cfg`.
Proof: routine (unfold `LanczosCoeffs.ritzValues`; `Ritz.pad_get`, `Ritz.sortAsc_get_eq` with the
permutation `sortPerm (vec (-re))`, `Ritz.sortAsc_monotone`). -/
theorem ritzValues_spec {k : ℕ} (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs ℝ k)
    (cfg : SciLeanReborn.LinearAlgebra.Config ℝ) :
    (∃ σ : Equiv.Perm (Fin (Ritz.size c.steps k)), ∀ i : Fin (Ritz.size c.steps k),
      Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
          (Fin.castLE (Ritz.size_le c.steps k) i) =
        Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues
          (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) cfg)).1
          (σ i)) ∧
    Monotone (fun i : Fin (Ritz.size c.steps k) =>
      Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
        (Fin.castLE (Ritz.size_le c.steps k) i)) ∧
    ∀ i : Fin k, Ritz.size c.steps k ≤ i →
      Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg) i = 0 := by
  simp only [Impl.LinearAlgebra.LanczosCoeffs.ritzValues, Ritz.finvecEquiv_get, Ritz.pad_get]
  refine ⟨⟨SciLeanReborn.Theory.LinearAlgebra.SVD.sortPerm (SciLeanReborn.Spec.LinearAlgebra.QR.vec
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

end SciLeanReborn.Spec.LinearAlgebra.LanczosCoeffs

/-! ### The characteristic polynomial of the block -/

namespace SciLeanReborn.Spec.LinearAlgebra.Arnoldi

open NumLean SciLeanReborn.Impl.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The base `Arnoldi.ritzValues_charpoly`: with `cfg.tol ≤ 0` and a converged Schur iteration of
the block, the characteristic polynomial of the Ritz block, mapped to `ℂ`, is
`∏ᵢ (X - (re i + im i * I))` over the first `m` Ritz values.
Proof: routine (`schur_eigenvalues` for the block, then the first clause of `ritzValues_spec`
rewrites the eigenvalues as the Ritz values). -/
theorem ritzValues_charpoly {k : ℕ} (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k)
    (cfg : SciLeanReborn.LinearAlgebra.Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.Arnoldi.ritzBlock a) cfg).status =
      .converged) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzBlock a)).charpoly.map
        (algebraMap ℝ ℂ) =
      ∏ i : Fin (Ritz.size a.steps k), (Polynomial.X - Polynomial.C
        (⟨Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).1
            (Fin.castLE (Ritz.size_le a.steps k) i),
          Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.ritzValues a cfg).2
            (Fin.castLE (Ritz.size_le a.steps k) i)⟩ : ℂ)) := by
  rw [SciLeanReborn.Spec.LinearAlgebra.schur_eigenvalues _ cfg _ rfl htol hc]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := (ritzValues_spec a cfg).1 i
  rw [h1, h2]

end SciLeanReborn.Spec.LinearAlgebra.Arnoldi

namespace SciLeanReborn.Spec.LinearAlgebra.LanczosCoeffs

open NumLean SciLeanReborn.Impl.LinearAlgebra

/-- The base `LanczosCoeffs.ritzValues_charpoly`: with `cfg.tol ≤ 0` and a converged Schur
iteration of the (symmetric) block, the characteristic polynomial of the Ritz block, mapped to
`ℂ`, is `∏ᵢ (X - ritzᵢ)` over the first `m` (real) Ritz values.
Proof: routine (`schur_eigenvalues` for the block; the Schur factor `T = Qᵀ B Q` of the
symmetric block is symmetric, so every `blockEigs` reading is real, `blockEigs_im_of_isSymm`;
the sort permutation of `ritzValues_spec` does not change the product, `Equiv.prod_comp`). -/
theorem ritzValues_charpoly {k : ℕ} (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs ℝ k)
    (cfg : SciLeanReborn.LinearAlgebra.Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (Impl.LinearAlgebra.schur (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c) cfg).status =
      .converged) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c)).charpoly.map
        (algebraMap ℝ ℂ) =
      ∏ i : Fin (Ritz.size c.steps k), (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
        (Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
          (Fin.castLE (Ritz.size_le c.steps k) i)))) := by
  set B := Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c with hB
  set s := Impl.LinearAlgebra.schur B cfg with hs
  rw [SciLeanReborn.Spec.LinearAlgebra.schur_eigenvalues B cfg s rfl htol hc]
  obtain ⟨σ, hσ⟩ := (ritzValues_spec c cfg).1
  -- the Schur factor is symmetric, so every eigenvalue is real
  have hsymm : (Tensor.matrixEquiv (K := ℝ) s.t).IsSymm := by
    refine SciLeanReborn.Theory.LinearAlgebra.Schur.isSymm_of_orthogonal_conj
      (SciLeanReborn.Spec.LinearAlgebra.Ritz.isSymm_lanczos_ritzBlock c)
      (SciLeanReborn.Spec.LinearAlgebra.schur_spec B cfg s rfl).1 ?_
    exact SciLeanReborn.Spec.LinearAlgebra.schur_spec_exact B cfg s rfl htol
  have him : ∀ i, Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 i = 0 := by
    intro i
    have h := SciLeanReborn.Spec.LinearAlgebra.eigenvalues_eq s i
    have h0 := SciLeanReborn.Theory.LinearAlgebra.Schur.blockEigs_im_of_isSymm hsymm i
    rw [← h] at h0
    exact h0
  have hre : ∀ i, (⟨Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 i,
        Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 i⟩ : ℂ) =
      algebraMap ℝ ℂ (Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 i) := by
    intro i
    refine Complex.ext ?_ ?_
    · rfl
    · simp [him i]
  calc ∏ i, (Polynomial.X - Polynomial.C (⟨Tensor.finvecEquiv (K := ℝ)
          (Impl.LinearAlgebra.Schur.eigenvalues s).1 i,
          Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 i⟩ : ℂ))
      = ∏ i, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
          (Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 i))) :=
        Finset.prod_congr rfl fun i _ => by rw [hre i]
    _ = ∏ i, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
          (Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 (σ i)))) :=
        (Equiv.prod_comp σ (fun j => Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
          (Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 j)))).symm
    _ = _ := Finset.prod_congr rfl fun i _ => by rw [hσ i]

end SciLeanReborn.Spec.LinearAlgebra.LanczosCoeffs
