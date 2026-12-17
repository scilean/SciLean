/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Impl.Lanczos
public import SciLean.LinearAlgebra.Internal.Theory.Lanczos
public import SciLean.LinearAlgebra.Internal.Spec.Arnoldi

/-!
# Spec: the Lanczos recurrence at `ℝ` is the Theory recurrence, on a generic state type

`Impl.LinearAlgebra.lanczos` and `lanczosCoeffs` at `R := ℝ` on a state type `{X}
[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
[RNorm X ℝ] [LawfulRNormInner ℝ X]` compute `lanczosT` and `lanczosCoeffsT` of `Theory/Lanczos.lean`
on `E := WithLp 2 X` for `L2.lift A`, as `Spec/Arnoldi.lean` does for Arnoldi: the basis `Vector X
(k + 1)` is read through `Arnoldi.basisL` (reused), the vectors of the storage-free loop through
`toLp`, and the coefficient vectors `α`, `β : ℝ^[k]` through `vecN` (entry `i` for `i < k`, `0`
after); writes are `Function.update` (`vecN_set`, `Arnoldi.basisL_set`). Every kernel at `ℝ` is its
mirror, with no hypothesis on the data:

* `step_real`: `Lanczos.step` is `lanczosStepT` (`L2.inner_toLp`, `L2.norm_toLp`,
  `rnorm_eq_norm₂`, `CG.axpy_eq_add_smul'`, `req_real`);
* `loop_real` and `coeffsLoop_real`: the two loops are `lanczosLoopT` and `lanczosCoeffsLoopT`
  (induction on the fuel, as `Arnoldi.loop_real`; the storing loop reads `vⱼ₋₁`, `βⱼ₋₁` from its
  storage as `lanczosLoopT` does);
* `lanczos_real` and `lanczosCoeffs_real`: the vectors (`Lanczos.vec`, `basis[j]` of the `Array`
  of the basis, through `toLp`), `α`, `β` and `steps` of `Impl.LinearAlgebra.lanczos` and
  `lanczosCoeffs` are those of `lanczosT` and `lanczosCoeffsT`;
* `lanczosCoeffs_eq`: at `ℝ`, `lanczosCoeffs A b k = (lanczos A b k).toLanczosCoeffs`, from
  `lanczosCoeffsT_eq` (the shared `step` makes the Impl equality hold at `Float` bit for bit; it is
  tested there, and proved here at `ℝ`);
* `lanczos_eq_arnoldi`: the base theorem, from `lanczosT_eq_arnoldiT` for `L2.liftLin A`
  (symmetric by `L2.liftLin_isSymmetric`) and `arnoldi_real`. The equality `l.basis = a.basis` of
  the arrays is from their sizes and the equality of the vectors (`Array.ext`, the injectivity of
  `toLp`).
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.Lanczos

open NumLean SciLean.Impl.LinearAlgebra SciLean.Theory.LinearAlgebra.Krylov
open SciLean.Spec.LinearAlgebra.L2
open SciLean.Spec.LinearAlgebra.Arnoldi (basisV basisL basisL_get basisL_set basisL_replicate)
open scoped NumLean.AdjointSpace

/-! ### Reading the coefficient vectors -/

variable {k : ℕ}

/-- Reading a vector at the index just written.
Proof: routine (`Tensor.Lemmas.getElem_set_eq`). -/
theorem get_set_self_real (y : ℝ^[k]) (i : Fin k) (v : ℝ) : (y.set i v).get i = v := by
  simpa [Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.setElem_eq_set] using Tensor.Lemmas.getElem_set_eq y i v trivial

/-- Reading a vector at an index other than the one written.
Proof: routine (`Tensor.Lemmas.getElem_set_ne`). -/
theorem get_set_of_ne_real (y : ℝ^[k]) {i l : Fin k} (v : ℝ) (h : i ≠ l) :
    (y.set i v).get l = y.get l := by
  simpa [Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.setElem_eq_set] using
    Tensor.Lemmas.getElem_set_ne y i l v trivial trivial h

/-- A coefficient vector of the Impl read as `ℕ → ℝ`: entry `i` for `i < k`, `0` after.
Proof: not applicable (definition). -/
noncomputable def vecN (x : ℝ^[k]) : ℕ → ℝ := fun i => if h : i < k then x.get ⟨i, h⟩ else 0

/-- A write of the vector is `Function.update` of the read vector.
Proof: routine (`get_set_self_real`, `get_set_of_ne_real`). -/
theorem vecN_set (x : ℝ^[k]) (j : ℕ) (hj : j < k) (v : ℝ) :
    vecN (x.set ⟨j, hj⟩ v) = Function.update (vecN x) j v := by
  funext a
  simp only [vecN]
  by_cases ha : a < k
  · by_cases hai : a = j
    · subst hai
      simp only [ha, ↓reduceDIte, Function.update_self, get_set_self_real]
    · simp only [ha, ↓reduceDIte, Function.update_of_ne hai, vecN]
      exact get_set_of_ne_real x (i := ⟨j, hj⟩) (l := ⟨a, ha⟩) v
        (fun e => hai (congrArg Fin.val e).symm)
  · have hai : a ≠ j := fun e => ha (by omega)
    simp only [ha, ↓reduceDIte, Function.update_of_ne hai, vecN]

/-- The read of the zero vector is zero.
Proof: routine (`Tensor.Lemmas.getElem_zero`). -/
theorem vecN_zero : vecN (0 : ℝ^[k]) = fun _ => 0 := by
  funext a
  simp only [vecN]
  split_ifs
  · rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_zero]
  · rfl

/-- `linearEquivFun` of a vector reads its entries.
Proof: routine (unfold). -/
theorem linearEquivFun_get (x : ℝ^[k]) (j : Fin k) : Tensor.linearEquivFun (K := ℝ) x j = x.get j :=
    by
  simp [Tensor.Lemmas.linearEquivFun_apply, Tensor.Lemmas.getElem_eq_get]

/-! ### The kernels at `ℝ` on `X` -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- The Lanczos step at `ℝ` on `X` is `lanczosStepT` on `WithLp 2 X` for `lift A`, for every
operator and arguments (the new vector through `toLp`).
Proof: routine (`lift_toLp`, `inner_toLp`, `norm_toLp`, `rnorm_eq_norm₂`,
`CG.axpy_eq_add_smul'`, `WithLp.toLp_sub`, `WithLp.toLp_smul`, `req_real`; `by_cases` on the
Theory-form test `‖w‖ = 0`). -/
theorem step_real (A : X → X) (vPrev v : X) (betaPrev : ℝ) :
    ((Impl.LinearAlgebra.Lanczos.step A vPrev v betaPrev).1,
        (Impl.LinearAlgebra.Lanczos.step A vPrev v betaPrev).2.1,
        WithLp.toLp 2 (Impl.LinearAlgebra.Lanczos.step A vPrev v betaPrev).2.2.1,
        (Impl.LinearAlgebra.Lanczos.step A vPrev v betaPrev).2.2.2) =
      lanczosStepT (lift A) (WithLp.toLp 2 vPrev) (WithLp.toLp 2 v) betaPrev := by
  simp only [Impl.LinearAlgebra.Lanczos.step, lanczosStepT, lift_toLp, ← WithLp.toLp_smul,
    ← WithLp.toLp_sub, inner_toLp, norm_toLp,
    LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ), CG.axpy_eq_add_smul', neg_smul,
    ← sub_eq_add_neg, isTiny_real]
  by_cases hb : norm₂ ℝ (A v - betaPrev • vPrev - inner ℝ v (A v - betaPrev • vPrev) • v) = 0
  · simp only [hb, decide_true, ↓reduceIte]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The storing loop at `ℝ` on `X` is `lanczosLoopT` on `WithLp 2 X` for `lift A`, for every
operator, fuel, index, basis and coefficient vectors.
Proof: routine (induction on the fuel; `step_real`; `Arnoldi.basisL_set`, `vecN_set`; `by_cases`
on `j < k`, on `0 < j` for the values read from the storage and on the continuation flag). -/
theorem loop_real (A : X → X) :
    ∀ (fuel j : ℕ) (basis : Vector X (k + 1)) (alpha beta : ℝ^[k]),
      ((basisL (Impl.LinearAlgebra.Lanczos.loop A fuel j basis alpha beta).1),
          vecN (Impl.LinearAlgebra.Lanczos.loop A fuel j basis alpha beta).2.1,
          vecN (Impl.LinearAlgebra.Lanczos.loop A fuel j basis alpha beta).2.2.1,
          (Impl.LinearAlgebra.Lanczos.loop A fuel j basis alpha beta).2.2.2) =
        lanczosLoopT (lift A) k fuel j (basisL basis) (vecN alpha) (vecN beta)
  | 0, j, basis, alpha, beta => rfl
  | fuel + 1, j, basis, alpha, beta => by
    unfold Impl.LinearAlgebra.Lanczos.loop lanczosLoopT
    by_cases hj : j < k
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hv : basisL basis j = WithLp.toLp 2 basis[j] := basisL_get basis j (by omega)
      have hvp : (if 0 < j then basisL basis (j - 1) else (0 : WithLp 2 X)) =
          WithLp.toLp 2 (if h : 0 < j then basis[j - 1] else 0) := by
        by_cases h0 : 0 < j
        · simp [h0, basisL_get basis (j - 1) (by omega)]
        · simp [h0]
      have hbp : (if 0 < j then vecN beta (j - 1) else 0) =
          (if h : 0 < j then beta.get ⟨j - 1, by omega⟩ else 0) := by
        by_cases h0 : 0 < j
        · simp [h0, vecN, show j - 1 < k by omega]
        · simp [h0]
      rw [hv, hvp, hbp, ← step_real]
      generalize Impl.LinearAlgebra.Lanczos.step A
        (if h : 0 < j then basis[j - 1] else 0) basis[j]
        (if h : 0 < j then beta.get ⟨j - 1, by omega⟩ else 0) = r
      obtain ⟨a, b, v', c⟩ := r
      rw [← vecN_set alpha j hj a, ← vecN_set beta j hj b]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        rw [← basisL_set basis (j + 1) (by omega) v']
        exact loop_real A fuel (j + 1) _ _ _
    · simp only [hj, ↓reduceDIte, ↓reduceIte]

/-- The storage-free loop at `ℝ` on `X` is `lanczosCoeffsLoopT` on `WithLp 2 X` for `lift A`, for
every operator, fuel, index, vectors (through `toLp`) and coefficient vectors.
Proof: routine (induction on the fuel; `step_real`, `vecN_set`; `by_cases` on `j < k` and on the
continuation flag). -/
theorem coeffsLoop_real (A : X → X) :
    ∀ (fuel j : ℕ) (vPrev v : X) (betaPrev : ℝ) (alpha beta : ℝ^[k]),
      (vecN (Impl.LinearAlgebra.Lanczos.coeffsLoop A fuel j vPrev v betaPrev alpha beta).1,
          vecN (Impl.LinearAlgebra.Lanczos.coeffsLoop A fuel j vPrev v betaPrev alpha beta).2.1,
          (Impl.LinearAlgebra.Lanczos.coeffsLoop A fuel j vPrev v betaPrev alpha beta).2.2) =
        lanczosCoeffsLoopT (lift A) k fuel j (WithLp.toLp 2 vPrev) (WithLp.toLp 2 v) betaPrev
          (vecN alpha) (vecN beta)
  | 0, j, vPrev, v, betaPrev, alpha, beta => rfl
  | fuel + 1, j, vPrev, v, betaPrev, alpha, beta => by
    unfold Impl.LinearAlgebra.Lanczos.coeffsLoop lanczosCoeffsLoopT
    by_cases hj : j < k
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      rw [← step_real]
      generalize Impl.LinearAlgebra.Lanczos.step A vPrev v betaPrev = r
      obtain ⟨a, b, v', c⟩ := r
      rw [← vecN_set alpha j hj a, ← vecN_set beta j hj b]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        exact coeffsLoop_real A fuel (j + 1) v v' b _ _
    · simp only [hj, ↓reduceDIte, ↓reduceIte]

omit [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNormInner ℝ X] in
/-- The vector `vⱼ` of a result built from a basis `Vector`, read through `toLp`, is `basisL`.
Proof: routine (`Vector.getElem_toArray`). -/
theorem vec_mk (alpha beta : ℝ^[k]) (s : ℕ) (basis : Vector X (k + 1)) (j : Fin (k + 1)) :
    WithLp.toLp 2 (Impl.LinearAlgebra.Lanczos.vec
        ({ alpha := alpha, beta := beta, steps := s, basis := basis.toArray,
            basis_size := basis.size_toArray } : SciLean.LinearAlgebra.Lanczos ℝ X k)
        j) = basisL basis j := by
  simp [Impl.LinearAlgebra.Lanczos.vec, basisL, basisV, j.2]

/-- `lanczos` at `ℝ` on `X` is `lanczosT (lift A) (toLp b) k` on `WithLp 2 X`: the vectors
(`Lanczos.vec`, through `toLp`), `α`, `β` (read entry by entry) and `steps`, for every operator,
`b` and `k`.
Proof: routine (`rnorm_eq_norm₂`, `norm_toLp`, `req_real`; `by_cases` on `norm₂ ℝ b = 0`;
`basisL_set`, `basisL_replicate`, `vecN_zero`, `loop_real`; `vec_mk`). -/
theorem lanczos_real (A : X → X) (b : X) (k : ℕ) :
    (∀ j : Fin (k + 1), WithLp.toLp 2 (Impl.LinearAlgebra.Lanczos.vec
        (Impl.LinearAlgebra.lanczos (R := ℝ) A b k) j) =
          (lanczosT (lift A) (WithLp.toLp 2 b) k).basis j) ∧
      (∀ j : Fin k, (Impl.LinearAlgebra.lanczos (R := ℝ) A b k).alpha.get j =
        (lanczosT (lift A) (WithLp.toLp 2 b) k).alpha j) ∧
      (∀ j : Fin k, (Impl.LinearAlgebra.lanczos (R := ℝ) A b k).beta.get j =
        (lanczosT (lift A) (WithLp.toLp 2 b) k).beta j) ∧
      (Impl.LinearAlgebra.lanczos (R := ℝ) A b k).steps =
        (lanczosT (lift A) (WithLp.toLp 2 b) k).steps := by
  unfold Impl.LinearAlgebra.lanczos lanczosT
  simp only [LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ), norm_toLp, req_real]
  by_cases hb : norm₂ ℝ b = 0
  · simp only [hb, decide_true, ↓reduceIte]
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, trivial⟩
    · simp [Impl.LinearAlgebra.Lanczos.vec]
    · rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_zero]
    · rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_zero]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hl := loop_real A k 0 ((Vector.replicate (k + 1) (0 : X)).set 0 ((1 / norm₂ ℝ b) • b))
      (0 : ℝ^[k]) (0 : ℝ^[k])
    rw [basisL_set, basisL_replicate, vecN_zero, WithLp.toLp_smul] at hl
    refine ⟨fun j => (vec_mk _ _ _ _ j).trans (by rw [← hl]), fun j => ?_, fun j => ?_,
      by rw [← hl]⟩
    · have h2 := congrArg (fun p => p.2.1 j) hl
      simp only [vecN, j.2, ↓reduceDIte] at h2
      exact h2
    · have h3 := congrArg (fun p => p.2.2.1 j) hl
      simp only [vecN, j.2, ↓reduceDIte] at h3
      exact h3

/-- `lanczosCoeffs` at `ℝ` on `X` is `lanczosCoeffsT (lift A) (toLp b) k`: `α`, `β` (read entry by
entry) and `steps`, for every operator, `b` and `k`.
Proof: routine (`rnorm_eq_norm₂`, `norm_toLp`, `req_real`; `by_cases` on `norm₂ ℝ b = 0`;
`vecN_zero`, `coeffsLoop_real`). -/
theorem lanczosCoeffs_real (A : X → X) (b : X) (k : ℕ) :
    (∀ j : Fin k, (Impl.LinearAlgebra.lanczosCoeffs (R := ℝ) A b k).alpha.get j =
        (lanczosCoeffsT (lift A) (WithLp.toLp 2 b) k).alpha j) ∧
      (∀ j : Fin k, (Impl.LinearAlgebra.lanczosCoeffs (R := ℝ) A b k).beta.get j =
        (lanczosCoeffsT (lift A) (WithLp.toLp 2 b) k).beta j) ∧
      (Impl.LinearAlgebra.lanczosCoeffs (R := ℝ) A b k).steps =
        (lanczosCoeffsT (lift A) (WithLp.toLp 2 b) k).steps := by
  unfold Impl.LinearAlgebra.lanczosCoeffs lanczosCoeffsT
  simp only [LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ), norm_toLp, req_real]
  by_cases hb : norm₂ ℝ b = 0
  · simp only [hb, decide_true, ↓reduceIte]
    refine ⟨fun j => ?_, fun j => ?_, trivial⟩
    · rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_zero]
    · rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_zero]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hl := coeffsLoop_real A k 0 (0 : X) ((1 / norm₂ ℝ b) • b) 0 (0 : ℝ^[k]) (0 : ℝ^[k])
    rw [vecN_zero, WithLp.toLp_smul, WithLp.toLp_zero] at hl
    rw [← hl]
    generalize Impl.LinearAlgebra.Lanczos.coeffsLoop (R := ℝ) A k 0 _ _ _ _ _ = r
    obtain ⟨α', β', s⟩ := r
    refine ⟨fun j => ?_, fun j => ?_, rfl⟩
    · simp only [vecN, j.2, ↓reduceDIte]
    · simp only [vecN, j.2, ↓reduceDIte]

/-- At `ℝ` on `X`, the storage-free `lanczosCoeffs` gives exactly the coefficients of `lanczos`:
`α`, `β` and `steps`, for every operator, `b` and `k`.
Proof: routine (`lanczosCoeffs_real`, `lanczos_real` and `lanczosCoeffsT_eq` on `WithLp 2 X`; two
coefficient structures with equal `α`, `β` and `steps` are equal, tensors by `Tensor.Lemmas.ext`). -/
theorem lanczosCoeffs_eq (A : X → X) (b : X) (k : ℕ) :
    Impl.LinearAlgebra.lanczosCoeffs (R := ℝ) A b k =
      (Impl.LinearAlgebra.lanczos (R := ℝ) A b k).toLanczosCoeffs := by
  have hT := lanczosCoeffsT_eq (lift A) (WithLp.toLp 2 b) k
  obtain ⟨ha, hb, hs⟩ := lanczosCoeffs_real A b k
  obtain ⟨-, ha', hb', hs'⟩ := lanczos_real A b k
  have key : ∀ x y : SciLean.LinearAlgebra.LanczosCoeffs ℝ k, x.alpha = y.alpha →
      x.beta = y.beta → x.steps = y.steps → x = y := by
    intro x y h1 h2 h3
    cases x; cases y; simp_all
  refine key _ _ (Tensor.Lemmas.ext fun j => ?_) (Tensor.Lemmas.ext fun j => ?_) ?_
  · rw [Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_eq_get, ha, ha' j]
    rw [hT]
  · rw [Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_eq_get, hb, hb' j]
    rw [hT]
  · rw [hs, hs']
    rw [hT]

end SciLean.Spec.LinearAlgebra.Lanczos

/-! ### The base theorem -/

namespace SciLean.Spec.LinearAlgebra

open NumLean SciLean.Theory.LinearAlgebra.Krylov SciLean.Spec.LinearAlgebra.L2
open scoped NumLean.AdjointSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- The base `lanczos_eq_arnoldi` on `X`: for a symmetric `A` (`⟪A u, v⟫ = ⟪u, A v⟫`), Lanczos is
Arnoldi: the same `steps` and basis, `α` is the diagonal and `β` the subdiagonal of `H̄ₖ`, and the
square block `Hₖ` of `H̄ₖ` is symmetric and tridiagonal; the storage-free `lanczosCoeffs` gives
the same coefficients as `lanczos`.
Proof: routine (`lanczosT_eq_arnoldiT` on `WithLp 2 X` for `liftLin A`, symmetric by
`liftLin_isSymmetric`, with `Lanczos.lanczos_real`, `Arnoldi.arnoldi_real` and
`Lanczos.lanczosCoeffs_eq`; the bases are equal arrays because their sizes are and their vectors
are, by the injectivity of `toLp` (`Array.ext`)). -/
theorem lanczos_eq_arnoldi (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (b : X) (k : ℕ) (l : SciLean.LinearAlgebra.Lanczos ℝ X k)
    (hl : Impl.LinearAlgebra.lanczos (R := ℝ) A b k = l)
    (a : SciLean.LinearAlgebra.Arnoldi ℝ X k)
    (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a) :
    l.steps = a.steps ∧ l.basis = a.basis ∧
      (∀ j : Fin k, Tensor.linearEquivFun (K := ℝ) l.alpha j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc j) ∧
      (∀ j : Fin k, Tensor.linearEquivFun (K := ℝ) l.beta j =
        Tensor.matrixEquiv (K := ℝ) a.h j.succ j) ∧
      (∀ i j : Fin k, Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc i) ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < j → Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j = 0) ∧
      Impl.LinearAlgebra.lanczosCoeffs (R := ℝ) A b k = l.toLanczosCoeffs := by
  subst hl
  subst ha
  obtain ⟨hs, hb, hα, hβ, hsym, htri, -⟩ :=
    lanczosT_eq_arnoldiT (liftLin A) (liftLin_isSymmetric A hA) (WithLp.toLp 2 b) k
  rw [coe_liftLin] at hs hb hα hβ hsym htri
  obtain ⟨hv, hα', hβ', hst⟩ := Lanczos.lanczos_real (A : X → X) b k
  obtain ⟨hv2, hh, hst2⟩ := Arnoldi.arnoldi_real (A : X → X) b k
  have hH : ∀ i j, Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k).h i j =
      (arnoldiT (lift A) (WithLp.toLp 2 b) k).h i j := fun i j => congrFun (congrFun hh i) j
  refine ⟨?_, ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i j hij => ?_,
    Lanczos.lanczosCoeffs_eq _ b k⟩
  · rw [hst, hs, ← hst2]
  · refine Array.ext (by rw [SciLean.LinearAlgebra.Lanczos.basis_size,
      SciLean.LinearAlgebra.Arnoldi.basis_size]) fun j h1 h2 => ?_
    have hj : j < k + 1 := by
      rwa [SciLean.LinearAlgebra.Lanczos.basis_size] at h1
    have e1 := hv ⟨j, hj⟩
    have e2 := hv2 ⟨j, hj⟩
    rw [hb] at e1
    exact WithLp.toLp_injective 2 (e1.trans e2.symm)
  · rw [Lanczos.linearEquivFun_get, hα' j, hα j, hH]
  · rw [Lanczos.linearEquivFun_get, hβ' j, hβ j, hH]
  · rw [hH, hH, hsym i j]
  · rw [hH, htri i j hij]

end SciLean.Spec.LinearAlgebra
