module

public import SciLean.LinearAlgebra.Internal.Spec.LU

/-!
# Spec: triangular solves at `ℝ`

`solveUpperTriangular_spec`, `solveLowerTriangular_spec` and `solveLowerTriangular_unit_spec`:
back and forward substitution solve `U x = b` and `L x = b` for a triangular matrix with a nonzero
(respectively unit) diagonal.

The upper solve is `Impl.LinearAlgebra.LU.solveUpper` on the packed factor `⟨U, id⟩`, whose
`upper` is `U` (`solveUpper_spec`). The unit lower solve is `solveLower` on `⟨L, id⟩`, whose
`lower` is `L` (`solveLower_spec`). The lower solve with a diagonal is a new loop,
`solveLowerDiag`, handled like `solveLower_of_loop` and `solveUpper_of_loop` of `Spec/LU.lean`: an
abstract loop body with the right one-step equation (`solveLowerDiag_of_loop`), which the actual
body satisfies by definition.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra

open NumLean SciLean.Spec.LinearAlgebra.LU

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `solveUpperTriangular` solves `U x = b` for an upper triangular `U` with a nonzero diagonal.
Proof: routine (`LU.solveUpper_spec` for the packed factor with `perm = id`, whose `upper` is
`U`). -/
theorem solveUpperTriangular_spec (U : ℝ^[I, I]) (b : ℝ^[I])
    (hU : ((Tensor.matrixEquiv (K := ℝ) U).submatrix fromFin fromFin).IsUpperTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) U).submatrix fromFin fromFin i i ≠ 0) :
    U *ᵥ Impl.LinearAlgebra.LU.solveUpperTriangular U b = b := by
  let f : Impl.LinearAlgebra.LU ℝ I := ⟨U, Vector.ofFn fun i => i⟩
  have hup : LU.upper f = (Tensor.matrixEquiv (K := ℝ) U).submatrix fromFin fromFin := by
    ext i j
    simp only [LU.upper, Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact (hU (lt_of_not_ge hij)).symm
  have h := LU.solveUpper_spec f b (fun i => by rw [hup]; exact hd i)
  rw [hup] at h
  apply eq_of_linearEquivFun_comp_fromFin
  rw [linearEquivFun_mulVec_comp]
  exact h

/-- The forward-substitution loop of `solveLowerDiag`, with its body given abstractly: if each
pass `i` sets entry `i` of `x` to `x[i]` minus the inner loop that subtracts `L[i, j] * x[j]` for
`j < i`, divided by `L[i, i]`, then the result `x` solves `L x = b` for a lower triangular `L`
with a nonzero diagonal.
Proof: routine (invariant after `i` passes: entries from `i` on are still those of `b`, and rows
`k < i` of `L x = b` hold; a pass only writes entry `i`, where the earlier rows of `L` vanish). -/
theorem solveLowerDiag_of_loop (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).IsLowerTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin i i ≠ 0)
    (body : (i : ℕ) → i ∈ (0...nI : Std.Rco ℕ) → ℝ^[nI] → ℝ^[nI])
    (hbody : ∀ i (hi : i ∈ (0...nI : Std.Rco ℕ)) x,
      ∃ g : (j : ℕ) → j ∈ (0...i : Std.Rco ℕ) → ℝ → ℝ,
        (∀ j (hj : j ∈ (0...i : Std.Rco ℕ)) acc, g j hj acc = acc -
          (L.reindex (J := Fin (nI * nI))).get
            (Impl.LinearAlgebra.LU.flatIdx nI i j (Std.Rco.mem_iff.mp hi).2
              (lt_trans (Std.Rco.mem_iff.mp hj).2 (Std.Rco.mem_iff.mp hi).2)) *
          x.get ⟨j, lt_trans (Std.Rco.mem_iff.mp hj).2 (Std.Rco.mem_iff.mp hi).2⟩) ∧
        body i hi x = x.set ⟨i, (Std.Rco.mem_iff.mp hi).2⟩
          (ForAllIn'.forAllIn' (0...i : Std.Rco ℕ)
              (x.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩) g /
            (L.reindex (J := Fin (nI * nI))).get
              (Impl.LinearAlgebra.LU.flatIdx nI i i (Std.Rco.mem_iff.mp hi).2
                (Std.Rco.mem_iff.mp hi).2))) :
    ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).mulVec
        (Tensor.linearEquivFun (K := ℝ)
        ((ForAllIn'.forAllIn' (0...nI : Std.Rco ℕ) (b.reindex (J := Fin nI))
          body).reindex (J := I)) ∘ fromFin) =
      (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) := by
  have key := forAllIn'_rco_induction 0 nI (Nat.zero_le _) (b.reindex (J := Fin nI)) body
    (fun i x => (∀ k : Fin nI, i ≤ (k : ℕ) → x.get k =
        Tensor.linearEquivFun (K := ℝ) b (fromFin k)) ∧
      (∀ k : Fin nI, (k : ℕ) < i →
        ∑ j, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin k j * x.get j =
            Tensor.linearEquivFun (K := ℝ) b (fromFin k)))
    ⟨fun k _ => get_reindex_fin b k, fun k hk => absurd hk (Nat.not_lt_zero _)⟩ ?_
  · funext k
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, linearEquivFun_reindex]
    exact key.2 k k.2
  intro i hi x ⟨hP1, hP2⟩
  have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
  obtain ⟨g, hg, hb⟩ := hbody i hi x
  have hent : ∀ m : Fin nI, (L.reindex (J := Fin (nI * nI))).get
      (Impl.LinearAlgebra.LU.flatIdx nI i m hi' m.2) =
        (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin ⟨i, hi'⟩ m :=
            fun m => get_reindex_flatIdx L i m hi' m.2
  have hii := get_reindex_flatIdx L i i hi' hi'
  rw [hb, forAllIn'_sub_sum 0 i (Nat.zero_le _) hi'.le _
    (fun m : Fin nI => (L.reindex (J := Fin (nI * nI))).get
      (Impl.LinearAlgebra.LU.flatIdx nI i m hi' m.2) * x.get m) g hg, hii]
  have hxi := hP1 ⟨i, hi'⟩ le_rfl
  generalize hv : (x.get ⟨i, hi'⟩ - ∑ m : Fin nI, if 0 ≤ (m : ℕ) ∧ (m : ℕ) < i then
      (L.reindex (J := Fin (nI * nI))).get (Impl.LinearAlgebra.LU.flatIdx nI i m hi' m.2) *
        x.get m else 0) /
    (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin ⟨i, hi'⟩ ⟨i, hi'⟩ = v
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hne : (⟨i, hi'⟩ : Fin nI) ≠ k := fun e => by
      rw [← e] at hk; simp only at hk; omega
    rw [get_set_of_ne _ _ hne]
    exact hP1 k (by omega)
  · rw [sum_mul_get_set]
    by_cases hki : (k : ℕ) = i
    · have hk' : k = ⟨i, hi'⟩ := Fin.ext hki
      subst hk'
      have hrow : (∑ j, if j = (⟨i, hi'⟩ : Fin nI) then 0 else
            (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin ⟨i, hi'⟩ j * x.get j) =
          ∑ m : Fin nI, if 0 ≤ (m : ℕ) ∧ (m : ℕ) < i then
            (L.reindex (J := Fin (nI * nI))).get (Impl.LinearAlgebra.LU.flatIdx nI i m hi' m.2) *
              x.get m
          else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = ⟨i, hi'⟩
        · subst hj
          simp
        · have hj' : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
          rcases lt_or_gt_of_ne hj' with hlt | hgt
          · simp [hj, hlt, hent j]
          · have h1 : (⟨i, hi'⟩ : Fin nI) < j := by rw [Fin.lt_def]; exact hgt
            have h2 : (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin ⟨i, hi'⟩ j = 0 :=
                hL h1
            have h3 : ¬(0 ≤ (j : ℕ) ∧ (j : ℕ) < i) := by omega
            simp only [hj, h3, h2, zero_mul, ↓reduceIte]
      rw [hrow, ← hv, mul_div_cancel₀ _ (hd _), hxi]
      ring
    · have hlt : (k : ℕ) < i := by omega
      have hzero : (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin k ⟨i, hi'⟩ = 0 :=
        hL (show k < ⟨i, hi'⟩ by rw [Fin.lt_def]; exact hlt)
      rw [hzero, zero_mul, add_zero, ← hP2 k hlt]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨i, hi'⟩
      · subst hj
        simp only [hzero, zero_mul, ite_self]
      · simp only [hj, ↓reduceIte]

/-- `solveLowerDiag L b` solves `L x = b` for a lower triangular `L` with a nonzero diagonal.
Proof: routine (`solveLowerDiag_of_loop`; the loop body has the required form by definition). -/
theorem solveLowerDiag_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).IsLowerTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin i i ≠ 0) :
    ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).mulVec
        (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.LU.solveLowerDiag L b) ∘ fromFin) =
      (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) := by
  unfold Impl.LinearAlgebra.LU.solveLowerDiag
  simp only [Id.run, bind_pure]
  refine solveLowerDiag_of_loop L b hL hd _ fun i hi x => ⟨_, ?_, rfl⟩
  intro j hj acc
  rfl

/-- `solveLowerTriangular` solves `L x = b` for a lower triangular `L` with a nonzero diagonal.
Proof: routine (induction on the row, as `Spec.LinearAlgebra.LU.solveLower_spec`). -/
theorem solveLowerTriangular_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).IsLowerTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin i i ≠ 0) :
    L *ᵥ Impl.LinearAlgebra.LU.solveLowerTriangular L b = b := by
  apply eq_of_linearEquivFun_comp_fromFin
  rw [linearEquivFun_mulVec_comp]
  simpa [Impl.LinearAlgebra.LU.solveLowerTriangular] using solveLowerDiag_spec L b hL hd

/-- With `unitDiagonal`, `solveLowerTriangular` solves `L x = b` for a unit lower triangular `L`
(ones on the diagonal), without reading the diagonal.
Proof: routine (`LU.solveLower_spec` for the packed factor with `perm = id`, whose `lower` is
`L`). -/
theorem solveLowerTriangular_unit_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).IsLowerTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin i i = 1) :
    L *ᵥ Impl.LinearAlgebra.LU.solveLowerTriangular L b true = b := by
  let f : Impl.LinearAlgebra.LU ℝ I := ⟨L, Vector.ofFn fun i => i⟩
  have hlow : LU.lower f = (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin := by
    ext i j
    simp only [LU.lower, Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · rw [h2]; exact (hd j).symm
    · have h3 : i < j := lt_of_le_of_ne (not_lt.mp h1) h2
      exact (hL h3).symm
  have h := LU.solveLower_spec f b
  rw [hlow] at h
  apply eq_of_linearEquivFun_comp_fromFin
  rw [linearEquivFun_mulVec_comp]
  have hperm : ∀ i : Fin nI, LU.rowPerm f i = i := fun i => by simp [LU.rowPerm, f]
  simpa [Impl.LinearAlgebra.LU.solveLowerTriangular, hperm, Function.comp_def] using h

end SciLean.Spec.LinearAlgebra
