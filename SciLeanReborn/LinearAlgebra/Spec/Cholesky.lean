module

public import SciLeanReborn.LinearAlgebra.Impl.Cholesky
public import SciLeanReborn.LinearAlgebra.Spec.LU

/-!
# Spec: the Cholesky solve at `ℝ`

`solveTransposed_spec`: back substitution with `Lᵀ` for a lower triangular `L` with a nonzero
diagonal solves `Lᵀ x = y`. The kernel reads `L[j, i]` directly from the flat storage, so the
statement is about the transpose of the matrix of `L`.

The proof follows `Spec.LinearAlgebra.LU.solveUpper_of_loop` and `solveUpper_spec`: an abstract
loop body with the right one-step equation (`solveTransposed_of_loop`), which the actual body
satisfies by definition. Entry `(k, j)` of `Lᵀ` is `L[j, k]`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Cholesky

open NumLean Matrix SciLeanReborn.Spec.LinearAlgebra.LU

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The back-substitution loop of `solveTransposed`, with its body given abstractly: if pass `r`
works on row `i = nI - 1 - r` and sets entry `i` to `x[i]` minus the inner loop that subtracts
`L[j, i] * x[j]` for `j > i`, divided by `L[i, i]`, then the result `x` solves `Lᵀ x = y` for a
lower triangular `L` with a nonzero diagonal.
Proof: routine (invariant after `r` passes: entries below `nI - r` are still those of `y`, and
rows from `nI - r` on of `Lᵀ x = y` hold; a pass only writes entry `i`, where the later rows of
`Lᵀ` vanish). -/
theorem solveTransposed_of_loop (L : ℝ^[I, I]) (y : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).IsLowerTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i ≠ 0)
    (body : (r : ℕ) → r ∈ (0...nI : Std.Rco ℕ) → ℝ^[nI] → ℝ^[nI])
    (hbody : ∀ r (hr : r ∈ (0...nI : Std.Rco ℕ)) x,
      ∃ g : (j : ℕ) → j ∈ ((nI - 1 - r + 1)...nI : Std.Rco ℕ) → ℝ → ℝ,
        (∀ j (hj : j ∈ ((nI - 1 - r + 1)...nI : Std.Rco ℕ)) acc, g j hj acc = acc -
          (L.reindex (J := Fin (nI * nI))).get
            (Impl.LinearAlgebra.LU.flatIdx nI j (nI - 1 - r) (Std.Rco.mem_iff.mp hj).2
              (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)) *
          x.get ⟨j, (Std.Rco.mem_iff.mp hj).2⟩) ∧
        body r hr x = x.set ⟨nI - 1 - r, by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega⟩
          (Meta.ForAll.ForAllIn'.forAllIn' ((nI - 1 - r + 1)...nI : Std.Rco ℕ)
              (x.get ⟨nI - 1 - r, by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega⟩) g /
            (L.reindex (J := Fin (nI * nI))).get
              (Impl.LinearAlgebra.LU.flatIdx nI (nI - 1 - r) (nI - 1 - r)
                (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)
                (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)))) :
    (Tensor.matrixEquiv (K := ℝ) L)ᵀ.mulVec (Tensor.finvecEquiv (K := ℝ)
        ((Meta.ForAll.ForAllIn'.forAllIn' (0...nI : Std.Rco ℕ) (y.reindex (J := Fin nI))
          body).reindex (J := I))) =
      Tensor.finvecEquiv (K := ℝ) y := by
  have key := forAllIn'_rco_induction 0 nI (Nat.zero_le _) (y.reindex (J := Fin nI)) body
    (fun r x => (∀ k : Fin nI, (k : ℕ) < nI - r → x.get k = Tensor.finvecEquiv (K := ℝ) y k) ∧
      (∀ k : Fin nI, nI - r ≤ (k : ℕ) →
        ∑ j, Tensor.matrixEquiv (K := ℝ) L j k * x.get j = Tensor.finvecEquiv (K := ℝ) y k))
    ⟨fun k _ => get_reindex_fin y k, fun k hk => absurd k.2 (by omega)⟩ ?_
  · funext k
    simp only [Matrix.mulVec, dotProduct, finvecEquiv_reindex, Matrix.transpose_apply]
    exact key.2 k (by omega)
  intro r hr x ⟨hP1, hP2⟩
  have hr' : r < nI := (Std.Rco.mem_iff.mp hr).2
  have hi : nI - 1 - r < nI := by omega
  obtain ⟨g, hg, hb⟩ := hbody r hr x
  rw [hb, forAllIn'_sub_sum (nI - 1 - r + 1) nI (by omega) le_rfl _
    (fun m : Fin nI =>
      (L.reindex (J := Fin (nI * nI))).get
        (Impl.LinearAlgebra.LU.flatIdx nI m (nI - 1 - r) m.2 hi) * x.get m)
    g hg]
  have hxi := hP1 ⟨nI - 1 - r, hi⟩ (by simp only; omega)
  have hlii : (L.reindex (J := Fin (nI * nI))).get
        (Impl.LinearAlgebra.LU.flatIdx nI (nI - 1 - r) (nI - 1 - r) hi hi)
      = Tensor.matrixEquiv (K := ℝ) L ⟨nI - 1 - r, hi⟩ ⟨nI - 1 - r, hi⟩ :=
    get_reindex_flatIdx L _ _ hi hi
  rw [hlii]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hne : (⟨nI - 1 - r, hi⟩ : Fin nI) ≠ k := fun e => by
      rw [← e] at hk; simp only at hk; omega
    rw [get_set_of_ne _ _ hne]
    exact hP1 k (by omega)
  · rw [sum_mul_get_set]
    by_cases hki : (k : ℕ) = nI - 1 - r
    · have hk' : k = ⟨nI - 1 - r, hi⟩ := Fin.ext hki
      subst hk'
      have hrow : (∑ j, if j = (⟨nI - 1 - r, hi⟩ : Fin nI) then 0 else
            Tensor.matrixEquiv (K := ℝ) L j ⟨nI - 1 - r, hi⟩ * x.get j) =
          ∑ m : Fin nI, if nI - 1 - r + 1 ≤ (m : ℕ) ∧ (m : ℕ) < nI then
            (L.reindex (J := Fin (nI * nI))).get
              (Impl.LinearAlgebra.LU.flatIdx nI m (nI - 1 - r) m.2 hi) * x.get m
          else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = ⟨nI - 1 - r, hi⟩
        · subst hj
          simp
        · have hj' : (j : ℕ) ≠ nI - 1 - r := fun e => hj (Fin.ext e)
          rcases lt_or_gt_of_ne hj' with hlt | hgt
          · have h1 : j < (⟨nI - 1 - r, hi⟩ : Fin nI) := by rw [Fin.lt_def]; exact hlt
            have h2 : Tensor.matrixEquiv (K := ℝ) L j ⟨nI - 1 - r, hi⟩ = 0 := hL h1
            have h3 : ¬(nI - 1 - r + 1 ≤ (j : ℕ)) := by omega
            simp [hj, h2, h3]
          · have h2 : nI - 1 - r + 1 ≤ (j : ℕ) ∧ (j : ℕ) < nI := ⟨by omega, j.2⟩
            simp [hj, h2, get_reindex_flatIdx]
      rw [hrow, mul_div_cancel₀ _ (hd _), hxi]
      ring
    · have hgt : nI - 1 - r < (k : ℕ) := by omega
      have hzero : Tensor.matrixEquiv (K := ℝ) L ⟨nI - 1 - r, hi⟩ k = 0 :=
        hL (show (⟨nI - 1 - r, hi⟩ : Fin nI) < k by rw [Fin.lt_def]; exact hgt)
      rw [hzero, zero_mul, add_zero, ← hP2 k (by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨nI - 1 - r, hi⟩
      · subst hj
        simp [hzero]
      · simp [hj]

/-- `solveTransposed L y` solves `Lᵀ x = y` by back substitution, for a lower triangular `L` with
a nonzero diagonal.
Proof: routine (`solveTransposed_of_loop`; the loop body has the required form by definition). -/
theorem solveTransposed_spec (L : ℝ^[I, I]) (y : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).IsLowerTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i ≠ 0) :
    (Tensor.matrixEquiv (K := ℝ) L)ᵀ *ᵥ
        Tensor.finvecEquiv (K := ℝ) (Impl.LinearAlgebra.Cholesky.solveTransposed L y) =
      Tensor.finvecEquiv (K := ℝ) y := by
  unfold Impl.LinearAlgebra.Cholesky.solveTransposed
  simp only [Id.run, bind_pure]
  refine solveTransposed_of_loop L y hL hd _ fun r hr x => ⟨_, ?_, rfl⟩
  intro j hj acc
  rfl

end SciLeanReborn.Spec.LinearAlgebra.Cholesky
