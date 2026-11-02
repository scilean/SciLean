module

public import SciLean.LinearAlgebra.Internal.Impl.Cholesky
public import SciLean.LinearAlgebra.Internal.Spec.LU
public import SciLean.LinearAlgebra.Internal.Spec.Triangular
public import SciLean.LinearAlgebra.Internal.Theory.Cholesky

/-!
# Spec: the Cholesky factorization and solve at `ℝ`

`solveTransposed_spec`: back substitution with `Lᵀ` for a lower triangular `L` with a nonzero
diagonal solves `Lᵀ x = y`. The kernel reads `L[j, i]` directly from the flat storage, so the
statement is about the transpose of the matrix of `L`.

The proof follows `Spec.LinearAlgebra.LU.solveUpper_of_loop` and `solveUpper_spec`: an abstract
loop body with the right one-step equation (`solveTransposed_of_loop`), which the actual body
satisfies by definition. Entry `(k, j)` of `Lᵀ` is `L[j, k]`.

The factorization follows `Theory.LinearAlgebra.Cholesky`. `row_fst` and `row_snd` describe one
call of `row` on the flat storage: the loop over `j < i` sets
`L[i, j] = (A[i, j] - Σ_{k<j} L[i, k] L[j, k]) / L[j, j]` (`forAllIn'_rco_result`, with
`forAllIn'_sub_sum` for the inner sum) and leaves the other rows alone, and the pivot is
`A[i, i] - Σ_{k<i} L[i, k]²`. `FactorInv a i l` says that the rows `< i` of `l`, read as a matrix,
satisfy `Theory…RowsInv` for the matrix of `a`, and that the rows `≥ i` are zero;
`factorInv_step` is one row with a positive pivot (`L[i, i] = √pivot`), and `factorLoop_inv` the
induction on the fuel (a pivot `≤ 0` returns `none`). `RowsInv` reads only the lower triangle of
`A` (`rowsInv_congr_lower`), so `factor_spec_symmLower` gives `L Lᵀ = symmLower A` (the symmetric
matrix with the lower triangle of `A`) by `Theory…factor_of_rowsInv`, for any `A`; `factor_spec`
is the symmetric case. `mulVec_solve` combines `factor_spec`,
`Spec.LinearAlgebra.solveLowerTriangular_spec` and `solveTransposed_spec`.

`factor_isSome_iff`: for a symmetric `A`, `factor A` succeeds iff `A` is positive definite. `⇒` is
`factor_spec` with `Theory…posDef_of_factor`; for `⇐`, `row_pivot_pos` shows with
`Theory…pivot_pos_of_posDef` that every pivot is positive on a state satisfying the invariant, so
the test `rle pivot 0` fails, and `factorLoop_isSome` is the induction on the fuel.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.Cholesky

open NumLean Matrix SciLean.Spec.LinearAlgebra.LU

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The back-substitution loop of `solveTransposed`, with its body given abstractly: if pass `r`
works on row `i = nI - 1 - r` and sets entry `i` to `x[i]` minus the inner loop that subtracts
`L[j, i] * x[j]` for `j > i`, divided by `L[i, i]`, then the result `x` solves `Lᵀ x = y` for a
lower triangular `L` with a nonzero diagonal.
Proof: routine (invariant after `r` passes: entries below `nI - r` are still those of `y`, and
rows from `nI - r` on of `Lᵀ x = y` hold; a pass only writes entry `i`, where the later rows of
`Lᵀ` vanish). -/
theorem solveTransposed_of_loop (L : ℝ^[I, I]) (y : ℝ^[I])
    (hL : ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).IsLowerTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin i i ≠ 0)
    (body : (r : ℕ) → r ∈ (0...nI : Std.Rco ℕ) → ℝ^[nI] → ℝ^[nI])
    (hbody : ∀ r (hr : r ∈ (0...nI : Std.Rco ℕ)) x,
      ∃ g : (j : ℕ) → j ∈ ((nI - 1 - r + 1)...nI : Std.Rco ℕ) → ℝ → ℝ,
        (∀ j (hj : j ∈ ((nI - 1 - r + 1)...nI : Std.Rco ℕ)) acc, g j hj acc = acc -
          (L.reindex (J := Fin (nI * nI))).get
            (Impl.LinearAlgebra.LU.flatIdx nI j (nI - 1 - r) (Std.Rco.mem_iff.mp hj).2
              (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)) *
          x.get ⟨j, (Std.Rco.mem_iff.mp hj).2⟩) ∧
        body r hr x = x.set ⟨nI - 1 - r, by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega⟩
          (ForAllIn'.forAllIn' ((nI - 1 - r + 1)...nI : Std.Rco ℕ)
              (x.get ⟨nI - 1 - r, by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega⟩) g /
            (L.reindex (J := Fin (nI * nI))).get
              (Impl.LinearAlgebra.LU.flatIdx nI (nI - 1 - r) (nI - 1 - r)
                (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)
                (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)))) :
    ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin)ᵀ.mulVec
        (Tensor.linearEquivFun (K := ℝ)
        ((ForAllIn'.forAllIn' (0...nI : Std.Rco ℕ) (y.reindex (J := Fin nI))
          body).reindex (J := I)) ∘ fromFin) =
      (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) := by
  have key := forAllIn'_rco_induction 0 nI (Nat.zero_le _) (y.reindex (J := Fin nI)) body
    (fun r x => (∀ k : Fin nI, (k : ℕ) < nI - r → x.get k =
        Tensor.linearEquivFun (K := ℝ) y (fromFin k)) ∧
      (∀ k : Fin nI, nI - r ≤ (k : ℕ) →
        ∑ j, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin j k * x.get j =
            Tensor.linearEquivFun (K := ℝ) y (fromFin k)))
    ⟨fun k _ => get_reindex_fin y k, fun k hk => absurd k.2 (by omega)⟩ ?_
  · funext k
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, linearEquivFun_reindex,
        Matrix.transpose_apply]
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
      = (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin ⟨nI - 1 - r, hi⟩ ⟨nI - 1 - r,
          hi⟩ :=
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
            (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin j ⟨nI - 1 - r, hi⟩ *
                x.get j) =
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
            have h2 : (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin j ⟨nI - 1 - r, hi⟩ =
                0 := hL h1
            have h3 : ¬(nI - 1 - r + 1 ≤ (j : ℕ)) := by omega
            simp only [hj, h2, h3, zero_mul, false_and, ↓reduceIte]
          · have h2 : nI - 1 - r + 1 ≤ (j : ℕ) ∧ (j : ℕ) < nI := ⟨by omega, j.2⟩
            simp [hj, h2, get_reindex_flatIdx]
      rw [hrow, mul_div_cancel₀ _ (hd _), hxi]
      ring
    · have hgt : nI - 1 - r < (k : ℕ) := by omega
      have hzero : (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin ⟨nI - 1 - r, hi⟩ k =
          0 :=
        hL (show (⟨nI - 1 - r, hi⟩ : Fin nI) < k by rw [Fin.lt_def]; exact hgt)
      rw [hzero, zero_mul, add_zero, ← hP2 k (by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨nI - 1 - r, hi⟩
      · subst hj
        simp only [hzero, zero_mul, ite_self]
      · simp only [hj, ↓reduceIte]

/-- `solveTransposed L y` solves `Lᵀ x = y` by back substitution, for a lower triangular `L` with
a nonzero diagonal.
Proof: routine (`solveTransposed_of_loop`; the loop body has the required form by definition). -/
theorem solveTransposed_spec (L : ℝ^[I, I]) (y : ℝ^[I])
    (hL : ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin).IsLowerTriangular)
    (hd : ∀ i, (Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin i i ≠ 0) :
    ((Tensor.matrixEquiv (K := ℝ) L).submatrix fromFin fromFin)ᵀ *ᵥ
        (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Cholesky.solveTransposed L y) ∘
            fromFin) =
      (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) := by
  unfold Impl.LinearAlgebra.Cholesky.solveTransposed
  simp only [Id.run, bind_pure]
  refine solveTransposed_of_loop L y hL hd _ fun r hr x => ⟨_, ?_, rfl⟩
  intro j hj acc
  rfl

/-! ### The factorization loop -/

section Factor

variable {n : ℕ}

/-- The sum of a `for_all_fast` subtraction loop over `0...j`, as a sum over `Finset.Iio j`.
Proof: routine (`Finset.sum_filter`). -/
theorem sum_ite_lt_eq_sum_Iio (c : Fin n → ℝ) (j : Fin n) :
    (∑ m : Fin n, if 0 ≤ (m : ℕ) ∧ (m : ℕ) < j then c m else 0) = ∑ m ∈ Finset.Iio j, c m := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Nat.zero_le, true_and, Finset.mem_filter, Finset.mem_univ, Finset.mem_Iio,
    Fin.lt_def]

/-- The zero flat matrix has zero entries.
Proof: routine (`Tensor.getElem_zero`). -/
theorem ent_zero (i j : Fin n) : ent (0 : ℝ^[n * n]) i j = 0 := by
  simp [ent, ← Tensor.getElem_eq_get, Tensor.getElem_zero]

/-- The off-diagonal part of `row`: starting from `l` whose row `i` is zero, the loop over `j < i`
changes only row `i`, keeps the entries `j ≥ i` of row `i`, and sets
`L[i, j] = (A[i, j] - Σ_{k<j} L[i, k] l[j, k]) / l[j, j]` for `j < i`.
Proof: routine (`forAllIn'_rco_result` for the loop over `j`, invariant: rows `≠ i` and the
entries `≥ j₀` of row `i` are those of `l`, the entries `< j₀` of row `i` satisfy the formula;
`forAllIn'_sub_sum` for the inner sum). -/
theorem row_fst (i : Fin n) (a l L : ℝ^[n * n])
    (hL : (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).1 = L) :
    (∀ i' j : Fin n, i' ≠ i → ent L i' j = ent l i' j) ∧
      (∀ j : Fin n, i ≤ j → ent L i j = ent l i j) ∧
      (∀ j : Fin n, j < i → ent L i j =
        (ent a i j - ∑ k ∈ Finset.Iio j, ent L i k * ent l j k) / ent l j j) := by
  unfold Impl.LinearAlgebra.Cholesky.row at hL
  simp only [bind, pure, Id.run] at hL
  subst hL
  refine forAllIn'_rco_result 0 i (Nat.zero_le _) l _
    (fun j₀ (s : ℝ^[n * n]) =>
      (∀ i' j : Fin n, (i' ≠ i ∨ j₀ ≤ (j : ℕ)) → ent s i' j = ent l i' j) ∧
      (∀ j : Fin n, (j : ℕ) < j₀ →
        ent s i j = (ent a i j - ∑ k ∈ Finset.Iio j, ent s i k * ent l j k) / ent l j j))
    (fun s => (∀ i' j : Fin n, i' ≠ i → ent s i' j = ent l i' j) ∧
      (∀ j : Fin n, i ≤ j → ent s i j = ent l i j) ∧
      (∀ j : Fin n, j < i →
        ent s i j = (ent a i j - ∑ k ∈ Finset.Iio j, ent s i k * ent l j k) / ent l j j))
    ⟨fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro j₀ hj₀ s ⟨hs1, hs2⟩
    have hj₀i : j₀ < i := (Std.Rco.mem_iff.mp hj₀).2
    have hj₀n : j₀ < n := lt_trans hj₀i i.2
    have hne : (⟨j₀, hj₀n⟩ : Fin n) ≠ i := fun e => by
      rw [← e] at hj₀i; exact lt_irrefl _ hj₀i
    have hsj : ∀ k, ent s ⟨j₀, hj₀n⟩ k = ent l ⟨j₀, hj₀n⟩ k := fun k => hs1 _ _ (Or.inl hne)
    rw [forAllIn'_sub_sum 0 j₀ (Nat.zero_le _) hj₀n.le _
      (fun m : Fin n => ent s i m * ent s ⟨j₀, hj₀n⟩ m) _ ?hg,
      sum_ite_lt_eq_sum_Iio _ ⟨j₀, hj₀n⟩]
    case hg => intro _ _ _; rfl
    simp only [get_flatIdx, Fin.eta, hsj]
    -- the entries of the new state
    have hent : ∀ i' j : Fin n, ent (s.set (Impl.LinearAlgebra.LU.flatIdx n i j₀ i.2 hj₀n)
        ((ent a i ⟨j₀, hj₀n⟩ - ∑ m ∈ Finset.Iio ⟨j₀, hj₀n⟩,
          ent s i m * ent l ⟨j₀, hj₀n⟩ m) / ent l ⟨j₀, hj₀n⟩ ⟨j₀, hj₀n⟩)) i' j =
        if i' = i ∧ (j : ℕ) = j₀ then (ent a i ⟨j₀, hj₀n⟩ - ∑ m ∈ Finset.Iio ⟨j₀, hj₀n⟩,
          ent s i m * ent l ⟨j₀, hj₀n⟩ m) / ent l ⟨j₀, hj₀n⟩ ⟨j₀, hj₀n⟩ else ent s i' j := by
      intro i' j
      rw [ent_set]
      simp only [Fin.ext_iff]
    have hold : ∀ k : Fin n, (k : ℕ) < j₀ → ent (s.set (Impl.LinearAlgebra.LU.flatIdx n i j₀ i.2 hj₀n)
        ((ent a i ⟨j₀, hj₀n⟩ - ∑ m ∈ Finset.Iio ⟨j₀, hj₀n⟩,
          ent s i m * ent l ⟨j₀, hj₀n⟩ m) / ent l ⟨j₀, hj₀n⟩ ⟨j₀, hj₀n⟩)) i k = ent s i k := by
      intro k hk
      rw [hent]
      simp [show (k : ℕ) ≠ j₀ by omega]
    refine ⟨fun i' j hij => ?_, fun j hj => ?_⟩
    · have hn : ¬(i' = i ∧ (j : ℕ) = j₀) := by
        rintro ⟨rfl, hj⟩
        rcases hij with h | h
        · exact h rfl
        · omega
      rw [hent]
      simp only [hn, ↓reduceIte]
      exact hs1 i' j (hij.imp_right fun h => by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · have hn : ¬((j : ℕ) = j₀) := by omega
        rw [hent]
        simp only [hn, and_false, ↓reduceIte]
        rw [hs2 j hj]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_Iio.mp hk
        rw [Fin.lt_def] at hk'
        rw [hold k (by omega)]
      · have hj' : j = ⟨j₀, hj₀n⟩ := Fin.ext hj
        subst hj'
        rw [hent]
        simp only [and_self, ↓reduceIte]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_Iio.mp hk
        rw [Fin.lt_def] at hk'
        rw [hold k hk']
  · intro s ⟨hs1, hs2⟩
    refine ⟨fun i' j h => hs1 i' j (Or.inl h), fun j hj => hs1 i j (Or.inr hj), fun j hj => hs2 j hj⟩

/-- The pivot returned by `row` is `A[i, i] - Σ_{k<i} L[i, k]²`, for the factor `L` that `row`
returns.
Proof: routine (`forAllIn'_sub_sum`). -/
theorem row_snd (i : Fin n) (a l : ℝ^[n * n]) :
    (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).2 = ent a i i - ∑ k ∈ Finset.Iio i,
      ent (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).1 i k ^ 2 := by
  have h := forAllIn'_sub_sum 0 i (Nat.zero_le _) i.2.le (ent a i i)
    (fun m : Fin n => ent (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).1 i m *
      ent (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).1 i m)
    (fun k hk s => s -
      (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).1.get
        (Impl.LinearAlgebra.LU.flatIdx n i k i.2 (lt_trans (Std.Rco.mem_iff.mp hk).2 i.2)) *
      (Impl.LinearAlgebra.Cholesky.row n i i.2 a l).1.get
        (Impl.LinearAlgebra.LU.flatIdx n i k i.2 (lt_trans (Std.Rco.mem_iff.mp hk).2 i.2)))
    (fun _ _ _ => rfl)
  rw [sum_ite_lt_eq_sum_Iio] at h
  refine h.trans ?_
  simp only [sq]

/-- `ROps.sqrt` at `ℝ` is `Real.sqrt`.
Proof: routine (by definition). -/
theorem sqrt_real (x : ℝ) : ROps.sqrt x = √x := rfl

/-- `RowsInv` only reads the rows `< m` of `L`: two factors that agree there satisfy it together.
Proof: routine. -/
theorem rowsInv_congr_rows {A L L' : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < m → ∀ j, L i j = L' i j)
    (hR : Theory.LinearAlgebra.Cholesky.RowsInv A L m) :
    Theory.LinearAlgebra.Cholesky.RowsInv A L' m := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := hR i hi
  refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩
  · have hj' : (j : ℕ) < m := lt_trans (Fin.lt_def.mp hj) hi
    rw [← h i hi j, h1 j hj]
    simp only [h i hi, h j hj']
  · simpa only [Theory.LinearAlgebra.Cholesky.pivot, h i hi] using h2
  · rw [← h i hi, h3]
    simp only [Theory.LinearAlgebra.Cholesky.pivot, h i hi]
  · rw [← h i hi]
    exact h4 j hj

/-- `RowsInv` only reads the lower triangle of `A` (the diagonal included).
Proof: routine. -/
theorem rowsInv_congr_lower {A B L : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (h : ∀ i j : Fin n, j ≤ i → A i j = B i j)
    (hR : Theory.LinearAlgebra.Cholesky.RowsInv A L m) :
    Theory.LinearAlgebra.Cholesky.RowsInv B L m := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := hR i hi
  refine ⟨fun j hj => ?_, ?_, ?_, h4⟩
  · rw [h1 j hj, h i j hj.le]
  · simpa only [Theory.LinearAlgebra.Cholesky.pivot, h i i le_rfl] using h2
  · rw [h3]
    simp only [Theory.LinearAlgebra.Cholesky.pivot, h i i le_rfl]

/-- The symmetric matrix with the lower triangle (the diagonal included) of `M`. -/
def symmLower (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then M i j else M j i

/-- `symmLower M` is symmetric.
Proof: routine. -/
theorem symmLower_isSymm (M : Matrix (Fin n) (Fin n) ℝ) : (symmLower M).IsSymm := by
  ext i j
  simp only [symmLower, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : j ≤ i
  · by_cases h2 : i ≤ j
    · have : i = j := le_antisymm h2 h1
      subst this
      rfl
    · simp [h1, h2]
  · simp [h1, (not_le.mp h1).le]

/-- `symmLower M` is `M` for a symmetric `M`.
Proof: routine. -/
theorem symmLower_of_isSymm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) : symmLower M = M := by
  ext i j
  simp only [symmLower, Matrix.of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

/-- The invariant of `factorLoop` before row `i`, for the flat matrix `a`: the rows `< i` of the
flat factor `l`, read as a matrix, satisfy the row recurrence of
`Theory.LinearAlgebra.Cholesky.RowsInv` (for the matrix of `a`), and the rows `≥ i` are zero. -/
def FactorInv (a : ℝ^[n * n]) (i : ℕ) (l : ℝ^[n * n]) : Prop :=
  Theory.LinearAlgebra.Cholesky.RowsInv (mat a) (mat l) i ∧
    ∀ r : Fin n, i ≤ (r : ℕ) → ∀ j, ent l r j = 0

/-- One row of `factorLoop` keeps the invariant: with a positive pivot, `row` followed by
`L[i, i] = √pivot` takes `FactorInv a i` to `FactorInv a (i + 1)`.
Proof: routine (`row_fst` and `row_snd` for row `i`; the other rows are unchanged, and
`rowsInv_congr_rows` for the rows `< i`). -/
theorem factorInv_step (a l : ℝ^[n * n]) (I : Fin n) (h : FactorInv a I l)
    (hp : 0 < (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).2) :
    FactorInv a ((I : ℕ) + 1)
      (((Impl.LinearAlgebra.Cholesky.row n I I.2 a l).1).set
        (Impl.LinearAlgebra.LU.flatIdx n I I I.2 I.2)
        (ROps.sqrt (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).2)) := by
  obtain ⟨hR, hz⟩ := h
  have hsnd := row_snd I a l
  obtain ⟨h1, h2, h3⟩ := row_fst I a l _ rfl
  generalize (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).2 = p at hp hsnd ⊢
  generalize (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).1 = l1 at h1 h2 h3 hsnd ⊢
  rw [sqrt_real]
  have hent : ∀ r j : Fin n, ent (l1.set (Impl.LinearAlgebra.LU.flatIdx n I I I.2 I.2) (√p)) r j =
      if r = I ∧ j = I then √p else ent l1 r j := by
    intro r j
    rw [ent_set]
    simp only [Fin.ext_iff]
  have hother : ∀ r j : Fin n, r ≠ I →
      ent (l1.set (Impl.LinearAlgebra.LU.flatIdx n I I I.2 I.2) (√p)) r j = ent l r j := by
    intro r j hr
    rw [hent]
    simp only [hr, false_and, ↓reduceIte]
    exact h1 r j hr
  have hrowI : ∀ j : Fin n, j ≠ I →
      ent (l1.set (Impl.LinearAlgebra.LU.flatIdx n I I I.2 I.2) (√p)) I j = ent l1 I j := by
    intro j hj
    rw [hent]
    simp only [hj, and_false, ↓reduceIte]
  refine ⟨?_, fun r hr j => ?_⟩
  · intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr
    · -- a finished row
      refine rowsInv_congr_rows (L := mat l) (fun r' hr' j => ?_) hR r hr
      have hne : r' ≠ I := fun e => by subst e; exact lt_irrefl _ hr'
      simp only [mat_apply, hother r' j hne]
    · -- the new row
      have hrI : r = I := Fin.ext hr
      subst hrI
      have hd : ∀ j : Fin n, j < r → ∀ k, mat (l1.set (Impl.LinearAlgebra.LU.flatIdx n r r r.2 r.2)
          (√p)) j k = ent l j k := fun j hj k => hother j k (ne_of_lt hj)
      refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩
      · rw [mat_apply, hrowI j (ne_of_lt hj), h3 j hj, hd j hj j, mat_apply]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := Finset.mem_Iio.mp hk
        rw [mat_apply, hrowI k (ne_of_lt (lt_trans hkj hj)), hd j hj k]
      · have e : Theory.LinearAlgebra.Cholesky.pivot (mat a)
            (mat (l1.set (Impl.LinearAlgebra.LU.flatIdx n r r r.2 r.2) (√p))) r = p := by
          refine Eq.trans ?_ hsnd.symm
          simp only [Theory.LinearAlgebra.Cholesky.pivot, mat_apply]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hrowI k (ne_of_lt (Finset.mem_Iio.mp hk))]
        rw [e]
        exact hp
      · have e : Theory.LinearAlgebra.Cholesky.pivot (mat a)
            (mat (l1.set (Impl.LinearAlgebra.LU.flatIdx n r r r.2 r.2) (√p))) r = p := by
          refine Eq.trans ?_ hsnd.symm
          simp only [Theory.LinearAlgebra.Cholesky.pivot, mat_apply]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hrowI k (ne_of_lt (Finset.mem_Iio.mp hk))]
        rw [e, mat_apply, hent]
        simp
      · rw [mat_apply, hrowI j (ne_of_gt hj), h2 j hj.le]
        exact hz r le_rfl j
  · have hne : r ≠ I := fun e => by subst e; omega
    rw [hother r j hne]
    exact hz r (by omega) j

/-- `factorLoop` started on a state satisfying the invariant, with `fuel + i = n`, returns (if it
succeeds) a factor whose rows all satisfy the recurrence.
Proof: routine (induction on the fuel with `factorInv_step`; a pivot `≤ 0` returns `none`,
`rle_real`). -/
theorem factorLoop_inv (a : ℝ^[n * n]) :
    ∀ (fuel i : ℕ) (l l' : ℝ^[n * n]), fuel + i = n → FactorInv a i l →
      Impl.LinearAlgebra.Cholesky.factorLoop n fuel i a l = some l' → FactorInv a n l'
  | 0, i, l, l', hfi, hinv, h => by
    simp only [Impl.LinearAlgebra.Cholesky.factorLoop, Option.some.injEq] at h
    subst h
    have hin : i = n := by omega
    subst hin
    exact hinv
  | fuel + 1, i, l, l', hfi, hinv, h => by
    have hi : i < n := by omega
    simp only [Impl.LinearAlgebra.Cholesky.factorLoop, hi, ↓reduceDIte] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hp
      have hp' : 0 < (Impl.LinearAlgebra.Cholesky.row n (⟨i, hi⟩ : Fin n) hi a l).2 := by
        simpa [rle_real] using hp
      exact factorLoop_inv a fuel (i + 1) _ l' (by omega)
        (factorInv_step a l ⟨i, hi⟩ hinv hp') h

/-- For a positive definite matrix of `a`, the pivot of `row` is positive on a state satisfying
the invariant.
Proof: routine (`row_fst` gives the rows `< i` unchanged (`rowsInv_congr_rows`) and the row
formula for row `i`, `row_snd` the pivot; then
`Theory.LinearAlgebra.Cholesky.pivot_pos_of_posDef`). -/
theorem row_pivot_pos (a l : ℝ^[n * n]) (I : Fin n) (hA : (mat a).PosDef)
    (h : FactorInv a I l) : 0 < (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).2 := by
  obtain ⟨hR, -⟩ := h
  have hsnd := row_snd I a l
  obtain ⟨h1, -, h3⟩ := row_fst I a l _ rfl
  generalize (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).2 = p at hsnd ⊢
  generalize (Impl.LinearAlgebra.Cholesky.row n I I.2 a l).1 = l1 at h1 h3 hsnd ⊢
  have hR1 : Theory.LinearAlgebra.Cholesky.RowsInv (mat a) (mat l1) I :=
    rowsInv_congr_rows (fun r hr j => by
      have hne : r ≠ I := fun e => by subst e; exact lt_irrefl _ hr
      simp only [mat_apply, h1 r j hne]) hR
  have hpiv := Theory.LinearAlgebra.Cholesky.pivot_pos_of_posDef hA I hR1 fun j hj => by
    simp only [mat_apply]
    rw [h3 j hj, h1 j j (ne_of_lt hj)]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1 j k (ne_of_lt hj)]
  rw [hsnd]
  simpa only [Theory.LinearAlgebra.Cholesky.pivot, mat_apply] using hpiv

/-- `factorLoop` succeeds on a positive definite matrix of `a`, started on a state satisfying the
invariant with `fuel + i = n`.
Proof: routine (induction on the fuel; `row_pivot_pos` shows that the test `rle pivot 0` fails,
and `factorInv_step` keeps the invariant). -/
theorem factorLoop_isSome (a : ℝ^[n * n]) (hA : (mat a).PosDef) :
    ∀ (fuel i : ℕ) (l : ℝ^[n * n]), fuel + i = n → FactorInv a i l →
      (Impl.LinearAlgebra.Cholesky.factorLoop n fuel i a l).isSome
  | 0, i, l, _, _ => by simp [Impl.LinearAlgebra.Cholesky.factorLoop]
  | fuel + 1, i, l, hfi, hinv => by
    have hi : i < n := by omega
    have hp := row_pivot_pos a l ⟨i, hi⟩ hA hinv
    simp only [Impl.LinearAlgebra.Cholesky.factorLoop, hi, ↓reduceDIte]
    split
    · rename_i hle
      exfalso
      have hle' : (Impl.LinearAlgebra.Cholesky.row n (⟨i, hi⟩ : Fin n) hi a l).2 ≤ 0 := by
        simpa [rle_real] using hle
      linarith
    · exact factorLoop_isSome a hA fuel (i + 1) _ (by omega)
        (factorInv_step a l ⟨i, hi⟩ hinv hp)

end Factor

/-! ### `factor` and the Cholesky solve -/

/-- The flat copy of `A`, read as a matrix, is `matrixEquiv A`.
Proof: routine (`get_reindex_flatIdx`). -/
theorem mat_reindex (A : ℝ^[I, I]) :
    mat (A.reindex (J := Fin (nI * nI))) =
        (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin := by
  ext i j
  exact get_reindex_flatIdx A i j i.2 j.2

/-- The invariant holds at the start of `factor`: no row is done and the factor is zero.
Proof: routine (`ent_zero`). -/
theorem factorInv_zero (A : ℝ^[I, I]) : FactorInv (A.reindex (J := Fin (nI * nI))) 0 0 :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun r _ j => ent_zero r j⟩

/-- `factor` computes a Cholesky factor of the symmetric matrix with the lower triangle of `A`
(the diagonal included), for any `A`: if `factor A = some c`, then `L` is lower triangular with a
positive diagonal and `L * Lᵀ = symmLower A`.
Proof: routine (`factorLoop_inv` from the zero factor, then `rowsInv_congr_lower`,
`symmLower_isSymm` and `Theory.LinearAlgebra.Cholesky.factor_of_rowsInv`). -/
theorem factor_spec_symmLower (A : ℝ^[I, I]) (c : Impl.LinearAlgebra.Cholesky ℝ I)
    (h : Impl.LinearAlgebra.Cholesky.factor A = some c) :
    ((Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin).IsLowerTriangular ∧
      (∀ i, 0 < (Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin i i) ∧
      (Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin *
          Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin) =
        symmLower ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) := by
  unfold Impl.LinearAlgebra.Cholesky.factor at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i l' hloop
    simp only [Option.some.injEq] at h
    have hfin := factorLoop_inv _ nI 0 0 l' (by omega) (factorInv_zero A) hloop
    have hmat := mat_reindex A
    have hl : (Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin = mat l' := by
      ext i j
      rw [← h]
      exact matrixEquiv_reindex l' i j
    have hR := hfin.1
    rw [hmat] at hR
    rw [hl]
    refine Theory.LinearAlgebra.Cholesky.factor_of_rowsInv
      (rowsInv_congr_lower (fun i j hji => ?_) hR) (symmLower_isSymm _)
    simp [symmLower, hji]

/-- `factor` computes `A = L Lᵀ`: if `factor A = some c` for a symmetric `A`, then `L` is lower
triangular with a positive diagonal and `L * Lᵀ = A`.
Proof: routine (`factor_spec_symmLower` and `symmLower_of_isSymm`). -/
theorem factor_spec (A : ℝ^[I, I]) (c : Impl.LinearAlgebra.Cholesky ℝ I)
    (hA : ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).IsSymm)
    (h : Impl.LinearAlgebra.Cholesky.factor A = some c) :
    ((Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin).IsLowerTriangular ∧
      (∀ i, 0 < (Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin i i) ∧
      (Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin *
          Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin) =
        (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin := by
  have h' := factor_spec_symmLower A c h
  rwa [symmLower_of_isSymm hA] at h'

/-- For a symmetric `A`, `factor A` succeeds iff `A` is positive definite.
Proof: routine (`⇒`: `factor_spec` and `Theory.LinearAlgebra.Cholesky.posDef_of_factor`; `⇐`:
`factorLoop_isSome` from `factorInv_zero`, whose pivots are positive by `row_pivot_pos`, through
`Theory.LinearAlgebra.Cholesky.pivot_pos_of_posDef`). -/
theorem factor_isSome_iff (A : ℝ^[I, I])
    (hA : ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).IsSymm) :
    (Impl.LinearAlgebra.Cholesky.factor A).isSome ↔
        ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).PosDef := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hL, hd, hLL⟩ := factor_spec A c hA hc
    rw [← hLL]
    exact Theory.LinearAlgebra.Cholesky.posDef_of_factor hL hd
  · intro hP
    have h := factorLoop_isSome (A.reindex (J := Fin (nI * nI))) (by rw [mat_reindex]; exact hP)
      nI 0 0 (by omega) (factorInv_zero A)
    unfold Impl.LinearAlgebra.Cholesky.factor
    dsimp only
    split
    · rename_i hnone
      rw [hnone] at h
      exact absurd h (by simp)
    · simp

/-- The Cholesky solve: if `factor A = some c` for a symmetric `A`, then `solve c b` solves
`A x = b`.
Proof: routine (`linearEquivFun_mulVec_comp` moves to `Matrix`; `factor_spec` gives
`A = L Lᵀ`, `solveTransposed_spec` gives `Lᵀ x = y` and
`Spec.LinearAlgebra.solveLowerTriangular_spec` gives `L y = b`). -/
theorem mulVec_solve (A : ℝ^[I, I]) (c : Impl.LinearAlgebra.Cholesky ℝ I)
    (hA : ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).IsSymm)
    (h : Impl.LinearAlgebra.Cholesky.factor A = some c) (b : ℝ^[I]) :
    A *ᵥ Impl.LinearAlgebra.Cholesky.solve c b = b := by
  obtain ⟨hL, hd, hLL⟩ := factor_spec A c hA h
  have hd' : ∀ i, (Tensor.matrixEquiv (K := ℝ) c.l).submatrix fromFin fromFin i i ≠ 0 :=
      fun i => (hd i).ne'
  apply eq_of_linearEquivFun_comp_fromFin
  rw [linearEquivFun_mulVec_comp, ← hLL, ← Matrix.mulVec_mulVec]
  unfold Impl.LinearAlgebra.Cholesky.solve
  rw [solveTransposed_spec c.l _ hL hd', ← linearEquivFun_mulVec_comp,
    Spec.LinearAlgebra.solveLowerTriangular_spec c.l b hL hd']

end SciLean.Spec.LinearAlgebra.Cholesky
