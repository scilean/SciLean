module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Theory: the determinant from an LU factorization

If `P A = L U` with `L` unit lower triangular and `U` upper triangular, where the row map `σ` of
`P` is a permutation (`(P A) i j = A (σ i) j`), then `det A = sign σ · ∏ U i i`
(`det_eq_of_lu`).

Gaussian elimination with partial pivoting is stated as a recurrence on packed matrices `M`
(multipliers strictly below the diagonal, `U` on and above it) and a row map `σ`, exactly as the
column loop of `Impl.LinearAlgebra.LU.factorLoop`: `swapRows`, `eliminate`, the unpacked factors
`lower` and `upper`, and `factorLoop piv` for a pivot choice `piv`. `Inv A k M σ` is the invariant
after `k` columns, the classical `P A = L_k · [U rows; Schur complement]` written row by row;
`inv_zero` starts it, `inv_step` takes one column, and `inv_final` reads off the factorization.
`factorLoop_spec`: whenever `factorLoop piv n 0 A id = some (M, σ)` and `piv` chooses rows at or
below the column, `σ` is bijective, `lower M * upper M = P A` (`(P A) i j = A (σ i) j`), and the
diagonal of `upper M` has no zero. Mathlib only: no NumLean.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.LU

/-- The determinant from a pivoted LU factorization: if `L * U = A.submatrix σ id` with `L` lower
triangular with ones on the diagonal and `U` upper triangular, then
`det A = sign σ * ∏ i, U i i`.
Proof: routine (`Matrix.det_permute`, `Matrix.det_mul`, `Matrix.det_of_isLowerTriangular`,
`Matrix.det_of_isUpperTriangular`, `sign σ * sign σ = 1`). -/
theorem det_eq_of_lu {n : ℕ} (σ : Equiv.Perm (Fin n)) (A L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsLowerTriangular) (hL1 : ∀ i, L i i = 1) (hU : U.IsUpperTriangular)
    (h : L * U = A.submatrix σ id) :
    A.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, U i i := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_permute] at h1
  rw [Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU] at h1
  simp only [hL1, Finset.prod_const_one, one_mul] at h1
  rw [h1, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
  simp

/-! ### Gaussian elimination with partial pivoting as a recurrence -/

section Elimination

variable {n : ℕ}

/-- Exchanging the rows `k` and `p`: row `i` of the result is row `swap k p i` of `M`. -/
def swapRows (M : Matrix (Fin n) (Fin n) ℝ) (k p : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix (Equiv.swap k p) id

/-- Row `i > k` of the matrix `M` after the elimination of column `k`: the multiplier
`M i k / M k k` in column `k`, `M i j - l * M k j` in the columns `j > k`, and the columns `j < k`
unchanged. -/
noncomputable def elimRow (M : Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n) : ℝ :=
  if j = k then M i k / M k k
  else if k < j then M i j - M i k / M k k * M k j
  else M i j

/-- The elimination step of column `k`, after the pivot has been swapped to row `k`: the rows
`i > k` become `elimRow M k i`, all other entries are unchanged. -/
noncomputable def eliminate (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if k < i then elimRow M k i j else M i j

/-- The unit lower factor of a packed matrix: `1` on the diagonal, the entries of `M` strictly
below it, `0` above. -/
noncomputable def lower (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j < i then M i j else if i = j then 1 else 0

/-- The upper factor of a packed matrix: the entries of `M` on and above the diagonal, `0` below. -/
noncomputable def upper (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ≤ j then M i j else 0

/-- The row `p` is a partial pivot for column `k` of `M`: it is at or below row `k` and has the
largest absolute entry in column `k` among the rows `i ≥ k`. -/
def IsPartialPivot (M : Matrix (Fin n) (Fin n) ℝ) (k p : Fin n) : Prop :=
  k ≤ p ∧ ∀ i, k ≤ i → |M i k| ≤ |M p k|

/-- The column loop of Gaussian elimination, with the pivot choice `piv M k`: from column `k`,
with `fuel` columns left. At a column `k < n`, with `p := piv M k`, it returns `none` if the pivot
`M p k` is zero, and otherwise swaps the rows `k` and `p` (in `M` and in the row map `σ`),
eliminates the column and continues with the next one. -/
noncomputable def factorLoop (piv : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n) :
    (fuel k : ℕ) → Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n) →
      Option (Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n))
  | 0, _, M, σ => some (M, σ)
  | fuel + 1, k, M, σ =>
    if hk : k < n then
      let k' : Fin n := ⟨k, hk⟩
      let p := piv M k'
      if M p k' = 0 then none
      else factorLoop piv fuel (k + 1) (eliminate (swapRows M k' p) k') (σ ∘ Equiv.swap k' p)
    else some (M, σ)

/-- Row `m` of the upper factor read from `M`: `M m j` for `j ≥ m`, else `0`. -/
noncomputable def uent (M : Matrix (Fin n) (Fin n) ℝ) (m j : Fin n) : ℝ :=
  if (m : ℕ) ≤ (j : ℕ) then M m j else 0

/-- The not-yet-factored part after `k` columns: the finished rows `i < k` of `U`, and for rows
`i ≥ k` the Schur complement in the columns `j ≥ k` (`0` in the columns `j < k`, where the
multipliers are stored). -/
noncomputable def rest (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if (i : ℕ) < k then uent M i j else if (j : ℕ) < k then 0 else M i j

/-- The sum of `x m` over `m < t`. -/
noncomputable def lsum (x : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ m : Fin n, if (m : ℕ) < t then x m else 0

/-- The empty partial sum is `0`.
Proof: routine. -/
theorem lsum_zero (x : Fin n → ℝ) : lsum x 0 = 0 := by
  simp [lsum]

/-- Extending the partial sum by one index.
Proof: routine (split the index `t` off the sum). -/
theorem lsum_succ (x : Fin n → ℝ) (t : ℕ) (ht : t < n) :
    lsum x (t + 1) = lsum x t + x ⟨t, ht⟩ := by
  have h : ∀ m : Fin n, (if (m : ℕ) < t + 1 then x m else 0) =
      (if (m : ℕ) < t then x m else 0) + (if m = ⟨t, ht⟩ then x m else 0) := by
    intro m
    by_cases hm : m = ⟨t, ht⟩
    · subst hm
      simp
    · have hm' : (m : ℕ) ≠ t := fun e => hm (Fin.ext e)
      simp only [hm, ↓reduceIte, add_zero]
      split_ifs <;> first | rfl | omega
  unfold lsum
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Partial sums agree when the summands agree below the bound.
Proof: routine. -/
theorem lsum_congr {x y : Fin n → ℝ} {t : ℕ} (h : ∀ m : Fin n, (m : ℕ) < t → x m = y m) :
    lsum x t = lsum y t := by
  unfold lsum
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · exact h m hm
  · rfl

/-- The invariant of `factorLoop` after `k` columns, for the original matrix `A`: `σ` is a
permutation, the pivots of the first `k` columns are nonzero, and row `i` of the permuted `A` is
`Σ_{m < min k i} M[i, m] * U[m, ·]` plus `rest k M i` (the classical
`P A = L_k · [U rows; Schur complement]`). -/
def Inv (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Fin n) : Prop :=
  Function.Bijective σ ∧ (∀ m : Fin n, (m : ℕ) < k → M m m ≠ 0) ∧
    ∀ i j : Fin n, A (σ i) j = lsum (fun m => M i m * uent M m j) (min k i) + rest k M i j

/-- The invariant holds at the start: no column is factored, `M = A` and `σ = id`.
Proof: routine. -/
theorem inv_zero (A : Matrix (Fin n) (Fin n) ℝ) : Inv A 0 A id := by
  refine ⟨Function.bijective_id, fun m hm => absurd hm (Nat.not_lt_zero _), fun i j => ?_⟩
  simp [lsum_zero, rest]

/-- One column keeps the invariant: swapping a pivot row `p ≥ K` (with a nonzero pivot) into row
`K` and eliminating column `K` takes `Inv A K M σ` to `Inv A (K + 1) …`, with the row map
`σ ∘ swap K p`.
Proof: routine (rows `< K` are untouched, row `K` is the old row `p`, and for rows `> K` the new
multiplier times the pivot row plus the new Schur complement gives back the old Schur
complement). -/
theorem inv_step (A : Matrix (Fin n) (Fin n) ℝ) (K : Fin n) (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Fin n) (p : Fin n) (hkp : K ≤ p) (hpiv : M p K ≠ 0) (h : Inv A K M σ) :
    Inv A ((K : ℕ) + 1) (eliminate (swapRows M K p) K) (σ ∘ Equiv.swap K p) := by
  obtain ⟨hbij, hdiag, hrow⟩ := h
  have hb : ∀ i j, swapRows M K p i j = M (Equiv.swap K p i) j := fun i j => by
    simp [swapRows]
  generalize swapRows M K p = b at hb ⊢
  have hc : ∀ i j, eliminate b K i j =
      if K < i then elimRow b K i j else b i j := fun i j => by simp [eliminate]
  generalize eliminate b K = c at hc ⊢
  have hσlt : ∀ i : Fin n, (i : ℕ) < K → Equiv.swap K p i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hσge : ∀ i : Fin n, (K : ℕ) ≤ i → (K : ℕ) ≤ ((Equiv.swap K p i : Fin n) : ℕ) := by
    intro i hi
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hkp
    · exact le_rfl
    · exact hi
  have hσK : Equiv.swap K p K = p := Equiv.swap_apply_left K p
  -- rows `m < K` of `c` are those of `M`
  have hcrow : ∀ m j : Fin n, (m : ℕ) < K → c m j = M m j := by
    intro m j hm
    rw [hc, hb, hσlt m hm]
    simp [show ¬(K < m) from fun h => by rw [Fin.lt_def] at h; omega]
  have hucol : ∀ m j : Fin n, (m : ℕ) < K → uent c m j = uent M m j := by
    intro m j hm
    simp only [uent, hcrow m j hm]
  -- columns `m < K` of `c` are those of `M`, permuted
  have hccol : ∀ i m : Fin n, (m : ℕ) < K → c i m = M (Equiv.swap K p i) m := by
    intro i m hm
    rw [hc, ← hb]
    split_ifs
    · simp [elimRow, show m ≠ K from fun h => by subst h; omega,
        show ¬(K < m) from fun h => by rw [Fin.lt_def] at h; omega]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hbij.comp (Equiv.swap K p).bijective
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · rw [hcrow m m hm]
      exact hdiag m hm
    · have hmK : m = K := Fin.ext hm
      subst hmK
      rw [hc, hb, hσK]
      simpa using hpiv
  · intro i j
    simp only [Function.comp_apply]
    rw [hrow]
    rcases lt_trichotomy (i : ℕ) K with hi | hi | hi
    · -- a finished row
      rw [hσlt i hi, min_eq_right (by omega : (i : ℕ) ≤ K + 1), min_eq_right hi.le]
      congr 1
      · refine lsum_congr fun m hm => ?_
        rw [hccol i m (by omega), hσlt i hi, hucol m j (by omega)]
      · simp only [rest, hi, show (i : ℕ) < K + 1 by omega, ↓reduceIte, uent, hcrow i j hi]
    · -- the pivot row
      have hiK : i = K := Fin.ext hi
      subst hiK
      rw [hσK, min_eq_right (by omega : (i : ℕ) ≤ i + 1), min_eq_left (show (i : ℕ) ≤ p by omega)]
      congr 1
      · refine lsum_congr fun m hm => ?_
        rw [hccol i m hm, hσK, hucol m j hm]
      · have hj1 : c i j = M p j := by
          rw [hc, hb, hσK]
          simp
        simp only [rest, uent, ↓reduceIte, show (i : ℕ) < i + 1 by omega, hj1,
          show ¬((p : ℕ) < i) by omega]
        by_cases hj : (j : ℕ) < i
        · simp [hj, show ¬((i : ℕ) ≤ j) by omega]
        · simp [hj, show (i : ℕ) ≤ j by omega]
    · -- a row below the pivot
      have hi' := hσge i hi.le
      rw [min_eq_left (by omega : (K : ℕ) + 1 ≤ (i : ℕ)), min_eq_left hi', lsum_succ _ K K.2]
      rw [lsum_congr (y := fun m => c i m * uent c m j) fun m hm => by
        rw [hccol i m hm, hucol m j hm], add_assoc]
      congr 1
      have hKi : K < i := by rw [Fin.lt_def]; exact hi
      have hcik : c i K = M (Equiv.swap K p i) K / M p K := by
        rw [hc]
        simp [hKi, elimRow, hb, hσK]
      have hcKj : c K j = M p j := by
        rw [hc, hb, hσK]
        simp
      simp only [Fin.eta, rest, uent, show ¬((i : ℕ) < K + 1) by omega,
        show ¬(((Equiv.swap K p i : Fin n) : ℕ) < K) by omega, ↓reduceIte, hcik, hcKj]
      by_cases hj : (j : ℕ) < K
      · simp [hj, show (j : ℕ) < K + 1 by omega, show ¬((K : ℕ) ≤ j) by omega]
      · by_cases hjk : (j : ℕ) = K
        · have hjK : j = K := Fin.ext hjk
          subst hjK
          simp only [le_refl, ↓reduceIte, lt_irrefl, show (j : ℕ) < j + 1 by omega, add_zero]
          field_simp
        · have hKj : K < j := by rw [Fin.lt_def]; omega
          have hcij : c i j =
              M (Equiv.swap K p i) j - M (Equiv.swap K p i) K / M p K * M p j := by
            rw [hc]
            simp [hKi, elimRow, show j ≠ K from fun h => hjk (by rw [h]), hKj, hb, hσK]
          simp only [show (K : ℕ) ≤ j by omega, ↓reduceIte, hj, show ¬((j : ℕ) < K + 1) by omega,
            hcij]
          ring

/-- The invariant after all `n` columns is a pivoted LU factorization: `σ` is bijective, the
diagonal of `upper M` has no zero, `lower M` is unit lower triangular, `upper M` is upper
triangular, and `lower M * upper M = P A`, i.e. `(lower M * upper M) i j = A (σ i) j`.
Proof: routine (at column `n`, `rest` is `upper M` and the `lsum` is the strictly lower part of
`lower M * upper M`). -/
theorem inv_final (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Fin n) (h : Inv A n M σ) :
    Function.Bijective σ ∧ (∀ i, upper M i i ≠ 0) ∧ (lower M).IsLowerTriangular ∧
      (∀ i, lower M i i = 1) ∧ (upper M).IsUpperTriangular ∧
      lower M * upper M = Matrix.of fun i j => A (σ i) j := by
  obtain ⟨hbij, hdiag, hrow⟩ := h
  have hU : ∀ m j : Fin n, upper M m j = uent M m j := fun m j => by
    simp only [upper, uent, Matrix.of_apply, Fin.le_def]
  refine ⟨hbij, fun i => ?_, ?_, fun i => ?_, ?_, ?_⟩
  · rw [hU]
    simpa [uent] using hdiag i i.2
  · intro i j hij
    have hij' : i < j := hij
    simp [lower, hij'.not_gt, hij'.ne]
  · simp [lower]
  · intro i j hij
    have hij' : j < i := hij
    simp [upper, hij'.not_ge]
  · ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, hrow, min_eq_right i.2.le]
    simp only [rest, i.2, ↓reduceIte]
    have hpt : ∀ m : Fin n, lower M i m * upper M m j =
        (if (m : ℕ) < i then M i m * uent M m j else 0) + (if m = i then uent M i j else 0) := by
      intro m
      rw [hU]
      by_cases hmi : (m : ℕ) < i
      · simp [lower, hmi, show m < i by omega, show m ≠ i by omega]
      · by_cases hm : m = i
        · subst hm
          simp [lower]
        · simp [lower, hmi, hm, show ¬(m < i) by omega, show i ≠ m by omega]
    rw [Finset.sum_congr rfl fun m _ => hpt m, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [lsum]

/-- `factorLoop` started on a state satisfying the invariant, with `fuel + k = n` and a pivot
choice at or below the column, returns (if it succeeds) a state satisfying the invariant for all
`n` columns.
Proof: routine (induction on the fuel with `inv_step`; a zero pivot returns `none`). -/
theorem factorLoop_inv (piv : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n)
    (hpiv : ∀ M k, k ≤ piv M k) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (fuel k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin n)
      (M' : Matrix (Fin n) (Fin n) ℝ) (σ' : Fin n → Fin n), fuel + k = n → Inv A k M σ →
      factorLoop piv fuel k M σ = some (M', σ') → Inv A n M' σ'
  | 0, k, M, σ, M', σ', hfk, hinv, h => by
    simp only [factorLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hkn : k = n := by omega
    subst hkn
    exact hinv
  | fuel + 1, k, M, σ, M', σ', hfk, hinv, h => by
    have hk : k < n := by omega
    simp only [factorLoop, hk, ↓reduceDIte] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hpv
      exact factorLoop_inv piv hpiv A fuel (k + 1) _ _ M' σ' (by omega)
        (inv_step A ⟨k, hk⟩ M σ _ (hpiv M ⟨k, hk⟩) hpv hinv) h

/-- Gaussian elimination with partial pivoting: for every pivot choice `piv` at or below the
column, a result `some (M, σ)` of `factorLoop piv n 0 A id` has a bijective row map `σ`, a
zero-free diagonal of `upper M`, a unit lower triangular `lower M`, an upper triangular
`upper M`, and `lower M * upper M = P A`, i.e. `(lower M * upper M) i j = A (σ i) j`.
Proof: routine (`factorLoop_inv` from `inv_zero`, then `inv_final`). -/
theorem factorLoop_spec (piv : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n)
    (hpiv : ∀ M k, k ≤ piv M k) (A M : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → Fin n)
    (h : factorLoop piv n 0 A id = some (M, σ)) :
    Function.Bijective σ ∧ (∀ i, upper M i i ≠ 0) ∧ (lower M).IsLowerTriangular ∧
      (∀ i, lower M i i = 1) ∧ (upper M).IsUpperTriangular ∧
      lower M * upper M = Matrix.of fun i j => A (σ i) j :=
  inv_final A M σ (factorLoop_inv piv hpiv A n 0 A id M σ (by omega) (inv_zero A) h)

/-- `factorLoop_spec` for a pivot choice that picks a partial pivot (the row with the largest
absolute entry at or below the diagonal) at every column.
Proof: routine (a partial pivot is at or below the column). -/
theorem factorLoop_spec_of_partialPivot (piv : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n)
    (hpiv : ∀ M k, IsPartialPivot M k (piv M k)) (A M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Fin n) (h : factorLoop piv n 0 A id = some (M, σ)) :
    Function.Bijective σ ∧ (∀ i, upper M i i ≠ 0) ∧ (lower M).IsLowerTriangular ∧
      (∀ i, lower M i i = 1) ∧ (upper M).IsUpperTriangular ∧
      lower M * upper M = Matrix.of fun i j => A (σ i) j :=
  factorLoop_spec piv (fun M k => (hpiv M k).1) A M σ h

end Elimination
