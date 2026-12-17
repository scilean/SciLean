/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Householder
public import SciLean.LinearAlgebra.Internal.Theory.Schur
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Theory: plane rotations, similarity, and the `2 × 2` standardization `lanv2`

Mathlib only: no NumLean, no `Impl`. The building blocks of the real Schur iteration at `ℝ`.

`rotAt n i cs sn` is the identity with `[[cs, -sn], [sn, cs]]` at the rows and columns `i, i + 1`
(`rotAt_orthogonal`: `cs² + sn² = 1` gives `Gᵀ G = G Gᵀ = 1`). `rotAt_transpose_mul_apply` and
`mul_rotAt_apply` are the kernels `rotateRows` and `rotateCols` of the Impl entry by entry;
`blockOf_rotConj` says that inside the block `Gᵀ T G` is the `2 × 2` product, and
`rotConj_isUpperHessenberg`, `rotConj_zero_left`, `rotConj_zero_right`,
`rotConj_subdiag_unchanged` that an upper Hessenberg `T` with `T[i, i-1] = 0` and
`T[i+2, i+1] = 0` stays upper Hessenberg with those two entries zero, and that every subdiagonal
entry other than `i - 1, i, i + 1` is unchanged.

`frobSq M = Σ Mᵢⱼ²`: `frobSq_conj` (`Pᵀ P = 1` gives `frobSq (Pᵀ M P) = frobSq M`) and the
triangle inequality `sqrt_frobSq_add_le`, `sqrt_frobSq_sub_le` for `√frobSq`.

`lanv2T T Q i` mirrors `Impl.LinearAlgebra.Schur.lanv2` at `ℝ`, formula by formula: the branch on
`δ = blockDisc T i` (`δ < 0` a complex pair, the identity if `a = d`, else the rotation
`cs = √((1 + |σ|/τ)/2)`, `sn = ∓ p/(τ cs)`; `δ ≥ 0` the rotation `givensT z c` with
`z = p + sign(p) √δ`) and the two exact writes. `givensT` and `scaledNorm` are the scaled radius of
`Spec/Givens.lean` written through `Real.sqrt` (`scaledNorm_eq`). `lanv2T_real` and
`lanv2T_complex` prove the algebra: in the real branch `(z, c)` is an eigenvector of the block, so
the rotated `(i+1, i)` entry is exactly `0`; in the complex branch `cs² + sn² = 1` and the rotated
diagonal entries are equal. Hence both writes are no-ops and `lanv2T T Q i = (Gᵀ T G, Q G)`
(`lanv2T_eq_conj`).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Schur

open SciLean.LinearAlgebra Matrix

variable {n : ℕ}

/-- The plane rotation `[[cs, -sn], [sn, cs]]` placed at the rows and columns `i, i + 1` of the
identity; the identity if `i + 1 ≥ n`.
Proof: not applicable (definition). -/
noncomputable def rotAt (n i : ℕ) (cs sn : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if i + 1 < n then
      if (r : ℕ) = i ∧ (c : ℕ) = i then cs
      else if (r : ℕ) = i ∧ (c : ℕ) = i + 1 then -sn
      else if (r : ℕ) = i + 1 ∧ (c : ℕ) = i then sn
      else if (r : ℕ) = i + 1 ∧ (c : ℕ) = i + 1 then cs
      else if r = c then 1 else 0
    else if r = c then 1 else 0

/-- `Gᵀ * M` for `G = rotAt n i cs sn`, entry by entry: the rows `i, i + 1` are rotated,
`(cs M[i, c] + sn M[i+1, c], -sn M[i, c] + cs M[i+1, c])`, the others stay.
Proof: routine (the sum has the two nonzero terms `k = i, i + 1` for these rows, and one for the
others). -/
theorem rotAt_transpose_mul_apply (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    ((rotAt n i cs sn)ᵀ * M) r c =
      if (r : ℕ) = i then cs * M ⟨i, by omega⟩ c + sn * M ⟨i + 1, hi⟩ c
      else if (r : ℕ) = i + 1 then -sn * M ⟨i, by omega⟩ c + cs * M ⟨i + 1, hi⟩ c
      else M r c := by
  rw [Matrix.mul_apply]
  have hi0 : i < n := by omega
  have hne : (⟨i, hi0⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  by_cases h1 : (r : ℕ) = i
  · rw [Finset.sum_eq_add (⟨i, hi0⟩ : Fin n) ⟨i + 1, hi⟩ hne]
    · simp [rotAt, hi, h1, Matrix.transpose_apply]
    · intro k _ hk
      simp only [Matrix.transpose_apply, rotAt, Matrix.of_apply, hi, ↓reduceIte, h1]
      have hk1 : (k : ℕ) ≠ i := fun e => hk.1 (Fin.ext e)
      have hk2 : (k : ℕ) ≠ i + 1 := fun e => hk.2 (Fin.ext e)
      have : k ≠ r := fun e => hk1 (by rw [e]; exact h1)
      simp [hk1, hk2, this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h2 : (r : ℕ) = i + 1
    · rw [Finset.sum_eq_add (⟨i, hi0⟩ : Fin n) ⟨i + 1, hi⟩ hne]
      · simp [rotAt, hi, h2, Matrix.transpose_apply]
      · intro k _ hk
        simp only [Matrix.transpose_apply, rotAt, Matrix.of_apply, hi, ↓reduceIte, h2]
        have hk1 : (k : ℕ) ≠ i := fun e => hk.1 (Fin.ext e)
        have hk2 : (k : ℕ) ≠ i + 1 := fun e => hk.2 (Fin.ext e)
        have : k ≠ r := fun e => hk2 (by rw [e]; exact h2)
        simp [hk1, hk2, this]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single r]
      · simp [rotAt, hi, h1, h2, Matrix.transpose_apply]
      · intro k _ hk
        simp only [Matrix.transpose_apply, rotAt, Matrix.of_apply, hi, ↓reduceIte]
        by_cases hk1 : (k : ℕ) = i
        · simp [hk1, h1, h2, hk]
        · by_cases hk2 : (k : ℕ) = i + 1
          · simp [hk2, h1, h2, hk]
          · simp [hk1, hk2, hk]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- `M * G` for `G = rotAt n i cs sn`, entry by entry: the columns `i, i + 1` are rotated,
`(cs M[r, i] + sn M[r, i+1], -sn M[r, i] + cs M[r, i+1])`, the others stay.
Proof: routine (the sum has the two nonzero terms `k = i, i + 1` for these columns, and one for the
others). -/
theorem mul_rotAt_apply (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    (M * rotAt n i cs sn) r c =
      if (c : ℕ) = i then cs * M r ⟨i, by omega⟩ + sn * M r ⟨i + 1, hi⟩
      else if (c : ℕ) = i + 1 then -sn * M r ⟨i, by omega⟩ + cs * M r ⟨i + 1, hi⟩
      else M r c := by
  rw [Matrix.mul_apply]
  have hi0 : i < n := by omega
  have hne : (⟨i, hi0⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  by_cases h1 : (c : ℕ) = i
  · rw [Finset.sum_eq_add (⟨i, hi0⟩ : Fin n) ⟨i + 1, hi⟩ hne]
    · simp [rotAt, hi, h1]
      ring
    · intro k _ hk
      simp only [rotAt, Matrix.of_apply, hi, ↓reduceIte, h1]
      have hk1 : (k : ℕ) ≠ i := fun e => hk.1 (Fin.ext e)
      have hk2 : (k : ℕ) ≠ i + 1 := fun e => hk.2 (Fin.ext e)
      have : k ≠ c := fun e => hk1 (by rw [e]; exact h1)
      simp [hk1, hk2, this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h2 : (c : ℕ) = i + 1
    · rw [Finset.sum_eq_add (⟨i, hi0⟩ : Fin n) ⟨i + 1, hi⟩ hne]
      · simp [rotAt, hi, h2]
        ring
      · intro k _ hk
        simp only [rotAt, Matrix.of_apply, hi, ↓reduceIte, h2]
        have hk1 : (k : ℕ) ≠ i := fun e => hk.1 (Fin.ext e)
        have hk2 : (k : ℕ) ≠ i + 1 := fun e => hk.2 (Fin.ext e)
        have : k ≠ c := fun e => hk2 (by rw [e]; exact h2)
        simp [hk1, hk2, this]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single c]
      · simp [rotAt, hi, h1, h2]
      · intro k _ hk
        simp only [rotAt, Matrix.of_apply, hi, ↓reduceIte]
        by_cases hk1 : (k : ℕ) = i
        · simp [hk1, h1, h2, hk]
        · by_cases hk2 : (k : ℕ) = i + 1
          · simp [hk2, h1, h2, hk]
          · simp [hk1, hk2, hk]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- `rotAt` is the identity when `i + 1 ≥ n`.
Proof: routine (unfold). -/
theorem rotAt_of_ge (i : ℕ) (hi : ¬ i + 1 < n) (cs sn : ℝ) : rotAt n i cs sn = 1 := by
  ext r c
  simp [rotAt, hi, Matrix.one_apply]

/-- Row `i` of `G = rotAt n i cs sn`: `cs` at column `i`, `-sn` at column `i + 1`, `0` elsewhere.
Proof: routine (unfold). -/
theorem rotAt_row_fst (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ) (c : Fin n) :
    rotAt n i cs sn ⟨i, by omega⟩ c =
      if (c : ℕ) = i then cs else if (c : ℕ) = i + 1 then -sn else 0 := by
  by_cases h1 : (c : ℕ) = i
  · simp [rotAt, hi, h1]
  · by_cases h2 : (c : ℕ) = i + 1
    · simp [rotAt, hi, h2]
    · have : (⟨i, by omega⟩ : Fin n) ≠ c := fun e => h1 (by rw [← e])
      simp [rotAt, hi, h1, h2, this]

/-- Row `i + 1` of `G = rotAt n i cs sn`: `sn` at column `i`, `cs` at column `i + 1`, `0`
elsewhere.
Proof: routine (unfold). -/
theorem rotAt_row_snd (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ) (c : Fin n) :
    rotAt n i cs sn ⟨i + 1, hi⟩ c =
      if (c : ℕ) = i then sn else if (c : ℕ) = i + 1 then cs else 0 := by
  by_cases h1 : (c : ℕ) = i
  · simp [rotAt, hi, h1]
  · by_cases h2 : (c : ℕ) = i + 1
    · simp [rotAt, hi, h2]
    · have : (⟨i + 1, hi⟩ : Fin n) ≠ c := fun e => h2 (by rw [← e])
      simp [rotAt, hi, h1, h2, this]

/-- The other rows of `G = rotAt n i cs sn` are those of the identity.
Proof: routine (unfold). -/
theorem rotAt_row_other (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ) (r c : Fin n) (h1 : (r : ℕ) ≠ i)
    (h2 : (r : ℕ) ≠ i + 1) : rotAt n i cs sn r c = if r = c then 1 else 0 := by
  simp [rotAt, hi, h1, h2]

/-- The rotation is orthogonal when `cs² + sn² = 1`: `Gᵀ G = 1` and `G Gᵀ = 1`.
Proof: routine (`rotAt_transpose_mul_apply` and the rows of `G`, `cs² + sn² = 1`;
`Matrix.mul_eq_one_comm_of_equiv` for the other order). -/
theorem rotAt_orthogonal (i : ℕ) (cs sn : ℝ) (h : cs ^ 2 + sn ^ 2 = 1) :
    (rotAt n i cs sn)ᵀ * rotAt n i cs sn = 1 ∧ rotAt n i cs sn * (rotAt n i cs sn)ᵀ = 1 := by
  have h1 : (rotAt n i cs sn)ᵀ * rotAt n i cs sn = 1 := by
    by_cases hi : i + 1 < n
    · ext r c
      rw [rotAt_transpose_mul_apply i hi]
      by_cases hr1 : (r : ℕ) = i
      · simp only [hr1, ↓reduceIte, rotAt_row_fst i hi, rotAt_row_snd i hi, Matrix.one_apply]
        by_cases hc1 : (c : ℕ) = i
        · have : r = c := Fin.ext (by omega)
          simp [hc1, this]
          nlinarith
        · by_cases hc2 : (c : ℕ) = i + 1
          · have : r ≠ c := fun e => by rw [e] at hr1; omega
            simp [hc2, this]
            ring
          · have : r ≠ c := fun e => by rw [e] at hr1; exact hc1 hr1
            simp [hc1, hc2, this]
      · by_cases hr2 : (r : ℕ) = i + 1
        · simp only [hr2, ↓reduceIte, rotAt_row_fst i hi, rotAt_row_snd i hi,
            Matrix.one_apply]
          by_cases hc1 : (c : ℕ) = i
          · have : r ≠ c := fun e => by rw [e] at hr2; omega
            simp [hc1, this]
            ring
          · by_cases hc2 : (c : ℕ) = i + 1
            · have : r = c := Fin.ext (by omega)
              simp [hc2, this]
              nlinarith
            · have : r ≠ c := fun e => by rw [e] at hr2; exact hc2 hr2
              simp [hc1, hc2, this]
        · simp only [hr1, hr2, ↓reduceIte, rotAt_row_other i hi cs sn r c hr1 hr2,
            Matrix.one_apply]
    · rw [rotAt_of_ge i hi]
      simp
  exact ⟨h1, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1⟩

/-! ### The Frobenius norm -/

/-- The squared Frobenius norm `Σᵢ Σⱼ Mᵢⱼ²` (Mathlib's Frobenius norm is a scoped instance, and
squares are written as sums, as for `QR`).
Proof: not applicable (definition). -/
noncomputable def frobSq (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- `frobSq` is nonnegative.
Proof: routine (sum of squares). -/
theorem frobSq_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `frobSq M = trace (Mᵀ M)`.
Proof: routine (`Matrix.trace`, `Matrix.mul_apply`, swapping the sums). -/
theorem frobSq_eq_trace (M : Matrix (Fin n) (Fin n) ℝ) : frobSq M = Matrix.trace (Mᵀ * M) := by
  unfold frobSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- The Frobenius norm is invariant under orthogonal similarity: `Pᵀ P = 1` gives
`frobSq (Pᵀ M P) = frobSq M`.
Proof: routine (`frobSq_eq_trace`, `trace_mul_comm`, and `P Pᵀ = 1`). -/
theorem frobSq_conj {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ * P = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) : frobSq (Pᵀ * M * P) = frobSq M := by
  have hP' : P * Pᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hP
  have h : (Pᵀ * M * P)ᵀ * (Pᵀ * M * P) = Pᵀ * (Mᵀ * M) * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Pᵀ, hP', Matrix.one_mul]
  rw [frobSq_eq_trace, frobSq_eq_trace, h, Matrix.trace_mul_cycle, hP', Matrix.one_mul]

/-- The Frobenius norm `√frobSq` satisfies the triangle inequality.
Proof: routine (`√frobSq M` is the Euclidean norm of the vector `(Mᵢⱼ)` in
`EuclideanSpace ℝ (Fin n × Fin n)`, `norm_add_le`). -/
theorem sqrt_frobSq_add_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (frobSq (M + N)) ≤ Real.sqrt (frobSq M) + Real.sqrt (frobSq N) := by
  let v : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  have hv : ∀ M, Real.sqrt (frobSq M) = ‖v M‖ := by
    intro M
    rw [← Real.sqrt_sq (norm_nonneg (v M)), EuclideanSpace.real_norm_sq_eq]
    congr 1
    unfold frobSq
    rw [Fintype.sum_prod_type]
  rw [hv, hv, hv]
  have : v (M + N) = v M + v N := rfl
  rw [this]
  exact norm_add_le _ _

/-- `frobSq (-M) = frobSq M`.
Proof: routine (`neg_sq`). -/
theorem frobSq_neg (M : Matrix (Fin n) (Fin n) ℝ) : frobSq (-M) = frobSq M := by
  simp [frobSq]

/-- The Frobenius norm of a difference: `√frobSq (M - N) ≤ √frobSq M + √frobSq N`.
Proof: routine (`sqrt_frobSq_add_le`, `frobSq_neg`). -/
theorem sqrt_frobSq_sub_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (frobSq (M - N)) ≤ Real.sqrt (frobSq M) + Real.sqrt (frobSq N) := by
  rw [sub_eq_add_neg]
  have := sqrt_frobSq_add_le M (-N)
  rwa [frobSq_neg] at this

/-- `frobSq M = 0` exactly when `M = 0`.
Proof: routine (a sum of squares vanishes iff every term does). -/
theorem frobSq_eq_zero_iff (M : Matrix (Fin n) (Fin n) ℝ) : frobSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j))).mp h i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M i j))).mp h1 j
      (Finset.mem_univ _)
    simpa using h2
  · rintro rfl
    simp [frobSq]

/-- Two diagonal entries are bounded by the Frobenius norm: `|M p p| + |M q q| ≤ √2 √frobSq M`
for `p ≠ q`.
Proof: routine (`M p p² + M q q² ≤ frobSq M` as two terms of the sum, and
`(|a| + |b|)² ≤ 2 (a² + b²)`). -/
theorem abs_add_abs_diag_le (M : Matrix (Fin n) (Fin n) ℝ) {p q : Fin n} (hpq : p ≠ q) :
    |M p p| + |M q q| ≤ Real.sqrt 2 * Real.sqrt (frobSq M) := by
  have hrow : ∀ r : Fin n, 0 ≤ ∑ c, M r c ^ 2 := fun r => Finset.sum_nonneg fun c _ => sq_nonneg _
  have h1 : ∑ r ∈ ({p, q} : Finset (Fin n)), ∑ c, M r c ^ 2 ≤ frobSq M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hrow r)
  rw [Finset.sum_pair hpq] at h1
  have h2 : M p p ^ 2 ≤ ∑ c, M p c ^ 2 :=
    Finset.single_le_sum (f := fun c => M p c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h3 : M q q ^ 2 ≤ ∑ c, M q c ^ 2 :=
    Finset.single_le_sum (f := fun c => M q c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hab : |M p p| + |M q q| ≤ Real.sqrt (2 * (M p p ^ 2 + M q q ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_abs (M p p), sq_abs (M q q), sq_nonneg (|M p p| - |M q q|)]
  calc |M p p| + |M q q| ≤ Real.sqrt (2 * (M p p ^ 2 + M q q ^ 2)) := hab
    _ = Real.sqrt 2 * Real.sqrt (M p p ^ 2 + M q q ^ 2) := Real.sqrt_mul (by norm_num) _
    _ ≤ Real.sqrt 2 * Real.sqrt (frobSq M) := by
      gcongr
      linarith

/-! ### Entries of `Gᵀ T G` -/

section Entries

variable (T : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (cs sn : ℝ)

/-- The `2 × 2` block of `T` on the rows and columns `i, i + 1`.
Proof: not applicable (definition). -/
noncomputable def blockOf (hi : i + 1 < n) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![T ⟨i, by omega⟩ ⟨i, by omega⟩, T ⟨i, by omega⟩ ⟨i + 1, hi⟩;
    T ⟨i + 1, hi⟩ ⟨i, by omega⟩, T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩]

/-- The `2 × 2` rotation `[[cs, -sn], [sn, cs]]`.
Proof: not applicable (definition). -/
def rot2 : Matrix (Fin 2) (Fin 2) ℝ := !![cs, -sn; sn, cs]

/-- Inside the block, `Gᵀ T G` is the `2 × 2` product `Gᵀ B G` of the block `B` of `T`.
Proof: routine (`rotAt_transpose_mul_apply` and `mul_rotAt_apply` on the four entries). -/
theorem blockOf_rotConj (hi : i + 1 < n) :
    blockOf ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) i hi =
      (rot2 cs sn)ᵀ * blockOf T i hi * rot2 cs sn := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [blockOf, rot2, mul_rotAt_apply i hi, rotAt_transpose_mul_apply i hi,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Outside the block, `Gᵀ T G` is `T`: for rows and columns other than `i, i + 1`.
Proof: routine (`rotAt_transpose_mul_apply`, `mul_rotAt_apply`). -/
theorem rotConj_apply_outside (hi : i + 1 < n) (r c : Fin n) (hr1 : (r : ℕ) ≠ i) (hr2 : (r : ℕ) ≠ i + 1)
    (hc1 : (c : ℕ) ≠ i) (hc2 : (c : ℕ) ≠ i + 1) :
    ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) r c = T r c := by
  simp only [mul_rotAt_apply i hi, rotAt_transpose_mul_apply i hi, hc1, hc2, hr1, hr2,
    ↓reduceIte]

end Entries

/-! ### Upper Hessenberg matrices stay upper Hessenberg -/

section Hessenberg

variable {T : Matrix (Fin n) (Fin n) ℝ} {i : ℕ}

/-- A rotation at `i, i + 1` keeps an upper Hessenberg matrix upper Hessenberg, provided
`T[i, i-1] = 0` (if `i > 0`) and `T[i+2, i+1] = 0` (if `i + 2 < n`).
Proof: routine (the entries `(r, c)` of `Gᵀ T G` with `r > c + 1` combine entries `(r', c')`
of `T` with `r' ≥ r` or `r' ∈ {i, i + 1}` and likewise for columns; each is below the first
subdiagonal or one of the two entries assumed zero). -/
theorem rotConj_isUpperHessenberg (hT : IsUpperHessenberg T)
    (hL : ∀ r c : Fin n, (r : ℕ) = i → (c : ℕ) + 1 = i → T r c = 0)
    (hR : ∀ r c : Fin n, (r : ℕ) = i + 2 → (c : ℕ) = i + 1 → T r c = 0) (cs sn : ℝ) :
    IsUpperHessenberg ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) := by
  by_cases hi : i + 1 < n
  · intro r c hrc
    have hi0 : i < n := by omega
    have hT0 : ∀ r c : Fin n, (c : ℕ) + 1 < r → T r c = 0 := hT
    simp only [mul_rotAt_apply i hi, rotAt_transpose_mul_apply i hi]
    by_cases hc1 : (c : ℕ) = i
    · have hr : i + 2 ≤ (r : ℕ) := by omega
      have e1 : (r : ℕ) ≠ i := by omega
      have e2 : (r : ℕ) ≠ i + 1 := by omega
      have h1 : T r ⟨i, hi0⟩ = 0 := hT0 _ _ (by simp; omega)
      have h2 : T r ⟨i + 1, hi⟩ = 0 := by
        by_cases hr2 : (r : ℕ) = i + 2
        · exact hR r _ hr2 rfl
        · exact hT0 _ _ (by simp; omega)
      simp only [eq_true hc1, e1, e2, h1, h2, ↓reduceIte]
      ring
    · by_cases hc2 : (c : ℕ) = i + 1
      · have hr : i + 3 ≤ (r : ℕ) := by omega
        have e1 : (r : ℕ) ≠ i := by omega
        have e2 : (r : ℕ) ≠ i + 1 := by omega
        have h1 : T r ⟨i, hi0⟩ = 0 := hT0 _ _ (by simp; omega)
        have h2 : T r ⟨i + 1, hi⟩ = 0 := hT0 _ _ (by simp; omega)
        simp only [hc1, eq_true hc2, e1, e2, h1, h2, ↓reduceIte]
        ring
      · by_cases hr1 : (r : ℕ) = i
        · have h1' : T ⟨i, hi0⟩ c = 0 := by
            by_cases hcc : (c : ℕ) + 1 = i
            · exact hL _ _ rfl hcc
            · exact hT0 _ _ (by simp; omega)
          have h2 : T ⟨i + 1, hi⟩ c = 0 := hT0 _ _ (by simp; omega)
          simp only [hc1, hc2, eq_true hr1, h1', h2, ↓reduceIte]
          ring
        · by_cases hr2 : (r : ℕ) = i + 1
          · have h1' : T ⟨i, hi0⟩ c = 0 := by
              by_cases hcc : (c : ℕ) + 1 = i
              · exact hL _ _ rfl hcc
              · exact hT0 _ _ (by simp; omega)
            have h2 : T ⟨i + 1, hi⟩ c = 0 := hT0 _ _ (by simp; omega)
            simp only [hc1, hc2, hr1, eq_true hr2, h1', h2, ↓reduceIte]
            ring
          · simp only [hc1, hc2, hr1, hr2, ↓reduceIte]
            exact hT0 r c hrc
  · rw [rotAt_of_ge i hi]
    simpa using hT

/-- The entry `(i, i-1)` stays `0`.
Proof: routine (it combines `T[i, i-1] = 0` and `T[i+1, i-1] = 0`). -/
theorem rotConj_zero_left (hT : IsUpperHessenberg T)
    (hL : ∀ r c : Fin n, (r : ℕ) = i → (c : ℕ) + 1 = i → T r c = 0) (cs sn : ℝ)
    (r c : Fin n) (hr : (r : ℕ) = i) (hc : (c : ℕ) + 1 = i) :
    ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) r c = 0 := by
  by_cases hi : i + 1 < n
  · simp only [mul_rotAt_apply i hi, rotAt_transpose_mul_apply i hi]
    have e1 : (c : ℕ) ≠ i := by omega
    have e2 : (c : ℕ) ≠ i + 1 := by omega
    have h1 : T ⟨i, by omega⟩ c = 0 := hL _ _ rfl hc
    have h2 : T ⟨i + 1, hi⟩ c = 0 := hT _ _ (by simp; omega)
    simp only [e1, e2, eq_true hr, h1, h2, ↓reduceIte]
    ring
  · rw [rotAt_of_ge i hi]
    simpa using hL r c hr hc

/-- The entry `(i+2, i+1)` stays `0`.
Proof: routine (it combines `T[i+2, i] = 0` and `T[i+2, i+1] = 0`). -/
theorem rotConj_zero_right (hT : IsUpperHessenberg T)
    (hR : ∀ r c : Fin n, (r : ℕ) = i + 2 → (c : ℕ) = i + 1 → T r c = 0) (cs sn : ℝ)
    (r c : Fin n) (hr : (r : ℕ) = i + 2) (hc : (c : ℕ) = i + 1) :
    ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) r c = 0 := by
  by_cases hi : i + 1 < n
  · simp only [mul_rotAt_apply i hi, rotAt_transpose_mul_apply i hi]
    have e1 : (c : ℕ) ≠ i := by omega
    have e2 : (r : ℕ) ≠ i := by omega
    have e3 : (r : ℕ) ≠ i + 1 := by omega
    have h1 : T r ⟨i, by omega⟩ = 0 := hT _ _ (by simp; omega)
    have h2 : T r ⟨i + 1, hi⟩ = 0 := hR r _ hr rfl
    simp only [e1, eq_true hc, e2, e3, h1, h2, ↓reduceIte]
    ring
  · rw [rotAt_of_ge i hi]
    simpa using hR r c hr hc

/-- Every other subdiagonal entry `(c + 1, c)`, `c ∉ {i - 1, i, i + 1}`, is unchanged.
Proof: routine (`rotConj_apply_outside`: neither `c + 1` nor `c` is `i` or `i + 1`). -/
theorem rotConj_subdiag_unchanged (cs sn : ℝ) (r c : Fin n) (hrc : (r : ℕ) = c + 1)
    (h1 : (c : ℕ) + 1 ≠ i) (h2 : (c : ℕ) ≠ i) (h3 : (c : ℕ) ≠ i + 1) :
    ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) r c = T r c := by
  by_cases hi : i + 1 < n
  · exact rotConj_apply_outside T i cs sn hi r c (by omega) (by omega) h2 h3
  · rw [rotAt_of_ge i hi]
    simp

end Hessenberg

/-! ### The `2 × 2` standardization `lanv2` -/

/-- The scaled radius `m √((x / m)² + (y / m)²)` with `m = max (|x|, |y|)`, which the Impl uses
for the radius of `givens` and for `τ` of `lanv2`, so that `x²` and `y²` cannot overflow.
Proof: not applicable (definition). -/
noncomputable def scaledNorm (x y : ℝ) : ℝ :=
  max |x| |y| * Real.sqrt ((x / max |x| |y|) ^ 2 + (y / max |x| |y|) ^ 2)

/-- The Givens rotation `(c, s) = (a / r, b / r)` of `(a, b)` with the scaled radius `r`, and
`(1, 0)` for `a = b = 0` (the Impl's `givens` at `ℝ`).
Proof: not applicable (definition). -/
noncomputable def givensT (a b : ℝ) : ℝ × ℝ :=
  if max |a| |b| = 0 then (1, 0) else (a / scaledNorm a b, b / scaledNorm a b)

/-- For `m > 0` the scaling does not change the radius: `scaledNorm x y = √(x² + y²)`.
Proof: routine (`m = √(m²)`, `Real.sqrt_sq`; as `Spec.LinearAlgebra.scaled_radius`). -/
theorem scaledNorm_eq (x y : ℝ) (hm : 0 < max |x| |y|) :
    scaledNorm x y = Real.sqrt (x ^ 2 + y ^ 2) := by
  unfold scaledNorm
  set m := max |x| |y|
  have h : m ^ 2 * ((x / m) ^ 2 + (y / m) ^ 2) = x ^ 2 + y ^ 2 := by
    field_simp
  rw [← h, Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]

/-- `rotAt` with `cs = 1`, `sn = 0` is the identity.
Proof: routine (entrywise). -/
theorem rotAt_one_zero (i : ℕ) : rotAt n i 1 0 = 1 := by
  by_cases hi : i + 1 < n
  · ext r c
    simp only [rotAt, hi, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, neg_zero]
    by_cases h1 : (r : ℕ) = i ∧ (c : ℕ) = i
    · have : r = c := Fin.ext (by omega)
      simp [h1, this]
    · by_cases h2 : (r : ℕ) = i + 1 ∧ (c : ℕ) = i + 1
      · have : r = c := Fin.ext (by omega)
        simp [h2, this]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : (r : ℕ) = i ∧ (c : ℕ) = i + 1
        · have : r ≠ c := fun e => by rw [e] at h3; omega
          simp [h3, this]
        · by_cases h4 : (r : ℕ) = i + 1 ∧ (c : ℕ) = i
          · have : r ≠ c := fun e => by rw [e] at h4; omega
            simp [h4, this]
          · simp [h3, h4]
  · exact rotAt_of_ge i hi 1 0

section Entries2

variable (T : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ)

/-- The entries of the block of `Gᵀ T G`.
Proof: routine (`blockOf_rotConj`, the `2 × 2` product). -/
theorem rotConj_entries :
    ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i, by omega⟩ ⟨i, by omega⟩ =
        (cs * T ⟨i, by omega⟩ ⟨i, by omega⟩ + sn * T ⟨i + 1, hi⟩ ⟨i, by omega⟩) * cs +
          (cs * T ⟨i, by omega⟩ ⟨i + 1, hi⟩ + sn * T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) * sn ∧
      ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i, by omega⟩ =
        (-sn * T ⟨i, by omega⟩ ⟨i, by omega⟩ + cs * T ⟨i + 1, hi⟩ ⟨i, by omega⟩) * cs +
          (-sn * T ⟨i, by omega⟩ ⟨i + 1, hi⟩ + cs * T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) * sn ∧
      ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ =
        -(-sn * T ⟨i, by omega⟩ ⟨i, by omega⟩ + cs * T ⟨i + 1, hi⟩ ⟨i, by omega⟩) * sn +
          (-sn * T ⟨i, by omega⟩ ⟨i + 1, hi⟩ + cs * T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) * cs := by
  have h := blockOf_rotConj T i cs sn hi
  generalize (rotAt n i cs sn)ᵀ * T * rotAt n i cs sn = X at h ⊢
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [blockOf, rot2, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10 h11
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination h10
  · linear_combination h11

end Entries2

/-- The discriminant `δ = ((a - d) / 2)² + b c` of the block `[[a, b], [c, d]]` of `T` on the rows
and columns `i, i + 1`: negative for a complex pair.
Proof: not applicable (definition). -/
noncomputable def blockDisc (T : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < n) : ℝ :=
  let p := (T ⟨i, by omega⟩ ⟨i, by omega⟩ - T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2
  p ^ 2 + T ⟨i, by omega⟩ ⟨i + 1, hi⟩ * T ⟨i + 1, hi⟩ ⟨i, by omega⟩

/-- The Theory mirror of `Impl.LinearAlgebra.Schur.lanv2` at `ℝ`, on the matrices `T` and `Q` and
the rows and columns `i, i + 1`, formula by formula. With the block `[[a, b], [c, d]]`,
`p = (a - d) / 2` and `δ = blockDisc T i`:
* `δ < 0` and `a = d`: nothing changes;
* `δ < 0`, `a ≠ d`: `σ = b + c`, `τ = scaledNorm σ (a - d)`, `cs = √((1 + |σ| / τ) / 2)`,
  `sn = p / (τ cs)` for `σ < 0` and `-(p / (τ cs))` otherwise, `G = rotAt n i cs sn`, `T₁ = Gᵀ T G`,
  then both diagonal entries of the block of `T₁` are written as their mean, and `Q ← Q G`;
* `δ ≥ 0`: `z = p + sign(p) √δ`, `(cs, sn) = givensT z c`, `G = rotAt n i cs sn`, `T₁ = Gᵀ T G`,
  then the entry `(i + 1, i)` is written `0`, and `Q ← Q G`.
Proof: not applicable (definition). -/
noncomputable def lanv2T (T Q : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < n) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let i0 : Fin n := ⟨i, by omega⟩
  let i1 : Fin n := ⟨i + 1, hi⟩
  let a : ℝ := T i0 i0
  let b : ℝ := T i0 i1
  let c : ℝ := T i1 i0
  let d : ℝ := T i1 i1
  let p : ℝ := (a - d) / 2
  if blockDisc T i hi < 0 then
    if a = d then (T, Q)
    else
      let σ : ℝ := b + c
      let τ : ℝ := scaledNorm σ (a - d)
      let cs : ℝ := Real.sqrt ((1 + |σ| / τ) / 2)
      let sn : ℝ := if σ < 0 then p / (τ * cs) else -(p / (τ * cs))
      let G := rotAt n i cs sn
      let T₁ := Gᵀ * T * G
      let mid : ℝ := (T₁ i0 i0 + T₁ i1 i1) / 2
      (Matrix.of fun r s =>
        if (r = i0 ∧ s = i0) ∨ (r = i1 ∧ s = i1) then mid else T₁ r s, Q * G)
  else
    let w : ℝ := Real.sqrt (blockDisc T i hi)
    let z : ℝ := if p < 0 then p - w else p + w
    let g := givensT z c
    let G := rotAt n i g.1 g.2
    let T₁ := Gᵀ * T * G
    (Matrix.of fun r s => if r = i1 ∧ s = i0 then 0 else T₁ r s, Q * G)

/-- The real branch (`δ ≥ 0`, `c ≠ 0`): the rotation of `givensT z c`, `z = p + sign(p) √δ`, is
orthogonal, `lanv2T` is `(Gᵀ T G, Q G)`, and the rotated entry `(i + 1, i)` is exactly `0`
(so the write of `0` changes nothing).
Proof: routine (`(z, c)` is an eigenvector of the block for the eigenvalue `d + z`, since
`(z - p)² = δ` gives `z² - (a - d) z - b c = 0`; the entry is
`c (z² - (a - d) z - b c) / (z² + c²)`, by `rotConj_entries`; `scaledNorm_eq`). -/
theorem lanv2T_real (T Q : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < n)
    (hc : T ⟨i + 1, hi⟩ ⟨i, by omega⟩ ≠ 0) (hδ : ¬ blockDisc T i hi < 0) :
    ∃ cs sn : ℝ, cs ^ 2 + sn ^ 2 = 1 ∧
      lanv2T T Q i hi = ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn, Q * rotAt n i cs sn) ∧
      ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 0 := by
  have hδ0 : 0 ≤ blockDisc T i hi := not_lt.mp hδ
  have hi0 : i < n := by omega
  set a : ℝ := T ⟨i, hi0⟩ ⟨i, hi0⟩ with ha
  set b : ℝ := T ⟨i, hi0⟩ ⟨i + 1, hi⟩ with hb
  set c : ℝ := T ⟨i + 1, hi⟩ ⟨i, hi0⟩ with hcdef
  set d : ℝ := T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ with hd
  have hbd : blockDisc T i hi = ((a - d) / 2) ^ 2 + b * c := rfl
  set p : ℝ := (a - d) / 2 with hp
  set w : ℝ := Real.sqrt (blockDisc T i hi) with hw
  set z : ℝ := if p < 0 then p - w else p + w with hz
  have hw2 : w ^ 2 = p ^ 2 + b * c := by rw [hw, Real.sq_sqrt hδ0, hbd]
  have hz2 : z ^ 2 - (a - d) * z - b * c = 0 := by
    by_cases hp0 : p < 0
    · have : z = p - w := by simp [hz, hp0]
      rw [this]
      have : a - d = 2 * p := by rw [hp]; ring
      rw [this]; nlinarith [hw2]
    · have : z = p + w := by simp [hz, hp0]
      rw [this]
      have : a - d = 2 * p := by rw [hp]; ring
      rw [this]; nlinarith [hw2]
  have hmax : 0 < max |z| |c| := lt_of_lt_of_le (abs_pos.mpr hc) (le_max_right _ _)
  have hr : scaledNorm z c = Real.sqrt (z ^ 2 + c ^ 2) := scaledNorm_eq z c hmax
  have hcpos : 0 < z ^ 2 + c ^ 2 := by positivity
  have hrpos : 0 < Real.sqrt (z ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hcpos
  have hr2 : Real.sqrt (z ^ 2 + c ^ 2) ^ 2 = z ^ 2 + c ^ 2 := Real.sq_sqrt hcpos.le
  have hgiv : givensT z c = (z / Real.sqrt (z ^ 2 + c ^ 2), c / Real.sqrt (z ^ 2 + c ^ 2)) := by
    simp [givensT, hmax.ne', hr]
  have hent : ((rotAt n i (z / Real.sqrt (z ^ 2 + c ^ 2)) (c / Real.sqrt (z ^ 2 + c ^ 2)))ᵀ * T *
      rotAt n i (z / Real.sqrt (z ^ 2 + c ^ 2)) (c / Real.sqrt (z ^ 2 + c ^ 2)))
        ⟨i + 1, hi⟩ ⟨i, hi0⟩ = 0 := by
    rw [(rotConj_entries T i hi _ _).2.1]
    have hr0 : Real.sqrt (z ^ 2 + c ^ 2) ≠ 0 := hrpos.ne'
    field_simp
    linear_combination c * hz2
  refine ⟨z / Real.sqrt (z ^ 2 + c ^ 2), c / Real.sqrt (z ^ 2 + c ^ 2), ?_, ?_, hent⟩
  · have hr0 : Real.sqrt (z ^ 2 + c ^ 2) ≠ 0 := hrpos.ne'
    field_simp
    linarith
  · unfold lanv2T
    simp only [hδ, ↓reduceIte]
    show (Matrix.of fun r s => if r = (⟨i + 1, hi⟩ : Fin n) ∧ s = (⟨i, hi0⟩ : Fin n) then 0 else
        ((rotAt n i (givensT z c).1 (givensT z c).2)ᵀ * T * rotAt n i (givensT z c).1
          (givensT z c).2) r s, Q * rotAt n i (givensT z c).1 (givensT z c).2) = _
    rw [hgiv]
    refine Prod.ext ?_ rfl
    ext r s
    simp only [Matrix.of_apply]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact hent.symm
    · rfl

/-- The complex branch (`δ < 0`): `lanv2T` is `(Gᵀ T G, Q G)` for a rotation with `cs² + sn² = 1`,
and the rotated diagonal entries of the block are equal (so the write of their mean changes
nothing). For `a = d` the rotation is the identity.
Proof: routine. With `e = a - d ≠ 0`, `σ = b + c`, `τ = √(σ² + e²) > 0` and `cs² = (1 + |σ| / τ) / 2`,
`sn² = (e / 2)² / (τ cs)²` gives `cs² + sn² = 1` and `cs² - sn² = |σ| / τ`, `2 cs sn = ∓ e / τ`
for `σ < 0`, `σ ≥ 0`; the difference of the diagonal entries is
`(cs² - sn²) e + 2 cs sn σ = e (|σ| ∓ σ) / τ = 0`. -/
theorem lanv2T_complex (T Q : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < n)
    (hδ : blockDisc T i hi < 0) :
    ∃ cs sn : ℝ, cs ^ 2 + sn ^ 2 = 1 ∧
      lanv2T T Q i hi = ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn, Q * rotAt n i cs sn) ∧
      ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i, by omega⟩ ⟨i, by omega⟩ =
        ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ := by
  have hi0 : i < n := by omega
  set a : ℝ := T ⟨i, hi0⟩ ⟨i, hi0⟩ with ha
  set b : ℝ := T ⟨i, hi0⟩ ⟨i + 1, hi⟩ with hb
  set c : ℝ := T ⟨i + 1, hi⟩ ⟨i, hi0⟩ with hcdef
  set d : ℝ := T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ with hd
  by_cases had : a = d
  · refine ⟨1, 0, by norm_num, ?_, ?_⟩
    · unfold lanv2T
      simp only [hδ, ↓reduceIte]
      show (if a = d then (T, Q) else _) = _
      simp only [eq_true had, ↓reduceIte, rotAt_one_zero]
      simp
    · rw [rotAt_one_zero]
      simpa using had
  · set p : ℝ := (a - d) / 2 with hp
    set σ : ℝ := b + c with hσ
    set e : ℝ := a - d with he
    have he0 : e ≠ 0 := sub_ne_zero.mpr had
    have hmax : 0 < max |σ| |e| := lt_of_lt_of_le (abs_pos.mpr he0) (le_max_right _ _)
    have hτ : scaledNorm σ e = Real.sqrt (σ ^ 2 + e ^ 2) := scaledNorm_eq σ e hmax
    set τ : ℝ := scaledNorm σ e with hτdef
    have hτpos : 0 < τ := by
      rw [hτ]; exact Real.sqrt_pos.mpr (by positivity)
    have hτ2 : τ ^ 2 = σ ^ 2 + e ^ 2 := by
      rw [hτ]; exact Real.sq_sqrt (by positivity)
    set s : ℝ := |σ| with hs
    have hs0 : 0 ≤ s := abs_nonneg σ
    have hs2 : s ^ 2 = σ ^ 2 := sq_abs σ
    have hC : 0 < (1 + s / τ) / 2 := by positivity
    set cs : ℝ := Real.sqrt ((1 + s / τ) / 2) with hcs
    have hcspos : 0 < cs := Real.sqrt_pos.mpr hC
    have hcs2 : cs ^ 2 = (1 + s / τ) / 2 := Real.sq_sqrt hC.le
    set sn : ℝ := if σ < 0 then p / (τ * cs) else -(p / (τ * cs)) with hsn
    have hsn2 : sn ^ 2 = p ^ 2 / (τ ^ 2 * cs ^ 2) := by
      by_cases hσ0 : σ < 0
      · simp [hsn, hσ0, div_pow, mul_pow]
      · simp [hsn, hσ0, div_pow, mul_pow]
    have hp2 : p = e / 2 := rfl
    have h1 : cs ^ 2 + sn ^ 2 = 1 := by
      rw [hsn2, hcs2, hp2]
      field_simp
      nlinarith [hτ2, hs2]
    have hcssn : cs * sn = if σ < 0 then e / (2 * τ) else -(e / (2 * τ)) := by
      by_cases hσ0 : σ < 0
      · simp only [hsn, hσ0, ↓reduceIte, hp2]
        field_simp
      · simp only [hsn, hσ0, ↓reduceIte, hp2]
        field_simp
    have hdiff : cs ^ 2 - sn ^ 2 = s / τ := by
      have : sn ^ 2 = 1 - cs ^ 2 := by linarith
      rw [this, hcs2]; ring
    have hdiag : ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i, hi0⟩ ⟨i, hi0⟩ =
        ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ := by
      obtain ⟨e00, -, e11⟩ := rotConj_entries T i hi cs sn
      rw [e00, e11]
      have hrw : (cs * a + sn * c) * cs + (cs * b + sn * d) * sn -
          (-(-sn * a + cs * c) * sn + (-sn * b + cs * d) * cs) =
          (cs ^ 2 - sn ^ 2) * e + 2 * (cs * sn) * σ := by
        rw [he, hσ]; ring
      have : (cs * a + sn * c) * cs + (cs * b + sn * d) * sn =
          (-(-sn * a + cs * c) * sn + (-sn * b + cs * d) * cs) := by
        have h0 : (cs ^ 2 - sn ^ 2) * e + 2 * (cs * sn) * σ = 0 := by
          rw [hdiff, hcssn]
          by_cases hσ0 : σ < 0
          · have : s = -σ := by rw [hs]; exact abs_of_neg hσ0
            simp only [hσ0, ↓reduceIte, this]
            field_simp
            ring
          · have : s = σ := by rw [hs]; exact abs_of_nonneg (not_lt.mp hσ0)
            simp only [hσ0, ↓reduceIte, this]
            field_simp
            ring
        linarith
      exact this
    refine ⟨cs, sn, h1, ?_, hdiag⟩
    unfold lanv2T
    simp only [hδ, ↓reduceIte]
    show (if a = d then (T, Q) else _) = _
    simp only [eq_false had, ↓reduceIte]
    refine Prod.ext ?_ rfl
    ext r s'
    simp only [Matrix.of_apply]
    by_cases h : (r = (⟨i, hi0⟩ : Fin n) ∧ s' = (⟨i, hi0⟩ : Fin n)) ∨
        (r = (⟨i + 1, hi⟩ : Fin n) ∧ s' = (⟨i + 1, hi⟩ : Fin n))
    · simp only [eq_true h, ↓reduceIte]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2
        show (((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i, hi0⟩ ⟨i, hi0⟩ +
          ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2 =
          ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i, hi0⟩ ⟨i, hi0⟩
        rw [← hdiag]; ring
      · subst h1 h2
        show (((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i, hi0⟩ ⟨i, hi0⟩ +
          ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2 =
          ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩
        rw [hdiag]; ring
    · simp only [eq_false h, ↓reduceIte]
      rfl

/-- `lanv2T` is an orthogonal similarity: for a block with `T[i+1, i] ≠ 0`, `lanv2T T Q i` is
`(Gᵀ T G, Q G)` for an orthogonal `G = rotAt n i cs sn`, and `T[i+1, i] = 0` afterwards when the
eigenvalues are real (`δ ≥ 0`); for `δ < 0` the diagonal entries of the block are equal.
Proof: routine (`lanv2T_real`, `lanv2T_complex`, `rotAt_orthogonal`). -/
theorem lanv2T_eq_conj (T Q : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (hi : i + 1 < n)
    (hc : T ⟨i + 1, hi⟩ ⟨i, by omega⟩ ≠ 0) :
    ∃ cs sn : ℝ, (rotAt n i cs sn)ᵀ * rotAt n i cs sn = 1 ∧
      rotAt n i cs sn * (rotAt n i cs sn)ᵀ = 1 ∧
      lanv2T T Q i hi = ((rotAt n i cs sn)ᵀ * T * rotAt n i cs sn, Q * rotAt n i cs sn) ∧
      (¬ blockDisc T i hi < 0 →
        (lanv2T T Q i hi).1 ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 0) ∧
      (blockDisc T i hi < 0 →
        (lanv2T T Q i hi).1 ⟨i, by omega⟩ ⟨i, by omega⟩ =
          (lanv2T T Q i hi).1 ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) := by
  by_cases hδ : blockDisc T i hi < 0
  · obtain ⟨cs, sn, h1, h2, h3⟩ := lanv2T_complex T Q i hi hδ
    obtain ⟨o1, o2⟩ := rotAt_orthogonal (n := n) i cs sn h1
    refine ⟨cs, sn, o1, o2, h2, fun h => absurd hδ h, fun _ => ?_⟩
    rw [h2]
    exact h3
  · obtain ⟨cs, sn, h1, h2, h3⟩ := lanv2T_real T Q i hi hc hδ
    obtain ⟨o1, o2⟩ := rotAt_orthogonal (n := n) i cs sn h1
    refine ⟨cs, sn, o1, o2, h2, fun _ => ?_, fun h => absurd h hδ⟩
    rw [h2]
    exact h3
