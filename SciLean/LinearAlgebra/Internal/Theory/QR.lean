/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Householder
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Theory: Householder QR (LAPACK `dlarfg` / `dgeqr2` conventions)

## The Householder vector of one column

The exact-arithmetic column step of `Impl.LinearAlgebra.QR`, on one column `x : Fin m → ℝ` with
pivot `j`. With `α = x j` and `s = belowSq x j = Σ_{i>j} x i²`:
* if `s = 0` nothing changes: `τ = 0`, `v = (0, …, 0, 1, x_{j+1}, …)` (whose tail is zero) and the
  new diagonal value is `α`;
* otherwise `β = -sign(α) √(α² + s)` (`β = -√…` for `α ≥ 0`), `τ = (β - α) / β`,
  `v i = x i / (α - β)` for `i > j` and `v j = 1`, and the new diagonal value is `β`.

`reflector_house_mulVec`: the reflector `1 - τ v vᵀ` maps `x` to `(x₀, …, x_{j-1}, β, 0, …, 0)`.
`houseTau_orth`: `τ = 0` or `τ vᵀ v = 2`, so the reflector is orthogonal
(`Householder.reflector_orthogonal`). Squares are written as sums or `⬝ᵥ`, never with the norm of
`Fin m → ℝ` (the sup norm).

## The column loop as a recurrence

The column loop of `Impl.LinearAlgebra.QR.factor` acts on a packed matrix
`M : Matrix (Fin m) (Fin n) ℝ` (`R` on and above the diagonal, the Householder vectors below it,
their leading `1` implicit) and the scalars `τ : Fin n → ℝ`. `packedVec M j` is the vector `vⱼ`
stored in column `j`, `reflAt M τ j = 1 - τⱼ vⱼ vⱼᵀ` its reflector `Hⱼ`, and
`qAcc M τ k = H₀ ⋯ Hₖ₋₁` (`qAcc_transpose`: its transpose is the reversed product `qAccT`, what
`applyQT` computes; `qTail` builds it from the right as `applyQ` does, `qTail_self`). `qrStep` is
the Impl's column step formula by formula, `qrLoop` runs it over the columns `0, …, k-1`.
`rPart k M` is `M` with the stored vectors of the columns `< k` replaced by `0`, and `upper M` is
`M` with everything below the diagonal set to `0`.

`Inv A k M τ` is the invariant after `k` columns: `A = qAcc M τ k * rPart k M`, every reflector
`Hⱼ` with `j < k` is orthogonal (`τⱼ = 0` or `τⱼ vⱼᵀ vⱼ = 2`), and `τⱼ = 0` for `j ≥ k`.
`inv_zero` starts it, `inv_step` takes one column (`Hₖ Hₖ = 1` and
`rPart (k + 1) M' = Hₖ * rPart k M`), `qrLoop_inv` runs the loop, `qAcc_orthogonal` gives
`Qᵀ Q = Q Qᵀ = 1`, and `inv_final` reads off `A = Q * upper M` at `k = min m n` (and, for
`n ≤ m`, the thin form `(Q E) R = A` with `E = idCols m n` and `R = rTop`). `exists_qr`: every
`A` with `n ≤ m` is `Q R` with `Qᵀ Q = 1` and `R` upper triangular (Mathlib has no QR).
Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.QR

open SciLean.Theory.LinearAlgebra.Householder Matrix

variable {m : ℕ}

/-- The squared norm of the part of `x` below the pivot `j`: `Σ_{i>j} x i²`.
Proof: not applicable (definition). -/
noncomputable def belowSq (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, if j < i then x i ^ 2 else 0

/-- The new diagonal value `β = -sign(α) √(α² + s)` of the Householder step (`dlarfg`: `-√…` for
`α ≥ 0`, `+√…` for `α < 0`), with `α = x j` and `s = belowSq x j`.
Proof: not applicable (definition). -/
noncomputable def houseBeta (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if x j < 0 then Real.sqrt (x j ^ 2 + belowSq x j) else -Real.sqrt (x j ^ 2 + belowSq x j)

/-- The reflector scalar `τ = (β - α) / β`, and `0` when the column is already zero below the
pivot.
Proof: not applicable (definition). -/
noncomputable def houseTau (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if belowSq x j = 0 then 0 else (houseBeta x j - x j) / houseBeta x j

/-- The Householder vector: `0` above the pivot, `1` at the pivot, and below it `x i / (α - β)`
(`x i` when the column is already zero below the pivot, where it is `0` anyway).
Proof: not applicable (definition). -/
noncomputable def houseVec (x : Fin m → ℝ) (j : Fin m) : Fin m → ℝ := fun i =>
  if i < j then 0 else if i = j then 1
  else if belowSq x j = 0 then x i else x i / (x j - houseBeta x j)

/-- The new value of the column at the pivot: `β`, or `x j` when the column is already zero below
the pivot.
Proof: not applicable (definition). -/
noncomputable def houseDiag (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if belowSq x j = 0 then x j else houseBeta x j

/-- `belowSq` is nonnegative.
Proof: routine (sum of squares). -/
theorem belowSq_nonneg (x : Fin m → ℝ) (j : Fin m) : 0 ≤ belowSq x j :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- `belowSq x j = 0` exactly when `x` is zero below the pivot.
Proof: routine (a sum of nonnegative terms vanishes iff each term does). -/
theorem belowSq_eq_zero_iff (x : Fin m → ℝ) (j : Fin m) :
    belowSq x j = 0 ↔ ∀ i, j < i → x i = 0 := by
  unfold belowSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> positivity)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  by_cases h : j < i <;> simp [h]

/-- `β² = α² + s`.
Proof: routine (`Real.sq_sqrt`, both signs). -/
theorem houseBeta_sq (x : Fin m → ℝ) (j : Fin m) :
    houseBeta x j ^ 2 = x j ^ 2 + belowSq x j := by
  have h : 0 ≤ x j ^ 2 + belowSq x j := add_nonneg (sq_nonneg _) (belowSq_nonneg x j)
  unfold houseBeta
  split_ifs
  · exact Real.sq_sqrt h
  · rw [neg_sq]; exact Real.sq_sqrt h

/-- `β ≠ 0` when the column is not zero below the pivot.
Proof: routine (`β² = α² + s > 0`). -/
theorem houseBeta_ne_zero {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    houseBeta x j ≠ 0 := by
  intro h
  have h1 := houseBeta_sq x j
  have h2 := lt_of_le_of_ne (belowSq_nonneg x j) (Ne.symm hs)
  rw [h] at h1
  nlinarith [sq_nonneg (x j)]

/-- `α - β ≠ 0` when the column is not zero below the pivot: `β` has the sign opposite to `α`.
Proof: routine (`α < 0 → β > 0`; `α ≥ 0 → β < 0`, since `√(α² + s) > 0`). -/
theorem sub_houseBeta_ne_zero {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    x j - houseBeta x j ≠ 0 := by
  have h2 := lt_of_le_of_ne (belowSq_nonneg x j) (Ne.symm hs)
  have hpos : 0 < Real.sqrt (x j ^ 2 + belowSq x j) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x j)])
  unfold houseBeta
  split_ifs with hα
  · linarith
  · have hα' : 0 ≤ x j := not_lt.mp hα
    linarith

/-- The algebra of one step: with `β² = α² + s`, `β ≠ 0`, `α ≠ β`,
`τ (1 + s / (α - β)²) = 2` and `τ (α + s / (α - β)) = α - β` for `τ = (β - α) / β`.
Proof: routine (`s = β² - α²`, `field_simp`). -/
theorem step_algebra (α β s : ℝ) (hβ : β ≠ 0) (hd : α - β ≠ 0) (h : β ^ 2 = α ^ 2 + s) :
    (β - α) / β * (1 + s / (α - β) ^ 2) = 2 ∧ (β - α) / β * (α + s / (α - β)) = α - β := by
  have hs : s = β ^ 2 - α ^ 2 := by linarith
  subst hs
  have hd' : β - α ≠ 0 := fun h' => hd (by linarith)
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- For `s ≠ 0`: `vᵀ v = 1 + s / (α - β)²`.
Proof: routine (the entries of `v` are `0`, `1`, `x i / (α - β)`). -/
theorem houseVec_dot_self {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    houseVec x j ⬝ᵥ houseVec x j = 1 + belowSq x j / (x j - houseBeta x j) ^ 2 := by
  have key : ∀ i, houseVec x j i * houseVec x j i =
      (if i = j then (1 : ℝ) else 0) + (if j < i then x i ^ 2 else 0) / (x j - houseBeta x j) ^ 2 := by
    intro i
    rcases lt_trichotomy i j with h | h | h
    · simp [houseVec, h, h.ne, not_lt.mpr h.le]
    · subst h; simp [houseVec]
    · simp [houseVec, h, h.ne', not_lt.mpr h.le, hs, div_mul_div_comm, sq]
  unfold dotProduct
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [div_eq_mul_inv, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rfl

/-- For `s ≠ 0`: `vᵀ x = α + s / (α - β)`.
Proof: routine (the entries of `v` are `0`, `1`, `x i / (α - β)`). -/
theorem houseVec_dot {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    houseVec x j ⬝ᵥ x = x j + belowSq x j / (x j - houseBeta x j) := by
  have key : ∀ i, houseVec x j i * x i =
      (if i = j then x j else 0) + (if j < i then x i ^ 2 else 0) / (x j - houseBeta x j) := by
    intro i
    rcases lt_trichotomy i j with h | h | h
    · simp [houseVec, h, h.ne, not_lt.mpr h.le]
    · subst h; simp [houseVec]
    · simp [houseVec, h, h.ne', not_lt.mpr h.le, hs, div_mul_eq_mul_div, sq]
  unfold dotProduct
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [div_eq_mul_inv, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rfl

/-- The reflector of the step is orthogonal: `τ = 0` or `τ vᵀ v = 2`, so that
`Householder.reflector_mul_self` and `reflector_orthogonal` apply.
Proof: routine (`τ vᵀ v = (β - α)/β · (1 + s/(α - β)²) = 2` by `step_algebra`; `τ = 0` when
`s = 0`). -/
theorem houseTau_orth (x : Fin m → ℝ) (j : Fin m) :
    houseTau x j = 0 ∨ houseTau x j * (houseVec x j ⬝ᵥ houseVec x j) = 2 := by
  by_cases hs : belowSq x j = 0
  · left; simp [houseTau, hs]
  · right
    rw [houseVec_dot_self hs]
    have := (step_algebra (x j) (houseBeta x j) (belowSq x j) (houseBeta_ne_zero hs)
      (sub_houseBeta_ne_zero hs) (houseBeta_sq x j)).1
    simpa [houseTau, hs] using this

/-- Rows `i < j` are unchanged by a reflector whose vector vanishes above `j`, for every `τ`.
Proof: routine (`reflector_mulVec`, `v i = 0`). -/
theorem reflector_mulVec_apply_of_lt {τ : ℝ} {v y : Fin m → ℝ} {j : Fin m}
    (hv : ∀ i, i < j → v i = 0) {i : Fin m} (hi : i < j) :
    (reflector τ v *ᵥ y) i = y i := by
  rw [reflector_mulVec]
  simp [hv i hi]

/-- Finished columns are untouched: if `v i = 0` for `i < j` and `y i = 0` for `i ≥ j`, then
`reflector τ v *ᵥ y = y`, for every `τ`.
Proof: routine (`v ⬝ᵥ y = 0` termwise, `reflector_mulVec`). -/
theorem reflector_mulVec_of_zero {τ : ℝ} {v y : Fin m → ℝ} {j : Fin m}
    (hv : ∀ i, i < j → v i = 0) (hy : ∀ i, j ≤ i → y i = 0) :
    reflector τ v *ᵥ y = y := by
  have h : v ⬝ᵥ y = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge i j with hi | hi
    · simp [hv i hi]
    · simp [hy i hi]
  rw [reflector_mulVec, h]
  simp

/-- The reflector of the step zeroes the column below the pivot and puts the new diagonal value
at the pivot, leaving the rows above it: `(1 - τ v vᵀ) x` is `x i` for `i < j`, `houseDiag x j`
(`β`, or `x j` for a column that is zero below the pivot) at `j`, and `0` for `i > j`.
Proof: routine (`reflector_mulVec`; `τ vᵀ x = α - β` by `step_algebra` and `houseVec_dot`, so row
`i > j` is `x i - (α - β) · x i / (α - β) = 0` and row `j` is `α - (α - β) = β`). -/
theorem reflector_house_mulVec (x : Fin m → ℝ) (j i : Fin m) :
    (reflector (houseTau x j) (houseVec x j) *ᵥ x) i =
      if i < j then x i else if i = j then houseDiag x j else 0 := by
  by_cases hs : belowSq x j = 0
  · have hτ : houseTau x j = 0 := by simp [houseTau, hs]
    rw [hτ, reflector_zero_tau, Matrix.one_mulVec]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h; simp [houseDiag, hs]
    · simp [h.ne', not_lt.mpr h.le, (belowSq_eq_zero_iff x j).mp hs i h]
  · have hd := sub_houseBeta_ne_zero hs
    have hτ : houseTau x j * (houseVec x j ⬝ᵥ x) = x j - houseBeta x j := by
      rw [houseVec_dot hs]
      have := (step_algebra (x j) (houseBeta x j) (belowSq x j) (houseBeta_ne_zero hs) hd
        (houseBeta_sq x j)).2
      simpa [houseTau, hs] using this
    rw [reflector_mulVec, hτ]
    rcases lt_trichotomy i j with h | h | h
    · simp [houseVec, h]
    · subst h; simp [houseVec, houseDiag, hs]
    · simp [houseVec, h.ne', not_lt.mpr h.le, hs]
      field_simp
      ring

/-! ### Householder QR as a recurrence on packed matrices -/

section Loop

variable {n : ℕ}

/-- The Householder vector `vⱼ` stored in column `j` of the packed matrix `M` (the leading `1`
implicit): `0` above row `j`, `1` at row `j`, `M i j` below it. Rows and columns are compared
through `ℕ`; for `j ≥ m` it is `0`.
Proof: not applicable (definition). -/
noncomputable def packedVec (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin m → ℝ := fun i =>
  if (i : ℕ) < j then 0 else if (i : ℕ) = j then 1 else M i j

/-- The reflector `Hₖ = 1 - τₖ vₖ vₖᵀ` of column `k` of the packed matrix `M`, with `vₖ` its
`packedVec`; `1` for `k ≥ n`.
Proof: not applicable (definition). -/
noncomputable def reflAt (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if hk : k < n then reflector (τ ⟨k, hk⟩) (packedVec M ⟨k, hk⟩) else 1

/-- The accumulated orthogonal factor `qAcc M τ k = H₀ ⋯ Hₖ₋₁` of the first `k` reflectors.
Proof: not applicable (definition). -/
noncomputable def qAcc (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | k + 1 => qAcc M τ k * reflAt M τ k

/-- The reversed product `Hₖ₋₁ ⋯ H₀`: the reflectors applied in the order of `applyQT`, first
`H₀`.
Proof: not applicable (definition). -/
noncomputable def qAccT (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | k + 1 => reflAt M τ k * qAccT M τ k

/-- The reflector of a column is symmetric, for every `τ`.
Proof: routine (`reflector_transpose`). -/
theorem reflAt_transpose (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) :
    (reflAt M τ k)ᵀ = reflAt M τ k := by
  unfold reflAt
  split_ifs
  · exact reflector_transpose _ _
  · exact Matrix.transpose_one

/-- `(H₀ ⋯ Hₖ₋₁)ᵀ = Hₖ₋₁ ⋯ H₀`: the transpose of the accumulated factor is the reversed product,
which is what `applyQT` computes.
Proof: routine (induction, `Matrix.transpose_mul`, `reflAt_transpose`). -/
theorem qAcc_transpose (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) :
    ∀ k, (qAcc M τ k)ᵀ = qAccT M τ k
  | 0 => by simp [qAcc, qAccT]
  | k + 1 => by
    rw [qAcc, qAccT, Matrix.transpose_mul, reflAt_transpose, qAcc_transpose M τ k]

/-- The reflector of column `k` is an involution when its `τ` is `0` or `τ vᵀ v = 2`.
Proof: routine (`reflector_mul_self`; `1` for `k ≥ n`). -/
theorem reflAt_mul_self {M : Matrix (Fin m) (Fin n) ℝ} {τ : Fin n → ℝ} {k : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) = k → τ j = 0 ∨ τ j * (packedVec M j ⬝ᵥ packedVec M j) = 2) :
    reflAt M τ k * reflAt M τ k = 1 := by
  unfold reflAt
  split_ifs with hk
  · exact reflector_mul_self (h _ rfl)
  · exact Matrix.one_mul 1

/-- The last `r` of the first `K` reflectors, `qTail M τ K r = H_{K-r} ⋯ H_{K-1}`, built from the
right as `applyQ` applies them (first `H_{K-1}`).
Proof: not applicable (definition). -/
noncomputable def qTail (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (K : ℕ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | r + 1 => reflAt M τ (K - 1 - r) * qTail M τ K r

/-- Splitting the accumulated factor: `qAcc (K - r) * qTail K r = qAcc K` for `r ≤ K`.
Proof: routine (induction on `r`, `qAcc (K - r) = qAcc (K - 1 - r) * H_{K-1-r}`). -/
theorem qAcc_mul_qTail (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (K : ℕ) :
    ∀ r, r ≤ K → qAcc M τ (K - r) * qTail M τ K r = qAcc M τ K
  | 0, _ => by simp [qTail]
  | r + 1, h => by
    have e : qAcc M τ (K - 1 - r) * reflAt M τ (K - 1 - r) = qAcc M τ (K - r) := by
      rw [show K - r = K - 1 - r + 1 by omega]
      rfl
    rw [qTail, ← Matrix.mul_assoc, show K - (r + 1) = K - 1 - r by omega, e,
      qAcc_mul_qTail M τ K r (by omega)]

/-- All `K` reflectors applied from the right are the accumulated factor:
`qTail K K = qAcc K = H₀ ⋯ H_{K-1}`.
Proof: routine (`qAcc_mul_qTail` at `r = K`, `qAcc 0 = 1`). -/
theorem qTail_self (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (K : ℕ) :
    qTail M τ K K = qAcc M τ K := by
  have h := qAcc_mul_qTail M τ K K le_rfl
  rwa [Nat.sub_self, qAcc, Matrix.one_mul] at h

/-- The accumulated factor only depends on the first `k` columns and `τ`s.
Proof: routine (induction on `k`). -/
theorem qAcc_congr {M M' : Matrix (Fin m) (Fin n) ℝ} {τ τ' : Fin n → ℝ} :
    ∀ {k : ℕ}, (∀ j : Fin n, (j : ℕ) < k → τ' j = τ j ∧ packedVec M' j = packedVec M j) →
      qAcc M' τ' k = qAcc M τ k
  | 0, _ => rfl
  | k + 1, h => by
    have hr : reflAt M' τ' k = reflAt M τ k := by
      unfold reflAt
      split_ifs with hk
      · obtain ⟨h1, h2⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
        rw [h1, h2]
      · rfl
    rw [qAcc, qAcc, hr, qAcc_congr fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-- The accumulated factor is orthogonal when every reflector in it is: `Qᵀ Q = 1` and
`Q Qᵀ = 1`.
Proof: routine (induction: `(Q H)(Q H)ᵀ = Q (H Hᵀ) Qᵀ = Q Qᵀ`; `Matrix.mul_eq_one_comm` for the
other order). -/
theorem qAcc_orthogonal (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ)
    (h : ∀ j : Fin n, (j : ℕ) < k → τ j = 0 ∨ τ j * (packedVec M j ⬝ᵥ packedVec M j) = 2) :
    (qAcc M τ k)ᵀ * qAcc M τ k = 1 ∧ qAcc M τ k * (qAcc M τ k)ᵀ = 1 := by
  have h2 : qAcc M τ k * (qAcc M τ k)ᵀ = 1 := by
    induction k with
    | zero => simp [qAcc]
    | succ k ih =>
      rw [qAcc, Matrix.transpose_mul, reflAt_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (reflAt M τ k),
        reflAt_mul_self fun j hj => h j (by omega), Matrix.one_mul,
        ih fun j hj => h j (by omega)]
  exact ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h2, h2⟩

/-- The partially reduced matrix after `k` columns: `M` with the entries below the diagonal of
the columns `< k` (where the Householder vectors are stored) set to `0`.
Proof: not applicable (definition). -/
noncomputable def rPart (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) < k ∧ (j : ℕ) < i then 0 else M i j

/-- The upper factor of a packed matrix: `M` with all entries below the diagonal set to `0`.
Proof: not applicable (definition). -/
noncomputable def upper (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) < i then 0 else M i j

/-- The column step of `Impl.LinearAlgebra.QR.step`, column `j < min m n` of the packed matrix
`M` with the scalars `τ`. With the column `x = M[:, j]`: if `belowSq x j = 0`, nothing changes
(`τ j` is not set). Otherwise column `j` gets `β = houseBeta x j` on the diagonal and
`vⱼ = houseVec x j` below it (`x i / (α - β)`), the rows above stay, every later column `c > j`
becomes `M[:, c] - τⱼ (vⱼᵀ M[:, c]) vⱼ` (`vⱼᵀ M[:, c] = M[j, c] + Σ_{i>j} vⱼ[i] M[i, c]`, the
`reflectorDot` of the Impl, and `vⱼ` vanishes above row `j`), the earlier columns stay, and
`τ j := houseTau x j = (β - α) / β`.
Proof: not applicable (definition). -/
noncomputable def qrStep (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (j : ℕ) (hjm : j < m)
    (hjn : j < n) : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) :=
  let x : Fin m → ℝ := fun i => M i ⟨j, hjn⟩
  if belowSq x ⟨j, hjm⟩ = 0 then (M, τ)
  else
    let v := houseVec x ⟨j, hjm⟩
    let tj := houseTau x ⟨j, hjm⟩
    (Matrix.of fun i c =>
      if (c : ℕ) = j then
        if (i : ℕ) < j then M i c else if (i : ℕ) = j then houseBeta x ⟨j, hjm⟩ else v i
      else if j < (c : ℕ) then M i c - tj * (v ⬝ᵥ fun r => M r c) * v i
      else M i c,
     Function.update τ ⟨j, hjn⟩ tj)

/-- The column loop of `Impl.LinearAlgebra.QR.stepLoop`: `qrStep` on the columns `0, …, k-1`
(those `< min m n`; the others are skipped).
Proof: not applicable (definition). -/
noncomputable def qrLoop (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ)
  | 0 => (M, τ)
  | k + 1 =>
    let p := qrLoop M τ k
    if h : k < m ∧ k < n then qrStep p.1 p.2 k h.1 h.2 else p

/-- A column that is already zero below the diagonal is left as it is.
Proof: routine (unfold). -/
theorem qrStep_of_belowSq_eq_zero (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ)
    (hkm : k < m) (hkn : k < n) (hs : belowSq (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩ = 0) :
    qrStep M τ k hkm hkn = (M, τ) := by
  simp [qrStep, hs]

/-- The columns before `k` are not changed by the step of column `k`.
Proof: routine (unfold). -/
theorem qrStep_fst_of_lt (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) (hkm : k < m)
    (hkn : k < n) (i : Fin m) {c : Fin n} (hc : (c : ℕ) < k) :
    (qrStep M τ k hkm hkn).1 i c = M i c := by
  dsimp only [qrStep]
  split_ifs
  · rfl
  · simp [hc.ne, show ¬k < (c : ℕ) by omega]

/-- The step of column `k` only sets `τ k`.
Proof: routine (unfold). -/
theorem qrStep_snd_of_ne (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) (hkm : k < m)
    (hkn : k < n) {j : Fin n} (hj : (j : ℕ) ≠ k) : (qrStep M τ k hkm hkn).2 j = τ j := by
  dsimp only [qrStep]
  split_ifs
  · rfl
  · exact Function.update_of_ne (fun h => hj (by rw [h])) _ _

/-- With `τ k = 0` beforehand, the step sets `τ k` to `houseTau` of the column (which is `0` for a
column that is zero below the diagonal).
Proof: routine (unfold). -/
theorem qrStep_snd_self (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) (hkm : k < m)
    (hkn : k < n) (hτ : τ ⟨k, hkn⟩ = 0) :
    (qrStep M τ k hkm hkn).2 ⟨k, hkn⟩ = houseTau (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩ := by
  dsimp only [qrStep]
  split_ifs with hs
  · simp [houseTau, hs, hτ]
  · simp

/-- After the step of column `k`, the Householder vector stored in column `k` is `houseVec` of
the old column.
Proof: routine (unfold; for a column that is zero below the diagonal both are the column
itself below the diagonal). -/
theorem packedVec_qrStep (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) (hkm : k < m)
    (hkn : k < n) :
    packedVec (qrStep M τ k hkm hkn).1 ⟨k, hkn⟩ = houseVec (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩ := by
  funext i
  have hlt : i < (⟨k, hkm⟩ : Fin m) ↔ (i : ℕ) < k := Fin.lt_def
  have heq : i = (⟨k, hkm⟩ : Fin m) ↔ (i : ℕ) = k := Fin.ext_iff
  dsimp only [qrStep]
  split_ifs with hs
  · simp [packedVec, houseVec, hlt, heq, hs]
  · simp only [packedVec, houseVec, hlt, heq, hs, Matrix.of_apply, ↓reduceIte]
    split_ifs <;> rfl

/-- `(H * N) i c` is row `i` of `H` applied to column `c` of `N`.
Proof: routine (definitional). -/
theorem mul_apply_eq_mulVec {p q r : ℕ} (H : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) (i : Fin p) (c : Fin r) :
    (H * N) i c = (H *ᵥ fun t => N t c) i := rfl

/-- One step reduces column `k`: `rPart (k + 1)` of the new packed matrix is the reflector of the
step times `rPart k M`.
Proof: routine (column by column: the columns `< k` are zero from row `k` on and the reflector
vanishes above row `k`, so `reflector_mulVec_of_zero`; column `k` by `reflector_house_mulVec`;
the later columns by `reflector_mulVec`; a column already zero below the diagonal has `τ = 0`). -/
theorem rPart_qrStep (M : Matrix (Fin m) (Fin n) ℝ) (τ : Fin n → ℝ) (k : ℕ) (hkm : k < m)
    (hkn : k < n) :
    rPart (k + 1) (qrStep M τ k hkm hkn).1 =
      reflector (houseTau (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩)
        (houseVec (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩) * rPart k M := by
  have hlt : ∀ i : Fin m, i < (⟨k, hkm⟩ : Fin m) ↔ (i : ℕ) < k := fun i => Fin.lt_def
  have heq : ∀ i : Fin m, i = (⟨k, hkm⟩ : Fin m) ↔ (i : ℕ) = k := fun i => Fin.ext_iff
  by_cases hs : belowSq (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩ = 0
  · have hτ : houseTau (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩ = 0 := by simp [houseTau, hs]
    rw [qrStep_of_belowSq_eq_zero M τ k hkm hkn hs, hτ, reflector_zero_tau, Matrix.one_mul]
    have hz := (belowSq_eq_zero_iff _ _).mp hs
    ext i c
    simp only [rPart, Matrix.of_apply]
    by_cases hc : (c : ℕ) = k
    · have hc' : c = ⟨k, hkn⟩ := Fin.ext hc
      subst hc'
      by_cases hci : k < (i : ℕ)
      · have : M i ⟨k, hkn⟩ = 0 := hz i (Fin.lt_def.mpr hci)
        simp [this]
      · simp [hci]
    · split_ifs <;> first | rfl | omega
  · ext i c
    rw [mul_apply_eq_mulVec]
    have hv0 : ∀ r : Fin m, r < (⟨k, hkm⟩ : Fin m) →
        houseVec (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩ r = 0 :=
      fun r hr => by simp [houseVec, hr]
    rcases lt_trichotomy (c : ℕ) k with hc | hc | hc
    · rw [reflector_mulVec_of_zero hv0 fun r hr => ?_]
      · simp only [rPart, Matrix.of_apply, qrStep_fst_of_lt M τ k hkm hkn i hc]
        split_ifs <;> first | rfl | omega
      · have : k ≤ (r : ℕ) := Fin.le_def.mp hr
        simp only [rPart, Matrix.of_apply]
        simp only [hc, true_and, show (c : ℕ) < r by omega, ↓reduceIte]
    · have hc' : c = ⟨k, hkn⟩ := Fin.ext hc
      subst hc'
      have hcol : (fun t => rPart k M t ⟨k, hkn⟩) = fun i => M i ⟨k, hkn⟩ := by
        funext t
        simp [rPart]
      rw [hcol, reflector_house_mulVec]
      simp only [qrStep, rPart, hs, houseDiag, hlt, heq, Matrix.of_apply, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    · rw [reflector_mulVec]
      have hcol : (fun t => rPart k M t c) = fun t => M t c := by
        funext t
        simp [rPart, show ¬(c : ℕ) < k by omega]
      rw [hcol]
      simp only [qrStep, rPart, hs, Matrix.of_apply, ↓reduceIte, hc.ne', hc, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, show ¬(c : ℕ) < k + 1 by omega, false_and]

/-- The invariant of `qrLoop` after `k` columns, for the original matrix `A`:
`A = qAcc M τ k * rPart k M`, the reflectors of the columns `< k` are orthogonal (`τ j = 0` or
`τ j vⱼᵀ vⱼ = 2`), and the `τ`s of the columns `≥ k` are still `0`.
Proof: not applicable (definition). -/
def Inv (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (τ : Fin n → ℝ) : Prop :=
  A = qAcc M τ k * rPart k M ∧
    (∀ j : Fin n, (j : ℕ) < k → τ j = 0 ∨ τ j * (packedVec M j ⬝ᵥ packedVec M j) = 2) ∧
    ∀ j : Fin n, k ≤ (j : ℕ) → τ j = 0

/-- The invariant holds at the start: `M = A`, `τ = 0`, `qAcc = 1`, `rPart 0 A = A`.
Proof: routine. -/
theorem inv_zero (A : Matrix (Fin m) (Fin n) ℝ) : Inv A 0 A 0 := by
  refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => rfl⟩
  ext i j
  simp [qAcc, rPart]

/-- The abstract step of the invariant: if the new state `M'`, `τ'` keeps the vectors and `τ`s of
the columns `< k` and the `τ`s of the columns `> k`, has an orthogonal reflector `Hₖ` for
column `k`, and `rPart (k + 1) M' = Hₖ * rPart k M`, then `Inv A k M τ` gives
`Inv A (k + 1) M' τ'`.
Proof: routine (`qAcc_congr`, then `Qₖ Hₖ Hₖ Rₖ = Qₖ Rₖ` by `reflAt_mul_self`). -/
theorem inv_succ_of {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {M M' : Matrix (Fin m) (Fin n) ℝ}
    {τ τ' : Fin n → ℝ} (h : Inv A k M τ)
    (hprev : ∀ j : Fin n, (j : ℕ) < k → τ' j = τ j ∧ packedVec M' j = packedVec M j)
    (hlater : ∀ j : Fin n, k + 1 ≤ (j : ℕ) → τ' j = τ j)
    (horth : ∀ j : Fin n, (j : ℕ) = k →
      τ' j = 0 ∨ τ' j * (packedVec M' j ⬝ᵥ packedVec M' j) = 2)
    (hR : rPart (k + 1) M' = reflAt M' τ' k * rPart k M) : Inv A (k + 1) M' τ' := by
  obtain ⟨hA, hτ, hτ0⟩ := h
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [qAcc, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (reflAt M' τ' k), reflAt_mul_self horth,
      Matrix.one_mul, qAcc_congr hprev]
    exact hA
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [(hprev j hj).1, (hprev j hj).2]
      exact hτ j hj
    · exact horth j hj
  · rw [hlater j hj]
    exact hτ0 j (by omega)

/-- One column keeps the invariant: for `k < min m n`, `qrStep` takes `Inv A k M τ` to
`Inv A (k + 1) …`.
Proof: routine (`inv_succ_of`: the reflector of column `k` is
`reflector (houseTau x k) (houseVec x k)` by `qrStep_snd_self` and `packedVec_qrStep`, an
involution by `houseTau_orth`, and `rPart_qrStep`; the earlier columns and the other `τ`s are
unchanged by `qrStep_fst_of_lt` and `qrStep_snd_of_ne`). -/
theorem inv_step {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} (hkm : k < m) (hkn : k < n)
    {M : Matrix (Fin m) (Fin n) ℝ} {τ : Fin n → ℝ} (h : Inv A k M τ) :
    Inv A (k + 1) (qrStep M τ k hkm hkn).1 (qrStep M τ k hkm hkn).2 := by
  have hτk : τ ⟨k, hkn⟩ = 0 := h.2.2 _ le_rfl
  have hH : reflAt (qrStep M τ k hkm hkn).1 (qrStep M τ k hkm hkn).2 k =
      reflector (houseTau (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩)
        (houseVec (fun i => M i ⟨k, hkn⟩) ⟨k, hkm⟩) := by
    simp only [reflAt, hkn, ↓reduceDIte]
    rw [qrStep_snd_self M τ k hkm hkn hτk, packedVec_qrStep]
  refine inv_succ_of h (fun j hj => ⟨qrStep_snd_of_ne M τ k hkm hkn (by omega), ?_⟩)
    (fun j hj => qrStep_snd_of_ne M τ k hkm hkn (by omega)) (fun j hj => ?_) ?_
  · funext i
    simp only [packedVec, qrStep_fst_of_lt M τ k hkm hkn i hj]
  · have hj' : j = ⟨k, hkn⟩ := Fin.ext hj
    subst hj'
    rw [qrStep_snd_self M τ k hkm hkn hτk, packedVec_qrStep]
    exact houseTau_orth _ _
  · rw [hH]
    exact rPart_qrStep M τ k hkm hkn

/-- The loop keeps the invariant: after the columns `0, …, k-1` (`k ≤ min m n`) of `qrLoop` from
`A` and `τ = 0`, `Inv A k` holds.
Proof: routine (induction on `k` from `inv_zero` with `inv_step`). -/
theorem qrLoop_inv (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k, k ≤ min m n → Inv A k (qrLoop A 0 k).1 (qrLoop A 0 k).2
  | 0, _ => inv_zero A
  | k + 1, hk => by
    have h : k < m ∧ k < n := ⟨by omega, by omega⟩
    simp only [qrLoop, h, and_self, ↓reduceDIte]
    exact inv_step h.1 h.2 (qrLoop_inv A k (by omega))

/-- After all `min m n` columns, `rPart` is the upper factor.
Proof: routine (a column `c ≥ min m n` has `c ≥ m`, so no row is below its diagonal). -/
theorem rPart_min (M : Matrix (Fin m) (Fin n) ℝ) : rPart (min m n) M = upper M := by
  ext i c
  simp only [rPart, upper, Matrix.of_apply]
  have := i.2
  have := c.2
  split_ifs <;> first | rfl | omega

/-- The first `n` columns of the `m × m` identity: `E i c = 1` if `i = c` (as natural numbers),
else `0`.
Proof: not applicable (definition). -/
noncomputable def idCols (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i c => if (i : ℕ) = c then 1 else 0

/-- For `n ≤ m` the top `n × n` block of `upper M`.
Proof: not applicable (definition). -/
noncomputable def rTop (hnm : n ≤ m) (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => upper M (Fin.castLE hnm r) c

/-- The columns of `idCols m n` are orthonormal for `n ≤ m`: `Eᵀ E = 1`.
Proof: routine (the only nonzero term of `(Eᵀ E) a b` is row `a`). -/
theorem idCols_orthonormal (hnm : n ≤ m) : (idCols m n)ᵀ * idCols m n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hnm a)]
  · by_cases hab : a = b
    · subst hab
      simp [idCols]
    · simp [idCols, hab, Fin.val_ne_of_ne hab]
  · intro i _ hi
    have : (i : ℕ) ≠ a := fun h => hi (Fin.ext h)
    simp [idCols, this]
  · simp

/-- `E` times the top block gives back `upper M` for `n ≤ m`: the rows `≥ n` of `upper M` are
zero.
Proof: routine (the only nonzero term of `(E R) i c` is `r = i`, for `i < n`). -/
theorem idCols_mul_rTop (hnm : n ≤ m) (M : Matrix (Fin m) (Fin n) ℝ) :
    idCols m n * rTop hnm M = upper M := by
  ext i c
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < n
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [idCols, rTop, Fin.castLE]
    · intro r _ hr
      have : (i : ℕ) ≠ r := fun h => hr (Fin.ext h.symm)
      simp [idCols, this]
    · simp
  · have hz : upper M i c = 0 := by
      have := c.2
      simp [upper, show (c : ℕ) < i by omega]
    rw [hz]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : (i : ℕ) ≠ r := fun h => hi (h ▸ r.2)
    simp [idCols, this]

/-- The invariant at `k = min m n` is a QR factorization: `A = Q * upper M` with
`Q = qAcc M τ (min m n)` orthogonal (`Qᵀ Q = 1`, `Q Qᵀ = 1`).
Proof: routine (`rPart_min`, `qAcc_orthogonal`). -/
theorem inv_final {A M : Matrix (Fin m) (Fin n) ℝ} {τ : Fin n → ℝ} (h : Inv A (min m n) M τ) :
    A = qAcc M τ (min m n) * upper M ∧
      (qAcc M τ (min m n))ᵀ * qAcc M τ (min m n) = 1 ∧
      qAcc M τ (min m n) * (qAcc M τ (min m n))ᵀ = 1 := by
  obtain ⟨hA, hτ, -⟩ := h
  rw [rPart_min] at hA
  exact ⟨hA, qAcc_orthogonal M τ _ hτ⟩

/-- The thin form of `inv_final` for `n ≤ m`: with `E = idCols m n` and `R = rTop hnm M`,
`(Q E) R = A`, `(Q E)ᵀ (Q E) = 1`, and `R` is upper triangular.
Proof: routine (`inv_final`, `idCols_mul_rTop`, `idCols_orthonormal`). -/
theorem inv_final_thin (hnm : n ≤ m) {A M : Matrix (Fin m) (Fin n) ℝ} {τ : Fin n → ℝ}
    (h : Inv A (min m n) M τ) :
    (qAcc M τ (min m n) * idCols m n) * rTop hnm M = A ∧
      (qAcc M τ (min m n) * idCols m n)ᵀ * (qAcc M τ (min m n) * idCols m n) = 1 ∧
      (rTop hnm M).IsUpperTriangular := by
  obtain ⟨hA, hQ, -⟩ := inv_final h
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, idCols_mul_rTop, ← hA]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (qAcc M τ (min m n)), hQ,
      Matrix.one_mul, idCols_orthonormal hnm]
  · intro r c hrc
    have hrc' : (c : ℕ) < r := hrc
    simp only [rTop, upper, Matrix.of_apply, Fin.val_castLE, hrc', ↓reduceIte]

/-- Existence of a (thin) QR factorization: every `A` with `n ≤ m` is `Q R` with orthonormal
columns `Qᵀ Q = 1` and `R` upper triangular. Mathlib has no QR.
Proof: routine (`qrLoop_inv` at `min m n` from `A` and `τ = 0`, then `inv_final_thin`). -/
theorem exists_qr (A : Matrix (Fin m) (Fin n) ℝ) (h : n ≤ m) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q * R = A ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular := by
  obtain ⟨h1, h2, h3⟩ := inv_final_thin h (qrLoop_inv A (min m n) le_rfl)
  exact ⟨_, _, h1, h2, h3⟩

end Loop

end SciLean.Theory.LinearAlgebra.QR
