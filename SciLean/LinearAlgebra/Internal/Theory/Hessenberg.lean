/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.QR
public import SciLean.LinearAlgebra.Internal.Theory.Schur
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Theory: Hessenberg reduction by Householder similarities

The exact-arithmetic column step of `Impl.LinearAlgebra.Hessenberg.step`, on a pair of real square
matrices `H Q : Matrix (Fin n) (Fin n) ℝ` (the iterate and the accumulated orthogonal factor), as
a recurrence. Mathlib only: no NumLean, no `Impl`.

For column `j` with `j + 2 < n` the pivot is `p = j + 1` and the column is `x = H[:, j]`. With the
Householder data of `Theory/QR.lean` for `x` at `p` (`belowSq`, `houseBeta`, `houseTau`,
`houseVec`, `houseDiag`) and the reflector `P = 1 - τ v vᵀ` (`reflector (houseTau x p)
(houseVec x p)`), `hessStep` does what the Impl does, in the same order: if `belowSq x p = 0`
nothing changes; otherwise `P * H` (`reflectRows`), then the write of the exact values of column
`j` from the pivot down (`houseDiag x p` at `p`, `0` below), then `· * P` (`reflectCols` on `H`)
and `Q * P` (`reflectCols` on `Q`). `hessLoop` runs the columns `0, …, k-1`.

`hessStep_writeCol`: the write is a no-op (`reflector_house_mulVec`), so a step is
`(P * H * P, Q * P)` (`hessStep_of_ne`), with `Pᵀ = P` and `P * P = 1`.

`HessInv A k H Q` is the invariant after `k` columns: `Qᵀ Q = 1`, `A = Q H Qᵀ` and `H i c = 0` for
`c < k` and `c + 1 < i`. `P` vanishes in its vector above the pivot, so it fixes the unit vectors
`e_c` for `c ≤ j` and acts only on rows `> j`, where the finished columns are zero. `hessInv_zero`
starts it, `hessInv_step` takes one column, `hessLoop_inv` runs the loop, `hessLoop_final` reads
off the result after `n - 2` columns, and `exists_hessenberg`: every real square matrix is
orthogonally similar to an upper Hessenberg one (Mathlib has no Hessenberg form).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Hessenberg

open SciLean.Theory.LinearAlgebra.Householder SciLean.Theory.LinearAlgebra.QR
  SciLean.LinearAlgebra Matrix

variable {n : ℕ}

/-- The column step of `Impl.LinearAlgebra.Hessenberg.step`, column `j` with `j + 2 < n`, on the
iterate `H` and the accumulated factor `Q`. With pivot `p = j + 1` and the column `x = H[:, j]`:
if `belowSq x p = 0` nothing changes. Otherwise, with `P = reflector (houseTau x p) (houseVec x p)`
(`τ = (β - α) / β`, `v p = 1`, `v i = x i / (α - β)` for `i > p`), `H₁ = P * H` (`reflectRows`);
the column `j` of `H₁` from row `p` down is overwritten by `houseDiag x p` at `p` and `0` below
(the write that follows `reflectRows`); the result is `(H₂ * P, Q * P)` (`reflectCols` on `H` and
on `Q`).
Proof: not applicable (definition). -/
noncomputable def hessStep (H Q : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (hj : j + 2 < n) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let p : Fin n := ⟨j + 1, by omega⟩
  let x : Fin n → ℝ := fun i => H i ⟨j, by omega⟩
  if belowSq x p = 0 then (H, Q)
  else
    let P := reflector (houseTau x p) (houseVec x p)
    let H₁ := P * H
    let H₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i c =>
      if (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) then (if i = p then houseDiag x p else 0) else H₁ i c
    (H₂ * P, Q * P)

/-- The column loop of `Impl.LinearAlgebra.Hessenberg.reduce` as a recurrence: `hessStep` for the
columns `0, …, k-1` with `j + 2 < n` (the columns `j + 2 ≥ n` have no rows below the pivot, and
are skipped), starting from `(H, Q)`.
Proof: not applicable (definition). -/
noncomputable def hessLoop (H Q : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | 0 => (H, Q)
  | k + 1 =>
    if h : k + 2 < n then hessStep (hessLoop H Q k).1 (hessLoop H Q k).2 k h else hessLoop H Q k

/-- The invariant of the Hessenberg reduction after `k` columns: `Q` is orthogonal, `A = Q H Qᵀ`,
and `H` vanishes below the first subdiagonal in the columns `< k`.
Proof: not applicable (definition). -/
def HessInv (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (H Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ A = Q * H * Qᵀ ∧ ∀ i c : Fin n, (c : ℕ) < k → (c : ℕ) + 1 < i → H i c = 0

/-- Multiplying by a reflector from the right leaves a column `c` alone where the vector
vanishes: `(M * (1 - τ v vᵀ)) i c = M i c` if `v c = 0`.
Proof: routine (`reflector`, `vecMulVec_apply`, `v c = 0`). -/
theorem mul_reflector_apply_of_zero (M : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (v : Fin n → ℝ)
    (i c : Fin n) (hc : v c = 0) : (M * reflector τ v) i c = M i c := by
  simp [reflector, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, hc]

/-- The write of the column `j` is a no-op: if `H₁ = P * H` for the reflector `P` of `x = H[:, j]`
at the pivot `p = j + 1`, then overwriting the column `j` of `H₁` from row `p` down by
`houseDiag x p` at `p` and `0` below changes nothing.
Proof: routine (column `j` of `P * H` is `P *ᵥ x`, then `reflector_house_mulVec`). -/
theorem writeCol_noop (H : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (hj : j + 2 < n) :
    (Matrix.of fun i c : Fin n =>
      if (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) then
        (if i = (⟨j + 1, by omega⟩ : Fin n) then
          houseDiag (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩ else 0)
      else (reflector (houseTau (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩)
        (houseVec (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩) * H) i c) =
    reflector (houseTau (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩)
        (houseVec (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩) * H := by
  have hj0 : j < n := by omega
  ext i c
  simp only [Matrix.of_apply]
  split_ifs with h1 h2
  · obtain ⟨hc, hi⟩ := h1
    have hc' : c = ⟨j, hj0⟩ := Fin.ext hc
    subst hc'
    rw [mul_apply_eq_mulVec, reflector_house_mulVec]
    simp [h2]
  · obtain ⟨hc, hi⟩ := h1
    have hc' : c = ⟨j, hj0⟩ := Fin.ext hc
    subst hc'
    rw [mul_apply_eq_mulVec, reflector_house_mulVec]
    have hlt : ¬ i < (⟨j + 1, by omega⟩ : Fin n) := by
      simp only [Fin.lt_def]; omega
    simp [hlt, h2]
  · rfl

/-- A step with a nonzero part below the pivot is the two-sided product: `hessStep H Q j = (P * H * P,
Q * P)` for the reflector `P` of the column.
Proof: routine (`writeCol_noop`). -/
theorem hessStep_of_ne (H Q : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (hj : j + 2 < n)
    (hs : belowSq (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩ ≠ 0) :
    hessStep H Q j hj =
      (reflector (houseTau (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩)
          (houseVec (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩) * H *
        reflector (houseTau (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩)
          (houseVec (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩),
       Q * reflector (houseTau (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩)
          (houseVec (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩)) := by
  unfold hessStep
  simp only [hs, ite_false]
  rw [writeCol_noop H j hj]

/-- A step with a zero part below the pivot changes nothing.
Proof: routine (unfold, the `if` is true). -/
theorem hessStep_of_eq (H Q : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (hj : j + 2 < n)
    (hs : belowSq (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩ = 0) :
    hessStep H Q j hj = (H, Q) := by
  unfold hessStep
  simp only [hs, ite_true]

/-- The invariant at `k = 0`: `A = 1 · A · 1ᵀ`.
Proof: routine (`Matrix.one_mul`, `transpose_one`). -/
theorem hessInv_zero (A : Matrix (Fin n) (Fin n) ℝ) : HessInv A 0 A 1 := by
  refine ⟨by simp, by simp, fun i c h => absurd h (Nat.not_lt_zero _)⟩

/-- One step keeps the invariant: from `HessInv A j H Q` to `HessInv A (j + 1)` of `hessStep H Q j`.
Proof: routine. If the part below the pivot is zero, the column `j` is already zero below the
pivot (`belowSq_eq_zero_iff`). Otherwise the step is `(P H P, Q P)` (`hessStep_of_ne`) with `P`
symmetric and an involution (`houseTau_orth`): `(Q P)ᵀ (Q P) = P (Qᵀ Q) P = 1` and
`(Q P)(P H P)(Q P)ᵀ = Q H Qᵀ`. The new zeros: `P` fixes `e_c` for `c ≤ j`
(`mul_reflector_apply_of_zero`), so `(P H P) i c = (P H) i c`, which is column `c` of `H`
(`reflector_mulVec_of_zero`, as it vanishes from row `j + 1` down) for `c < j`, and the
column `j` zeroed below the pivot (`reflector_house_mulVec`) for `c = j`. -/
theorem hessInv_step {A H Q : Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hj : j + 2 < n)
    (h : HessInv A j H Q) : HessInv A (j + 1) (hessStep H Q j hj).1 (hessStep H Q j hj).2 := by
  obtain ⟨hQ, hA, hz⟩ := h
  have hj0 : j < n := by omega
  by_cases hs : belowSq (fun r => H r ⟨j, by omega⟩) ⟨j + 1, by omega⟩ = 0
  · rw [hessStep_of_eq H Q j hj hs]
    refine ⟨hQ, hA, fun i c hc hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · exact hz i c hc hi
    · have hc' : c = ⟨j, hj0⟩ := Fin.ext hc
      subst hc'
      exact (belowSq_eq_zero_iff _ _).mp hs i (by simpa [Fin.lt_def] using hi)
  · rw [hessStep_of_ne H Q j hj hs]
    set x : Fin n → ℝ := fun r => H r ⟨j, by omega⟩ with hx
    set p : Fin n := ⟨j + 1, by omega⟩ with hp
    set P := reflector (houseTau x p) (houseVec x p) with hP
    have hPP : P * P = 1 := reflector_mul_self (houseTau_orth x p)
    have hPT : Pᵀ = P := reflector_transpose _ _
    have hv : ∀ i : Fin n, i < p → houseVec x p i = 0 := fun i hi => by simp [houseVec, hi]
    have hvc : ∀ c : Fin n, (c : ℕ) ≤ j → houseVec x p c = 0 := fun c hc =>
      hv c (by simp [Fin.lt_def, hp]; omega)
    refine ⟨?_, ?_, fun i c hc hi => ?_⟩
    · rw [Matrix.transpose_mul, hPT, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
        hPP]
    · rw [Matrix.transpose_mul, hPT]
      calc A = Q * H * Qᵀ := hA
        _ = Q * (P * P) * H * (P * P) * Qᵀ := by rw [hPP]; simp
        _ = Q * P * (P * H * P) * (P * Qᵀ) := by simp only [Matrix.mul_assoc]
    · have hcj : (c : ℕ) ≤ j := by omega
      show (P * H * P) i c = 0
      rw [mul_reflector_apply_of_zero _ _ _ _ _ (hvc c hcj)]
      rw [mul_apply_eq_mulVec]
      rcases Nat.lt_or_ge (c : ℕ) j with hcl | hcl
      · rw [reflector_mulVec_of_zero (j := p) hv ?_]
        · exact hz i c hcl (by omega)
        · intro r hr
          exact hz r c hcl (by simp [Fin.le_def, hp] at hr; omega)
      · have hc' : c = ⟨j, hj0⟩ := Fin.ext (by show (c : ℕ) = j; omega)
        subst hc'
        rw [reflector_house_mulVec]
        simp only at hi
        have h3 : ¬ i < p := by simp only [Fin.lt_def, hp]; omega
        have h4 : ¬ i = p := by intro e; simp only [Fin.ext_iff, hp] at e; omega
        simp [h3, h4]

/-- The loop keeps the invariant: from `HessInv A 0 A 1`, `HessInv A k` of `hessLoop A 1 k` for
every `k`.
Proof: routine (induction on `k`; `hessInv_step`; a column `k` with `k + 2 ≥ n` has no row `i` with
`k + 1 < i < n`, so the invariant carries over). -/
theorem hessLoop_inv (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k, HessInv A k (hessLoop A 1 k).1 (hessLoop A 1 k).2
  | 0 => hessInv_zero A
  | k + 1 => by
    have ih := hessLoop_inv A k
    unfold hessLoop
    by_cases hk : k + 2 < n
    · simp only [hk, ↓reduceDIte]
      exact hessInv_step hk ih
    · simp only [hk, ↓reduceDIte]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨h1, h2, fun i c hc hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
      · exact h3 i c hc hi
      · exfalso
        have := i.2
        omega

/-- The result of the reduction: after the columns `0, …, n - 3`, `H` is upper Hessenberg, `Q` is
orthogonal, `A = Q H Qᵀ` and `Qᵀ A Q = H`.
Proof: routine (`hessLoop_inv` at `k = n - 2`: `i > c + 1` forces `c < n - 2`;
`Matrix.mem_orthogonalGroup_iff'`; `Qᵀ A Q = (Qᵀ Q) H (Qᵀ Q) = H`). -/
theorem hessLoop_final (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUpperHessenberg (hessLoop A 1 (n - 2)).1 ∧
      (hessLoop A 1 (n - 2)).2 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      A = (hessLoop A 1 (n - 2)).2 * (hessLoop A 1 (n - 2)).1 * (hessLoop A 1 (n - 2)).2ᵀ ∧
      (hessLoop A 1 (n - 2)).2ᵀ * A * (hessLoop A 1 (n - 2)).2 = (hessLoop A 1 (n - 2)).1 := by
  obtain ⟨hQ, hA, hz⟩ := hessLoop_inv A (n - 2)
  set H := (hessLoop A 1 (n - 2)).1
  set Q := (hessLoop A 1 (n - 2)).2
  refine ⟨fun i c hi => hz i c (by have := i.2; omega) hi, ?_, hA, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using hQ
  · conv_lhs => rw [hA]
    calc Qᵀ * (Q * H * Qᵀ) * Q = (Qᵀ * Q) * H * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hQ]; simp

/-- Every real square matrix is orthogonally similar to an upper Hessenberg one (Mathlib has no
Hessenberg form): `A = Q H Qᵀ` with `Q` orthogonal and `H` upper Hessenberg.
Proof: routine (`hessLoop_final`). -/
theorem exists_hessenberg (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ H : Matrix (Fin n) (Fin n) ℝ,
      IsUpperHessenberg H ∧ A = Q * H * Qᵀ := by
  obtain ⟨h1, h2, h3, -⟩ := hessLoop_final A
  exact ⟨_, h2, _, h1, h3⟩

end SciLean.Theory.LinearAlgebra.Hessenberg
