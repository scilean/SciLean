/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.SVD
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# Theory: one-sided Jacobi as a recurrence

Mathlib only: no NumLean, no `Impl`. The kernels of `Impl.LinearAlgebra.SVD` (`colDots`, `skip`,
`rotation`, `rotateCols`, `pair`, `sweep`, `maxSweeps`, `iterate`) mirrored at `ℝ` on matrices
`W : Matrix (Fin m) (Fin n) ℝ` and `V : Matrix (Fin n) (Fin n) ℝ`, one definition per Impl
function and formula by formula (the same `|·|`, `Real.sqrt`, the `sign 0 = 1` convention and the
same order of operations), so that the Spec shows kernel by kernel that the Impl at `ℝ` is this
copy.

* `colDotsT W i j = (‖wᵢ‖², ‖wⱼ‖², wᵢᵀ wⱼ)` (as sums over the rows).
* `skipT tol α β γ`: `γ = 0 ∨ |γ| ≤ tol √(α β)`.
* `rotationT α β γ = (c, s)` with `ζ = (β - α) / (2 γ)`, `t = sign ζ / (|ζ| + √(1 + ζ²))`,
  `c = 1 / √(1 + t²)`, `s = c t`; `rotationT_sq : c² + s² = 1` for every input and
  `rotationT_orth`: for `γ ≠ 0` the rotated pair is orthogonal.
* `rotateColsT W i j c s` is the column update of `rotateCols`, entry by entry; for `i ≠ j` it is
  `W * jacobiRot n i j c s` (`rotateColsT_eq_mul`, `mul_jacobiRot_apply`), where `jacobiRot` is the
  identity with `c, s, -s, c` at `(i, i), (i, j), (j, i), (j, j)`; it is orthogonal for
  `c² + s² = 1` (`jacobiRot_orthogonal`).
* `pairT`, `sweepT` (the nested loops `i ∈ [0, n)`, `j ∈ [i + 1, n)` as folds over `List.range`
  and `List.range'`, starting with `rot = false`), `maxSweepsT` and `iterateT tol fuel its W V`,
  which returns `(W, V, its, conv)`.

`W = A * V` and `Vᵀ * V = 1` (`JacInv A W V`) are kept by every pair (`pairT_inv`: `W` and `V`
are both multiplied from the right by the same orthogonal `G`), every sweep (`sweepT_inv`) and the
loop (`iterateT_inv`). `sweepT_rot_false`: a sweep that reports no rotation has left `W` and `V`
unchanged, and every pair `i < j` passes `skipT` at that `W`. `iterateT_conv`: on `conv = true`,
every pair `i < j` passes `skipT` at the returned `W`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.SVD

open Matrix

variable {m n p : ℕ}

/-! ### The rotation matrix -/

/-- The plane rotation of the columns `i, j`: the identity with `c` at `(i, i)` and `(j, j)`, `s`
at `(i, j)` and `-s` at `(j, i)`, so that `W * jacobiRot n i j c s` is the column update of
`rotateCols` for `i ≠ j`.
Proof: not applicable (definition). -/
noncomputable def jacobiRot (n : ℕ) (i j : Fin n) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if b = i then (if a = i then c else if a = j then -s else 0)
    else if b = j then (if a = i then s else if a = j then c else 0)
    else if a = b then 1 else 0

/-- Column `i` of `jacobiRot`: `c` at row `i`, `-s` at row `j`.
Proof: routine (unfold). -/
theorem jacobiRot_col_fst (i j : Fin n) (c s : ℝ) (a : Fin n) :
    jacobiRot n i j c s a i = if a = i then c else if a = j then -s else 0 := by
  simp [jacobiRot]

/-- Column `j` of `jacobiRot` (`i ≠ j`): `s` at row `i`, `c` at row `j`.
Proof: routine (unfold). -/
theorem jacobiRot_col_snd {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (a : Fin n) :
    jacobiRot n i j c s a j = if a = i then s else if a = j then c else 0 := by
  have : j ≠ i := fun h => hij h.symm
  simp [jacobiRot, this]

/-- The other columns of `jacobiRot` are those of the identity.
Proof: routine (unfold). -/
theorem jacobiRot_col_other {i j : Fin n} (c s : ℝ) {b : Fin n} (hi : b ≠ i) (hj : b ≠ j)
    (a : Fin n) : jacobiRot n i j c s a b = if a = b then 1 else 0 := by
  simp [jacobiRot, hi, hj]

/-- The product `W * jacobiRot n i j c s`, column `i`: `c W[r, i] - s W[r, j]`.
Proof: routine (the sum over the columns has the two nonzero terms `i`, `j`). -/
theorem mul_jacobiRot_apply_fst (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (c s : ℝ) (r : Fin p) : (W * jacobiRot n i j c s) r i = c * W r i - s * W r j := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
  · simp [jacobiRot_col_fst, hij.symm]
    ring
  · intro a _ ha
    simp [jacobiRot_col_fst, ha.1, ha.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The product `W * jacobiRot n i j c s`, column `j`: `s W[r, i] + c W[r, j]`.
Proof: routine (the sum over the columns has the two nonzero terms `i`, `j`). -/
theorem mul_jacobiRot_apply_snd (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (c s : ℝ) (r : Fin p) : (W * jacobiRot n i j c s) r j = s * W r i + c * W r j := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
  · simp [jacobiRot_col_snd hij, hij.symm]
    ring
  · intro a _ ha
    simp [jacobiRot_col_snd hij, ha.1, ha.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The product `W * jacobiRot n i j c s`, the other columns: unchanged.
Proof: routine (the sum has the single nonzero term `a = k`). -/
theorem mul_jacobiRot_apply_other (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (c s : ℝ)
    {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (r : Fin p) :
    (W * jacobiRot n i j c s) r k = W r k := by
  rw [Matrix.mul_apply]
  simp [jacobiRot_col_other c s hi hj]

/-- `W * jacobiRot n i j c s`, all columns: column `i` is `c W[·, i] - s W[·, j]`, column `j` is
`s W[·, i] + c W[·, j]` and the others are unchanged.
Proof: routine (`mul_jacobiRot_apply_fst`, `_snd`, `_other`). -/
theorem mul_jacobiRot_apply (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (c s : ℝ) (r : Fin p) (k : Fin n) :
    (W * jacobiRot n i j c s) r k =
      if k = i then c * W r i - s * W r j
      else if k = j then s * W r i + c * W r j else W r k := by
  by_cases h1 : k = i
  · subst h1; simp [mul_jacobiRot_apply_fst W hij]
  · by_cases h2 : k = j
    · subst h2; simp [h1, mul_jacobiRot_apply_snd W hij]
    · simp [h1, h2, mul_jacobiRot_apply_other W c s h1 h2]

/-- The columns `i` and `j` of `jacobiRot` have the inner products `c² + s²` (each with itself)
and `0` (with each other); the other columns are those of the identity.
Proof: routine (the nonzero rows are `i` and `j` for the first two columns, one row for the
others). -/
theorem jacobiRot_col_inner {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (a b : Fin n) :
    ∑ x, jacobiRot n i j c s x a * jacobiRot n i j c s x b =
      if a = i then (if b = i then c ^ 2 + s ^ 2 else 0)
      else if a = j then (if b = j then c ^ 2 + s ^ 2 else 0)
      else if b = i ∨ b = j then 0 else if a = b then 1 else 0 := by
  have hji : j ≠ i := fun e => hij e.symm
  -- the sum of a column pair supported on the rows `i`, `j`
  have key : ∀ f : Fin n → ℝ, (∀ x, x ≠ i → x ≠ j → f x = 0) →
      ∑ x, f x = f i + f j := fun f hf => by
    rw [Finset.sum_eq_add i j hij]
    · intro x _ hx; exact hf x hx.1 hx.2
    · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro hh; exact absurd (Finset.mem_univ _) hh
  by_cases ha1 : a = i
  · by_cases hb1 : b = i
    · subst ha1; subst hb1
      rw [key]
      · simp [jacobiRot_col_fst, hji]; ring
      · intro x hx1 hx2; simp [jacobiRot_col_fst, hx1, hx2]
    · by_cases hb2 : b = j
      · subst ha1; subst hb2
        rw [key]
        · simp [jacobiRot_col_fst, jacobiRot_col_snd hij, hji]; ring
        · intro x hx1 hx2; simp [jacobiRot_col_fst, hx1, hx2]
      · subst ha1
        rw [key]
        · simp [jacobiRot_col_fst, jacobiRot_col_other c s hb1 hb2, hji, hb1, Ne.symm hb1,
            Ne.symm hb2]
        · intro x hx1 hx2; simp [jacobiRot_col_fst, hx1, hx2]
  · by_cases ha2 : a = j
    · by_cases hb1 : b = i
      · subst ha2; subst hb1
        rw [key]
        · simp [jacobiRot_col_fst, jacobiRot_col_snd hij, hij, ha1]; ring
        · intro x hx1 hx2; simp [jacobiRot_col_fst, hx1, hx2]
      · by_cases hb2 : b = j
        · subst ha2; subst hb2
          rw [key]
          · simp [jacobiRot_col_snd hij, ha1]; ring
          · intro x hx1 hx2; simp [jacobiRot_col_snd hij, hx1, hx2]
        · subst ha2
          rw [key]
          · simp [jacobiRot_col_snd hij, jacobiRot_col_other c s hb1 hb2, hb2, Ne.symm hb1,
              Ne.symm hb2, ha1]
          · intro x hx1 hx2; simp [jacobiRot_col_snd hij, hx1, hx2]
    · have hsum : ∀ f : Fin n → ℝ, ∑ x, (if x = a then (1 : ℝ) else 0) * f x = f a := by
        intro f; simp
      simp only [ha1, ha2, ite_false]
      simp_rw [jacobiRot_col_other c s ha1 ha2]
      rw [hsum (fun x => jacobiRot n i j c s x b)]
      by_cases hb1 : b = i
      · subst hb1
        simp [jacobiRot_col_fst, ha1, ha2]
      · by_cases hb2 : b = j
        · subst hb2
          simp [jacobiRot_col_snd hij, ha1, ha2]
        · simp [jacobiRot_col_other c s hb1 hb2, hb1, hb2]

/-- `jacobiRot` is orthogonal when `c² + s² = 1` and `i ≠ j`: `Gᵀ G = 1`.
Proof: routine (`jacobiRot_col_inner`, then the cases on `a` and `b`). -/
theorem jacobiRot_transpose_mul {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (jacobiRot n i j c s)ᵀ * jacobiRot n i j c s = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [jacobiRot_col_inner hij c s a b, Matrix.one_apply]
  have hji : j ≠ i := fun e => hij e.symm
  by_cases ha1 : a = i
  · by_cases hb1 : b = i
    · simp [ha1, hb1, h]
    · simp [ha1, hb1, Ne.symm hb1]
  · by_cases ha2 : a = j
    · by_cases hb2 : b = j
      · simp [ha2, hb2, h]
      · simp [ha2, hb2, hji, Ne.symm hb2]
    · by_cases hb : b = i ∨ b = j
      · have : a ≠ b := fun e => by
          rcases hb with hb | hb
          · exact ha1 (by rw [e, hb])
          · exact ha2 (by rw [e, hb])
        simp [ha1, ha2, hb, this]
      · simp [ha1, ha2, hb]

/-- `jacobiRot` is orthogonal when `c² + s² = 1` and `i ≠ j`: `Gᵀ G = 1`, `G Gᵀ = 1`, and `G` is
in `Matrix.orthogonalGroup`.
Proof: routine (`jacobiRot_transpose_mul`; `Matrix.mul_eq_one_comm_of_equiv` for the other order;
`Matrix.mem_orthogonalGroup_iff'`). -/
theorem jacobiRot_orthogonal {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (jacobiRot n i j c s)ᵀ * jacobiRot n i j c s = 1 ∧
      jacobiRot n i j c s * (jacobiRot n i j c s)ᵀ = 1 ∧
      jacobiRot n i j c s ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have h1 := jacobiRot_transpose_mul hij h
  refine ⟨h1, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1, ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1

/-! ### The kernels -/

/-- The mirror of `Impl.LinearAlgebra.SVD.colDots`: `(α, β, γ) = (‖wᵢ‖², ‖wⱼ‖², wᵢᵀ wⱼ)` of the
columns `i, j` of `W`, as sums over the rows.
Proof: not applicable (definition). -/
noncomputable def colDotsT (W : Matrix (Fin p) (Fin n) ℝ) (i j : Fin n) : ℝ × ℝ × ℝ :=
  (∑ r, W r i ^ 2, ∑ r, W r j ^ 2, ∑ r, W r i * W r j)

/-- The mirror of `Impl.LinearAlgebra.SVD.skip`: the pair with `(α, β, γ)` is skipped when
`γ = 0 ∨ |γ| ≤ tol √(α β)`.
Proof: not applicable (definition). -/
def skipT (tol α β γ : ℝ) : Prop := γ = 0 ∨ |γ| ≤ tol * Real.sqrt (α * β)

/-- The mirror of `Impl.LinearAlgebra.SVD.rotation`: `(c, s)` with `ζ = (β - α) / (2 γ)`,
`t = sign ζ / (|ζ| + √(1 + ζ²))` (`sign 0 = 1`), `c = 1 / √(1 + t²)` and `s = c t`.
Proof: not applicable (definition). -/
noncomputable def rotationT (α β γ : ℝ) : ℝ × ℝ :=
  let zeta : ℝ := (β - α) / (2 * γ)
  let sgn : ℝ := if zeta < 0 then -1 else 1
  let t : ℝ := sgn / (|zeta| + Real.sqrt (1 + zeta ^ 2))
  let c : ℝ := 1 / Real.sqrt (1 + t ^ 2)
  (c, c * t)

/-- The mirror of `Impl.LinearAlgebra.SVD.rotateCols`: for every row `r`,
`(a[r, i], a[r, j]) ← (c a[r, i] - s a[r, j], s a[r, i] + c a[r, j])`, as the entry-wise update
(with the write to column `j` last, as in the Impl).
Proof: not applicable (definition). -/
noncomputable def rotateColsT (a : Matrix (Fin p) (Fin n) ℝ) (i j : Fin n) (c s : ℝ) :
    Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun r k =>
    if k = j then s * a r i + c * a r j
    else if k = i then c * a r i - s * a r j
    else a r k

/-- The state of a sweep: `(W, V, rot)`.
Proof: not applicable (definition). -/
abbrev JState (m n : ℕ) : Type := Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × Bool

open Classical in
/-- The mirror of `Impl.LinearAlgebra.SVD.pair`: `colDotsT`; if `skipT` nothing changes,
otherwise `rotationT`, `rotateColsT` on `W` and then on `V`, and `rot := true`.
Proof: not applicable (definition). -/
noncomputable def pairT (tol : ℝ) (i j : Fin n) (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (rot : Bool) : JState m n :=
  let d := colDotsT W i j
  if skipT tol d.1 d.2.1 d.2.2 then (W, V, rot)
  else
    let r := rotationT d.1 d.2.1 d.2.2
    (rotateColsT W i j r.1 r.2, rotateColsT V i j r.1 r.2, true)

/-- The step of the nested loops of `sweep` at the loop indices `i, j : ℕ` (both `< n` in the
loops; the `else` branch is never taken there): `pairT` on the state.
Proof: not applicable (definition). -/
noncomputable def pairAtT (tol : ℝ) (i j : ℕ) (S : JState m n) : JState m n :=
  if h : i < n ∧ j < n then pairT tol ⟨i, h.1⟩ ⟨j, h.2⟩ S.1 S.2.1 S.2.2 else S

/-- The inner loop of `Impl.LinearAlgebra.SVD.sweep` for the row `i`: the pairs `(i, j)` with
`j ∈ [i + 1, n)`, in increasing order of `j`.
Proof: not applicable (definition). -/
noncomputable def sweepRowT (tol : ℝ) (i : ℕ) (S : JState m n) : JState m n :=
  (List.range' (i + 1) (n - (i + 1))).foldl (fun S j => pairAtT tol i j S) S

/-- The mirror of `Impl.LinearAlgebra.SVD.sweep`: the pairs `(i, j)`, `i < j`, in the row-cyclic
order `(0, 1), (0, 2), …, (0, n - 1), (1, 2), …`, starting with `rot = false`.
Proof: not applicable (definition). -/
noncomputable def sweepT (tol : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    JState m n :=
  (List.range n).foldl (fun S i => sweepRowT tol i S) (W, V, false)

/-- The mirror of `Impl.LinearAlgebra.SVD.maxSweeps`: `maxIter`, or `30` for `maxIter = 0`.
Proof: not applicable (definition). -/
def maxSweepsT (maxIter : ℕ) : ℕ := if maxIter = 0 then 30 else maxIter

/-- The mirror of `Impl.LinearAlgebra.SVD.iterate`: fuel `0` returns `(W, V, its, false)`;
otherwise one `sweepT` and `its + 1`; `conv = true` if the sweep rotated nothing, else continue.
Proof: not applicable (definition). -/
noncomputable def iterateT (tol : ℝ) :
    ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℕ × Bool
  | 0, its, W, V => (W, V, its, false)
  | fuel + 1, its, W, V =>
    let r := sweepT tol W V
    if r.2.2 then iterateT tol fuel (its + 1) r.1 r.2.1 else (r.1, r.2.1, its + 1, true)

/-- `skipT` holds for the pair `(i, j)` of columns of `W`.
Proof: not applicable (definition). -/
def passT (tol : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : Prop :=
  skipT tol (colDotsT W i j).1 (colDotsT W i j).2.1 (colDotsT W i j).2.2

/-! ### The rotation -/

/-- `rotationT` has `c² + s² = 1`, for all inputs: `c = 1 / √(1 + t²)` and `s = c t`.
Proof: routine (`c² (1 + t²) = 1` as `√(1 + t²)² = 1 + t² > 0`). -/
theorem rotationT_sq (α β γ : ℝ) :
    (rotationT α β γ).1 ^ 2 + (rotationT α β γ).2 ^ 2 = 1 := by
  simp only [rotationT]
  generalize (if (β - α) / (2 * γ) < 0 then (-1 : ℝ) else 1) /
    (|(β - α) / (2 * γ)| + Real.sqrt (1 + ((β - α) / (2 * γ)) ^ 2)) = t
  have hx : 0 < 1 + t ^ 2 := by positivity
  have h := Real.sq_sqrt hx.le
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hx
  have e : (1 / Real.sqrt (1 + t ^ 2)) ^ 2 + (1 / Real.sqrt (1 + t ^ 2) * t) ^ 2 =
      (1 + t ^ 2) * (1 / Real.sqrt (1 + t ^ 2)) ^ 2 := by ring
  rw [e, div_pow, h, one_pow]
  field_simp

/-- The rotation of `rotateColsT` is the matrix product with `jacobiRot` (for `i ≠ j`).
Proof: routine (`mul_jacobiRot_apply`, the cases on the column). -/
theorem rotateColsT_eq_mul (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) (c s : ℝ) :
    rotateColsT W i j c s = W * jacobiRot n i j c s := by
  ext r k
  rw [mul_jacobiRot_apply W hij]
  unfold rotateColsT
  by_cases h1 : k = i
  · simp [h1, hij]
  · by_cases h2 : k = j
    · simp [h2, hij.symm]
    · simp [h1, h2]

/-! ### The invariant `W = A V`, `Vᵀ V = 1` -/

/-- The invariant of the sweeps: `W = A * V` and `Vᵀ * V = 1`.
Proof: not applicable (definition). -/
def JacInv (A W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W = A * V ∧ Vᵀ * V = 1

/-- A fold of `f` over `l` preserves `P` when every step on a member of `l` does.
Proof: routine (induction on `l`). -/
theorem foldl_preserves {α β : Type*} (P : α → Prop) (f : α → β → α) (l : List β)
    (hf : ∀ a b, b ∈ l → P a → P (f a b)) : ∀ a, P a → P (l.foldl f a) := by
  induction l with
  | nil => intro a h; exact h
  | cons x l ih =>
    intro a h
    exact ih (fun a b hb ha => hf a b (List.mem_cons_of_mem _ hb) ha) _ (hf a x (List.mem_cons_self) h)

/-- One pair keeps `W = A V` and `Vᵀ V = 1`, for `i ≠ j`: both are multiplied from the right by the
orthogonal `G = jacobiRot n i j c s` (`c² + s² = 1` by `rotationT_sq`).
Proof: routine (`rotateColsT_eq_mul`, `jacobiRot_transpose_mul`, `rotationT_sq`). -/
theorem pairT_inv {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n} (hij : i ≠ j) (tol : ℝ)
    {W : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (rot : Bool)
    (h : JacInv A W V) :
    JacInv A (pairT tol i j W V rot).1 (pairT tol i j W V rot).2.1 := by
  unfold pairT
  by_cases hs : skipT tol (colDotsT W i j).1 (colDotsT W i j).2.1 (colDotsT W i j).2.2
  · simpa [hs] using h
  · simp only [hs, ↓reduceIte]
    set r := rotationT (colDotsT W i j).1 (colDotsT W i j).2.1 (colDotsT W i j).2.2 with hr
    have hG := jacobiRot_transpose_mul hij (rotationT_sq (colDotsT W i j).1 (colDotsT W i j).2.1
      (colDotsT W i j).2.2)
    rw [← hr] at hG
    rw [rotateColsT_eq_mul W hij, rotateColsT_eq_mul V hij]
    refine ⟨?_, ?_⟩
    · rw [h.1, Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, h.2, Matrix.one_mul, hG]

/-- One loop step keeps the invariant for `i ≠ j`.
Proof: routine (`pairT_inv`; the `else` branch changes nothing). -/
theorem pairAtT_inv {A : Matrix (Fin m) (Fin n) ℝ} {i j : ℕ} (hij : i ≠ j) (tol : ℝ)
    {S : JState m n} (h : JacInv A S.1 S.2.1) :
    JacInv A (pairAtT tol i j S).1 (pairAtT tol i j S).2.1 := by
  unfold pairAtT
  split_ifs with hb
  · exact pairT_inv (fun e => hij (by simpa using congrArg Fin.val e)) tol _ h
  · exact h

/-- A row of a sweep keeps the invariant: the pairs `(i, j)` have `j ≥ i + 1`.
Proof: routine (`foldl_preserves`, `pairAtT_inv`). -/
theorem sweepRowT_inv {A : Matrix (Fin m) (Fin n) ℝ} (tol : ℝ) (i : ℕ) {S : JState m n}
    (h : JacInv A S.1 S.2.1) : JacInv A (sweepRowT tol i S).1 (sweepRowT tol i S).2.1 := by
  unfold sweepRowT
  exact foldl_preserves (fun S : JState m n => JacInv A S.1 S.2.1) _ _
    (fun S j hj hS => by
      obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hj
      exact pairAtT_inv (by omega) tol hS) S h

/-- A sweep keeps `W = A V` and `Vᵀ V = 1`.
Proof: routine (`foldl_preserves`, `sweepRowT_inv`). -/
theorem sweepT_inv {A : Matrix (Fin m) (Fin n) ℝ} (tol : ℝ) {W : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : JacInv A W V) :
    JacInv A (sweepT tol W V).1 (sweepT tol W V).2.1 := by
  unfold sweepT
  exact foldl_preserves (fun S : JState m n => JacInv A S.1 S.2.1) _ _
    (fun S i _ hS => sweepRowT_inv tol i hS) (W, V, false) h

/-- The sweep loop keeps `W = A V` and `Vᵀ V = 1`, for every `tol`, fuel and start.
Proof: routine (induction on the fuel, `sweepT_inv`). -/
theorem iterateT_inv {A : Matrix (Fin m) (Fin n) ℝ} (tol : ℝ) :
    ∀ (fuel its : ℕ) {W : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ},
      JacInv A W V →
      JacInv A (iterateT tol fuel its W V).1 (iterateT tol fuel its W V).2.1
  | 0, its, W, V, h => by simpa [iterateT] using h
  | fuel + 1, its, W, V, h => by
    have h1 := sweepT_inv tol h
    simp only [iterateT]
    split_ifs
    · exact iterateT_inv tol fuel (its + 1) h1
    · exact h1

/-! ### A sweep without rotation, and convergence -/

/-- One loop step that reports no rotation (`rot` stays `false`) changed nothing, and the pair
passes `skipT` (when the indices are in range).
Proof: routine (the two branches of `pairT`: a rotated pair sets `rot := true`). -/
theorem pairAtT_quiet (tol : ℝ) (i j : ℕ) (S : JState m n)
    (h : (pairAtT tol i j S).2.2 = false) :
    S.2.2 = false ∧ (pairAtT tol i j S).1 = S.1 ∧ (pairAtT tol i j S).2.1 = S.2.1 ∧
      ∀ (hi : i < n) (hj : j < n), passT tol S.1 ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold pairAtT at h ⊢
  by_cases hb : i < n ∧ j < n
  · simp only [hb, and_self, ↓reduceDIte] at h ⊢
    dsimp only [pairT] at h ⊢
    by_cases hs : skipT tol (colDotsT S.1 ⟨i, hb.1⟩ ⟨j, hb.2⟩).1 (colDotsT S.1 ⟨i, hb.1⟩ ⟨j, hb.2⟩).2.1
        (colDotsT S.1 ⟨i, hb.1⟩ ⟨j, hb.2⟩).2.2
    · simp only [hs, ↓reduceIte] at h ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals first | exact h | trivial | exact fun _ _ => hs
    · simp [hs] at h
  · simp only [hb, ↓reduceDIte] at h ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals first | exact h | trivial | exact fun hi hj => absurd ⟨hi, hj⟩ hb

/-- A fold of `pairAtT` over a list of index pairs that reports no rotation changed nothing, and
every pair of the list passes `skipT` at the start `W`.
Proof: routine (induction on the list, `pairAtT_quiet`). -/
theorem foldl_pairAtT_quiet (tol : ℝ) : ∀ (l : List (ℕ × ℕ)) (S : JState m n),
    (l.foldl (fun S p => pairAtT tol p.1 p.2 S) S).2.2 = false →
    S.2.2 = false ∧ (l.foldl (fun S p => pairAtT tol p.1 p.2 S) S).1 = S.1 ∧
      (l.foldl (fun S p => pairAtT tol p.1 p.2 S) S).2.1 = S.2.1 ∧
      ∀ p ∈ l, ∀ (hi : p.1 < n) (hj : p.2 < n), passT tol S.1 ⟨p.1, hi⟩ ⟨p.2, hj⟩
  | [], S, h => ⟨h, rfl, rfl, fun p hp => absurd hp (List.not_mem_nil)⟩
  | p :: l, S, h => by
    simp only [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := foldl_pairAtT_quiet tol l (pairAtT tol p.1 p.2 S) h
    obtain ⟨g1, g2, g3, g4⟩ := pairAtT_quiet tol p.1 p.2 S h1
    refine ⟨g1, h2.trans g2, h3.trans g3, ?_⟩
    intro q hq hi hj
    rcases List.mem_cons.mp hq with rfl | hq
    · exact g4 hi hj
    · have := h4 q hq hi hj
      rwa [g2] at this

/-- The row-cyclic list of the index pairs `(i, j)`, `i < j < n`.
Proof: not applicable (definition). -/
def pairsT (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range' (i + 1) (n - (i + 1))).map fun j => (i, j)

/-- The nested loops of `sweepT` are one fold over `pairsT n`.
Proof: routine (`List.foldl_flatMap`, `List.foldl_map`). -/
theorem sweepT_eq (tol : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    sweepT tol W V = (pairsT n).foldl (fun S p => pairAtT tol p.1 p.2 S) (W, V, false) := by
  simp [sweepT, sweepRowT, pairsT, List.foldl_flatMap, List.foldl_map]

/-- Every pair `i < j < n` is visited by a sweep.
Proof: routine (membership in the `flatMap`). -/
theorem mem_pairsT {i j : ℕ} (hij : i < j) (hj : j < n) : (i, j) ∈ pairsT n := by
  simp only [pairsT, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range']
  exact ⟨i, by omega, j, ⟨j - (i + 1), by omega, by omega⟩, rfl⟩

/-- A sweep that reports no rotation (`rot = false`) leaves `W` and `V` unchanged, and every pair
`i < j` passes `skipT` at that `W`.
Proof: routine (`sweepT_eq`, `foldl_pairAtT_quiet`, `mem_pairsT`). -/
theorem sweepT_rot_false (tol : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : (sweepT tol W V).2.2 = false) :
    (sweepT tol W V).1 = W ∧ (sweepT tol W V).2.1 = V ∧ ∀ i j : Fin n, i < j → passT tol W i j := by
  rw [sweepT_eq] at h ⊢
  obtain ⟨_, h2, h3, h4⟩ := foldl_pairAtT_quiet tol (pairsT n) (W, V, false) h
  refine ⟨h2, h3, fun i j hij => ?_⟩
  exact h4 (i.val, j.val) (mem_pairsT hij j.2) i.2 j.2

/-- On `conv = true` every pair `i < j` passes `skipT` at the returned `W`: the stopping test of
the base docstring holds for all pairs.
Proof: routine (induction on the fuel; the last sweep reported no rotation: `sweepT_rot_false`). -/
theorem iterateT_conv (tol : ℝ) : ∀ (fuel its : ℕ) (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ), (iterateT tol fuel its W V).2.2.2 = true →
    ∀ i j : Fin n, i < j → passT tol (iterateT tol fuel its W V).1 i j
  | 0, its, W, V, h => by simp [iterateT] at h
  | fuel + 1, its, W, V, h => by
    simp only [iterateT] at h ⊢
    by_cases hr : (sweepT tol W V).2.2 = true
    · simp only [hr, ↓reduceIte] at h ⊢
      exact iterateT_conv tol fuel (its + 1) _ _ h
    · have hr' : (sweepT tol W V).2.2 = false := by simpa using hr
      simp only [hr]
      obtain ⟨h1, _, h3⟩ := sweepT_rot_false tol W V hr'
      rw [h1]
      exact h3

/-! ### The rotated pair is orthogonal -/

/-- For `γ ≠ 0` the rotation makes the Gram entry of the rotated pair vanish:
`c s (α - β) + (c² - s²) γ = 0`.
Proof: routine (`t² + 2 ζ t - 1 = 0` from `sign ζ · ζ = |ζ|` and `√(1 + ζ²)² = 1 + |ζ|²`, then
`c² (1 + t²) = 1`). -/
theorem rotationT_orth (α β γ : ℝ) (hγ : γ ≠ 0) :
    (rotationT α β γ).1 * (rotationT α β γ).2 * (α - β) +
      ((rotationT α β γ).1 ^ 2 - (rotationT α β γ).2 ^ 2) * γ = 0 := by
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ
  simp only [rotationT]
  set ζ : ℝ := (β - α) / (2 * γ) with hζ
  set sgn : ℝ := if ζ < 0 then -1 else 1 with hsgn
  set r : ℝ := Real.sqrt (1 + ζ ^ 2) with hr
  have hs2 : sgn ^ 2 = 1 := by
    rw [hsgn]; split_ifs <;> norm_num
  have hz : ζ * sgn = |ζ| := by
    rw [hsgn]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hr2 : r ^ 2 = 1 + |ζ| ^ 2 := by
    rw [hr, Real.sq_sqrt (by positivity), sq_abs]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hpos : 0 < |ζ| + r := by
    have : 1 ≤ r := by nlinarith [abs_nonneg ζ]
    linarith [abs_nonneg ζ]
  set t : ℝ := sgn / (|ζ| + r) with ht
  have key : t ^ 2 + 2 * ζ * t - 1 = 0 := by
    rw [ht]
    field_simp
    linear_combination hs2 + 2 * (|ζ| + r) * hz - hr2
  have hx : 0 < 1 + t ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hx
  have hsq := Real.sq_sqrt hx.le
  have hβα : 2 * ζ * γ = β - α := by
    rw [hζ]; field_simp
  have hc2 : (1 / Real.sqrt (1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [div_pow, hsq, one_pow]
  set c : ℝ := 1 / Real.sqrt (1 + t ^ 2) with hc
  have e : c * (c * t) * (α - β) + (c ^ 2 - (c * t) ^ 2) * γ =
      c ^ 2 * (t * (α - β) + (1 - t ^ 2) * γ) := by ring
  rw [e]
  have : t * (α - β) + (1 - t ^ 2) * γ = 0 := by
    have h1 : 1 - t ^ 2 = 2 * ζ * t := by linarith
    rw [h1]
    have : 2 * ζ * t * γ = t * (β - α) := by rw [← hβα]; ring
    nlinarith
  rw [this, mul_zero]

/-- The Gram entry `γ'` of the columns `i, j` after `rotateColsT W i j c s`:
`c s (α - β) + (c² - s²) γ`.
Proof: routine (the new columns are `c wᵢ - s wⱼ` and `s wᵢ + c wⱼ`; expand the sum). -/
theorem colDotsT_rotateColsT_gamma (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (c s : ℝ) :
    (colDotsT (rotateColsT W i j c s) i j).2.2 =
      c * s * ((colDotsT W i j).1 - (colDotsT W i j).2.1) +
        (c ^ 2 - s ^ 2) * (colDotsT W i j).2.2 := by
  simp only [colDotsT, rotateColsT, Matrix.of_apply, hij, ↓reduceIte]
  have : ∀ r : Fin p, (c * W r i - s * W r j) * (s * W r i + c * W r j) =
      c * s * W r i ^ 2 - c * s * W r j ^ 2 + (c ^ 2 - s ^ 2) * (W r i * W r j) := by
    intro r; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- For `γ ≠ 0` the rotated pair is orthogonal: the columns `i, j` of
`rotateColsT W i j c s` have Gram entry `0` for `(c, s) = rotationT α β γ` (the claim of the base
`svd` docstring that a rotation makes `wᵢᵀ wⱼ = 0` at `ℝ`).
Proof: routine (`colDotsT_rotateColsT_gamma`, `rotationT_orth`). -/
theorem rotationT_orth_pair (W : Matrix (Fin p) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (hγ : (colDotsT W i j).2.2 ≠ 0) :
    (colDotsT (rotateColsT W i j (rotationT (colDotsT W i j).1 (colDotsT W i j).2.1
      (colDotsT W i j).2.2).1 (rotationT (colDotsT W i j).1 (colDotsT W i j).2.1
      (colDotsT W i j).2.2).2) i j).2.2 = 0 := by
  rw [colDotsT_rotateColsT_gamma W hij]
  exact rotationT_orth _ _ _ hγ

end SciLean.Theory.LinearAlgebra.SVD
