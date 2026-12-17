/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.QR
public import SciLean.LinearAlgebra.Internal.Theory.Rotation
public import SciLean.LinearAlgebra.Internal.Theory.Schur

/-!
# Theory: one Francis double-shift step

Mathlib only: no NumLean, no `Impl`. `francisStepT T Q lo hi h exc` mirrors
`Impl.LinearAlgebra.Schur.francisStep` at `ℝ`, formula by formula, on the iterate `T` and the
accumulated factor `Q` (the work vector of the Impl is not part of the state):

* the shift data `(s, p)` (sum and product of the shifts), normal or exceptional (`dlahqr`:
  `w = |t[m, m-1]| + |t[m-1, m-2]|`, `h = 0.75 w + t[m, m]`, `s = h + h`, `p = h² + 0.4375 w²`);
* the first column `(x₀, y₀, z₀)` of `(T - σ₁)(T - σ₂)` (Golub–Van Loan Alg. 7.5.1);
* the reflector loop `chaseLoop` over `k = lo, …, hi - 2` (`bulgeT` mirrors `bulge`, `chaseT`
  mirrors `chase`): the vector `(x, y, z)` embedded at the rows `k, k + 1, k + 2` (`bulgeVec`),
  its Householder data with pivot `k` (`belowSq`, `houseBeta`, `houseTau`, `houseVec` of
  `Theory/QR.lean`), and, unless `belowSq = 0`, `P * T`, the write of column `k - 1` (`β` at row
  `k`, zeros below it in the rows of the reflector), `· * P` and `Q * P`.

The proofs hold for every shift data: the statements about `chaseLoop` take any `(x₀, y₀, z₀)`.

* `chaseT_eq`: when column `k - 1` of `T` agrees with `bulgeVec` from row `k` down, the write is a
  no-op (`reflector_house_mulVec`), so a reflector step is `(P T P, Q P)`, with `P` symmetric and
  an involution (`houseTau_orth`).
* `ChaseInv lo hi k T` is the bulge invariant: before the reflector `k > lo`, `T` is upper
  Hessenberg except at `(k+1, k-1)`, `(k+2, k-1)` and `(k+2, k)` (rows `< hi`), and the entries
  `T[lo, lo-1]` and `T[hi, hi-1]` are `0`. `chaseInv_conj` carries it over one reflector, through
  the support lemmas `reflector_mul_apply_out`, `mul_reflector_apply_out`,
  `reflector_mul_apply_colZero` and `mul_reflector_apply_rowZero` (a reflector whose vector lives
  on the rows `[k, k + r)` moves only those rows, or columns, and fixes a column, or row, that
  vanishes there).
* `chaseLoop_spec` runs the loop; `francisStepT_similar` (`francisStepT = (Pᵀ T P, Q P)` with
  `Pᵀ P = 1`) and `francisStep_spec` (the result is upper Hessenberg, `T[lo, lo-1]` and
  `T[hi, hi-1]` stay `0`, and the subdiagonal entries outside the window are unchanged) are the
  results, for an upper Hessenberg `T` with those two entries `0`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Schur

open SciLean.LinearAlgebra SciLean.Theory.LinearAlgebra.Householder
  SciLean.Theory.LinearAlgebra.QR Matrix

variable {n : ℕ}

/-! ### The step, formula by formula -/

/-- The vector `(x, y, z)` embedded at the rows `k, k + 1, k + 2` (the entries that do not exist
for `k + 2 ≥ n` are dropped), `0` elsewhere.
Proof: not applicable (definition). -/
noncomputable def bulgeVec (n k : ℕ) (x y z : ℝ) : Fin n → ℝ := fun i =>
  if (i : ℕ) = k then x else if (i : ℕ) = k + 1 then y else if (i : ℕ) = k + 2 then z else 0

/-- One reflector of the bulge chase, the mirror of `Impl.LinearAlgebra.Schur.chase`, on the rows
and columns `[k, k + r)` (`r = 3`, or `r = 2` with `z = 0` at the bottom of the window). With
`u = bulgeVec n k x y z` and the pivot `k`: if `belowSq u k = 0` (`y² + z² = 0`) nothing changes.
Otherwise, with `P = reflector (houseTau u k) (houseVec u k)` (`β = houseBeta u k`,
`τ = (β - x) / β`, `v = (1, y / (x - β), z / (x - β))` at the rows `k, k + 1, k + 2`):
`T₁ = P * T` (`reflectRows`); for `write` (and `k > 0`) the column `k - 1` of `T₁` on the rows
`[k, k + r)` is overwritten by `β` at row `k` and `0` below (`setBulge`); then `(T₂ * P, Q * P)`
(`reflectCols` on `T` and on `Q`).
Proof: not applicable (definition). -/
noncomputable def chaseT (T Q : Matrix (Fin n) (Fin n) ℝ) (k r : ℕ)
    (h : 2 ≤ r ∧ r ≤ 3 ∧ k + r ≤ n) (write : Bool) (x y z : ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let pk : Fin n := ⟨k, by omega⟩
  let u : Fin n → ℝ := bulgeVec n k x y z
  if belowSq u pk = 0 then (T, Q)
  else
    let P := reflector (houseTau u pk) (houseVec u pk)
    let T₁ := P * T
    let T₂ : Matrix (Fin n) (Fin n) ℝ :=
      if write = true ∧ 0 < k then
        Matrix.of fun i c =>
          if (c : ℕ) + 1 = k ∧ k ≤ (i : ℕ) ∧ (i : ℕ) < k + r then
            (if (i : ℕ) = k then houseBeta u pk else 0)
          else T₁ i c
      else T₁
    (T₂ * P, Q * P)

/-- The reflector `k` of the bulge chase on the window `[lo, hi)`, the mirror of
`Impl.LinearAlgebra.Schur.bulge`: `r = 3` for `k + 3 ≤ hi` and `r = 2` for `k = hi - 2`. At
`k = lo` the vector is the first column `(x₀, y₀, z₀)` and nothing is written; for `k > lo` it is
`(T[k, k-1], T[k+1, k-1], T[k+2, k-1])` (`z = 0` for `r = 2`), and column `k - 1` is written.
Proof: not applicable (definition). -/
noncomputable def bulgeT (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n)
    (k : ℕ) (hk : lo ≤ k ∧ k + 2 ≤ hi) (x0 y0 z0 : ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  if h3 : k + 3 ≤ hi then
    if k = lo then chaseT T Q k 3 ⟨by omega, by omega, by omega⟩ false x0 y0 z0
    else
      let x : ℝ := T ⟨k, by omega⟩ ⟨k - 1, by omega⟩
      let y : ℝ := T ⟨k + 1, by omega⟩ ⟨k - 1, by omega⟩
      let z : ℝ := T ⟨k + 2, by omega⟩ ⟨k - 1, by omega⟩
      chaseT T Q k 3 ⟨by omega, by omega, by omega⟩ true x y z
  else
    let x : ℝ := T ⟨k, by omega⟩ ⟨k - 1, by omega⟩
    let y : ℝ := T ⟨k + 1, by omega⟩ ⟨k - 1, by omega⟩
    chaseT T Q k 2 ⟨by omega, by omega, by omega⟩ true x y 0

/-- The reflector loop of `Impl.LinearAlgebra.Schur.francisStep` as a recurrence: `chaseLoop … k`
is the state after the loop indices `< k`, where an index `j` runs `bulgeT` when
`lo ≤ j ∧ j + 2 ≤ hi` (the loop `lo...(hi - 1)`) and is skipped otherwise.
Proof: not applicable (definition). -/
noncomputable def chaseLoop (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ)
    (h : lo + 3 ≤ hi ∧ hi ≤ n) (x0 y0 z0 : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | 0 => (T, Q)
  | k + 1 =>
    if hk : lo ≤ k ∧ k + 2 ≤ hi then
      bulgeT (chaseLoop T Q lo hi h x0 y0 z0 k).1 (chaseLoop T Q lo hi h x0 y0 z0 k).2 lo hi h k
        hk x0 y0 z0
    else chaseLoop T Q lo hi h x0 y0 z0 k

/-- One Francis double-shift step at `ℝ`, the mirror of `Impl.LinearAlgebra.Schur.francisStep`, on
the window `[lo, hi)` of `T`, accumulated into `Q`; `m = hi - 1`. The shift data: for `exc`,
`w = |t[m, m-1]| + |t[m-1, m-2]|`, `h = 0.75 w + t[m, m]`, `s = h + h`, `p = h² + 0.4375 w²`;
otherwise `s = t[m-1, m-1] + t[m, m]`, `p = t[m-1, m-1] t[m, m] - t[m-1, m] t[m, m-1]`. The first
column: `x₀ = t[lo, lo]² + t[lo, lo+1] t[lo+1, lo] - s t[lo, lo] + p`,
`y₀ = t[lo+1, lo] (t[lo, lo] + t[lo+1, lo+1] - s)`, `z₀ = t[lo+1, lo] t[lo+2, lo+1]`. Then the
reflector loop `chaseLoop` over the indices `< hi - 1`.
Proof: not applicable (definition). -/
noncomputable def francisStepT (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ)
    (h : lo + 3 ≤ hi ∧ hi ≤ n) (exc : Bool) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let m : Fin n := ⟨hi - 1, by omega⟩
  let m1 : Fin n := ⟨hi - 2, by omega⟩
  let m2 : Fin n := ⟨hi - 3, by omega⟩
  let tmm : ℝ := T m m
  let tmm1 : ℝ := T m m1
  let tm1m1 : ℝ := T m1 m1
  let tm1m : ℝ := T m1 m
  let sp : ℝ × ℝ :=
    if exc then
      let w : ℝ := |tmm1| + |T m1 m2|
      let hh : ℝ := (0.75 : ℝ) * w + tmm
      (hh + hh, hh ^ 2 + (0.4375 : ℝ) * w ^ 2)
    else (tm1m1 + tmm, tm1m1 * tmm - tm1m * tmm1)
  let s : ℝ := sp.1
  let p : ℝ := sp.2
  let l0 : Fin n := ⟨lo, by omega⟩
  let l1 : Fin n := ⟨lo + 1, by omega⟩
  let l2 : Fin n := ⟨lo + 2, by omega⟩
  let t00 : ℝ := T l0 l0
  let t01 : ℝ := T l0 l1
  let t10 : ℝ := T l1 l0
  let t11 : ℝ := T l1 l1
  let t21 : ℝ := T l2 l1
  let x0 : ℝ := t00 ^ 2 + t01 * t10 - s * t00 + p
  let y0 : ℝ := t10 * (t00 + t11 - s)
  let z0 : ℝ := t10 * t21
  chaseLoop T Q lo hi h x0 y0 z0 (hi - 1)

/-- `francisStepT` is the reflector loop for some first column `(x₀, y₀, z₀)`.
Proof: routine (unfold). -/
theorem francisStepT_eq (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n)
    (exc : Bool) : ∃ x0 y0 z0 : ℝ,
      francisStepT T Q lo hi h exc = chaseLoop T Q lo hi h x0 y0 z0 (hi - 1) :=
  ⟨_, _, _, rfl⟩

/-! ### Reflectors supported on a block of rows -/

section Support

variable {k r : ℕ} {τ : ℝ} {v : Fin n → ℝ}

/-- The entries of `(1 - τ v vᵀ) M`.
Proof: routine (`Matrix.sub_mul`, `Matrix.mul_apply`, `vecMulVec_apply`). -/
theorem reflector_mul_apply' (τ : ℝ) (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i c : Fin n) :
    (reflector τ v * M) i c = M i c - τ * v i * ∑ j, v j * M j c := by
  rw [reflector, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The entries of `M (1 - τ v vᵀ)`.
Proof: routine (`Matrix.mul_sub`, `Matrix.mul_apply`, `vecMulVec_apply`). -/
theorem mul_reflector_apply' (τ : ℝ) (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i c : Fin n) :
    (M * reflector τ v) i c = M i c - τ * (∑ j, M i j * v j) * v c := by
  rw [reflector, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A row outside the support `[k, k + r)` of `v` is not moved: `((1 - τ v vᵀ) M) i c = M i c`.
Proof: routine (`reflector_mul_apply'`, `v i = 0`). -/
theorem reflector_mul_apply_out (hv : ∀ j : Fin n, ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r) → v j = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (hi : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) < k + r)) (c : Fin n) :
    (reflector τ v * M) i c = M i c := by
  rw [reflector_mul_apply', hv i hi]; ring

/-- A column outside the support `[k, k + r)` of `v` is not moved: `(M (1 - τ v vᵀ)) i c = M i c`.
Proof: routine (`mul_reflector_apply'`, `v c = 0`). -/
theorem mul_reflector_apply_out (hv : ∀ j : Fin n, ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r) → v j = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {c : Fin n} (hc : ¬ (k ≤ (c : ℕ) ∧ (c : ℕ) < k + r)) :
    (M * reflector τ v) i c = M i c := by
  rw [mul_reflector_apply', hv c hc]; ring

/-- A column that vanishes on the support `[k, k + r)` of `v` is fixed by `1 - τ v vᵀ` from the
left.
Proof: routine (`vᵀ M[:, c] = 0` termwise). -/
theorem reflector_mul_apply_colZero
    (hv : ∀ j : Fin n, ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r) → v j = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (i c : Fin n)
    (hM : ∀ j : Fin n, k ≤ (j : ℕ) → (j : ℕ) < k + r → M j c = 0) :
    (reflector τ v * M) i c = M i c := by
  rw [reflector_mul_apply']
  have : ∑ j, v j * M j c = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : k ≤ (j : ℕ) ∧ (j : ℕ) < k + r
    · rw [hM j hj.1 hj.2, mul_zero]
    · rw [hv j hj, zero_mul]
  rw [this]; ring

/-- A row that vanishes on the support `[k, k + r)` of `v` is fixed by `1 - τ v vᵀ` from the
right.
Proof: routine (`M[i, :] v = 0` termwise). -/
theorem mul_reflector_apply_rowZero
    (hv : ∀ j : Fin n, ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r) → v j = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (i c : Fin n)
    (hM : ∀ j : Fin n, k ≤ (j : ℕ) → (j : ℕ) < k + r → M i j = 0) :
    (M * reflector τ v) i c = M i c := by
  rw [mul_reflector_apply']
  have : ∑ j, M i j * v j = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases hj : k ≤ (j : ℕ) ∧ (j : ℕ) < k + r
    · rw [hM j hj.1 hj.2, zero_mul]
    · rw [hv j hj, mul_zero]
  rw [this]; ring

/-- The reflector moves the entries with a row or a column in its support only: an entry
`(i, c)` with both outside `[k, k + r)` is unchanged by `T ↦ P T P`.
Proof: routine (`mul_reflector_apply_out`, `reflector_mul_apply_out`). -/
theorem conj_apply_out (hv : ∀ j : Fin n, ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r) → v j = 0)
    (T : Matrix (Fin n) (Fin n) ℝ) {i c : Fin n} (hi : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) < k + r))
    (hc : ¬ (k ≤ (c : ℕ) ∧ (c : ℕ) < k + r)) :
    (reflector τ v * T * reflector τ v) i c = T i c := by
  rw [mul_reflector_apply_out hv _ i hc, reflector_mul_apply_out hv T hi]

/-- If column `c` of `M` agrees with `u` from row `k` down and `v` vanishes above row `k`, then
column `c` of `(1 - τ v vᵀ) M` agrees with `(1 - τ v vᵀ) u` from row `k` down.
Proof: routine (`vᵀ M[:, c] = vᵀ u` termwise; `reflector_mul_apply'`, `reflector_mulVec`). -/
theorem reflector_mul_eq_mulVec {u : Fin n → ℝ} (hv : ∀ j : Fin n, (j : ℕ) < k → v j = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n) (hM : ∀ j : Fin n, k ≤ (j : ℕ) → M j c = u j)
    (i : Fin n) (hi : k ≤ (i : ℕ)) : (reflector τ v * M) i c = (reflector τ v *ᵥ u) i := by
  rw [reflector_mul_apply', reflector_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [hM i hi]
  have : ∑ j, v j * M j c = ∑ j, v j * u j := Finset.sum_congr rfl fun j _ => by
    by_cases hj : (j : ℕ) < k
    · simp [hv j hj]
    · rw [hM j (by omega)]
  rw [this]; ring

end Support

/-! ### The bulge invariant -/

/-- The positions `(i, c)` below the first subdiagonal where the bulge may be nonzero before the
reflector `k` of the chase on `[lo, hi)`: for `k > lo`, `(k+1, k-1)`, `(k+2, k-1)` and `(k+2, k)`,
in the rows `< hi`.
Proof: not applicable (definition). -/
def InBulge (lo hi k i c : ℕ) : Prop :=
  lo < k ∧ i < hi ∧ ((i = k + 1 ∧ c + 1 = k) ∨ (i = k + 2 ∧ c + 1 = k) ∨ (i = k + 2 ∧ c = k))

/-- The bulge invariant before the reflector `k` of the chase on `[lo, hi)`: `T` vanishes below
the first subdiagonal except at the bulge (`InBulge`), and `T[lo, lo-1] = T[hi, hi-1] = 0` (when
these entries exist).
Proof: not applicable (definition). -/
def ChaseInv (lo hi k : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i c : Fin n, (c : ℕ) + 1 < i → ¬ InBulge lo hi k i c → T i c = 0) ∧
    (∀ i c : Fin n, (i : ℕ) = lo → (c : ℕ) + 1 = lo → T i c = 0) ∧
    (∀ i c : Fin n, (i : ℕ) = hi → (c : ℕ) + 1 = hi → T i c = 0)

/-- One reflector keeps the bulge invariant, moving the bulge one column down: if `P = 1 - τ v vᵀ`
has its vector on the rows `[k, k + r)` (`r = 3` with `k + 3 ≤ hi`, or `r = 2` with
`k + 2 = hi`), `ChaseInv lo hi k T` holds, and, for `k > lo`, `P T` vanishes in column `k - 1`
below row `k` (the reflector annihilates the bulge), then `ChaseInv lo hi (k + 1) (P T P)`.
Proof: routine (index case analysis). An entry `(i, c)` below the first subdiagonal of `P T P`
with `c` in the support has `i ≥ k + 2`: inside the support it is the new bulge `(k+2, k)`; below
it, row `i` of `P T` is row `i` of `T`, which vanishes on the support
(`mul_reflector_apply_rowZero`) except for `i = k + 3 < hi`, again the new bulge. With `c` outside
the support the right factor does nothing (`mul_reflector_apply_out`); column `k - 1` is
annihilated for `k > lo`, a column `c < k - 1` (or `c = lo - 1` for `k = lo`, by `T[lo, lo-1] = 0`)
vanishes on the support (`reflector_mul_apply_colZero`), and for `i` outside the support nothing
moves (`reflector_mul_apply_out`). Column `lo - 1` and row `hi` vanish on the support, so
`T[lo, lo-1]` and `T[hi, hi-1]` stay `0`. -/
theorem chaseInv_conj {lo hi k r : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ} {v : Fin n → ℝ}
    (hk : lo ≤ k) (hr : (r = 3 ∧ k + 3 ≤ hi) ∨ (r = 2 ∧ k + 2 = hi))
    (hv : ∀ j : Fin n, ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r) → v j = 0)
    (hT : ChaseInv lo hi k T)
    (hkill : lo < k → ∀ i c : Fin n, (c : ℕ) + 1 = k → k < (i : ℕ) →
      (reflector τ v * T) i c = 0) :
    ChaseInv lo hi (k + 1) (reflector τ v * T * reflector τ v) := by
  obtain ⟨hz, hlo, hhi⟩ := hT
  have hcolLo : ∀ c : Fin n, (c : ℕ) + 1 = lo → ∀ j : Fin n, k ≤ (j : ℕ) → (j : ℕ) < k + r →
      T j c = 0 := by
    intro c hc j hj1 hj2
    by_cases hj : (j : ℕ) = lo
    · exact hlo j c hj hc
    · exact hz j c (by omega) (by unfold InBulge; omega)
  have hrowHi : ∀ i : Fin n, (i : ℕ) = hi → ∀ j : Fin n, k ≤ (j : ℕ) → (j : ℕ) < k + r →
      T i j = 0 := by
    intro i hiE j hj1 hj2
    by_cases hj : (j : ℕ) + 1 = hi
    · exact hhi i j hiE hj
    · exact hz i j (by omega) (by unfold InBulge; omega)
  refine ⟨fun i c hic hnb => ?_, fun i c hiE hcE => ?_, fun i c hiE hcE => ?_⟩
  · unfold InBulge at hnb
    by_cases hcS : k ≤ (c : ℕ) ∧ (c : ℕ) < k + r
    · by_cases hiS : k ≤ (i : ℕ) ∧ (i : ℕ) < k + r
      · exfalso; omega
      · have hrow : ∀ j : Fin n, k ≤ (j : ℕ) → (j : ℕ) < k + r →
            (reflector τ v * T) i j = 0 := by
          intro j hj1 hj2
          rw [reflector_mul_apply_out hv T hiS]
          by_cases hih : (i : ℕ) = hi
          · exact hrowHi i hih j hj1 hj2
          · exact hz i j (by omega) (by unfold InBulge; omega)
        rw [mul_reflector_apply_rowZero hv _ i c hrow]
        exact hrow c hcS.1 hcS.2
    · rw [mul_reflector_apply_out hv _ i hcS]
      by_cases hc1 : (c : ℕ) + 1 = k ∧ lo < k
      · exact hkill hc1.2 i c hc1.1 (by omega)
      · by_cases hiS : k ≤ (i : ℕ) ∧ (i : ℕ) < k + r
        · rw [reflector_mul_apply_colZero hv T i c ?_]
          · exact hz i c hic (by unfold InBulge; omega)
          · intro j hj1 hj2
            by_cases hj : (j : ℕ) = lo ∧ (c : ℕ) + 1 = lo
            · exact hlo j c hj.1 hj.2
            · exact hz j c (by omega) (by unfold InBulge; omega)
        · rw [reflector_mul_apply_out hv T hiS]
          exact hz i c hic (by unfold InBulge; omega)
  · have hcS : ¬ (k ≤ (c : ℕ) ∧ (c : ℕ) < k + r) := by omega
    rw [mul_reflector_apply_out hv _ i hcS, reflector_mul_apply_colZero hv T i c (hcolLo c hcE)]
    exact hlo i c hiE hcE
  · have hiS : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) < k + r) := by omega
    rw [mul_reflector_apply_rowZero hv _ i c ?_, reflector_mul_apply_out hv T hiS]
    · exact hhi i c hiE hcE
    · intro j hj1 hj2
      rw [reflector_mul_apply_out hv T hiS]
      exact hrowHi i hiE j hj1 hj2

/-! ### One reflector -/

/-- The reflector of `chaseT`: `1 - τ v vᵀ` with the Householder data of `bulgeVec n k x y z` at
the pivot `k`.
Proof: not applicable (definition). -/
noncomputable def chaseRefl (n k : ℕ) (hk : k < n) (x y z : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  reflector (houseTau (bulgeVec n k x y z) ⟨k, hk⟩) (houseVec (bulgeVec n k x y z) ⟨k, hk⟩)

/-- The reflector of `chaseT` is symmetric and an involution, hence orthogonal.
Proof: routine (`reflector_transpose`, `reflector_mul_self` with `houseTau_orth`). -/
theorem chaseRefl_orth (n k : ℕ) (hk : k < n) (x y z : ℝ) :
    (chaseRefl n k hk x y z)ᵀ = chaseRefl n k hk x y z ∧
      chaseRefl n k hk x y z * chaseRefl n k hk x y z = 1 :=
  ⟨reflector_transpose _ _, reflector_mul_self (houseTau_orth _ _)⟩

/-- The vector of the reflector of `chaseT` lives on the rows `[k, k + r)`: it vanishes above the
pivot, and below `k + r` because `bulgeVec` does (`z = 0` when `r = 2`).
Proof: routine (`houseVec`, `bulgeVec`). -/
theorem houseVec_bulgeVec_support {k r : ℕ} (hk : k < n) {x y z : ℝ} (hr : r = 3 ∨ (r = 2 ∧ z = 0))
    (j : Fin n) (hj : ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) < k + r)) :
    houseVec (bulgeVec n k x y z) ⟨k, hk⟩ j = 0 := by
  by_cases hjk : (j : ℕ) < k
  · simp [houseVec, Fin.lt_def, hjk]
  · have h1 : ¬ j < (⟨k, hk⟩ : Fin n) := by simp [Fin.lt_def]; omega
    have h2 : j ≠ (⟨k, hk⟩ : Fin n) := by intro e; simp [Fin.ext_iff] at e; omega
    have hu : bulgeVec n k x y z j = 0 := by
      unfold bulgeVec
      rcases hr with rfl | ⟨rfl, rfl⟩ <;> split_ifs <;> first | rfl | omega
    simp [houseVec, h1, h2, hu]

/-- If column `c` of `T` agrees with `bulgeVec n k x y z` from row `k` down, the reflector of
`chaseT` maps it to `β` at row `k` (`houseDiag`) and `0` below.
Proof: routine (`reflector_mul_eq_mulVec`, `reflector_house_mulVec`). -/
theorem chaseRefl_mul_col (T : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < n) {x y z : ℝ}
    (c : Fin n) (hcol : ∀ i : Fin n, k ≤ (i : ℕ) → T i c = bulgeVec n k x y z i)
    (i : Fin n) (hi : k ≤ (i : ℕ)) :
    (chaseRefl n k hk x y z * T) i c =
      if (i : ℕ) = k then houseDiag (bulgeVec n k x y z) ⟨k, hk⟩ else 0 := by
  unfold chaseRefl
  rw [reflector_mul_eq_mulVec (k := k) (fun j hj => by simp [houseVec, Fin.lt_def, hj]) T c hcol i hi,
    reflector_house_mulVec]
  have h1 : ¬ i < (⟨k, hk⟩ : Fin n) := by simp [Fin.lt_def]; omega
  by_cases hik : (i : ℕ) = k
  · have : i = ⟨k, hk⟩ := Fin.ext hik
    simp [this]
  · have h2 : i ≠ (⟨k, hk⟩ : Fin n) := by intro e; simp [Fin.ext_iff] at e; omega
    simp [h1, h2, hik]

/-- The write of column `k - 1` in `chaseT` is a no-op when that column of `T` agrees with
`bulgeVec n k x y z` from row `k` down, so `chaseT` is `(P T P, Q P)` for its reflector `P`
(also when `belowSq = 0`, where `P = 1`).
Proof: routine (`chaseRefl_mul_col`: column `k - 1` of `P T` is `houseDiag = β` at row `k` and `0`
below; `houseTau = 0` and `reflector_zero_tau` for `belowSq = 0`). -/
theorem chaseT_eq (T Q : Matrix (Fin n) (Fin n) ℝ) (k r : ℕ) (h : 2 ≤ r ∧ r ≤ 3 ∧ k + r ≤ n)
    (write : Bool) (x y z : ℝ)
    (hcol : write = true → 0 < k → ∀ i c : Fin n, (c : ℕ) + 1 = k → k ≤ (i : ℕ) →
      T i c = bulgeVec n k x y z i) :
    chaseT T Q k r h write x y z =
      (chaseRefl n k (by omega) x y z * T * chaseRefl n k (by omega) x y z,
        Q * chaseRefl n k (by omega) x y z) := by
  have hk : k < n := by omega
  unfold chaseT
  by_cases hs : belowSq (bulgeVec n k x y z) ⟨k, hk⟩ = 0
  · have hτ : houseTau (bulgeVec n k x y z) ⟨k, hk⟩ = 0 := by simp [houseTau, hs]
    simp only [hs, ite_true, chaseRefl, hτ, reflector_zero_tau, Matrix.mul_one, Matrix.one_mul]
  · simp only [hs, ite_false]
    refine Prod.ext ?_ rfl
    show _ * _ = _ * _
    congr 1
    split_ifs with hw
    · ext i c
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · rw [chaseRefl_mul_col T hk c (hcol hw.1 hw.2 · c h1.1) i h1.2.1]
        simp [h2, houseDiag, hs]
      · rw [chaseRefl_mul_col T hk c (hcol hw.1 hw.2 · c h1.1) i h1.2.1]
        simp [h2]
      · rfl
    · rfl

/-- The entries of `T` that are moved neither by the rows nor by the columns of the window
`[lo, hi)`.
Proof: not applicable (definition). -/
def OutsideWindow (lo hi : ℕ) (i c : Fin n) : Prop :=
  ((i : ℕ) < lo ∨ hi ≤ (i : ℕ)) ∧ ((c : ℕ) < lo ∨ hi ≤ (c : ℕ))

/-- One reflector of the chase, under the bulge invariant: with its vector on `[k, k + r)` inside
the window (`r = 3` with `k + 3 ≤ hi`, or `r = 2`, `z = 0` and `k + 2 = hi`), a write only for
`k > lo` and then with column `k - 1` of `T` equal to `bulgeVec n k x y z` from row `k` down,
`chaseT` is `(P T P, Q P)`, the bulge invariant moves to `k + 1`, and the entries outside the
window are unchanged.
Proof: routine (`chaseT_eq`, `chaseInv_conj` with the annihilation `chaseRefl_mul_col`,
`conj_apply_out`, the support `houseVec_bulgeVec_support`). -/
theorem chaseT_inv (T Q : Matrix (Fin n) (Fin n) ℝ) {lo hi k r : ℕ}
    (h : 2 ≤ r ∧ r ≤ 3 ∧ k + r ≤ n) (write : Bool) (x y z : ℝ) (hk : lo ≤ k)
    (hr : (r = 3 ∧ k + 3 ≤ hi) ∨ (r = 2 ∧ k + 2 = hi)) (hz : r = 3 ∨ z = 0)
    (hw : lo < k → write = true)
    (hcol : write = true → 0 < k → ∀ i c : Fin n, (c : ℕ) + 1 = k → k ≤ (i : ℕ) →
      T i c = bulgeVec n k x y z i)
    (hT : ChaseInv lo hi k T) :
    chaseT T Q k r h write x y z =
        (chaseRefl n k (by omega) x y z * T * chaseRefl n k (by omega) x y z,
          Q * chaseRefl n k (by omega) x y z) ∧
      ChaseInv lo hi (k + 1) (chaseRefl n k (by omega) x y z * T * chaseRefl n k (by omega) x y z) ∧
      ∀ i c : Fin n, OutsideWindow lo hi i c →
        (chaseRefl n k (by omega) x y z * T * chaseRefl n k (by omega) x y z) i c = T i c := by
  have hkn : k < n := by omega
  have hv := houseVec_bulgeVec_support (r := r) (x := x) (y := y) (z := z) hkn
    (by rcases hr with ⟨hr, -⟩ | ⟨hr, -⟩ <;> rcases hz with hz | hz <;> first | omega | exact Or.inr ⟨hr, hz⟩)
  refine ⟨chaseT_eq T Q k r h write x y z hcol, chaseInv_conj hk hr hv hT ?_, fun i c hic => ?_⟩
  · intro hlk i c hc hik
    have e := chaseRefl_mul_col T hkn c (hcol (hw hlk) (by omega) · c hc) i (by omega)
    rw [show reflector (houseTau (bulgeVec n k x y z) ⟨k, hkn⟩)
        (houseVec (bulgeVec n k x y z) ⟨k, hkn⟩) * T = chaseRefl n k hkn x y z * T from rfl, e]
    simp only [show (i : ℕ) ≠ k by omega, ite_false]
  · exact conj_apply_out hv T (by unfold OutsideWindow at hic; omega)
      (by unfold OutsideWindow at hic; omega)

/-- Under the bulge invariant, for `k > lo`, column `k - 1` of `T` is `bulgeVec n k x y z` from
row `k` down, with `x`, `y`, `z` its entries in the rows `k`, `k + 1`, `k + 2` (`z` is whatever
`T` has there, or `0` when that row is `hi`).
Proof: routine (`bulgeVec`; below row `k + 2` the column vanishes by the invariant). -/
theorem col_eq_bulgeVec {T : Matrix (Fin n) (Fin n) ℝ} {lo hi k : ℕ} (hT : ChaseInv lo hi k T)
    (c : Fin n) (hc : (c : ℕ) + 1 = k) {x y z : ℝ}
    (hx : ∀ i : Fin n, (i : ℕ) = k → T i c = x) (hy : ∀ i : Fin n, (i : ℕ) = k + 1 → T i c = y)
    (hz : ∀ i : Fin n, (i : ℕ) = k + 2 → T i c = z) (i : Fin n) (hi : k ≤ (i : ℕ)) :
    T i c = bulgeVec n k x y z i := by
  unfold bulgeVec
  split_ifs with h1 h2 h3
  · exact hx i h1
  · exact hy i h2
  · exact hz i h3
  · exact hT.1 i c (by omega) (by unfold InBulge; omega)

/-- One pass of the reflector loop (`bulgeT`) under the bulge invariant: it is `(P T P, Q P)` for
a symmetric involution `P`, the invariant moves to `k + 1`, and the entries outside the window are
unchanged.
Proof: routine (`chaseT_inv` in the three cases of `bulgeT`: `k = lo` (no write), `k > lo` with
`r = 3`, and `k = hi - 2` with `r = 2`, `z = 0`; `col_eq_bulgeVec`; `chaseRefl_orth`). -/
theorem bulgeT_inv (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n)
    (k : ℕ) (hk : lo ≤ k ∧ k + 2 ≤ hi) (x0 y0 z0 : ℝ) (hT : ChaseInv lo hi k T) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ P * P = 1 ∧
      bulgeT T Q lo hi h k hk x0 y0 z0 = (P * T * P, Q * P) ∧
      ChaseInv lo hi (k + 1) (P * T * P) ∧
      ∀ i c : Fin n, OutsideWindow lo hi i c → (P * T * P) i c = T i c := by
  unfold bulgeT
  split_ifs with h3 hkl
  · obtain ⟨e, hinv, hout⟩ := chaseT_inv T Q (lo := lo) (hi := hi) (r := 3)
      ⟨by omega, by omega, by omega⟩ false x0 y0 z0 hk.1 (Or.inl ⟨rfl, h3⟩) (Or.inl rfl)
      (by omega) (by simp) hT
    exact ⟨_, (chaseRefl_orth _ _ _ _ _ _).1, (chaseRefl_orth _ _ _ _ _ _).2, e, hinv, hout⟩
  · obtain ⟨e, hinv, hout⟩ := chaseT_inv T Q (lo := lo) (hi := hi) (r := 3)
      ⟨by omega, by omega, by omega⟩ true (T ⟨k, by omega⟩ ⟨k - 1, by omega⟩)
      (T ⟨k + 1, by omega⟩ ⟨k - 1, by omega⟩) (T ⟨k + 2, by omega⟩ ⟨k - 1, by omega⟩) hk.1
      (Or.inl ⟨rfl, h3⟩) (Or.inl rfl)
      (fun _ => rfl)
      (fun _ _ i c hc hik => col_eq_bulgeVec hT c hc
        (fun i e => by congr 1 <;> exact Fin.ext (by first | omega | (simp only; omega)))
        (fun i e => by congr 1 <;> exact Fin.ext (by first | omega | (simp only; omega)))
        (fun i e => by congr 1 <;> exact Fin.ext (by first | omega | (simp only; omega))) i hik) hT
    exact ⟨_, (chaseRefl_orth _ _ _ _ _ _).1, (chaseRefl_orth _ _ _ _ _ _).2, e, hinv, hout⟩
  · obtain ⟨e, hinv, hout⟩ := chaseT_inv T Q (lo := lo) (hi := hi) (r := 2)
      ⟨by omega, by omega, by omega⟩ true (T ⟨k, by omega⟩ ⟨k - 1, by omega⟩)
      (T ⟨k + 1, by omega⟩ ⟨k - 1, by omega⟩) 0 hk.1 (Or.inr ⟨rfl, by omega⟩) (Or.inr rfl)
      (fun _ => rfl)
      (fun _ _ i c hc hik => col_eq_bulgeVec hT c hc
        (fun i e => by congr 1 <;> exact Fin.ext (by first | omega | (simp only; omega)))
        (fun i e => by congr 1 <;> exact Fin.ext (by first | omega | (simp only; omega)))
        (fun i e => hT.1 i c (by omega) (by unfold InBulge; omega)) i hik) hT
    exact ⟨_, (chaseRefl_orth _ _ _ _ _ _).1, (chaseRefl_orth _ _ _ _ _ _).2, e, hinv, hout⟩

/-! ### The reflector loop -/

/-- Before the index `lo` the loop does nothing.
Proof: routine (induction; every index `< lo` is skipped). -/
theorem chaseLoop_of_le (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n)
    (x0 y0 z0 : ℝ) : ∀ k, k ≤ lo → chaseLoop T Q lo hi h x0 y0 z0 k = (T, Q)
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : ¬ (lo ≤ k ∧ k + 2 ≤ hi) := by omega
    rw [chaseLoop]
    simp only [hk', ↓reduceDIte]
    exact chaseLoop_of_le T Q lo hi h x0 y0 z0 k (by omega)

/-- The loop invariant: after the indices `< lo + j` (for `lo + j < hi`), the state is
`(Pᵀ T P, Q P)` with `Pᵀ P = 1`, the bulge invariant holds at `lo + j`, and the entries outside the
window are those of `T`.
Proof: routine (induction on `j`; `chaseLoop_of_le` at `j = 0`; `bulgeT_inv`, composing
`P ↦ P Pₖ` with `Pₖᵀ = Pₖ` and `Pₖ Pₖ = 1`). -/
theorem chaseLoop_inv (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n)
    (x0 y0 z0 : ℝ) (hT : ChaseInv lo hi lo T) :
    ∀ j, lo + j + 1 ≤ hi →
      (∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ * P = 1 ∧
        chaseLoop T Q lo hi h x0 y0 z0 (lo + j) = (Pᵀ * T * P, Q * P)) ∧
      ChaseInv lo hi (lo + j) (chaseLoop T Q lo hi h x0 y0 z0 (lo + j)).1 ∧
      ∀ i c : Fin n, OutsideWindow lo hi i c →
        (chaseLoop T Q lo hi h x0 y0 z0 (lo + j)).1 i c = T i c
  | 0, _ => by
    rw [Nat.add_zero, chaseLoop_of_le T Q lo hi h x0 y0 z0 lo le_rfl]
    exact ⟨⟨1, by simp, by simp⟩, hT, fun _ _ _ => rfl⟩
  | j + 1, hj => by
    obtain ⟨⟨P, hP, he⟩, hinv, hout⟩ := chaseLoop_inv T Q lo hi h x0 y0 z0 hT j (by omega)
    have hk : lo ≤ lo + j ∧ lo + j + 2 ≤ hi := ⟨by omega, by omega⟩
    have hstep : chaseLoop T Q lo hi h x0 y0 z0 (lo + (j + 1)) =
        bulgeT (chaseLoop T Q lo hi h x0 y0 z0 (lo + j)).1
          (chaseLoop T Q lo hi h x0 y0 z0 (lo + j)).2 lo hi h (lo + j) hk x0 y0 z0 := by
      rw [show lo + (j + 1) = (lo + j) + 1 by omega, chaseLoop]
      simp only [hk, and_self, ↓reduceDIte]
    obtain ⟨Pk, hPT, hPP, hb, hinv', hout'⟩ := bulgeT_inv _
      (chaseLoop T Q lo hi h x0 y0 z0 (lo + j)).2 lo hi h (lo + j) hk x0 y0 z0 hinv
    rw [hstep, hb]
    refine ⟨⟨P * Pk, ?_, ?_⟩, by rw [show lo + (j + 1) = lo + j + 1 by omega]; exact hinv',
      fun i c hic => (hout' i c hic).trans (hout i c hic)⟩
    · rw [Matrix.transpose_mul, hPT, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP, Matrix.one_mul,
        hPP]
    · rw [he]
      simp only [Matrix.transpose_mul, hPT, Matrix.mul_assoc]

/-- The reflector loop on the full range: for an upper Hessenberg `T` with `T[lo, lo-1] = 0` and
`T[hi, hi-1] = 0`, and every first column `(x₀, y₀, z₀)`, the result is `(Pᵀ T P, Q P)` with
`Pᵀ P = 1`, upper Hessenberg, with those two entries still `0` and the subdiagonal entries outside
the window unchanged.
Proof: routine (`chaseLoop_inv` at `lo + j = hi - 1`; the bulge positions of `k = hi - 1` are in
the rows `≥ hi`, so `ChaseInv lo hi (hi - 1)` is upper Hessenberg). -/
theorem chaseLoop_spec (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n)
    (x0 y0 z0 : ℝ) (hT : IsUpperHessenberg T)
    (hlo : ∀ i c : Fin n, (i : ℕ) = lo → (c : ℕ) + 1 = lo → T i c = 0)
    (hhi : ∀ i c : Fin n, (i : ℕ) = hi → (c : ℕ) + 1 = hi → T i c = 0) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ * P = 1 ∧
        chaseLoop T Q lo hi h x0 y0 z0 (hi - 1) = (Pᵀ * T * P, Q * P)) ∧
      IsUpperHessenberg (chaseLoop T Q lo hi h x0 y0 z0 (hi - 1)).1 ∧
      (∀ i c : Fin n, (i : ℕ) = lo → (c : ℕ) + 1 = lo →
        (chaseLoop T Q lo hi h x0 y0 z0 (hi - 1)).1 i c = 0) ∧
      (∀ i c : Fin n, (i : ℕ) = hi → (c : ℕ) + 1 = hi →
        (chaseLoop T Q lo hi h x0 y0 z0 (hi - 1)).1 i c = 0) ∧
      (∀ i c : Fin n, (i : ℕ) = c + 1 → ((i : ℕ) < lo ∨ hi ≤ (c : ℕ)) →
        (chaseLoop T Q lo hi h x0 y0 z0 (hi - 1)).1 i c = T i c) := by
  have h0 : ChaseInv lo hi lo T :=
    ⟨fun i c hic _ => hT i c hic, hlo, hhi⟩
  have hidx : hi - 1 = lo + (hi - 1 - lo) := by omega
  obtain ⟨hsim, ⟨hz, hl, hh⟩, hout⟩ := chaseLoop_inv T Q lo hi h x0 y0 z0 h0 (hi - 1 - lo)
    (by omega)
  rw [← hidx] at hsim hz hl hh hout
  refine ⟨hsim, fun i c hic => hz i c hic (by unfold InBulge; omega), hl, hh,
    fun i c hic hw => hout i c (by unfold OutsideWindow; omega)⟩

/-! ### One Francis step -/

/-- One Francis double-shift step is an orthogonal similarity: for an upper Hessenberg `T` with
`T[lo, lo-1] = 0` and `T[hi, hi-1] = 0` (where they exist), `francisStepT T Q = (Pᵀ T P, Q P)`
with `Pᵀ P = 1`, for every shift (`exc` or not).
Proof: routine (`francisStepT_eq`, `chaseLoop_spec`). -/
theorem francisStepT_similar (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ)
    (h : lo + 3 ≤ hi ∧ hi ≤ n) (exc : Bool) (hT : IsUpperHessenberg T)
    (hlo : ∀ i c : Fin n, (i : ℕ) = lo → (c : ℕ) + 1 = lo → T i c = 0)
    (hhi : ∀ i c : Fin n, (i : ℕ) = hi → (c : ℕ) + 1 = hi → T i c = 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ * P = 1 ∧
      francisStepT T Q lo hi h exc = (Pᵀ * T * P, Q * P) := by
  obtain ⟨x0, y0, z0, e⟩ := francisStepT_eq T Q lo hi h exc
  rw [e]
  exact (chaseLoop_spec T Q lo hi h x0 y0 z0 hT hlo hhi).1

/-- One Francis double-shift step keeps the Hessenberg form (the bulge invariant): for an upper
Hessenberg `T` with `lo + 3 ≤ hi ≤ n`, `T[lo, lo-1] = 0` and `T[hi, hi-1] = 0` (where they exist),
the result is upper Hessenberg, those two entries stay `0`, and the subdiagonal entries
`T[p+1, p]` with `p + 1 < lo` or `p ≥ hi` are unchanged, for every shift (`exc` or not).
Proof: routine (`francisStepT_eq`, `chaseLoop_spec`). -/
theorem francisStep_spec (T Q : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ)
    (h : lo + 3 ≤ hi ∧ hi ≤ n) (exc : Bool) (hT : IsUpperHessenberg T)
    (hlo : ∀ i c : Fin n, (i : ℕ) = lo → (c : ℕ) + 1 = lo → T i c = 0)
    (hhi : ∀ i c : Fin n, (i : ℕ) = hi → (c : ℕ) + 1 = hi → T i c = 0) :
    IsUpperHessenberg (francisStepT T Q lo hi h exc).1 ∧
      (∀ i c : Fin n, (i : ℕ) = lo → (c : ℕ) + 1 = lo → (francisStepT T Q lo hi h exc).1 i c = 0) ∧
      (∀ i c : Fin n, (i : ℕ) = hi → (c : ℕ) + 1 = hi → (francisStepT T Q lo hi h exc).1 i c = 0) ∧
      (∀ i c : Fin n, (i : ℕ) = c + 1 → ((i : ℕ) < lo ∨ hi ≤ (c : ℕ)) →
        (francisStepT T Q lo hi h exc).1 i c = T i c) := by
  obtain ⟨x0, y0, z0, e⟩ := francisStepT_eq T Q lo hi h exc
  rw [e]
  exact (chaseLoop_spec T Q lo hi h x0 y0 z0 hT hlo hhi).2

end SciLean.Theory.LinearAlgebra.Schur
