module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.Hessenberg
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Hessenberg
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR

/-!
# Spec: Hessenberg reduction kernels at `ℝ`

The flat row-major `n × n` storage of `Impl.LinearAlgebra.Hessenberg` is read through
`Spec.LinearAlgebra.QR.ent`/`mat`/`vec` with `m = n`, and `vecOn k0 k1 v` is the vector `v`
restricted to `[k0, k1)` (zero elsewhere).

The shared kernels are the Theory products, for every `τ`, `v` and `a` (no hypothesis on the data):
* `mat_reflectRows : mat (reflectRows n k0 k1 h v τ a) = reflector τ (vecOn k0 k1 v) * mat a`;
* `mat_reflectCols : mat (reflectCols n k0 k1 h v τ a) = mat a * reflector τ (vecOn k0 k1 v)`.

The scalar parts of `Hessenberg.step`: `subColumnSq_eq` (the below-pivot sum is `belowSq` of the
column at the pivot `p = j + 1`), `step_beta` (`rlt` is `<` and `ROps.sqrt` is `Real.sqrt`, so `β`
is `houseBeta`), `vecOn_setVector` and `vecOn_setVector_eq_houseVec` (the vector written into the
buffer `v` is `houseVec` on `[p, n)`), and `ent_setColumn` (the write of the exact column `j`). The
`for_all_fast` loops are handled by `Spec.LinearAlgebra.LU.forAllIn'_rco_result` and
`forAllIn'_sub_sum`.

The reduction follows the Theory recurrence: `mat_step` says that the column step `Hessenberg.step`,
read through `mat`, is `Theory.LinearAlgebra.Hessenberg.hessStep` (`mat_setColumn_reflect`: the
write of the exact column is a no-op at `ℝ`), `reduce_eq` that the flat loop is `hessLoop … (n - 2)`
from `(mat a, mat q)` (the three mutable variables by `forAllIn'_rco_result₃`),
`matrixEquiv_hessenberg` reads `hessenberg A` through `Tensor.matrixEquiv` (`mat_identity`,
`QR.mat_reindex`, `QR.matrixEquiv_reindex`), and `Spec.LinearAlgebra.hessenberg_spec` is the base
statement (`Q` orthogonal, `H` upper Hessenberg, `A = Q H Qᵀ`) from `hessLoop_final`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Hessenberg

open NumLean SciLeanReborn.Impl.LinearAlgebra SciLeanReborn.Theory.LinearAlgebra.QR
  SciLeanReborn.Theory.LinearAlgebra.Householder SciLeanReborn.Theory.LinearAlgebra.Hessenberg
  Matrix
open SciLeanReborn.Spec.LinearAlgebra.QR (ent mat vec get_flatIdx ent_set mat_apply)

variable {n : ℕ}

/-- The vector `v` restricted to `[k0, k1)`, as a function: `vec v i` for `k0 ≤ i < k1`, and `0`
otherwise.
Proof: not applicable (definition). -/
def vecOn (k0 k1 : ℕ) (v : ℝ^[n]) : Fin n → ℝ :=
  fun i => if k0 ≤ (i : ℕ) ∧ (i : ℕ) < k1 then vec v i else 0

/-- A sum loop: `init + Σ_{j∈[lo,hi)} c j`.
Proof: routine (`LU.forAllIn'_sub_sum` with `-c`). -/
theorem forAllIn'_add_sum (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ n) (init : ℝ)
    (c : Fin n → ℝ) (g : (j : ℕ) → j ∈ (lo...hi : Std.Rco ℕ) → ℝ → ℝ)
    (hg : ∀ j (hj : j ∈ (lo...hi : Std.Rco ℕ)) acc,
      g j hj acc = acc + c ⟨j, lt_of_lt_of_le (Std.Rco.mem_iff.mp hj).2 hhi⟩) :
    Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init g =
      init + ∑ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < hi then c m else 0 := by
  rw [LU.forAllIn'_sub_sum lo hi hle hhi init (fun m => -c m) g fun j hj acc => by
    rw [hg]; ring]
  have : ∀ m : Fin n, (if lo ≤ (m : ℕ) ∧ (m : ℕ) < hi then -c m else 0) =
      -(if lo ≤ (m : ℕ) ∧ (m : ℕ) < hi then c m else 0) := fun m => by split_ifs <;> simp
  simp only [this, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- `(M * N) i c` for the reflector on the left: `M i c - τ (u ⬝ᵥ M[:, c]) u i`.
Proof: routine (`mul_apply_eq_mulVec`, `reflector_mulVec`). -/
theorem reflector_mul_apply (τ : ℝ) (u : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i c : Fin n) :
    (reflector τ u * M) i c = M i c - τ * (u ⬝ᵥ fun r => M r c) * u i := by
  rw [mul_apply_eq_mulVec, reflector_mulVec]
  simp

/-- `(M * reflector) i c`: `M i c - τ (M[i, :] ⬝ᵥ u) u c`.
Proof: routine (`reflector`, `vecMulVec_apply`, sums). -/
theorem mul_reflector_apply (τ : ℝ) (u : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i c : Fin n) :
    (M * reflector τ u) i c = M i c - τ * ((fun k => M i k) ⬝ᵥ u) * u c := by
  have h : (M * reflector τ u) i c = M i c - ∑ k, M i k * (τ * (u k * u c)) := by
    simp [reflector, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h, dotProduct, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `reflectRows` at `ℝ` is the Theory reflector of `vecOn k0 k1 v` applied from the left, for
every `τ`, `v` and `a`.
Proof: routine (`LU.forAllIn'_rco_result` over the columns; invariant: the columns `< c₀` are
`a[i, c] - τ (u ⬝ᵥ a[:, c]) u i` on the rows `[k0, k1)`; inside, the dot product loop is
`forAllIn'_add_sum` and the update loop another `LU.forAllIn'_rco_result`; then
`reflector_mul_apply`). -/
theorem mat_reflectRows (k0 k1 : ℕ) (h : k0 ≤ k1 ∧ k1 ≤ n) (v : ℝ^[n]) (τ : ℝ) (a : ℝ^[n * n]) :
    mat (Hessenberg.reflectRows n k0 k1 h v τ a) = reflector τ (vecOn k0 k1 v) * mat a := by
  unfold Hessenberg.reflectRows
  simp only [Id.run, bind_pure]
  refine LU.forAllIn'_rco_result 0 n (Nat.zero_le _) _ _
    (fun c₀ s => ∀ (i c : Fin n), ent s i c =
       if (c : ℕ) < c₀ ∧ k0 ≤ (i : ℕ) ∧ (i : ℕ) < k1 then
         ent a i c - τ * (vecOn k0 k1 v ⬝ᵥ fun r => mat a r c) * vecOn k0 k1 v i
       else ent a i c)
    (fun s => mat s = reflector τ (vecOn k0 k1 v) * mat a) ?_ ?_ ?_
  · intro i c; simp
  · intro c₀ hc₀ s hs i c
    have hc₀' : c₀ < n := (Std.Rco.mem_iff.mp hc₀).2
    simp only [LU.id_pure]
    rw [forAllIn'_add_sum k0 k1 h.1 h.2 0 (fun r => vec v r * ent s r ⟨c₀, hc₀'⟩) _ fun i hi acc => by
      simp only [get_flatIdx]; rfl]
    have hw : (0 + ∑ m : Fin n, if k0 ≤ (m : ℕ) ∧ (m : ℕ) < k1 then vec v m * ent s m ⟨c₀, hc₀'⟩
        else 0) = vecOn k0 k1 v ⬝ᵥ fun r => mat a r ⟨c₀, hc₀'⟩ := by
      rw [zero_add, dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : k0 ≤ (m : ℕ) ∧ (m : ℕ) < k1
      · simp [vecOn, hm, hs m ⟨c₀, hc₀'⟩, mat_apply]
      · simp [vecOn, hm]
    rw [hw]
    refine LU.forAllIn'_rco_result k0 k1 h.1 _ _
      (fun i₀ r => ∀ (i c' : Fin n), ent r i c' =
        if (c' : ℕ) = c₀ ∧ k0 ≤ (i : ℕ) ∧ (i : ℕ) < i₀ then
          ent s i c' - τ * (vecOn k0 k1 v ⬝ᵥ fun r => mat a r ⟨c₀, hc₀'⟩) * vec v i
        else ent s i c')
      (fun r => ent r i c = _) ?_ ?_ ?_
    · intro i c'
      have : ¬((c' : ℕ) = c₀ ∧ k0 ≤ (i : ℕ) ∧ (i : ℕ) < k0) := by omega
      simp only [this, ↓reduceIte]
    · intro i₀ hi₀ r hr i c'
      have h1 : k0 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
      have h2 : i₀ < k1 := (Std.Rco.mem_iff.mp hi₀).2
      have h3 : i₀ < n := lt_of_lt_of_le h2 h.2
      simp only [ent_set, get_flatIdx, hr]
      by_cases hh : (i : ℕ) = i₀ ∧ (c' : ℕ) = c₀
      · obtain ⟨hi, hc⟩ := hh
        have hi' : i = ⟨i₀, h3⟩ := Fin.ext hi
        have hc' : c' = ⟨c₀, hc₀'⟩ := Fin.ext hc
        subst hi' hc'
        simp only [true_and, and_self, h1, lt_add_one, lt_self_iff_false, ↓reduceIte]
        rfl
      · have e : ((c' : ℕ) = c₀ ∧ k0 ≤ (i : ℕ) ∧ (i : ℕ) < i₀ + 1) ↔
            ((c' : ℕ) = c₀ ∧ k0 ≤ (i : ℕ) ∧ (i : ℕ) < i₀) := by omega
        simp only [hh, ↓reduceIte, e]
    · intro r hr
      rw [hr i c, hs i c]
      by_cases hc : (c : ℕ) = c₀
      · have hc' : c = ⟨c₀, hc₀'⟩ := Fin.ext hc
        subst hc'
        by_cases hrg : k0 ≤ (i : ℕ) ∧ (i : ℕ) < k1
        · simp [hrg, vecOn]
        · simp [hrg]
      · by_cases hrg : k0 ≤ (i : ℕ) ∧ (i : ℕ) < k1
        · have e : (c : ℕ) < c₀ + 1 ↔ (c : ℕ) < c₀ := by omega
          simp [hc, hrg, e]
        · simp [hrg]
  · intro s hs
    ext i c
    rw [mat_apply, hs i c, reflector_mul_apply]
    have := c.2
    by_cases hr : k0 ≤ (i : ℕ) ∧ (i : ℕ) < k1
    · simp [vecOn, hr, this, mat_apply]
    · simp [vecOn, hr, mat_apply]

/-- `reflectCols` at `ℝ` is the Theory reflector of `vecOn k0 k1 v` applied from the right, for
every `τ`, `v` and `a`.
Proof: routine (as `mat_reflectRows`, over the rows; `mul_reflector_apply`). -/
theorem mat_reflectCols (k0 k1 : ℕ) (h : k0 ≤ k1 ∧ k1 ≤ n) (v : ℝ^[n]) (τ : ℝ) (a : ℝ^[n * n]) :
    mat (Hessenberg.reflectCols n k0 k1 h v τ a) = mat a * reflector τ (vecOn k0 k1 v) := by
  unfold Hessenberg.reflectCols
  simp only [Id.run, bind_pure]
  refine LU.forAllIn'_rco_result 0 n (Nat.zero_le _) _ _
    (fun r₀ s => ∀ (i c : Fin n), ent s i c =
       if (i : ℕ) < r₀ ∧ k0 ≤ (c : ℕ) ∧ (c : ℕ) < k1 then
         ent a i c - τ * ((fun k => mat a i k) ⬝ᵥ vecOn k0 k1 v) * vecOn k0 k1 v c
       else ent a i c)
    (fun s => mat s = mat a * reflector τ (vecOn k0 k1 v)) ?_ ?_ ?_
  · intro i c; simp
  · intro r₀ hr₀ s hs i c
    have hr₀' : r₀ < n := (Std.Rco.mem_iff.mp hr₀).2
    simp only [LU.id_pure]
    rw [forAllIn'_add_sum k0 k1 h.1 h.2 0 (fun k => ent s ⟨r₀, hr₀'⟩ k * vec v k) _ fun i hi acc => by
      simp only [get_flatIdx]; rfl]
    have hw : (0 + ∑ m : Fin n, if k0 ≤ (m : ℕ) ∧ (m : ℕ) < k1 then
        ent s ⟨r₀, hr₀'⟩ m * vec v m else 0) = (fun k => mat a ⟨r₀, hr₀'⟩ k) ⬝ᵥ vecOn k0 k1 v := by
      rw [zero_add, dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : k0 ≤ (m : ℕ) ∧ (m : ℕ) < k1
      · simp [vecOn, hm, hs ⟨r₀, hr₀'⟩ m, mat_apply]
      · simp [vecOn, hm]
    rw [hw]
    refine LU.forAllIn'_rco_result k0 k1 h.1 _ _
      (fun i₀ r => ∀ (i c' : Fin n), ent r i c' =
        if (i : ℕ) = r₀ ∧ k0 ≤ (c' : ℕ) ∧ (c' : ℕ) < i₀ then
          ent s i c' - τ * ((fun k => mat a ⟨r₀, hr₀'⟩ k) ⬝ᵥ vecOn k0 k1 v) * vec v c'
        else ent s i c')
      (fun r => ent r i c = _) ?_ ?_ ?_
    · intro i c'
      have : ¬((i : ℕ) = r₀ ∧ k0 ≤ (c' : ℕ) ∧ (c' : ℕ) < k0) := by omega
      simp only [this, ↓reduceIte]
    · intro i₀ hi₀ r hr i c'
      have h1 : k0 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
      have h2 : i₀ < k1 := (Std.Rco.mem_iff.mp hi₀).2
      have h3 : i₀ < n := lt_of_lt_of_le h2 h.2
      simp only [ent_set, get_flatIdx, hr]
      by_cases hh : (i : ℕ) = r₀ ∧ (c' : ℕ) = i₀
      · obtain ⟨hi, hc⟩ := hh
        have hi' : i = ⟨r₀, hr₀'⟩ := Fin.ext hi
        have hc' : c' = ⟨i₀, h3⟩ := Fin.ext hc
        subst hi' hc'
        simp only [true_and, and_self, h1, lt_add_one, lt_self_iff_false, ↓reduceIte]
        rfl
      · have e : ((i : ℕ) = r₀ ∧ k0 ≤ (c' : ℕ) ∧ (c' : ℕ) < i₀ + 1) ↔
            ((i : ℕ) = r₀ ∧ k0 ≤ (c' : ℕ) ∧ (c' : ℕ) < i₀) := by omega
        simp only [hh, ↓reduceIte, e]
    · intro r hr
      rw [hr i c, hs i c]
      by_cases hi : (i : ℕ) = r₀
      · have hi' : i = ⟨r₀, hr₀'⟩ := Fin.ext hi
        subst hi'
        by_cases hrg : k0 ≤ (c : ℕ) ∧ (c : ℕ) < k1
        · simp [hrg, vecOn]
        · simp [hrg]
      · by_cases hrg : k0 ≤ (c : ℕ) ∧ (c : ℕ) < k1
        · have e : (i : ℕ) < r₀ + 1 ↔ (i : ℕ) < r₀ := by omega
          simp [hi, hrg, e]
        · simp [hrg]
  · intro s hs
    ext i c
    rw [mat_apply, hs i c, mul_reflector_apply]
    have := i.2
    by_cases hr : k0 ≤ (c : ℕ) ∧ (c : ℕ) < k1
    · simp [vecOn, hr, this, mat_apply]
    · simp [vecOn, hr, mat_apply]

/-! ### The scalar parts of the column step -/

/-- The loop of `Hessenberg.subColumnSq` is `belowSq` of column `j` at the pivot `p = j + 1`.
Proof: routine (`LU.forAllIn'_sub_sum` over `p < i < n`). -/
theorem subColumnSq_eq (j : ℕ) (hj : j + 1 < n) (a : ℝ^[n * n]) :
    Hessenberg.subColumnSq n j hj a =
      belowSq (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ := by
  unfold Hessenberg.subColumnSq
  simp only [Id.run]
  rw [LU.forAllIn'_sub_sum (j + 2) n (by omega) le_rfl _
    (fun i : Fin n => -(ent a i ⟨j, by omega⟩ * ent a i ⟨j, by omega⟩)) _ fun i hi acc => by
      simp only [get_flatIdx, LU.id_pure]
      ring]
  change 0 - _ = _
  unfold belowSq
  rw [zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (j + 2 ≤ (i : ℕ) ∧ (i : ℕ) < n) ↔ (⟨j + 1, hj⟩ : Fin n) < i := by
    rw [Fin.lt_def]
    have := i.2
    simp only
    omega
  by_cases h : (⟨j + 1, hj⟩ : Fin n) < i
  · simp [h, e.mpr h, mat_apply, sq]
  · have h' : ¬(j + 2 ≤ (i : ℕ)) := fun h'' => h (Fin.lt_def.mpr (by simp only; omega))
    simp [h, h']

/-- The `β` of `Hessenberg.step` at `ℝ` (`rlt` is `<`, `ROps.sqrt` is `Real.sqrt`) is `houseBeta`
of the column `x = a[:, j]` at the pivot `p = j + 1`, with `belowSq` for the Impl's `s`.
Proof: routine (unfold `houseBeta`, `α * α = α ^ 2`; cf. `Spec.LinearAlgebra.QR.step_beta`). -/
theorem step_beta (j : ℕ) (hj : j + 1 < n) (a : ℝ^[n * n]) :
    (if decide (a.get (QR.flatIdx n n (j + 1) j hj (by omega)) < 0) = true then
        ROps.sqrt (a.get (QR.flatIdx n n (j + 1) j hj (by omega)) *
            a.get (QR.flatIdx n n (j + 1) j hj (by omega)) +
          belowSq (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩)
      else -ROps.sqrt (a.get (QR.flatIdx n n (j + 1) j hj (by omega)) *
            a.get (QR.flatIdx n n (j + 1) j hj (by omega)) +
          belowSq (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩)) =
      houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ := by
  simp only [houseBeta, decide_eq_true_eq, sq]
  rfl

/-- The vector `v` after `Hessenberg.setVector` (the buffer of the Householder vector), restricted
to `[p, n)`: `1` at the pivot `p = j + 1` and `a[i, j] / d` for `i > p`. Everything else is `0`.
Proof: routine (`LU.forAllIn'_rco_result`; invariant: the rows `p < i < i₀` hold `a[i, j] / d`). -/
theorem vecOn_setVector (j : ℕ) (hj : j + 1 < n) (d : ℝ) (a : ℝ^[n * n]) (v : ℝ^[n]) :
    vecOn (j + 1) n (Hessenberg.setVector n j hj d a v) =
      fun i : Fin n => if (i : ℕ) = j + 1 then 1
        else if j + 1 < (i : ℕ) then ent a i ⟨j, by omega⟩ / d else 0 := by
  have key : ∀ s : ℝ^[n], (∀ k : Fin n, vec s k = if (k : ℕ) = j + 1 then 1
        else if j + 1 < (k : ℕ) then ent a k ⟨j, by omega⟩ / d else vec v k) →
      vecOn (j + 1) n s = fun i : Fin n => if (i : ℕ) = j + 1 then 1
        else if j + 1 < (i : ℕ) then ent a i ⟨j, by omega⟩ / d else 0 := by
    intro s hs
    funext i
    have := i.2
    by_cases h1 : (i : ℕ) = j + 1
    · simp [vecOn, hs i, h1, hj]
    · by_cases h2 : j + 1 < (i : ℕ)
      · simp [vecOn, hs i, h1, h2, show j + 1 ≤ (i : ℕ) by omega]
      · simp [vecOn, h1, h2, show ¬(j + 1 ≤ (i : ℕ)) by omega]
  apply key
  unfold Hessenberg.setVector
  simp only [Id.run]
  refine LU.forAllIn'_rco_result (j + 2) n (by omega) _ _
    (fun i₀ s => ∀ k : Fin n, vec s k = if (k : ℕ) = j + 1 then 1
        else if j + 1 < (k : ℕ) ∧ (k : ℕ) < i₀ then ent a k ⟨j, by omega⟩ / d else vec v k)
    (fun s => ∀ k : Fin n, vec s k = if (k : ℕ) = j + 1 then 1
        else if j + 1 < (k : ℕ) then ent a k ⟨j, by omega⟩ / d else vec v k) ?_ ?_ ?_
  · intro k
    by_cases hk : (k : ℕ) = j + 1
    · have hk' : k = ⟨j + 1, hj⟩ := Fin.ext hk
      subst hk'
      simp [vec, LU.get_set_self]
    · have hk' : (⟨j + 1, hj⟩ : Fin n) ≠ k := fun e => hk (by rw [← e])
      simp [vec, LU.get_set_of_ne _ _ hk', hk, show ¬(j + 1 < (k : ℕ) ∧ (k : ℕ) < j + 2) by omega]
  · intro i₀ hi₀ s hs k
    have h1 : j + 2 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < n := (Std.Rco.mem_iff.mp hi₀).2
    by_cases hk : (k : ℕ) = i₀
    · have hk' : k = ⟨i₀, h2⟩ := Fin.ext hk
      subst hk'
      simp only [vec, LU.id_pure, LU.get_set_self, get_flatIdx]
      simp [show i₀ ≠ j + 1 by omega, show j + 1 < i₀ by omega]
    · have hk' : (⟨i₀, h2⟩ : Fin n) ≠ k := fun e => hk (by rw [← e])
      have := hs k
      simp only [vec, LU.id_pure, LU.get_set_of_ne _ _ hk'] at this ⊢
      rw [this]
      have e : (j + 1 < (k : ℕ) ∧ (k : ℕ) < i₀ + 1) ↔ (j + 1 < (k : ℕ) ∧ (k : ℕ) < i₀) := by
        omega
      simp only [e]
  · intro s hs k
    rw [hs k]
    have := k.2
    by_cases h1 : (k : ℕ) = j + 1
    · simp [h1]
    · by_cases h2 : j + 1 < (k : ℕ)
      · simp [h1, h2, this]
      · simp [h1, h2]

/-- With a nonzero part below the pivot and `d = α - β`, the vector written into the buffer is
`houseVec` of the column on `[p, n)`, and `0` above.
Proof: routine (`vecOn_setVector`; the three cases of `houseVec`). -/
theorem vecOn_setVector_eq_houseVec (j : ℕ) (hj : j + 1 < n) (a : ℝ^[n * n]) (v : ℝ^[n])
    (hs : belowSq (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ ≠ 0) :
    vecOn (j + 1) n (Hessenberg.setVector n j hj
        (mat a ⟨j + 1, hj⟩ ⟨j, by omega⟩ -
          houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩) a v) =
      houseVec (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ := by
  rw [vecOn_setVector]
  funext i
  have hlt : i < (⟨j + 1, hj⟩ : Fin n) ↔ (i : ℕ) < j + 1 := Fin.lt_def
  have heq : i = (⟨j + 1, hj⟩ : Fin n) ↔ (i : ℕ) = j + 1 := Fin.ext_iff
  rcases lt_trichotomy (i : ℕ) (j + 1) with h | h | h
  · simp [houseVec, hlt, h, show (i : ℕ) ≠ j + 1 by omega, show ¬(j + 1 < (i : ℕ)) by omega]
  · have hi : i = ⟨j + 1, hj⟩ := Fin.ext h
    subst hi
    simp [houseVec]
  · have hs' : belowSq (fun i => ent a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ ≠ 0 := hs
    simp [houseVec, hlt, heq, h, hs', show ¬((i : ℕ) < j + 1) by omega,
      show (i : ℕ) ≠ j + 1 by omega, mat_apply]

/-- `Hessenberg.setColumn` writes `β` at the pivot `p = j + 1` and `0` below it in column `j`, and
leaves everything else.
Proof: routine (`ent_set`; `LU.forAllIn'_rco_result`). -/
theorem ent_setColumn (j : ℕ) (hj : j + 1 < n) (β : ℝ) (a : ℝ^[n * n]) (i c : Fin n) :
    ent (Hessenberg.setColumn n j hj β a) i c =
      if (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) then (if (i : ℕ) = j + 1 then β else 0) else ent a i c := by
  unfold Hessenberg.setColumn
  simp only [Id.run]
  refine LU.forAllIn'_rco_result (j + 2) n (by omega) _ _
    (fun i₀ s => ∀ (i c : Fin n), ent s i c =
      if (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < i₀ then
        (if (i : ℕ) = j + 1 then β else 0) else ent a i c)
    (fun s => ent s i c =
      if (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) then (if (i : ℕ) = j + 1 then β else 0) else ent a i c)
    ?_ ?_ ?_
  · intro i c
    simp only [ent_set]
    by_cases h : (i : ℕ) = j + 1 ∧ (c : ℕ) = j
    · simp [h.1, h.2]
    · have e : ¬((c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < j + 2) := by omega
      simp only [h, e, ↓reduceIte]
  · intro i₀ hi₀ s hs i c
    have h1 : j + 2 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < n := (Std.Rco.mem_iff.mp hi₀).2
    simp only [LU.id_pure, ent_set, hs]
    by_cases h : (i : ℕ) = i₀ ∧ (c : ℕ) = j
    · obtain ⟨hi, hc⟩ := h
      simp [hi, hc, show i₀ ≠ j + 1 by omega, show j + 1 ≤ i₀ by omega]
    · have e : ((c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < i₀ + 1) ↔
          ((c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < i₀) ∨ ((i : ℕ) = i₀ ∧ (c : ℕ) = j) := by
        omega
      have e' : ¬ ((i : ℕ) = i₀ ∧ (c : ℕ) = j) := h
      by_cases hh : (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < i₀
      · have hne : (i : ℕ) ≠ i₀ := by omega
        simp [hh, hne, show (i : ℕ) < i₀ + 1 by omega]
      · have : ¬((c : ℕ) = j ∧ j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < i₀ + 1) := by
          intro hc; rcases e.mp hc with h' | h'
          · exact hh h'
          · exact h h'
        simp only [h, hh, this, ↓reduceIte]
  · intro s hs
    rw [hs i c]
    have := i.2
    by_cases hc : (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ)
    · simp [this]
    · simp

/-! ### The column step and the loop follow the Theory recurrence -/

/-- `forAllIn'_rco_result` for a loop whose state is three mutable variables (a nested `MProd`;
`for_all_fast` then uses its own `ForAllIn'` instance, which is the same fold).
Proof: routine (both instances are `rcoNatEntries` folds). -/
theorem forAllIn'_rco_result₃ {β γ δ : Type} (lo hi : ℕ) (hle : lo ≤ hi)
    (init : MProd β (MProd γ δ))
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → MProd β (MProd γ δ) → MProd β (MProd γ δ))
    (P : ℕ → MProd β (MProd γ δ) → Prop) (Q : MProd β (MProd γ δ) → Prop) (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) := by
  have h := LU.forAllIn'_rco_result lo hi hle init f P Q h0 hstep hQ
  rw [(Meta.ForAll.instLawfulForAllIn'RcoNat (β := MProd β (MProd γ δ))).forAllIn'_eq_foldl] at h
  rw [(Meta.ForAll.instLawfulForAllIn'RcoNatMProd3 (β := β) (γ := γ) (δ := δ)).forAllIn'_eq_foldl]
  exact h

/-- After the left reflector, the write of the exact column `j` (`β` at the pivot, `0` below it) changes
nothing at `ℝ`: it gives the same matrix `P * mat a`.
Proof: routine (`ent_setColumn`; column `j` of `P * mat a` is `P *ᵥ x`, `reflector_house_mulVec`
with `houseDiag x p = houseBeta x p` for `belowSq x p ≠ 0`). -/
theorem mat_setColumn_reflect (j : ℕ) (hj : j + 1 < n) (a a₁ : ℝ^[n * n])
    (h0 : belowSq (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ ≠ 0)
    (h1 : mat a₁ = reflector (houseTau (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩)
      (houseVec (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩) * mat a) :
    mat (Hessenberg.setColumn n j hj (houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩) a₁) =
      reflector (houseTau (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩)
        (houseVec (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩) * mat a := by
  have hj0 : j < n := by omega
  ext i c
  rw [mat_apply, ent_setColumn]
  by_cases hc : (c : ℕ) = j ∧ j + 1 ≤ (i : ℕ)
  · have hc' : c = ⟨j, hj0⟩ := Fin.ext hc.1
    subst hc'
    rw [mul_apply_eq_mulVec, reflector_house_mulVec]
    have hd : houseDiag (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ =
        houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hj⟩ := by simp [houseDiag, h0]
    have h3 : ¬ i < (⟨j + 1, hj⟩ : Fin n) := by simp only [Fin.lt_def]; omega
    by_cases h4 : (i : ℕ) = j + 1
    · have h5 : i = ⟨j + 1, hj⟩ := Fin.ext h4
      simp [h5, hd]
    · have h5 : ¬ i = (⟨j + 1, hj⟩ : Fin n) := fun e => h4 (by rw [e])
      simp [hc, h4, h3, h5]
  · simp only [hc, ↓reduceIte]
    rw [← mat_apply, h1]

/-- The column step of the Impl at `ℝ`, with the flat matrices read through `mat`, is
`Theory.LinearAlgebra.Hessenberg.hessStep`.
Proof: routine (`subColumnSq_eq` for `s`, `step_beta` for `β`; then `mat_reflectRows` with
`vecOn_setVector_eq_houseVec` for the left product, `mat_setColumn_reflect` for the write (the
exact values `houseDiag` at the pivot and `0` below), and `mat_reflectCols` for `H` and for `Q`). -/
theorem mat_step (j : ℕ) (hj : j + 2 < n) (a q : ℝ^[n * n]) (v : ℝ^[n]) :
    (mat (Hessenberg.step n j hj a q v).1, mat (Hessenberg.step n j hj a q v).2.1) =
      hessStep (mat a) (mat q) j hj := by
  have hp : j + 1 < n := by omega
  have hs := subColumnSq_eq j hp a
  by_cases h0 : belowSq (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hp⟩ = 0
  · rw [hessStep_of_eq _ _ _ _ h0]
    unfold Hessenberg.step
    simp [hs, h0]
  · rw [hessStep_of_ne _ _ _ _ h0]
    unfold Hessenberg.step
    simp only [req_real, rlt_real, hs, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      step_beta]
    have hvv : vecOn (j + 1) n (Hessenberg.setVector n j hp
          (a.get (QR.flatIdx n n (j + 1) j hp (by omega)) -
            houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hp⟩) a v) =
        houseVec (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hp⟩ :=
      vecOn_setVector_eq_houseVec j hp a v h0
    have hτ : (houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hp⟩ -
          a.get (QR.flatIdx n n (j + 1) j hp (by omega))) /
        houseBeta (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hp⟩ =
        houseTau (fun i => mat a i ⟨j, by omega⟩) ⟨j + 1, hp⟩ := by
      simp only [houseTau, h0, ↓reduceIte]
      rfl
    rw [hτ]
    refine Prod.ext ?_ ?_
    · show mat (Hessenberg.reflectCols _ _ _ _ _ _ _) = _
      rw [mat_reflectCols, mat_setColumn_reflect j hp a _ h0, hvv]
      rw [mat_reflectRows, hvv]
    · show mat (Hessenberg.reflectCols _ _ _ _ _ _ _) = _
      rw [mat_reflectCols, hvv]

/-- The flat loop `Hessenberg.reduce` at `ℝ`, read through `mat`, is
`Theory.LinearAlgebra.Hessenberg.hessLoop` over the columns `0, …, n - 3`, from `(mat a, mat q)`.
Proof: routine (`forAllIn'_rco_result₃` for the three mutable variables, with the invariant
`(mat a', mat q') = hessLoop … k` and `mat_step`). -/
theorem reduce_eq (a q : ℝ^[n * n]) (v : ℝ^[n]) :
    (mat (Hessenberg.reduce n a q v).1, mat (Hessenberg.reduce n a q v).2) =
      hessLoop (mat a) (mat q) (n - 2) := by
  unfold Hessenberg.reduce
  simp only [Id.run]
  refine forAllIn'_rco_result₃ 0 (n - 2) (Nat.zero_le _) _ _
    (fun k (s : MProd (ℝ^[n * n]) (MProd (ℝ^[n * n]) (ℝ^[n]))) =>
      (mat s.fst, mat s.snd.fst) = hessLoop (mat a) (mat q) k)
    (fun s : MProd (ℝ^[n * n]) (MProd (ℝ^[n * n]) (ℝ^[n])) =>
      (mat (s.fst, s.snd.fst).1, mat (s.fst, s.snd.fst).2) = hessLoop (mat a) (mat q) (n - 2))
    rfl ?_ fun s hs => hs
  intro k hk s hs
  have hk' : k < n - 2 := (Std.Rco.mem_iff.mp hk).2
  have h : k + 2 < n := by omega
  simp only [LU.id_pure, hessLoop, h, ↓reduceDIte]
  rw [← hs]
  exact mat_step k h _ _ _

/-- The flat identity matrix `Hessenberg.identity n`, read through `mat`, is `1`.
Proof: routine (`ent_ofFn`, `flatIdx_div_mod`). -/
theorem mat_identity : mat (Hessenberg.identity (R := ℝ) n) = 1 := by
  ext i j
  rw [mat_apply]
  unfold Hessenberg.identity
  rw [SciLeanReborn.Spec.LinearAlgebra.QR.ent_ofFn]
  obtain ⟨hd, hm⟩ := SciLeanReborn.Spec.LinearAlgebra.QR.flatIdx_div_mod i j
  simp only [hd, hm, Matrix.one_apply, Fin.ext_iff]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `hessenberg A` at `ℝ`, read through `matrixEquiv`, is `hessLoop` from `(matrixEquiv A, 1)`
over the columns `0, …, nI - 3`: `(H, Q)`.
Proof: routine (`reduce_eq` on the flat copy, `QR.mat_reindex`, `mat_identity`, and
`QR.matrixEquiv_reindex` for the results). -/
theorem matrixEquiv_hessenberg (A : ℝ^[I, I]) :
    (Tensor.matrixEquiv (K := ℝ) (hessenberg A).h, Tensor.matrixEquiv (K := ℝ) (hessenberg A).q) =
      hessLoop (Tensor.matrixEquiv (K := ℝ) A) 1 (nI - 2) := by
  have h := reduce_eq (A.reindex (J := Fin (nI * nI))) (Hessenberg.identity nI) 0
  rw [SciLeanReborn.Spec.LinearAlgebra.QR.mat_reindex, mat_identity] at h
  rw [← h]
  unfold hessenberg
  dsimp only
  generalize Hessenberg.reduce nI (A.reindex (J := Fin (nI * nI))) (Hessenberg.identity nI) 0 = L
  obtain ⟨a, b⟩ := L
  refine Prod.ext ?_ ?_
  · ext i j
    exact SciLeanReborn.Spec.LinearAlgebra.QR.matrixEquiv_reindex (I := I) (J := I) a i j
  · ext i j
    exact SciLeanReborn.Spec.LinearAlgebra.QR.matrixEquiv_reindex (I := I) (J := I) b i j

end SciLeanReborn.Spec.LinearAlgebra.Hessenberg

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Impl.LinearAlgebra SciLeanReborn.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `hessenberg` is an exact orthogonal similarity: `Q` is orthogonal, `H` is upper Hessenberg and
`A = Q H Qᵀ` (a finite number of exact reflections at `ℝ`).
Proof: routine (`Hessenberg.matrixEquiv_hessenberg`: the Impl column loop is the recurrence
`Theory.LinearAlgebra.Hessenberg.hessLoop`, whose invariant `hessLoop_inv` gives the three
statements, `hessLoop_final`). -/
theorem hessenberg_spec (A : ℝ^[I, I]) :
    Tensor.matrixEquiv (K := ℝ) (hessenberg A).q ∈ Matrix.orthogonalGroup (Fin nI) ℝ ∧
      IsUpperHessenberg (Tensor.matrixEquiv (K := ℝ) (hessenberg A).h) ∧
      Tensor.matrixEquiv (K := ℝ) A =
        Tensor.matrixEquiv (K := ℝ) (hessenberg A).q *
          Tensor.matrixEquiv (K := ℝ) (hessenberg A).h *
          Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (hessenberg A).q) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Hessenberg.matrixEquiv_hessenberg A)
  dsimp only at h1 h2
  rw [h1, h2]
  obtain ⟨hH, hQ, hA, -⟩ := Theory.LinearAlgebra.Hessenberg.hessLoop_final
    (Tensor.matrixEquiv (K := ℝ) A)
  exact ⟨hQ, hH, hA⟩

end SciLeanReborn.Spec.LinearAlgebra
