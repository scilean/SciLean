module

public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Compact
public import SciLeanReborn.FiniteDifferences.Internal.Theory.CompactSystem
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal

/-!
# Spec: the system of the compact schemes at `ℝ`

What `Impl.FinDiff.Compact.bands` and `rightSide` compute, and how the bands relate to the
matrices of `Theory.FinDiff.Compact` (`CompactSystem.lean`). Nothing here is public: the
statements about `applyPeriodic` and `applyClosed` are built from these lemmas.

* `writeLoop3_get`: a write loop with three arrays returns the written values.
* `Compact.bands_get`: the entries of `bands c periodic n` (`diag = 1`; `lower`, `upper` are `c.α`
  if periodic, else `closedLower` and `closedUpper` with the coupling `narrowCoupling c`).
* `Compact.narrowCoupling_abs_lt`: `|narrowCoupling c| < 1/2` whenever `|c.α| < 1/2`.
* `finRotate_eq_mod`, `finRotate_symm_eq_mod`: `finRotate n` is the successor modulo `n`.
* `Compact.cycApply_bands`, `Compact.triApply_bands`: `cycApply` and `triApply` of the bands are
  the rows of `cyclicMatrix c.α n *ᵥ v` and of `closedMatrix c.α (narrowCoupling c) cl.α₀ n *ᵥ v`.
* `Compact.rowSum_eq`, `Compact.mirrorSum_eq`, `read_eq_ext`: the sums of the right side are
  `∑ⱼ wⱼ read …`, and in range `read` is the extension `w` of the data.
* `Compact.rightSide_periodic`: the entries of the periodic right side.
* `Compact.rightSide_closed_zero`, `_last`, `_interior`, `_narrow_first`, `_narrow_second`,
  `_narrow_other` (and `_mid`, the shared reduction): the entries of the closed right side, row
  `0`, row `n - 1`, the interior rows, and the rows `1` and `n - 2` for `m = 1`, `m = 2` and any
  other `m`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean Matrix SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result forAllIn'_inv forAllIn'_rco_mprod)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (forAllIn'_rco_result₃ get_set_self get_set_of_ne)

/-- The coupling `α₀` of the closure, `0` without one (the `α₀` of `bands`). -/
def Compact.closureCoupling {k : ℕ} (c : Compact ℝ k) : ℝ :=
  match c.closure with
  | some cl => cl.α₀
  | none => 0

/-- A `for_all_fast` loop over `0...n` with three mutable arrays that writes `F j`, `G j`, `H j`
at `j` returns the arrays whose entries `i` are `F i`, `G i`, `H i`, whatever the initial arrays
were.
Proof: routine (`forAllIn'_rco_result₃`; the entries `< k` are written after `k` passes). -/
theorem writeLoop3_get {n : ℕ} (F G H : ℕ → ℝ) (init : MProd (ℝ^[n]) (MProd (ℝ^[n]) (ℝ^[n])))
    (i : Fin n) :
    let r := Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) init
      (fun j hj s => (⟨s.fst.set ⟨j, (Std.Rco.mem_iff.mp hj).2⟩ (F j),
        s.snd.fst.set ⟨j, (Std.Rco.mem_iff.mp hj).2⟩ (G j),
        s.snd.snd.set ⟨j, (Std.Rco.mem_iff.mp hj).2⟩ (H j)⟩ :
        MProd (ℝ^[n]) (MProd (ℝ^[n]) (ℝ^[n]))))
    r.fst.get i = F i ∧ r.snd.fst.get i = G i ∧ r.snd.snd.get i = H i := by
  intro r
  refine forAllIn'_rco_result₃ (Q := fun r : MProd (ℝ^[n]) (MProd (ℝ^[n]) (ℝ^[n])) =>
      r.fst.get i = F i ∧ r.snd.fst.get i = G i ∧ r.snd.snd.get i = H i) 0 n (Nat.zero_le _) init _
    (fun k s => ∀ j : Fin n, (j : ℕ) < k →
      s.fst.get j = F j ∧ s.snd.fst.get j = G j ∧ s.snd.snd.get j = H j) ?_ ?_ ?_
  · intro j hj
    omega
  · intro k hk s hs j hj
    by_cases hjk : (j : ℕ) = k
    · have : j = ⟨k, (Std.Rco.mem_iff.mp hk).2⟩ := Fin.ext hjk
      subst this
      simp only [get_set_self, and_self]
    · have hne : (⟨k, (Std.Rco.mem_iff.mp hk).2⟩ : Fin n) ≠ j := fun e => hjk (by rw [← e])
      simp only [get_set_of_ne _ _ hne]
      exact hs j (by omega)
  · intro s hs
    exact hs i i.2

/-- The entries of `bands`: with `α₀ = closureCoupling c`, `diag = 1`; `lower = upper = c.α` if
`periodic`, otherwise `closedLower` and `closedUpper` of `Theory.FinDiff.Compact` with the coupling
`narrowCoupling c` of rows `1` and `n - 2`.
Proof: routine (`writeLoop3_get`). -/
theorem Compact.bands_get {k n : ℕ} (c : Compact ℝ k) (periodic : Bool) (i : Fin n) :
    ((Impl.FinDiff.Compact.bands c periodic n).1.get i =
        if periodic then c.α else
          Theory.FinDiff.Compact.closedLower c.α (Impl.FinDiff.Compact.narrowCoupling c)
            (Compact.closureCoupling c) n i) ∧
      (Impl.FinDiff.Compact.bands c periodic n).2.1.get i = 1 ∧
      (Impl.FinDiff.Compact.bands c periodic n).2.2.get i =
        if periodic then c.α else
          Theory.FinDiff.Compact.closedUpper c.α (Impl.FinDiff.Compact.narrowCoupling c)
            (Compact.closureCoupling c) n i := by
  unfold Impl.FinDiff.Compact.bands
  simp only [Id.run, pure, bind]
  refine ⟨(writeLoop3_get _ _ _ _ i).1.trans ?_, (writeLoop3_get _ _ _ _ i).2.1.trans ?_,
    (writeLoop3_get _ _ _ _ i).2.2.trans ?_⟩
  · by_cases hp : periodic = true
    · simp [hp]
    · simp only [hp, Theory.FinDiff.Compact.closedLower, Compact.closureCoupling]
      simp
      split_ifs <;> first | rfl | (cases c.closure <;> rfl)
  · rfl
  · by_cases hp : periodic = true
    · simp [hp]
    · simp only [hp, Theory.FinDiff.Compact.closedUpper, Compact.closureCoupling]
      simp
      split_ifs <;> first | rfl | (cases c.closure <;> rfl)

/-! ### The bands and the Theory matrices -/

/-- `finRotate n` is the successor modulo `n`.
Proof: routine (`coe_finRotate`). -/
theorem finRotate_eq_mod {n : ℕ} (i : Fin n) :
    finRotate n i = ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    apply Fin.ext
    show ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = ((i : ℕ) + 1) % (m + 1)
    rw [coe_finRotate]
    split_ifs with h
    · have : (i : ℕ) = m := by simpa [Fin.ext_iff] using h
      simp [this]
    · have : (i : ℕ) ≠ m := fun e => h (Fin.ext (by simpa using e))
      have := i.2
      rw [Nat.mod_eq_of_lt (by omega)]

/-- The inverse of `finRotate n` is the predecessor modulo `n`.
Proof: routine (`finRotate_eq_mod`). -/
theorem finRotate_symm_eq_mod {n : ℕ} (i : Fin n) :
    (finRotate n).symm i = ⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rw [Equiv.symm_apply_eq, finRotate_eq_mod]
  apply Fin.ext
  show (i : ℕ) = (((i : ℕ) + n - 1) % n + 1) % n
  have := i.2
  have h1 : ((i : ℕ) + n - 1) % n = if 0 < (i : ℕ) then (i : ℕ) - 1 else n - 1 := by
    split_ifs with h
    · have : (i : ℕ) + n - 1 = ((i : ℕ) - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : (i : ℕ) = 0 := by omega
      rw [this]; simp
  rw [h1]
  split_ifs with h
  · rw [show (i : ℕ) - 1 + 1 = i by omega, Nat.mod_eq_of_lt this]
  · have : (i : ℕ) = 0 := by omega
    rw [this, show n - 1 + 1 = n by omega, Nat.mod_self]

/-- The coupling of rows `1` and `n - 2` is below `1/2` whenever `c.α` is.
Proof: routine (the three cases of `narrowCoupling`). -/
theorem Compact.narrowCoupling_abs_lt {k : ℕ} (c : Compact ℝ k) (hα : |c.α| < 1 / 2) :
    |Impl.FinDiff.Compact.narrowCoupling c| < 1 / 2 := by
  unfold Impl.FinDiff.Compact.narrowCoupling
  split_ifs
  · rw [abs_of_pos (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num
  · exact hα

/-- The cyclic product of the periodic bands is the matrix product with
`Theory.FinDiff.Compact.cyclicMatrix`: `cycApply` of the bands of `bands c true n` at `v` is row `i`
of `cyclicMatrix c.α n *ᵥ v`.
Proof: routine (`bands_get`, `cyclicMatrix_mulVec`, `finRotate_eq_mod`). -/
theorem Compact.cycApply_bands {k n : ℕ} (c : Compact ℝ k) (v : Fin n → ℝ) (i : Fin n) :
    SciLeanReborn.Spec.LinearAlgebra.Tridiagonal.cycApply
        ((Impl.FinDiff.Compact.bands c true n).1[·]) ((Impl.FinDiff.Compact.bands c true n).2.1[·])
        ((Impl.FinDiff.Compact.bands c true n).2.2[·]) v i =
      (Theory.FinDiff.Compact.cyclicMatrix c.α n *ᵥ v) i := by
  rw [Theory.FinDiff.Compact.cyclicMatrix_mulVec, finRotate_eq_mod, finRotate_symm_eq_mod]
  unfold SciLeanReborn.Spec.LinearAlgebra.Tridiagonal.cycApply
  simp only [Tensor.getElem_eq_get, (Compact.bands_get c true i).1, (Compact.bands_get c true i).2.1,
    (Compact.bands_get c true i).2.2, ↓reduceIte, smul_eq_mul, one_mul]

/-- The tridiagonal product of the closed bands is the matrix product with
`Theory.FinDiff.Compact.closedMatrix c.α (narrowCoupling c) cl.α₀` for a scheme with the closure
`cl`: `triApply` of the bands of `bands c false n` at `v` is row `i` of the matrix product.
Proof: routine (`bands_get`, `triMatrix_mulVec`). -/
theorem Compact.triApply_bands {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (v : Fin n → ℝ) (i : Fin n) :
    SciLeanReborn.Spec.LinearAlgebra.Tridiagonal.triApply
        ((Impl.FinDiff.Compact.bands c false n).1[·]) ((Impl.FinDiff.Compact.bands c false n).2.1[·])
        ((Impl.FinDiff.Compact.bands c false n).2.2[·]) v i =
      (Theory.FinDiff.Compact.closedMatrix c.α (Impl.FinDiff.Compact.narrowCoupling c) cl.α₀ n *ᵥ
        v) i := by
  have hcc : Compact.closureCoupling c = cl.α₀ := by
    unfold Compact.closureCoupling; rw [hc]
  unfold Theory.FinDiff.Compact.closedMatrix
  rw [Theory.FinDiff.Compact.triMatrix_mulVec]
  unfold SciLeanReborn.Spec.LinearAlgebra.Tridiagonal.triApply
  simp only [Tensor.getElem_eq_get, (Compact.bands_get c false i).1, (Compact.bands_get c false i).2.1,
    (Compact.bands_get c false i).2.2, hcc, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, one_mul]

/-! ### The sums of the right-hand side -/

/-- `rowSum` is the weighted sum of the stencil over `read .oneSided`.
Proof: routine (`forAllIn'_add_sum`). -/
theorem Compact.rowSum_eq {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (h : ℝ) (u : ℝ^[n])
    (i : ℕ) :
    Impl.FinDiff.Compact.rowSum s h u i =
      ∑ j : Fin k, s.weights.get j * Stencil.read .oneSided h u ((i : ℤ) + s.offsets[j]) := by
  unfold Impl.FinDiff.Compact.rowSum
  simp only [Id.run, pure, bind]
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum k _ (fun j => if hj : j < k then
      s.weights.get ⟨j, hj⟩ * Stencil.read .oneSided h u ((i : ℤ) + s.offsets[j]'hj) else 0) _
      ?_).trans ?_
  · intro j hj acc
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range, zero_add]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- `mirrorSum` is the weighted sum of the stencil at the mirrored points `n - 1 - oⱼ`.
Proof: routine. -/
theorem Compact.mirrorSum_eq {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (h : ℝ)
    (u : ℝ^[n]) :
    Impl.FinDiff.Compact.mirrorSum s h u =
      ∑ j : Fin k, s.weights.get j *
        Stencil.read .oneSided h u ((n : ℤ) - 1 - s.offsets[j]) := by
  unfold Impl.FinDiff.Compact.mirrorSum
  simp only [Id.run, pure, bind]
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum k _ (fun j => if hj : j < k then
      s.weights.get ⟨j, hj⟩ * Stencil.read .oneSided h u ((n : ℤ) - 1 - s.offsets[j]'hj) else 0) _
      ?_).trans ?_
  · intro j hj acc
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range, zero_add]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- In range, `read` is the extension `w` of the data (any boundary treatment).
Proof: routine (`read_fin`). -/
theorem read_eq_ext {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (w : ℤ → ℝ)
    (hu : ∀ i : Fin n, u.get i = w i) (idx : ℤ) (h0 : 0 ≤ idx) (h1 : idx < n) :
    Stencil.read bc h u idx = w idx := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, (j : ℤ) = idx := ⟨⟨idx.toNat, by omega⟩, by simp; omega⟩
  subst hj
  rw [read_fin, hu]

/-- The entry `i` of `rightSide c false` in a row with both neighbours (`0 < i`, `i + 1 < n`):
the narrow-scheme formula in the rows `1` and `n - 2`, the interior formula in the others.
Proof: routine (`writeLoop_get`). -/
theorem Compact.rightSide_closed_mid {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u : ℝ^[n]) (i : Fin n)
    (h0 : 0 < (i : ℕ)) (h1 : (i : ℕ) + 1 < n) :
    (Impl.FinDiff.Compact.rightSide c false h u).get i =
      if (i : ℕ) = 1 ∨ (i : ℕ) = n - 2 then
        (if c.rhs.derivative = 1 then
          3 / 4 * (Stencil.read .oneSided h u ((i : ℤ) + 1) -
            Stencil.read .oneSided h u ((i : ℤ) - 1)) / h ^ c.rhs.derivative
        else if c.rhs.derivative = 2 then
          (6 / 5 * Stencil.read .oneSided h u ((i : ℤ) - 1) -
            12 / 5 * Stencil.read .oneSided h u (i : ℤ) +
            6 / 5 * Stencil.read .oneSided h u ((i : ℤ) + 1)) / h ^ c.rhs.derivative
        else Impl.FinDiff.Compact.rowSum c.rhs h u i / h ^ c.rhs.derivative)
      else Impl.FinDiff.Compact.rowSum c.rhs h u i / h ^ c.rhs.derivative := by
  unfold Impl.FinDiff.Compact.rightSide
  simp only [Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind]
  refine (writeLoop_get _ _ _).trans ?_
  have e1 : ¬ ((i : ℕ) = 0) := by omega
  have e2 : ¬ ((i : ℕ) = n - 1) := by omega
  simp only [e1, e2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]

/-- Row `0` of `rightSide c false`: `(∑ⱼ cl.wⱼ w(cl.oⱼ)) / h ^ m₀`.
Proof: routine. -/
theorem Compact.rightSide_closed_zero {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (h : ℝ) (u : ℝ^[n]) (w : ℤ → ℝ)
    (hu : ∀ i : Fin n, u.get i = w i) (hn : 4 ≤ n)
    (hoff : ∀ j : Fin 4, 0 ≤ cl.rhs.offsets[j] ∧ cl.rhs.offsets[j] ≤ 3) :
    (Impl.FinDiff.Compact.rightSide c false h u).get ⟨0, by omega⟩ =
      (∑ j : Fin 4, cl.rhs.weights.get j * w (cl.rhs.offsets[j])) / h ^ cl.rhs.derivative := by
  unfold Impl.FinDiff.Compact.rightSide
  simp only [Bool.false_eq_true, ↓reduceIte, hc, Id.run, pure, bind]
  refine (writeLoop_get _ _ _).trans ?_
  simp only [↓reduceIte]
  rw [Compact.rowSum_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hoff j
  rw [read_eq_ext .oneSided h u w hu _ (by omega) (by omega)]
  simp

/-- Row `n - 1` of `rightSide c false`, the mirror image:
`(-1) ^ m₀ (∑ⱼ cl.wⱼ w(n - 1 - cl.oⱼ)) / h ^ m₀`.
Proof: routine. -/
theorem Compact.rightSide_closed_last {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (h : ℝ) (u : ℝ^[n]) (w : ℤ → ℝ)
    (hu : ∀ i : Fin n, u.get i = w i) (hn : 4 ≤ n)
    (hoff : ∀ j : Fin 4, 0 ≤ cl.rhs.offsets[j] ∧ cl.rhs.offsets[j] ≤ 3) :
    (Impl.FinDiff.Compact.rightSide c false h u).get ⟨n - 1, by omega⟩ =
      (-1) ^ cl.rhs.derivative *
        (∑ j : Fin 4, cl.rhs.weights.get j * w ((n : ℤ) - 1 - cl.rhs.offsets[j])) /
          h ^ cl.rhs.derivative := by
  unfold Impl.FinDiff.Compact.rightSide
  simp only [Bool.false_eq_true, ↓reduceIte, hc, Id.run, pure, bind]
  refine (writeLoop_get _ _ _).trans ?_
  have e1 : ¬ (n - 1 = 0) := by omega
  simp only [e1, ↓reduceIte]
  rw [Compact.mirrorSum_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hoff j
  rw [read_eq_ext .oneSided h u w hu _ (by omega) (by omega)]

/-- Row `i` of `rightSide c false` for `2 ≤ i`, `i + 3 ≤ n` and interior offsets `|oⱼ| ≤ 2`:
`(∑ⱼ wⱼ w(i + oⱼ)) / h ^ m`.
Proof: routine (`rightSide_closed_mid`, `rowSum_eq`). -/
theorem Compact.rightSide_closed_interior {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u.get i = w i)
    (hoff : ∀ j : Fin k, |c.rhs.offsets[j]| ≤ 2) (i : Fin n) (hi : 2 ≤ (i : ℕ))
    (hi' : (i : ℕ) + 3 ≤ n) :
    (Impl.FinDiff.Compact.rightSide c false h u).get i =
      (∑ j : Fin k, c.rhs.weights.get j * w ((i : ℤ) + c.rhs.offsets[j])) /
        h ^ c.rhs.derivative := by
  rw [Compact.rightSide_closed_mid c h u i (by omega) (by omega)]
  have e1 : ¬ ((i : ℕ) = 1 ∨ (i : ℕ) = n - 2) := by omega
  simp only [e1, ↓reduceIte]
  rw [Compact.rowSum_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := abs_le.mp (hoff j)
  rw [read_eq_ext .oneSided h u w hu _ (by omega) (by omega)]

/-- The rows `1` and `n - 2` of `rightSide c false` for `m = 1`: the right side of `first4`,
`3/4 (w(i+1) - w(i-1)) / h`.
Proof: routine. -/
theorem Compact.rightSide_closed_narrow_first {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u.get i = w i) (hn : 4 ≤ n) (hm : c.rhs.derivative = 1)
    (i : Fin n) (hi : (i : ℕ) = 1 ∨ (i : ℕ) = n - 2) :
    (Impl.FinDiff.Compact.rightSide c false h u).get i =
      3 / 4 * (w ((i : ℤ) + 1) - w ((i : ℤ) - 1)) / h := by
  rw [Compact.rightSide_closed_mid c h u i (by omega) (by omega)]
  simp only [hi, ↓reduceIte, hm, pow_one]
  rw [read_eq_ext .oneSided h u w hu ((i : ℤ) + 1) (by omega) (by omega),
    read_eq_ext .oneSided h u w hu ((i : ℤ) - 1) (by omega) (by omega)]

/-- The rows `1` and `n - 2` of `rightSide c false` for `m = 2`: the right side of `second4`,
`(6/5 w(i-1) - 12/5 w(i) + 6/5 w(i+1)) / h ^ 2`.
Proof: routine. -/
theorem Compact.rightSide_closed_narrow_second {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u.get i = w i) (hn : 4 ≤ n) (hm : c.rhs.derivative = 2)
    (i : Fin n) (hi : (i : ℕ) = 1 ∨ (i : ℕ) = n - 2) :
    (Impl.FinDiff.Compact.rightSide c false h u).get i =
      (6 / 5 * w ((i : ℤ) - 1) - 12 / 5 * w (i : ℤ) + 6 / 5 * w ((i : ℤ) + 1)) / h ^ 2 := by
  rw [Compact.rightSide_closed_mid c h u i (by omega) (by omega)]
  simp only [hi, ↓reduceIte, hm, show (2 : ℕ) ≠ 1 by norm_num]
  rw [read_eq_ext .oneSided h u w hu ((i : ℤ) + 1) (by omega) (by omega),
    read_eq_ext .oneSided h u w hu ((i : ℤ) - 1) (by omega) (by omega),
    read_eq_ext .oneSided h u w hu (i : ℤ) (by omega) (by omega)]

/-- The rows `1` and `n - 2` of `rightSide c false` for another `m`: the interior row, as long as
no offset reaches outside the grid.
Proof: routine. -/
theorem Compact.rightSide_closed_narrow_other {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u.get i = w i) (hn : 4 ≤ n) (hm1 : c.rhs.derivative ≠ 1)
    (hm2 : c.rhs.derivative ≠ 2) (i : Fin n) (hi : (i : ℕ) = 1 ∨ (i : ℕ) = n - 2)
    (hrange : ∀ j : Fin k, 0 ≤ (i : ℤ) + c.rhs.offsets[j] ∧ (i : ℤ) + c.rhs.offsets[j] < n) :
    (Impl.FinDiff.Compact.rightSide c false h u).get i =
      (∑ j : Fin k, c.rhs.weights.get j * w ((i : ℤ) + c.rhs.offsets[j])) /
        h ^ c.rhs.derivative := by
  rw [Compact.rightSide_closed_mid c h u i (by omega) (by omega)]
  simp only [hi, ↓reduceIte, hm1, hm2]
  rw [Compact.rowSum_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [read_eq_ext .oneSided h u w hu _ (hrange j).1 (hrange j).2]

/-- `rightSide c true` is `Stencil.applyInPlace` of the right-hand stencil on the periodic
boundary, so its entries are the convolution sum on the periodic extension `w` of the data.
Proof: routine (`Stencil.apply_periodic`). -/
theorem Compact.rightSide_periodic {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u : ℝ^[n]) (w : ℤ → ℝ)
    (hw : ∀ i : ℤ, w (i + n) = w i) (hu : ∀ i : Fin n, u.get i = w i) (i : Fin n) :
    (Impl.FinDiff.Compact.rightSide c true h u).get i =
      (∑ j : Fin k, c.rhs.weights.get j * w ((i : ℤ) + c.rhs.offsets[j])) /
        h ^ c.rhs.derivative := by
  unfold Impl.FinDiff.Compact.rightSide
  simp only [↓reduceIte]
  exact Stencil.apply_periodic c.rhs h u w hw (fun i => by simpa [Tensor.getElem_eq_get] using hu i) i

end SciLeanReborn.Spec.FinDiff
