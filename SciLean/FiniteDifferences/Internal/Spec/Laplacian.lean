/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Operators
public import SciLean.FiniteDifferences.Internal.Spec.Operators
public import SciLean.FiniteDifferences.Internal.Spec.Axis
public import SciLean.FiniteDifferences.Internal.Theory.Operators

/-!
# Spec: the 1D Laplacian at `ℝ`

The statements of `OperatorsSpec.lean` about the 1D Dirichlet Laplacian and about constants.

* `secondCentral2_weights`: the weights `1, -2, 1` of `Stencil.secondCentral2`.
* `read_dirichlet_zero_unitVec`, `toMatrix_secondCentral2_dirichlet`: the matrix of
  `secondCentral2` with zero Dirichlet values is the Theory matrix `tridiag(1, -2, 1) / h²`.
* `laplacian1D_neg_posDef`, `laplacian1D_eigen`, `laplacian1D_consistent`: from the Theory
  `neg_laplacianMatrix_posDef`, `neg_laplacianMatrix_mulVec_eigenvector` and
  `secondDifference_error_le`.
* `getIn_const`, `read_neumann_zero_const`, `fornberg_sum_zero`, `bwRow`, `boundaryWeights_get`,
  `boundaryWeights_rowSum`, `entry_oneSided_const`, `Stencil.apply_const`: a constant is
  annihilated by a stencil of derivative order `≥ 1` with weights summing to `0`, for `periodic`,
  `neumann 0 0` and `oneSided` (the window weights sum to `0` by the moment equation `q = 0`).
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff

/-! ### The stencil `secondCentral2` -/

theorem secondCentral2_weights (j : Fin 3) :
    (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).weights.get j =
      ![1, -2, 1] j := by
  have hoff : ∀ i j : Fin 3, (#v[-1, 0, 1] : Vector ℤ 3)[i] = (#v[-1, 0, 1] : Vector ℤ 3)[j] →
      i = j := by decide
  exact Spec.FinDiff.Stencil.uniform_weights_eq_of_moments (#v[-1, 0, 1] : Vector ℤ 3) 2 hoff ![1, -2, 1]
    (fun q => by fin_cases q <;> norm_num [Fin.sum_univ_succ]) j

/-- The zero-Dirichlet ghost values of the unit vector: for `-1 ≤ idx ≤ n`,
`read (dirichlet 0 0) h eⱼ idx = [idx = j]` (the ghosts `-1` and `n` are `0`).
Proof: routine. -/
theorem read_dirichlet_zero_unitVec {n : ℕ} (h : ℝ) (j : Fin n) (idx : ℤ) (h1 : -1 ≤ idx)
    (h2 : idx ≤ n) :
    Impl.FinDiff.Stencil.read (.dirichlet 0 0) h (unitVec n j) idx = if idx = (j : ℤ) then 1 else 0 := by
  have hn : n ≠ 0 := by have := j.2; omega
  have hj := j.2
  unfold Impl.FinDiff.Stencil.read
  simp only [hn, ↓reduceIte]
  by_cases hr : 0 ≤ idx ∧ idx < n
  · simp only [hr, and_self, ↓reduceIte, getIn_unitVec]
  · simp only [hr, ↓reduceIte]
    have hne : ¬ (idx = (j : ℤ)) := by omega
    by_cases hneg : idx < 0
    · have h0 : (-idx - 1).toNat = 0 := by omega
      simp only [hneg, ↓reduceIte, h0, Nat.cast_zero, zero_mul, zero_add, hne]
    · have h0 : (idx - n).toNat = 0 := by omega
      simp only [hneg, ↓reduceIte, h0, Nat.cast_zero, zero_mul, zero_add, hne]

/-- The matrix of `secondCentral2` with zero Dirichlet values is the Theory matrix
`tridiag(1, -2, 1) / h²`.
Proof: routine (`toMatrix_get`, the entry formula `applyInPlace_get_of_ne_oneSided`, the Dirichlet
ghosts). -/
theorem toMatrix_secondCentral2_dirichlet (n : ℕ) (h : ℝ) :
    Tensor.matrixEquiv (K := ℝ)
      (Stencil.toMatrix (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
        (.dirichlet 0 0) h n) = Theory.FinDiff.laplacianMatrix n h := by
  ext i j
  have hM : Tensor.matrixEquiv (K := ℝ) (Stencil.toMatrix
      (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3) (.dirichlet 0 0) h n) i j =
      (Stencil.toMatrix (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
        (.dirichlet 0 0) h n)[i, j] := rfl
  rw [hM, Stencil.toMatrix_get]
  show (Impl.FinDiff.Stencil.applyInPlace (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
    (.dirichlet 0 0) h (unitVec n j) 0)[i] = _
  rw [Stencil.applyInPlace_get_of_ne_oneSided _ _ (by simp) h]
  have hi := i.2
  have hj := j.2
  have ho0 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(0 : Fin 3)] =
    -1 := rfl
  have ho1 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(1 : Fin 3)] =
    0 := rfl
  have ho2 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(2 : Fin 3)] =
    1 := rfl
  have hd : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).derivative = 2 := rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Tensor.Lemmas.getElem_eq_get, secondCentral2_weights,
    hd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ho0, ho1, ho2]
  rw [read_dirichlet_zero_unitVec h j _ (by omega) (by omega),
    read_dirichlet_zero_unitVec h j _ (by omega) (by omega),
    read_dirichlet_zero_unitVec h j _ (by omega) (by omega)]
  simp only [Theory.FinDiff.laplacianMatrix, Matrix.of_apply]
  have e1 : ((i : ℤ) + -1 = (j : ℤ)) ↔ ((j : ℕ) + 1 = i) := by omega
  have e2 : ((i : ℤ) + 1 = (j : ℤ)) ↔ ((i : ℕ) + 1 = j) := by omega
  have e3 : ((i : ℤ) + 0 = (j : ℤ)) ↔ i = j := by rw [Fin.ext_iff]; omega
  simp only [e1, e2, e3]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  split_ifs <;> ring

/-! ### The statements -/

/-- The 1D Dirichlet negative Laplacian is symmetric positive definite.
Proof: routine (`toMatrix_secondCentral2_dirichlet`, Theory `neg_laplacianMatrix_posDef`). -/
theorem laplacian1D_neg_posDef (n : ℕ) (h : ℝ) (hh : 0 < h) :
    (-(Tensor.matrixEquiv (K := ℝ)
      (Stencil.toMatrix (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
        (.dirichlet 0 0) h n))).PosDef := by
  rw [toMatrix_secondCentral2_dirichlet]
  exact Theory.FinDiff.neg_laplacianMatrix_posDef n hh.ne'

/-- The sine vectors are eigenvectors of the 1D Dirichlet negative Laplacian.
Proof: routine (`toMatrix_secondCentral2_dirichlet`, Theory
`neg_laplacianMatrix_mulVec_eigenvector` and `laplacianEigenvector_ne_zero`). -/
theorem laplacian1D_eigen (n : ℕ) (h : ℝ) (_hh : 0 < h) (k : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (-(Tensor.matrixEquiv (K := ℝ)
        (Stencil.toMatrix (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
          (.dirichlet 0 0) h n))).mulVec v =
        (4 / h ^ 2 * Real.sin (((k : ℕ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2) • v := by
  rw [toMatrix_secondCentral2_dirichlet]
  exact ⟨Theory.FinDiff.laplacianEigenvector n k, Theory.FinDiff.laplacianEigenvector_ne_zero n k,
    Theory.FinDiff.neg_laplacianMatrix_mulVec_eigenvector n h k⟩

/-- The second difference is consistent of order two at the interior nodes.
Proof: routine (`Stencil.apply_interior` with the weights `1, -2, 1`, Theory
`secondDifference_error_le`). -/
theorem laplacian1D_consistent {n : ℕ} (bc : Boundary ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (x₀ h M : ℝ) (hh : 0 < h) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = f (x₀ + (i : ℕ) * h)) (i : Fin n) (hi₀ : 1 ≤ (i : ℕ))
    (hi₁ : (i : ℕ) + 1 < n) :
    |(laplacian1D bc h u)[i] - iteratedDeriv 2 f (x₀ + (i : ℕ) * h)| ≤ h ^ 2 * M / 12 := by
  have ho0 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(0 : Fin 3)] =
    -1 := rfl
  have ho1 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(1 : Fin 3)] =
    0 := rfl
  have ho2 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(2 : Fin 3)] =
    1 := rfl
  have hd : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).derivative = 2 := rfl
  have hi := i.2
  have key := Stencil.apply_interior (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
    bc h u i ![⟨(i : ℕ) - 1, by omega⟩, i, ⟨(i : ℕ) + 1, hi₁⟩] (fun l => by
      fin_cases l
      · simp [ho0]; omega
      · simp [ho1]
      · simp [ho2])
  have hx := Theory.FinDiff.secondDifference_error_le f hf (x₀ + (i : ℕ) * h) h M hh
    (fun y _ => hM y)
  have hl : (laplacian1D bc h u)[i] =
      ((Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).apply bc h u)[i] := rfl
  have e0 : u[(⟨(i : ℕ) - 1, by omega⟩ : Fin n)] = f (x₀ + (i : ℕ) * h - h) := by
    rw [hu]
    congr 1
    simp only [Nat.cast_sub hi₀]
    push_cast
    ring
  have e1 : u[i] = f (x₀ + (i : ℕ) * h) := hu i
  have e2 : u[(⟨(i : ℕ) + 1, hi₁⟩ : Fin n)] = f (x₀ + (i : ℕ) * h + h) := by
    rw [hu]
    congr 1
    push_cast
    ring
  rw [hl, key]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Tensor.Lemmas.getElem_eq_get, secondCentral2_weights,
    hd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp only [Tensor.Lemmas.getElem_eq_get] at e0 e1 e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [e0, e1, e2]
  convert hx using 4
  ring

/-! ### Constants -/

/-- `getIn` of a constant vector, in range, is the constant. Proof: routine. -/
theorem getIn_const {n : ℕ} (u : ℝ^[n]) (c : ℝ) (hu : ∀ i : Fin n, u[i] = c) (m : ℤ)
    (h1 : 0 ≤ m) (h2 : m < n) : Impl.FinDiff.Stencil.getIn u m = c := by
  have e : ((⟨m.toNat, by omega⟩ : Fin n) : ℤ) = m := by simp only; omega
  rw [← e, getIn_fin, ← Tensor.Lemmas.getElem_eq_get, hu]

/-- The zero-Neumann ghost values of a constant vector are the constant (`0 < n`).
Proof: routine (the mirrored index is in range). -/
theorem read_neumann_zero_const {n : ℕ} (hn : 0 < n) (u : ℝ^[n]) (c : ℝ)
    (hu : ∀ i : Fin n, u[i] = c) (h : ℝ) (idx : ℤ) :
    Impl.FinDiff.Stencil.read (.neumann 0 0) h u idx = c := by
  unfold Impl.FinDiff.Stencil.read
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
  by_cases hr : 0 ≤ idx ∧ idx < n
  · simp only [hr, and_self, ↓reduceIte]
    exact getIn_const u c hu idx hr.1 hr.2
  · simp only [hr, ↓reduceIte]
    by_cases hneg : idx < 0
    · simp only [hneg, ↓reduceIte, mul_zero, sub_zero]
      exact getIn_const u c hu _ (by omega) (by omega)
    · simp only [hneg, ↓reduceIte, mul_zero, add_zero]
      exact getIn_const u c hu _ (by omega) (by omega)

/-- The Fornberg weights on nodes `0, …, w - 1` sum to `0` for a derivative of order `m ≥ 1`
(the moment equation `q = 0`).
Proof: routine (`fornberg_eq_fornbergWeights`, Theory `fornbergWeights_moments`). -/
theorem fornberg_sum_zero {w : ℕ} (x₀ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j : Fin w, (Impl.FinDiff.fornberg (Tensor.ofFn fun j : Fin w => ((j : ℕ) : ℝ)) x₀ m)[j] = 0 := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  · have hinj : ∀ i j : Fin w, (Tensor.ofFn fun j : Fin w => ((j : ℕ) : ℝ) : ℝ^[w])[i] =
        (Tensor.ofFn fun j : Fin w => ((j : ℕ) : ℝ) : ℝ^[w])[j] → i = j := by
      intro i j hij
      simp only [Tensor.Lemmas.getElem_ofFn] at hij
      exact Fin.ext (by exact_mod_cast hij)
    have := Theory.FinDiff.fornbergWeights_moments
      (fun j : Fin w => (Tensor.ofFn fun j : Fin w => ((j : ℕ) : ℝ) : ℝ^[w])[j])
      (fun i j h => hinj i j h) x₀ m ⟨0, hw⟩
    simp only [pow_zero, mul_one] at this
    have h0 : ((⟨0, hw⟩ : Fin w) : ℕ) ≠ m := by simp only; omega
    simp only [h0, ↓reduceIte] at this
    simpa [fornberg_eq_fornbergWeights _ x₀ m hinj] using this

/-- The row of the boundary table for the node row `r`: the Fornberg weights of the window.
Proof: none (a definition; the `let`s of `Impl.Stencil.boundaryWeights`). -/
noncomputable def bwRow {k : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (n nl nr r : ℕ) :
    ℝ^[Impl.FinDiff.Stencil.windowWidth s n] :=
  let w : ℕ := Impl.FinDiff.Stencil.windowWidth s n
  let i : ℕ := if r < nl then r else n - nr + (r - nl)
  let a : ℕ := if r < nl then 0 else n - w
  Impl.FinDiff.fornberg (Tensor.ofFn fun j : Fin w => (j.1 : ℝ)) (((i : ℤ) - (a : ℤ) : ℤ) : ℝ)
    s.derivative

/-- The entry `(r, t)` of the boundary table is the entry `t` of the row `bwRow r`.
Proof: routine (`writeLoop2_get`). -/
theorem boundaryWeights_get {k : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (n nl nr r t : ℕ)
    (hr : r < nl + nr) (ht : t < Impl.FinDiff.Stencil.windowWidth s n) :
    (Impl.FinDiff.Stencil.boundaryWeights s n nl nr).get
        (Impl.FinDiff.Stencil.gridIdx (nl + nr) (Impl.FinDiff.Stencil.windowWidth s n) r t hr ht) =
      (bwRow s n nl nr r).get ⟨t, ht⟩ := by
  unfold Impl.FinDiff.Stencil.boundaryWeights
  exact writeLoop2_get (fun r j _ hj => (bwRow s n nl nr r).get ⟨j, hj⟩) _ r t hr ht

/-- Every row of the boundary table sums to `0` for a derivative of order `≥ 1`.
Proof: routine (`boundaryWeights_get`, `fornberg_sum_zero`; rows beyond the table read `0`). -/
theorem boundaryWeights_rowSum {k : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (n nl nr r : ℕ)
    (hm : 1 ≤ s.derivative) :
    ∑ t ∈ Finset.range (Impl.FinDiff.Stencil.windowWidth s n),
      Impl.FinDiff.Stencil.tableGet (Impl.FinDiff.Stencil.boundaryWeights s n nl nr)
        (r * Impl.FinDiff.Stencil.windowWidth s n + t) = 0 := by
  by_cases hr : r < nl + nr
  · rw [← Fin.sum_univ_eq_sum_range (fun t => Impl.FinDiff.Stencil.tableGet
      (Impl.FinDiff.Stencil.boundaryWeights s n nl nr)
      (r * Impl.FinDiff.Stencil.windowWidth s n + t))]
    have : ∀ t : Fin (Impl.FinDiff.Stencil.windowWidth s n),
        Impl.FinDiff.Stencil.tableGet (Impl.FinDiff.Stencil.boundaryWeights s n nl nr)
          (r * Impl.FinDiff.Stencil.windowWidth s n + t) = (bwRow s n nl nr r).get t := by
      intro t
      have hlt : r * Impl.FinDiff.Stencil.windowWidth s n + t <
          (nl + nr) * Impl.FinDiff.Stencil.windowWidth s n := by
        calc _ < r * Impl.FinDiff.Stencil.windowWidth s n + Impl.FinDiff.Stencil.windowWidth s n :=
              Nat.add_lt_add_left t.2 _
          _ = (r + 1) * Impl.FinDiff.Stencil.windowWidth s n := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hr
      unfold Impl.FinDiff.Stencil.tableGet
      simp only [hlt, dite_true]
      exact boundaryWeights_get s n nl nr r t hr t.2
    simp only [this]
    exact fornberg_sum_zero _ _ hm
  · refine Finset.sum_eq_zero fun t _ => ?_
    have hge : (nl + nr) * Impl.FinDiff.Stencil.windowWidth s n ≤
        r * Impl.FinDiff.Stencil.windowWidth s n + t :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
    unfold Impl.FinDiff.Stencil.tableGet
    simp only [not_lt.mpr hge, dite_false]

/-- With `oneSided`, a constant is annihilated by a stencil of derivative order `≥ 1` whose weights
sum to `0`: interior rows by `hw`, boundary rows by the moment equation `q = 0` of the window
weights (`k ≤ n` is not needed).
Proof: routine (`entry`, the three branches of `nodeSum`, `boundaryWeights_rowSum`). -/
theorem entry_oneSided_const {k n : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (h : ℝ)
    (hw : ∑ j : Fin k, s.weights[j] = 0) (hm : 1 ≤ s.derivative) (c : ℝ) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = c) (i : ℕ) :
    entry s .oneSided h u i = 0 := by
  unfold entry
  dsimp only
  rw [div_eq_zero_iff]
  left
  have hos : Impl.FinDiff.Stencil.isOneSided (.oneSided : Boundary ℝ) = true := rfl
  unfold Impl.FinDiff.Stencil.nodeSum
  have hww : Impl.FinDiff.Stencil.windowWidth s n ≤ n := Nat.min_le_right _ _
  have hwin : ∀ (N : ℕ) (W : ℝ^[N]) (r a : ℕ), a + Impl.FinDiff.Stencil.windowWidth s n ≤ n →
      (∀ r', ∑ t ∈ Finset.range (Impl.FinDiff.Stencil.windowWidth s n),
        Impl.FinDiff.Stencil.tableGet W (r' * Impl.FinDiff.Stencil.windowWidth s n + t) = 0) →
      Impl.FinDiff.Stencil.windowSum W (Impl.FinDiff.Stencil.windowWidth s n) r a u = 0 := by
    intro N W r a ha hrow
    rw [windowSum_eq]
    have : ∀ t ∈ Finset.range (Impl.FinDiff.Stencil.windowWidth s n),
        Impl.FinDiff.Stencil.tableGet W (r * Impl.FinDiff.Stencil.windowWidth s n + t) *
          Impl.FinDiff.Stencil.getIn u ((a + t : ℕ) : ℤ) =
        Impl.FinDiff.Stencil.tableGet W (r * Impl.FinDiff.Stencil.windowWidth s n + t) * c := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [getIn_const u c hu _ (by positivity) (by omega)]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hrow r, zero_mul]
  split_ifs with hc hl
  · rw [interiorSum_eq]
    have hc' : (Impl.FinDiff.Stencil.reach s.offsets).1 ≤ i ∧
        i + (Impl.FinDiff.Stencil.reach s.offsets).2 < n := by simpa using hc
    have : ∀ l : Fin k, s.weights.get l *
        Impl.FinDiff.Stencil.getIn u ((i : ℤ) + s.offsets[l]) = s.weights[l] * c := by
      intro l
      have hr := reach_ge s.offsets l
      rw [getIn_const u c hu _ (by omega) (by omega)]
      rfl
    rw [Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_mul, hw, zero_mul]
  · exact hwin _ _ _ _ (by omega) fun r' => boundaryWeights_rowSum s n _ _ r' hm
  · exact hwin _ _ _ _ (by omega) fun r' => boundaryWeights_rowSum s n _ _ r' hm

/-- Periodic and Neumann operators annihilate constants, and so do the one-sided ones for a
derivative of order `≥ 1`: if the weights sum to `0` and `u` is constant, `apply` is `0`.
Proof: routine (`apply_periodic` with a constant, the constant Neumann ghosts, and
`entry_oneSided_const`). -/
theorem Stencil.apply_const {k n : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (hw : ∑ j : Fin k, s.weights[j] = 0) (c : ℝ) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = c)
    (hbc : bc = .periodic ∨ bc = .neumann 0 0 ∨ (bc = .oneSided ∧ 1 ≤ s.derivative ∧ k ≤ n))
    (i : Fin n) :
    (s.apply bc h u)[i] = 0 := by
  rcases hbc with rfl | rfl | ⟨rfl, hm, _⟩
  · rw [Stencil.apply_periodic s h u (fun _ => c) (fun _ => rfl) hu i]
    simp only [← Finset.sum_mul, hw, zero_mul, zero_div]
  · show (Impl.FinDiff.Stencil.applyInPlace s (.neumann 0 0) h u 0)[i] = 0
    rw [Stencil.applyInPlace_get_of_ne_oneSided s _ (by simp) h]
    simp only [read_neumann_zero_const i.pos u c hu h, ← Finset.sum_mul, hw, zero_mul, zero_div]
  · show (Impl.FinDiff.Stencil.applyInPlace s .oneSided h u 0)[i] = 0
    simp only [Tensor.Lemmas.getElem_eq_get]
    rw [applyInPlace_get]
    exact entry_oneSided_const s h hw hm c u hu i

end SciLean.Spec.FinDiff
