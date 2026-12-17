/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SciLeanExamples.Schrodinger.Internal.Theory.DiscreteHamiltonian
public import SciLeanExamples.Schrodinger.Internal.Theory.EulerLagrange

/-!
# Theory: the discrete ground state

The discrete Hamiltonian `discreteH h d` has a positive normalized eigenvector whose eigenvalue
is the least value of its quadratic form on the unit sphere.

* `exists_pos_eigenvector`: the main statement.
* `exists_isMin_sum_mul_discreteH`: the form attains its minimum on the unit sphere.
* `discreteH_eq_smul_of_isMin`: a minimizer is an eigenvector (first variation).
* `discreteH_abs_eq_smul_of_isMin`: the entrywise absolute value of a minimizer is a minimizer.
* `pos_of_discreteH_eq_smul`: a nonnegative normalized eigenvector is positive (strict maximum
  principle).
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Theory.FinDiff

section

variable {n : ℕ} [NeZero n]

/-- Scaling `u` by `c` scales the quadratic form of `discreteH h d` by `c ^ 2`. -/
theorem sum_smul_mul_discreteH_smul (h : ℝ) (d u : Fin n → ℝ) (c : ℝ) :
    ∑ i, (c • u) i * discreteH h d (c • u) i = c ^ 2 * ∑ i, u i * discreteH h d u i := by
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form `u ↦ ∑ i, u i * discreteH h d u i` attains its minimum `E₀` on the unit
sphere `∑ i, u i ^ 2 = 1` at some `φ`, and `E₀ * ∑ i, u i ^ 2` bounds the form from below for
every `u`. -/
theorem exists_isMin_sum_mul_discreteH (h : ℝ) (d : Fin n → ℝ) :
    ∃ (E₀ : ℝ) (φ : Fin n → ℝ), ∑ i, φ i ^ 2 = 1 ∧
      ∑ i, φ i * discreteH h d φ i = E₀ ∧
      ∀ u : Fin n → ℝ, E₀ * ∑ i, u i ^ 2 ≤ ∑ i, u i * discreteH h d u i := by
  set K : Set (Fin n → ℝ) := {u | ∑ i, u i ^ 2 = 1} with hK
  have hcont : Continuous fun u : Fin n → ℝ => ∑ i, u i * discreteH h d u i :=
    continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul ((continuous_apply i).comp
        (discreteH h d).continuous_of_finiteDimensional)
  have hclosed : IsClosed K :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have := Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg (u j))
      (Finset.mem_univ i)
    simp only [hK, Set.mem_ofPred_eq] at hu
    linarith
  have hne : K.Nonempty := ⟨Pi.single 0 1, by simp [hK, Pi.single_apply, sq]⟩
  obtain ⟨φ, hφK, hmin⟩ := (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMinOn
    hne hcont.continuousOn
  refine ⟨_, φ, hφK, rfl, fun u => ?_⟩
  set s := ∑ i, u i ^ 2 with hs_def
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (u i) : 0 ≤ s).eq_or_lt with hs | hs
  · -- `u = 0`
    have hu : ∀ i, u i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).1 hs.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hs0 : s = 0 := by rw [hs_def]; exact hs.symm
    rw [hs0]
    simp [hu]
  · -- scale `u` onto the sphere
    set c := (Real.sqrt s)⁻¹ with hc
    have hc2 : c ^ 2 = s⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hs.le]
    have hw : c • u ∈ K := by
      simp only [hK, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        ← hs_def, hc2]
      exact inv_mul_cancel₀ hs.ne'
    have := hmin hw
    simp only [Set.mem_ofPred_eq] at this
    rw [sum_smul_mul_discreteH_smul, hc2] at this
    rw [mul_comm]
    exact (le_inv_mul_iff₀ hs).1 this

/-- First variation: if `E₀ * ∑ i, u i ^ 2` bounds the quadratic form of `discreteH h d` from
below for every `u`, with equality at `φ`, then `φ` is an eigenvector with eigenvalue `E₀`. -/
theorem discreteH_eq_smul_of_isMin (h : ℝ) (d φ : Fin n → ℝ) {E₀ : ℝ}
    (hmin : ∀ u : Fin n → ℝ, E₀ * ∑ i, u i ^ 2 ≤ ∑ i, u i * discreteH h d u i)
    (hφ : ∑ i, φ i * discreteH h d φ i = E₀ * ∑ i, φ i ^ 2) :
    discreteH h d φ = E₀ • φ := by
  set H := discreteH h d
  set r : Fin n → ℝ := H φ - E₀ • φ with hr
  have hsymm : ∑ i, φ i * H r i = ∑ i, H φ i * r i := sum_mul_discreteH_comm h d φ r
  have hlin : ∑ i, (φ i * H r i + r i * H φ i - 2 * E₀ * (φ i * r i)) = 2 * ∑ i, r i ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsymm, ← Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb : 2 * ∑ i, r i ^ 2 = 0 := by
    apply eq_zero_of_forall_mul_add_sq_nonneg
      (c := ∑ i, r i * H r i - E₀ * ∑ i, r i ^ 2)
    intro t
    have h1 := hmin (φ + t • r)
    have hexp : ∑ i, (φ + t • r) i * H (φ + t • r) i - E₀ * ∑ i, (φ + t • r) i ^ 2 =
        (∑ i, φ i * H φ i - E₀ * ∑ i, φ i ^ 2) +
          (∑ i, (φ i * H r i + r i * H φ i - 2 * E₀ * (φ i * r i))) * t +
          (∑ i, r i * H r i - E₀ * ∑ i, r i ^ 2) * t ^ 2 := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hφ, sub_self, zero_add] at hexp
    linarith
  have hr0 : ∀ i, r i = 0 := fun i => by
    have h0 : ∑ i, r i ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (r j)).1 h0 i (Finset.mem_univ i))
  funext i
  have := hr0 i
  simp only [hr, Pi.sub_apply, sub_eq_zero] at this
  exact this

/-- If `φ` is a minimizer as in `discreteH_eq_smul_of_isMin`, so is its entrywise absolute value
`|φ|`, which is therefore a nonnegative eigenvector with eigenvalue `E₀`. -/
theorem discreteH_abs_eq_smul_of_isMin (h : ℝ) (d φ : Fin n → ℝ) {E₀ : ℝ}
    (hmin : ∀ u : Fin n → ℝ, E₀ * ∑ i, u i ^ 2 ≤ ∑ i, u i * discreteH h d u i)
    (hφ : ∑ i, φ i * discreteH h d φ i = E₀ * ∑ i, φ i ^ 2) :
    discreteH h d (fun i => |φ i|) = E₀ • fun i => |φ i| := by
  apply discreteH_eq_smul_of_isMin h d _ hmin
  have h1 := sum_abs_mul_discreteH_abs_le h d φ
  have h2 := hmin fun i => |φ i|
  simp only [sq_abs] at h2 ⊢
  linarith

/-- A nonnegative eigenvector `y` of `discreteH h d` with `∑ i, y i ^ 2 = 1` is positive at every
node, for `h ≠ 0`: a zero entry would force zero neighbours (strict maximum principle). -/
theorem pos_of_discreteH_eq_smul (h : ℝ) (hh : h ≠ 0) (d y : Fin n → ℝ) {E₀ : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i ^ 2 = 1) (hE : discreteH h d y = E₀ • y) :
    ∀ i, 0 < y i := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min d
  set c := d j₀
  -- `c ≤ E₀`: the form at `y` is `E₀`
  have hform : ∑ i, y i * discreteH h d y i = E₀ := by
    rw [hE]
    simp only [Pi.smul_apply, smul_eq_mul]
    trans E₀ * ∑ i, y i ^ 2
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [hy1, mul_one]
  have hcE : c ≤ E₀ := by
    have := mul_sum_sq_le_sum_mul_discreteH h d y hj₀
    rw [hy1, hform] at this
    linarith
  have hrow : ∀ i, -periodicSecondDiff h y i / 2 + (d i - (c - 1)) * y i = (E₀ - (c - 1)) * y i :=
    fun i => by
      have := congrFun hE i
      simp only [discreteH_apply, Pi.smul_apply, smul_eq_mul] at this
      linear_combination this
  apply periodic_maxPrinciple_strict h hh (fun i => d i - (c - 1)) y
    (fun i => by linarith [hj₀ i])
  · intro i
    rw [hrow i]
    exact mul_nonneg (by linarith) (hy i)
  · by_contra hall
    push Not at hall
    have hz : ∀ i, y i = 0 := fun i => by
      have := hall i
      rw [hrow i] at this
      have h0 : y i ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : 0 < (E₀ - (c - 1)) * y i := mul_pos (by linarith) hpos
        linarith
      exact le_antisymm h0 (hy i)
    simp [hz] at hy1

/-- The discrete Hamiltonian `discreteH h d`, `h ≠ 0`, has a positive eigenvector `φ` with
`∑ i, φ i ^ 2 = 1` whose eigenvalue `E₀` is the least value of the quadratic form on the unit
sphere: `E₀ * ∑ i, u i ^ 2 ≤ ∑ i, u i * discreteH h d u i` for every `u`. -/
-- Proof sketch: a minimizer on the unit sphere exists by compactness; its absolute value is a
-- minimizer too, hence a nonnegative eigenvector by the first variation, and positive by the
-- strict maximum principle for `H - σ'` with `σ' = min d - 1`.
theorem exists_pos_eigenvector {n : ℕ} [NeZero n] (h : ℝ) (hh : h ≠ 0) (d : Fin n → ℝ) :
    ∃ (E₀ : ℝ) (φ : Fin n → ℝ), (∀ i, 0 < φ i) ∧ ∑ i, φ i ^ 2 = 1 ∧
      discreteH h d φ = E₀ • φ ∧
      ∀ u, E₀ * ∑ i, u i ^ 2 ≤ ∑ i, u i * discreteH h d u i := by
  obtain ⟨E₀, φ, hφ1, hφE, hmin⟩ := exists_isMin_sum_mul_discreteH h d
  have hφ : ∑ i, φ i * discreteH h d φ i = E₀ * ∑ i, φ i ^ 2 := by rw [hφ1, hφE, mul_one]
  have hE := discreteH_abs_eq_smul_of_isMin h d φ hmin hφ
  have hy1 : ∑ i, |φ i| ^ 2 = 1 := by simp only [sq_abs, hφ1]
  exact ⟨E₀, fun i => |φ i|,
    pos_of_discreteH_eq_smul h hh d _ (fun i => abs_nonneg _) hy1 hE, hy1, hE, hmin⟩

end

end SciLean.Theory.Examples.Schrodinger
