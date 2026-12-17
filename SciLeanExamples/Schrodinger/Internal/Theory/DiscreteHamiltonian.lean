/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SciLean.FiniteDifferences.Internal.Theory.Periodic

/-!
# Theory: the discrete Hamiltonian and its quadratic form

The discrete Hamiltonian `H = -Δ_h / 2 + diag d` on `Fin n → ℝ`, with the periodic second
difference `SciLean.Theory.FinDiff.periodicSecondDiff`, and the facts about its quadratic form
`∑ i, u i * (H u) i` that the convergence proof uses.

* `discreteH`: the operator, as a linear map.
* `sum_mul_discreteH_comm`: `H` is symmetric.
* `sum_mul_discreteH_eq`: the form is `∑ d u²` plus the squared jumps of `u`.
* `mul_sum_sq_le_sum_mul_discreteH`: if `d ≥ c` then the form is at least `c ∑ u²`.
* `sum_abs_mul_discreteH_abs_le`: replacing `u` by `|u|` does not raise the form.
* `sum_mul_discreteH_eq_of_eigen`: the ground-state transform of the form for a positive
  eigenvector `φ`.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Theory.FinDiff

section

variable {n : ℕ} [NeZero n]

/-- The discrete Hamiltonian $H = -Δ_h / 2 + \mathrm{diag}(d)$ on `Fin n → ℝ`, where $Δ_h$ is the
periodic second difference with step `h`: `(H u) i = -(Δ_h u) i / 2 + d i * u i`. -/
noncomputable def discreteH (h : ℝ) (d : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u i := -periodicSecondDiff h u i / 2 + d i * u i
  map_add' u v := by
    funext i
    simp only [periodicSecondDiff, Pi.add_apply]
    ring
  map_smul' c u := by
    funext i
    simp only [periodicSecondDiff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The entries of `discreteH h d u`. -/
@[simp] theorem discreteH_apply (h : ℝ) (d : Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :
    discreteH h d u i = -periodicSecondDiff h u i / 2 + d i * u i := rfl

/-- `H` is symmetric: it can be moved from one vector to the other inside the sum over the nodes. -/
theorem sum_mul_discreteH_comm (h : ℝ) (d u v : Fin n → ℝ) :
    ∑ i, u i * discreteH h d v i = ∑ i, discreteH h d u i * v i := by
  have key := sum_mul_periodicSecondDiff_comm h v u
  simp only [discreteH_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ i, u i * (-periodicSecondDiff h v i / 2) =
      -(∑ i, u i * periodicSecondDiff h v i) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, -periodicSecondDiff h u i / 2 * v i =
      -(∑ i, periodicSecondDiff h u i * v i) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, key]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form of `H`: $∑_i u_i (H u)_i = ∑_i d_i u_i^2 + \frac{1}{2 h^2} ∑_i (u_{i+1} -
u_i)^2$, the potential part plus the sum of the squared jumps along the periodic grid. -/
theorem sum_mul_discreteH_eq (h : ℝ) (d u : Fin n → ℝ) :
    ∑ i, u i * discreteH h d u i =
      ∑ i, d i * u i ^ 2 + 1 / (2 * h ^ 2) * ∑ i, (u (i + 1) - u i) ^ 2 := by
  have hA : ∑ i, u i * u (i - 1) = ∑ i, u i * u (i + 1) := by
    rw [← sum_comp_add_one (fun i => u i * u (i - 1))]
    simp only [add_sub_cancel_right, mul_comm]
  have hB : ∑ i, u (i + 1) ^ 2 = ∑ i, u i ^ 2 := sum_comp_add_one (fun i => u i ^ 2)
  have lhs : ∑ i, u i * discreteH h d u i =
      ∑ i, d i * u i ^ 2 + 1 / (2 * h ^ 2) *
        (2 * ∑ i, u i ^ 2 - ∑ i, u i * u (i - 1) - ∑ i, u i * u (i + 1)) := by
    have : ∀ i, u i * discreteH h d u i = d i * u i ^ 2 + 1 / (2 * h ^ 2) *
        (2 * u i ^ 2 - u i * u (i - 1) - u i * u (i + 1)) := by
      intro i
      simp only [discreteH_apply, periodicSecondDiff]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have rhs : ∑ i, (u (i + 1) - u i) ^ 2 =
      2 * ∑ i, u i ^ 2 - ∑ i, u i * u (i - 1) - ∑ i, u i * u (i + 1) := by
    have : ∀ i, (u (i + 1) - u i) ^ 2 = u (i + 1) ^ 2 + u i ^ 2 - 2 * (u i * u (i + 1)) := by
      intro i; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hB, hA, ← Finset.mul_sum]
    ring
  rw [lhs, rhs]

/-- If `d ≥ c` at every node, the quadratic form of `H` is at least `c ∑ u²`: the kinetic term is
nonnegative. -/
theorem mul_sum_sq_le_sum_mul_discreteH (h : ℝ) (d u : Fin n → ℝ) {c : ℝ} (hc : ∀ i, c ≤ d i) :
    c * ∑ i, u i ^ 2 ≤ ∑ i, u i * discreteH h d u i := by
  rw [sum_mul_discreteH_eq, Finset.mul_sum]
  have h1 : ∑ i, c * u i ^ 2 ≤ ∑ i, d i * u i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
  have h2 : 0 ≤ 1 / (2 * h ^ 2) * ∑ i, (u (i + 1) - u i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

/-- Replacing `u` by its entrywise absolute value does not raise the quadratic form of `H`: the
off-diagonal entries of `H` are nonpositive. -/
theorem sum_abs_mul_discreteH_abs_le (h : ℝ) (d u : Fin n → ℝ) :
    ∑ i, |u i| * discreteH h d (fun j => |u j|) i ≤ ∑ i, u i * discreteH h d u i := by
  rw [sum_mul_discreteH_eq h d (fun j => |u j|), sum_mul_discreteH_eq h d u]
  simp only [sq_abs]
  have hk : ∑ i, (|u (i + 1)| - |u i|) ^ 2 ≤ ∑ i, (u (i + 1) - u i) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      sq_le_sq.2 (by simpa only [abs_abs] using abs_abs_sub_abs_le_abs_sub (u (i + 1)) (u i))
  have : 0 ≤ 1 / (2 * h ^ 2) := by positivity
  nlinarith

/-- The ground-state transform of the quadratic form of `H` for a positive eigenvector: if
`H φ = E₀ φ` with `φ > 0`, then $∑_i u_i (H u)_i = E₀ ∑_i u_i^2 + \frac{1}{2h^2} ∑_i φ_i φ_{i+1}
(u_{i+1}/φ_{i+1} - u_i/φ_i)^2$. -/
theorem sum_mul_discreteH_eq_of_eigen (h : ℝ) (d φ u : Fin n → ℝ) {E₀ : ℝ} (hφ : ∀ i, 0 < φ i)
    (hE : discreteH h d φ = E₀ • φ) :
    ∑ i, u i * discreteH h d u i =
      E₀ * ∑ i, u i ^ 2 + 1 / (2 * h ^ 2) *
        ∑ i, φ i * φ (i + 1) * (u (i + 1) / φ (i + 1) - u i / φ i) ^ 2 := by
  have hne : ∀ i, φ i ≠ 0 := fun i => (hφ i).ne'
  have gs := periodicSecondDiff_ground_state_transform h φ u hne
  have hloc : ∀ i, -periodicSecondDiff h φ i / φ i = 2 * (E₀ - d i) := by
    intro i
    have := congrFun hE i
    simp only [discreteH_apply, Pi.smul_apply, smul_eq_mul] at this
    field_simp [hne i]
    linarith
  simp only [hloc] at gs
  have lhs : ∑ i, u i * discreteH h d u i =
      (∑ i, u i * -periodicSecondDiff h u i) / 2 + ∑ i, d i * u i ^ 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [discreteH_apply]
    ring
  have e : ∑ i, 2 * (E₀ - d i) * u i ^ 2 = 2 * E₀ * ∑ i, u i ^ 2 - 2 * ∑ i, d i * u i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [lhs, gs, e]
  have : 1 / h ^ 2 = 2 * (1 / (2 * h ^ 2)) := by field_simp
  rw [this]
  ring

end

end SciLean.Theory.Examples.Schrodinger
