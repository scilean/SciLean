/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Theory.DiscreteHamiltonian
public import SciLeanExamples.Schrodinger.Internal.Theory.GridSums

/-!
# Theory: the gap above the lowest discrete energy

Let `φ` be a positive eigenvector of the discrete Hamiltonian `discreteH h d` with eigenvalue `E₀`
and least entry at least `m`.

* `add_mul_sum_sq_le_of_orthogonal`: every vector orthogonal to `φ` has quadratic form at least
  `E₀ + m ^ 2 / (2 * h ^ 2 * n * ∑ φ²)` times its squared length. With `h = L / n` and
  `h * ∑ φ² = 1` the gap is `m ^ 2 / (2 * L)`, uniform in `n`.
* `eq_smul_of_eigen`: the eigenvalue `E₀` is simple, every eigenvector for it is a multiple of `φ`.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

section

variable {n : ℕ} [NeZero n]

/-- The gap above the lowest discrete energy. If `discreteH h d φ = E₀ • φ` with every entry of `φ`
at least `m > 0`, then every `u` orthogonal to `φ` satisfies
$(E₀ + m^2 / (2 h^2 n ∑ φ_i^2)) ∑ u_i^2 ≤ ∑ u_i (H u)_i$, for every grid spacing `h ≠ 0`. For the
normalized `φ` on a cell of length `L = h n`, the gap is $m^2 / (2 L)$.
Proof: routine (ground-state transform with `w = u / φ`; orthogonality gives every `w i` a partner
`w j` of the opposite sign, so `w i ^ 2 ≤ (w i - w j) ^ 2`, which Cauchy–Schwarz along the grid
bounds by the weighted sum of the squared jumps). -/
theorem add_mul_sum_sq_le_of_orthogonal (h : ℝ) (hh : h ≠ 0) (d φ : Fin n → ℝ) (E₀ m : ℝ)
    (hφ : discreteH h d φ = E₀ • φ) (hm : 0 < m) (hmφ : ∀ i, m ≤ φ i) (u : Fin n → ℝ)
    (hu : ∑ i, u i * φ i = 0) :
    (E₀ + m ^ 2 / (2 * h ^ 2 * n * ∑ i, φ i ^ 2)) * ∑ i, u i ^ 2 ≤
      ∑ i, u i * discreteH h d u i := by
  have hpos : ∀ i, 0 < φ i := fun i => hm.trans_le (hmφ i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, φ i ^ 2 := ⟨_, rfl⟩
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos (fun i _ => pow_pos (hpos i) 2) Finset.univ_nonempty
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, ∀ i, u i = w i * φ i :=
    ⟨fun i => u i / φ i, fun i => by field_simp [(hpos i).ne']⟩
  have hdiv : ∀ i, u i / φ i = w i := fun i => by
    rw [hw i]; field_simp [(hpos i).ne']
  have hP : ∑ i, w i * φ i ^ 2 = 0 := by
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
  have key := sum_mul_discreteH_eq_of_eigen h d φ u hpos hφ
  simp only [hdiv] at key
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ i, φ i * φ (i + 1) * (w (i + 1) - w i) ^ 2 := ⟨_, rfl⟩
  rw [← hJ] at key
  have hsq : ∀ i, w i ^ 2 ≤ n / m ^ 2 * J := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, w i * w j ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have hp : 0 < ∑ j, w i * w j * φ j ^ 2 :=
        Finset.sum_pos (fun j _ => mul_pos (hcon j) (pow_pos (hpos j) 2)) Finset.univ_nonempty
      have h0 : ∑ j, w i * w j * φ j ^ 2 = 0 := by
        have : ∑ j, w i * w j * φ j ^ 2 = w i * ∑ j, w j * φ j ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hP, mul_zero]
      linarith
    have h1 : (w i - w j) ^ 2 ≤ n / m ^ 2 * J := by
      rw [hJ]
      exact sq_sub_le_card_div_mul_sum_jumps w (fun k => φ k * φ (k + 1)) (c := m ^ 2)
        (by positivity)
        (fun k => by
          rw [sq]
          exact mul_le_mul (hmφ k) (hmφ (k + 1)) hm.le (hpos k).le) j i
    nlinarith [sq_nonneg (w j)]
  have hU : ∑ i, u i ^ 2 ≤ S * (n / m ^ 2 * J) := by
    calc ∑ i, u i ^ 2 = ∑ i, φ i ^ 2 * w i ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
      _ ≤ ∑ i, φ i ^ 2 * (n / m ^ 2 * J) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsq i) (sq_nonneg _)
      _ = S * (n / m ^ 2 * J) := by rw [hS, Finset.sum_mul]
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hJ2 : m ^ 2 * ∑ i, u i ^ 2 ≤ J * (n * S) := by
    calc m ^ 2 * ∑ i, u i ^ 2 ≤ m ^ 2 * (S * (n / m ^ 2 * J)) :=
          mul_le_mul_of_nonneg_left hU hm2.le
      _ = J * (n * S) := by field_simp
  have h3 : m ^ 2 * (∑ i, u i ^ 2) / (n * S) ≤ J := by
    rw [div_le_iff₀ (mul_pos hn hSpos)]
    exact hJ2
  have hn' : (n : ℝ) ≠ 0 := hn.ne'
  have hS' : S ≠ 0 := hSpos.ne'
  have h4 : m ^ 2 / (2 * h ^ 2 * n * S) * ∑ i, u i ^ 2 =
      1 / (2 * h ^ 2) * (m ^ 2 * (∑ i, u i ^ 2) / (n * S)) := by
    field_simp
  have h5 : 0 ≤ 1 / (2 * h ^ 2) := by positivity
  rw [← hS, key, add_mul, h4]
  have := mul_le_mul_of_nonneg_left h3 h5
  linarith

/-- The lowest discrete energy is simple. Under the hypotheses of
`SciLean.Theory.Examples.Schrodinger.add_mul_sum_sq_le_of_orthogonal`, every `u` with
`discreteH h d u = E₀ • u` is the multiple $(∑ u_i φ_i / ∑ φ_i^2) φ$ of `φ`.
Proof: routine (the difference of `u` and that multiple is an eigenvector orthogonal to `φ`, and the
gap forces it to be zero). -/
theorem eq_smul_of_eigen (h : ℝ) (hh : h ≠ 0) (d φ : Fin n → ℝ) (E₀ m : ℝ)
    (hφ : discreteH h d φ = E₀ • φ) (hm : 0 < m) (hmφ : ∀ i, m ≤ φ i) (u : Fin n → ℝ)
    (hu : discreteH h d u = E₀ • u) :
    u = ((∑ i, u i * φ i) / ∑ i, φ i ^ 2) • φ := by
  have hpos : ∀ i, 0 < φ i := fun i => hm.trans_le (hmφ i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, φ i ^ 2 := ⟨_, rfl⟩
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos (fun i _ => pow_pos (hpos i) 2) Finset.univ_nonempty
  rw [← hS]
  obtain ⟨α, hα⟩ : ∃ α, α = (∑ i, u i * φ i) / S := ⟨_, rfl⟩
  rw [← hα]
  have hαS : α * S = ∑ i, u i * φ i := by rw [hα]; field_simp
  have hv : discreteH h d (u - α • φ) = E₀ • (u - α • φ) := by
    rw [map_sub, map_smul, hu, hφ, smul_sub, smul_comm α E₀ φ]
  have hvφ : ∑ i, (u - α • φ) i * φ i = 0 := by
    have : ∀ i, (u - α • φ) i * φ i = u i * φ i - α * φ i ^ 2 := fun i => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS, hαS, sub_self]
  have hgap := add_mul_sum_sq_le_of_orthogonal h hh d φ E₀ m hφ hm hmφ (u - α • φ) hvφ
  rw [← hS] at hgap
  have hform : ∑ i, (u - α • φ) i * discreteH h d (u - α • φ) i =
      E₀ * ∑ i, (u - α • φ) i ^ 2 := by
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hform] at hgap
  have hg : 0 < m ^ 2 / (2 * h ^ 2 * n * S) := by
    have : 0 < h ^ 2 := by positivity
    positivity
  have hzero : ∑ i, (u - α • φ) i ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hg hcon]
  have hall : ∀ i, (u - α • φ) i = 0 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((u - α • φ) j))).1
      (le_antisymm hzero (Finset.sum_nonneg fun j _ => sq_nonneg _)) i (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h0
  funext i
  have := hall i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  simpa only [Pi.smul_apply, smul_eq_mul] using sub_eq_zero.1 this

end

end SciLean.Theory.Examples.Schrodinger
