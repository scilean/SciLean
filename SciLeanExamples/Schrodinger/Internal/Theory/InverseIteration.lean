/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Theory: inverse iteration for a symmetric map with a spectral gap

Linear algebra on `Fin n → ℝ` with the dot product `u ⬝ᵥ v = ∑ i, u i * v i`. `A` is a symmetric
linear map, `φ ≠ 0` an eigenvector with eigenvalue `E₀`, and every vector orthogonal to `φ` has
Rayleigh quotient at least `E₀ + g`, `g > 0`. The sequence `v` is inverse iteration with shift
`σ < E₀`: `A (v (k + 1)) - σ • v (k + 1) = v k`.

* `inverseIteration_excess_mul_le`: the energy excess `v k ⬝ᵥ A (v k) - E₀ * (v k ⬝ᵥ v k)` of the
  `k`-th iterate, relative to its squared length, decays like `q ^ (2 * k - 1)`,
  `q = (E₀ - σ) / (E₀ - σ + g)`, with a constant set by the start vector's overlap with `φ`.

The proof splits each iterate along `φ` and its orthogonal complement, so it needs no eigenbasis:
* `dotProduct_eigenvector`: `A u ⬝ᵥ φ = E₀ * (u ⬝ᵥ φ)`.
* `inverseIteration_overlap`: one step divides the overlap with `φ` by `E₀ - σ`.
* `inverseIteration_orth_step`: the parts orthogonal to `φ` follow the same iteration.
* `inverseIteration_orth_contract`: one step shrinks the orthogonal part by `E₀ - σ + g`.
* `dotProduct_self_add_orth`, `excess_add_orth`: length and energy excess of `c • φ + r` with
  `r` orthogonal to `φ`.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

variable {n : ℕ} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {φ : Fin n → ℝ} {E₀ : ℝ}

/-- For a symmetric `A` with `A φ = E₀ • φ`, the overlap of `A u` with `φ` is `E₀` times that
of `u`. -/
theorem dotProduct_eigenvector (hA : ∀ u v : Fin n → ℝ, u ⬝ᵥ A v = A u ⬝ᵥ v)
    (hφ : A φ = E₀ • φ) (u : Fin n → ℝ) : A u ⬝ᵥ φ = E₀ * (u ⬝ᵥ φ) := by
  rw [← hA, hφ, dotProduct_smul, smul_eq_mul]

/-- One step of inverse iteration with shift `σ` divides the overlap with the eigenvector `φ`
by `E₀ - σ`: if `A w - σ • w = u`, then `(E₀ - σ) * (w ⬝ᵥ φ) = u ⬝ᵥ φ`. -/
theorem inverseIteration_overlap (hA : ∀ u v : Fin n → ℝ, u ⬝ᵥ A v = A u ⬝ᵥ v)
    (hφ : A φ = E₀ • φ) {σ : ℝ} {u w : Fin n → ℝ} (h : A w - σ • w = u) :
    (E₀ - σ) * (w ⬝ᵥ φ) = u ⬝ᵥ φ := by
  rw [← h, sub_dotProduct, smul_dotProduct, dotProduct_eigenvector hA hφ, smul_eq_mul]
  ring

/-- The parts orthogonal to the eigenvector `φ` follow the same inverse iteration: if
`A w - σ • w = u`, the same holds for `w` and `u` with their components along `φ` removed. -/
theorem inverseIteration_orth_step (hA : ∀ u v : Fin n → ℝ, u ⬝ᵥ A v = A u ⬝ᵥ v)
    (hφ : A φ = E₀ • φ) {σ : ℝ} {u w : Fin n → ℝ} (h : A w - σ • w = u) :
    A (w - (w ⬝ᵥ φ / (φ ⬝ᵥ φ)) • φ) - σ • (w - (w ⬝ᵥ φ / (φ ⬝ᵥ φ)) • φ) =
      u - (u ⬝ᵥ φ / (φ ⬝ᵥ φ)) • φ := by
  rw [← inverseIteration_overlap hA hφ h, ← h, map_sub, map_smul, hφ]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- One step of inverse iteration contracts the part orthogonal to `φ`. Let `r'` be orthogonal to
`φ` with `A r' - σ • r' = r`, and let every vector orthogonal to `φ` have Rayleigh quotient at
least `E₀ + g`, with `b = E₀ - σ + g > 0`. Then `b * (r' ⬝ᵥ r') ≤ r' ⬝ᵥ r`,
`b ^ 2 * (r' ⬝ᵥ r') ≤ r ⬝ᵥ r` and `b * (r' ⬝ᵥ r) ≤ r ⬝ᵥ r`. -/
theorem inverseIteration_orth_contract {g σ : ℝ}
    (hgap : ∀ r : Fin n → ℝ, r ⬝ᵥ φ = 0 → (E₀ + g) * (r ⬝ᵥ r) ≤ r ⬝ᵥ A r)
    (hb : 0 < E₀ - σ + g) {r r' : Fin n → ℝ} (h : A r' - σ • r' = r) (hr' : r' ⬝ᵥ φ = 0) :
    (E₀ - σ + g) * (r' ⬝ᵥ r') ≤ r' ⬝ᵥ r ∧ (E₀ - σ + g) ^ 2 * (r' ⬝ᵥ r') ≤ r ⬝ᵥ r ∧
      (E₀ - σ + g) * (r' ⬝ᵥ r) ≤ r ⬝ᵥ r := by
  set b := E₀ - σ + g
  have hp : r' ⬝ᵥ r = r' ⬝ᵥ A r' - σ * (r' ⬝ᵥ r') := by
    rw [← h, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h1 : b * (r' ⬝ᵥ r') ≤ r' ⬝ᵥ r := by
    have := hgap r' hr'
    rw [hp]
    linarith
  -- `0 ≤ ‖b • r' - r‖²`
  have h2 : 2 * b * (r' ⬝ᵥ r) ≤ b ^ 2 * (r' ⬝ᵥ r') + r ⬝ᵥ r := by
    have h0 : 0 ≤ (b • r' - r) ⬝ᵥ (b • r' - r) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm r r'] at h0
    linarith
  have h3 : b ^ 2 * (r' ⬝ᵥ r') ≤ b * (r' ⬝ᵥ r) := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  exact ⟨h1, by linarith, by linarith⟩

/-- Pythagoras: for `r` orthogonal to `φ`, `‖c • φ + r‖² = c ^ 2 ‖φ‖² + ‖r‖²`. -/
theorem dotProduct_self_add_orth (c : ℝ) {r : Fin n → ℝ} (hr : r ⬝ᵥ φ = 0) :
    (c • φ + r) ⬝ᵥ (c • φ + r) = c ^ 2 * (φ ⬝ᵥ φ) + r ⬝ᵥ r := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hr, dotProduct_comm φ r]
  ring

/-- The component along the eigenvector `φ` does not change the energy excess: for symmetric `A`
with `A φ = E₀ • φ` and `r` orthogonal to `φ`, the excess `u ⬝ᵥ A u - E₀ * (u ⬝ᵥ u)` of
`u = c • φ + r` equals that of `r`. -/
theorem excess_add_orth (hA : ∀ u v : Fin n → ℝ, u ⬝ᵥ A v = A u ⬝ᵥ v)
    (hφ : A φ = E₀ • φ) (c : ℝ) {r : Fin n → ℝ} (hr : r ⬝ᵥ φ = 0) :
    (c • φ + r) ⬝ᵥ A (c • φ + r) - E₀ * ((c • φ + r) ⬝ᵥ (c • φ + r)) =
      r ⬝ᵥ A r - E₀ * (r ⬝ᵥ r) := by
  have hφr : φ ⬝ᵥ A r = 0 := by
    rw [hA, hφ, smul_dotProduct, dotProduct_comm, hr, smul_zero]
  rw [dotProduct_self_add_orth c hr, map_add, map_smul, hφ]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hr, hφr]
  ring

/-- The bound on inverse iteration in dot-product form; see `inverseIteration_excess_mul_le`. -/
theorem inverseIteration_excess_mul_le_dotProduct
    (hA : ∀ u v : Fin n → ℝ, u ⬝ᵥ A v = A u ⬝ᵥ v) (hφ : A φ = E₀ • φ) (hφ0 : 0 < φ ⬝ᵥ φ)
    {σ g : ℝ} (hσ : σ < E₀) (hg : 0 < g)
    (hgap : ∀ r : Fin n → ℝ, r ⬝ᵥ φ = 0 → (E₀ + g) * (r ⬝ᵥ r) ≤ r ⬝ᵥ A r)
    {v : ℕ → Fin n → ℝ} (hv : ∀ k, A (v (k + 1)) - σ • v (k + 1) = v k) {k : ℕ} (hk : 1 ≤ k) :
    (v k ⬝ᵥ A (v k) - E₀ * (v k ⬝ᵥ v k)) * (v 0 ⬝ᵥ φ) ^ 2 ≤
      (E₀ - σ) * ((E₀ - σ) / (E₀ - σ + g)) ^ (2 * k - 1) * (v 0 ⬝ᵥ v 0) * (φ ⬝ᵥ φ) *
        (v k ⬝ᵥ v k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  set P := φ ⬝ᵥ φ with hP
  set a := E₀ - σ with ha_def
  set b := E₀ - σ + g with hb_def
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  -- the overlaps with `φ` and the orthogonal parts
  set β : ℕ → ℝ := fun j => v j ⬝ᵥ φ with hβ_def
  set r : ℕ → Fin n → ℝ := fun j => v j - (v j ⬝ᵥ φ / P) • φ with hr_def
  set N : ℕ → ℝ := fun j => r j ⬝ᵥ r j with hN_def
  have hsplit : ∀ j, v j = (β j / P) • φ + r j := fun j => by simp [hr_def, hβ_def]
  have hrφ : ∀ j, r j ⬝ᵥ φ = 0 := fun j => by
    simp only [hr_def, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hrstep : ∀ j, A (r (j + 1)) - σ • r (j + 1) = r j := fun j =>
    inverseIteration_orth_step hA hφ (hv j)
  have hstep : ∀ j, b * N (j + 1) ≤ r (j + 1) ⬝ᵥ r j ∧
      b ^ 2 * N (j + 1) ≤ N j ∧ b * (r (j + 1) ⬝ᵥ r j) ≤ N j := fun j =>
    inverseIteration_orth_contract hgap hb (hrstep j) (hrφ (j + 1))
  -- the overlap after `j` steps
  have hβj : ∀ j, a ^ j * β j = β 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih, pow_succ, mul_assoc, inverseIteration_overlap hA hφ (hv j)]
  -- the orthogonal part after `j` steps
  have hdecay : ∀ j, b ^ (2 * j) * N j ≤ N 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      calc b ^ (2 * (j + 1)) * N (j + 1) = b ^ (2 * j) * (b ^ 2 * N (j + 1)) := by ring
        _ ≤ b ^ (2 * j) * N j := mul_le_mul_of_nonneg_left (hstep j).2.1 (by positivity)
        _ ≤ N 0 := ih
  -- lengths
  have hlen : ∀ j, P * (v j ⬝ᵥ v j) = β j ^ 2 + P * N j := fun j => by
    rw [hsplit j, dotProduct_self_add_orth _ (hrφ j), ← hP]
    field_simp
    rfl
  have hN : ∀ j, 0 ≤ N j := fun j => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hN0 : N 0 ≤ v 0 ⬝ᵥ v 0 := by
    have := hlen 0
    nlinarith [sq_nonneg (β 0)]
  -- the excess of the iterate
  set X := v (m + 1) ⬝ᵥ A (v (m + 1)) - E₀ * (v (m + 1) ⬝ᵥ v (m + 1)) with hX_def
  have hX : X = r (m + 1) ⬝ᵥ r m - a * N (m + 1) := by
    have hAr : A (r (m + 1)) = r m + σ • r (m + 1) := by
      rw [← hrstep m, sub_add_cancel]
    rw [hX_def, hsplit (m + 1), excess_add_orth hA hφ _ (hrφ (m + 1)), hAr]
    simp only [hN_def, ha_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hX0 : 0 ≤ X := by
    have := (hstep m).1
    have := hN (m + 1)
    rw [hX]
    nlinarith
  have hXb : b ^ (2 * m + 1) * X ≤ v 0 ⬝ᵥ v 0 := by
    have h1 : X ≤ r (m + 1) ⬝ᵥ r m := by
      rw [hX]
      nlinarith [hN (m + 1)]
    calc b ^ (2 * m + 1) * X ≤ b ^ (2 * m) * (b * (r (m + 1) ⬝ᵥ r m)) := by
          rw [pow_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hb.le) (by positivity)
      _ ≤ b ^ (2 * m) * N m := mul_le_mul_of_nonneg_left (hstep m).2.2 (by positivity)
      _ ≤ N 0 := hdecay m
      _ ≤ v 0 ⬝ᵥ v 0 := hN0
  -- the overlap of the start vector is at most `a ^ (m + 1)` times the length of the iterate
  set W := P * (v (m + 1) ⬝ᵥ v (m + 1)) with hW_def
  have hβW : β 0 ^ 2 ≤ a ^ (2 * m + 2) * W := by
    rw [← hβj (m + 1), hW_def, hlen (m + 1), mul_pow, ← pow_mul,
      show (m + 1) * 2 = 2 * m + 2 by ring]
    have := mul_nonneg (pow_nonneg ha.le (2 * m + 2)) (mul_nonneg hφ0.le (hN (m + 1)))
    nlinarith
  have hβ0 : v 0 ⬝ᵥ φ = β 0 := rfl
  rw [hβ0, div_pow]
  have hB : 0 < b ^ (2 * m + 1) := by positivity
  calc X * β 0 ^ 2 ≤ X * (a ^ (2 * m + 2) * W) := mul_le_mul_of_nonneg_left hβW hX0
    _ = b ^ (2 * m + 1) * X * a ^ (2 * m + 2) * W / b ^ (2 * m + 1) := by
          field_simp
    _ ≤ (v 0 ⬝ᵥ v 0) * a ^ (2 * m + 2) * W / b ^ (2 * m + 1) := by
          gcongr
          · have := hlen (m + 1)
            nlinarith [sq_nonneg (β (m + 1)), hN (m + 1)]
    _ = a * (a ^ (2 * m + 1) / b ^ (2 * m + 1)) * (v 0 ⬝ᵥ v 0) * P * (v (m + 1) ⬝ᵥ v (m + 1)) := by
          rw [hW_def]
          field_simp
          ring

/-- Inverse iteration for a symmetric linear map with a spectral gap. Let `A` be symmetric on
`Fin n → ℝ` for the dot product $⟨u, v⟩ = ∑_i u_i v_i$, let `φ ≠ 0` satisfy `A φ = E₀ • φ`,
and let every `r` orthogonal to `φ` satisfy $⟨r, A r⟩ ≥ (E₀ + g) ⟨r, r⟩$ for a gap `g > 0`.
If the sequence `v` follows inverse iteration with a shift `σ < E₀`,
`A (v (k + 1)) - σ • v (k + 1) = v k`, then for `k ≥ 1` the energy excess of the `k`-th iterate
is small relative to its squared length:
$$(⟨v_k, A v_k⟩ - E_0 ⟨v_k, v_k⟩) ⟨v_0, φ⟩^2 ≤
  (E_0 - σ) q^{2k-1} ⟨v_0, v_0⟩ ⟨φ, φ⟩ ⟨v_k, v_k⟩,$$
with the rate $q = (E_0 - σ) / (E_0 - σ + g) < 1$. -/
-- Proof sketch. Let `a = E₀ - σ`.
-- 1. Split `v k = α k • φ + r k` with `α k = ⟨v k, φ⟩ / ⟨φ, φ⟩`, so `⟨r k, φ⟩ = 0`.
-- 2. Symmetry and `A φ = E₀ φ` give `⟨A r, φ⟩ = E₀ ⟨r, φ⟩`. Hence
--    `⟨v (k+1), φ⟩ = ⟨v k, φ⟩ / a`, and `A (r (k+1)) - σ • r (k+1) = r k`.
-- 3. The gap gives `(a + g) ‖r (k+1)‖² ≤ ⟨r (k+1), (A - σ) r (k+1)⟩ = ⟨r (k+1), r k⟩`, and
--    `0 ≤ ‖(a + g) r (k+1) - r k‖²` then gives `(a + g)² ‖r (k+1)‖² ≤ ‖r k‖²` and
--    `(a + g) ⟨r (k+1), r k⟩ ≤ ‖r k‖²`. So `‖r k‖² ≤ (a + g)^(-2k) ‖r 0‖²`, and
--    `‖r 0‖² ≤ ‖v 0‖²` by Pythagoras.
-- 4. The excess is `⟨v k, A v k⟩ - E₀ ‖v k‖² = ⟨r k, A r k⟩ - E₀ ‖r k‖²
--    = (σ - E₀) ‖r k‖² + ⟨r k, r (k-1)⟩ ≤ (a + g)^(-(2k-1)) ‖v 0‖²`, and it is nonnegative.
-- 5. `‖v k‖² ≥ α k² ‖φ‖² = ⟨v 0, φ⟩² / (a^(2k) ‖φ‖²)`.
theorem inverseIteration_excess_mul_le {n : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hA : ∀ u v : Fin n → ℝ, ∑ i, u i * A v i = ∑ i, A u i * v i)
    (φ : Fin n → ℝ) (E₀ : ℝ) (hφ : A φ = E₀ • φ) (hφ0 : 0 < ∑ i, φ i ^ 2)
    (σ g : ℝ) (hσ : σ < E₀) (hg : 0 < g)
    (hgap : ∀ r : Fin n → ℝ, ∑ i, r i * φ i = 0 → (E₀ + g) * ∑ i, r i ^ 2 ≤ ∑ i, r i * A r i)
    (v : ℕ → Fin n → ℝ) (hv : ∀ k, A (v (k + 1)) - σ • v (k + 1) = v k)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ i, v k i * A (v k) i - E₀ * ∑ i, v k i ^ 2) * (∑ i, v 0 i * φ i) ^ 2 ≤
      (E₀ - σ) * ((E₀ - σ) / (E₀ - σ + g)) ^ (2 * k - 1) * (∑ i, v 0 i ^ 2) *
        (∑ i, φ i ^ 2) * ∑ i, v k i ^ 2 := by
  have hsq : ∀ u : Fin n → ℝ, ∑ i, u i ^ 2 = u ⬝ᵥ u := fun u => by simp [dotProduct, sq]
  simp only [hsq] at hφ0 hgap ⊢
  exact inverseIteration_excess_mul_le_dotProduct hA hφ hφ0 hσ hg hgap hv hk

end SciLean.Theory.Examples.Schrodinger
