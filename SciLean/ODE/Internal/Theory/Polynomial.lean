/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Theory.RungeKutta
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

/-!
# Theory: polynomial exactness of an explicit Runge–Kutta step

If the weights and nodes satisfy the quadrature conditions `∑ᵢ bᵢ cᵢ^(k-1) = 1/k` for `k ≤ p`,
the step integrates exactly a right-hand side `f t x = q t` with `q` a polynomial of degree `< p`
(`rkStep_polynomial`); the quadrature rule `h ∑ᵢ bᵢ g (t + cᵢ h)` is exact for `g = sᵐ`, `m < p`
(`rk_quadrature_pow`). This is not exactness for polynomial solutions of an `x`-dependent `f`.
-/

@[expose] public section

namespace SciLean.Theory.ODE

open Finset

/-- The quadrature rule `(bᵢ, cᵢ)` of order `p` integrates the monomials `sᵐ`, `m < p`, over
`[t, t + h]` exactly: `h ∑ᵢ bᵢ (t + cᵢ h)ᵐ = ((t + h)^(m+1) − t^(m+1)) / (m + 1)`.
Proof: routine (binomial expansion, the conditions termwise, `Nat.add_one_mul_choose_eq`). -/
theorem rk_quadrature_pow {s : ℕ} (b c : Fin s → ℝ) (p : ℕ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ p → ∑ i, b i * c i ^ (k - 1) = 1 / k) (m : ℕ) (hm : m < p)
    (t h : ℝ) :
    h * ∑ i, b i * (t + c i * h) ^ m = ((t + h) ^ (m + 1) - t ^ (m + 1)) / (m + 1) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  -- the left side termwise
  have hL : h * ∑ i, b i * (t + c i * h) ^ m =
      ∑ j ∈ range (m + 1), h ^ (j + 1) * t ^ (m - j) * (m.choose j : ℝ) * (1 / ((j : ℝ) + 1)) := by
    have e1 : ∀ i, b i * (t + c i * h) ^ m =
        ∑ j ∈ range (m + 1), b i * c i ^ j * (h ^ j * t ^ (m - j) * (m.choose j : ℝ)) := by
      intro i
      rw [add_comm t, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hc := hord (j + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    rw [← Finset.sum_mul, hc]
    push_cast
    ring
  -- the right side termwise
  have hR : ((t + h) ^ (m + 1) - t ^ (m + 1)) / (m + 1) =
      ∑ j ∈ range (m + 1), h ^ (j + 1) * t ^ (m - j) * (m.choose j : ℝ) * (1 / ((j : ℝ) + 1)) := by
    rw [add_comm t h, add_pow, Finset.sum_range_succ' _ (m + 1)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, one_mul]
    rw [add_sub_cancel_right, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hch : ((m : ℝ) + 1) * (m.choose j : ℝ) = ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have : m + 1 - (j + 1) = m - j := by omega
    rw [this]
    field_simp
    rw [mul_assoc, ← hch]
    ring
  rw [hL, hR]

/-- An explicit Runge–Kutta step with the quadrature conditions up to order `p` is exact for a
state-independent polynomial right-hand side `f t x = q t`, `q s = ∑ₖ sᵏ • αₖ` of degree `< p`,
from the antiderivative `y t = ∑ₖ tᵏ⁺¹/(k + 1) • αₖ`: `rkStep … t h (y t) = y (t + h)`.
The stages do not depend on the state, so `kᵢ = q (t + cᵢ h)` and the step is the quadrature rule
of `rk_quadrature_pow` applied termwise. Proof: routine. -/
theorem rkStep_polynomial {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (p : ℕ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ p → ∑ i, b i * c i ^ (k - 1) = 1 / k)
    (α : Fin p → E) (t h : ℝ) :
    rkStep a b c (fun s _ => ∑ k : Fin p, s ^ (k : ℕ) • α k) t h
        (∑ k : Fin p, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • α k) =
      ∑ k : Fin p, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • α k := by
  have hk : ∀ i, rkStages a c (fun s (_ : E) => ∑ k : Fin p, s ^ (k : ℕ) • α k) t h
      (∑ k : Fin p, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • α k) i =
      ∑ k : Fin p, (t + c i * h) ^ (k : ℕ) • α k := fun i => by
    rw [rkStages_eq]
  have hinc : h • ∑ i, b i • ∑ k : Fin p, (t + c i * h) ^ (k : ℕ) • α k =
      ∑ k : Fin p, (((t + h) ^ ((k : ℕ) + 1) - t ^ ((k : ℕ) + 1)) / ((k : ℕ) + 1)) • α k := by
    have e : ∀ k : Fin p, (((t + h) ^ ((k : ℕ) + 1) - t ^ ((k : ℕ) + 1)) / ((k : ℕ) + 1)) =
        h * ∑ i, b i * (t + c i * h) ^ (k : ℕ) := fun k =>
      (rk_quadrature_pow b c p hord k k.2 t h).symm
    simp_rw [e, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
  simp only [rkStep, rkIncrement, hk]
  rw [hinc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_smul]
  congr 1
  ring

end SciLean.Theory.ODE
