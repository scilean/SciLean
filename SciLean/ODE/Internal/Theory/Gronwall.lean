/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Theory: the discrete Grönwall bound for a one-step method

If every step map is `(1 + q)`-Lipschitz and the reference sequence has local error at most `δ`
per step, then the iterates end within `δ / q * (exp (n q) − 1)` of the reference after `n` steps
(`iterate_error_le`). With `q = h Λ` and `δ = C hᵖ⁺¹` this is the global error bound of
`solveFixed_error_le`. For variable steps (the accepted steps of an adaptive solver) the step maps
`Φ k` are `(1 + q k)`-Lipschitz with their own `q k` and the local errors `δ k` are their own too:
the error is at most `∑ₖ<ₙ exp (∑ⱼ∈[k+1,n) q j) * δ k` (`chain_error_le`), and with
`q k = Λ (τ (k + 1) − τ k)` the weights are `exp (Λ (τ n − τ (k + 1)))` (`chain_error_le_times`).
Mathlib only: no NumLean. The error is measured in a seminorm `p : Seminorm ℝ E` on any real vector
space `E`; the norm of a normed space is the case `p = normSeminorm ℝ E`.

* `geom_sum_one_add_le_exp`: `q ∑ₖ<ₙ (1 + q)ᵏ ≤ exp (n q) − 1`.
* `iterate_error_le`: the error recursion `eₖ₊₁ ≤ (1 + q) eₖ + δ` summed to the bound above.
* `chain_error_le`: the same recursion with a `q k` and a local error `δ k` per step.
* `sum_Ico_sub_telescope`: the telescoping sum used by the time form.
* `chain_error_le_times`: the time form of `chain_error_le`.
-/

@[expose] public section

namespace SciLean.Theory.ODE

/-- The geometric sum of `1 + q` is bounded by the exponential: `q ∑ₖ<ₙ (1 + q)ᵏ ≤ exp (n q) − 1`
for `0 ≤ q`. Proof: routine (`geom_sum_mul` gives `(1 + q)ⁿ − 1`, and `1 + q ≤ exp q`). -/
theorem geom_sum_one_add_le_exp {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    q * ∑ k ∈ Finset.range n, (1 + q) ^ k ≤ Real.exp (n * q) - 1 := by
  have h1 : (∑ k ∈ Finset.range n, (1 + q) ^ k) * (1 + q - 1) = (1 + q) ^ n - 1 :=
    geom_sum_mul (1 + q) n
  have h2 : (1 + q) ^ n ≤ Real.exp (n * q) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) n
  have h3 : q * ∑ k ∈ Finset.range n, (1 + q) ^ k = (1 + q) ^ n - 1 := by
    rw [← h1]; ring
  linarith

/-- The error of `n` iterates of maps `Φ k` that are `(1 + q)`-Lipschitz, against a reference
sequence `y` with local errors `p (y (k + 1) − Φ k (y k)) ≤ δ`, is at most
`δ / q * (exp (n q) − 1)`. Proof: routine (the recursion `eₖ₊₁ ≤ (1 + q) eₖ + δ` gives
`eₖ ≤ δ ∑ⱼ<ₖ (1 + q)ʲ` by induction, then `geom_sum_one_add_le_exp`; Mathlib's
`discrete_gronwall` would only give `n δ exp (n q)`). -/
theorem iterate_error_le {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (Φ : ℕ → E → E) (y : ℕ → E)
    (n : ℕ) (q δ : ℝ) (hq : 0 < q)
    (hlip : ∀ k < n, ∀ u v, p (Φ k u - Φ k v) ≤ (1 + q) * p (u - v))
    (hloc : ∀ k < n, p (y (k + 1) - Φ k (y k)) ≤ δ) :
    p (Nat.rec (motive := fun _ => E) (y 0) (fun k u => Φ k u) n - y n) ≤
      δ / q * (Real.exp (n * q) - 1) := by
  have hrec : ∀ k ≤ n, p (Nat.rec (motive := fun _ => E) (y 0) (fun k u => Φ k u) k - y k) ≤
      δ * ∑ j ∈ Finset.range k, (1 + q) ^ j := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have ih' := ih hk'.le
      set z := Nat.rec (motive := fun _ => E) (y 0) (fun k u => Φ k u) k with hz
      have hstep : p (Φ k z - y (k + 1)) ≤ (1 + q) * p (z - y k) + δ := by
        calc p (Φ k z - y (k + 1))
            = p ((Φ k z - Φ k (y k)) + (Φ k (y k) - y (k + 1))) := by congr 1; abel
          _ ≤ p (Φ k z - Φ k (y k)) + p (Φ k (y k) - y (k + 1)) := map_add_le_add p _ _
          _ ≤ (1 + q) * p (z - y k) + δ := by
            gcongr
            · exact hlip k hk' _ _
            · rw [map_sub_rev p]; exact hloc k hk'
      have hδ : 0 ≤ δ := le_trans (apply_nonneg p _) (hloc k hk')
      show p (Φ k z - y (k + 1)) ≤ _
      calc p (Φ k z - y (k + 1)) ≤ (1 + q) * p (z - y k) + δ := hstep
        _ ≤ (1 + q) * (δ * ∑ j ∈ Finset.range k, (1 + q) ^ j) + δ := by gcongr
        _ = δ * ∑ j ∈ Finset.range (k + 1), (1 + q) ^ j := by
          rw [Finset.sum_range_succ']
          simp only [pow_succ, pow_zero, ← Finset.sum_mul]
          ring
  cases n with
  | zero => simp
  | succ n =>
    have hδ : 0 ≤ δ := le_trans (apply_nonneg p _) (hloc 0 (Nat.succ_pos n))
    refine (hrec _ le_rfl).trans ?_
    have hg := geom_sum_one_add_le_exp hq.le (n + 1)
    calc δ * ∑ j ∈ Finset.range (n + 1), (1 + q) ^ j
        = δ / q * (q * ∑ j ∈ Finset.range (n + 1), (1 + q) ^ j) := by field_simp
      _ ≤ δ / q * (Real.exp ((n + 1 : ℕ) * q) - 1) := by gcongr

/-- The error of a chain `x (k + 1) = Φ k (x k)` of maps that are `(1 + q k)`-Lipschitz (with
`0 ≤ q k`) against a reference sequence `y` started at the same point is at most
`∑ₖ<ₙ exp (∑ⱼ∈[k+1,n) q j) * p (y (k + 1) − Φ k (y k))`: each local error is carried to the end by
the later Lipschitz constants. Proof: routine (induction on `n` with the recursion
`eₖ₊₁ ≤ (1 + qₖ) eₖ + δₖ`, `1 + q ≤ exp q`, and `Finset.sum_Ico_succ_top` to extend the weights by
`q n`). -/
theorem chain_error_le {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (Φ : ℕ → E → E) (q : ℕ → ℝ) (n : ℕ)
    (hq : ∀ k < n, 0 ≤ q k)
    (hlip : ∀ k < n, ∀ u v, p (Φ k u - Φ k v) ≤ (1 + q k) * p (u - v)) (x y : ℕ → E)
    (h0 : x 0 = y 0) (hx : ∀ k < n, x (k + 1) = Φ k (x k)) :
    p (x n - y n) ≤ ∑ k ∈ Finset.range n,
      Real.exp (∑ j ∈ Finset.Ico (k + 1) n, q j) * p (y (k + 1) - Φ k (y k)) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have ih' := ih (fun k hk => hq k (by omega)) (fun k hk => hlip k (by omega))
      (fun k hk => hx k (by omega))
    have hqn : 0 ≤ q n := hq n (by omega)
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range n,
        Real.exp (∑ j ∈ Finset.Ico (k + 1) n, q j) * p (y (k + 1) - Φ k (y k)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (apply_nonneg p _)
    have hstep : p (x (n + 1) - y (n + 1)) ≤ (1 + q n) * p (x n - y n) + p (y (n + 1) - Φ n (y n)) := by
      calc p (x (n + 1) - y (n + 1))
          = p ((Φ n (x n) - Φ n (y n)) + (Φ n (y n) - y (n + 1))) := by
            rw [hx n (by omega)]; congr 1; abel
        _ ≤ p (Φ n (x n) - Φ n (y n)) + p (Φ n (y n) - y (n + 1)) := map_add_le_add p _ _
        _ ≤ (1 + q n) * p (x n - y n) + p (y (n + 1) - Φ n (y n)) := by
          gcongr
          · exact hlip n (by omega) _ _
          · rw [map_sub_rev p]
    refine hstep.trans ?_
    rw [Finset.sum_range_succ]
    simp only [Finset.Ico_self, Finset.sum_empty, Real.exp_zero, one_mul]
    have hexp : 1 + q n ≤ Real.exp (q n) := by linarith [Real.add_one_le_exp (q n)]
    calc (1 + q n) * p (x n - y n) + p (y (n + 1) - Φ n (y n))
        ≤ Real.exp (q n) * ∑ k ∈ Finset.range n,
            Real.exp (∑ j ∈ Finset.Ico (k + 1) n, q j) * p (y (k + 1) - Φ k (y k)) +
          p (y (n + 1) - Φ n (y n)) := by
          have h1 : (1 + q n) * p (x n - y n) ≤ (1 + q n) * ∑ k ∈ Finset.range n,
              Real.exp (∑ j ∈ Finset.Ico (k + 1) n, q j) * p (y (k + 1) - Φ k (y k)) :=
            mul_le_mul_of_nonneg_left ih' (by linarith)
          have h2 := mul_le_mul_of_nonneg_right hexp hnonneg
          linarith
      _ = ∑ k ∈ Finset.range n,
            Real.exp (∑ j ∈ Finset.Ico (k + 1) (n + 1), q j) * p (y (k + 1) - Φ k (y k)) +
          p (y (n + 1) - Φ n (y n)) := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
          rw [Finset.sum_Ico_succ_top hk', Real.exp_add]
          ring

/-- The telescoping sum `∑ⱼ∈[m,n) (τ (j + 1) − τ j) = τ n − τ m` for `m ≤ n`.
Proof: routine (`Nat.le_induction`, `Finset.sum_Ico_succ_top`). -/
theorem sum_Ico_sub_telescope (τ : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, (τ (j + 1) - τ j) = τ n - τ m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

/-- The time form of `chain_error_le`: with `q k = Λ (τ (k + 1) − τ k)`, `0 ≤ Λ` and `τ`
nondecreasing on `k < n` (the times of the accepted steps), the weights are
`exp (Λ (τ n − τ (k + 1)))`, the usual Grönwall factor from the time of the local error to the end:
`p (x n − y n) ≤ ∑ₖ<ₙ exp (Λ (τ n − τ (k + 1))) * p (y (k + 1) − Φ k (y k))` for maps `Φ k` that are
`(1 + Λ (τ (k + 1) − τ k))`-Lipschitz. Proof: routine (`chain_error_le` with this `q`, the sum of
the weights telescopes by `sum_Ico_sub_telescope`). -/
theorem chain_error_le_times {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (Φ : ℕ → E → E) (τ : ℕ → ℝ)
    (Λ : ℝ) (n : ℕ) (hΛ : 0 ≤ Λ) (hτ : ∀ k < n, τ k ≤ τ (k + 1))
    (hlip : ∀ k < n, ∀ u v, p (Φ k u - Φ k v) ≤ (1 + Λ * (τ (k + 1) - τ k)) * p (u - v))
    (x y : ℕ → E) (h0 : x 0 = y 0) (hx : ∀ k < n, x (k + 1) = Φ k (x k)) :
    p (x n - y n) ≤ ∑ k ∈ Finset.range n,
      Real.exp (Λ * (τ n - τ (k + 1))) * p (y (k + 1) - Φ k (y k)) := by
  refine (chain_error_le p Φ (fun k => Λ * (τ (k + 1) - τ k)) n
    (fun k hk => mul_nonneg hΛ (sub_nonneg.mpr (hτ k hk))) hlip x y h0 hx).trans_eq ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
  rw [← Finset.mul_sum, sum_Ico_sub_telescope τ hk']

end SciLean.Theory.ODE
