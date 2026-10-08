module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Theory: the discrete Grönwall bound for a one-step method with equal steps

If every step map is `(1 + q)`-Lipschitz and the reference sequence has local error at most `δ`
per step, then the iterates end within `δ / q * (exp (n q) − 1)` of the reference after `n` steps
(`iterate_error_le`). With `q = h Λ` and `δ = C hᵖ⁺¹` this is the global error bound of
`solveFixed_error_le`. Mathlib only: no NumLean.

* `geom_sum_one_add_le_exp`: `q ∑ₖ<ₙ (1 + q)ᵏ ≤ exp (n q) − 1`.
* `iterate_error_le`: the error recursion `eₖ₊₁ ≤ (1 + q) eₖ + δ` summed to the bound above.
-/

@[expose] public section

namespace SciLeanReborn.Theory.ODE

/-- The geometric sum of `1 + q` is bounded by the exponential: `q ∑ₖ<ₙ (1 + q)ᵏ ≤ exp (n q) − 1`
for `0 ≤ q`. Proof: routine (`geom_sum_mul` gives `(1 + q)ⁿ − 1`, and `1 + q ≤ exp q`). -/
theorem geom_sum_one_add_le_exp {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    q * ∑ k ∈ Finset.range n, (1 + q) ^ k ≤ Real.exp (n * q) - 1 := by
  have h1 : (∑ k ∈ Finset.range n, (1 + q) ^ k) * (1 + q - 1) = (1 + q) ^ n - 1 :=
    geom_sum_mul (1 + q) n
  have h2 : (1 + q) ^ n ≤ Real.exp (n * q) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) n
  have h3 : q * ∑ k ∈ Finset.range n, (1 + q) ^ k = (1 + q) ^ n - 1 := by
    rw [← h1]; ring
  linarith

/-- The error of `n` iterates of maps `Φ k` that are `(1 + q)`-Lipschitz, against a reference
sequence `y` with local errors `‖y (k + 1) − Φ k (y k)‖ ≤ δ`, is at most
`δ / q * (exp (n q) − 1)`. Proof: routine (the recursion `eₖ₊₁ ≤ (1 + q) eₖ + δ` gives
`eₖ ≤ δ ∑ⱼ<ₖ (1 + q)ʲ` by induction, then `geom_sum_one_add_le_exp`; Mathlib's
`discrete_gronwall` would only give `n δ exp (n q)`). -/
theorem iterate_error_le {E : Type*} [NormedAddCommGroup E] (Φ : ℕ → E → E) (y : ℕ → E)
    (n : ℕ) (q δ : ℝ) (hq : 0 < q)
    (hlip : ∀ k < n, ∀ u v, ‖Φ k u - Φ k v‖ ≤ (1 + q) * ‖u - v‖)
    (hloc : ∀ k < n, ‖y (k + 1) - Φ k (y k)‖ ≤ δ) :
    ‖Nat.rec (motive := fun _ => E) (y 0) (fun k u => Φ k u) n - y n‖ ≤
      δ / q * (Real.exp (n * q) - 1) := by
  have hrec : ∀ k ≤ n, ‖Nat.rec (motive := fun _ => E) (y 0) (fun k u => Φ k u) k - y k‖ ≤
      δ * ∑ j ∈ Finset.range k, (1 + q) ^ j := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have ih' := ih hk'.le
      set z := Nat.rec (motive := fun _ => E) (y 0) (fun k u => Φ k u) k with hz
      have hstep : ‖Φ k z - y (k + 1)‖ ≤ (1 + q) * ‖z - y k‖ + δ := by
        calc ‖Φ k z - y (k + 1)‖
            = ‖(Φ k z - Φ k (y k)) + (Φ k (y k) - y (k + 1))‖ := by congr 1; abel
          _ ≤ ‖Φ k z - Φ k (y k)‖ + ‖Φ k (y k) - y (k + 1)‖ := norm_add_le _ _
          _ ≤ (1 + q) * ‖z - y k‖ + δ := by
            gcongr
            · exact hlip k hk' _ _
            · rw [norm_sub_rev]; exact hloc k hk'
      have hδ : 0 ≤ δ := le_trans (norm_nonneg _) (hloc k hk')
      show ‖Φ k z - y (k + 1)‖ ≤ _
      calc ‖Φ k z - y (k + 1)‖ ≤ (1 + q) * ‖z - y k‖ + δ := hstep
        _ ≤ (1 + q) * (δ * ∑ j ∈ Finset.range k, (1 + q) ^ j) + δ := by gcongr
        _ = δ * ∑ j ∈ Finset.range (k + 1), (1 + q) ^ j := by
          rw [Finset.sum_range_succ']
          simp only [pow_succ, pow_zero, ← Finset.sum_mul]
          ring
  cases n with
  | zero => simp
  | succ n =>
    have hδ : 0 ≤ δ := le_trans (norm_nonneg _) (hloc 0 (Nat.succ_pos n))
    refine (hrec _ le_rfl).trans ?_
    have hg := geom_sum_one_add_le_exp hq.le (n + 1)
    calc δ * ∑ j ∈ Finset.range (n + 1), (1 + q) ^ j
        = δ / q * (q * ∑ j ∈ Finset.range (n + 1), (1 + q) ^ j) := by field_simp
      _ ≤ δ / q * (Real.exp ((n + 1 : ℕ) * q) - 1) := by gcongr

end SciLeanReborn.Theory.ODE
