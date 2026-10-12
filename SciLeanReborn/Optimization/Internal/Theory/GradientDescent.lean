module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv

/-!
# Gradient descent

The exact gradient-descent step on a real inner product space, and its sublinear rate on convex
`L`-smooth functions. Mathlib only: no NumLean, no `Impl`.

Mathlib has no descent lemma for `LipschitzWith L (gradient f)`, so it is proved here
(`descent_lemma`) by restricting `f` to the segment (`hasDerivAt_line`) and the mean value theorem,
together with first-order convexity (`convex_first_order`) and the one-step inequalities
`gdStep_le` and `gdStep_sub_le` that `gdStep_rate` telescopes.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Optim

/-- One step of gradient descent with a constant step. -/
noncomputable def gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (α : ℝ) (x : E) : E := x - α • gradient f x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of `f` along the line `t ↦ x + t • v` is `⟪∇f (x + t • v), v⟫`.
Proof: routine (chain rule with `HasGradientAt.hasFDerivAt`). -/
theorem hasDerivAt_line (f : E → ℝ) (hdiff : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (gradient f (x + t • v)) v) t := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hf := ((hdiff (x + t • v)).hasGradientAt).hasFDerivAt
  have := hf.comp_hasDerivAt t hl
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using this

/-- The descent lemma: for `f` with an `L`-Lipschitz gradient,
`f y ≤ f x + ⟪∇f x, y - x⟫ + L / 2 ‖y - x‖²`. Mathlib has no version for
`LipschitzWith L (gradient f)`.
Proof: routine (`φ t = f (x + t (y - x)) - t ⟪∇f x, y - x⟫ - L t² / 2 ‖y - x‖²` has `φ' ≤ 0` on
`[0, 1]` by Cauchy–Schwarz and the Lipschitz bound; `antitoneOn_of_hasDerivWithinAt_nonpos`). -/
theorem descent_lemma (f : E → ℝ) (hdiff : Differentiable ℝ f) (L : NNReal)
    (hL : LipschitzWith L (gradient f)) (x y : E) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  set c := inner ℝ (gradient f x) v
  let φ : ℝ → ℝ := fun t => f (x + t • v) - t * c - L / 2 * (t * t) * ‖v‖ ^ 2
  let φ' : ℝ → ℝ := fun t => inner ℝ (gradient f (x + t • v)) v - c - L * t * ‖v‖ ^ 2
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 := hasDerivAt_line f hdiff x v t
    have h2 := (hasDerivAt_id t).mul_const c
    have h3 := (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul ((L : ℝ) / 2)).mul_const
      (‖v‖ ^ 2)
    convert (h1.sub h2).sub h3 using 1
    · funext s
      simp only [φ, Pi.sub_apply, Pi.mul_apply, id]
    · simp only [φ', id]
      ring
  have hφ' : ∀ t, 0 ≤ t → φ' t ≤ 0 := by
    intro t ht
    have hlip : ‖gradient f (x + t • v) - gradient f x‖ ≤ L * (t * ‖v‖) := by
      have := hL.dist_le_mul (x + t • v) x
      simpa [dist_eq_norm, norm_smul, abs_of_nonneg ht] using this
    have hcs := real_inner_le_norm (gradient f (x + t • v) - gradient f x) v
    rw [inner_sub_left] at hcs
    have := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
    simp only [φ']
    nlinarith
  have hanti : AntitoneOn φ (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).hasDerivWithinAt)
      (fun t ht => hφ' t (by rw [interior_Icc] at ht; exact ht.1.le))
  have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, hv, add_sub_cancel] at h
  linarith

/-- First-order convexity: a differentiable convex `f` lies above its tangent planes,
`f x + ⟪∇f x, y - x⟫ ≤ f y`.
Proof: routine (`t ↦ f (x + t (y - x))` is convex; `ConvexOn.le_slope_of_hasDerivAt` at `0`
and `1`). -/
theorem convex_first_order (f : E → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (x y : E) :
    f x + inner ℝ (gradient f x) (y - x) ≤ f y := by
  have hg : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • (y - x))) := by
    have h := hconv.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    have he : (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) = fun t : ℝ => f (x + t • (y - x)) := by
      funext t
      simp [AffineMap.lineMap_apply, add_comm]
    rw [← he]
    simpa using h
  have hs := hg.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (hasDerivAt_line f hdiff x (y - x) 0)
  simp only [slope_def_field, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero,
    div_one] at hs
  linarith

/-- A step `0 < α ≤ 1 / L` has `L α ≤ 1` (and then `0 < L`, since `1 / 0 = 0` in `ℝ`).
Proof: routine. -/
theorem mul_le_one_of_le_one_div (L : NNReal) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L) :
    (L : ℝ) * α ≤ 1 := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg L) with h | h
  · rw [← h] at hα ⊢
    simp at hα
    linarith
  · rw [le_div_iff₀ h] at hα
    linarith

/-- One gradient-descent step with `0 < α ≤ 1 / L` on a function with an `L`-Lipschitz gradient
decreases `f` by at least `α / 2 ‖∇f x‖²`.
Proof: routine (`descent_lemma` at `y = x - α ∇f x`, and `L α ≤ 1`). -/
theorem gdStep_le (f : E → ℝ) (hdiff : Differentiable ℝ f) (L : NNReal)
    (hL : LipschitzWith L (gradient f)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L) (x : E) :
    f (gdStep f α x) ≤ f x - α / 2 * ‖gradient f x‖ ^ 2 := by
  have h := descent_lemma f hdiff L hL x (gdStep f α x)
  have hd : gdStep f α x - x = -(α • gradient f x) := by simp [gdStep]
  rw [hd, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα₀] at h
  have hLα := mul_le_one_of_le_one_div L α hα₀ hα
  have hk := mul_le_mul_of_nonneg_right hLα
    (by positivity : (0 : ℝ) ≤ α * ‖gradient f x‖ ^ 2)
  nlinarith

/-- One gradient-descent step with `0 < α ≤ 1 / L` on a convex function with an `L`-Lipschitz
gradient: `f x⁺ - f z ≤ (‖x - z‖² - ‖x⁺ - z‖²) / (2 α)` for every `z` (the telescoping step of
Nesterov 2.1.14).
Proof: routine (`gdStep_le`, `convex_first_order` at `z`, and
`‖x - z - α g‖² = ‖x - z‖² - 2 α ⟪x - z, g⟫ + α² ‖g‖²`). -/
theorem gdStep_sub_le (f : E → ℝ) (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (L : NNReal) (hL : LipschitzWith L (gradient f)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L)
    (x z : E) :
    f (gdStep f α x) - f z ≤ (‖x - z‖ ^ 2 - ‖gdStep f α x - z‖ ^ 2) / (2 * α) := by
  have h1 := gdStep_le f hdiff L hL α hα₀ hα x
  have h2 := convex_first_order f hconv hdiff x z
  have hi : inner ℝ (gradient f x) (z - x) = -inner ℝ (x - z) (gradient f x) := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have key : f (gdStep f α x) - f z ≤
      inner ℝ (x - z) (gradient f x) - α / 2 * ‖gradient f x‖ ^ 2 := by
    linarith
  have hx : gdStep f α x - z = (x - z) - α • gradient f x := by
    simp only [gdStep]
    abel
  rw [hx, norm_sub_sq_real (x - z) (α • gradient f x), inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα₀,
    le_div_iff₀ (by positivity)]
  have hk := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ 2 * α)
  nlinarith

/-- Sublinear rate of gradient descent on a convex `L`-smooth function with step `α ≤ 1/L`:
`f (xₖ) - f z ≤ ‖x₀ - z‖² / (2 α k)` for any minimizer `z`.
Proof: routine (Nesterov Theorem 2.1.14: `gdStep_le` makes the values decrease along the iterates,
telescoping `gdStep_sub_le` gives `∑ᵢ<k (f xᵢ₊₁ - f z) ≤ ‖x₀ - z‖² / (2α)`, and since the values
decrease `k (f xₖ - f z)` is at most that sum). -/
theorem gdStep_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (L : NNReal) (hL : LipschitzWith L (gradient f)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L)
    (z : E) (hz : ∀ x, f z ≤ f x) (x0 : E) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (gdStep f α) k x0) - f z ≤ ‖x0 - z‖ ^ 2 / (2 * α * k) := by
  -- `hz` (that `z` minimizes `f`) is not needed: convexity and the step lemmas already give the
  -- rate
  -- for every `z`; it is kept for the statement of the base theorem.
  have _ := hz
  set x : ℕ → E := fun i => Nat.iterate (gdStep f α) i x0 with hx
  have hstep : ∀ i, x (i + 1) = gdStep f α (x i) := fun i => by
    simp only [hx]; rw [Function.iterate_succ_apply']
  have hanti : Antitone (fun i => f (x i)) := by
    refine antitone_nat_of_succ_le fun i => ?_
    have := gdStep_le f hdiff L hL α hα₀ hα (x i)
    rw [hstep]
    have : 0 ≤ α / 2 * ‖gradient f (x i)‖ ^ 2 := by positivity
    linarith
  have htel : ∀ n, ∑ i ∈ Finset.range n, (f (x (i + 1)) - f z) ≤
      (‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2) / (2 * α) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := gdStep_sub_le f hconv hdiff L hL α hα₀ hα (x n) z
      rw [← hstep] at h
      have : (‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2) / (2 * α) +
          (‖x n - z‖ ^ 2 - ‖x (n + 1) - z‖ ^ 2) / (2 * α) =
          (‖x 0 - z‖ ^ 2 - ‖x (n + 1) - z‖ ^ 2) / (2 * α) := by ring
      linarith
  have hsum : (k : ℝ) * (f (x k) - f z) ≤ ‖x 0 - z‖ ^ 2 / (2 * α) := by
    have h1 : (k : ℝ) * (f (x k) - f z) ≤ ∑ i ∈ Finset.range k, (f (x (i + 1)) - f z) := by
      have : ∑ i ∈ Finset.range k, (f (x k) - f z) ≤
          ∑ i ∈ Finset.range k, (f (x (i + 1)) - f z) :=
        Finset.sum_le_sum fun i hi => by
          have := hanti (Nat.succ_le_of_lt (Finset.mem_range.1 hi))
          linarith
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h2 := htel k
    have h3 : 0 ≤ ‖x k - z‖ ^ 2 / (2 * α) := by positivity
    have h4 : (‖x 0 - z‖ ^ 2 - ‖x k - z‖ ^ 2) / (2 * α) ≤ ‖x 0 - z‖ ^ 2 / (2 * α) := by
      rw [sub_div]; linarith
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α * k)]
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α)).1 hsum
  calc _ = (k : ℝ) * (f (x k) - f z) * (2 * α) := by ring
    _ ≤ _ := h

end SciLeanReborn.Theory.Optim
