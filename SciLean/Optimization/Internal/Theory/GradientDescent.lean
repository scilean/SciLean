/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Gradient descent

The gradient-descent step `x ↦ x - α • g x` with a constant step on a real inner product space `E`
(no completeness), for a gradient oracle `g : E → E`, and its sublinear rate on convex `L`-smooth
functions. Mathlib only: no NumLean, no `Impl`.

The oracle `g` is the gradient of `f` in the weak sense the proofs use: the derivative of `f` along
every line `t ↦ x + t • v` at `t = 0` is `⟪g x, v⟫` (`hg`), and `g` is `L`-Lipschitz
(`‖g x - g y‖ ≤ L ‖x - y‖`, `hL`). Both transport to `WithLp 2 X` without a topology argument.
Mathlib has no descent lemma in this form, so it is proved here (`descent_lemma`) by restricting
`f` to the segment (`hasDerivAt_line_of_oracle`) and the mean value theorem, together with
first-order convexity (`convex_first_order`) and the one-step inequalities `gdStep_le` and
`gdStep_sub_le` that `gdStep_rate` telescopes. For a differentiable `f` on a complete space,
`g = gradient f` satisfies `hg` (`hasDerivAt_line` at `t = 0`); `gdStep` is that step.
-/

@[expose] public section

namespace SciLean.Theory.Optim

section Gradient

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
  have := HasFDerivAt.comp_hasDerivAt t hf hl
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using this

end Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of `f` along the line `t ↦ x + t • v` at any `t` is `⟪g (x + t • v), v⟫`, when
it is `⟪g y, v⟫` at `t = 0` on every line through every `y`.
Proof: routine (`hg` at `x + t • v`, shifted by `HasDerivAt.comp_sub_const`). -/
theorem hasDerivAt_line_of_oracle (f : E → ℝ) (g : E → E)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g (x + t • v)) v) t := by
  have h0 : HasDerivAt (fun s : ℝ => f (x + t • v + s • v)) (inner ℝ (g (x + t • v)) v)
      (t - t) := by
    rw [sub_self]; exact hg (x + t • v) v
  have h := HasDerivAt.comp_sub_const t t h0
  convert h using 1
  funext s
  simp only [sub_smul, add_assoc, add_sub_cancel]

/-- The descent lemma: for `f` with an `L`-Lipschitz gradient oracle `g`,
`f y ≤ f x + ⟪g x, y - x⟫ + L / 2 ‖y - x‖²`. Mathlib has no version in this form.
Proof: routine (`φ t = f (x + t (y - x)) - t ⟪g x, y - x⟫ - L t² / 2 ‖y - x‖²` has `φ' ≤ 0` on
`[0, 1]` by Cauchy–Schwarz and the Lipschitz bound; `antitoneOn_of_hasDerivWithinAt_nonpos`). -/
theorem descent_lemma (f : E → ℝ) (g : E → E)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0) (L : NNReal)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : E) :
    f y ≤ f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  set c := inner ℝ (g x) v
  let φ : ℝ → ℝ := fun t => f (x + t • v) - t * c - L / 2 * (t * t) * ‖v‖ ^ 2
  let φ' : ℝ → ℝ := fun t => inner ℝ (g (x + t • v)) v - c - L * t * ‖v‖ ^ 2
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 := hasDerivAt_line_of_oracle f g hg x v t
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
    have hlip : ‖g (x + t • v) - g x‖ ≤ L * (t * ‖v‖) := by
      have := hL (x + t • v) x
      simpa [norm_smul, abs_of_nonneg ht] using this
    have hcs := real_inner_le_norm (g (x + t • v) - g x) v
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

/-- First-order convexity: a convex `f` with gradient oracle `g` lies above its tangent planes,
`f x + ⟪g x, y - x⟫ ≤ f y`.
Proof: routine (`t ↦ f (x + t (y - x))` is convex; `ConvexOn.le_slope_of_hasDerivAt` at `0`
and `1`). -/
theorem convex_first_order (f : E → ℝ) (g : E → E)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (x y : E) :
    f x + inner ℝ (g x) (y - x) ≤ f y := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • (y - x))) := by
    have h := hconv.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    have he : (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) = fun t : ℝ => f (x + t • (y - x)) := by
      funext t
      simp [AffineMap.lineMap_apply, add_comm]
    rw [← he]
    simpa using h
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (hg x (y - x))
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

/-- One gradient-descent step `x - α • g x` with `0 < α ≤ 1 / L` on a function with an
`L`-Lipschitz gradient oracle `g` decreases `f` by at least `α / 2 ‖g x‖²`.
Proof: routine (`descent_lemma` at `y = x - α g x`, and `L α ≤ 1`). -/
theorem gdStep_le (f : E → ℝ) (g : E → E)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0) (L : NNReal)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L) (x : E) :
    f (x - α • g x) ≤ f x - α / 2 * ‖g x‖ ^ 2 := by
  have h := descent_lemma f g hg L hL x (x - α • g x)
  have hd : x - α • g x - x = -(α • g x) := by abel
  rw [hd, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα₀] at h
  have hLα := mul_le_one_of_le_one_div L α hα₀ hα
  have hk := mul_le_mul_of_nonneg_right hLα
    (by positivity : (0 : ℝ) ≤ α * ‖g x‖ ^ 2)
  nlinarith

/-- One gradient-descent step `x⁺ = x - α • g x` with `0 < α ≤ 1 / L` on a convex function with an
`L`-Lipschitz gradient oracle `g`: `f x⁺ - f z ≤ (‖x - z‖² - ‖x⁺ - z‖²) / (2 α)` for every `z`
(the telescoping step of Nesterov 2.1.14).
Proof: routine (`gdStep_le`, `convex_first_order` at `z`, and
`‖x - z - α g‖² = ‖x - z‖² - 2 α ⟪x - z, g⟫ + α² ‖g‖²`). -/
theorem gdStep_sub_le (f : E → ℝ) (g : E → E)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal) (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (α : ℝ)
    (hα₀ : 0 < α) (hα : α ≤ 1 / L) (x z : E) :
    f (x - α • g x) - f z ≤ (‖x - z‖ ^ 2 - ‖x - α • g x - z‖ ^ 2) / (2 * α) := by
  have h1 := gdStep_le f g hg L hL α hα₀ hα x
  have h2 := convex_first_order f g hg hconv x z
  have hi : inner ℝ (g x) (z - x) = -inner ℝ (x - z) (g x) := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have key : f (x - α • g x) - f z ≤ inner ℝ (x - z) (g x) - α / 2 * ‖g x‖ ^ 2 := by
    linarith
  have hx : x - α • g x - z = (x - z) - α • g x := by abel
  rw [hx, norm_sub_sq_real (x - z) (α • g x), inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα₀,
    le_div_iff₀ (by positivity)]
  have hk := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ 2 * α)
  nlinarith

/-- Sublinear rate of gradient descent `x ↦ x - α • g x` on a convex function with an
`L`-Lipschitz gradient oracle `g` and step `α ≤ 1/L`: `f (xₖ) - f z ≤ ‖x₀ - z‖² / (2 α k)` for any
minimizer `z`.
Proof: routine (Nesterov Theorem 2.1.14: `gdStep_le` makes the values decrease along the iterates,
telescoping `gdStep_sub_le` gives `∑ᵢ<k (f xᵢ₊₁ - f z) ≤ ‖x₀ - z‖² / (2α)`, and since the values
decrease `k (f xₖ - f z)` is at most that sum). -/
theorem gdStep_rate (f : E → ℝ) (g : E → E)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal) (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (α : ℝ)
    (hα₀ : 0 < α) (hα : α ≤ 1 / L) (z : E) (hz : ∀ x, f z ≤ f x) (x0 : E) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ ‖x0 - z‖ ^ 2 / (2 * α * k) := by
  -- `hz` (that `z` minimizes `f`) is not needed: convexity and the step lemmas already give the
  -- rate for every `z`; it is kept for the statement of the base theorem.
  have _ := hz
  set x : ℕ → E := fun i => Nat.iterate (fun x => x - α • g x) i x0 with hx
  have hstep : ∀ i, x (i + 1) = x i - α • g (x i) := fun i => by
    simp only [hx]; rw [Function.iterate_succ_apply']
  have hanti : Antitone (fun i => f (x i)) := by
    refine antitone_nat_of_succ_le fun i => ?_
    have := gdStep_le f g hg L hL α hα₀ hα (x i)
    rw [hstep]
    have : 0 ≤ α / 2 * ‖g (x i)‖ ^ 2 := by positivity
    linarith
  have htel : ∀ n, ∑ i ∈ Finset.range n, (f (x (i + 1)) - f z) ≤
      (‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2) / (2 * α) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := gdStep_sub_le f g hg hconv L hL α hα₀ hα (x n) z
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

end SciLean.Theory.Optim
