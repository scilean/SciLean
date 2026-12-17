/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Theory.Spline
public import SciLean.Interpolation.Internal.Theory.Mesh
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import SciLean.ODE.Internal.Theory.Hermite

/-!
# Interpolation: the clamped cubic spline error

`cubicSpline_clamped_error_le` is the classical bound of Hall and Meyer (1976) for the complete
(clamped) cubic spline: for `f` that is `C⁴` on the span with `‖f⁗‖ ≤ M` and the exact end slopes,
the moment-form spline through the data `f ∘ x` whose moments solve the clamped moment equations
has `‖f t − s(t)‖ ≤ (5/384) h⁴ M`, `h` the largest node spacing. It is stated for the moments `Ms`
of a `ClampedMomentEq` (so that the base theorem is the composition of the moment system of the
implementation with this statement). Mathlib only: no NumLean, no `Impl`.

The proof, for scalar `f` (a norming functional reduces values in `E` to scalars):
* the node slopes `σⱼ` of the spline satisfy `λ σⱼ₋₁ + 2 σⱼ + μ σⱼ₊₁ = 3 (λ Δⱼ₋₁ + μ Δⱼ)`, and the
  clamped ends give `σ₀ = f'(x₀)`, `σₙ₋₁ = f'(xₙ₋₁)`;
* so the slope errors `eⱼ = σⱼ − f'(xⱼ)` solve a diagonally dominant system whose right side is the
  residual `ρⱼ` of `f`, and `max |e| ≤ max |ρ|` (`abs_slope_residual_le`: `|ρⱼ| ≤ h³ M / 24`, from
  the comparison bound `abs_mul_deriv_sub_three_mul_le` on each side of `xⱼ`);
* on a piece, `f − s = (f − H) + (H − s)` with `H` the cubic Hermite interpolant of `f`: the first
  term is at most `M/24 (t − a)² (b − t)²` (`Theory.ODE.exists_hermite_error_eq`), the second at
  most `h max |e| u (1 − u)` (`abs_hermite_zero_le`), and the two add up to `(1/384 + 1/96) h⁴ M`.
-/

@[expose] public section

namespace SciLean.Theory.Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Proof

open Set SciLean.Theory.ODE

/-- A function vanishing at `0` with a nonnegative derivative on `(0, c)` is nonnegative. -/
private theorem nonneg_of_hasDerivWithinAt {c : ℝ} {F F' : ℝ → ℝ}
    (hF : ∀ s ∈ Icc 0 c, HasDerivWithinAt F (F' s) (Icc 0 c) s)
    (hF' : ∀ s ∈ Ioo 0 c, 0 ≤ F' s) (h0 : F 0 = 0) : ∀ s ∈ Icc 0 c, 0 ≤ F s := by
  intro s hs
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
    (fun z hz => (hF z hz).continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz ⊢
      exact (hF z (Ioo_subset_Icc_self hz)).mono Ioo_subset_Icc_self)
    (fun z hz => by rw [interior_Icc] at hz; exact hF' z hz)
  have := hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  rwa [h0] at this

/-- The comparison bound behind the slope residual of a spline: if `w` vanishes to third order at
`0` and `|w⁗| ≤ M` on `(0, c)`, then `|c w'(c) − 3 w(c)| ≤ M c⁴ / 24`. The derivatives are given as
`w₀ … w₄`, within `[0, c]`. -/
private theorem abs_mul_deriv_sub_three_mul_le {c M : ℝ} (hc : 0 < c) {w0 w1 w2 w3 w4 : ℝ → ℝ}
    (h0 : ∀ s ∈ Icc 0 c, HasDerivWithinAt w0 (w1 s) (Icc 0 c) s)
    (h1 : ∀ s ∈ Icc 0 c, HasDerivWithinAt w1 (w2 s) (Icc 0 c) s)
    (h2 : ∀ s ∈ Icc 0 c, HasDerivWithinAt w2 (w3 s) (Icc 0 c) s)
    (h3 : ∀ s ∈ Icc 0 c, HasDerivWithinAt w3 (w4 s) (Icc 0 c) s)
    (z0 : w0 0 = 0) (z1 : w1 0 = 0) (z2 : w2 0 = 0) (z3 : w3 0 = 0)
    (hb : ∀ s ∈ Ioo 0 c, |w4 s| ≤ M) :
    |c * w1 c - 3 * w0 c| ≤ M * c ^ 4 / 24 := by
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * (c * w1 c - 3 * w0 c) ≤ M * c ^ 4 / 24 := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    -- `Z₂ = M s²/2 − σ (s w₃ − w₂)`, `Z₁`, `Z₀`, each the derivative of the next
    have hZ2 : ∀ s ∈ Icc 0 c, 0 ≤ M * s ^ 2 / 2 - σ * (s * w3 s - w2 s) := by
      refine nonneg_of_hasDerivWithinAt (F' := fun s => M * s - σ * (s * w4 s))
        (fun s hs => ?_) (fun s hs => ?_) (by simp [z2, z3])
      · have := (((hasDerivWithinAt_id s _).pow 2).const_mul M |>.div_const 2).sub
          ((((hasDerivWithinAt_id s _).mul (h3 s hs)).sub (h2 s hs)).const_mul σ)
        convert this using 1
        · funext z; simp
        · simp; ring
      · have h := hb s hs
        have hs0 := hs.1
        have : σ * w4 s ≤ M := by
          rcases hσ with rfl | rfl
          · linarith [le_abs_self (w4 s)]
          · linarith [neg_abs_le (w4 s)]
        nlinarith
    have hZ1 : ∀ s ∈ Icc 0 c, 0 ≤ M * s ^ 3 / 6 - σ * (s * w2 s - 2 * w1 s) := by
      refine nonneg_of_hasDerivWithinAt (F' := fun s => M * s ^ 2 / 2 - σ * (s * w3 s - w2 s))
        (fun s hs => ?_) (fun s hs => hZ2 s (Ioo_subset_Icc_self hs)) (by simp [z1, z2])
      have := (((hasDerivWithinAt_id s _).pow 3).const_mul M |>.div_const 6).sub
        ((((hasDerivWithinAt_id s _).mul (h2 s hs)).sub ((h1 s hs).const_mul 2)).const_mul σ)
      convert this using 1
      · funext z; simp
      · simp; ring
    have hZ0 : ∀ s ∈ Icc 0 c, 0 ≤ M * s ^ 4 / 24 - σ * (s * w1 s - 3 * w0 s) := by
      refine nonneg_of_hasDerivWithinAt (F' := fun s => M * s ^ 3 / 6 - σ * (s * w2 s - 2 * w1 s))
        (fun s hs => ?_) (fun s hs => hZ1 s (Ioo_subset_Icc_self hs)) (by simp [z0, z1])
      have := (((hasDerivWithinAt_id s _).pow 4).const_mul M |>.div_const 24).sub
        ((((hasDerivWithinAt_id s _).mul (h1 s hs)).sub ((h0 s hs).const_mul 3)).const_mul σ)
      convert this using 1
      · funext z; simp
      · simp; ring
    have := hZ0 c ⟨hc.le, le_rfl⟩
    linarith
  rw [abs_le]
  constructor
  · have := key (-1) (Or.inr rfl); linarith
  · have := key 1 (Or.inl rfl); linarith

/-- A moment-form cubic is the cubic Hermite interpolant of its end values and end slopes. -/
private theorem momentCubic_eq_hermite {a b : ℝ} (hab : a < b) (ya yb Ma Mb t : ℝ) :
    momentCubic a b ya yb Ma Mb t =
      hermite a b ya yb ((yb - ya) / (b - a) - (b - a) / 6 * (2 * Ma + Mb))
        ((yb - ya) / (b - a) + (b - a) / 6 * (Ma + 2 * Mb)) t := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [momentCubic, hermite, hermite00, hermite01, hermite10, hermite11, smul_eq_mul]
  field_simp
  ring

/-- The Hermite interpolant with zero values and slopes at most `E` is at most
`(b − a) E s (1 − s)`, `s = (t − a)/(b − a)`. -/
private theorem abs_hermite_zero_le {a b : ℝ} (hab : a < b) {d1 d2 E : ℝ} (h1 : |d1| ≤ E) (h2 : |d2| ≤ E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |hermite a b 0 0 d1 d2 t| ≤
      (b - a) * E * ((t - a) / (b - a) * (1 - (t - a) / (b - a))) := by
  set u := (t - a) / (b - a) with hu
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu0 : 0 ≤ u := div_nonneg (by linarith [ht.1]) hba.le
  have hu1 : u ≤ 1 := (div_le_one hba).2 (by linarith [ht.2])
  have hE : 0 ≤ E := (abs_nonneg _).trans h1
  simp only [hermite, smul_eq_mul, mul_zero, zero_add]
  rw [← hu]
  have e1 : 0 ≤ hermite10 u := by simp only [hermite10]; positivity
  have e2 : hermite11 u ≤ 0 := by
    simp only [hermite11]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  calc |(b - a) * hermite10 u * d1 + (b - a) * hermite11 u * d2|
      ≤ (b - a) * hermite10 u * |d1| + (b - a) * (-hermite11 u) * |d2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hba, abs_of_nonneg e1,
          abs_of_nonpos e2]
    _ ≤ (b - a) * hermite10 u * E + (b - a) * (-hermite11 u) * E :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hba.le e1))
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg hba.le (by linarith)))
    _ = (b - a) * E * (u * (1 - u)) := by simp only [hermite10, hermite11]; ring

/-- The residual of the slope equation of a cubic spline at a node `x₀` between `x₋` and `x₊`
(spacings `a`, `b`), for `f ∈ C⁴` with `|f⁗| ≤ M`: at most `M (b a³ + a b³) / (24 (a + b))`.
Each side is the comparison bound for `f` minus its cubic Taylor polynomial at `x₀`. -/
private theorem abs_slope_residual_le {f : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hf : ContDiffOn ℝ 4 f (Icc l r)) {M : ℝ} (hM : ∀ t ∈ Ioo l r, |iteratedDeriv 4 f t| ≤ M)
    {xm x0 xp : ℝ} (hm : l ≤ xm) (h1 : xm < x0) (h2 : x0 < xp) (hp : xp ≤ r) :
    |3 * ((xp - x0) / (xp - xm) * ((f x0 - f xm) / (x0 - xm)) +
        (x0 - xm) / (xp - xm) * ((f xp - f x0) / (xp - x0))) -
      ((xp - x0) / (xp - xm) * derivWithin f (Icc l r) xm + 2 * derivWithin f (Icc l r) x0 +
        (x0 - xm) / (xp - xm) * derivWithin f (Icc l r) xp)| ≤
      M * ((xp - x0) * (x0 - xm) ^ 3 + (x0 - xm) * (xp - x0) ^ 3) / (24 * (xp - xm)) := by
  set S := Icc l r with hS
  set F : ℕ → ℝ → ℝ := fun k => iteratedDerivWithin k f S with hF
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hlr
  have hder : ∀ k, k ≤ 3 → ∀ z ∈ S, HasDerivWithinAt (F k) (F (k + 1) z) S z := by
    intro k hk z hz
    have hd := (hf.differentiableOn_iteratedDerivWithin (m := k) (by norm_cast; omega) hU) z hz
    have := hd.hasDerivWithinAt
    simp only [hF, iteratedDerivWithin_succ]
    exact this
  have hF0 : F 0 = f := iteratedDerivWithin_zero
  have hF1 : ∀ z, F 1 z = derivWithin f S z := fun z => by simp [hF, iteratedDerivWithin_one]
  have hF4 : ∀ z ∈ Ioo l r, |F 4 z| ≤ M := fun z hz => by
    simp only [hF]
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hf.contDiffAt (Icc_mem_nhds hz.1 hz.2))
      (Ioo_subset_Icc_self hz)]
    exact hM z hz
  have hx0 : x0 ∈ S := ⟨by linarith, by linarith⟩
  set c1 := F 1 x0
  set c2 := F 2 x0
  set c3 := F 3 x0
  set a := x0 - xm with ha
  set b := xp - x0 with hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- the right side: `w (s) = f (x₀ + s) − T (s)` on `[0, b]`
  have hR : |b * (F 1 xp - (c1 + c2 * b + c3 * b ^ 2 / 2)) -
      3 * (f xp - (f x0 + c1 * b + c2 * b ^ 2 / 2 + c3 * b ^ 3 / 6))| ≤ M * b ^ 4 / 24 := by
    have hmap : ∀ s ∈ Icc 0 b, x0 + s ∈ S := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : ∀ k, k ≤ 3 → ∀ s ∈ Icc 0 b,
        HasDerivWithinAt (fun s => F k (x0 + s)) (F (k + 1) (x0 + s)) (Icc 0 b) s := by
      intro k hk s hs
      have := (hder k hk (x0 + s) (hmap s hs)).comp s
        ((hasDerivWithinAt_id s (Icc 0 b)).const_add x0) (fun z hz => hmap z hz)
      simp only [mul_one] at this
      exact this
    have := abs_mul_deriv_sub_three_mul_le hb0
      (w0 := fun s => F 0 (x0 + s) - (f x0 + c1 * s + c2 * s ^ 2 / 2 + c3 * s ^ 3 / 6))
      (w1 := fun s => F 1 (x0 + s) - (c1 + c2 * s + c3 * s ^ 2 / 2))
      (w2 := fun s => F 2 (x0 + s) - (c2 + c3 * s))
      (w3 := fun s => F 3 (x0 + s) - c3) (w4 := fun s => F 4 (x0 + s))
      (fun s hs => by
        have := (hd 0 (by norm_num) s hs).sub ((((((hasDerivWithinAt_id s _).const_mul c1).const_add
          (f x0)).add (((hasDerivWithinAt_id s _).pow 2).const_mul c2 |>.div_const 2)).add
          (((hasDerivWithinAt_id s _).pow 3).const_mul c3 |>.div_const 6)))
        convert this using 1
        · funext z; simp
        · simp; ring)
      (fun s hs => by
        have := (hd 1 (by norm_num) s hs).sub (((((hasDerivWithinAt_id s _).const_mul c2).const_add
          c1)).add (((hasDerivWithinAt_id s _).pow 2).const_mul c3 |>.div_const 2))
        convert this using 1
        · funext z; simp
        · simp; ring)
      (fun s hs => by
        have := (hd 2 (by norm_num) s hs).sub (((hasDerivWithinAt_id s _).const_mul c3).const_add c2)
        convert this using 1
        · funext z; simp
        · simp)
      (fun s hs => by
        have := (hd 3 le_rfl s hs).sub_const c3
        simpa using this)
      (by simp [hF0]) (by simp [c1]) (by simp [c2]) (by simp [c3])
      (fun s hs => hF4 (x0 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    simp only [hF0] at this
    rw [show x0 + b = xp by rw [hb]; ring] at this
    exact this
  -- the left side: `w (s) = f (x₀ − s) − T (−s)` on `[0, a]`
  have hL : |a * (-(F 1 xm - (c1 - c2 * a + c3 * a ^ 2 / 2))) -
      3 * (f xm - (f x0 - c1 * a + c2 * a ^ 2 / 2 - c3 * a ^ 3 / 6))| ≤ M * a ^ 4 / 24 := by
    have hmap : ∀ s ∈ Icc 0 a, x0 - s ∈ S := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd : ∀ k, k ≤ 3 → ∀ s ∈ Icc 0 a,
        HasDerivWithinAt (fun s => F k (x0 - s)) (-F (k + 1) (x0 - s)) (Icc 0 a) s := by
      intro k hk s hs
      have := (hder k hk (x0 - s) (hmap s hs)).comp s
        ((hasDerivWithinAt_id s (Icc 0 a)).const_sub x0) (fun z hz => hmap z hz)
      simp only [mul_neg, mul_one] at this
      exact this
    have := abs_mul_deriv_sub_three_mul_le ha0
      (w0 := fun s => F 0 (x0 - s) - (f x0 - c1 * s + c2 * s ^ 2 / 2 - c3 * s ^ 3 / 6))
      (w1 := fun s => -(F 1 (x0 - s) - (c1 - c2 * s + c3 * s ^ 2 / 2)))
      (w2 := fun s => F 2 (x0 - s) - (c2 - c3 * s))
      (w3 := fun s => -(F 3 (x0 - s) - c3)) (w4 := fun s => F 4 (x0 - s))
      (fun s hs => by
        have := (hd 0 (by norm_num) s hs).sub ((((((hasDerivWithinAt_id s _).const_mul c1).const_sub
          (f x0)).add (((hasDerivWithinAt_id s _).pow 2).const_mul c2 |>.div_const 2)).sub
          (((hasDerivWithinAt_id s _).pow 3).const_mul c3 |>.div_const 6)))
        convert this using 1
        · funext z; simp
        · simp; ring)
      (fun s hs => by
        have := ((hd 1 (by norm_num) s hs).sub (((((hasDerivWithinAt_id s _).const_mul c2).const_sub
          c1)).add (((hasDerivWithinAt_id s _).pow 2).const_mul c3 |>.div_const 2))).neg
        convert this using 1
        · funext z; simp
        · simp; ring)
      (fun s hs => by
        have := (hd 2 (by norm_num) s hs).sub (((hasDerivWithinAt_id s _).const_mul c3).const_sub c2)
        convert this using 1
        · funext z; simp
        · simp; ring)
      (fun s hs => by
        have := ((hd 3 le_rfl s hs).sub_const c3).neg
        convert this using 1
        simp)
      (by simp [hF0]) (by simp [c1]) (by simp [c2]) (by simp [c3])
      (fun s hs => hF4 (x0 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    simp only [hF0] at this
    rw [show x0 - a = xm by rw [ha]; ring] at this
    exact this
  -- the residual is a combination of the two sides
  simp only [hF1] at hR hL
  have hab : xp - xm = a + b := by rw [ha, hb]; ring
  have hc1 : c1 = derivWithin f S x0 := hF1 x0
  rw [hab, ← hc1]
  have hid : 3 * (b / (a + b) * ((f x0 - f xm) / a) + a / (a + b) * ((f xp - f x0) / b)) -
      (b / (a + b) * derivWithin f S xm + 2 * c1 + a / (a + b) * derivWithin f S xp) =
      b / (a + b) / a * (a * -(derivWithin f S xm - (c1 - c2 * a + c3 * a ^ 2 / 2)) -
          3 * (f xm - (f x0 - c1 * a + c2 * a ^ 2 / 2 - c3 * a ^ 3 / 6))) -
        a / (a + b) / b * (b * (derivWithin f S xp - (c1 + c2 * b + c3 * b ^ 2 / 2)) -
          3 * (f xp - (f x0 + c1 * b + c2 * b ^ 2 / 2 + c3 * b ^ 3 / 6))) := by
    field_simp
    ring
  rw [hid]
  have hlam : 0 ≤ b / (a + b) / a := by positivity
  have hmu : 0 ≤ a / (a + b) / b := by positivity
  calc _ ≤ b / (a + b) / a * (M * a ^ 4 / 24) + a / (a + b) / b * (M * b ^ 4 / 24) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left hL hlam
        · rw [abs_mul, abs_of_nonneg hmu]; exact mul_le_mul_of_nonneg_left hR hmu
    _ = M * (b * a ^ 3 + a * b ^ 3) / (24 * (a + b)) := by field_simp

/-- `M (b a³ + a b³) / (24 (a + b)) ≤ M H³ / 24` for spacings `a, b ≤ H`. -/
private theorem residual_le_meshSize {a b H M : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (haH : a ≤ H) (hbH : b ≤ H)
    (hM0 : 0 ≤ M) : M * (b * a ^ 3 + a * b ^ 3) / (24 * (a + b)) ≤ M * H ^ 3 / 24 := by
  rw [div_le_iff₀ (by positivity)]
  have h3a : a ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ ha0.le haH 3
  have h3b : b ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ hb0.le hbH 3
  have : b * a ^ 3 + a * b ^ 3 ≤ (a + b) * H ^ 3 := by nlinarith
  nlinarith

private theorem spline_error_scalar {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (span x (by omega))) {M : ℝ}
    (hM : ∀ t ∈ Set.Ioo (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩), |iteratedDeriv 4 f t| ≤ M)
    {Ms : Fin n → ℝ}
    (hMs : ClampedMomentEq hn x (f ∘ x) (derivWithin f (span x (by omega)) (x ⟨0, by omega⟩))
      (derivWithin f (span x (by omega)) (x ⟨n - 1, by omega⟩)) Ms)
    {t : ℝ} (ht : t ∈ span x (by omega)) :
    |f t - splineEval x (f ∘ x) Ms t| ≤ 5 / 384 * meshSize x ^ 4 * M := by
  set S := span x (by omega) with hS
  set X : ℕ → ℝ := fun k => if h : k < n then x ⟨k, h⟩ else 0 with hXdef
  have hXk : ∀ k (h : k < n), x ⟨k, h⟩ = X k := fun k h => by simp [hXdef, h]
  set Mv : ℕ → ℝ := fun k => if h : k < n then Ms ⟨k, h⟩ else 0 with hMvdef
  have hMk : ∀ k (h : k < n), Ms ⟨k, h⟩ = Mv k := fun k h => by simp [hMvdef, h]
  set H := meshSize x with hH
  have hXlt : ∀ k, k + 1 < n → X k < X (k + 1) := fun k hk => by
    rw [← hXk k (by omega), ← hXk (k + 1) hk]; exact hx (Fin.mk_lt_mk.2 (by omega))
  have hXmono : ∀ i j, i ≤ j → j < n → X i ≤ X j := fun i j hij hj => by
    rw [← hXk i (by omega), ← hXk j hj]; exact hx.monotone (Fin.mk_le_mk.2 hij)
  have hXH : ∀ k, k + 1 < n → X (k + 1) - X k ≤ H := fun k hk => by
    rw [← hXk k (by omega), ← hXk (k + 1) hk]; exact sub_le_meshSize x rfl
  have hSI : S = Icc (X 0) (X (n - 1)) := by
    rw [hS, span, hXk 0 (by omega), hXk (n - 1) (by omega)]
  have hXS : ∀ k < n, X k ∈ S := fun k hk => by
    rw [hSI]; exact ⟨hXmono 0 k (by omega) hk, hXmono k (n - 1) (by omega) (by omega)⟩
  set Y : ℕ → ℝ := fun k => f (X k) with hYdef
  set D : ℕ → ℝ := fun k => derivWithin f S (X k) with hDdef
  -- the slopes of the spline at the nodes, from the piece on the right and on the left
  set σL : ℕ → ℝ := fun k => (Y (k + 1) - Y k) / (X (k + 1) - X k) -
    (X (k + 1) - X k) / 6 * (2 * Mv k + Mv (k + 1)) with hσL
  set σR : ℕ → ℝ := fun k => (Y k - Y (k - 1)) / (X k - X (k - 1)) +
    (X k - X (k - 1)) / 6 * (Mv (k - 1) + 2 * Mv k) with hσR
  have hmom : ∀ j, 1 ≤ j → j + 1 < n → σL j = σR j := by
    intro j h1 h2
    have e := hMs.1 j h1 h2
    simp only [smul_eq_mul, Function.comp_apply, hXk, hMk] at e
    simp only [hσL, hσR, hYdef]
    linear_combination (-1 / 6 : ℝ) * e
  -- the clamped ends
  have hL0 : σL 0 = D 0 := by
    have e := hMs.2.1
    simp only [smul_eq_mul, Function.comp_apply, hXk, hMk] at e
    simp only [hσL, hYdef, hDdef, zero_add]
    linear_combination (-1 / 6 : ℝ) * e
  have hRn : σR (n - 1) = D (n - 1) := by
    have e := hMs.2.2
    simp only [smul_eq_mul, Function.comp_apply, hXk, hMk] at e
    simp only [hσR, hYdef, hDdef, show n - 1 - 1 = n - 2 by omega]
    linear_combination (1 / 6 : ℝ) * e
  -- the slope errors
  set ε : ℕ → ℝ := fun k => if k + 1 < n then σL k - D k else σR k - D k with hεdef
  have hεR : ∀ k, 1 ≤ k → k < n → ε k = σR k - D k := by
    intro k h1 hk
    by_cases h : k + 1 < n
    · simp only [hεdef, h, ↓reduceIte]; rw [hmom k h1 h]
    · simp only [hεdef, h, ↓reduceIte]
  have hε0 : ε 0 = 0 := by simp only [hεdef, show 0 + 1 < n by omega, ↓reduceIte, hL0, sub_self]
  have hεn : ε (n - 1) = 0 := by
    simp only [hεdef, show ¬(n - 1 + 1 < n) by omega, ↓reduceIte, hRn, sub_self]
  -- the residual of the slope equations at an interior node
  set ρ : ℕ → ℝ := fun j =>
    3 * ((X (j + 1) - X j) / (X (j + 1) - X (j - 1)) * ((Y j - Y (j - 1)) / (X j - X (j - 1))) +
      (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) * ((Y (j + 1) - Y j) / (X (j + 1) - X j))) -
    ((X (j + 1) - X j) / (X (j + 1) - X (j - 1)) * D (j - 1) + 2 * D j +
      (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) * D (j + 1)) with hρdef
  have heq : ∀ j, 1 ≤ j → j + 1 < n →
      (X (j + 1) - X j) / (X (j + 1) - X (j - 1)) * ε (j - 1) + 2 * ε j +
        (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) * ε (j + 1) = ρ j := by
    intro j h1 h2
    have ha := hXlt (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at ha
    have hb := hXlt j h2
    have hε1 : ε (j - 1) = σL (j - 1) - D (j - 1) := by
      simp only [hεdef, show j - 1 + 1 < n by omega, ↓reduceIte]
    have hε2 : ε j = σL j - D j := by simp only [hεdef, h2, ↓reduceIte]
    have hε3 := hεR (j + 1) (by omega) h2
    have hmj := hmom j h1 h2
    have e1 : σL (j - 1) = (Y j - Y (j - 1)) / (X j - X (j - 1)) -
        (X j - X (j - 1)) / 6 * (2 * Mv (j - 1) + Mv j) := by
      simp only [hσL, Nat.sub_add_cancel h1]
    have e3 : σR (j + 1) = (Y (j + 1) - Y j) / (X (j + 1) - X j) +
        (X (j + 1) - X j) / 6 * (Mv j + 2 * Mv (j + 1)) := by
      simp only [hσR, Nat.add_sub_cancel]
    have eL : σL j = (Y (j + 1) - Y j) / (X (j + 1) - X j) -
        (X (j + 1) - X j) / 6 * (2 * Mv j + Mv (j + 1)) := rfl
    have eR : σR j = (Y j - Y (j - 1)) / (X j - X (j - 1)) +
        (X j - X (j - 1)) / 6 * (Mv (j - 1) + 2 * Mv j) := rfl
    have hab : X (j + 1) - X (j - 1) ≠ 0 := by linarith
    have hlm : (X (j + 1) - X j) / (X (j + 1) - X (j - 1)) +
        (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) = 1 := by field_simp; ring
    have key : (X (j + 1) - X j) / (X (j + 1) - X (j - 1)) * (σL (j - 1) + 2 * σR j) +
        (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) * (2 * σL j + σR (j + 1)) =
        3 * ((X (j + 1) - X j) / (X (j + 1) - X (j - 1)) * ((Y j - Y (j - 1)) / (X j - X (j - 1))) +
          (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) *
            ((Y (j + 1) - Y j) / (X (j + 1) - X j))) := by
      rw [e1, e3, eL, eR]
      have : X j - X (j - 1) ≠ 0 := by linarith
      have : X (j + 1) - X j ≠ 0 := by linarith
      field_simp
      ring
    rw [hε1, hε2, hε3]
    simp only [hρdef]
    linear_combination key +
      2 * ((X (j + 1) - X j) / (X (j + 1) - X (j - 1))) * hmj - 2 * σL j * hlm
  -- `M ≥ 0` and `H > 0`
  have hX0n : X 0 < X (n - 1) := lt_of_lt_of_le (hXlt 0 (by omega)) (hXmono 1 (n - 1) (by omega) (by omega))
  have hM0 : 0 ≤ M := by
    have h := hM ((X 0 + X (n - 1)) / 2) (by rw [hXk 0, hXk (n - 1)]; constructor <;> linarith)
    exact (abs_nonneg _).trans h
  have hH0 : 0 < H := lt_of_lt_of_le (sub_pos.2 (hXlt 0 (by omega))) (hXH 0 (by omega))
  set R := M * H ^ 3 / 24 with hRdef
  have hR0 : 0 ≤ R := by positivity
  -- the residual bound
  have hρ : ∀ j, 1 ≤ j → j + 1 < n → |ρ j| ≤ R := by
    intro j h1 h2
    have ha := hXlt (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at ha
    have hb := hXlt j h2
    have hfI : ContDiffOn ℝ 4 f (Icc (X 0) (X (n - 1))) := by rw [← hSI]; exact hf
    have hMI : ∀ t ∈ Ioo (X 0) (X (n - 1)), |iteratedDeriv 4 f t| ≤ M := by
      rw [← hXk 0 (by omega), ← hXk (n - 1) (by omega)]; exact hM
    have hres := abs_slope_residual_le hX0n hfI hMI (hXmono 0 (j - 1) (by omega) (by omega)) ha hb
      (hXmono (j + 1) (n - 1) (by omega) (by omega))
    have hρj : ρ j = 3 * ((X (j + 1) - X j) / (X (j + 1) - X (j - 1)) *
          ((f (X j) - f (X (j - 1))) / (X j - X (j - 1))) +
        (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) * ((f (X (j + 1)) - f (X j)) / (X (j + 1) - X j))) -
      ((X (j + 1) - X j) / (X (j + 1) - X (j - 1)) * derivWithin f (Icc (X 0) (X (n - 1))) (X (j - 1)) +
        2 * derivWithin f (Icc (X 0) (X (n - 1))) (X j) +
        (X j - X (j - 1)) / (X (j + 1) - X (j - 1)) *
          derivWithin f (Icc (X 0) (X (n - 1))) (X (j + 1))) := by
      simp only [hρdef, hYdef, hDdef, hSI]
    rw [hρj]
    refine hres.trans ?_
    have haH : X j - X (j - 1) ≤ H := by
      have := hXH (j - 1) (by omega); rwa [Nat.sub_add_cancel h1] at this
    have hbH : X (j + 1) - X j ≤ H := hXH j h2
    have ha0 : 0 < X j - X (j - 1) := by linarith
    have hb0 : 0 < X (j + 1) - X j := by linarith
    have hsum : X (j + 1) - X (j - 1) = (X j - X (j - 1)) + (X (j + 1) - X j) := by ring
    rw [hsum, hRdef]
    exact residual_le_meshSize ha0 hb0 haH hbH hM0
  -- the discrete maximum principle
  have hεR' : ∀ k, k < n → |ε k| ≤ R := by
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n => |ε k|)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hmax : ∀ k, k < n → |ε k| ≤ |ε m| := fun k hk => hm ⟨k, hk⟩ (Finset.mem_univ _)
    suffices h : |ε m| ≤ R from fun k hk => (hmax k hk).trans h
    rcases Nat.eq_zero_or_pos m.val with h0 | h0
    · rw [h0, hε0, abs_zero]; exact hR0
    by_cases hlast : m.val + 1 < n
    swap
    · rw [show m.val = n - 1 by omega, hεn, abs_zero]; exact hR0
    have hj := heq m.val h0 hlast
    have ha := hXlt (m.val - 1) (by omega)
    rw [Nat.sub_add_cancel h0] at ha
    have hb := hXlt m.val hlast
    set lam := (X (m.val + 1) - X m.val) / (X (m.val + 1) - X (m.val - 1))
    set mu := (X m.val - X (m.val - 1)) / (X (m.val + 1) - X (m.val - 1))
    have hlam : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hmu : 0 ≤ mu := div_nonneg (by linarith) (by linarith)
    have hlm : lam + mu = 1 := by
      have : X (m.val + 1) - X (m.val - 1) ≠ 0 := by linarith
      simp only [lam, mu]; field_simp; ring
    have h1 := hmax (m.val - 1) (by omega)
    have h2 := hmax (m.val + 1) hlast
    have h3 := hρ m.val h0 hlast
    have : 2 * |ε m| ≤ R + lam * |ε m| + mu * |ε m| := by
      have e : 2 * ε m = ρ m - lam * ε (m.val - 1) - mu * ε (m.val + 1) := by linarith
      calc 2 * |ε m| = |2 * ε m| := by rw [abs_mul, abs_two]
        _ = |ρ m - lam * ε (m.val - 1) - mu * ε (m.val + 1)| := by rw [e]
        _ ≤ |ρ m| + lam * |ε (m.val - 1)| + mu * |ε (m.val + 1)| := by
            refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
            · rw [abs_mul, abs_of_nonneg hlam]
            · rw [abs_mul, abs_of_nonneg hmu]
        _ ≤ R + lam * |ε m| + mu * |ε m| := by gcongr
    have : lam * |ε m| + mu * |ε m| = |ε m| := by rw [← add_mul, hlm, one_mul]
    linarith
  -- the piece of `t`
  obtain ⟨i, hi, hti⟩ := exists_piece_of_mem_span hn ht
  rw [splineEval_eq_piece hx hi hti, splinePiece]
  simp only [Function.comp_apply, hXk, hMk] at hti ⊢
  have hab := hXlt i hi
  rw [momentCubic_eq_hermite hab]
  have hpS : Icc (X i) (X (i + 1)) ⊆ S := by
    rw [hSI]; exact Icc_subset_Icc (hXmono 0 i (by omega) (by omega))
      (hXmono (i + 1) (n - 1) (by omega) (by omega))
  have hdiff : ∀ k < n, HasDerivWithinAt f (D k) (Icc (X i) (X (i + 1))) (X k) := fun k hk =>
    ((hf.differentiableOn (by norm_num) (X k) (hXS k hk)).hasDerivWithinAt).mono hpS
  obtain ⟨ξ, hξ, hξe⟩ := SciLean.Theory.ODE.exists_hermite_error_eq hab (hf.mono hpS)
    (hdiff i (by omega)) (hdiff (i + 1) hi) hti
  have hsplit : f t - hermite (X i) (X (i + 1)) (f (X i)) (f (X (i + 1)))
      ((f (X (i + 1)) - f (X i)) / (X (i + 1) - X i) - (X (i + 1) - X i) / 6 * (2 * Mv i + Mv (i + 1)))
      ((f (X (i + 1)) - f (X i)) / (X (i + 1) - X i) + (X (i + 1) - X i) / 6 * (Mv i + 2 * Mv (i + 1))) t =
      (f t - hermite (X i) (X (i + 1)) (f (X i)) (f (X (i + 1))) (D i) (D (i + 1)) t) +
        hermite (X i) (X (i + 1)) 0 0 (D i - σL i) (D (i + 1) - σR (i + 1)) t := by
    have := hermite_sub_hermite (X i) (X (i + 1)) (f (X i)) (f (X (i + 1))) (D i) (D (i + 1))
      (f (X i)) (f (X (i + 1))) (σL i) (σR (i + 1)) t
    simp only [sub_self] at this
    rw [← this]
    simp only [hσL, hσR, hYdef, Nat.add_sub_cancel]
    ring
  rw [hsplit, hξe]
  have hξM : |iteratedDeriv 4 f ξ| ≤ M := by
    refine hM ξ ?_
    rw [hXk 0, hXk (n - 1)]
    exact ⟨lt_of_le_of_lt (hXmono 0 i (by omega) (by omega)) hξ.1,
      lt_of_lt_of_le hξ.2 (hXmono (i + 1) (n - 1) (by omega) (by omega))⟩
  have he1 : |D i - σL i| ≤ R := by
    rw [abs_sub_comm]
    have := hεR' i (by omega)
    simpa only [hεdef, hi, ↓reduceIte] using this
  have he2 : |D (i + 1) - σR (i + 1)| ≤ R := by
    rw [abs_sub_comm, ← hεR (i + 1) (by omega) hi]
    exact hεR' (i + 1) hi
  have hherm := abs_hermite_zero_le hab he1 he2 hti
  set h := X (i + 1) - X i with hh
  have hhH : h ≤ H := hXH i hi
  have hh0 : 0 < h := by linarith
  set u := (t - X i) / h with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hti.1]) hh0.le
  have hu1 : u ≤ 1 := (div_le_one hh0).2 (by linarith [hti.2])
  have hq0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hq1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hW : (t - X i) ^ 2 * (t - X (i + 1)) ^ 2 = h ^ 4 * (u * (1 - u)) ^ 2 := by
    have : t - X i = h * u := by rw [hu]; field_simp
    have : t - X (i + 1) = -(h * (1 - u)) := by rw [hu]; field_simp; ring
    rw [‹t - X i = h * u›, this]; ring
  calc |iteratedDeriv 4 f ξ / 24 * ((t - X i) ^ 2 * (t - X (i + 1)) ^ 2) +
        hermite (X i) (X (i + 1)) 0 0 (D i - σL i) (D (i + 1) - σR (i + 1)) t|
      ≤ M / 24 * (h ^ 4 * (u * (1 - u)) ^ 2) + h * R * (u * (1 - u)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hherm)
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), hW,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4 * (u * (1 - u)) ^ 2)]
        gcongr
    _ ≤ M / 24 * (H ^ 4 * (1 / 4) ^ 2) + H * R * (1 / 4) := by
        gcongr
    _ = 5 / 384 * H ^ 4 * M := by rw [hRdef]; ring

/-- A continuous linear functional commutes with `splineEval`. -/
private theorem apply_splineEval {n : ℕ} (φ : E →L[ℝ] ℝ) (x : Fin n → ℝ) (y M : Fin n → E) (t : ℝ) :
    φ (splineEval x y M t) = splineEval x (φ ∘ y) (φ ∘ M) t := by
  unfold splineEval
  split_ifs
  · simp only [splinePiece, momentCubic, map_add, map_smul, Function.comp_apply,
      smul_eq_mul]
  · simp

end Proof

open Set in

/-- Error of the clamped cubic spline: for strictly increasing nodes `x`, `f` that is `C⁴` on the
span `[x₀, xₙ₋₁]` with `‖f⁗‖ ≤ M` inside, moments `Ms` solving the clamped moment equations for the
data `f ∘ x` and the exact end slopes (one-sided, within the span), and `t` in the span,
`‖f t − splineEval x (f ∘ x) Ms t‖ ≤ 5/384 · meshSize x ^ 4 · M`.
Proof: Hall–Meyer 1976, through the slope errors at the nodes (see the module docstring). -/
theorem cubicSpline_clamped_error_le {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (hn : 2 ≤ n)
    {f : ℝ → E} (hf : ContDiffOn ℝ 4 f (span x (by omega))) {M : ℝ}
    (hM : ∀ t ∈ Set.Ioo (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩), ‖iteratedDeriv 4 f t‖ ≤ M)
    {Ms : Fin n → E}
    (hMs : ClampedMomentEq hn x (f ∘ x) (derivWithin f (span x (by omega)) (x ⟨0, by omega⟩))
      (derivWithin f (span x (by omega)) (x ⟨n - 1, by omega⟩)) Ms)
    {t : ℝ} (ht : t ∈ span x (by omega)) :
    ‖f t - splineEval x (f ∘ x) Ms t‖ ≤ 5 / 384 * meshSize x ^ 4 * M := by
  set S := span x (by omega) with hS
  obtain ⟨φ, hφ, hφe⟩ := exists_dual_vector'' ℝ (f t - splineEval x (f ∘ x) Ms t)
  have hlt : x ⟨0, by omega⟩ < x ⟨n - 1, by omega⟩ := hx (Fin.mk_lt_mk.2 (by omega))
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hlt
  have hg : ContDiffOn ℝ 4 (φ ∘ f) S := φ.contDiff.comp_contDiffOn hf
  have hgM : ∀ s ∈ Set.Ioo (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩),
      |iteratedDeriv 4 (φ ∘ f) s| ≤ M := by
    intro s hs
    rw [SciLean.Theory.Interp.iteratedDeriv_clm_comp φ (hf.contDiffAt (Icc_mem_nhds hs.1 hs.2))]
    calc |φ (iteratedDeriv 4 f s)| = ‖φ (iteratedDeriv 4 f s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖iteratedDeriv 4 f s‖ := φ.le_opNorm _
      _ ≤ 1 * M := mul_le_mul hφ (hM s hs) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hd : ∀ z ∈ S, derivWithin (φ ∘ f) S z = φ (derivWithin f S z) := fun z hz =>
    (φ.hasFDerivAt.comp_hasDerivWithinAt z
      ((hf.differentiableOn (by norm_num) z hz).hasDerivWithinAt)).derivWithin (hU z hz)
  have hx0 : x ⟨0, by omega⟩ ∈ S := ⟨le_rfl, hlt.le⟩
  have hxn : x ⟨n - 1, by omega⟩ ∈ S := ⟨hlt.le, le_rfl⟩
  have hgMs : ClampedMomentEq hn x ((φ ∘ f) ∘ x) (derivWithin (φ ∘ f) S (x ⟨0, by omega⟩))
      (derivWithin (φ ∘ f) S (x ⟨n - 1, by omega⟩)) (φ ∘ Ms) := by
    rw [hd _ hx0, hd _ hxn]
    obtain ⟨h1, h2, h3⟩ := hMs
    refine ⟨fun i hi1 hi2 => ?_, ?_, ?_⟩
    · have := congrArg φ (h1 i hi1 hi2)
      simpa only [map_add, map_smul, map_sub, Function.comp_apply] using this
    · have := congrArg φ h2
      simpa only [map_add, map_smul, map_sub, Function.comp_apply] using this
    · have := congrArg φ h3
      simpa only [map_add, map_smul, map_sub, Function.comp_apply] using this
  have key := spline_error_scalar hx hn hg hgM hgMs ht
  have hφv : φ (f t - splineEval x (f ∘ x) Ms t) =
      (φ ∘ f) t - splineEval x ((φ ∘ f) ∘ x) (φ ∘ Ms) t := by
    rw [map_sub, apply_splineEval]; rfl
  calc ‖f t - splineEval x (f ∘ x) Ms t‖ = φ (f t - splineEval x (f ∘ x) Ms t) := by
        simpa using hφe.symm
    _ ≤ |φ (f t - splineEval x (f ∘ x) Ms t)| := le_abs_self _
    _ ≤ _ := hφv ▸ key

end SciLean.Theory.Interp
