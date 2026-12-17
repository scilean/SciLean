/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Inexact Newton methods: the condition and the local convergence theorem

The mathematics under `Roots.newtonKrylov`: an *inexact Newton step* from `x` to `x'` solves the
Newton equation `F'(x) (x' - x) = -F x` up to the relative residual `η`,
`‖F x + F'(x) (x' - x)‖ ≤ η ‖F x‖`; an inexact Newton sequence uses one forcing term `ηₖ` per
step. Dembo, Eisenstat and Steihaug (*Inexact Newton methods*, SIAM J. Numer. Anal. 19 (1982),
Thm 2.3) prove that such sequences converge linearly to a regular root if the forcing terms stay
below a bound `< 1` and the start is close enough. Mathlib only: no NumLean, no `Impl`.

* `IsInexactNewtonStep`, `IsInexactNewtonSeq`: the condition, for one step and for a sequence.
* `inexactNewton_local_convergence`: the local convergence theorem.
-/

@[expose] public section

namespace SciLean.Theory.Roots

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x'` is an inexact Newton step from `x` for `F` (derivative `F'`) with forcing term `η`:
`‖F x + F'(x) (x' - x)‖ ≤ η ‖F x‖`. With `η = 0` it is the exact Newton step. -/
def IsInexactNewtonStep (F : E → E) (F' : E → E →L[ℝ] E) (η : ℝ) (x x' : E) : Prop :=
  ‖F x + F' x (x' - x)‖ ≤ η * ‖F x‖

/-- `xs` is an inexact Newton sequence with forcing terms `η`: step `k` from `xs k` to
`xs (k + 1)` is an inexact Newton step with forcing term `η k`. -/
def IsInexactNewtonSeq (F : E → E) (F' : E → E →L[ℝ] E) (η : ℕ → ℝ) (xs : ℕ → E) : Prop :=
  ∀ k, IsInexactNewtonStep F F' (η k) (xs k) (xs (k + 1))

/-- Local convergence of inexact Newton methods (Dembo–Eisenstat–Steihaug 1982, Thm 2.3): let `F`
be differentiable with derivative `F'` continuous at a root `x⋆` where `F' x⋆` is invertible (the
equivalence `A`), and let `0 ≤ ηmax < t < 1`. Then there is `ε > 0` such that every inexact Newton
sequence with forcing terms `ηₖ ∈ [0, ηmax]` and `‖x₀ - x⋆‖ < ε` converges to `x⋆`, linearly with
rate `t` in the norm `‖F'(x⋆) ·‖`: `‖F'(x⋆) (xₖ₊₁ - x⋆)‖ ≤ t ‖F'(x⋆) (xₖ - x⋆)‖`.
Proof: hard (write `F'(x⋆) (x' - x⋆) = (F'(x⋆) F'(x)⁻¹) (r - (F x - F x⋆ - F'(x) (x - x⋆)))` with
`r = F x + F'(x) (x' - x)` the residual of the step, `‖r‖ ≤ η ‖F x‖`, and use the continuity of
`F'` at `x⋆` and the differentiability of `F` there to make `‖F'(x⋆) F'(x)⁻¹ - 1‖`, the Taylor
remainder and `‖F x‖ ≤ ‖F'(x⋆) (x - x⋆)‖ (1 + small)` as small as needed in a ball; induction
along the sequence). -/
theorem inexactNewton_local_convergence (F : E → E) (F' : E → E →L[ℝ] E) (xs : E)
    (A : E ≃L[ℝ] E) (hF : ∀ x, HasFDerivAt F (F' x) x) (hF' : ContinuousAt F' xs)
    (hA : (A : E →L[ℝ] E) = F' xs) (h0 : F xs = 0) (ηmax t : ℝ) (hη : 0 ≤ ηmax)
    (hηt : ηmax < t) (ht : t < 1) :
    ∃ ε > 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), (∀ k, 0 ≤ η k ∧ η k ≤ ηmax) →
      IsInexactNewtonSeq F F' η x → ‖x 0 - xs‖ < ε →
      (∀ k, ‖F' xs (x (k + 1) - xs)‖ ≤ t * ‖F' xs (x k - xs)‖) ∧
        Tendsto x atTop (𝓝 xs) := by
  set B : E →L[ℝ] E := F' xs with hB
  set c := ‖(A.symm : E →L[ℝ] E)‖
  set a := ‖B‖
  have hc0 : 0 ≤ c := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have ht0 : 0 ≤ t := by linarith
  -- `‖v‖ ≤ ‖A⁻¹‖ ‖F'(x⋆) v‖`
  have hinv : ∀ v : E, ‖v‖ ≤ c * ‖B v‖ := fun v => by
    have h := (A.symm : E →L[ℝ] E).le_opNorm (A v)
    have hAv : A v = B v := by rw [← hA]; rfl
    rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply, hAv] at h
    exact h
  -- the size `γ` of the perturbations, with `γ ‖A⁻¹‖ ≤ s`
  set s := (t - ηmax) / (ηmax + 2 + t)
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs : s * (ηmax + 2 + t) = t - ηmax := div_mul_cancel₀ _ (by linarith)
  set γ := s / (c + 1)
  have hγ0 : 0 < γ := div_pos hs0 (by linarith)
  have hγc : γ * c ≤ s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 ((hF xs).isLittleO.bound hγ0)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 hF' γ hγ0
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- one step in the ball contracts `‖F'(x⋆) (· - x⋆)‖` by `t`
  have hloc : ∀ (x x' : E) (η : ℝ), 0 ≤ η → η ≤ ηmax → ‖x - xs‖ < δ →
      IsInexactNewtonStep F F' η x x' → ‖B (x' - xs)‖ ≤ t * ‖B (x - xs)‖ := by
    intro x x' η hη0 hηm hx hstep
    have hT : ‖F x - F xs - B (x - xs)‖ ≤ γ * ‖x - xs‖ :=
      h₁ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx (min_le_left _ _))
    rw [h0, sub_zero] at hT
    have hD : ‖B - F' x‖ < γ := by
      rw [← dist_eq_norm, dist_comm, hB]
      exact h₂ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx (min_le_right _ _))
    have hid : B (x' - xs) =
        (F x + F' x (x' - x)) - (F x - B (x - xs)) + (B - F' x) (x' - x) := by
      simp only [sub_apply, map_sub]
      abel
    have hr : ‖F x + F' x (x' - x)‖ ≤ ηmax * ‖F x‖ :=
      le_trans hstep (mul_le_mul_of_nonneg_right hηm (norm_nonneg _))
    have hFx : ‖F x‖ ≤ ‖B (x - xs)‖ + γ * ‖x - xs‖ := by
      calc ‖F x‖ = ‖B (x - xs) + (F x - B (x - xs))‖ := by rw [add_sub_cancel]
        _ ≤ _ := le_trans (norm_add_le _ _) (by linarith)
    have hP : ‖(B - F' x) (x' - x)‖ ≤ γ * (‖x' - xs‖ + ‖x - xs‖) := by
      calc _ ≤ ‖B - F' x‖ * ‖x' - x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ γ * (‖x' - xs‖ + ‖x - xs‖) := by
          have : ‖x' - x‖ ≤ ‖x' - xs‖ + ‖x - xs‖ := by
            simpa using norm_sub_le (x' - xs) (x - xs)
          exact mul_le_mul hD.le this (norm_nonneg _) hγ0.le
    set u := ‖B (x - xs)‖
    set w := ‖B (x' - xs)‖
    have he := hinv (x - xs)
    have hd := hinv (x' - xs)
    have hmain : w ≤ ηmax * (u + γ * ‖x - xs‖) + γ * ‖x - xs‖ +
        γ * (‖x' - xs‖ + ‖x - xs‖) := by
      calc w ≤ ‖F x + F' x (x' - x)‖ + ‖F x - B (x - xs)‖ + ‖(B - F' x) (x' - x)‖ := by
            rw [show w = ‖B (x' - xs)‖ from rfl, hid]
            exact le_trans (norm_add_le _ _) (by gcongr; exact norm_sub_le _ _)
        _ ≤ _ := by
          gcongr
          · exact le_trans hr (mul_le_mul_of_nonneg_left hFx (by linarith))
    -- in terms of `u` and `w`: `(1 - γc) w ≤ (ηmax (1 + γc) + 2 γc) u`
    have hγe : γ * ‖x - xs‖ ≤ γ * c * u := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hγ0.le
    have hγd : γ * ‖x' - xs‖ ≤ γ * c * w := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hγ0.le
    have hu0 : 0 ≤ u := norm_nonneg _
    have hw : (1 - γ * c) * w ≤ (ηmax * (1 + γ * c) + 2 * (γ * c)) * u := by nlinarith
    have hs1 : γ * c < 1 := by
      have : s < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
    have hfin : (ηmax * (1 + γ * c) + 2 * (γ * c)) * u ≤ (1 - γ * c) * (t * u) := by
      have hγc0 : 0 ≤ γ * c := mul_nonneg hγ0.le hc0
      have : ηmax * (1 + γ * c) + 2 * (γ * c) ≤ (1 - γ * c) * t := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left (le_trans hw hfin) (by linarith)
  -- the sequence stays in the ball and contracts
  refine ⟨δ / (c * a + 1), div_pos hδ (by positivity), ?_⟩
  intro η x hη hseq hx0
  set u0 := ‖B (x 0 - xs)‖
  have hu0 : u0 ≤ a * ‖x 0 - xs‖ := ContinuousLinearMap.le_opNorm _ _
  have hca : 0 < c * a + 1 := by positivity
  have hx0' : (c * a + 1) * ‖x 0 - xs‖ < δ := by
    rw [lt_div_iff₀ hca] at hx0; linarith
  have key : ∀ k, ‖x k - xs‖ < δ ∧ ‖B (x k - xs)‖ ≤ t ^ k * u0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨lt_of_le_of_lt ?_ hx0', by simp [u0]⟩
      nlinarith [norm_nonneg (x 0 - xs), mul_nonneg hc0 ha0]
    | succ k ih =>
      have h := hloc (x k) (x (k + 1)) (η k) (hη k).1 (hη k).2 ih.1 (hseq k)
      have h2 : ‖B (x (k + 1) - xs)‖ ≤ t ^ (k + 1) * u0 := by
        calc _ ≤ t * ‖B (x k - xs)‖ := h
          _ ≤ t * (t ^ k * u0) := mul_le_mul_of_nonneg_left ih.2 ht0
          _ = t ^ (k + 1) * u0 := by ring
      refine ⟨?_, h2⟩
      have htk : t ^ (k + 1) ≤ 1 := pow_le_one₀ ht0 ht.le
      have hu00 : 0 ≤ u0 := norm_nonneg _
      calc ‖x (k + 1) - xs‖ ≤ c * ‖B (x (k + 1) - xs)‖ := hinv _
        _ ≤ c * u0 := by
          apply mul_le_mul_of_nonneg_left _ hc0
          nlinarith
        _ ≤ c * (a * ‖x 0 - xs‖) := mul_le_mul_of_nonneg_left hu0 hc0
        _ ≤ (c * a + 1) * ‖x 0 - xs‖ := by nlinarith [norm_nonneg (x 0 - xs)]
        _ < δ := hx0'
  refine ⟨fun k => hloc _ _ _ (hη k).1 (hη k).2 (key k).1 (hseq k), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht).mul_const u0).const_mul c)
  exact le_trans (hinv _) (mul_le_mul_of_nonneg_left (key k).2 hc0)

end SciLean.Theory.Roots
