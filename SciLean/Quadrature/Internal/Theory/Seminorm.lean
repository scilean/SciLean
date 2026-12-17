/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Seminorm bounds: a dual functional and derivatives within an interval

The error bounds of the quadrature rules are stated for any continuous seminorm `p` on the value
type, so that they can be generalized later; the public statements are their instance at
`normSeminorm ℝ Y`, the Mathlib norm. A dual functional `φ` with `φ v = p v` and `|φ w| ≤ p w`
reduces the vector case to the scalar one, and a bound on `p (f^{(k)})` on `[a, b]` bounds the
derivative within `[a, b]`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Set

/-- Hahn–Banach for a continuous seminorm `p`: for every `v` there is a continuous functional `φ`
with `φ v = p v` that `p` dominates, `|φ w| ≤ p w`.
Proof: routine (the functional `c v ↦ c p v` on the line `ℝ ∙ v` is dominated by `p`;
`Module.Dual.exists_continuous_extension_of_le_seminorm_real`; `v = 0` takes `φ = 0`). -/
theorem exists_dual_le_seminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) (hp : Continuous p) (v : E) :
    ∃ φ : E →L[ℝ] ℝ, φ v = p v ∧ ∀ w, |φ w| ≤ p w := by
  by_cases hv : v = 0
  · refine ⟨0, ?_, fun w => ?_⟩
    · simp [hv]
    · simp only [zero_apply, abs_zero]
      exact apply_nonneg p w
  let coord : Submodule.span ℝ {v} →ₗ[ℝ] ℝ :=
    (LinearEquiv.coord ℝ E v hv : Submodule.span ℝ {v} ≃ₗ[ℝ] ℝ).toLinearMap
  have hdom : ∀ x : Submodule.span ℝ {v}, (p v • coord) x ≤ p x := by
    intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hx : x = c • (⟨v, Submodule.mem_span_singleton_self v⟩ : Submodule.span ℝ {v}) :=
      Subtype.ext hc.symm
    have hcoord : coord x = c := by
      rw [hx, map_smul]
      simp [coord, LinearEquiv.coord_self ℝ E v hv]
    have hpx : p (x : E) = |c| * p v := by rw [← hc, map_smul_eq_mul, Real.norm_eq_abs]
    show p v * coord x ≤ p x
    rw [hcoord, hpx, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg p v)
  obtain ⟨φ, hφ, hbound⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real
    (Submodule.span ℝ {v}) (p v • coord) hp hdom
  refine ⟨φ, ?_, hbound⟩
  have h1 : coord ⟨v, Submodule.mem_span_singleton_self v⟩ = 1 :=
    LinearEquiv.coord_self ℝ E v hv
  have := hφ ⟨v, Submodule.mem_span_singleton_self v⟩
  rw [LinearMap.smul_apply, h1, smul_eq_mul, mul_one] at this
  exact this

/-- A bound on `p (f^{(k)})` on `[a, b]` bounds the `k`-th derivative within `[a, b]` there,
endpoints included, for a continuous seminorm `p`.
Proof: routine (the two agree on `(a, b)`; continuity of the derivative within `[a, b]`). -/
theorem seminorm_iteratedDerivWithin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) (hp : Continuous p) (k : ℕ) (f : ℝ → E) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ k f (Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Icc a b, p (iteratedDeriv k f x) ≤ M) :
    ∀ x ∈ Icc a b, p (iteratedDerivWithin k f (Icc a b) x) ≤ M := by
  have hcdf : ContinuousOn (iteratedDerivWithin k f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hin : ∀ y ∈ Ioo a b, p (iteratedDerivWithin k f (Icc a b) y) ≤ M := fun y hy => by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)) (Ioo_subset_Icc_self hy)]
    exact hM y (Ioo_subset_Icc_self hy)
  intro x hx
  have hxc : x ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
  exact ContinuousWithinAt.closure_le hxc
    ((hp.continuousAt.comp_continuousWithinAt (hcdf x hx)).mono Ioo_subset_Icc_self)
    continuousWithinAt_const hin

end SciLean.Theory.Quad
