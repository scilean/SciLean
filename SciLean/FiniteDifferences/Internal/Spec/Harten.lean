/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Spec.Rhs
public import SciLean.FiniteDifferences.Internal.Theory.Harten
public import SciLean.ODE.Basic
public import SciLean.ODE.Internal.Spec.Step

/-!
# Spec: Harten's lemma for the first-order Lax–Friedrichs scheme at `ℝ`

* `get_finRotate_periodic`: an `n`-periodic function at `finRotate n i` is its value at `i + 1`.
* `euler_laxFriedrichs_get`: entry `i` of the forward Euler step of the periodic
  `.muscl .none (.laxFriedrichs α)` right-hand side is `eulerLaxFriedrichs` of the reader
  `Stencil.read .periodic h u` with the ratio `τ / h`.
* `euler_tvd_laxFriedrichs`: the base statement, with `totalVariation` unfolded
  (`tv_euler_laxFriedrichs`).
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff SciLean.Impl.FinDiff

/-- An `n`-periodic function takes at `finRotate n i` its value at `i + 1`.
Proof: routine (`coe_finRotate`; at the last index `i + 1 = 0 + n`). -/
theorem get_finRotate_periodic {n : ℕ} (g : ℤ → ℝ) (hg : ∀ i, g (i + n) = g i) (i : Fin n) :
    g ((finRotate n i : ℕ) : ℤ) = g ((i : ℤ) + 1) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    split_ifs with hi
    · subst hi
      have := hg 0
      simp only [zero_add] at this
      simp only [Fin.val_last, Nat.cast_zero]
      rw [← this]; push_cast; rfl
    · push_cast; rfl

/-- Entry `i` of the forward Euler step `u + τ rhs(u)` of the first-order Lax–Friedrichs scheme
on the periodic grid is `eulerLaxFriedrichs law.flux α (τ / h)` of the reader.
Proof: routine (`step_euler`, `rhsInPlace_get`, `musclSlope_zero_phi`, `read_fin`, `ring`). -/
theorem euler_laxFriedrichs_get {n : ℕ} (law : ConservationLaw ℝ) (α h τ : ℝ) (u : ℝ^[n])
    (i : Fin n) :
    (ODE.step (.euler : ODE.Method ℝ)
        (fun _ x => rhs law (.muscl .none (.laxFriedrichs α)) .periodic h x) 0 τ u)[i] =
      Theory.FinDiff.eulerLaxFriedrichs law.flux α (τ / h) (Stencil.read .periodic h u) i := by
  show (Impl.ODE.step (.euler : ODE.Method ℝ)
      (fun _ x => rhs law (.muscl .none (.laxFriedrichs α)) .periodic h x) 0 τ u)[i] = _
  rw [SciLean.Spec.ODE.step_euler, Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, smul_eq_mul,
    Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_eq_get]
  show u.get i + τ * (Impl.FinDiff.rhsInPlace law (.muscl .none (.laxFriedrichs α)) .periodic h
    u 0).get i = _
  rw [rhsInPlace_get, ← read_fin .periodic h u i]
  have hφ : Theory.FinDiff.limiterPhi (limiterKind .none) = fun _ => 0 := by
    funext r; rfl
  simp only [schemeFlux, Theory.FinDiff.musclFlux, Theory.FinDiff.musclStates, hφ,
    Theory.FinDiff.musclSlope_zero_phi, fluxThy, Theory.FinDiff.fluxDifference,
    Theory.FinDiff.eulerLaxFriedrichs, sub_add_cancel, zero_div, add_zero, sub_zero]
  ring

/-- Harten's lemma for the first-order Lax–Friedrichs scheme: forward Euler with the step `τ`,
`τ α ≤ h`, does not increase the periodic total variation `∑ᵢ |u_{i+1} - uᵢ|`.
Proof: routine (`euler_laxFriedrichs_get`, `get_finRotate_periodic` for `u` and the new state,
`tv_euler_laxFriedrichs` with `lam = τ / h`; `n = 0` is trivial). -/
theorem euler_tvd_laxFriedrichs {n : ℕ} (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α : ℝ) (hα : ∀ x, |law.speed x| ≤ α)
    (h τ : ℝ) (hh : 0 < h) (hτ : 0 ≤ τ) (hcfl : τ * α ≤ h) (u : ℝ^[n]) :
    ∑ i : Fin n, |(ODE.step (.euler : ODE.Method ℝ)
        (fun _ x => rhs law (.muscl .none (.laxFriedrichs α)) .periodic h x) 0 τ u)[finRotate n i]
        - (ODE.step (.euler : ODE.Method ℝ)
        (fun _ x => rhs law (.muscl .none (.laxFriedrichs α)) .periodic h x) 0 τ u)[i]| ≤
      ∑ i : Fin n, |u[finRotate n i] - u[i]| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hv := read_periodic_add hn h u
  have hW : ∀ j : ℤ, Theory.FinDiff.eulerLaxFriedrichs law.flux α (τ / h)
      (Stencil.read .periodic h u) (j + n) =
      Theory.FinDiff.eulerLaxFriedrichs law.flux α (τ / h) (Stencil.read .periodic h u) j :=
    fun j => by
      simp only [Theory.FinDiff.eulerLaxFriedrichs, show j + n + 1 = (j + 1) + n by ring,
        show j + n - 1 = (j - 1) + n by ring, hv]
  have hu : ∀ j : Fin n, u[j] = Stencil.read .periodic h u (j : ℤ) := fun j => by
    rw [Tensor.Lemmas.getElem_eq_get, read_fin]
  simp only [euler_laxFriedrichs_get, hu, get_finRotate_periodic _ hW,
    get_finRotate_periodic _ hv]
  refine Theory.FinDiff.tv_euler_laxFriedrichs law.flux law.speed hf α hα (τ / h)
    (div_nonneg hτ hh.le) ?_ _ hv
  rw [div_mul_eq_mul_div, div_le_one hh]
  exact hcfl

end SciLean.Spec.FinDiff
