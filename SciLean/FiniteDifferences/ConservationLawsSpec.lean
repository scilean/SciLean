/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.ConservationLaws
public import SciLean.FiniteDifferences.Internal.Theory.ConservationLaws
public import SciLean.FiniteDifferences.Internal.Theory.Fluxes
public import SciLean.FiniteDifferences.Internal.Theory.Semidiscrete
public import SciLean.ODE.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SciLean.FiniteDifferences.Internal.Spec.ConservationLaws
public import SciLean.FiniteDifferences.Internal.Spec.Rhs
public import SciLean.FiniteDifferences.Internal.Spec.Harten
public import SciLean.FiniteDifferences.Internal.Spec.SSP

/-!
# Finite differences: scalar conservation laws, guarantees

What the functions of `SciLean.FiniteDifferences.ConservationLaws` are proved to do.

* **Fluxes:** `Flux.eval_self`, `Flux.eval_laxFriedrichs_mono_left`,
  `Flux.eval_laxFriedrichs_anti_right`.
* **Limiters:** `Limiter.phi_nonpos`, `Limiter.phi_nonneg`, `Limiter.phi_le`, `Limiter.phi_one`.
* **The right-hand side:** `rhs_periodic_sum`, `rhs_weno_const`, `rhs_muscl_const`.
* **Time stepping:** `cflStep_speed_le`, `sspRK2_step`, `sspRK3_step`, `sspRK3_step_tv`.
* **No new oscillations:** `euler_tvd_laxFriedrichs`, for the first-order scheme.

All statements are at `R := ℝ`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

/-- The total variation $∑_i |u_{i+1} - u_i|$ of periodic grid data, with $u_n = u_0$. -/
noncomputable def totalVariation {n : ℕ} (u : ℝ^[n]) : ℝ :=
  ∑ i : Fin n, |u[finRotate n i] - u[i]|

/-! ### Fluxes -/

/-- Every numerical flux is consistent: equal left and right states give the physical flux. -/
theorem Flux.eval_self (flux : Flux ℝ) (law : ConservationLaw ℝ) (α u : ℝ) :
    flux.eval law α u u = law.flux u :=
  Spec.FinDiff.Flux.eval_self flux law α u

/-- `laxFriedrichs α'` is the textbook Lax–Friedrichs flux with the speed `α'`; the argument `α` of
`SciLean.FinDiff.Flux.eval` is ignored. -/
theorem Flux.eval_laxFriedrichs (law : ConservationLaw ℝ) (α' α a b : ℝ) :
    (Flux.laxFriedrichs α' : Flux ℝ).eval law α a b =
      Theory.FinDiff.laxFriedrichs law.flux α' a b :=
  Spec.FinDiff.Flux.eval_laxFriedrichs law α' α a b

/-- `globalLaxFriedrichs` is Lax–Friedrichs with the speed given as the argument `α` of
`SciLean.FinDiff.Flux.eval`. -/
theorem Flux.eval_globalLaxFriedrichs (law : ConservationLaw ℝ) (α a b : ℝ) :
    (Flux.globalLaxFriedrichs : Flux ℝ).eval law α a b =
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a b :=
  Spec.FinDiff.Flux.eval_globalLaxFriedrichs law α a b

/-- `rusanov` is Lax–Friedrichs with the local speed $\max(|f'(a)|, |f'(b)|)$. -/
theorem Flux.eval_rusanov (law : ConservationLaw ℝ) (α a b : ℝ) :
    (Flux.rusanov : Flux ℝ).eval law α a b =
      Theory.FinDiff.rusanov law.flux law.speed a b :=
  Spec.FinDiff.Flux.eval_rusanov law α a b

/-- Lax–Friedrichs does not decrease as the left state grows, when $α ≥ |f'|$ on the range of the
states and `speed` is the derivative of `flux`. With `Flux.eval_laxFriedrichs_anti_right`, this
makes the flux monotone. -/
-- Proof: `F(a, b) = (f a + α a) / 2 + (f b - α b) / 2`, and `x ↦ f x ± α x` is monotone when
-- `|f'| ≤ α`, by the mean value theorem.
theorem Flux.eval_laxFriedrichs_mono_left (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |law.speed x| ≤ α) (a a' b : ℝ) (ha : a ∈ Set.Icc lo hi)
    (ha' : a' ∈ Set.Icc lo hi) (hle : a ≤ a') :
    (Flux.laxFriedrichs α : Flux ℝ).eval law α a b ≤
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a' b :=
  Spec.FinDiff.Flux.eval_laxFriedrichs_mono_left law hf α lo hi hα a a' b ha ha' hle

/-- Lax–Friedrichs does not increase as the right state grows, under the same conditions as
`Flux.eval_laxFriedrichs_mono_left`. -/
-- Proof: as `Flux.eval_laxFriedrichs_mono_left`: `x ↦ f x - α x` is nonincreasing.
theorem Flux.eval_laxFriedrichs_anti_right (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |law.speed x| ≤ α) (a b b' : ℝ) (hb : b ∈ Set.Icc lo hi)
    (hb' : b' ∈ Set.Icc lo hi) (hle : b ≤ b') :
    (Flux.laxFriedrichs α : Flux ℝ).eval law α a b' ≤
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a b :=
  Spec.FinDiff.Flux.eval_laxFriedrichs_anti_right law hf α lo hi hα a b b' hb hb' hle

/-- `SciLean.FinDiff.ConservationLaw.globalSpeed` is the maximum of $|f'(u_i)|$ over the nodes. -/
theorem ConservationLaw.globalSpeed_eq {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) :
    law.globalSpeed u = Theory.FinDiff.globalSpeed law.speed (fun i : Fin n => u[i]) :=
  Spec.FinDiff.ConservationLaw.globalSpeed_eq law u

/-! ### Limiters -/

/-- Every limiter is `0` at a nonpositive ratio, so the slope vanishes at a local extremum. -/
-- Proof: case analysis on the formulas.
theorem Limiter.phi_nonpos (lim : Limiter) (r : ℝ) (hr : r ≤ 0) : lim.phi r = 0 :=
  Spec.FinDiff.Limiter.phi_nonpos lim r hr

/-- Every limiter is nonnegative. -/
theorem Limiter.phi_nonneg (lim : Limiter) (r : ℝ) : 0 ≤ lim.phi r :=
  Spec.FinDiff.Limiter.phi_nonneg lim r

/-- Every limiter lies under the upper edge of Sweby's region for TVD schemes: at most `min (2 r) 2`
for a nonnegative ratio. -/
theorem Limiter.phi_le (lim : Limiter) (r : ℝ) (hr : 0 ≤ r) : lim.phi r ≤ min (2 * r) 2 :=
  Spec.FinDiff.Limiter.phi_le lim r hr

/-- Every limiter other than `none` is `1` at the ratio `1`, which keeps smooth data second order.
-/
theorem Limiter.phi_one (lim : Limiter) (hlim : lim ≠ .none) : lim.phi (1 : ℝ) = 1 :=
  Spec.FinDiff.Limiter.phi_one lim hlim

/-- `none` is `0` at every ratio, the piecewise-constant reconstruction. -/
theorem Limiter.phi_none (r : ℝ) : Limiter.none.phi r = 0 :=
  Spec.FinDiff.Limiter.phi_none r

/-! ### The semidiscrete scheme -/

/-- With periodic boundaries, the entries of `SciLean.FinDiff.rhs` sum to `0`, for every law and
scheme, so the scheme conserves $∑_i u_i$. -/
-- Proof: the fluxes telescope; `Finset.sum` over the periodic shift `finRotate`.
theorem rhs_periodic_sum {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (h : ℝ)
    (u : ℝ^[n]) : ∑ i : Fin n, (rhs law scheme .periodic h u)[i] = 0 :=
  Spec.FinDiff.rhs_periodic_sum law scheme h u

/-- The WENO right-hand side of constant periodic data is `0`, given $ε > 0$ for a WENO
reconstruction. -/
theorem rhs_weno_const {n : ℕ} (law : ConservationLaw ℝ) (rec : Reconstruction ℝ) (h c : ℝ)
    (hε : ∀ ε p, rec = .weno3 ε p ∨ rec = .weno5 ε p ∨ rec = .wenoZ5 ε p → 0 < ε)
    (u : ℝ^[n]) (hu : ∀ i : Fin n, u[i] = c) (i : Fin n) :
    (rhs law (.weno rec) .periodic h u)[i] = 0 :=
  Spec.FinDiff.rhs_weno_const law rec h c hε u hu i

/-- The MUSCL right-hand side of constant periodic data is `0`. -/
theorem rhs_muscl_const {n : ℕ} (law : ConservationLaw ℝ) (lim : Limiter) (flux : Flux ℝ)
    (h c : ℝ) (u : ℝ^[n]) (hu : ∀ i : Fin n, u[i] = c) (i : Fin n) :
    (rhs law (.muscl lim flux) .periodic h u)[i] = 0 :=
  Spec.FinDiff.rhs_muscl_const law lim flux h c u hu i

/-- `SciLean.FinDiff.rhsInPlace` gives the same result as `SciLean.FinDiff.rhs`, whatever the buffer
holds. -/
theorem rhsInPlace_eq {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (bc : Boundary ℝ)
    (h : ℝ) (u dst : ℝ^[n]) : rhsInPlace law scheme bc h u dst = rhs law scheme bc h u :=
  Spec.FinDiff.rhsInPlace_eq law scheme bc h u dst

/-- The step of `SciLean.FinDiff.cflStep` satisfies the CFL condition
$τ |f'(u_i)| ≤ \mathrm{cfl} · h$ at every node. This is the condition itself, not a proof of
stability. -/
theorem cflStep_speed_le {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) (h cfl : ℝ)
    (hh : 0 < h) (hc : 0 ≤ cfl) (i : Fin n) :
    cflStep law u h cfl * |law.speed u[i]| ≤ cfl * h :=
  Spec.FinDiff.cflStep_speed_le law u h cfl hh hc i

/-! ### Strong stability preserving time stepping -/

/-- A step of `SciLean.FinDiff.sspRK2` is the average of the state and of two forward Euler steps
from it: the Shu–Osher form $u^{+} = u/2 + (u^1 + h L(u^1)) / 2$, where $u^1 = u + h L(u)$. -/
-- Proof: the tableau of `sspRK2` unfolded, and `ODE.step_eq`.
theorem sspRK2_step {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (x : ℝ^[I]) :
    ODE.step (.custom (sspRK2 : ODE.Tableau ℝ 2) 2 : ODE.Method ℝ) f t h x =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) •
        (ODE.step (.euler : ODE.Method ℝ) f (t + h) h (ODE.step (.euler : ODE.Method ℝ) f t h x)) :=
  Spec.FinDiff.sspRK2_step f t h x

/-- A step of `SciLean.FinDiff.sspRK3` is a convex combination of forward Euler steps: the Shu–Osher
form $u^1 = u + h L(u)$, $u^2 = 3/4 u + 1/4 (u^1 + h L(u^1))$,
$u^{+} = 1/3 u + 2/3 (u^2 + h L(u^2))$, with the stage times $t$, $t + h$ and $t + h / 2$. -/
theorem sspRK3_step {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (x : ℝ^[I]) :
    ODE.step (.custom (sspRK3 : ODE.Tableau ℝ 3) 3 : ODE.Method ℝ) f t h x =
      (1 / 3 : ℝ) • x + (2 / 3 : ℝ) •
        (ODE.step (.euler : ODE.Method ℝ) f (t + h / 2) h
          ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) •
            ODE.step (.euler : ODE.Method ℝ) f (t + h) h
              (ODE.step (.euler : ODE.Method ℝ) f t h x))) :=
  Spec.FinDiff.sspRK3_step f t h x

/-- `SciLean.FinDiff.sspRK3` keeps any convex bound that forward Euler keeps: if a step of forward
Euler does not increase `TV` from any state, neither does a step of this method. `TV` must be
subadditive and positively homogeneous, as `totalVariation` is. -/
-- Proof: `sspRK3_step` and the convex combination.
theorem sspRK3_step_tv {I : Type} {nI : ℕ} [IndexType I nI] (TV : ℝ^[I] → ℝ)
    (hadd : ∀ x y, TV (x + y) ≤ TV x + TV y) (hsmul : ∀ (c : ℝ) x, 0 ≤ c → TV (c • x) = c * TV x)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (heuler : ∀ s x, TV (ODE.step (.euler : ODE.Method ℝ) f s h x) ≤ TV x) (x : ℝ^[I]) :
    TV (ODE.step (.custom (sspRK3 : ODE.Tableau ℝ 3) 3 : ODE.Method ℝ) f t h x) ≤ TV x :=
  Spec.FinDiff.sspRK3_step_tv TV hadd hsmul f t h heuler x

/-- Harten's lemma for the first-order periodic scheme with the Lax–Friedrichs flux: forward Euler
with the step `τ` does not increase the total variation, if $α ≥ |f'|$ everywhere and $τ α ≤ h$.
Together with `sspRK3_step_tv`, this covers SSP-RK3 on the same scheme. No such result is proved for
the WENO or limited MUSCL schemes. -/
-- Proof: Harten's incremental form: the increments `Δ_{i+1/2} u` of the update are a nonnegative
-- combination of the old increments, by the mean value theorem and the CFL condition.
theorem euler_tvd_laxFriedrichs {n : ℕ} (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α : ℝ) (hα : ∀ x, |law.speed x| ≤ α)
    (h τ : ℝ) (hh : 0 < h) (hτ : 0 ≤ τ) (hcfl : τ * α ≤ h) (u : ℝ^[n]) :
    totalVariation (ODE.step (.euler : ODE.Method ℝ)
        (fun _ x => rhs law (.muscl .none (.laxFriedrichs α)) .periodic h x) 0 τ u) ≤
      totalVariation u :=
  Spec.FinDiff.euler_tvd_laxFriedrichs law hf α hα h τ hh hτ hcfl u

end SciLean.FinDiff
