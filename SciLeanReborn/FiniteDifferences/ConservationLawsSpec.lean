module

public import SciLeanReborn.FiniteDifferences.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Theory.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Fluxes
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Semidiscrete
public import SciLeanReborn.ODE.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SciLeanReborn.FiniteDifferences.Internal.Spec.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Rhs
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Harten
public import SciLeanReborn.FiniteDifferences.Internal.Spec.SSP

/-!
# Finite differences: scalar conservation laws, specification

What the functions of `SciLeanReborn.FiniteDifferences.ConservationLaws` compute and what they
guarantee. All statements are at `R := ℝ`. The total variation of periodic grid data is
`totalVariation`.

Every proof is a one-line delegation to `Internal/Spec/` (Phase 6, done). Harten's
lemma for forward Euler with the Lax–Friedrichs flux is `euler_tvd_laxFriedrichs`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-- The total variation of periodic grid data, `∑ᵢ |u_{i+1} - uᵢ|` with `u_n = u₀`. -/
noncomputable def totalVariation {n : ℕ} (u : ℝ^[n]) : ℝ :=
  ∑ i : Fin n, |u[finRotate n i] - u[i]|

/-! ### Fluxes -/

/-- The fluxes are consistent: `F(u, u) = f(u)`.
Proof: routine. -/
theorem Flux.eval_self (flux : Flux ℝ) (law : ConservationLaw ℝ) (α u : ℝ) :
    flux.eval law α u u = law.flux u :=
  Spec.FinDiff.Flux.eval_self flux law α u

/-- `laxFriedrichs α'` is the Theory flux `(f a + f b) / 2 - α' (b - a) / 2`.
Proof: definitional. -/
theorem Flux.eval_laxFriedrichs (law : ConservationLaw ℝ) (α' α a b : ℝ) :
    (Flux.laxFriedrichs α' : Flux ℝ).eval law α a b =
      Theory.FinDiff.laxFriedrichs law.flux α' a b :=
  Spec.FinDiff.Flux.eval_laxFriedrichs law α' α a b

/-- `globalLaxFriedrichs` is Lax–Friedrichs with the speed argument `α` (the global speed).
Proof: definitional. -/
theorem Flux.eval_globalLaxFriedrichs (law : ConservationLaw ℝ) (α a b : ℝ) :
    (Flux.globalLaxFriedrichs : Flux ℝ).eval law α a b =
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a b :=
  Spec.FinDiff.Flux.eval_globalLaxFriedrichs law α a b

/-- Rusanov is Lax–Friedrichs with the local speed `max |f' a| |f' b|`.
Proof: definitional. -/
theorem Flux.eval_rusanov (law : ConservationLaw ℝ) (α a b : ℝ) :
    (Flux.rusanov : Flux ℝ).eval law α a b =
      Theory.FinDiff.rusanov law.flux law.speed a b :=
  Spec.FinDiff.Flux.eval_rusanov law α a b

/-- Lax–Friedrichs is monotone when `α ≥ sup |f'|` on the range of the states: nondecreasing in
the left state `a`, and (next theorem) nonincreasing in the right state `b`.
Proof: routine (`F(a, b) = (f a + α a) / 2 + (f b - α b) / 2`, and `x ↦ f x ± α x` is monotone
when `|f'| ≤ α`: the mean value theorem). -/
theorem Flux.eval_laxFriedrichs_mono_left (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |law.speed x| ≤ α) (a a' b : ℝ) (ha : a ∈ Set.Icc lo hi)
    (ha' : a' ∈ Set.Icc lo hi) (hle : a ≤ a') :
    (Flux.laxFriedrichs α : Flux ℝ).eval law α a b ≤
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a' b :=
  Spec.FinDiff.Flux.eval_laxFriedrichs_mono_left law hf α lo hi hα a a' b ha ha' hle

/-- Lax–Friedrichs is nonincreasing in the right state `b` when `α ≥ sup |f'|` on the range of
the states.
Proof: routine (as `Flux.eval_laxFriedrichs_mono_left`: `x ↦ f x - α x` is nonincreasing). -/
theorem Flux.eval_laxFriedrichs_anti_right (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |law.speed x| ≤ α) (a b b' : ℝ) (hb : b ∈ Set.Icc lo hi)
    (hb' : b' ∈ Set.Icc lo hi) (hle : b ≤ b') :
    (Flux.laxFriedrichs α : Flux ℝ).eval law α a b' ≤
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a b :=
  Spec.FinDiff.Flux.eval_laxFriedrichs_anti_right law hf α lo hi hα a b b' hb hb' hle

/-- The global speed is the Theory maximum `maxᵢ |f' uᵢ|`.
Proof: definitional. -/
theorem ConservationLaw.globalSpeed_eq {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) :
    law.globalSpeed u = Theory.FinDiff.globalSpeed law.speed (fun i : Fin n => u[i]) :=
  Spec.FinDiff.ConservationLaw.globalSpeed_eq law u

/-! ### Limiters -/

/-- The limiters lie in Sweby's TVD region: `φ(r) = 0` for `r ≤ 0`, and `0 ≤ φ(r) ≤
min (2 r) 2` for `r ≥ 0`.
Proof: routine (case analysis on the four formulas). -/
theorem Limiter.phi_nonpos (lim : Limiter) (r : ℝ) (hr : r ≤ 0) : lim.phi r = 0 :=
  Spec.FinDiff.Limiter.phi_nonpos lim r hr

/-- Every limiter is nonnegative: `0 ≤ φ(r)`.
Proof: routine (case analysis on the five definitions). -/
theorem Limiter.phi_nonneg (lim : Limiter) (r : ℝ) : 0 ≤ lim.phi r :=
  Spec.FinDiff.Limiter.phi_nonneg lim r

/-- The upper edge of Sweby's region: `φ(r) ≤ min (2 r) 2` for `r ≥ 0`.
Proof: routine (case analysis on the five definitions). -/
theorem Limiter.phi_le (lim : Limiter) (r : ℝ) (hr : 0 ≤ r) : lim.phi r ≤ min (2 * r) 2 :=
  Spec.FinDiff.Limiter.phi_le lim r hr

/-- A limiter other than `none` is second order for smooth data: `φ(1) = 1`.
Proof: routine. -/
theorem Limiter.phi_one (lim : Limiter) (hlim : lim ≠ .none) : lim.phi (1 : ℝ) = 1 :=
  Spec.FinDiff.Limiter.phi_one lim hlim

/-- `none` is the piecewise-constant reconstruction: `φ ≡ 0`.
Proof: definitional. -/
theorem Limiter.phi_none (r : ℝ) : Limiter.none.phi r = 0 :=
  Spec.FinDiff.Limiter.phi_none r

/-! ### The semidiscrete scheme -/

/-- The scheme conserves `∑ᵢ uᵢ` with periodic boundaries: the sum of the right-hand side is
`0` (the fluxes telescope).
Proof: routine (`Finset.sum` over the periodic shift `finRotate`). -/
theorem rhs_periodic_sum {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (h : ℝ)
    (u : ℝ^[n]) : ∑ i : Fin n, (rhs law scheme .periodic h u)[i] = 0 :=
  Spec.FinDiff.rhs_periodic_sum law scheme h u

/-- The WENO right-hand side of constant data is zero: constants are reproduced by the
reconstruction, so both fluxes at every interface are `f c`.
Proof: routine (`Reconstruction` constants, `Flux.eval_self`). -/
theorem rhs_weno_const {n : ℕ} (law : ConservationLaw ℝ) (rec : Reconstruction ℝ) (h c : ℝ)
    (hε : ∀ ε p, rec = .weno3 ε p ∨ rec = .weno5 ε p ∨ rec = .wenoZ5 ε p → 0 < ε)
    (u : ℝ^[n]) (hu : ∀ i : Fin n, u[i] = c) (i : Fin n) :
    (rhs law (.weno rec) .periodic h u)[i] = 0 :=
  Spec.FinDiff.rhs_weno_const law rec h c hε u hu i

/-- The MUSCL right-hand side of constant data is zero.
Proof: routine. -/
theorem rhs_muscl_const {n : ℕ} (law : ConservationLaw ℝ) (lim : Limiter) (flux : Flux ℝ)
    (h c : ℝ) (u : ℝ^[n]) (hu : ∀ i : Fin n, u[i] = c) (i : Fin n) :
    (rhs law (.muscl lim flux) .periodic h u)[i] = 0 :=
  Spec.FinDiff.rhs_muscl_const law lim flux h c u hu i

/-- The in-place variant ignores the contents of the buffer.
Proof: routine. -/
theorem rhsInPlace_eq {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (bc : Boundary ℝ)
    (h : ℝ) (u dst : ℝ^[n]) : rhsInPlace law scheme bc h u dst = rhs law scheme bc h u :=
  Spec.FinDiff.rhsInPlace_eq law scheme bc h u dst

/-- `cflStep` keeps `τ |f' uᵢ| ≤ cfl · h` for every node.
Proof: routine. -/
theorem cflStep_speed_le {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) (h cfl : ℝ)
    (hh : 0 < h) (hc : 0 ≤ cfl) (i : Fin n) :
    cflStep law u h cfl * |law.speed u[i]| ≤ cfl * h :=
  Spec.FinDiff.cflStep_speed_le law u h cfl hh hc i

/-! ### Strong stability preserving time stepping -/

/-- The SSP-RK2 step of `ODE.step (.custom sspRK2 2)` is the Shu–Osher convex combination of two
forward Euler steps: `u¹ = u + h L(u)`, `u⁺ = u/2 + (u¹ + h L(u¹)) / 2`.
Proof: routine (the tableau of `sspRK2` unfolded, `ODE.step_eq`). -/
theorem sspRK2_step {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (x : ℝ^[I]) :
    ODE.step (.custom (sspRK2 : ODE.Tableau ℝ 2) 2 : ODE.Method ℝ) f t h x =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) •
        (ODE.step (.euler : ODE.Method ℝ) f (t + h) h (ODE.step (.euler : ODE.Method ℝ) f t h x)) :=
  Spec.FinDiff.sspRK2_step f t h x

/-- The SSP-RK3 step of `ODE.step (.custom sspRK3 3)` is the Shu–Osher convex combination of
three forward Euler steps: `u¹ = u + h L(u)`, `u² = 3/4 u + 1/4 (u¹ + h L(u¹))`,
`u⁺ = 1/3 u + 2/3 (u² + h L(u²))`, with the stage times `t`, `t + h`, `t + h / 2`.
Proof: routine. -/
theorem sspRK3_step {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (x : ℝ^[I]) :
    ODE.step (.custom (sspRK3 : ODE.Tableau ℝ 3) 3 : ODE.Method ℝ) f t h x =
      (1 / 3 : ℝ) • x + (2 / 3 : ℝ) •
        (ODE.step (.euler : ODE.Method ℝ) f (t + h / 2) h
          ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) •
            ODE.step (.euler : ODE.Method ℝ) f (t + h) h
              (ODE.step (.euler : ODE.Method ℝ) f t h x))) :=
  Spec.FinDiff.sspRK3_step f t h x

/-- SSP-RK3 is TVD whenever forward Euler is: for a convex functional `TV` (subadditive and
positively homogeneous, e.g. `totalVariation`) with `TV (euler step) ≤ TV x` for all states, the
SSP-RK3 step does not increase `TV`.
Proof: routine (`sspRK3_step` and the convex combination). -/
theorem sspRK3_step_tv {I : Type} {nI : ℕ} [IndexType I nI] (TV : ℝ^[I] → ℝ)
    (hadd : ∀ x y, TV (x + y) ≤ TV x + TV y) (hsmul : ∀ (c : ℝ) x, 0 ≤ c → TV (c • x) = c * TV x)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (heuler : ∀ s x, TV (ODE.step (.euler : ODE.Method ℝ) f s h x) ≤ TV x) (x : ℝ^[I]) :
    TV (ODE.step (.custom (sspRK3 : ODE.Tableau ℝ 3) 3 : ODE.Method ℝ) f t h x) ≤ TV x :=
  Spec.FinDiff.sspRK3_step_tv TV hadd hsmul f t h heuler x

/-- Harten's lemma for the first-order scheme with the Lax–Friedrichs flux: forward Euler with
the step `τ` for `uₜ = rhs law (.muscl .none (.laxFriedrichs α)) .periodic h u` does not increase
the total variation, if `α ≥ sup |f'|` and the CFL condition `τ α ≤ h` holds.
Proof: routine (Harten's incremental form: the increments `Δ_{i+1/2} u` of the update are a
nonnegative combination of the old increments, by the mean value theorem and the CFL condition). -/
theorem euler_tvd_laxFriedrichs {n : ℕ} (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α : ℝ) (hα : ∀ x, |law.speed x| ≤ α)
    (h τ : ℝ) (hh : 0 < h) (hτ : 0 ≤ τ) (hcfl : τ * α ≤ h) (u : ℝ^[n]) :
    totalVariation (ODE.step (.euler : ODE.Method ℝ)
        (fun _ x => rhs law (.muscl .none (.laxFriedrichs α)) .periodic h x) 0 τ u) ≤
      totalVariation u :=
  Spec.FinDiff.euler_tvd_laxFriedrichs law hf α hα h τ hh hτ hcfl u

end SciLeanReborn.FinDiff
