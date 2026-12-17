/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Theory: scalar conservation laws

Mathlib-only definitions (no NumLean) for `SciLean.FiniteDifferences.ConservationLaws`.

* `limiterPhi`: the slope limiters.
* `laxFriedrichs`, `rusanov`: the numerical fluxes.
* `globalSpeed`, `cflStep`: the maximal wave speed of grid data and the stable step.
* `sspRK2Step`, `sspRK3Step`: the Shu–Osher forms of the SSP Runge–Kutta steps.
* `fluxDifference`, `splitPlus`, `splitMinus`, `wenoFlux`, `musclSlope`, `musclStates`,
  `musclFlux`: the semidiscrete flux-difference formula, with `F i` the flux at the interface
  `i + 1/2`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

/-- The slope limiters of Sweby's TVD region, mirroring `Limiter` of the public layer (which
carries NumLean types). -/
inductive LimiterKind where
  | minmod
  | vanLeer
  | superbee
  | mc
  /-- Piecewise-constant reconstruction: `φ ≡ 0`. -/
  | none

/-- The limiter function `φ(r)`: `minmod` `max 0 (min r 1)`, `vanLeer` `(r + |r|) / (1 + |r|)`,
`superbee` `max 0 (max (min (2 r) 1) (min r 2))`, `mc` `max 0 (min (min (2 r) ((1 + r) / 2)) 2)`,
`none` `0`. -/
noncomputable def limiterPhi : LimiterKind → ℝ → ℝ
  | .minmod, r => max 0 (min r 1)
  | .vanLeer, r => (r + |r|) / (1 + |r|)
  | .superbee, r => max 0 (max (min (2 * r) 1) (min r 2))
  | .mc, r => max 0 (min (min (2 * r) ((1 + r) / 2)) 2)
  | .none, _ => 0

/-- The Lax–Friedrichs flux of `f` with the speed `α`: `(f a + f b) / 2 - α (b - a) / 2`. -/
noncomputable def laxFriedrichs (f : ℝ → ℝ) (α a b : ℝ) : ℝ :=
  (f a + f b) / 2 - α * (b - a) / 2

/-- The Rusanov (local Lax–Friedrichs) flux: Lax–Friedrichs with the speed `max |f' a| |f' b|`. -/
noncomputable def rusanov (f f' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  laxFriedrichs f (max |f' a| |f' b|) a b

/-- The global speed `maxᵢ |f' uᵢ|` of grid data `u`, `0` for no nodes. -/
noncomputable def globalSpeed (f' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ⨆ i, |f' (u i)|

/-- The largest stable explicit step `cfl · h / maxᵢ |f' uᵢ|`, `cfl · h` for speed `0`. -/
noncomputable def cflStep (f' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) (h cfl : ℝ) : ℝ :=
  if globalSpeed f' u = 0 then cfl * h else cfl * h / globalSpeed f' u

/-- The SSP-RK2 step in Shu–Osher form for `x' = L t x`: `u¹ = u + h L(t, u)`,
`u⁺ = u/2 + (u¹ + h L(t + h, u¹)) / 2`. -/
noncomputable def sspRK2Step {V : Type*} [AddCommGroup V] [Module ℝ V] (L : ℝ → V → V)
    (t h : ℝ) (u : V) : V :=
  let u1 := u + h • L t u
  (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (u1 + h • L (t + h) u1)

/-- The SSP-RK3 step in Shu–Osher form for `x' = L t x`: `u¹ = u + h L(t, u)`,
`u² = 3/4 u + 1/4 (u¹ + h L(t + h, u¹))`, `u⁺ = 1/3 u + 2/3 (u² + h L(t + h/2, u²))`. -/
noncomputable def sspRK3Step {V : Type*} [AddCommGroup V] [Module ℝ V] (L : ℝ → V → V)
    (t h : ℝ) (u : V) : V :=
  let u1 := u + h • L t u
  let u2 := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u1 + h • L (t + h) u1)
  (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • (u2 + h • L (t + h / 2) u2)

/-! ### The semidiscrete scheme

The grid data is `v : ℤ → ℝ`, the cell `i` has the interfaces `i - 1/2` and `i + 1/2`, and `F i`
is the flux at the interface `i + 1/2`. -/

/-- The right-hand side of the semidiscrete scheme in cell `i`: `-(F_{i+1/2} - F_{i-1/2}) / h`,
with `F i` the flux at the interface `i + 1/2`. -/
noncomputable def fluxDifference (F : ℤ → ℝ) (h : ℝ) (i : ℤ) : ℝ :=
  -(F i - F (i - 1)) / h

/-- The flux splitting `f⁺(u) = (f u + α u) / 2`. -/
noncomputable def splitPlus (f : ℝ → ℝ) (α u : ℝ) : ℝ :=
  (f u + α * u) / 2

/-- The flux splitting `f⁻(u) = (f u - α u) / 2`. -/
noncomputable def splitMinus (f : ℝ → ℝ) (α u : ℝ) : ℝ :=
  (f u - α * u) / 2

/-- The WENO flux at the interface `i + 1/2`: the reconstruction `rec` of a window of five values
applied to `f⁺` on the window `v (i - 2), …, v (i + 2)` (left-biased) plus `rec` applied to `f⁻`
on the mirrored window `v (i + 3), …, v (i - 1)` (right-biased). -/
noncomputable def wenoFlux (rec : (Fin 5 → ℝ) → ℝ) (f : ℝ → ℝ) (α : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  rec (fun j => splitPlus f α (v (i + (j : ℕ) - 2))) +
    rec (fun j => splitMinus f α (v (i + 3 - (j : ℕ))))

/-- The limited slope `φ(r) (c - b)` of the cell with the neighbours `a` and `c`, with
`r = (b - a) / (c - b)`; `0` where `c = b`. -/
noncomputable def musclSlope (φ : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  if c - b = 0 then 0 else φ ((b - a) / (c - b)) * (c - b)

/-- The MUSCL states at the interface `i + 1/2`: from the left, `vᵢ + slopeᵢ / 2`, and from the
right, `vᵢ₊₁ - slopeᵢ₊₁ / 2`. -/
noncomputable def musclStates (φ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ × ℝ :=
  (v i + musclSlope φ (v (i - 1)) (v i) (v (i + 1)) / 2,
    v (i + 1) - musclSlope φ (v i) (v (i + 1)) (v (i + 2)) / 2)

/-- The MUSCL flux at the interface `i + 1/2`: the numerical flux `F` of the two states. -/
noncomputable def musclFlux (φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  F (musclStates φ v i).1 (musclStates φ v i).2

end SciLean.Theory.FinDiff
