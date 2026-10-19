module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Real.Sqrt

/-!
# Theory: the variable-step BDF2 formula

With `hₙ = tₙ₊₁ - tₙ` and the step ratio `ω = hₙ / hₙ₋₁`, the variable-step BDF2 formula for
`M y' = f t y` is
`M ((1 + 2ω)/(1 + ω) yₙ₊₁ - (1 + ω) yₙ + ω²/(1 + ω) yₙ₋₁) = hₙ f tₙ₊₁ yₙ₊₁`
(Hairer–Nørsett–Wanner III.5, variable-step BDF; Hairer–Wanner V; unchecked, from memory). It is
derived by differentiating the quadratic through `(tₙ₋₁, yₙ₋₁)`, `(tₙ, yₙ)`, `(tₙ₊₁, yₙ₊₁)` at
`tₙ₊₁`: multiplied by `hₙ`, the derivative is `α₀ yₙ₊₁ + α₁ yₙ + α₂ yₙ₋₁` with the coefficients
below, which sum to `0` and reduce to `3/2, -2, 1/2` at `ω = 1`. Its zero stability for ratios
`ω ≤ ωmax < 1 + √2` is Grigorieff's theorem (a statement of `ODE.ImplicitSpec`). Definitions only.
Mathlib only: no NumLean.

* `bdf2Alpha0`, `bdf2Alpha1`, `bdf2Alpha2`: the coefficients.
* `IsBDF2Step`: the step relation in mass-matrix form.
* `IsBDF2Homogeneous`: the homogeneous scalar recurrence for a ratio sequence.
* `BDF2ZeroStable`: zero stability for ratios in `(0, ωmax]`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient `(1 + 2ω)/(1 + ω)` of `yₙ₊₁` in the variable-step BDF2 formula. -/
noncomputable def bdf2Alpha0 (ω : ℝ) : ℝ := (1 + 2 * ω) / (1 + ω)

/-- The coefficient `-(1 + ω)` of `yₙ` in the variable-step BDF2 formula. -/
def bdf2Alpha1 (ω : ℝ) : ℝ := -(1 + ω)

/-- The coefficient `ω²/(1 + ω)` of `yₙ₋₁` in the variable-step BDF2 formula. -/
noncomputable def bdf2Alpha2 (ω : ℝ) : ℝ := ω ^ 2 / (1 + ω)

/-- The variable-step BDF2 step relation in mass-matrix form: from `yₙ₋₁ = yp` at `tₙ - hₙ / ω`
and `yₙ = y` at `t = tₙ`, the step `yₙ₊₁ = y'` with step `h = hₙ` and ratio `ω = hₙ / hₙ₋₁`
satisfies `M (α₀ y' + α₁ y + α₂ yp) = h • f (t + h) y'`. With `z = y' - y` it is the stage
`M z = γ h f (t + h) (y + z) + ω²/(1 + 2ω) M (y - yp)`, `γ = (1 + ω)/(1 + 2ω)`, of the solvers. -/
def IsBDF2Step (M : E →L[ℝ] E) (f : ℝ → E → E) (t h ω : ℝ) (yp y y' : E) : Prop :=
  M (bdf2Alpha0 ω • y' + bdf2Alpha1 ω • y + bdf2Alpha2 ω • yp) = h • f (t + h) y'

/-- The homogeneous BDF2 recurrence (`f = 0`, `M = 1`, scalar) for the ratio sequence `ω`: the
step from `y n`, `y (n + 1)` to `y (n + 2)` has ratio `ω n`,
`α₀(ωₙ) yₙ₊₂ + α₁(ωₙ) yₙ₊₁ + α₂(ωₙ) yₙ = 0`. Constants are solutions (the coefficients sum to
`0`); zero stability asks that every solution stays bounded. -/
def IsBDF2Homogeneous (ω : ℕ → ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ n, bdf2Alpha0 (ω n) * y (n + 2) + bdf2Alpha1 (ω n) * y (n + 1) + bdf2Alpha2 (ω n) * y n = 0

/-- Zero stability of variable-step BDF2 for ratios in `(0, ωmax]`: one constant `C` bounds every
solution of the homogeneous recurrence for every ratio sequence with `0 < ωₙ ≤ ωmax`,
`|yₙ| ≤ C · max |y₀| |y₁|`. It holds for `ωmax < 1 + √2` (Grigorieff; unchecked) and fails for
larger `ωmax`. -/
def BDF2ZeroStable (ωmax : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ω : ℕ → ℝ, (∀ n, 0 < ω n ∧ ω n ≤ ωmax) →
    ∀ y : ℕ → ℝ, IsBDF2Homogeneous ω y → ∀ n, |y n| ≤ C * max |y 0| |y 1|

/-- Grigorieff's theorem: variable-step BDF2 is zero stable for step ratios up to any
`ωmax < 1 + √2`. Together with `bdf2Alpha0`–`bdf2Alpha2` this is the stability half of the
convergence of BDF2 for variable steps (Grigorieff 1983, *Stability of multistep methods on
variable grids*, Numer. Math. 42; unchecked, from memory); the bound `1 + √2` is sharp.
Proof: hard (the characteristic polynomial `α₀ ζ² + α₁ ζ + α₂ = 0` has the roots `1` and
`ω²/(1 + 2ω)`, which is `< 1` iff `ω² < 1 + 2ω` iff `ω < 1 + √2`; for a ratio sequence the
product of the companion matrices is bounded by a weighted-norm argument with a norm that depends
on `ωmax`). -/
theorem bdf2_zeroStable (ωmax : ℝ) (h : ωmax < 1 + Real.sqrt 2) : BDF2ZeroStable ωmax := by
  sorry

end SciLeanReborn.Theory.ODE
