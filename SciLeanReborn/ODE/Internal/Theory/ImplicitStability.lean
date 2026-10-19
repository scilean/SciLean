module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theory: stability functions of the implicit methods

The stability function `R(z)` of a Runge–Kutta method: one step for the Dahlquist test equation
`x' = λ x` with `z = h λ` is `x₁ = R(z) x₀` (Hairer–Wanner IV.3, (3.2)–(3.3); unchecked, from
memory). A method is A-stable if `|R(z)| ≤ 1` for `Re z ≤ 0` and L-stable if moreover
`R(z) → 0` as `z → ∞` (Hairer–Wanner IV.3). Definitions only; the limits (`R(∞) = 0` for the
L-stable methods, `|R(∞)| = 1` for Crank–Nicolson) are statements of `ODE.ImplicitSpec`. Mathlib
only: no NumLean.

* `stabilityFunction`: `R(z) = 1 + z bᵀ (1 - z A)⁻¹ 𝟙` with Mathlib matrices over `ℂ`.
* `thetaStability`: the θ-method's `R(z) = (1 + (1 - θ) z) / (1 - θ z)`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.ODE

open Matrix

variable {s : ℕ}

/-- The stability function `R(z) = 1 + z bᵀ (1 - z A)⁻¹ 𝟙` of the tableau `(A, b)` at `z : ℂ`
(Hairer–Wanner IV.3 (3.2); unchecked), with the Mathlib inverse (`0` where `1 - z A` is singular,
i.e. at the poles `z = 1/aᵢᵢ` of a DIRK). For a DIRK it is a rational function with denominator
`∏ᵢ (1 - aᵢᵢ z)`. -/
noncomputable def stabilityFunction (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (z : ℂ) : ℂ :=
  1 + z * ((fun i => (b i : ℂ)) ⬝ᵥ ((1 - z • A.map (fun x : ℝ => (x : ℂ)))⁻¹ *ᵥ fun _ => 1))

/-- The stability function of the θ-method, `R(z) = (1 + (1 - θ) z) / (1 - θ z)`; it equals
`stabilityFunction` of the two-stage tableau `c = (0, 1)`, `a = [[0, 0], [1 - θ, θ]]`,
`b = (1 - θ, θ)` away from the pole `z = 1/θ`. `R(∞) = -(1 - θ)/θ`: `0` for backward Euler,
`-1` for Crank–Nicolson. -/
noncomputable def thetaStability (θ : ℝ) (z : ℂ) : ℂ :=
  (1 + (1 - θ) * z) / (1 - θ * z)

end SciLeanReborn.Theory.ODE
