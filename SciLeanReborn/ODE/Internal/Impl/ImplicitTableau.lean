module

public import SciLeanReborn.Basic

/-!
# ODE: coefficient tables of the implicit methods

Diagonally implicit tableaus of the named one-step implicit methods as plain tensors;
`ImplicitMethod.tableau?` (in `SciLeanReborn/ODE/Implicit.lean`, which imports this file)
assembles them into `ImplicitTableau`s. Data only: it imports just `SciLeanReborn.Basic`.

Rational coefficients are quotients of integer literals, as in `Impl/Tableau.lean`; the SDIRK2
`γ = 1 - 1/√2` is computed by `ROps.sqrt` (exact at `ℝ`, correctly rounded square root at
`Float`). The Kennedy–Carpenter ESDIRK coefficients are `sorry` until the plan's Phase 4 types them
from the paper's tables and cross-checks them against their order conditions.
-/

@[expose] public section

namespace SciLeanReborn.Impl.ODE

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-! ### θ-method, as a two-stage ESDIRK -/

/-- θ-method, matrix `a = [[0, 0], [1 - θ, θ]]`: an explicit first stage at `t`, then
`M z₁ = h ((1 - θ) f t x + θ f (t + h) (x + z₁))`. Stiffly accurate (`b` is the last row). -/
def thetaA (θ : R) : R^[2, 2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[0, 0], [1 - θ, θ]]

/-- θ-method, weights `b = (1 - θ, θ)`. -/
def thetaB (θ : R) : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1 - θ, θ]

/-- θ-method, nodes `c = (0, 1)`. -/
def thetaC : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[0, 1]

/-! ### Backward Euler -/

/-- Backward Euler, matrix `a = [[1]]`: the single stage `M z₀ = h f (t + h) (x + z₀)`. -/
def backwardEulerA : R^[1, 1] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[1]]

/-- Backward Euler, weights `b = (1)`. -/
def backwardEulerB : R^[1] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1]

/-- Backward Euler, nodes `c = (1)`. -/
def backwardEulerC : R^[1] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1]

/-! ### SDIRK2 -/

/-- The diagonal `γ = 1 - 1/√2 ≈ 0.2928932188` of the two-stage L-stable SDIRK (Alexander 1977;
Hairer–Wanner IV.6; unchecked, from memory): the root of `γ² - 2γ + ½ = 0` in
`(0, 1)`, the order-2 condition `b · c = ½` for the stiffly accurate `b = (1 - γ, γ)`,
`c = (γ, 1)`. -/
def sdirk2Gamma : R := 1 - 1 / ROps.sqrt (2 : R)

/-- SDIRK2, matrix `a = [[γ, 0], [1 - γ, γ]]`. -/
def sdirk2A : R^[2, 2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[[sdirk2Gamma, 0], [1 - sdirk2Gamma, sdirk2Gamma]]

/-- SDIRK2, weights `b = (1 - γ, γ)`, the last row of `a` (stiffly accurate). -/
def sdirk2B : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1 - sdirk2Gamma, sdirk2Gamma]

/-- SDIRK2, nodes `c = (γ, 1)`. -/
def sdirk2C : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[sdirk2Gamma, 1]

/-- SDIRK2, embedded weights `b̂ = (1, 0)`: order 1 (`∑ b̂ᵢ = 1`, `b̂ · c = γ ≠ ½`), so the
estimate is `h ∑ᵢ (bᵢ - b̂ᵢ) kᵢ = γ h (k₁ - k₀) = O(h²)`. Our choice, not from a reference; the
embedded solution is not L-stable (`R̂(∞) = 1 - 1/γ ≈ -2.41`; the only L-stable order-1 weights
are `b` itself), so for stiff components the solver evaluates the estimate as fixed in
`solveImplicit`. Phase 4 may replace it by published weights. -/
def sdirk2BHat : R^[2] :=
  letI : Inhabited R := ⟨0⟩
  ⊞[1, 0]

/-! ### Kennedy–Carpenter ESDIRK3(2)4L[2]SA and ESDIRK4(3)6L[2]SA (Phase 4) -/

/-- ESDIRK3(2)4L[2]SA, matrix `a` (`a₀₀ = 0`, `aᵢᵢ = γ ≈ 0.4358665215` for `i ≥ 1`); typed in
Phase 4 from Kennedy–Carpenter (NASA/TM–2016–219173). -/
def esdirk32A : R^[4, 4] := sorry

/-- ESDIRK3(2)4L[2]SA, weights `b` (the last row of `a`). -/
def esdirk32B : R^[4] := sorry

/-- ESDIRK3(2)4L[2]SA, nodes `c` (`c₀ = 0`, `c₃ = 1`). -/
def esdirk32C : R^[4] := sorry

/-- ESDIRK3(2)4L[2]SA, embedded weights `b̂` (order 2). -/
def esdirk32BHat : R^[4] := sorry

/-- ESDIRK4(3)6L[2]SA, matrix `a` (`a₀₀ = 0`, `aᵢᵢ = γ = 1/4` for `i ≥ 1`); typed in Phase 4 from
Kennedy–Carpenter. -/
def esdirk43A : R^[6, 6] := sorry

/-- ESDIRK4(3)6L[2]SA, weights `b` (the last row of `a`). -/
def esdirk43B : R^[6] := sorry

/-- ESDIRK4(3)6L[2]SA, nodes `c` (`c₀ = 0`, `c₅ = 1`). -/
def esdirk43C : R^[6] := sorry

/-- ESDIRK4(3)6L[2]SA, embedded weights `b̂` (order 3). -/
def esdirk43BHat : R^[6] := sorry

end SciLeanReborn.Impl.ODE
