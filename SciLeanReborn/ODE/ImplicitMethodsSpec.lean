module

public import SciLeanReborn.ODE.Implicit
public import SciLeanReborn.ODE.ImplicitAdapters
public import SciLeanReborn.ODE.Internal.Theory.Implicit
public import SciLeanReborn.ODE.Internal.Theory.ImplicitStability
public import SciLeanReborn.ODE.Internal.Theory.BDF

/-!
# ODE: specification of the implicit methods (one step, tableaus, stability)

The statements about the methods of `SciLeanReborn.ODE.Implicit` at `ℝ` (where `machinePrec = 0`),
over the Mathlib-only definitions of `ODE/Internal/Theory`; the statements about the solvers are in
`SciLeanReborn.ODE.ImplicitSpec`. In Phase 1 of the stiff ODE plan the proofs are `sorry`, except
that of the `Proof: hard` BDF2 zero stability, which is a one-line delegation to a `sorry` of the
Theory file.

* *One step.* The tableaus of `backwardEuler`, `crankNicolson`, `theta θ` and `sdirk2` give, for an
  injective mass operator, exactly the closed-form step relations (`IsThetaStep` and the SDIRK
  stage equations); and `stepImplicit` with the exact dense oracle on a linear problem satisfies
  the θ relation.
* *Tableaus.* Order conditions (`HasOrder`, `HasEmbeddedOrder`) and stiff accuracy
  (`IsStifflyAccurate`) of the named tableaus.
* *Stability.* Closed forms of the stability function, `R(∞) = 0` for the L-stable methods, and
  `|R(∞)|` for Crank–Nicolson and the θ-method.
* *BDF2.* Zero stability for step ratios below `1 + √2`.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean SciLeanReborn.Theory.ODE Filter Topology

/-! ### The real data of a method's tableau -/

/-- The matrix `aᵢⱼ` of the tableau of `m` (`0` if `m` has none, i.e. for `bdf`). -/
noncomputable def ImplicitMethod.aR (m : ImplicitMethod ℝ) : Fin m.stages → Fin m.stages → ℝ :=
  fun i j => (m.tableau?.map fun tab => tab.a[i, j]).getD 0

/-- The weights `bᵢ` of the tableau of `m`. -/
noncomputable def ImplicitMethod.bR (m : ImplicitMethod ℝ) : Fin m.stages → ℝ :=
  fun i => (m.tableau?.map fun tab => tab.b[i]).getD 0

/-- The nodes `cᵢ` of the tableau of `m`. -/
noncomputable def ImplicitMethod.cR (m : ImplicitMethod ℝ) : Fin m.stages → ℝ :=
  fun i => (m.tableau?.map fun tab => tab.c[i]).getD 0

/-- The embedded weights `b̂ᵢ` of the tableau of `m` (`0` if there are none). -/
noncomputable def ImplicitMethod.bHatR (m : ImplicitMethod ℝ) : Fin m.stages → ℝ :=
  fun i => ((m.tableau?.bind fun tab => tab.bHat).map fun bh => bh[i]).getD 0

/-- The diagonal `γ = 1 - 1/√2` of SDIRK2. -/
noncomputable def sdirk2Gamma : ℝ := 1 - 1 / Real.sqrt 2

section Step

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ### One-step formulas: the tableaus give the closed-form relations -/

/-- Backward Euler: for an injective `M`, `y` is a step of the tableau iff
`M (y - x) = h f (t + h) y`.
Proof: routine (the single stage is `y - x`, as `b = (1)` is the last row of `a = [[1]]`). -/
theorem backwardEuler_step (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M (ImplicitMethod.backwardEuler.aR) (ImplicitMethod.backwardEuler.bR)
      (ImplicitMethod.backwardEuler.cR) f t h x y ↔ M (y - x) = h • f (t + h) y := by
  sorry

/-- The θ-method: for an injective `M`, `y` is a step of the tableau of `theta θ` iff
`IsThetaStep M θ f t h x y`, `M (y - x) = h (θ f (t + h) y + (1 - θ) f t x)`.
Proof: routine (stage `0` is `0` since `a₀₀ = 0` and `z₁ = y - x` by stiff accuracy). -/
theorem theta_step (θ : ℝ) (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR
      (ImplicitMethod.theta θ).cR f t h x y ↔ IsThetaStep M θ f t h x y := by
  sorry

/-- Crank–Nicolson: for an injective `M`, `y` is a step iff the trapezoidal rule
`M (y - x) = (h / 2) (f t x + f (t + h) y)` holds.
Proof: routine (`theta_step` at `θ = ½`). -/
theorem crankNicolson_step (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M ImplicitMethod.crankNicolson.aR ImplicitMethod.crankNicolson.bR
      ImplicitMethod.crankNicolson.cR f t h x y ↔
      M (y - x) = (h / 2) • (f t x + f (t + h) y) := by
  sorry

/-- SDIRK2: for an injective `M`, `y` is a step iff there is an intermediate value `y₁` with the
two stage equations with `γ = 1 - 1/√2`: `M (y₁ - x) = h γ f (t + γ h) y₁` and
`M (y - x) = h ((1 - γ) f (t + γ h) y₁ + γ f (t + h) y)`.
Proof: routine (stiff accuracy: `y = x + z₁`). -/
theorem sdirk2_step (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR ImplicitMethod.sdirk2.cR
      f t h x y ↔
      ∃ y₁, M (y₁ - x) = (h * sdirk2Gamma) • f (t + sdirk2Gamma * h) y₁ ∧
        M (y - x) = h • ((1 - sdirk2Gamma) • f (t + sdirk2Gamma * h) y₁ +
          sdirk2Gamma • f (t + h) y) := by
  sorry

/-- `stepImplicit` with an exact oracle on a linear problem satisfies the θ relation exactly,
because one simplified-Newton iteration is exact. Let `f t x = A x + g t`, `M` the operator of the
matrix `Mmat`, and the dense oracle `StageSolver.dense` get the exact Jacobian and the mass
operator `mass` (in place, `mass v dst = Mmat v`, so the oracle's `M` is `M`). The dense oracle
works on the flat components of the state (gap N25: the Jacobian is typed by the flat length, here
`nI * 1`), so its Jacobian is the flat matrix `Af`, related to `A` by
`A v = Af v` on the flat vectors `HasFlatRepr.toVector`, read as the tensors of `ℝ^[nI * 1]`
(`hAf`). Let `Mmat - h θ A` be invertible and `θ ≠ 0`, `2 ≤ cfg.kmax`. Then the step succeeds and
the new point `res.x` at `res.t = t + h` is a θ step: `IsThetaStep M θ f t h x res.x`.
Proof: routine (the second Newton increment is `0`, which passes the rounding test of the
iteration, so the stage is the solution of the linear stage equation; `LU.solve` is exact at `ℝ`;
stiff accuracy gives `x₁ = x + z₁`). -/
theorem stepImplicit_theta_linear (Amat Mmat : ℝ^[I, I]) (Af : ℝ^[nI * 1, nI * 1])
    (hAf : ∀ v : ℝ^[I], (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) (Amat *ᵥ v)) :
      ℝ^[nI * 1]) = Af *ᵥ (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) v) : ℝ^[nI * 1]))
    (g : ℝ → ℝ^[I]) (θ t h eta : ℝ)
    (x : ℝ^[I]) (cfg : ImplicitConfig ℝ) (f : ℝ → ℝ^[I] → ℝ^[I])
    (hf : ∀ t x, f t x = Amat *ᵥ x + g t) (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : ∀ v, M v = Mmat *ᵥ v)
    (mass : ℝ^[I] → ℝ^[I] → ℝ^[I]) (hmass : ∀ v dst, mass v dst = M v)
    (hθ : θ ≠ 0) (hk : 2 ≤ cfg.kmax)
    (hW : IsUnit (Tensor.matrixEquiv (K := ℝ) Mmat - (h * θ) • Tensor.matrixEquiv (K := ℝ) Amat)) :
    let res := (stepImplicit f t h x (.theta θ) (StageSolver.dense (fun _ _ => Af) mass) cfg eta).1
    res.status = .success ∧ res.t = t + h ∧ IsThetaStep M θ f t h x res.x := by
  sorry

end Step

/-! ### Order conditions and stiff accuracy of the tableaus -/

/-- The nodes of every named one-step tableau are the row sums of `a`, `cᵢ = ∑ⱼ aᵢⱼ`, which
`HasOrder` uses in place of `c`.
Proof: routine (the θ, backward Euler and SDIRK2 tableaus by computation; the ESDIRKs from their
coefficients in Phase 4). -/
theorem tableau_rowSum (m : ImplicitMethod ℝ) (hb : m.isBDF = false)
    (hc : ∀ (s : ℕ) (tab : ImplicitTableau ℝ s) (p : ℕ), m ≠ .customDIRK tab p) (i : Fin m.stages) :
    m.cR i = rowSum m.aR i := by
  sorry

/-- Backward Euler has order 1: `∑ bᵢ = 1`. Proof: routine (computation). -/
theorem backwardEuler_order : HasOrder ImplicitMethod.backwardEuler.aR
    ImplicitMethod.backwardEuler.bR 1 := by
  sorry

/-- The θ-method has order 1 for every `θ`. Proof: routine (`b = (1 - θ, θ)`). -/
theorem theta_order (θ : ℝ) :
    HasOrder (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR 1 := by
  sorry

/-- The θ-method has order 2 iff `θ = ½`. Proof: routine (`∑ bᵢ cᵢ = θ`). -/
theorem theta_order_two_iff (θ : ℝ) :
    HasOrder (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR 2 ↔ θ = 1 / 2 := by
  sorry

/-- Crank–Nicolson has order 2. Proof: routine (computation). -/
theorem crankNicolson_order : HasOrder ImplicitMethod.crankNicolson.aR
    ImplicitMethod.crankNicolson.bR 2 := by
  sorry

/-- SDIRK2 has order 2 (and not 3). Proof: routine (`γ² - 2γ + ½ = 0` for `γ = 1 - 1/√2`). -/
theorem sdirk2_order : HasOrder ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR 2 ∧
    ¬ HasOrder ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR 3 := by
  sorry

/-- ESDIRK3(2)4L[2]SA has order 3. Proof: routine once the coefficients are typed (Phase 4;
the order conditions of order 1 to 3, computation in `ℚ(√…)` or by `norm_num`). -/
theorem esdirk32_order : HasOrder ImplicitMethod.esdirk32.aR ImplicitMethod.esdirk32.bR 3 := by
  sorry

/-- ESDIRK4(3)6L[2]SA has order 4. Proof: routine once the coefficients are typed (Phase 4;
the eight conditions of order up to 4, rational coefficients). -/
theorem esdirk43_order : HasOrder ImplicitMethod.esdirk43.aR ImplicitMethod.esdirk43.bR 4 := by
  sorry

/-- The embedded weights of SDIRK2 have order 1. Proof: routine (`∑ b̂ᵢ = 1`). -/
theorem sdirk2_embedded_order : HasEmbeddedOrder ImplicitMethod.sdirk2.aR
    ImplicitMethod.sdirk2.bHatR 1 := by
  sorry

/-- The embedded weights of ESDIRK3(2)4L[2]SA have order 2. Proof: routine (Phase 4). -/
theorem esdirk32_embedded_order : HasEmbeddedOrder ImplicitMethod.esdirk32.aR
    ImplicitMethod.esdirk32.bHatR 2 := by
  sorry

/-- The embedded weights of ESDIRK4(3)6L[2]SA have order 3. Proof: routine (Phase 4). -/
theorem esdirk43_embedded_order : HasEmbeddedOrder ImplicitMethod.esdirk43.aR
    ImplicitMethod.esdirk43.bHatR 3 := by
  sorry

/-- Backward Euler is stiffly accurate. Proof: routine (`b = (1)` is the last row of `a`). -/
theorem backwardEuler_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.backwardEuler.aR ImplicitMethod.backwardEuler.bR := by
  sorry

/-- The θ family is stiffly accurate. Proof: routine (`b = (1 - θ, θ)` is the last row of `a`). -/
theorem theta_stifflyAccurate (θ : ℝ) :
    IsStifflyAccurate (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR := by
  sorry

/-- Crank–Nicolson is stiffly accurate. Proof: routine. -/
theorem crankNicolson_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.crankNicolson.aR ImplicitMethod.crankNicolson.bR := by
  sorry

/-- SDIRK2 is stiffly accurate. Proof: routine (`b = (1 - γ, γ)` is the last row of `a`). -/
theorem sdirk2_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR := by
  sorry

/-- ESDIRK3(2)4L[2]SA is stiffly accurate. Proof: routine once typed (Phase 4). -/
theorem esdirk32_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.esdirk32.aR ImplicitMethod.esdirk32.bR := by
  sorry

/-- ESDIRK4(3)6L[2]SA is stiffly accurate. Proof: routine once typed (Phase 4). -/
theorem esdirk43_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.esdirk43.aR ImplicitMethod.esdirk43.bR := by
  sorry

/-! ### Stability functions -/

/-- Backward Euler: `R(z) = 1 / (1 - z)` for `z ≠ 1`.
Proof: routine (`1 + z / (1 - z)`). -/
theorem backwardEuler_stability (z : ℂ) (hz : z ≠ 1) :
    stabilityFunction (Matrix.of ImplicitMethod.backwardEuler.aR)
        ImplicitMethod.backwardEuler.bR z = 1 / (1 - z) := by
  sorry

/-- Crank–Nicolson: `R(z) = (1 + z / 2) / (1 - z / 2)` for `z ≠ 2`.
Proof: routine (`theta_stability` at `θ = ½`). -/
theorem crankNicolson_stability (z : ℂ) (hz : z ≠ 2) :
    stabilityFunction (Matrix.of ImplicitMethod.crankNicolson.aR)
        ImplicitMethod.crankNicolson.bR z = (1 + z / 2) / (1 - z / 2) := by
  sorry

/-- The θ-method: the stability function of the tableau is `thetaStability θ` away from the pole
`θ z = 1`. Proof: routine (the inverse of `1 - z A` for `A = [[0, 0], [1 - θ, θ]]`). -/
theorem theta_stability (θ : ℝ) (z : ℂ) (hz : (θ : ℂ) * z ≠ 1) :
    stabilityFunction (Matrix.of (ImplicitMethod.theta θ).aR) (ImplicitMethod.theta θ).bR z =
      thetaStability θ z := by
  sorry

/-- SDIRK2: `R(z) = (1 + (1 - 2γ) z) / (1 - γ z) ^ 2` away from the pole `γ z = 1`.
Proof: routine (the inverse of the lower triangular `1 - z A`). -/
theorem sdirk2_stability (z : ℂ) (hz : (sdirk2Gamma : ℂ) * z ≠ 1) :
    stabilityFunction (Matrix.of ImplicitMethod.sdirk2.aR) ImplicitMethod.sdirk2.bR z =
      (1 + (1 - 2 * sdirk2Gamma) * z) / (1 - sdirk2Gamma * z) ^ 2 := by
  sorry

/-- Backward Euler is L-stable at infinity: `R(z) → 0` as `z → ∞` in `ℂ`.
Proof: routine (`backwardEuler_stability`: `|R(z)| = 1 / |1 - z|`). -/
theorem backwardEuler_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.backwardEuler.aR)
      ImplicitMethod.backwardEuler.bR) (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- SDIRK2 is L-stable at infinity: `R(z) → 0`. Proof: routine (`sdirk2_stability`: the numerator
has degree 1 and the denominator degree 2). -/
theorem sdirk2_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.sdirk2.aR) ImplicitMethod.sdirk2.bR)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- ESDIRK3(2)4L[2]SA is L-stable at infinity: `R(z) → 0`. Proof: routine once typed (Phase 4:
stiff accuracy and an invertible implicit block give `R(∞) = 1 - bᵀ A⁻¹ 𝟙 = 0`, with
`A⁻¹` of the implicit block and the explicit first stage). -/
theorem esdirk32_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.esdirk32.aR) ImplicitMethod.esdirk32.bR)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- ESDIRK4(3)6L[2]SA is L-stable at infinity: `R(z) → 0`. Proof: routine once typed (Phase 4,
as `esdirk32_lstable`). -/
theorem esdirk43_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.esdirk43.aR) ImplicitMethod.esdirk43.bR)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- Crank–Nicolson is not damped at infinity: `R(z) → -1`, so `|R(z)| → 1`, as `z → ∞`.
Proof: routine (`crankNicolson_stability`: `(1 + z/2) / (1 - z/2) → -1`). -/
theorem crankNicolson_tendsto :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.crankNicolson.aR)
      ImplicitMethod.crankNicolson.bR) (Bornology.cobounded ℂ) (𝓝 (-1)) ∧
    Tendsto (fun z => ‖stabilityFunction (Matrix.of ImplicitMethod.crankNicolson.aR)
      ImplicitMethod.crankNicolson.bR z‖) (Bornology.cobounded ℂ) (𝓝 1) := by
  sorry

/-- The θ-method at infinity, `0 < θ ≤ 1`: `|R(z)| → (1 - θ) / θ`, which is `< 1` exactly when
`θ > ½`. Proof: routine (`R(z) = (1 + (1 - θ) z) / (1 - θ z) → -(1 - θ)/θ`). -/
theorem theta_abs_tendsto (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Tendsto (fun z => ‖thetaStability θ z‖) (Bornology.cobounded ℂ) (𝓝 ((1 - θ) / θ)) ∧
      ((1 - θ) / θ < 1 ↔ 1 / 2 < θ) := by
  sorry

/-! ### BDF2 zero stability -/

/-- Variable-step BDF2 is zero stable for every step-ratio bound `ωmax < 1 + √2` (Grigorieff): one
constant bounds the solutions of the homogeneous recurrence for all ratio sequences in
`(0, ωmax]`. The solver's `cfg.maxStepRatio` (default `2`) is such a bound.
Proof: hard (`Theory.ODE.bdf2_zeroStable`). -/
theorem bdf2_zeroStable (ωmax : ℝ) (h : ωmax < 1 + Real.sqrt 2) : BDF2ZeroStable ωmax :=
  Theory.ODE.bdf2_zeroStable ωmax h

end SciLeanReborn.ODE
