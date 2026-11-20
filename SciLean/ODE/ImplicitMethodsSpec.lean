module

public import SciLean.ODE.Implicit
public import SciLean.ODE.ImplicitAdapters
public import SciLean.ODE.Internal.Theory.Implicit
public import SciLean.ODE.Internal.Theory.ImplicitStability
public import SciLean.ODE.Internal.Theory.BDF

/-!
# ODE: guarantees of the implicit methods

What the methods of `SciLean.ODE.ImplicitMethod` are meant to satisfy, at `ℝ`: their one-step
formulas, order, stiff accuracy and stability. None of these are proved yet, and the statements
about `esdirk32` and `esdirk43` also wait for their coefficients. The statements about the
solvers are in `SciLean.ODE.ImplicitSpec`.

* **One step:** `backwardEuler_step`, `theta_step`, `crankNicolson_step`, `sdirk2_step`,
  `stepImplicit_theta_linear`.
* **Order:** `tableau_rowSum`, `backwardEuler_order`, `theta_order`, `theta_order_two_iff`,
  `crankNicolson_order`, `sdirk2_order`, `esdirk32_order`, `esdirk43_order`, and the embedded
  orders `sdirk2_embedded_order`, `esdirk32_embedded_order`, `esdirk43_embedded_order`.
* **Stiff accuracy:** `backwardEuler_stifflyAccurate`, `theta_stifflyAccurate`,
  `crankNicolson_stifflyAccurate`, `sdirk2_stifflyAccurate`, `esdirk32_stifflyAccurate`,
  `esdirk43_stifflyAccurate`.
* **Stability functions:** `backwardEuler_stability`, `crankNicolson_stability`,
  `theta_stability`, `sdirk2_stability`.
* **Behaviour at infinity:** `backwardEuler_lstable`, `sdirk2_lstable`, `esdirk32_lstable`,
  `esdirk43_lstable`, `crankNicolson_tendsto`, `theta_abs_tendsto`.
* **BDF2:** `bdf2_zeroStable`.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean SciLean.Theory.ODE Filter Topology

/-!
### The tableau of a method, as real functions
-/

/-- The coefficients $a_{ij}$ of the tableau of `m`; `0` for `bdf`, which has none. -/
noncomputable def ImplicitMethod.aR (m : ImplicitMethod ℝ) : Fin m.stages → Fin m.stages → ℝ :=
  fun i j => (m.tableau?.map fun tab => tab.a[i, j]).getD 0

/-- The weights $b_i$ of the tableau of `m`. -/
noncomputable def ImplicitMethod.bR (m : ImplicitMethod ℝ) : Fin m.stages → ℝ :=
  fun i => (m.tableau?.map fun tab => tab.b[i]).getD 0

/-- The nodes $c_i$ of the tableau of `m`. -/
noncomputable def ImplicitMethod.cR (m : ImplicitMethod ℝ) : Fin m.stages → ℝ :=
  fun i => (m.tableau?.map fun tab => tab.c[i]).getD 0

/-- The embedded weights $b̂_i$ of the tableau of `m`; `0` if there are none. -/
noncomputable def ImplicitMethod.bHatR (m : ImplicitMethod ℝ) : Fin m.stages → ℝ :=
  fun i => ((m.tableau?.bind fun tab => tab.bHat).map fun bh => bh[i]).getD 0

/-- The diagonal $γ = 1 - 1/√2$ of `sdirk2`. -/
noncomputable def sdirk2Gamma : ℝ := 1 - 1 / Real.sqrt 2

section Step

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-!
### One-step formulas
-/

/-- Backward Euler: for an injective $M$, `y` is a step of the tableau exactly when
$M (y - x) = h f(t + h, y)$.

Not proved yet. -/
-- The single stage is y - x, as b = (1) is the last row of a = [[1]].
theorem backwardEuler_step (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M (ImplicitMethod.backwardEuler.aR) (ImplicitMethod.backwardEuler.bR)
      (ImplicitMethod.backwardEuler.cR) f t h x y ↔ M (y - x) = h • f (t + h) y := by
  sorry

/-- The θ-method: for an injective $M$, `y` is a step of the tableau exactly when
$M (y - x) = h (θ f(t + h, y) + (1 - θ) f(t, x))$.

Not proved yet. -/
-- Stage 0 is 0 since a₀₀ = 0, and z₁ = y - x by stiff accuracy.
theorem theta_step (θ : ℝ) (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR
      (ImplicitMethod.theta θ).cR f t h x y ↔ IsThetaStep M θ f t h x y := by
  sorry

/-- Crank–Nicolson: for an injective $M$, `y` is a step exactly when the trapezoidal rule
$M (y - x) = (h/2) (f(t, x) + f(t + h, y))$ holds.

Not proved yet. -/
-- `theta_step` at θ = ½.
theorem crankNicolson_step (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M ImplicitMethod.crankNicolson.aR ImplicitMethod.crankNicolson.bR
      ImplicitMethod.crankNicolson.cR f t h x y ↔
      M (y - x) = (h / 2) • (f t x + f (t + h) y) := by
  sorry

/-- `sdirk2`: for an injective $M$, `y` is a step exactly when some intermediate value $y_1$
satisfies the two stage equations $M (y_1 - x) = h γ f(t + γ h, y_1)$ and
$M (y - x) = h ((1 - γ) f(t + γ h, y_1) + γ f(t + h, y))$, with $γ = 1 - 1/√2$.

Not proved yet. -/
-- Stiff accuracy: y = x + z₁.
theorem sdirk2_step (M : ℝ^[I] →L[ℝ] ℝ^[I]) (hM : Function.Injective M)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x y : ℝ^[I]) :
    IsDIRKStep M ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR ImplicitMethod.sdirk2.cR
      f t h x y ↔
      ∃ y₁, M (y₁ - x) = (h * sdirk2Gamma) • f (t + sdirk2Gamma * h) y₁ ∧
        M (y - x) = h • ((1 - sdirk2Gamma) • f (t + sdirk2Gamma * h) y₁ +
          sdirk2Gamma • f (t + h) y) := by
  sorry

/-- On a linear problem with an exact stage solver, `SciLean.ODE.stepImplicit` computes the θ
step exactly, because one simplified Newton iteration is exact.

The conditions: $f(t, x) = A x + g(t)$ with the matrix `Amat`, the stage solver is
`SciLean.ODE.StageSolver.dense` with the exact Jacobian `Af` in the flat components (`hAf`) and
the mass matrix `Mmat`, `Mmat - h θ A` is invertible, $θ ≠ 0$, and `2 ≤ cfg.kmax`. Then the step
succeeds, the new time is `t + h`, and the new state satisfies the θ relation.

Not proved yet. -/
-- The second Newton increment is 0, which passes the rounding test of the iteration, so the
-- stage solves the linear stage equation; `LU.solve` is exact at ℝ; stiff accuracy gives x₁ = x
-- + z₁.
theorem stepImplicit_theta_linear [Fintype I] [DecidableEq I] (Amat Mmat : ℝ^[I, I]) (Af : ℝ^[nI, nI])
    (hAf : ∀ v : ℝ^[I], (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) (Amat *ᵥ v)) :
      ℝ^[nI]) = Af *ᵥ (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) v) : ℝ^[nI]))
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

/-!
### Order and stiff accuracy
-/

/-- The nodes of every named one-step tableau are the row sums of its coefficients,
$c_i = ∑_j a_{ij}$.

Not proved yet. -/
-- The θ, backward Euler and SDIRK2 tableaus by computation; the ESDIRKs from their coefficients.
theorem tableau_rowSum (m : ImplicitMethod ℝ) (hb : m.isBDF = false)
    (hc : ∀ (s : ℕ) (tab : ImplicitTableau ℝ s) (p : ℕ), m ≠ .customDIRK tab p) (i : Fin m.stages) :
    m.cR i = rowSum m.aR i := by
  sorry

/-- Backward Euler satisfies the order conditions of order 1.

Not proved yet. -/
theorem backwardEuler_order : HasOrder ImplicitMethod.backwardEuler.aR
    ImplicitMethod.backwardEuler.bR 1 := by
  sorry

/-- The θ-method satisfies the order conditions of order 1 for every θ.

Not proved yet. -/
theorem theta_order (θ : ℝ) :
    HasOrder (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR 1 := by
  sorry

/-- The θ-method satisfies the order conditions of order 2 exactly when $θ = ½$.

Not proved yet. -/
-- ∑ bᵢ cᵢ = θ.
theorem theta_order_two_iff (θ : ℝ) :
    HasOrder (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR 2 ↔ θ = 1 / 2 := by
  sorry

/-- Crank–Nicolson satisfies the order conditions of order 2.

Not proved yet. -/
theorem crankNicolson_order : HasOrder ImplicitMethod.crankNicolson.aR
    ImplicitMethod.crankNicolson.bR 2 := by
  sorry

/-- `sdirk2` satisfies the order conditions of order 2 but not of order 3.

Not proved yet. -/
-- γ² - 2γ + ½ = 0 for γ = 1 - 1/√2.
theorem sdirk2_order : HasOrder ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR 2 ∧
    ¬ HasOrder ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR 3 := by
  sorry

/-- `esdirk32` satisfies the order conditions of order 3.

Not proved yet. -/
-- The order conditions of order 1 to 3, by computation in ℚ(√…) or `norm_num`, once the
-- coefficients exist.
theorem esdirk32_order : HasOrder ImplicitMethod.esdirk32.aR ImplicitMethod.esdirk32.bR 3 := by
  sorry

/-- `esdirk43` satisfies the order conditions of order 4.

Not proved yet. -/
-- The eight conditions of order up to 4, with rational coefficients, once the coefficients
-- exist.
theorem esdirk43_order : HasOrder ImplicitMethod.esdirk43.aR ImplicitMethod.esdirk43.bR 4 := by
  sorry

/-- The embedded weights of `sdirk2` have order 1.

Not proved yet. -/
theorem sdirk2_embedded_order : HasEmbeddedOrder ImplicitMethod.sdirk2.aR
    ImplicitMethod.sdirk2.bHatR 1 := by
  sorry

/-- The embedded weights of `esdirk32` have order 2.

Not proved yet. -/
theorem esdirk32_embedded_order : HasEmbeddedOrder ImplicitMethod.esdirk32.aR
    ImplicitMethod.esdirk32.bHatR 2 := by
  sorry

/-- The embedded weights of `esdirk43` have order 3.

Not proved yet. -/
theorem esdirk43_embedded_order : HasEmbeddedOrder ImplicitMethod.esdirk43.aR
    ImplicitMethod.esdirk43.bHatR 3 := by
  sorry

/-- Backward Euler is stiffly accurate: its weights are the last row of its coefficients.

Not proved yet. -/
theorem backwardEuler_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.backwardEuler.aR ImplicitMethod.backwardEuler.bR := by
  sorry

/-- The θ-method is stiffly accurate.

Not proved yet. -/
theorem theta_stifflyAccurate (θ : ℝ) :
    IsStifflyAccurate (ImplicitMethod.theta θ).aR (ImplicitMethod.theta θ).bR := by
  sorry

/-- Crank–Nicolson is stiffly accurate.

Not proved yet. -/
theorem crankNicolson_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.crankNicolson.aR ImplicitMethod.crankNicolson.bR := by
  sorry

/-- `sdirk2` is stiffly accurate.

Not proved yet. -/
theorem sdirk2_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.sdirk2.aR ImplicitMethod.sdirk2.bR := by
  sorry

/-- `esdirk32` is stiffly accurate.

Not proved yet. -/
theorem esdirk32_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.esdirk32.aR ImplicitMethod.esdirk32.bR := by
  sorry

/-- `esdirk43` is stiffly accurate.

Not proved yet. -/
theorem esdirk43_stifflyAccurate :
    IsStifflyAccurate ImplicitMethod.esdirk43.aR ImplicitMethod.esdirk43.bR := by
  sorry

/-! ### Stability functions -/

/-- The stability function of backward Euler is $R(z) = 1 / (1 - z)$, for $z ≠ 1$.

Not proved yet. -/
theorem backwardEuler_stability (z : ℂ) (hz : z ≠ 1) :
    stabilityFunction (Matrix.of ImplicitMethod.backwardEuler.aR)
        ImplicitMethod.backwardEuler.bR z = 1 / (1 - z) := by
  sorry

/-- The stability function of Crank–Nicolson is $R(z) = (1 + z/2) / (1 - z/2)$, for $z ≠ 2$.

Not proved yet. -/
-- `theta_stability` at θ = ½.
theorem crankNicolson_stability (z : ℂ) (hz : z ≠ 2) :
    stabilityFunction (Matrix.of ImplicitMethod.crankNicolson.aR)
        ImplicitMethod.crankNicolson.bR z = (1 + z / 2) / (1 - z / 2) := by
  sorry

/-- The stability function of the θ-method is $R(z) = (1 + (1 - θ) z) / (1 - θ z)$, away from the
pole $θ z = 1$.

Not proved yet. -/
-- The inverse of 1 - z A for A = [[0, 0], [1 - θ, θ]].
theorem theta_stability (θ : ℝ) (z : ℂ) (hz : (θ : ℂ) * z ≠ 1) :
    stabilityFunction (Matrix.of (ImplicitMethod.theta θ).aR) (ImplicitMethod.theta θ).bR z =
      thetaStability θ z := by
  sorry

/-- The stability function of `sdirk2` is $R(z) = (1 + (1 - 2γ) z) / (1 - γ z)^2$, away from the
pole $γ z = 1$.

Not proved yet. -/
-- The inverse of the lower triangular 1 - z A.
theorem sdirk2_stability (z : ℂ) (hz : (sdirk2Gamma : ℂ) * z ≠ 1) :
    stabilityFunction (Matrix.of ImplicitMethod.sdirk2.aR) ImplicitMethod.sdirk2.bR z =
      (1 + (1 - 2 * sdirk2Gamma) * z) / (1 - sdirk2Gamma * z) ^ 2 := by
  sorry

/-- Backward Euler damps very stiff modes to nothing: $R(z) → 0$ as $z → ∞$ in ℂ.

Not proved yet. -/
theorem backwardEuler_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.backwardEuler.aR)
      ImplicitMethod.backwardEuler.bR) (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- `sdirk2` damps very stiff modes to nothing: $R(z) → 0$ as $z → ∞$.

Not proved yet. -/
-- By `sdirk2_stability`: the numerator has degree 1 and the denominator degree 2.
theorem sdirk2_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.sdirk2.aR) ImplicitMethod.sdirk2.bR)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- `esdirk32` damps very stiff modes to nothing: $R(z) → 0$ as $z → ∞$.

Not proved yet. -/
-- Stiff accuracy and an invertible implicit block give R(∞) = 1 - bᵀ A⁻¹ 𝟙 = 0, with A⁻¹ of the
-- implicit block and the explicit first stage.
theorem esdirk32_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.esdirk32.aR) ImplicitMethod.esdirk32.bR)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- `esdirk43` damps very stiff modes to nothing: $R(z) → 0$ as $z → ∞$.

Not proved yet. -/
-- As `esdirk32_lstable`.
theorem esdirk43_lstable :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.esdirk43.aR) ImplicitMethod.esdirk43.bR)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- Crank–Nicolson does not damp very stiff modes: $R(z) → -1$, so $|R(z)| → 1$, as $z → ∞$.

Not proved yet. -/
theorem crankNicolson_tendsto :
    Tendsto (stabilityFunction (Matrix.of ImplicitMethod.crankNicolson.aR)
      ImplicitMethod.crankNicolson.bR) (Bornology.cobounded ℂ) (𝓝 (-1)) ∧
    Tendsto (fun z => ‖stabilityFunction (Matrix.of ImplicitMethod.crankNicolson.aR)
      ImplicitMethod.crankNicolson.bR z‖) (Bornology.cobounded ℂ) (𝓝 1) := by
  sorry

/-- The θ-method at infinity, for $0 < θ ≤ 1$: $|R(z)| → (1 - θ) / θ$, which is below `1` exactly
when $θ > ½$.

Not proved yet. -/
theorem theta_abs_tendsto (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Tendsto (fun z => ‖thetaStability θ z‖) (Bornology.cobounded ℂ) (𝓝 ((1 - θ) / θ)) ∧
      ((1 - θ) / θ < 1 ↔ 1 / 2 < θ) := by
  sorry

/-! ### BDF2 zero stability -/

/-- Variable-step BDF2 is zero stable for every step-ratio bound below $1 + √2$ (Grigorieff 1983;
not yet checked against the paper): one constant bounds the solutions of the homogeneous
recurrence for all ratio sequences up to that bound. The default `cfg.maxStepRatio` of `2`
(`SciLean.ODE.ImplicitConfig`) is such a bound.

Not proved yet. -/
-- Proof: hard (`Theory.ODE.bdf2_zeroStable`).
theorem bdf2_zeroStable (ωmax : ℝ) (h : ωmax < 1 + Real.sqrt 2) : BDF2ZeroStable ωmax :=
  Theory.ODE.bdf2_zeroStable ωmax h

end SciLean.ODE
