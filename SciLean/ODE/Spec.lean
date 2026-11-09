module

public import SciLean.ODE.Basic
public import SciLean.ODE.Internal.Spec.Adaptive
public import SciLean.ODE.Internal.Spec.Attempt
public import SciLean.ODE.Internal.Spec.Control
public import SciLean.ODE.Internal.Spec.Dense
public import SciLean.ODE.Internal.Spec.Event
public import SciLean.ODE.Internal.Spec.Fixed
public import SciLean.ODE.Internal.Spec.Step
public import SciLean.ODE.Internal.Spec.Tableau
public import SciLean.ODE.Internal.Spec.Vec
public import SciLean.LinearAlgebra.Internal.Spec.Norm
public import SciLean.ODE.Internal.Theory.Gronwall
public import SciLean.ODE.Internal.Theory.Hermite
public import SciLean.ODE.Internal.Theory.Lipschitz
public import SciLean.ODE.Internal.Theory.Polynomial
public import SciLean.ODE.Internal.Theory.RungeKutta
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# ODE: guarantees

What the functions of `SciLean.ODE.Basic` are proved to do.

* **One step:** `step_eq`, the formulas `step_euler` to `step_heunEuler`, `step_polynomial`,
  `Method.quadrature_conditions`.
* **Fixed steps:** `solveFixed_eq_iterate`, `solveFixed_sizes`, `solveFixed_error_le`.
* **Adaptive steps:** `solve_accepted`, `solve_ts_strictMono`, `solve_success_end`,
  `solve_sizes`, `solve_error_le`.
* **Dense output:** `solve_eval_node`, `solve_eval_error_le`.
* **Final-state and in-place forms agree with the others:** `solveFixedFinal_eq`,
  `solveFinal_eq`, `solveUntilFinal_eq`, `solveFinalInPlace_eq`, `solveFixedFinalInPlace_eq`,
  `solveUntilFinalInPlace_eq`.
* **Convergence as the tolerances go to zero:** `solve_tendsto`, not proved yet.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-!
## How to read the statements

All statements are at `R := ℝ`, except the three `…InPlace_eq`, which hold at any `R`. The state
`X` is generic, at the levels described in `SciLean.Basic`:

* The formulas, the fixed-step solvers and the accepted steps need the laws of a module
  (`[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`). They hold for any error norm.
* The error bounds also need a topology (`[NormedAddCommGroup X] [NormedSpace ℝ X]`). Errors are
  measured in `RNorm.rnorm`, which must be a continuous seminorm (`LawfulRNorm`): at `ℝ^[I]` it
  is the Mathlib norm, and at a product the L2 norm of NumLean.
* Sizes, end points and the agreement of the final-state forms need no laws
  (`[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`).

`solve_tendsto` alone needs the default error norm, so it is stated at `ℝ^[I]`.
-/

section Lawful

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- `SciLean.ODE.step` computes the Butcher formula of `SciLean.ODE.Method.tableau`, reading the
coefficients $a_{ij}$ only for $j < i$, so a `custom` tableau may hold anything in its other
entries. -/
theorem step_eq (method : Method ℝ) (f : ℝ → X → X) (t h : ℝ) (x : X) :
    ∃ k : Fin method.stages → X,
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  Spec.ODE.step_eq method f t h x

/-- The step of `euler` is $x + h f(t, x)$. -/
theorem step_euler (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.euler : Method ℝ) f t h x = x + h • f t x :=
  Spec.ODE.step_euler f t h x

/-- The step of `midpoint` is $x + h f(t + h/2, x + (h/2) f(t, x))$. -/
theorem step_midpoint (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.midpoint : Method ℝ) f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x) :=
  Spec.ODE.step_midpoint f t h x

/-- The step of `heun` is $x + (h/2) (f(t, x) + f(t + h, x + h f(t, x)))$. -/
theorem step_heun (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.heun : Method ℝ) f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) :=
  Spec.ODE.step_heun f t h x

/-- The step of `ralston` is $x + h (¼ f(t, x) + ¾ f(t + 2h/3, x + (2h/3) f(t, x)))$. -/
theorem step_ralston (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x +
        (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) :=
  Spec.ODE.step_ralston f t h x

omit [Module ℝ X] [LawfulAxpy ℝ X] in
/-- `heunEuler` takes the same step as `heun`; it differs only by having an error estimate. -/
theorem step_heunEuler (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.heunEuler : Method ℝ) f t h x = step (.heun : Method ℝ) f t h x :=
  Spec.ODE.step_heunEuler f t h x

/-- A method of order $p$ integrates exactly a right-hand side that is a polynomial in time of
degree below $p$ and does not depend on the state, given the quadrature conditions `hord`.

This does not mean a polynomial solution is reproduced when the right-hand side depends on the
state: for $y = t^2$ and $y' = 2t + (y - t^2)$, the midpoint method has error $h^3/4$. -/
theorem step_polynomial (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → X) (t h : ℝ) :
    step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k :=
  Spec.ODE.step_polynomial method hord a t h

/-- `SciLean.ODE.solveFixed` applies `SciLean.ODE.step` `steps` times on the equal grid
$t_n = t_0 + n h$, $h = (t_1 - t_0) / steps$. With at least one step, it ends at `t1` with status
`.success` and the last stored state. -/
theorem solveFixed_eq_iterate [Inhabited X] [RNorm X ℝ] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (steps : ℕ)
    (method : Method ℝ) (hsteps : 0 < steps) (r : Result ℝ X)
    (hr : r = solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => X) x0
        (fun k x => step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x) n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success :=
  Spec.ODE.solveFixed_eq_iterate f t0 t1 x0 steps method hsteps r hr

/-- `ts`, `xs` and `dxs` of `SciLean.ODE.solveFixed` have `steps + 1` entries. -/
theorem solveFixed_sizes [RNorm X ℝ] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (method : Method ℝ) (r : Result ℝ X) (hr : r = solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  Spec.ODE.solveFixed_sizes f t0 t1 x0 steps method r hr

/-- Every accepted step of `SciLean.ODE.solve` is a `SciLean.ODE.step` of the method from the
previous accepted point, and passed the error test. The result starts at `(t0, x0)`. This holds
for every status. -/
-- Loop invariant: a step is appended only after its error test passes.
theorem solve_accepted [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    let r := solve f t0 t1 x0 method cfg errNorm
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      r.xs[i + 1]! = step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
      errorNorm cfg r.xs[i]! r.xs[i + 1]!
        (stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!) errNorm ≤ 1 :=
  Spec.ODE.solve_accepted f t0 t1 x0 method cfg errNorm

omit [LawfulAxpy ℝ X] in
/-- The accepted times of `SciLean.ODE.solve` start at `t0`, stay between `t0` and `t1` and move
strictly towards `t1`. For `t0 = t1` there is only `t0`. -/
theorem solve_ts_strictMono (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) :=
  Spec.ODE.solve_ts_strictMono f t0 t1 x0 method cfg errNorm r hr

/-- `SciLean.ODE.Result.eval` of a `SciLean.ODE.solve` result returns the stored state at each
accepted time. -/
theorem solve_eval_node [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (i : ℕ)
    (hi : i < (solve f t0 t1 x0 method cfg errNorm).ts.size) :
    (solve f t0 t1 x0 method cfg errNorm).eval (solve f t0 t1 x0 method cfg errNorm).ts[i]! =
      (solve f t0 t1 x0 method cfg errNorm).xs[i]! :=
  Spec.ODE.solve_eval_node f t0 t1 x0 method cfg errNorm i hi

section CopyInto

variable [CopyInto X]

/-- `SciLean.ODE.solveFixedFinal` gives `SciLean.ODE.solveFixed` without the arrays. -/
theorem solveFixedFinal_eq [RNorm X ℝ] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (method : Method ℝ) :
    solveFixedFinal f t0 t1 x0 steps method = (solveFixed f t0 t1 x0 steps method).final :=
  Spec.ODE.solveFixedFinal_eq f t0 t1 x0 steps method

end CopyInto

end Lawful

/-- The conditions `hord` of `step_polynomial` hold for the named methods with rational
coefficients: all but `tsit5` and `custom`. The decimal coefficients of `tsit5` satisfy them only
approximately. -/
theorem Method.quadrature_conditions (method : Method ℝ)
    (hm : method = .euler ∨ method = .midpoint ∨ method = .heun ∨ method = .ralston ∨
      method = .heunEuler ∨ method = .rk4 ∨ method = .dopri5) (k : ℕ) (hk : 1 ≤ k)
    (hkp : k ≤ method.order) :
    ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k :=
  Spec.ODE.quadrature_conditions method hm k hk hkp

/-- A Lipschitz constant $Λ$ of the increment $x ↦ ∑_i b_i k_i$ of a method, when the right-hand
side is `L`-Lipschitz in the state and $h L ≤ 1$: $Λ = L (∑_i |b_i|) (1 + α)^{s-1}$, with
$α = max_i ∑_{j<i} |a_{ij}|$ and $s$ stages. So a step is $(1 + Λ h)$-Lipschitz. It is the rate in
`solveFixed_error_le`. -/
-- Induction over the stages: ‖kᵢ − kᵢ'‖ ≤ L (1 + α) ^ i ‖x − x'‖.
noncomputable def Method.incrementLipschitz (method : Method ℝ) (L : ℝ) : ℝ :=
  L * (∑ i : Fin method.stages, |method.tableau.b[i]|) *
    (1 + ⨆ i : Fin method.stages, ∑ j ∈ Finset.univ.filter (· < i), |method.tableau.a[i, j]|) ^
      (method.stages - 1)

section ErrorBounds

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNorm X]

/-- The global error of `SciLean.ODE.solveFixed` is $O(h^p)$, where $p$ is `method.order` and
$h = (t_1 - t_0) / steps$: at most $C (e^{Λ (t_1 - t_0)} - 1) / Λ · h^p$.

The conditions: $t_0 ≤ t_1$, `y` solves the problem, the right-hand side is `L`-Lipschitz,
$h L ≤ 1$, and $Λ =$ `method.incrementLipschitz L` is positive. The rate is $Λ$, not $L$, and the
two differ in general. The local error along `y` must be at most $C h^{p+1}$ (`hloc`). This is an
assumption, not derived here from smoothness and the order conditions. -/
-- Discrete Grönwall: a Λ-Lipschitz increment by induction over the stages, then
-- `iterate_error_le`. Open work (Proof: hard): deriving `hloc` from smoothness and the order
-- conditions by Butcher series.
theorem solveFixed_error_le (method : Method ℝ) (f : ℝ → X → X) (y : ℝ → X)
    (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hΛ : 0 < method.incrementLipschitz L) (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      RNorm.rnorm (y (t + h) - step method f t h (y t)) ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    RNorm.rnorm ((solveFixed f t0 t1 (y t0) steps method).x - y t1) ≤
      C * (Real.exp (method.incrementLipschitz L * (t1 - t0)) - 1) /
        method.incrementLipschitz L * ((t1 - t0) / steps) ^ method.order :=
  Spec.ODE.solveFixed_error_le method f y t0 t1 ht hy L hL hΛ C hloc steps hsteps hh

/-- The global error of a successful `SciLean.ODE.solve` is at most the sum of the true local
errors of the accepted steps, each amplified by $e^{Λ (t_1 - t_{i+1})}$, with $Λ$ as in
`solveFixed_error_le`.

The conditions: $t_0 ≤ t_1$, `y` solves the problem from `x0`, the right-hand side is
`L`-Lipschitz, the run ends in `.success`, and every accepted step has $h_i L ≤ 1$. It holds for
any error norm, so it does not say the true local errors are within the tolerances. -/
-- Grönwall: eᵢ₊₁ ≤ (1 + Λ hᵢ) eᵢ + δᵢ and ∏ⱼ>ᵢ (1 + Λ hⱼ) ≤ e^{Λ (t1 − tᵢ₊₁)}.
theorem solve_error_le (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    RNorm.rnorm (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz L * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)) :=
  Spec.ODE.solve_error_le f y t0 t1 ht hy method cfg errNorm r hr hsucc L hL hh

/-- The error of `SciLean.ODE.Result.eval` on an accepted step of length $h_i$ is at most the
larger error at its two ends, plus $h_i (4/27) L$ times the sum of those two errors, plus
$h_i^4/384 · M_4$, where $M_4$ bounds the fourth derivative of the solution `y` on the step.

The conditions: $t_0 ≤ t_1$, `y` solves the problem, the right-hand side is `L`-Lipschitz and `y`
is four times continuously differentiable on the step. It holds for any error norm. -/
-- Cauchy's form of the Hermite remainder through a dual functional. The Hermite basis has H₀₀,
-- H₀₁ ≥ 0 with sum 1 and |H₁₀|, |H₁₁| ≤ 4/27, dxsⱼ = f tⱼ xⱼ is L eⱼ away from y' tⱼ, and the
-- remainder is s²(1 − s)²/24 ≤ 1/384 times hᵢ⁴ M4.
theorem solve_eval_error_le
    [Inhabited X]
    (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ)
    (ht : t0 ≤ t1) (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (x0 : X)
    (r : Result ℝ X) (hr : r = solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
    (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      RNorm.rnorm (iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s) ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    RNorm.rnorm (r.eval t - y t) ≤
      max (RNorm.rnorm (r.xs[i]! - y r.ts[i]!)) (RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (RNorm.rnorm (r.xs[i]! - y r.ts[i]!) + RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 :=
  Spec.ODE.solve_eval_error_le f y t0 t1 ht hy method cfg errNorm x0 r hr L hL i hi hy4 M4 hM t htm

end ErrorBounds

/-- `SciLean.ODE.solve` converges to the solution `y` on $t_0 ≤ t_1$ as the tolerances go to `0`,
with enough allowed steps and no `minStep`, for a right-hand side that is $C^{p+1}$ with $p$ =
`method.order`.

It is stated with the default error norm at `ℝ^[I]`, because it fails for an arbitrary one: a
norm that is always `0` accepts every step, however large its error.

Not proved yet. -/
-- Proof: hard (the error estimator controls the local error, `solve_error_le` sums it, and the
-- step count stays finite).
theorem solve_tendsto (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I])
    (hf : ContDiff ℝ (method.order + 1) f.uncurry) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (cfg : Config ℝ) (hmin : cfg.minStep = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ rtol atol : ℝ, 0 < rtol → rtol < δ → 0 < atol → atol < δ →
      ∃ N : ℕ, ∀ maxSteps ≥ N,
        (solve f t0 t1 (y t0) method { cfg with rtol, atol, maxSteps }).status = .success ∧
        ‖(solve f t0 t1 (y t0) method { cfg with rtol, atol, maxSteps }).x - y t1‖ < ε := sorry

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]

/-- A `SciLean.ODE.solve` that ends in `.success` ends exactly at `t1`, with the last accepted
point. -/
theorem solve_success_end [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 x0 method cfg errNorm) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  Spec.ODE.solve_success_end f t0 t1 x0 method cfg errNorm r hr hsucc

/-- `ts`, `xs` and `dxs` of `SciLean.ODE.solve` have `steps + 1` entries. -/
theorem solve_sizes (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  Spec.ODE.solve_sizes f t0 t1 x0 method cfg errNorm r hr

section CopyInto

variable [CopyInto X]

/-- `SciLean.ODE.solveFinal` gives `SciLean.ODE.solve` without the arrays: the same steps, so all
five fields agree, including `evals`. -/
theorem solveFinal_eq (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    solveFinal f t0 t1 x0 method cfg errNorm = (solve f t0 t1 x0 method cfg errNorm).final :=
  Spec.ODE.solveFinal_eq f t0 t1 x0 method cfg errNorm

/-- `SciLean.ODE.solveUntilFinal` gives `SciLean.ODE.solveUntil` without the arrays. -/
theorem solveUntilFinal_eq (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (g : ℝ → X → ℝ) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    solveUntilFinal f t0 t1 x0 g method cfg errNorm =
      (solveUntil f t0 t1 x0 g method cfg errNorm).final :=
  Spec.ODE.solveUntilFinal_eq f t0 t1 x0 g method cfg errNorm

end CopyInto

end NumLeanOps

section NumLeanOpsInPlace

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [CopyInto X]

/-- A right-hand side for `SciLean.ODE.solveFinalInPlace` that ignores its buffer and computes
`fp t x` gives the same result as `SciLean.ODE.solveFinal` with `fp`. -/
theorem solveFinalInPlace_eq (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (method : Method R)
    (cfg : Config R) (errNorm : ErrorNorm R X) :
    solveFinalInPlace f t0 t1 x0 method cfg errNorm =
      solveFinal fp t0 t1 x0 method cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

omit [SMul R X] in
/-- As `solveFinalInPlace_eq`, for `SciLean.ODE.solveFixedFinalInPlace`. -/
theorem solveFixedFinalInPlace_eq [RNorm X R] (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R) :
    solveFixedFinalInPlace f t0 t1 x0 steps method = solveFixedFinal fp t0 t1 x0 steps method := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveFinalInPlace_eq`, for `SciLean.ODE.solveUntilFinalInPlace`. -/
theorem solveUntilFinalInPlace_eq (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) :
    solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      solveUntilFinal fp t0 t1 x0 g method cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

end NumLeanOpsInPlace

end SciLean.ODE
