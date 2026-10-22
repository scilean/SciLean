module

public import SciLeanReborn.ODE.Basic
public import SciLeanReborn.ODE.Internal.Spec.Adaptive
public import SciLeanReborn.ODE.Internal.Spec.Attempt
public import SciLeanReborn.ODE.Internal.Spec.Control
public import SciLeanReborn.ODE.Internal.Spec.Dense
public import SciLeanReborn.ODE.Internal.Spec.Event
public import SciLeanReborn.ODE.Internal.Spec.Fixed
public import SciLeanReborn.ODE.Internal.Spec.Step
public import SciLeanReborn.ODE.Internal.Spec.Tableau
public import SciLeanReborn.ODE.Internal.Spec.Vec
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.ODE.Internal.Theory.Gronwall
public import SciLeanReborn.ODE.Internal.Theory.Hermite
public import SciLeanReborn.ODE.Internal.Theory.Lipschitz
public import SciLeanReborn.ODE.Internal.Theory.Polynomial
public import SciLeanReborn.ODE.Internal.Theory.RungeKutta
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# ODE: specification

What the functions of `SciLeanReborn.ODE.Basic` compute and what they guarantee.
Each statement delegates to `ODE/Internal/Spec` or `ODE/Internal/Theory`.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ## Specification

The statements are at `R := ℝ`, except `solveFinalInPlace_eq`, `solveFixedFinalInPlace_eq` and
`solveUntilFinalInPlace_eq`, which hold at a general `R`. The statements about the one-step map and
the fixed-step solvers (`step_eq` … `step_polynomial`, `solveFixed_eq_iterate`, `solveFixed_sizes`,
`solveFixedFinal_eq`) are at a general state `X` with `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]` (and `[CopyInto X] [LawfulCopyInto X]` for the final-state solver);
`solveFixedFinalInPlace_eq` is at a general `X` with `[CopyInto X]`. The structural statements of
the adaptive solvers (`solve_sizes`, `solve_success_end`, `solveFinal_eq`, `solveUntilFinal_eq`,
`solveFinalInPlace_eq`, `solveUntilFinalInPlace_eq`, with the error norm `errNorm`) are at a general
`X` with the library's mixins `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]` (they use no law of them), and
`[CopyInto X] [LawfulCopyInto X]` where the pure solver is compared with the in-place one. The
statements about the accepted steps and times and the dense output at the nodes (`solve_accepted`,
`solve_ts_strictMono`, `solve_eval_node`) are at a general `X` with the Mathlib structure of the
fixed-step ones, for an arbitrary error norm (the acceptance test is `errorNorm … errNorm ≤ 1`). The
global error bounds (`solveFixed_error_le`, `solve_error_le`) and the error of the dense output
(`solve_eval_error_le`) are at a general `X` with
`[NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]`, in
`RNorm.rnorm` with the seminorm laws `hadd` and `hsmul` as hypotheses, and `hcont` (`rnorm` is
continuous) for the dense output (the `RNorm` is a binder, so that it is the L2 `instRNormProd` at a
product). Only `solve_tendsto`, which needs the default error norm, stays at `ℝ^[I]`. -/

section GeneralState

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- The one-step map is the Butcher formula of `method.tableau`, which `step` reads only for
`j < i` (a `custom` tableau may have other nonzero entries); the stage vector `k` is then unique.
Proof: routine. -/
theorem step_eq (method : Method ℝ) (f : ℝ → X → X) (t h : ℝ) (x : X) :
    ∃ k : Fin method.stages → X,
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  Spec.ODE.step_eq method f t h x

/-- The one-step formulas of the named methods. Proof: routine. -/
theorem step_euler (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.euler : Method ℝ) f t h x = x + h • f t x :=
  Spec.ODE.step_euler f t h x

theorem step_midpoint (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.midpoint : Method ℝ) f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x) :=
  Spec.ODE.step_midpoint f t h x

theorem step_heun (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.heun : Method ℝ) f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) :=
  Spec.ODE.step_heun f t h x

theorem step_ralston (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x +
        (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) :=
  Spec.ODE.step_ralston f t h x

omit [Module ℝ X] [LawfulAxpy ℝ X] in
theorem step_heunEuler (f : ℝ → X → X) (t h : ℝ) (x : X) :
    step (.heunEuler : Method ℝ) f t h x = step (.heun : Method ℝ) f t h x :=
  Spec.ODE.step_heunEuler f t h x

/-- A method integrates a polynomial right-hand side `f t x = q t` of degree `< p`,
`p = method.order`, exactly: with `q s = ∑ₖ sᵏ • aₖ` and `y t = ∑ₖ tᵏ⁺¹/(k + 1) • aₖ`,
`step method f t h (y t) = y (t + h)`. It needs the quadrature conditions
`∑ᵢ bᵢ cᵢ^(k-1) = 1/k` for `k ≤ p` (`hord`); this is not exactness for polynomial solutions of
an `x`-dependent `f` (the midpoint method has the error `h³/4` for `y = t²`, `y' = 2t + (y − t²)`).
Proof: routine. -/
theorem step_polynomial (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → X) (t h : ℝ) :
    step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k :=
  Spec.ODE.step_polynomial method hord a t h

end GeneralState

/-- The conditions `hord` of `step_polynomial` hold for the named methods with rational
coefficients (all but `tsit5` and `custom`; `tsit5` has decimal coefficients that satisfy them only
approximately). Proof: routine. -/
theorem Method.quadrature_conditions (method : Method ℝ)
    (hm : method = .euler ∨ method = .midpoint ∨ method = .heun ∨ method = .ralston ∨
      method = .heunEuler ∨ method = .rk4 ∨ method = .dopri5) (k : ℕ) (hk : 1 ≤ k)
    (hkp : k ≤ method.order) :
    ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k :=
  Spec.ODE.quadrature_conditions method hm k hk hkp

/-- Lipschitz constant `Λ` of the increment `x ↦ ∑ᵢ bᵢ • kᵢ` of `method` for an `L`-Lipschitz `f`
and `h * L ≤ 1`: `Λ = L * ∑ᵢ |bᵢ| * (1 + α) ^ (s - 1)`, `α = maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|`, `s` the stages.
(Induction: `‖kᵢ − kᵢ'‖ ≤ L (1 + α) ^ i ‖x − x'‖`.) So the step map is `(1 + Λ h)`-Lipschitz. -/
noncomputable def Method.incrementLipschitz (method : Method ℝ) (L : ℝ) : ℝ :=
  L * (∑ i : Fin method.stages, |method.tableau.b[i]|) *
    (1 + ⨆ i : Fin method.stages, ∑ j ∈ Finset.univ.filter (· < i), |method.tableau.a[i, j]|) ^
      (method.stages - 1)

/-- Global error `O(hᵖ)`, `p = method.order`, `h = (t1 - t0) / steps`, of `solveFixed` along the
solution `y` (`hy`) for an `L`-Lipschitz `f`, `h * L ≤ 1` and `Λ = method.incrementLipschitz L > 0`:
`≤ C (e^{Λ (t1 − t0)} − 1) / Λ * hᵖ`. The Grönwall rate is `Λ`, not `L`: the step map is
`(1 + Λ h)`-Lipschitz, and `Λ ≠ L` in general (rk4: `Λ ≈ L (1 + hL/2 + …)`). `hloc`, the local
error `≤ C hᵖ⁺¹` along `y`, is the consistency assumption; deriving it from smoothness and the
order conditions by Butcher series is a later theorem (`Proof: hard`). The error, the Lipschitz
bound and `hloc` are measured in `RNorm.rnorm` at a state `X` whose `rnorm` is a seminorm (`hadd`,
`hsmul`; at `ℝ^[I]` it is the Mathlib norm, at a product NumLean's L2 norm). Proof: planned
(discrete Grönwall: `Λ`-Lipschitz increment by induction over the stages; `iterate_error_le`). -/
theorem solveFixed_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X]
    [LawfulAxpy ℝ X] [RNorm X ℝ]
    (hadd : ∀ u v : X, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : X), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (method : Method ℝ) (f : ℝ → X → X) (y : ℝ → X)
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
  Spec.ODE.solveFixed_error_le hadd hsmul method f y t0 t1 ht hy L hL hΛ C hloc steps hsteps hh

/-- Global error of `solve` along the solution `y` with `y t0 = x0`, for an `L`-Lipschitz `f`:
if it ends in `.success` and every accepted step `hᵢ = tᵢ₊₁ − tᵢ` has `hᵢ * L ≤ 1`, then
`rnorm (r.x − y t1) ≤ ∑ᵢ e^{Λ (t1 − tᵢ₊₁)} * rnorm (y tᵢ₊₁ − step … tᵢ hᵢ (y tᵢ))`, `Λ` as in
`solveFixed_error_le`: the true local errors of the accepted steps, propagated by Grönwall
(`eᵢ₊₁ ≤ (1 + Λ hᵢ) eᵢ + δᵢ`, `∏ⱼ>ᵢ (1 + Λ hⱼ) ≤ e^{Λ (t1 − tᵢ₊₁)}`). It holds for an arbitrary
error norm `errNorm`, and is measured in `RNorm.rnorm` with the seminorm laws `hadd`, `hsmul` as in
`solveFixed_error_le`. Proof: planned (Grönwall). -/
theorem solve_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X]
    [LawfulAxpy ℝ X] [RNorm X ℝ]
    (hadd : ∀ u v : X, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : X), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    RNorm.rnorm (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz L * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)) :=
  Spec.ODE.solve_error_le hadd hsmul f y t0 t1 ht hy method cfg errNorm r hr hsucc L hL hh

/-- Convergence of `solve` to the solution `y` (with `y t0 = x0`) of `x' = f t x` as the
tolerances go to `0` with an unlimited step budget (`maxSteps` is a ℕ, so: large enough) and
`minStep = 0`, for a `C^{p+1}` right-hand side, `p = method.order`. It is stated with the default
error norm (`wrms`) at `ℝ^[I]`: convergence fails for an arbitrary error norm, for example one
that is identically `0`, which accepts every step however large its error. Proof: hard (the error
estimator controls the local error, `solve_error_le` sums it; the step count stays finite). -/
theorem solve_tendsto (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I])
    (hf : ContDiff ℝ (method.order + 1) f.uncurry) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (cfg : Config ℝ) (hmin : cfg.minStep = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ rtol atol : ℝ, 0 < rtol → rtol < δ → 0 < atol → atol < δ →
      ∃ N : ℕ, ∀ maxSteps ≥ N,
        (solve f t0 t1 (y t0) method { cfg with rtol, atol, maxSteps }).status = .success ∧
        ‖(solve f t0 t1 (y t0) method { cfg with rtol, atol, maxSteps }).x - y t1‖ < ε := sorry

section GeneralState

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- `solveFixed` is the `steps`-fold iterate of `step` on the grid `tₙ = t0 + n h`, `h = (t1 − t0) /
steps`: `ts[n]! = t0 + n h` and `xs[n]!` is the `n`-th iterate from `x0`, for `n ≤ steps`; it ends
at `t1` with `x = xs[steps]!` and status `.success`. Proof: planned (induction on `n`). -/
theorem solveFixed_eq_iterate [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (method : Method ℝ) (hsteps : 0 < steps) (r : Result ℝ X)
    (hr : r = solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => X) x0
        (fun k x => step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x) n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success :=
  Spec.ODE.solveFixed_eq_iterate f t0 t1 x0 steps method hsteps r hr

/-- `ts`, `xs` and `dxs` of `solveFixed` have `steps + 1` entries. Proof: planned. -/
theorem solveFixed_sizes (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (method : Method ℝ) (r : Result ℝ X) (hr : r = solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  Spec.ODE.solveFixed_sizes f t0 t1 x0 steps method r hr

end GeneralState

section GeneralState

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- `solve` starts at `(t0, x0)`, and every accepted step is a `step` of the method from the
previous accepted point that passed the error test; for every status. Proof: planned (loop
invariant: a step is appended only after its error test passes). -/
theorem solve_accepted [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    let r := solve f t0 t1 x0 method cfg errNorm
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      r.xs[i + 1]! = step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
      errorNorm cfg r.xs[i]! r.xs[i + 1]!
        (stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!) errNorm ≤ 1 :=
  Spec.ODE.solve_accepted f t0 t1 x0 method cfg errNorm

end GeneralState

/-- A `solve` that ends in `.success` ends exactly at `t1`, with the last accepted point. Proof:
planned. -/
theorem solve_success_end {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inhabited X]
    (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 x0 method cfg errNorm) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  Spec.ODE.solve_success_end f t0 t1 x0 method cfg errNorm r hr hsucc

/-- `ts`, `xs` and `dxs` of `solve` have `steps + 1` entries. Proof: planned. -/
theorem solve_sizes {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]
    (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  Spec.ODE.solve_sizes f t0 t1 x0 method cfg errNorm r hr

section GeneralState

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

omit [LawfulAxpy ℝ X] in
/-- The accepted times start at `t0`, lie between `t0` and `t1` and move strictly towards `t1`;
for `t0 = t1` there is only `t0`. Proof: planned. -/
theorem solve_ts_strictMono (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) :=
  Spec.ODE.solve_ts_strictMono f t0 t1 x0 method cfg errNorm r hr

/-- Dense output interpolates the accepted states. Proof: routine. -/
theorem solve_eval_node [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (i : ℕ)
    (hi : i < (solve f t0 t1 x0 method cfg errNorm).ts.size) :
    (solve f t0 t1 x0 method cfg errNorm).eval (solve f t0 t1 x0 method cfg errNorm).ts[i]! =
      (solve f t0 t1 x0 method cfg errNorm).xs[i]! :=
  Spec.ODE.solve_eval_node f t0 t1 x0 method cfg errNorm i hi

end GeneralState

/-- Error of the dense output on a step `[tᵢ, tᵢ₊₁]`, `hᵢ = tᵢ₊₁ − tᵢ`, `eⱼ = rnorm (xⱼ − y tⱼ)`,
`M4` a bound of `rnorm y⁗` there: the node error plus the cubic Hermite remainder,
`rnorm (r.eval t − y t) ≤ max eᵢ eᵢ₊₁ + hᵢ (4/27) L (eᵢ + eᵢ₊₁) + hᵢ⁴/384 M4`. (The Hermite basis
has `H₀₀, H₀₁ ≥ 0` with sum `1` and `|H₁₀|, |H₁₁| ≤ 4/27`, `dxsⱼ = f tⱼ xⱼ` is `L eⱼ` away from
`y' tⱼ`, and the remainder is `s²(1 − s)²/24 ≤ 1/384` times `hᵢ⁴ M4`.) It holds for an arbitrary
error norm `errNorm`, and is measured in `RNorm.rnorm`, a continuous seminorm (`hadd`, `hsmul`,
`hcont`). Proof: routine (Cauchy's form of the Hermite remainder, through a dual functional). -/
theorem solve_eval_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X]
    [LawfulAxpy ℝ X] [RNorm X ℝ] [Inhabited X]
    (hadd : ∀ u v : X, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : X), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (hcont : Continuous (RNorm.rnorm : X → ℝ)) (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ)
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
  Spec.ODE.solve_eval_error_le hadd hsmul hcont f y t0 t1 ht hy method cfg errNorm x0 r hr L hL i hi hy4 M4 hM t htm

/-- An in-place right-hand side that ignores `dx` and computes `fp t x` gives `solveFinal fp`.
Proof: routine (`funext`, then `rfl`). -/
theorem solveFinalInPlace_eq {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [CopyInto X]
    (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (method : Method R)
    (cfg : Config R) (errNorm : ErrorNorm R X) :
    solveFinalInPlace f t0 t1 x0 method cfg errNorm =
      solveFinal fp t0 t1 x0 method cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveFinalInPlace_eq`, for `solveFixedFinalInPlace`. Proof: routine. -/
theorem solveFixedFinalInPlace_eq {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    [CopyInto X] (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R) :
    solveFixedFinalInPlace f t0 t1 x0 steps method = solveFixedFinal fp t0 t1 x0 steps method := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveFinalInPlace_eq`, for `solveUntilFinalInPlace`. Proof: routine. -/
theorem solveUntilFinalInPlace_eq {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [CopyInto X]
    (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) :
    solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      solveUntilFinal fp t0 t1 x0 g method cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- `solveFinal` is `solve` without the arrays: the same step sequence, so all five fields agree
(`evals` counts only the calls the integration needs, see `solve`). Proof: planned (the loops
are the same; the storing one appends to the arrays). -/
theorem solveFinal_eq {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [CopyInto X] [LawfulCopyInto X]
    (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    solveFinal f t0 t1 x0 method cfg errNorm = (solve f t0 t1 x0 method cfg errNorm).final :=
  Spec.ODE.solveFinal_eq f t0 t1 x0 method cfg errNorm

/-- `solveFixedFinal` is `solveFixed` without the arrays. Proof: planned. -/
theorem solveFixedFinal_eq {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
    [CopyInto X] [LawfulCopyInto X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (method : Method ℝ) :
    solveFixedFinal f t0 t1 x0 steps method = (solveFixed f t0 t1 x0 steps method).final :=
  Spec.ODE.solveFixedFinal_eq f t0 t1 x0 steps method

/-- `solveUntilFinal` is `solveUntil` without the arrays. Proof: planned. -/
theorem solveUntilFinal_eq {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [CopyInto X] [LawfulCopyInto X]
    (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (g : ℝ → X → ℝ) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    solveUntilFinal f t0 t1 x0 g method cfg errNorm =
      (solveUntil f t0 t1 x0 g method cfg errNorm).final :=
  Spec.ODE.solveUntilFinal_eq f t0 t1 x0 g method cfg errNorm

end SciLeanReborn.ODE
