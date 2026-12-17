/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Basic
public import SciLean.RootFinding.Internal.Theory.Newton
public import SciLean.RootFinding.Internal.Spec.Bracketing
public import SciLean.RootFinding.Internal.Spec.Open
public import SciLean.RootFinding.Internal.Spec.System
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Root finding: guarantees

What the functions of `SciLean.RootFinding.Basic` are proved to do.

* **Error bounds with a bracket:** `bisection_error_le`, `bisection_converged`, `brent_converged`.
* **Reporting:** `brent_noBracket_iff`, `newton_fx`, `newton_converged`.
* **The steps taken:** `newton_eq_iterate`, `newtonSystem_step`.
* **Convergence rate:** `newtonStep_quadratic`.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## How to read the statements

All statements are at `R := ℝ`, so they do not cover rounding, or the `NaN` behaviour of `Float`.
The theorems about bracketing take $a ≤ b$, although the functions accept the ends in either
order. Nothing is proved about the methods with starting points finding a root from a given start;
they may diverge. -/

/-- With a continuous function and a sign change on $[a, b]$, `SciLean.Roots.bisection` returns a
point within `(b - a) / 2 ^ (iterations + 1)` of a root in $[a, b]$, whatever the status, so also
after `.maxIter`. -/
-- Proof: bracket invariant `f aₖ * f bₖ ≤ 0`, exact width, then the intermediate value theorem.
theorem bisection_error_le (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(bisection f a b cfg).x - x| ≤ (b - a) / 2 ^ ((bisection f a b cfg).iterations + 1) :=
    Spec.Roots.bisection_error_le f a b cfg hab hs hc

/-- With a continuous function and a sign change on $[a, b]$, a `.converged` result of
`SciLean.Roots.bisection` is within `cfg.xtol + cfg.rtol * |x|` of a root in $[a, b]$. -/
-- Proof: `bisection_error_le` and the stopping test.
theorem bisection_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (bisection f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(bisection f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(bisection f a b cfg).x| :=
    Spec.Roots.bisection_converged f a b cfg hab hs hc h

/-- With a continuous function and a sign change on $[a, b]$, a `.converged` result of
`SciLean.Roots.brent` is within `cfg.xtol + cfg.rtol * |x|` of a root in $[a, b]$. Nothing is
promised after `.maxIter`. -/
-- Proof: bracket invariant of every Brent step (interpolation, secant and bisection all land inside
-- the current bracket), then the intermediate value theorem.
theorem brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (brent f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(brent f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(brent f a b cfg).x| :=
    Spec.Roots.brent_converged f a b cfg hab hs hc h

/-- `SciLean.Roots.brent` reports `.noBracket` exactly when the values at the two ends have the
same strict sign. -/
theorem brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) :
    (brent f a b cfg).status = .noBracket ↔ 0 < f a * f b :=
    Spec.Roots.brent_noBracket_iff f a b cfg

/-- The reported `fx` of `SciLean.Roots.newton` is the function value at the returned point. -/
theorem newton_fx (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (newton fdf x0 cfg).fx = (fdf (newton fdf x0 cfg).x).1 :=
    Spec.Roots.newton_fx fdf x0 cfg

/-- `SciLean.Roots.newton` computes the textbook recurrence: with all tolerances off, if the status
is `.maxIter` (so no derivative was zero), with the exact derivative the result is
$x ↦ x - f(x) / f'(x)$ applied `cfg.maxIter` times to `x0`. -/
theorem newton_eq_iterate (f : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0) (hf : cfg.ftol = 0)
    (h : (newton (fun x => (f x, deriv f x)) x0 cfg).status = .maxIter) :
    (newton (fun x => (f x, deriv f x)) x0 cfg).x = Nat.iterate (newtonStep f) cfg.maxIter x0 :=
    Spec.Roots.newton_eq_iterate f x0 cfg hx hr hf h

/-- If `SciLean.Roots.newton` reports `.converged` with the step test off (`cfg.xtol = 0` and
`cfg.rtol = 0`), the absolute value of the function at the returned point is at most `cfg.ftol`.
With the step test on there is no such bound. -/
theorem newton_converged (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
    (h : (newton fdf x0 cfg).status = .converged) :
    |(fdf (newton fdf x0 cfg).x).1| ≤ cfg.ftol :=
    Spec.Roots.newton_converged fdf x0 cfg hx hr h

/-- Near a simple root `z` of a twice continuously differentiable function, the exact Newton step
`SciLean.Roots.newtonStep` at least squares the error, up to a constant:
`|newtonStep f x - z| ≤ C * |x - z| ^ 2`. This is about one step of the textbook recurrence; how
close to `z` the start must be is not stated. -/
-- Proof: Taylor with Lagrange remainder (`taylor_mean_remainder_lagrange`) around `x`, evaluated at
-- the root.
theorem newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (h1 : deriv f z ≠ 0) :
    ∃ δ > 0, ∃ C, ∀ x, |x - z| < δ → |newtonStep f x - z| ≤ C * |x - z| ^ 2 :=
    Theory.Roots.newtonStep_quadratic f z hf h0 h1

/-- With an invertible Jacobian everywhere and `maxDamping = 0`, `SciLean.Roots.newtonSystem` takes
undamped Newton steps: every step solves $J(x) (x' - x) = -F(x)$, and the returned point is the last
one. -/
-- Proof: unfold the loop; the LU solve satisfies `A *ᵥ (solve A b) = b` for invertible `A`.
theorem newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI] [Fintype I] [DecidableEq I]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fjac x).2)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (newtonSystem fjac x0 cfg 0).iterations,
        (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
      (newtonSystem fjac x0 cfg 0).x = xs (newtonSystem fjac x0 cfg 0).iterations :=
    Spec.Roots.newtonSystem_step fjac x0 cfg fun x =>
      (Spec.LinearAlgebra.isUnit_submatrix_fromFin_iff _).2 (hinv x)

end SciLean.Roots
