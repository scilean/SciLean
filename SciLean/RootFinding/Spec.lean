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
# RootFinding: specification

What the functions of `SciLean.RootFinding.Basic` compute and what they guarantee.
Each statement delegates to `RootFinding/Internal/Spec` or `RootFinding/Internal/Theory`.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Specification

All statements are at `R := ℝ`, about the functions above. -/

/-- Bisection always returns the midpoint of a bracket that has been halved `iterations` times,
so a root is within `(b - a) / 2 ^ (iterations + 1)` of the result, whatever the status.
Proof: bracket invariant `f aₖ * f bₖ ≤ 0`, exact width, then the intermediate value theorem. -/
theorem bisection_error_le (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(bisection f a b cfg).x - x| ≤ (b - a) / 2 ^ ((bisection f a b cfg).iterations + 1) :=
    Spec.Roots.bisection_error_le f a b cfg hab hs hc

/-- When bisection reports `converged`, the result is within the requested tolerance of a root.
Proof: `bisection_error_le` and the stopping test. -/
theorem bisection_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (bisection f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(bisection f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(bisection f a b cfg).x| :=
    Spec.Roots.bisection_converged f a b cfg hab hs hc h

/-- Brent maintains a sign-changing bracket inside `[a, b]`, so a converged result is within the
requested tolerance of a root. Proof: bracket invariant of every Brent step (interpolation,
secant and bisection all land inside the current bracket), then the intermediate value theorem. -/
theorem brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (brent f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(brent f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(brent f a b cfg).x| :=
    Spec.Roots.brent_converged f a b cfg hab hs hc h

/-- Bracketing methods report `noBracket` exactly when the endpoint values have the same strict
sign. Proof: by definition. -/
theorem brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) :
    (brent f a b cfg).status = .noBracket ↔ 0 < f a * f b :=
    Spec.Roots.brent_noBracket_iff f a b cfg

/-- Residual bookkeeping: `fx` is the function value at the returned point (all scalar methods).
Proof: by definition. -/
theorem newton_fx (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (newton fdf x0 cfg).fx = (fdf (newton fdf x0 cfg).x).1 :=
    Spec.Roots.newton_fx fdf x0 cfg

/-- `newton` computes the textbook recurrence: with the tolerances off (so only `maxIter`
stops it) and no zero derivative met, the result is the `maxIter`-th Newton iterate of `x0`.
Proof: unfold the loop. -/
theorem newton_eq_iterate (f : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0) (hf : cfg.ftol = 0)
    (h : (newton (fun x => (f x, deriv f x)) x0 cfg).status = .maxIter) :
    (newton (fun x => (f x, deriv f x)) x0 cfg).x = Nat.iterate (newtonStep f) cfg.maxIter x0 :=
    Spec.Roots.newton_eq_iterate f x0 cfg hx hr hf h

/-- A converged Newton result has a small residual. Proof: the stopping test. -/
theorem newton_converged (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
    (h : (newton fdf x0 cfg).status = .converged) :
    |(fdf (newton fdf x0 cfg).x).1| ≤ cfg.ftol :=
    Spec.Roots.newton_converged fdf x0 cfg hx hr h

/-- Local quadratic convergence of the Newton step at a simple root of a `C²` function:
`|newtonStep f x - x*| ≤ C * |x - x*|²` near `x*`. Proof: Taylor with Lagrange remainder
(`taylor_mean_remainder_lagrange`) around `x`, evaluated at `x*`. -/
theorem newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (h1 : deriv f z ≠ 0) :
    ∃ δ > 0, ∃ C, ∀ x, |x - z| < δ → |newtonStep f x - z| ≤ C * |x - z| ^ 2 :=
    Theory.Roots.newtonStep_quadratic f z hf h0 h1

/-- With `maxDamping = 0`, `newtonSystem` computes the undamped Newton iterates: every step
`Δ = x' - x` solves `DF x *ᵥ Δ = -F x` (the Jacobians along the way being invertible).
Proof: unfold the loop; the LU solve satisfies `A *ᵥ (solve A b) = b` for invertible `A`. -/
theorem newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI] [DecidableEq I]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fjac x).2)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (newtonSystem fjac x0 cfg 0).iterations,
        (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
      (newtonSystem fjac x0 cfg 0).x = xs (newtonSystem fjac x0 cfg 0).iterations :=
    Spec.Roots.newtonSystem_step fjac x0 cfg fun x =>
      (Spec.LinearAlgebra.isUnit_submatrix_fromFin_iff _).2 (hinv x)

end SciLean.Roots
