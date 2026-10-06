module

public import SciLeanReborn.Basic
public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.RootFinding.Impl.Bracketing
public import SciLeanReborn.RootFinding.Impl.Open
public import SciLeanReborn.RootFinding.Impl.System
public import SciLeanReborn.RootFinding.Theory.Newton
public import SciLeanReborn.RootFinding.Spec.Bracketing
public import SciLeanReborn.RootFinding.Spec.Open
public import SciLeanReborn.RootFinding.Spec.System
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Root finding

Scalar equations `f x = 0` and square systems `F x = 0`, `F : R^[I] → R^[I]`.

* **Bracketing methods** (`bisection`, `brent`) take a bracket `a b` with `f a * f b ≤ 0` and
  always return a point inside a bracket of width `≤ xtol + rtol * |x|`. `findZero` is `brent`.
* **Open methods** (`secant`, `newton`) take starting points and stop on `|f x| ≤ ftol` or on a
  small step. They may diverge; the theorems only say what they compute and that the textbook
  recurrence converges quadratically near a simple root.
* **Systems** (`newtonSystem`): damped Newton with a dense Jacobian and an LU solve.

Every function is total: failure is reported in `Result.status`, never by `panic`.
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-! ## Bracketing methods -/

/-- Bisection on `[a, b]` with `f a * f b ≤ 0`. Halves the bracket until its width is
`≤ xtol + rtol * |x|`; returns the midpoint of the final bracket. Robust, linear convergence. -/
abbrev bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.bisection f a b cfg

/-- Brent–Dekker on `[a, b]` with `f a * f b ≤ 0`: inverse quadratic interpolation and secant
steps, falling back to bisection, with the bracket maintained throughout. Superlinear on smooth
functions and never worse than bisection. The default scalar root finder. -/
abbrev brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.brent f a b cfg

/-- Find a zero of `f` in the bracket `[a, b]`. Currently `brent`. -/
abbrev findZero (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.brent f a b cfg

/-! ## Open methods -/

/-- Secant method from the two starting points `x0`, `x1`. Stops on `|f x| ≤ ftol` or on a step
`≤ xtol + rtol * |x|`; `.singular` if two consecutive values coincide. -/
abbrev secant (f : R → R) (x0 x1 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.secant f x0 x1 cfg

/-- Newton's method from `x0`. `fdf x = (f x, f' x)` returns the value and the derivative
together (this is what automatic differentiation produces). Stops on `|f x| ≤ ftol` or on a step
`≤ xtol + rtol * |x|`; `.singular` on a zero derivative. -/
abbrev newton (fdf : R → R × R) (x0 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.newton fdf x0 cfg

/-! ## Systems -/

/-- Damped Newton for `F x = 0`, `F : R^[I] → R^[I]`. `fjac x = (F x, DF x)` returns the residual
and the dense Jacobian (row `i` is the gradient of component `i`). Each step solves
`DF x • Δ = -F x` by LU and backtracks (halving `Δ` at most `maxDamping` times) until
`‖F (x + Δ)‖` decreases. Stops on `‖F x‖ ≤ ftol` or on a step `≤ xtol + rtol * ‖x‖`;
`.singular` if the LU factorization meets a zero pivot. -/
abbrev newtonSystem {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x0 : R^[I]) (cfg : Config R := {})
    (maxDamping : ℕ := 10) : Result (R^[I]) :=
  Impl.Roots.newtonSystem fjac x0 cfg maxDamping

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
theorem newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fjac x).2)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (newtonSystem fjac x0 cfg 0).iterations,
        (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
      (newtonSystem fjac x0 cfg 0).x = xs (newtonSystem fjac x0 cfg 0).iterations :=
    Spec.Roots.newtonSystem_step fjac x0 cfg hinv

end SciLeanReborn.Roots
