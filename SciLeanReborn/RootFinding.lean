module

public import SciLeanReborn.Basic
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

/-- Stopping tolerances and the iteration limit. The step/bracket test is
`|Δx| ≤ xtol + rtol * |x|`; the residual test `|f x| ≤ ftol` is used by the open methods and by
`newtonSystem` (with the Euclidean norm) and is ignored by the bracketing methods, so that their
bracket guarantee holds unconditionally. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Absolute tolerance on the root. -/
  xtol : R := 0
  /-- Relative tolerance on the root. -/
  rtol : R := 1e-12
  /-- Residual tolerance for the open methods and for systems. -/
  ftol : R := 0
  /-- Maximum number of iterations. -/
  maxIter : ℕ := 100

/-- Why a root finder stopped. -/
inductive Status where
  /-- The stopping test passed. -/
  | converged
  /-- `maxIter` iterations without passing the stopping test. -/
  | maxIter
  /-- The bracket is invalid: `f a * f b > 0`. -/
  | noBracket
  /-- A Newton or secant step hit a zero derivative (or a singular Jacobian). -/
  | singular
  deriving Repr, DecidableEq, Inhabited

/-- The result of a root finder: the point, the residual there, why it stopped, and how much
work it did. `X` is `R` for scalar equations and `R^[I]` for systems. -/
structure Result (X : Type) where
  /-- The computed root (or the last iterate). -/
  x : X
  /-- `f x`, the residual at `x`. -/
  fx : X
  /-- Why the method stopped. -/
  status : Status
  /-- Number of iterations taken. -/
  iterations : ℕ
  /-- Number of evaluations of `f` (and of the derivative, for the methods that use one). -/
  evals : ℕ

/-- Whether the method reports success. -/
def Result.converged {X : Type} (r : Result X) : Bool := r.status = .converged

/-! ## Bracketing methods -/

/-- Bisection on `[a, b]` with `f a * f b ≤ 0`. Halves the bracket until its width is
`≤ xtol + rtol * |x|`; returns the midpoint of the final bracket. Robust, linear convergence. -/
def bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R := by
  sorry

/-- Brent–Dekker on `[a, b]` with `f a * f b ≤ 0`: inverse quadratic interpolation and secant
steps, falling back to bisection, with the bracket maintained throughout. Superlinear on smooth
functions and never worse than bisection. The default scalar root finder. -/
def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R := by
  sorry

/-- Find a zero of `f` in the bracket `[a, b]`. Currently `brent`. -/
@[inline] def findZero (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  brent f a b cfg

/-! ## Open methods -/

/-- Secant method from the two starting points `x0`, `x1`. Stops on `|f x| ≤ ftol` or on a step
`≤ xtol + rtol * |x|`; `.singular` if two consecutive values coincide. -/
def secant (f : R → R) (x0 x1 : R) (cfg : Config R := {}) : Result R := by
  sorry

/-- Newton's method from `x0`. `fdf x = (f x, f' x)` returns the value and the derivative
together (this is what automatic differentiation produces). Stops on `|f x| ≤ ftol` or on a step
`≤ xtol + rtol * |x|`; `.singular` on a zero derivative. -/
def newton (fdf : R → R × R) (x0 : R) (cfg : Config R := {}) : Result R := by
  sorry

/-! ## Systems -/

/-- Damped Newton for `F x = 0`, `F : R^[I] → R^[I]`. `fjac x = (F x, DF x)` returns the residual
and the dense Jacobian (row `i` is the gradient of component `i`). Each step solves
`DF x • Δ = -F x` by LU and backtracks (halving `Δ` at most `maxDamping` times) until
`‖F (x + Δ)‖` decreases. Stops on `‖F x‖ ≤ ftol` or on a step `≤ xtol + rtol * ‖x‖`;
`.singular` if the LU factorization meets a zero pivot. -/
def newtonSystem {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x0 : R^[I]) (cfg : Config R := {})
    (maxDamping : ℕ := 10) : Result (R^[I]) := by
  sorry

/-! ## Specification

All statements are at `R := ℝ`, about the functions above. -/

/-- The exact Newton step. -/
noncomputable def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x

/-- Bisection always returns the midpoint of a bracket that has been halved `iterations` times,
so a root is within `(b - a) / 2 ^ (iterations + 1)` of the result, whatever the status.
Proof: bracket invariant `f aₖ * f bₖ ≤ 0`, exact width, then the intermediate value theorem. -/
theorem bisection_error_le (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(bisection f a b cfg).x - x| ≤ (b - a) / 2 ^ ((bisection f a b cfg).iterations + 1) := by
  sorry

/-- When bisection reports `converged`, the result is within the requested tolerance of a root.
Proof: `bisection_error_le` and the stopping test. -/
theorem bisection_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (bisection f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(bisection f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(bisection f a b cfg).x| := by
  sorry

/-- Brent maintains a sign-changing bracket inside `[a, b]`, so a converged result is within the
requested tolerance of a root. Proof: bracket invariant of every Brent step (interpolation,
secant and bisection all land inside the current bracket), then the intermediate value theorem. -/
theorem brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (brent f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(brent f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(brent f a b cfg).x| := by
  sorry

/-- Bracketing methods report `noBracket` exactly when the endpoint values have the same strict
sign. Proof: by definition. -/
theorem brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) :
    (brent f a b cfg).status = .noBracket ↔ 0 < f a * f b := by
  sorry

/-- Residual bookkeeping: `fx` is the function value at the returned point (all scalar methods).
Proof: by definition. -/
theorem newton_fx (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (newton fdf x0 cfg).fx = (fdf (newton fdf x0 cfg).x).1 := by
  sorry

/-- `newton` computes the textbook recurrence: with the tolerances off (so only `maxIter`
stops it) and no zero derivative met, the result is the `maxIter`-th Newton iterate of `x0`.
Proof: unfold the loop. -/
theorem newton_eq_iterate (f : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0) (hf : cfg.ftol = 0)
    (h : (newton (fun x => (f x, deriv f x)) x0 cfg).status = .maxIter) :
    (newton (fun x => (f x, deriv f x)) x0 cfg).x = Nat.iterate (newtonStep f) cfg.maxIter x0 := by
  sorry

/-- A converged Newton result has a small residual. Proof: the stopping test. -/
theorem newton_converged (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
    (h : (newton fdf x0 cfg).status = .converged) :
    |(fdf (newton fdf x0 cfg).x).1| ≤ cfg.ftol := by
  sorry

/-- Local quadratic convergence of the Newton step at a simple root of a `C²` function:
`|newtonStep f x - x*| ≤ C * |x - x*|²` near `x*`. Proof: Taylor with Lagrange remainder
(`taylor_mean_remainder_lagrange`) around `x`, evaluated at `x*`. -/
theorem newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (h1 : deriv f z ≠ 0) :
    ∃ δ > 0, ∃ C, ∀ x, |x - z| < δ → |newtonStep f x - z| ≤ C * |x - z| ^ 2 := by
  sorry

/-- With `maxDamping = 0`, `newtonSystem` computes the undamped Newton iterates: every step
`Δ = x' - x` solves `DF x *ᵥ Δ = -F x` (the Jacobians along the way being invertible).
Proof: unfold the loop; the LU solve satisfies `A *ᵥ (solve A b) = b` for invertible `A`. -/
theorem newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fjac x).2)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (newtonSystem fjac x0 cfg 0).iterations,
        (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
      (newtonSystem fjac x0 cfg 0).x = xs (newtonSystem fjac x0 cfg 0).iterations := by
  sorry

end SciLeanReborn.Roots
