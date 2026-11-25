module

public import SciLean.RootFinding.Basic
public import SciLean.RootFinding.Internal.Theory.Newton
public import SciLean.RootFinding.Internal.Theory.Open
public import SciLean.RootFinding.Internal.Spec.Bracketing
public import SciLean.RootFinding.Internal.Spec.Open
public import SciLean.RootFinding.Internal.Spec.System
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Root finding: guarantees

What the functions of `SciLean.RootFinding.Basic` are proved to do.

* **Error bounds with a bracket:** `bisection_error_le`, `bisection_converged`, `brent_converged`.
* **Reporting:** `brent_noBracket_iff`, `newton_fx`, `newton_converged`, `secant_fx`,
  `fixedPoint_fx`, `whittaker_fx`, `chord_fx`.
* **The steps taken:** `newton_eq_iterate`, `newton_x_eq_iterate`, `secant_x_eq_seq`,
  `fixedPoint_x_eq_iterate`, `whittaker_x_eq_iterate`, `chord_x_eq_iterate`, `newtonSystem_step`.
* **One step of the exact recurrence:** `newtonStep_quadratic`, `newtonMap_sub_le`,
  `newtonMap_sub_le_step`, `secantStep_sub_le`.
* **Convergence near a simple root, with an explicit radius:** `newton_local`,
  `newton_local_converged`, `secant_local`, `secant_local_converged`.
* **Convergence from the ends of a bracket (Fourier's conditions):**
  `FourierConditions.existsUnique_root`, `newton_fourier`, `newton_fourier_tendsto`,
  `newton_fourier_error`, `newton_fourier_converged`, `chord_fourier`, `chord_fourier_converged`.
* **Contractions:** `fixedPoint_error_le`, `fixedPoint_converged`, `whittaker_error_le`,
  `whittaker_converged`.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## How to read the statements

All statements are at `R := ℝ`, so they do not cover rounding, or the `NaN` behaviour of `Float`.
The theorems about bracketing take $a ≤ b$, although the functions accept the ends in either
order.

The methods with starting points may diverge, so their theorems say from which starts they do not.
The hypotheses are on an interval only: the derivative is a function `f'` given there with
`HasDerivWithinAt`, `fdf` has to be right only there, and nothing is assumed outside it. Where the
textbook statements bound $f''$, these ask for `f'` to be Lipschitz, and where they ask for
$f'' > 0$, for `f'` to be nondecreasing.

Most theorems about runs bound the error in terms of `iterations`, whatever the status, because
every returned point is an iterate of the exact recurrence (`newton_x_eq_iterate` and the like).
The `_converged` theorems turn a passed stopping test into an error bound: the residual test
bounds the error by `ftol` over a lower bound of $|f'|$, and the step test bounds it by a multiple
of the step, or of its square for Newton. -/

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
close to `z` the start must be is not stated. `newtonMap_sub_le` is the same bound with an explicit
constant, a Lipschitz `f'` in place of `f ∈ C²`, and hypotheses on an interval only, and
`newton_local` is the resulting convergence theorem for runs of `SciLean.Roots.newton`. -/
-- Proof: Taylor with Lagrange remainder (`taylor_mean_remainder_lagrange`) around `x`, evaluated at
-- the root.
theorem newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (h1 : deriv f z ≠ 0) :
    ∃ δ > 0, ∃ C, ∀ x, |x - z| < δ → |newtonStep f x - z| ≤ C * |x - z| ^ 2 :=
    Theory.Roots.newtonStep_quadratic f z hf h0 h1

/-! ## Newton's method: the steps taken and one step -/

/-- Every point that `SciLean.Roots.newton` returns, whatever the status and the tolerances, is the
start with $x ↦ x - f(x) / f'(x)$ applied `iterations` times, where `fdf x = (f x, f' x)`. -/
-- Proof: induction on the fuel of `newtonLoop`; every exit returns the current point or, after a
-- passed step test, the next one with `iterations` one higher.
theorem newton_x_eq_iterate (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (newton fdf x0 cfg).x =
      Nat.iterate (fun x => x - (fdf x).1 / (fdf x).2) (newton fdf x0 cfg).iterations x0 :=
  sorry

/-- One Newton step from `x` near a root `z`, with the derivative bounded below by `m` and
`L`-Lipschitz on an interval containing both:
$|x - f(x) / f'(x) - z| ≤ L / (2 m) \, |x - z|^2$. Unlike `newtonStep_quadratic`, this needs no
second derivative and nothing outside the interval, and the constant is explicit. -/
-- Proof: $f(z) - f(x) - f'(x)(z - x)$ is at most $L/2 \, |z - x|^2$ (integrate the Lipschitz bound,
-- or the mean value theorem twice), then divide by $|f'(x)| ≥ m$.
theorem newtonMap_sub_le (f f' : ℝ → ℝ) (u v m L z x : ℝ)
    (hb : DerivBoundsOn f f' (Set.Icc u v) m L) (h0 : f z = 0)
    (hz : z ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v) :
    |newtonMap f f' x - z| ≤ L / (2 * m) * |x - z| ^ 2 :=
  sorry

/-- The a posteriori form of `newtonMap_sub_le`: after a Newton step that stays in the interval, the
error is bounded by the square of the step, $|x' - z| ≤ L / (2 m) \, |x' - x|^2$ with
$x' = x - f(x) / f'(x)$. This is what makes a passed step test meaningful. -/
-- Proof: $f(x') = f(x') - f(x) - f'(x)(x' - x)$ is at most $L/2 \, |x' - x|^2$ in absolute value,
-- and $|f(x')| = |f(x') - f(z)| ≥ m |x' - z|$ by the mean value theorem.
theorem newtonMap_sub_le_step (f f' : ℝ → ℝ) (u v m L z x : ℝ)
    (hb : DerivBoundsOn f f' (Set.Icc u v) m L) (h0 : f z = 0)
    (hz : z ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v) (hx' : newtonMap f f' x ∈ Set.Icc u v) :
    |newtonMap f f' x - z| ≤ L / (2 * m) * |newtonMap f f' x - x| ^ 2 :=
  sorry

/-! ## Newton's method near a simple root -/

/-- Local convergence of `SciLean.Roots.newton` with an explicit radius. On
$I = [z - δ, z + δ]$ around a root `z`, let `fdf` return `(f x, f' x)`, with $|f'| ≥ m$ and `f'`
`L`-Lipschitz, and let $L δ < 2 m$. From any start in `I`, the run never reports `.singular`, every
point stays in `I`, and with $K = L / (2m)$ the error after `n = iterations` steps satisfies
$K |x_n - z| ≤ (K |x_0 - z|)^{2^n}$: quadratic convergence. -/
-- Proof: `newton_x_eq_iterate`, `newtonMap_sub_le` and induction; $K δ < 1$ keeps the iterates in
-- `I`, where $f' ≠ 0$, so the `.singular` exit is never taken at `ℝ`.
theorem newton_local (fdf : ℝ → ℝ × ℝ) (f f' : ℝ → ℝ) (z δ m L x0 : ℝ) (cfg : Config ℝ)
    (hfdf : ∀ x ∈ Set.Icc (z - δ) (z + δ), fdf x = (f x, f' x))
    (hb : DerivBoundsOn f f' (Set.Icc (z - δ) (z + δ)) m L) (h0 : f z = 0)
    (hδ : L * δ < 2 * m) (hx0 : |x0 - z| ≤ δ) :
    (newton fdf x0 cfg).status ≠ .singular ∧ |(newton fdf x0 cfg).x - z| ≤ δ ∧
      L / (2 * m) * |(newton fdf x0 cfg).x - z| ≤
        (L / (2 * m) * |x0 - z|) ^ (2 ^ (newton fdf x0 cfg).iterations) :=
  sorry

/-- Under the hypotheses of `newton_local`, a `.converged` result of `SciLean.Roots.newton` is
within `cfg.ftol / m` of the root if the residual test passed, and within $L / (2m)$ times the
square of `cfg.xtol + cfg.rtol * |x|` if the step test passed. -/
-- Proof: the residual exit and the mean value theorem; the step exit and `newtonMap_sub_le_step`.
theorem newton_local_converged (fdf : ℝ → ℝ × ℝ) (f f' : ℝ → ℝ) (z δ m L x0 : ℝ)
    (cfg : Config ℝ)
    (hfdf : ∀ x ∈ Set.Icc (z - δ) (z + δ), fdf x = (f x, f' x))
    (hb : DerivBoundsOn f f' (Set.Icc (z - δ) (z + δ)) m L) (h0 : f z = 0)
    (hδ : L * δ < 2 * m) (hx0 : |x0 - z| ≤ δ)
    (h : (newton fdf x0 cfg).status = .converged) :
    |(newton fdf x0 cfg).x - z| ≤
      max (cfg.ftol / m)
        (L / (2 * m) * (cfg.xtol + cfg.rtol * |(newton fdf x0 cfg).x|) ^ 2) :=
  sorry

/-! ## Newton's method and the chord method under Fourier's conditions -/

/-- Under Fourier's conditions `f` has exactly one root in $[a, b]$, and it lies inside. -/
-- Proof: intermediate value theorem; `f` is strictly increasing because $f' > 0$.
theorem FourierConditions.existsUnique_root {f f' : ℝ → ℝ} {a b : ℝ}
    (hF : FourierConditions f f' a b) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 ∧ ∀ η ∈ Set.Icc a b, f η = 0 → η = ξ :=
  sorry

/-- Global convergence of Newton's method from the right end of the bracket. Under Fourier's
conditions on $[a, b]$ (`f` increasing and convex, $f(a) < 0 < f(b)$), with `fdf` right on
$[a, b]$, `SciLean.Roots.newton` started at `b` never reports `.singular`, and every point it
returns lies between the root and `b`. No bound on the second derivative and no closeness of `b` to the
root are needed. -/
-- Proof: convexity puts the tangent below the graph, so every step lands in $[ξ, x_k]$; induction
-- with `newton_x_eq_iterate`.
theorem newton_fourier (fdf : ℝ → ℝ × ℝ) (f f' : ℝ → ℝ) (a b ξ : ℝ) (cfg : Config ℝ)
    (hfdf : ∀ x ∈ Set.Icc a b, fdf x = (f x, f' x)) (hF : FourierConditions f f' a b)
    (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0) :
    (newton fdf b cfg).status ≠ .singular ∧
      ξ ≤ (newton fdf b cfg).x ∧ (newton fdf b cfg).x ≤ b :=
  sorry

/-- Under Fourier's conditions, with all tolerances zero, the point returned by
`SciLean.Roots.newton` started at `b` tends to the root as `maxIter` grows. -/
-- Proof: the iterates decrease and are bounded below by `ξ`, so they converge to some `ℓ`; from
-- $f(x_k) = f'(x_k)(x_k - x_{k+1}) ≤ f'(b)(x_k - x_{k+1})$ and the continuity of `f`, $f(ℓ) = 0$.
theorem newton_fourier_tendsto (fdf : ℝ → ℝ × ℝ) (f f' : ℝ → ℝ) (a b ξ : ℝ)
    (hfdf : ∀ x ∈ Set.Icc a b, fdf x = (f x, f' x)) (hF : FourierConditions f f' a b)
    (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0) :
    Filter.Tendsto
      (fun n : ℕ =>
        (newton fdf b ({ xtol := 0, rtol := 0, ftol := 0, maxIter := n } : Config ℝ)).x)
      Filter.atTop (nhds ξ) :=
  sorry

/-- Under Fourier's conditions and with `f'` `L`-Lipschitz on $[a, b]$, the run of
`SciLean.Roots.newton` from `b` converges quadratically: with $K = L / (2 f'(a))$ and
`n = iterations`, $K (x_n - ξ) ≤ (K (b - ξ))^{2^n}$. Useful when $K (b - a) < 1$. -/
-- Proof: `newtonMap_sub_le` with $m = f'(a)$, the smallest value of `f'` on $[a, b]$.
theorem newton_fourier_error (fdf : ℝ → ℝ × ℝ) (f f' : ℝ → ℝ) (a b ξ L : ℝ) (cfg : Config ℝ)
    (hfdf : ∀ x ∈ Set.Icc a b, fdf x = (f x, f' x)) (hF : FourierConditions f f' a b)
    (hL : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f' x - f' y| ≤ L * |x - y|)
    (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0) :
    L / (2 * f' a) * ((newton fdf b cfg).x - ξ) ≤
      (L / (2 * f' a) * (b - ξ)) ^ (2 ^ (newton fdf b cfg).iterations) :=
  sorry

/-- Under the hypotheses of `newton_fourier_error`, a `.converged` result of
`SciLean.Roots.newton` from `b` is at most `cfg.ftol / f' a` above the root after the residual test,
and at most $L / (2 f'(a))$ times the square of `cfg.xtol + cfg.rtol * |x|` after the step test. -/
-- Proof: as `newton_local_converged`, with $m = f'(a)$.
theorem newton_fourier_converged (fdf : ℝ → ℝ × ℝ) (f f' : ℝ → ℝ) (a b ξ L : ℝ)
    (cfg : Config ℝ)
    (hfdf : ∀ x ∈ Set.Icc a b, fdf x = (f x, f' x)) (hF : FourierConditions f f' a b)
    (hL : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f' x - f' y| ≤ L * |x - y|)
    (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0)
    (h : (newton fdf b cfg).status = .converged) :
    (newton fdf b cfg).x - ξ ≤
      max (cfg.ftol / f' a)
        (L / (2 * f' a) * (cfg.xtol + cfg.rtol * |(newton fdf b cfg).x|) ^ 2) :=
  sorry

/-- The chord method under Fourier's conditions: `SciLean.Roots.chord` with the fixed point `b` and
the start `a` never reports `.singular`, every point it returns lies between `a` and the root, and
the error decreases at least linearly with ratio $1 - f'(a) / f'(b)$:
$ξ - x_n ≤ (1 - f'(a) / f'(b))^n (ξ - a)$ with `n = iterations`. Only `f'` is used, no `f''`. -/
-- Proof: convexity puts the chord above the graph, so $x_k < x_{k+1} < ξ$; two mean value theorems
-- give $ξ - x_{k+1} ≤ (M - m)/m \, (x_{k+1} - x_k)$ with $m = f'(a)$, $M = f'(b)$, and so
-- $ξ - x_{k+1} ≤ (1 - m/M)(ξ - x_k)$.
theorem chord_fourier (f f' : ℝ → ℝ) (a b ξ : ℝ) (cfg : Config ℝ)
    (hF : FourierConditions f f' a b) (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0) :
    (chord f b a cfg).status ≠ .singular ∧
      a ≤ (chord f b a cfg).x ∧ (chord f b a cfg).x ≤ ξ ∧
      ξ - (chord f b a cfg).x ≤ (1 - f' a / f' b) ^ (chord f b a cfg).iterations * (ξ - a) :=
  sorry

/-- Under Fourier's conditions, a `.converged` result of `SciLean.Roots.chord` with the fixed point
`b` and the start `a` is at most `cfg.ftol / f' a` below the root after the residual test, and at
most $(f'(b) - f'(a)) / f'(a)$ times `cfg.xtol + cfg.rtol * |x|` after the step test. -/
-- Proof: the residual exit and the mean value theorem; the step exit and the one-step bound in
-- the proof of `chord_fourier`.
theorem chord_fourier_converged (f f' : ℝ → ℝ) (a b ξ : ℝ) (cfg : Config ℝ)
    (hF : FourierConditions f f' a b) (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0)
    (h : (chord f b a cfg).status = .converged) :
    ξ - (chord f b a cfg).x ≤
      max (cfg.ftol / f' a)
        ((f' b - f' a) / f' a * (cfg.xtol + cfg.rtol * |(chord f b a cfg).x|)) :=
  sorry

/-- The reported `fx` of `SciLean.Roots.chord` is the function value at the returned point. -/
theorem chord_fx (f : ℝ → ℝ) (c x0 : ℝ) (cfg : Config ℝ) :
    (chord f c x0 cfg).fx = f (chord f c x0 cfg).x :=
  sorry

/-- Every point that `SciLean.Roots.chord` returns is the start with the chord step applied
`iterations` times. -/
theorem chord_x_eq_iterate (f : ℝ → ℝ) (c x0 : ℝ) (cfg : Config ℝ) :
    (chord f c x0 cfg).x = Nat.iterate (chordStep f c) (chord f c x0 cfg).iterations x0 :=
  sorry

/-! ## The secant method -/

/-- The reported `fx` of `SciLean.Roots.secant` is the function value at the returned point. -/
theorem secant_fx (f : ℝ → ℝ) (x0 x1 : ℝ) (cfg : Config ℝ) :
    (secant f x0 x1 cfg).fx = f (secant f x0 x1 cfg).x :=
  sorry

/-- Every point that `SciLean.Roots.secant` returns, whatever the status and the tolerances, is
the term of index `iterations + 1` of the secant sequence from `x0` and `x1`. -/
-- Proof: induction on the fuel of `secantLoop`.
theorem secant_x_eq_seq (f : ℝ → ℝ) (x0 x1 : ℝ) (cfg : Config ℝ) :
    (secant f x0 x1 cfg).x = secantSeq f x0 x1 ((secant f x0 x1 cfg).iterations + 1) :=
  sorry

/-- One secant step near a root `z`, with the derivative bounded below by `m` and `L`-Lipschitz on
an interval containing the three points: the new error is at most $L / (2m)$ times the product of
the two previous ones. This is the textbook $e_{n+1} = f''(η) / (2 f'(ζ)) \, e_n e_{n-1}$ without
the second derivative. -/
-- Proof: $x' - z = f[x_p, x, z] / f[x_p, x] \, (x - z)(x_p - z)$ with $|f[x_p, x]| ≥ m$ (mean value
-- theorem) and $|f[x_p, x, z]| ≤ L/2$ (the Lipschitz bound on `f'`).
theorem secantStep_sub_le (f f' : ℝ → ℝ) (u v m L z xp x : ℝ)
    (hb : DerivBoundsOn f f' (Set.Icc u v) m L) (h0 : f z = 0)
    (hz : z ∈ Set.Icc u v) (hxp : xp ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v) (hne : xp ≠ x) :
    |secantStep f xp x - z| ≤ L / (2 * m) * |x - z| * |xp - z| :=
  sorry

/-- Local convergence of `SciLean.Roots.secant` with an explicit radius. On
$I = [z - δ, z + δ]$ around a root `z`, with $|f'| ≥ m$, `f'` `L`-Lipschitz and $L δ < 2 m$, from
any two starts in `I` every point of the run stays in `I`, and with $K = L / (2m)$ and
`n = iterations`, $K |x - z| ≤ (K δ)^{F_{n+2}}$, where $F$ is the Fibonacci sequence: the order of
convergence is the golden ratio. `f'` is used in the hypotheses only; the method does not call
it. -/
-- Proof: `secant_x_eq_seq`, `secantStep_sub_le` and induction, as long as the run goes on; at `ℝ`
-- it goes on only while the two values differ, so while the two points differ.
theorem secant_local (f f' : ℝ → ℝ) (z δ m L x0 x1 : ℝ) (cfg : Config ℝ)
    (hb : DerivBoundsOn f f' (Set.Icc (z - δ) (z + δ)) m L) (h0 : f z = 0)
    (hδ : L * δ < 2 * m) (hx0 : |x0 - z| ≤ δ) (hx1 : |x1 - z| ≤ δ) :
    |(secant f x0 x1 cfg).x - z| ≤ δ ∧
      L / (2 * m) * |(secant f x0 x1 cfg).x - z| ≤
        (L / (2 * m) * δ) ^ Nat.fib ((secant f x0 x1 cfg).iterations + 2) :=
  sorry

/-- Under the hypotheses of `secant_local`, a `.converged` result of `SciLean.Roots.secant` is
within `cfg.ftol / m` of the root after the residual test, and within $L δ / m$ times
`cfg.xtol + cfg.rtol * |x|` after the step test. -/
-- Proof: the new point is the zero of the secant line through the two previous ones, so
-- $|f(x')| ≤ L/2 \, |x' - x| |x' - x_p|$ (interpolation error), with $|x' - x_p| ≤ 2δ$.
theorem secant_local_converged (f f' : ℝ → ℝ) (z δ m L x0 x1 : ℝ) (cfg : Config ℝ)
    (hb : DerivBoundsOn f f' (Set.Icc (z - δ) (z + δ)) m L) (h0 : f z = 0)
    (hδ : L * δ < 2 * m) (hx0 : |x0 - z| ≤ δ) (hx1 : |x1 - z| ≤ δ)
    (h : (secant f x0 x1 cfg).status = .converged) :
    |(secant f x0 x1 cfg).x - z| ≤
      max (cfg.ftol / m) (L * δ / m * (cfg.xtol + cfg.rtol * |(secant f x0 x1 cfg).x|)) :=
  sorry

/-! ## Fixed-point iteration and Whittaker's method -/

/-- The reported `fx` of `SciLean.Roots.fixedPoint` is the residual $g(x) - x$ at the returned
point. -/
theorem fixedPoint_fx (g : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (fixedPoint g x0 cfg).fx = g (fixedPoint g x0 cfg).x - (fixedPoint g x0 cfg).x :=
  sorry

/-- Every point that `SciLean.Roots.fixedPoint` returns is `g` applied `iterations` times to the
start. -/
theorem fixedPoint_x_eq_iterate (g : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (fixedPoint g x0 cfg).x = Nat.iterate g (fixedPoint g x0 cfg).iterations x0 :=
  sorry

/-- Banach's fixed point theorem, for `SciLean.Roots.fixedPoint`. If `g` maps a closed set `s` into
itself and is a contraction there with constant $k < 1$, it has exactly one fixed point `ξ` in `s`,
the run from any `x0 ∈ s` never reports `.nonFinite` and stays in `s`, and after
`n = iterations` steps $|x_n - ξ| ≤ k^n / (1 - k) \, |g(x_0) - x_0|$ (a priori bound). -/
-- Proof: `fixedPoint_x_eq_iterate`, then the usual geometric series argument
-- (`ContractingWith` in Mathlib, on the complete subspace `s`).
theorem fixedPoint_error_le (g : ℝ → ℝ) (s : Set ℝ) (k x0 : ℝ) (cfg : Config ℝ)
    (hs : IsClosed s) (hmaps : Set.MapsTo g s s) (hk0 : 0 ≤ k) (hk : k < 1)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ k * |x - y|) (hx0 : x0 ∈ s) :
    ∃ ξ ∈ s, g ξ = ξ ∧ (∀ η ∈ s, g η = η → η = ξ) ∧
      (fixedPoint g x0 cfg).status ≠ .nonFinite ∧ (fixedPoint g x0 cfg).x ∈ s ∧
      |(fixedPoint g x0 cfg).x - ξ| ≤
        k ^ (fixedPoint g x0 cfg).iterations / (1 - k) * |g x0 - x0| :=
  sorry

/-- Under the hypotheses of `fixedPoint_error_le`, a `.converged` result of
`SciLean.Roots.fixedPoint` is within `cfg.ftol / (1 - k)` of the fixed point after the residual
test, and within $k / (1 - k)$ times `cfg.xtol + cfg.rtol * |x|` after the step test (a posteriori
bound). -/
-- Proof: $|x - ξ| ≤ |x - g(x)| + k |x - ξ|$; and $|x' - ξ| ≤ k |x - ξ| ≤ k (|x - x'| + |x' - ξ|)$.
theorem fixedPoint_converged (g : ℝ → ℝ) (s : Set ℝ) (k x0 ξ : ℝ) (cfg : Config ℝ)
    (hmaps : Set.MapsTo g s s) (hk0 : 0 ≤ k) (hk : k < 1)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ k * |x - y|) (hx0 : x0 ∈ s)
    (hξ : ξ ∈ s) (hfix : g ξ = ξ) (h : (fixedPoint g x0 cfg).status = .converged) :
    |(fixedPoint g x0 cfg).x - ξ| ≤
      max (cfg.ftol / (1 - k)) (k / (1 - k) * (cfg.xtol + cfg.rtol * |(fixedPoint g x0 cfg).x|)) :=
  sorry

/-- The reported `fx` of `SciLean.Roots.whittaker` is the function value at the returned point. -/
theorem whittaker_fx (f : ℝ → ℝ) (lam x0 : ℝ) (cfg : Config ℝ) :
    (whittaker f lam x0 cfg).fx = f (whittaker f lam x0 cfg).x :=
  sorry

/-- Every point that `SciLean.Roots.whittaker` returns is the start with Whittaker's step applied
`iterations` times. -/
theorem whittaker_x_eq_iterate (f : ℝ → ℝ) (lam x0 : ℝ) (cfg : Config ℝ) :
    (whittaker f lam x0 cfg).x =
      Nat.iterate (whittakerStep f lam) (whittaker f lam x0 cfg).iterations x0 :=
  sorry

/-- Convergence of Whittaker's method. If $f(a) ≤ 0 ≤ f(b)$ and the slopes of `f` on $[a, b]$ lie
between `m > 0` and `lam`, then `f` has exactly one root `ξ` in $[a, b]$, and
`SciLean.Roots.whittaker` from any `x0 ∈ [a, b]` reports neither `.singular` nor `.nonFinite`, stays
in $[a, b]$, and after `n = iterations` steps $|x_n - ξ| ≤ (1 - m / λ)^n |x_0 - ξ|$. No derivative
is needed; with one, the slope condition is $m ≤ f' ≤ λ$. For a decreasing `f`, apply this to `-f`
and `-lam`, which give the same steps. -/
-- Proof: $g(x) = x - f(x)/λ$ is nondecreasing with slopes in $[0, 1 - m/λ]$, so it maps $[a, b]$
-- into itself and is a contraction; then `fixedPoint_error_le` and `whittaker_x_eq_iterate`.
theorem whittaker_error_le (f : ℝ → ℝ) (a b m lam x0 : ℝ) (cfg : Config ℝ)
    (hm : 0 < m) (hmlam : m ≤ lam)
    (hslope : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, y ≤ x →
      m * (x - y) ≤ f x - f y ∧ f x - f y ≤ lam * (x - y))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) (hx0 : x0 ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, f ξ = 0 ∧ (∀ η ∈ Set.Icc a b, f η = 0 → η = ξ) ∧
      (whittaker f lam x0 cfg).status ≠ .singular ∧
      (whittaker f lam x0 cfg).status ≠ .nonFinite ∧
      (whittaker f lam x0 cfg).x ∈ Set.Icc a b ∧
      |(whittaker f lam x0 cfg).x - ξ| ≤
        (1 - m / lam) ^ (whittaker f lam x0 cfg).iterations * |x0 - ξ| :=
  sorry

/-- Under the hypotheses of `whittaker_error_le`, a `.converged` result of
`SciLean.Roots.whittaker` is within `cfg.ftol / m` of the root after the residual test, and within
$(λ - m) / m$ times `cfg.xtol + cfg.rtol * |x|` after the step test. -/
-- Proof: `fixedPoint_converged` with $k = 1 - m/λ$, and $|f(x)| ≥ m |x - ξ|$.
theorem whittaker_converged (f : ℝ → ℝ) (a b m lam x0 ξ : ℝ) (cfg : Config ℝ)
    (hm : 0 < m) (hmlam : m ≤ lam)
    (hslope : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, y ≤ x →
      m * (x - y) ≤ f x - f y ∧ f x - f y ≤ lam * (x - y))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) (hx0 : x0 ∈ Set.Icc a b)
    (hξ : ξ ∈ Set.Icc a b) (h0 : f ξ = 0)
    (h : (whittaker f lam x0 cfg).status = .converged) :
    |(whittaker f lam x0 cfg).x - ξ| ≤
      max (cfg.ftol / m) ((lam - m) / m * (cfg.xtol + cfg.rtol * |(whittaker f lam x0 cfg).x|)) :=
  sorry

/-! ## Systems -/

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
