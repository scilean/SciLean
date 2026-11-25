module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# One-point and two-point iterations: the exact recurrences

The maps iterated by `Roots.newton`, `Roots.secant`, `Roots.fixedPoint`, `Roots.whittaker` and
`Roots.chord`, written on `ℝ`, and the hypotheses of the theorems about them in
`SciLean.RootFinding.Spec`. Mathlib only: no NumLean, no `Impl`.

The hypotheses ask for a derivative only on the interval where the iterates stay, given as a
function `f'` with `HasDerivWithinAt`, and never for a second derivative: where the classical
statements bound `f''`, these bound the Lipschitz constant of `f'`.
-/

@[expose] public section

namespace SciLean.Roots

/-- The Newton map with the derivative given as a function `f'`: $x ↦ x - f(x) / f'(x)$.
`newtonStep f` is `newtonMap f (deriv f)`. -/
noncomputable def newtonMap (f f' : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / f' x

/-- The secant step from the previous point `xp` and the current point `x`, written as
`Roots.secant` computes it: $x - f(x) (x - x_p) / (f(x) - f(x_p))$. -/
noncomputable def secantStep (f : ℝ → ℝ) (xp x : ℝ) : ℝ := x - f x * (x - xp) / (f x - f xp)

/-- The secant sequence from `x0` and `x1`: $x_{n+2}$ is the secant step from $x_n$ and
$x_{n+1}$. -/
noncomputable def secantSeq (f : ℝ → ℝ) (x0 x1 : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => x0
  | 1 => x1
  | n + 2 => secantStep f (secantSeq f x0 x1 n) (secantSeq f x0 x1 (n + 1))

/-- The chord step with the fixed point `c`: the secant step from `c` to `x`, so
$x - f(x) (x - c) / (f(x) - f(c))$. -/
noncomputable def chordStep (f : ℝ → ℝ) (c x : ℝ) : ℝ := x - f x * (x - c) / (f x - f c)

/-- Whittaker's step with the fixed slope `lam`: $x ↦ x - f(x) / λ$. -/
noncomputable def whittakerStep (f : ℝ → ℝ) (lam x : ℝ) : ℝ := x - f x / lam

/-- Bounds on the derivative on a set `s`: `f'` is the derivative of `f` within `s`, it is at
least `m > 0` in absolute value, and it is `L`-Lipschitz. These replace "twice continuously
differentiable near a simple root" in the local theorems, with `s` an interval around the root and
`L` in place of a bound on $|f''|$. -/
structure DerivBoundsOn (f f' : ℝ → ℝ) (s : Set ℝ) (m L : ℝ) : Prop where
  /-- `f'` is the derivative of `f` within `s`. -/
  hasDerivWithinAt : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x
  /-- The lower bound is positive. -/
  pos : 0 < m
  /-- The Lipschitz constant is nonnegative (automatic unless `s` has at most one point). -/
  nonneg : 0 ≤ L
  /-- $m ≤ |f'(x)|$ on `s`. -/
  le_abs_deriv : ∀ x ∈ s, m ≤ |f' x|
  /-- $|f'(x) - f'(y)| ≤ L |x - y|$ on `s`. -/
  lipschitz : ∀ x ∈ s, ∀ y ∈ s, |f' x - f' y| ≤ L * |x - y|

/-- Fourier's conditions on $[a, b]$, in the case where `f` is increasing and convex: `f'` is the
derivative of `f` within $[a, b]$, it is positive and nondecreasing, and `f` goes from negative at
`a` to positive at `b`. Then Newton's method started at `b`, and the chord method started at `a`
with the fixed point `b`, converge monotonically to the only root in $[a, b]$.

This is case (𝓗)₁ of the classical statement without its $f ∈ C^2$ and $f'' > 0$: a nondecreasing
`f'` is all the convexity the proofs use. The three other cases (`f` decreasing, or concave) come
from this one with `-f` or `x ↦ f (-x)`. -/
structure FourierConditions (f f' : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The interval is not degenerate. -/
  lt : a < b
  /-- `f'` is the derivative of `f` within $[a, b]$ (one-sided at the ends). -/
  hasDerivWithinAt : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x
  /-- $f' > 0$ on $[a, b]$. -/
  deriv_pos : ∀ x ∈ Set.Icc a b, 0 < f' x
  /-- `f'` is nondecreasing on $[a, b]$, so `f` is convex there. -/
  deriv_mono : MonotoneOn f' (Set.Icc a b)
  /-- $f(a) < 0$. -/
  left_neg : f a < 0
  /-- $0 < f(b)$. -/
  right_pos : 0 < f b

end SciLean.Roots
