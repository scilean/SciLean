/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Internal.Impl.Rule
public import SciLean.Quadrature.Internal.Impl.Gauss
public import SciLean.Quadrature.Internal.Impl.ClenshawCurtis
public import SciLean.Quadrature.Internal.Impl.Adaptive

/-!
# Quadrature: functions

The rules and the adaptive integrators. `SciLean.Quadrature` helps you choose one, and
`SciLean.Quadrature.Spec` states what they guarantee.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Rules -/

namespace Rule

variable {n : ℕ}

section Apply

variable {Y : Type} [AddGroupOps Y] [SMul R Y]

/-- Applies the rule once on $[a, b]$, computing
$(b - a)/2 · ∑_i w_i f((a + b)/2 + (b - a)/2 · x_i)$
with the nodes $x_i$ and weights $w_i$ of the rule.

* `r`: the rule, a `SciLean.Quad.Rule`.
* `f`: the integrand, called once per node.
* `a`, `b`: the ends of the interval. With `b < a` the result changes sign, as for the integral.

Returns the estimate of the integral, with no indication of its error; `integrate` provides one.
`trapezoid`, `simpson` and `clenshawCurtis` have nodes at $±1$, so they call `f` at `a` and `b`:
an integrand that is singular there gives an infinite or NaN result.

```lean
-- Simpson's rule is exact for a cubic: the integral of x³ on [0, 1].
(Quad.Rule.simpson (R := Float)).apply (fun x => x ^ 3) 0 1
-- 0.25
```
-/
def apply (r : Rule R n) (f : R → Y) (a b : R) : Y := Impl.Quad.Rule.apply r f a b

/-- Applies the rule on each of `m` equal subintervals of $[a, b]$ and adds the results. This is
the fixed-cost alternative to `integrate`: more subintervals give a smaller error, at a known cost.

* `r`: the rule, a `SciLean.Quad.Rule`.
* `m`: the number of subintervals. With `m = 0` the result is `0` and `f` is never called.
* `f`: the integrand.
* `a`, `b`: the ends of the interval. With `b < a` the result changes sign.

Returns the estimate of the integral. It makes `n * m` calls of `f`. Each subinterval is evaluated
on its own, so a rule with nodes at $±1$ calls `f` twice at each shared end: the trapezoid rule
makes `2 * m` calls, not `m + 1`.

For the error as `m` grows, see `SciLean.Quad.Rule.composite_error_le`.

```lean
(Quad.Rule.trapezoid (R := Float)).composite 100
  Float.sin 0 3.141592653589793
-- About 1.999836; the exact integral is 2.
```
-/
def composite (r : Rule R n) (m : ℕ) (f : R → Y) (a b : R) : Y :=
  Impl.Quad.Rule.composite r m f a b

end Apply

/-- Computes the `n`-point Gauss–Legendre rule and checks the result. No other `n`-point rule
reaches a higher polynomial degree: the exact rule integrates degree up to $2n - 1$ exactly. Nodes
are found by Newton's method on the Legendre polynomial $P_n$, in increasing order, and each weight
is $2 / ((1 - x^2) P_n'(x)^2)$ at the computed node. The cost is `O(n²)`.

* `n`: the number of points. `n = 0` gives the empty rule, and its check passes if `0 < δ`.
* `δ`: the tolerance of the check, the distance within which each node must have a root of $P_n$.

Returns a `SciLean.Quad.CertifiedRule`, which holds the rule even when the check fails. Its `status`
is `.success` if the check passes (see `SciLean.Quad.RuleStatus`) and `.uncertified` otherwise.

The check fails for reasons other than a bad rule, so choose `δ` with care. At `Float`, `1e-12`
passed in tests up to `n = 1000`. The check fails when:
* `δ ≤ 0`;
* `δ` is too large: the brackets around the nodes must not overlap or reach $±1$, and gaps near $±1$
  shrink like $1/n^2$ (`1e-3` passes at `n = 50` and fails at `n = 100`);
* `δ` is too small: below about `1e-16` at `Float` the brackets round to a single point, so the sign
  change cannot be seen (`1e-18` fails from `n = 2`).

`SciLean.Quad.Rule.gaussLegendre_certified` proves what `.success` means at `R := ℝ`. At `Float`
the check itself is rounded, so `.success` is strong evidence, not a proof.

```lean
let cr := Quad.Rule.gaussLegendre 5 (1e-12 : Float)
-- cr.status is .success.
cr.rule.apply Float.exp 0 1
-- About 1.718282.
```
-/
def gaussLegendre (n : ℕ) (δ : R) : CertifiedRule R n := Impl.Quad.Rule.gaussLegendre n δ

/-- Returns the pair of rules that `integrate` compares to estimate its error: a lower-order rule
and a higher-order one.

* `n`: the size of the first rule. `n = 7` gives the classical G7K15 pair (the constants of
  QUADPACK's `qk15`): the 7-point Gauss rule and its 15-point Kronrod extension, which reuses the
  Gauss nodes. For any other `n`, the first rule is `gaussLegendre n` and the second is
  `gaussLegendre (2 * n + 1)`, computed with tolerance `1e-12`. That second rule is not a Kronrod
  extension: it generally does not reuse the nodes, so it costs more. Also, the result of the check
  is ignored here, so nothing tells you if it failed.

Returns the lower-order rule first.

```lean
(Quad.Rule.gaussKronrod (R := Float) 7).2.apply Float.exp 0 1
-- About 1.718282.
```
-/
def gaussKronrod (n : ℕ) : Rule R n × Rule R (2 * n + 1) := Impl.Quad.Rule.gaussKronrod n

/-- The `n`-point Clenshaw–Curtis rule. Its nodes are the Chebyshev extreme points
$-cos(j π / (n - 1))$ in increasing order, including $±1$, and its weights come from a cosine sum.
The cost is `O(n²)`, with no check.

* `n`: the number of points. `n = 0` gives the empty rule, `n = 1` the midpoint rule (node `0`,
  weight `2`), and `n = 2` the trapezoid rule.

The rule is exact for polynomials of degree up to $n - 1$, and up to $n$ when `n` is odd. On smooth
integrands it is often close to `gaussLegendre` at the same `n`, despite the lower degree. The rules
are nested: the nodes of `n` points are among those of `2 * n - 1` points. A node that should be `0`
may come out around `6e-17` at `Float`.

```lean
-- Five points are exact up to degree 5: the integral of x⁴ on [0, 1].
(Quad.Rule.clenshawCurtis (R := Float) 5).apply
  (fun x => x ^ 4) 0 1
-- About 0.2.
```
-/
def clenshawCurtis (n : ℕ) : Rule R n := Impl.Quad.Rule.clenshawCurtis n

/-- The trapezoid rule: nodes $±1$ and weights $1, 1$. Exact for polynomials of degree up to 1. -/
def trapezoid : Rule R 2 := Impl.Quad.Rule.trapezoid

/-- Simpson's rule: nodes $-1, 0, 1$ and weights $1/3, 4/3, 1/3$. Exact for polynomials of degree up
to 3. -/
def simpson : Rule R 3 := Impl.Quad.Rule.simpson

end Rule

/-! ## Adaptive integration -/

section Integrate

variable {Y : Type} [AddGroupOps Y] [SMul R Y] [RNorm Y R]

/-- Integrates a function over $[a, b]$ to a tolerance, by adaptive Gauss–Kronrod: it keeps
bisecting the subinterval with the largest error estimate until the total estimate is small enough.

* `f`: the integrand. Its values can be scalars, tensors or products; their size is `‖·‖₂`, which
  is the Euclidean norm for tensors and products.
* `a`, `b`: the ends of the interval, both finite. With `b < a` the value is negated. With `a = b`
  the value is `0`, with `0` subintervals and no calls of `f`. An infinite end gives NaN; use
  `integrateOn` for that. A NaN end also gives NaN, and `.maxSubintervals` after the whole budget.
* `cfg`: the tolerances, the subinterval limit and the size of the rule; see `SciLean.Quad.Config`.

Returns a `SciLean.Quad.Result` whose `status` (`SciLean.Quad.Status`) is one of:
* `.converged`: `errorEstimate ≤ cfg.atol + cfg.rtol * ‖value‖₂`.
* `.maxSubintervals`: `cfg.maxSubintervals` was reached without passing that test. `value` is still
  the best estimate. A NaN estimate or a negative tolerance can never pass the test, so these also
  end here.

With the default rule each subinterval costs 15 calls of `f`, so finishing with `m` subintervals
takes `15 * (2 * m - 1)` calls.

Things to watch for:
* **An integral near zero.** With the default `atol = 0`, the tolerance shrinks with the value, so
  rounding noise never passes the test. The integral of $cos$ over a full period runs to the limit,
  5985 calls and `.maxSubintervals`. Set `cfg.atol` if the integral may vanish.
* **An estimate that misses a feature.** `errorEstimate` only sees the nodes. A narrow peak of width
  `0.1` on $[0, 10^6]$ falls between them, and the result is `value = 0` and `.converged`. Split the
  interval around any feature you know of.
* **An infinite value.** `∞ ≤ rtol * ∞` holds, so an infinite `value` can report `.converged`. Check
  that the value is finite if the integrand can blow up.

```lean
-- Scalar integrand. The result is about 2.0, .converged, 15 calls.
Quad.integrate Float.sin 0 3.141592653589793

-- A singular slope at 0 takes more subintervals (12), still fine.
Quad.integrate Float.sqrt 0 1

-- An integral that vanishes needs an absolute tolerance.
Quad.integrate Float.cos 0 (2 * 3.141592653589793)
  { atol := 1e-10 }

-- A vector-valued integrand. The value is about (0.5, 0.333333).
Quad.integrate (fun x : Float => (⊞[x, x ^ 2] : Float^[2])) 0 1
```
-/
def integrate (f : R → Y) (a b : R) (cfg : Config R := {}) : Result R Y :=
  Impl.Quad.integrate f a b cfg

/-- Integrates a function over an interval that may be unbounded, by changing variables onto a
bounded interval and calling `integrate`.

* `f`: the integrand. It must decay fast enough for the transformed integrand to be integrable near
  the ends.
* `d`: the domain, a `SciLean.Quad.Interval`.
* `cfg`: as for `integrate`; see `SciLean.Quad.Config`. The tolerances apply to the same integral
  and `evals` counts the calls of `f`, as there. The limit `maxSubintervals` is on the new variable
  $t$.

| Domain | Substitution | Range of $t$ |
|---|---|---|
| `.Icc a b` | none | $[a, b]$ |
| `.Ici a` | $x = a + t / (1 - t)$ | $[0, 1)$ |
| `.Iic b` | $x = b - t / (1 - t)$ | $[0, 1)$ |
| `.univ` | $x = t / (1 - t^2)$ | $(-1, 1)$ |

The result and its `status` are as for `integrate`, including the traps listed there. On an
unbounded domain, also watch for:
* **A divergent integral can look converged.** After many bisections a node rounds to the singular
  end of the $t$ range, where the value is infinite or NaN. The constant `1` on `.Ici 0` returns
  `value = ∞` and `.converged`, and $1/(1 + x)$ on `.Ici 0` returns NaN and `.maxSubintervals`.
* **Slow oscillation.** $sin(x)/x$ on `.Ici 0` returns NaN, because its integral does not converge
  absolutely.
* **An odd integrand on `.univ`** has integral zero, so it needs `cfg.atol`.

```lean
-- The Gaussian integral over the whole line, about 1.772454.
Quad.integrateOn (fun x => Float.exp (-x ^ 2)) .univ

-- The integral of exp(-x) over [0, ∞), about 1.0.
Quad.integrateOn (fun x => Float.exp (-x)) (.Ici 0)
```
-/
def integrateOn (f : R → Y) (d : Interval R) (cfg : Config R := {}) : Result R Y :=
  Impl.Quad.integrateOn f d cfg

end Integrate

end SciLean.Quad
