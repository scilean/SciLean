# Quadrature: design

One-dimensional integrals: rules as data, composite rules, and adaptive Gauss–Kronrod on bounded and unbounded
intervals. The area is `SciLean/Quadrature/`; the umbrella `SciLean/Quadrature.lean` maps its files, and the general
design is in [overview.md](overview.md). Composite rules are also the pilot of the statement categories
(Spec, Consistency, Stability, Convergence, Rounding).

## What it offers

- `Quad.Rule R n` (`SciLean/Quadrature/Types.lean`): nodes and weights on $[-1, 1]$, plain tensors.
  `Rule.apply` maps a rule onto $[a, b]$, `Rule.composite` applies it on `m` equal subintervals
  (`SciLean/Quadrature/Basic.lean`).
- Rule constructors: `Rule.gaussLegendre n δ` (returns a `CertifiedRule`), `Rule.gaussKronrod n`,
  `Rule.clenshawCurtis n`, `Rule.trapezoid`, `Rule.simpson`.
- `Quad.integrate f a b cfg`: adaptive Gauss–Kronrod to a tolerance; `Quad.integrateOn f d cfg` on `Interval`
  `Icc a b | Ici a | Iic b | univ` by a change of variables. Both return `Quad.Result` (`value`, `errorEstimate`,
  `status`, `subintervals`, `evals`).
- Values: any `Y` with `AddGroupOps Y` and `SMul R Y` (scalars, tensors, products, `Complex64^[I]`); the adaptive
  integrators also need `RNorm Y R`.

Not offered: boxes, simplices and other multi-dimensional domains (combine rules by tensor product), weighted rules,
tanh-sinh, extrapolation for endpoint singularities (QUADPACK's QAGS).

## Decisions

**Rules are data on the reference interval.** Nodes and weights are tensors and nothing checks them, so a rule can be
reused elsewhere (finite elements, tensor-product rules) and user rules need no proof. Properties are hypotheses of
the theorems (`Rule.ExactToDegree`, nodes in $[-1, 1]$), not fields.

**`composite` evaluates each subinterval on its own.** A rule with nodes at $±1$ calls `f` twice at each shared end
(the trapezoid rule makes `2 m` calls, not `m + 1`). The loop is one weighted sum per subinterval, which is what the
Spec and the rounding proofs follow.

**Gauss–Legendre nodes are computed and certified, not tabulated.** Node `j` is `Roots.newton` on the Legendre
three-term recurrence from the asymptotic guess $\cos((i - 1/4)π/(n + 1/2))$; the weights are
$2/((1 - x^2) P_n'(x)^2)$ at the computed nodes. Then an a-posteriori check with tolerance `δ`: $P_n$ changes sign on
every $[x_i - δ, x_i + δ]$, the brackets are disjoint, increasing and inside $(-1, 1)$, and the weight denominators are
positive. The result is a `CertifiedRule` with `status = success | uncertified`, and the rule is returned either way.
The reason: computed nodes are not exact roots, so "implementation equals the exact rule" cannot hold at `ℝ`.
With the check, `Rule.gaussLegendre_certified` proves that a `success` rule has every node within `δ` of the exact
root, and the perturbation theorems carry exactness and the error bound over with a `C δ` term. Rejected: clamping,
rescaling or tabulating nodes (no theorem would cover them), and theorems only about the exact rule (they would say
nothing about the computed one). `δ = 1e-12` passes at `Float` up to `n = 1000` in tests; too large or too small a `δ`
fails for reasons unrelated to the rule, as the docstring explains.

**Gauss–Kronrod is tabulated for `n = 7` only.** G7K15 uses the 17-digit constants of QUADPACK's `qk15`, the Gauss
nodes being the odd-indexed Kronrod nodes. For other `n`, `gaussKronrod` returns the `n`- and `(2n + 1)`-point
Gauss–Legendre rules, which is not a Kronrod extension (no node reuse, so `3n + 1` calls per subinterval). Laurie's
algorithm, and Golub–Welsch nodes for large `n`, need a symmetric tridiagonal eigensolver.

**Clenshaw–Curtis** has the Chebyshev extreme points including $±1$ and weights from a cosine sum, `O(n²)`, no check.

**Adaptive integration as in QuadGK.** The subintervals are an array-backed binary max-heap on the error estimate
(NumLean has no priority queue, gap N13); the worst subinterval is bisected until
`errorEstimate ≤ atol + rtol * rnorm value`. Each pass re-sums the heap (`O(m)`), so the sums never drift; a running
sum would be `O(1)` but drifts, and a compensated one is the alternative not taken. The error estimate is
`rnorm (K - G)` summed over the subintervals, so a vector-valued integrand uses the norm of its values.

**Tolerances add.** `atol + rtol * rnorm value`, the same combination as the other areas (QuadGK uses the max, a factor
of at most 2). Defaults `atol = 0`, `rtol = 1e-8`, `maxSubintervals = 200`, `order = 7`. With `atol = 0` an integral
near zero never converges; the docstring says to set `atol`. `a = b` returns `0` with `converged` iff `0 ≤ atol`,
so that `integrate_converged` holds.

**An estimate is never called a bound.** `converged` means the estimate passed the test; the docstrings list the ways
it misleads (a peak between the nodes, an infinite value passing `∞ ≤ rtol * ∞`).

**`integrateOn` transforms, then calls `integrate`.** $x = a + t/(1 - t)$ for half-lines and $x = t/(1 - t^2)$ for
the whole line, as QuadGK; the Gauss–Kronrod nodes are interior, so the singular ends of the $t$ range are not
evaluated until bisection rounds a node onto them. `maxSubintervals` counts in $t$, `evals` counts calls of `f`.

**Norms in statements.** Public statements use Mathlib's `‖·‖`; the Theory is stated for a continuous seminorm so that
it extends to the L2 `rnorm` of a product (whose Mathlib norm is the max norm); `rnorm` appears only where the
algorithm computes it (`integrate`, `integrateOn`), with its laws as hypotheses (`hneg`).

## Statement categories of composite rules

Composite fixed-rule quadrature is laid out by kind of statement, one public file in `SciLean/Quadrature/` each,
statements only:

| File | Statements |
|---|---|
| `CompositeSpec.lean` | the formulas at `ℝ`, any module `Y` (`Rule.apply_eq`, `Rule.composite_eq`) |
| `CompositeConsistency.lean` | `Rule.ExactToDegree` (trapezoid 1, Simpson 3, Gauss $2n - 1$), `Rule.apply_error_le` |
| `CompositeStability.lean` | perturbing the integrand (`…_sub_composite_le`) or the rule data (`…_perturb_le`) |
| `CompositeConvergence.lean` | `Rule.composite_error_le` ($O(h^{d+1})$), sharp trapezoid and Gauss bounds, Riemann sums |
| `CompositeRounding.lean` | `Rule.composite_rounding_le`, `…_eq_of_exact`, the headline `…_rounding_integral_le` |
| `IntegralSensitivity.lean` | `integral_sub_integral_le`: the problem's sensitivity, so outside the topic prefix |

- The generic constant $(W/2 + 1)/d!$ comes from Taylor with remainder and is not sharp (Simpson gets $1/3$ against
  the sharp $1/2880$). The trapezoid ($h^2/12$) and Gauss–Legendre ($(n!)^4/((2n+1)((2n)!)^3)$, through Hermite
  interpolation at the nodes) bounds keep their own proofs and sharper constants.
- Rounding is generic over NumLean's `LawfulRoundingROps` (`u = unitRoundoff R`, `η = underflowBound R`); `Float` and
  `Float32` enter only through instances. The integrand's evaluation error `εf` is a hypothesis, `g` the exact function.
- Finiteness of the grid is a separate hypothesis (`Rule.CompositeFinite`): in NumLean's model finiteness does not
  propagate through `/` or through `f`, so a finite result does not imply finite intermediates. Smallness conditions
  (`20 u < 1`, `η ≤ u`, `(n - 1) u < 1`, `(m - 1) u < 1`) are explicit hypotheses.
- The casts `(k : R)`, `(m : R)` and the literal `2` need a rounding law NumLean lacks: the local class
  `LawfulRoundingNatCast` (gap N28), with instances at `Float`, `Float32` and every exact model.
- The constants are those of the proof, crude by design, and linear in `m`. The headline adds convergence, rule data
  and rounding: computed value against $∫_a^b g$.
- Spec is kept next to Rounding: the rounding corollary at `u = η = 0` needs finiteness and boundedness hypotheses that
  `Rule.composite_eq` does not, so it does not replace it.
- Rounding covers scalar integrands `f : R → R` only.

## What is proved, what is tested

No `sorry` in the area; the axioms of the public theorems are pinned to `propext`, `Classical.choice`, `Quot.sound` in
`SciLeanTests/Quadrature.lean` and `SciLeanTests/QuadratureComposite.lean`. Besides the composite statements above,
`SciLean/Quadrature/Spec.lean` proves at `ℝ`:

- `integrate_converged` (the estimate passes the tolerance; not the true error), `integrate_value_eq` (the final
  subintervals partition $[a, b]$, `value` is the sum of the Kronrod rule over them, `errorEstimate` the sum of the
  differences), `integrateOn_univ`, `integral_univ_eq_transformed` (the whole-line substitution is exact for
  integrable `f`).
- `Rule.gaussLegendre_certified`, `Rule.gaussLegendre_nodes_weights` (interior nodes, positive weights, sum `2` up to
  `C δ`), `Rule.gaussLegendre_exact` (degree below $2n$ up to `C δ`), on top of an own Legendre theory
  (`Internal/Theory/Legendre.lean`: recurrence, orthogonality, simple roots, weight formula).

Not proved: explicit `C` and `δ₀` in the Gauss–Legendre perturbation statements (existential), any bound on the true
error of `integrate` (the estimate's reliability is not a theorem), rounding of `integrate` and of vector integrands.

Tested: polynomial exactness at `Float` to `1e-14` (Gauss–Legendre up to `n = 20`, Clenshaw–Curtis, G7/K15),
`gaussLegendre 5` against NumPy `leggauss`, Gaussian integrals on bounded and infinite intervals, `x^{-1/2}` (1335
calls against SciPy's 231, for lack of extrapolation), vector, product, nested-tensor and `Complex64^[I]`
integrands (`SciLeanTests/ValuesGeneral.lean`), and the rounding bounds observed at `Float` for `m = 1 … 1000`
(`SciLeanTests/QuadratureRounding.lean`). References from SciPy `quad` and `fixed_quad`; benchmarks
`quad.{adaptive,infinite,vector,gauss,composite}`.

## Open

- Kronrod extensions for every `n` (Laurie) and Golub–Welsch nodes for large `n`, once a symmetric tridiagonal
  eigensolver is available (`LinearAlgebra.schur` is general, not wired for this).
- `gaussLegendre` recomputes nodes and the certificate on every call; the `quad.gauss` benchmark measured it slower
  than SciPy.
- Explicit constants in the Gauss–Legendre perturbation bounds; approximate exactness of the computed rule
  (`|r.apply p - ∫ p| ≤ C(n, p) δ` with explicit `C`); sharp (Peano-kernel) constants for the generic bounds.
- Statement categories for `integrate` (`Adaptive*.lean`), Rounding for vector-valued integrands.
- `LawfulRoundingNatCast` belongs in NumLean (N28).
- Multi-dimensional domains: a rule parametrized by a point type with a reference domain and its map, `integrate`
  over a domain, and a `Method` (Gauss–Kronrod, tanh-sinh, weighted rules) instead of `Config.order`. An API change.
- Endpoint singularities: extrapolation (QAGS) or a singular-endpoint transform.
