module

public import SciLeanReborn.Basic
public import SciLeanReborn.Quadrature.Types
public import SciLeanReborn.Quadrature.Internal.Impl.Rule
public import SciLeanReborn.Quadrature.Internal.Impl.Gauss
public import SciLeanReborn.Quadrature.Internal.Impl.ClenshawCurtis
public import SciLeanReborn.Quadrature.Internal.Impl.Adaptive

/-!
# Quadrature: entry points

The functions of `SciLeanReborn.Quadrature`; the statements about them are in
`SciLeanReborn.Quadrature.Spec`. The bodies delegate to `Quadrature/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Quad

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Rules -/

namespace Rule

variable {n : ℕ}

/-- Apply the rule on `[a, b]`: `(b - a)/2 • ∑ i, wᵢ • f ((a + b)/2 + (b - a)/2 * xᵢ)`. -/
def apply {Y : Type} [AddGroupOps Y] [SMul R Y] (r : Rule R n) (f : R → Y) (a b : R) :
    Y := Impl.Quad.Rule.apply r f a b

/-- Composite rule: `[a, b]` split into `m` equal subintervals, the rule applied on each. -/
def composite {Y : Type} [AddGroupOps Y] [SMul R Y] (r : Rule R n) (m : ℕ) (f : R → Y) (a b : R) :
    Y := Impl.Quad.Rule.composite r m f a b

/-- `n`-point Gauss–Legendre rule with an a posteriori check of tolerance `δ`.
* Each node is found by Newton's method on the Legendre polynomial `Pₙ` (three-term recurrence)
  from the asymptotic guess `cos((i - 1/4)π/(n + 1/2))`.
* Each weight is `2 / ((1 - x²) Pₙ'(x)²)` at the computed node `x`.
* The nodes are increasing; nothing is clamped, rescaled or tabulated.
* `status = .success` iff `0 < δ`, `Pₙ` changes sign on every `[xᵢ - δ, xᵢ + δ]`, these brackets
  are disjoint, increasing and inside `(-1, 1)`, and every weight denominator
  `(1 - xᵢ²) Pₙ'(xᵢ)²` is positive; otherwise `.uncertified` (the computed rule is still returned).
* A checked rule is within `δ` of the exact rule (`Rule.gaussLegendre_certified`), which is exact
  on degree `≤ 2n - 1` (`Theory.Quad.gaussLegendre_exact`). -/
def gaussLegendre (n : ℕ) (δ : R) : CertifiedRule R n := Impl.Quad.Rule.gaussLegendre n δ

/-- Gauss–Kronrod pair: the `n`-point Gauss rule and its `2n + 1`-point Kronrod extension, which
reuses the Gauss nodes. Their difference is the error estimate used by `integrate`. Tabulated for
`n = 7` (G7K15, the default `Config.order`); for other `n` the second rule is the `(2n + 1)`-point
Gauss–Legendre rule, which does not reuse the Gauss nodes. -/
def gaussKronrod (n : ℕ) : Rule R n × Rule R (2 * n + 1) := Impl.Quad.Rule.gaussKronrod n

/-- `n`-point Clenshaw–Curtis: Chebyshev extreme points, weights by the discrete cosine
transform. Exact for degree `≤ n - 1`, in practice as good as Gauss; nested for `n ↦ 2n - 1`. -/
def clenshawCurtis (n : ℕ) : Rule R n := Impl.Quad.Rule.clenshawCurtis n

/-- The trapezoid rule, nodes `±1`, weights `1`. -/
def trapezoid : Rule R 2 := Impl.Quad.Rule.trapezoid

/-- Simpson's rule, nodes `-1, 0, 1`, weights `1/3, 4/3, 1/3`. -/
def simpson : Rule R 3 := Impl.Quad.Rule.simpson

end Rule

/-! ## Adaptive integration -/

/-- Adaptive Gauss–Kronrod integration of `f` over `[a, b]` (`a > b` flips the sign). The
subinterval with the largest error estimate is bisected until the total estimate meets the
tolerance. -/
def integrate {Y : Type} [AddGroupOps Y] [SMul R Y] [RNorm Y R] (f : R → Y) (a b : R) (cfg : Config R := {}) :
    Result R Y := Impl.Quad.integrate f a b cfg

/-- Integrate over a possibly unbounded interval. Half-lines use `x = a + t/(1 - t)` on
`[0, 1)`, the whole line uses `x = t/(1 - t²)` on `(-1, 1)`; then `integrate`. The integrand
must decay fast enough for the transformed integrand to be integrable near the endpoints. -/
def integrateOn {Y : Type} [AddGroupOps Y] [SMul R Y] [RNorm Y R] (f : R → Y) (d : Interval R)
    (cfg : Config R := {}) :
    Result R Y := Impl.Quad.integrateOn f d cfg

end SciLeanReborn.Quad
