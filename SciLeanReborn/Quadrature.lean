module

public import SciLeanReborn.Basic
public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Impl.Rule
public import SciLeanReborn.Quadrature.Impl.Gauss
public import SciLeanReborn.Quadrature.Impl.ClenshawCurtis
public import SciLeanReborn.Quadrature.Impl.Adaptive
public import SciLeanReborn.Quadrature.Theory.Rule
public import SciLeanReborn.Quadrature.Theory.Gauss
public import SciLeanReborn.Quadrature.Theory.ChangeOfVariables
public import SciLeanReborn.Quadrature.Spec.Rule
public import SciLeanReborn.Quadrature.Spec.Gauss
public import SciLeanReborn.Quadrature.Spec.Adaptive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Numerical quadrature

One-dimensional integrals `∫ x in a..b, f x` of `f : R → Y`, where `Y` is `R` or a tensor.

* **Rules** (`Rule R n`): `n` nodes and weights on the reference interval `[-1, 1]`, applied to
  any `[a, b]` by the affine map, or as a composite rule on `m` equal subintervals. Constructors:
  `gaussLegendre`, `gaussKronrod`, `clenshawCurtis`, `trapezoid`, `simpson`. Nodes and weights
  are plain tensors, so they can be used directly (finite elements, tensor-product rules).
* **Adaptive integration** (`integrate`): Gauss–Kronrod with bisection of the subinterval with
  the largest error estimate, until the estimate meets `atol + rtol * ‖value‖`.
* **Improper integrals** (`integrateOn`): half-lines and the whole line by a fixed change of
  variables onto `[-1, 1]`, then `integrate`.

Boxes and other multi-dimensional domains are not part of this proposal; tensor products of
rules are the intended route.
-/

@[expose] public section

namespace SciLeanReborn.Quad

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-! ## Rules -/

namespace Rule

variable {n : ℕ}

/-- Apply the rule on `[a, b]`: `(b - a)/2 • ∑ i, wᵢ • f ((a + b)/2 + (b - a)/2 * xᵢ)`. -/
def apply {Y : Type} [ValueSpace Y R] (r : Rule R n) (f : R → Y) (a b : R) :
    Y := Impl.Quad.Rule.apply r f a b

/-- Composite rule: `[a, b]` split into `m` equal subintervals, the rule applied on each. -/
def composite {Y : Type} [ValueSpace Y R] (r : Rule R n) (m : ℕ) (f : R → Y) (a b : R) :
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
def integrate {Y : Type} [ValueSpace Y R] (f : R → Y) (a b : R) (cfg : Config R := {}) :
    Result R Y := Impl.Quad.integrate f a b cfg

/-- Integrate over a possibly unbounded interval. Half-lines use `x = a + t/(1 - t)` on
`[0, 1)`, the whole line uses `x = t/(1 - t²)` on `(-1, 1)`; then `integrate`. The integrand
must decay fast enough for the transformed integrand to be integrable near the endpoints. -/
def integrateOn {Y : Type} [ValueSpace Y R] (f : R → Y) (d : Interval R)
    (cfg : Config R := {}) :
    Result R Y := Impl.Quad.integrateOn f d cfg

/-! ## Specification

All statements are at `R := ℝ`, with integrands valued in a tensor `ℝ^[J]` (`J := Unit` is the
scalar case): `ℝ^[J]` is a real normed space (NumLean) and covers every storable value type; the
same convention as in `Interpolation.lean`. -/

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- What `Rule.apply` computes. Proof: by definition. -/
theorem Rule.apply_eq {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
    Spec.Quad.Rule.apply_eq r f a b

/-- What `Rule.composite` computes. Proof: by definition. -/
theorem Rule.composite_eq {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
    Spec.Quad.Rule.composite_eq r m f a b

/-- A checked Gauss–Legendre rule is within `δ` of the exact one: every node is within `δ` of the
exact root of `Pₙ` and every weight is the classical formula at the computed node.
Proof: routine (the brackets are disjoint and each contains a sign change, so they capture the
`n` roots of `Pₙ` in order). -/
theorem Rule.gaussLegendre_certified (n : ℕ) (δ : ℝ)
    (h : (Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    (∀ i : Fin n, |(Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] -
        Theory.Quad.gaussLegendreNodes n i| < δ) ∧
    ∀ i : Fin n, (Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] =
        Theory.Quad.gaussLegendreWeightFormula n (Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] :=
    Spec.Quad.Rule.gaussLegendre_certified n δ h

/-- A checked Gauss–Legendre rule has interior nodes and positive weights, and its weights sum to
`2` up to `C δ`, for small `δ`.
Proof: routine (`Rule.gaussLegendre_certified` with `Theory.Quad.gaussLegendre_perturb_sum`). -/
theorem Rule.gaussLegendre_nodes_weights (n : ℕ) (hn : 0 < n) :
    (∀ δ : ℝ, (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      (∀ i : Fin n, (Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i : Fin n, 0 < (Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i]) ∧
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |∑ i : Fin n, (Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] - 2| ≤ C * δ :=
    Spec.Quad.Rule.gaussLegendre_nodes_weights n hn

/-- A checked `n`-point Gauss–Legendre rule integrates polynomials of degree `< 2n` up to `C δ`
(scalar integrands; the vector-valued case follows from `Rule.apply_eq` componentwise), where
`C` and `δ₀` depend on `n`, `p`, `a`, `b`.
Proof: routine (`Rule.gaussLegendre_certified` with `Theory.Quad.gaussLegendre_perturb_exact`:
the exact rule is exact on degree `≤ 2n - 1` by `Theory.Quad.gaussLegendre_exact`, and the
computed nodes and weights are within `δ` of it). -/
theorem Rule.gaussLegendre_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ)
    (hp : p.natDegree < 2 * n) (a b : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |(Rule.gaussLegendre (R := ℝ) n δ).rule.apply p.eval a b - ∫ x in a..b, p.eval x| ≤ C * δ :=
    Spec.Quad.Rule.gaussLegendre_exact n hn p hp a b

/-- Error of the composite `n`-point Gauss–Legendre rule with `m` subintervals, for
`f ∈ C^{2n}[a, b]` with `‖f^{(2n)}‖ ≤ M` there:
`(b - a) * h^{2n} * (n!)⁴ / ((2n + 1) ((2n)!)³) * M`, `h = (b - a)/m`, plus `C δ` for the
tolerance `δ` of the check (small `δ`, checked rule).
Proof: routine given the `Proof: hard` exact-rule bound
`Theory.Quad.gaussLegendre_composite_error_le` (Peano kernel of the Gauss rule with the explicit
constant); the rest is `Theory.Quad.gaussLegendre_perturb_composite` and the triangle inequality.
Depends on that unproved Theory theorem. -/
theorem Rule.gaussLegendre_composite_error_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : ℝ → ℝ^[J]) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * n) f x‖ ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      ‖(Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x‖ ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
    Spec.Quad.Rule.gaussLegendre_composite_error_le n m hn hm f a b hab hf M hM

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `‖f''‖ ≤ M`.
Proof: linear interpolation error on each subinterval, integrated. -/
theorem Rule.trapezoid_composite_error_le (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ^[J])
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖Rule.trapezoid.composite m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
    Spec.Quad.Rule.trapezoid_composite_error_le m hm f a b hab hf M hM

/-- A converged `integrate` has met its tolerance. Proof: the stopping test. -/
theorem integrate_converged (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * ‖(integrate f a b cfg).value‖ :=
    Spec.Quad.integrate_converged f a b cfg h

/-- What `integrate` computes: the Kronrod rule summed over a partition of `[a, b]` into
`subintervals` pieces, and the error estimate is the sum of `‖Kronrod - Gauss‖` over them.
Proof: the partition is the final heap; invariant of the bisection loop. -/
theorem integrate_value_eq (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          ‖(Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)‖ :=
    Spec.Quad.integrate_value_eq f a b cfg hab

/-- The whole-line integral is computed through `x = t / (1 - t²)`. Proof: by definition. -/
theorem integrateOn_univ (f : ℝ → ℝ^[J]) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
    Spec.Quad.integrateOn_univ f cfg

/-- The change of variables behind `integrateOn f .univ` is exact: for integrable `f` the
transformed integral over `(-1, 1)` equals `∫ x, f x`. Proof: `x = t / (1 - t²)` is a smooth
increasing bijection `(-1, 1) → ℝ` with derivative `(1 + t²)/(1 - t²)²`;
`intervalIntegral.integral_comp_mul_deriv` / `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`. -/
theorem integral_univ_eq_transformed (f : ℝ → ℝ^[J])
    (hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) :=
    Theory.Quad.integral_univ_eq_transformed f hf

end SciLeanReborn.Quad
