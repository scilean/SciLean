module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.CompositeConsistency
public import SciLean.Quadrature.Internal.Spec.Composite
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Spec.Gauss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Quadrature: convergence of composite rules

The error of `SciLean.Quad.Rule.composite` against the exact integral as the number of subintervals
grows. `Rule.composite_error_le` holds for any rule exact to some degree;
`Rule.trapezoid_composite_error_le` and `Rule.gaussLegendre_composite_error_le` have sharper
constants. `tendsto_leftRiemannSum` says that the left-endpoint sums on a uniform grid converge to
the integral of any continuous function, without a rate.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

section Normed

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

section CompositeError

/-- The error of a composite rule with `m > 0` subintervals, for `a ≤ b`: if the rule is exact to
degree `d`, its nodes lie in $[-1, 1]$, and `f` has $d + 1$ continuous derivatives with
$‖f^{(d+1)}‖ ≤ M$ on $[a, b]$, then the error is at most $(W/2 + 1) (b - a) h^{d+1} M / d!$, with
$h = (b - a)/m$ and $W = ∑_i |w_i|$.

So the error is `O(h^(d+1))`. For positive weights summing to `2`, $W = 2$. The constant is not
sharp. See `SciLean.Quad.Rule.ExactToDegree` for exactness. -/
theorem Rule.composite_error_le {n d : ℕ} (r : Rule ℝ n) (hr : r.ExactToDegree d)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (d + 1) f x‖ ≤ M) :
    let W := ∑ i : Fin n, |r.weights[i]|
    let h := (b - a) / m
    ‖r.composite m f a b - ∫ x in a..b, f x‖ ≤
      (W / 2 + 1) / d.factorial * (b - a) * h ^ (d + 1) * M :=
  Spec.Quad.Rule.composite_error_le r hr hnodes m hm f a b hab hf M hM

end CompositeError

/-- The error of the composite `n`-point rule from `SciLean.Quad.Rule.gaussLegendre` with `m > 0`
subintervals, for `a ≤ b`: if `f` has $2n$ continuous derivatives with $‖f^{(2n)}‖ ≤ M$ on $[a, b]$,
a rule with `.success` and small `δ` has error at most
$(b - a) h^{2n} (n!)^4 / ((2n + 1) ((2n)!)^3) M + C δ$, with $h = (b - a)/m$. `C` and the bound on
`δ` are not explicit. The norm is Mathlib's, the max norm on a product.

Not yet proved: it relies on an unproved bound for the exact Gauss–Legendre rule. For a proved bound
with a cruder constant, use `Rule.composite_error_le`. -/
-- Proof: hard, for the exact-rule bound `Theory.Quad.gaussLegendre_composite_error_le_within`
-- (Peano kernel of the Gauss rule with the explicit constant). The rest is
-- `Theory.Quad.gaussLegendre_perturb_composite` and the triangle inequality.
theorem Rule.gaussLegendre_composite_error_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * n) f x‖ ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      ‖(Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x‖ ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
    Spec.Quad.Rule.gaussLegendre_composite_error_le n m hn hm f a b hab hf M hM

/-- The error of the composite trapezoid rule with `m > 0` subintervals, for `a ≤ b`: if `f` has two
continuous derivatives with $‖f''‖ ≤ M$ on $[a, b]$, the error is at most $(b - a) h^2 M / 12$, with
$h = (b - a)/m$. The norm is Mathlib's, the max norm on a product. -/
-- Proof: linear interpolation error on each subinterval, integrated.
theorem Rule.trapezoid_composite_error_le (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖Rule.trapezoid.composite m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
    Spec.Quad.Rule.trapezoid_composite_error_le m hm f a b hab hf M hM

end Normed

open Filter Topology in
/-- The composite left-endpoint rule (the left Riemann sum) on the uniform grid $x_i = i L / n$
converges to the integral over $[0, L]$ as the number of nodes `n` grows, for every continuous
function.

No rate is claimed. For an `L`-periodic function the sum is also the composite trapezoid rule.

Not proved yet. -/
-- Proof: uniform continuity of the function on the compact interval bounds the difference on each
-- cell of width `L / n` by the modulus of continuity at `L / n`. Alternatively, use the tagged
-- partitions of mesh `L / n`. Mathlib has no 1D lemma, only
-- `BoxIntegral.tendsto_integralSum_sum_integral` for the general filter.
theorem tendsto_leftRiemannSum (f : ℝ → ℝ) (hf : Continuous f) (L : ℝ) :
    Tendsto (fun n : ℕ => L / n * ∑ i : Fin n, f (i * L / n)) atTop
      (𝓝 (∫ x in (0 : ℝ)..L, f x)) := by
  sorry

end SciLean.Quad
