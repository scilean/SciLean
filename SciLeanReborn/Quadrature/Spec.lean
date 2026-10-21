module

public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Internal.Theory.Rule
public import SciLeanReborn.Quadrature.Internal.Theory.Gauss
public import SciLeanReborn.Quadrature.Internal.Theory.ChangeOfVariables
public import SciLeanReborn.Quadrature.Internal.Spec.Rule
public import SciLeanReborn.Quadrature.Internal.Spec.Gauss
public import SciLeanReborn.Quadrature.Internal.Spec.Adaptive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Quadrature: specification

What the functions of `SciLeanReborn.Quadrature.Basic` compute and what they guarantee.
Each statement delegates to `Quadrature/Internal/Spec` or `Quadrature/Internal/Theory`.
-/

@[expose] public section

namespace SciLeanReborn.Quad

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Specification

Statements are at `R := ℝ` and a value type `{Y : Type}` that carries only the Mathlib structure the
statement needs: `[AddCommGroup Y] [Module ℝ Y]` for the rule formulas (`Rule.apply_eq`,
`Rule.composite_eq`), `[NormedAddCommGroup Y] [NormedSpace ℝ Y]` where a norm or `∫` appears
(`[CompleteSpace Y]` for `∫`). NumLean's bridges supply the `AddGroupOps Y` of the implementation;
a computed or measured `rnorm` is an explicit `[RNorm Y ℝ]` with its laws as hypotheses
(`integrate_converged`, `integrate_value_eq`, `integrateOn_univ`,
`Rule.trapezoid_composite_error_le`, `Rule.gaussLegendre_composite_error_le`). Interpolation keeps its statements at `ℝ^[J]`. -/

/-- What `Rule.apply` computes. Proof: by definition. -/
theorem Rule.apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (r : Rule ℝ n)
    (f : ℝ → Y) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
    Spec.Quad.Rule.apply_eq r f a b

/-- What `Rule.composite` computes. Proof: by definition. -/
theorem Rule.composite_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (r : Rule ℝ n)
    (m : ℕ) (f : ℝ → Y) (a b : ℝ) :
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
`f ∈ C^{2n}[a, b]` with `rnorm f^{(2n)} ≤ M` there:
`(b - a) * h^{2n} * (n!)⁴ / ((2n + 1) ((2n)!)³) * M`, `h = (b - a)/m`, plus `C δ` for the
tolerance `δ` of the check (small `δ`, checked rule), where `rnorm` is a continuous seminorm
(`hadd`, `hsmul`, `hcont`).
Proof: routine given the `Proof: hard` exact-rule bound
`Theory.Quad.gaussLegendre_composite_error_le_within` (Peano kernel of the Gauss rule with the
explicit constant); the rest is `Theory.Quad.gaussLegendre_perturb_composite` and the triangle
inequality. Depends on that unproved Theory theorem. -/
theorem Rule.gaussLegendre_composite_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ]
    (hadd : ∀ u v : Y, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : Y), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (hcont : Continuous (RNorm.rnorm : Y → ℝ)) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (2 * n) f x) ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      RNorm.rnorm ((Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x) ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
    Spec.Quad.Rule.gaussLegendre_composite_error_le hadd hsmul hcont n m hn hm f a b hab hf M hM

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `rnorm f'' ≤ M`, where
`rnorm` is a continuous seminorm (`hadd`, `hsmul`, `hcont`; at `ℝ^[J]` it is the Mathlib norm, at a
product NumLean's L2 norm).
Proof: linear interpolation error on each subinterval, integrated. -/
theorem Rule.trapezoid_composite_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ]
    (hadd : ∀ u v : Y, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : Y), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (hcont : Continuous (RNorm.rnorm : Y → ℝ)) (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv 2 f x) ≤ M) :
    RNorm.rnorm (Rule.trapezoid.composite m f a b - ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
    Spec.Quad.Rule.trapezoid_composite_error_le hadd hsmul hcont m hm f a b hab hf M hM

/-- A converged `integrate` has met its tolerance, measured in `rnorm`. The value of `b < a` is
negated, so `rnorm (-v) = rnorm v` is a hypothesis. Proof: the stopping test. -/
theorem integrate_converged {Y : Type} [AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ]
    (hneg : ∀ v : Y, RNorm.rnorm (-v) = RNorm.rnorm v) (f : ℝ → Y) (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * RNorm.rnorm (integrate f a b cfg).value :=
    Spec.Quad.integrate_converged hneg f a b cfg h

/-- What `integrate` computes: the Kronrod rule summed over a partition of `[a, b]` into
`subintervals` pieces, and the error estimate is the sum of `rnorm (Kronrod - Gauss)` over them.
Proof: the partition is the final heap; invariant of the bisection loop. -/
theorem integrate_value_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ]
    (f : ℝ → Y) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          RNorm.rnorm ((Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)) :=
    Spec.Quad.integrate_value_eq f a b cfg hab

/-- The whole-line integral is computed through `x = t / (1 - t²)`. Proof: by definition. -/
theorem integrateOn_univ {Y : Type} [AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ]
    (f : ℝ → Y) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
    Spec.Quad.integrateOn_univ f cfg

/-- The change of variables behind `integrateOn f .univ` is exact: for integrable `f` the
transformed integral over `(-1, 1)` equals `∫ x, f x`. Proof: `x = t / (1 - t²)` is a smooth
increasing bijection `(-1, 1) → ℝ` with derivative `(1 + t²)/(1 - t²)²`;
`intervalIntegral.integral_comp_mul_deriv` / `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`. -/
theorem integral_univ_eq_transformed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f : ℝ → Y) (hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) :=
    Theory.Quad.integral_univ_eq_transformed f hf

end SciLeanReborn.Quad
