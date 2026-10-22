module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.Gauss
public import SciLean.Quadrature.Internal.Theory.ChangeOfVariables
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Spec.Gauss
public import SciLean.Quadrature.Internal.Spec.Adaptive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Quadrature: specification

What the functions of `SciLean.Quadrature.Basic` compute and what they guarantee.
Each statement delegates to `Quadrature/Internal/Spec` or `Quadrature/Internal/Theory`.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Specification

Statements are at `R := ℝ` and a value type `Y` in the levels of `SciLean/Basic.lean`, one
`section` each, that carries only the structure the statement needs: `Lawful`
(`[AddCommGroup Y] [Module ℝ Y]`) with the nested `WithRNorm` (`[RNorm Y ℝ]`) for
`integrate_converged`, `integrate_value_eq`, `integrateOn_univ`; `Normed`
(`[NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]`) where a norm or `∫` appears. The
statements about applying a rule are in the `Composite*` files: `Rule.apply_eq` and
`Rule.composite_eq` in `CompositeSpec`, the composite error bounds in `CompositeConvergence`.
NumLean's bridges supply the `AddGroupOps Y` of the implementation; `integrate_converged` takes
`rnorm (-v) = rnorm v` as a hypothesis. Interpolation keeps its statements at `ℝ^[J]`. -/

section Lawful

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

section WithRNorm

variable [RNorm Y ℝ]

/-- A converged `integrate` has met its tolerance, measured in `rnorm`. The value of `b < a` is
negated, so `rnorm (-v) = rnorm v` is a hypothesis. Proof: the stopping test. -/
theorem integrate_converged (hneg : ∀ v : Y, RNorm.rnorm (-v) = RNorm.rnorm v) (f : ℝ → Y)
    (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * RNorm.rnorm (integrate f a b cfg).value :=
    Spec.Quad.integrate_converged hneg f a b cfg h

/-- What `integrate` computes: the Kronrod rule summed over a partition of `[a, b]` into
`subintervals` pieces, and the error estimate is the sum of `rnorm (Kronrod - Gauss)` over them.
Proof: the partition is the final heap; invariant of the bisection loop. -/
theorem integrate_value_eq (f : ℝ → Y) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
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
theorem integrateOn_univ (f : ℝ → Y) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
    Spec.Quad.integrateOn_univ f cfg

end WithRNorm

end Lawful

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

section Normed

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The change of variables behind `integrateOn f .univ` is exact: for integrable `f` the
transformed integral over `(-1, 1)` equals `∫ x, f x`. Proof: `x = t / (1 - t²)` is a smooth
increasing bijection `(-1, 1) → ℝ` with derivative `(1 + t²)/(1 - t²)²`;
`intervalIntegral.integral_comp_mul_deriv` / `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`. -/
theorem integral_univ_eq_transformed (f : ℝ → Y) (hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) :=
    Theory.Quad.integral_univ_eq_transformed f hf

end Normed

end SciLean.Quad
