/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.Gauss
public import SciLean.Quadrature.Internal.Theory.ChangeOfVariables
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Spec.Gauss
public import SciLean.Quadrature.Internal.Spec.Adaptive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Quadrature: guarantees

What the functions of `SciLean.Quadrature.Basic` are proved to do. The statements about applying a
rule, including its error, are in the `Composite` modules listed in `SciLean.Quadrature`.

* **What a result means:** `integrate_converged`, `integrate_value_eq`.
* **Unbounded domains:** `integrateOn_univ`, `integral_univ_eq_transformed`.
* **Gauss–Legendre rules:** `Rule.gaussLegendre_certified`, `Rule.gaussLegendre_nodes_weights`,
  `Rule.gaussLegendre_exact`.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## How to read the statements

All statements are at `R := ℝ`, so they describe the computation in exact arithmetic. The value type
`Y` carries only what each statement needs: a real vector space with `‖·‖₂` for the statements
about `integrate` and `integrateOn`, and a complete normed space where an integral of `Y` appears.
-/

section Lawful

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

section WithRNorm

variable [RNorm Y ℝ]

/-- If `SciLean.Quad.integrate` reports `.converged`, its error estimate is within the tolerance
`cfg.atol + cfg.rtol * ‖value‖₂`. This bounds the estimate, not the true error. It needs `‖·‖₂`
to ignore signs, because the value is negated when `b < a`. -/
theorem integrate_converged (hneg : ∀ v : Y, ‖-v‖₂ = ‖v‖₂) (f : ℝ → Y)
    (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * ‖(integrate f a b cfg).value‖₂ :=
    Spec.Quad.integrate_converged hneg f a b cfg h

/-- What `SciLean.Quad.integrate` computes for `a ≤ b`: it splits $[a, b]$ into `subintervals`
pieces, `value` is the sum of the second rule of `SciLean.Quad.Rule.gaussKronrod` over them, and
`errorEstimate` is the sum of the `‖·‖₂` of the difference between the two rules. -/
-- Proof: the partition is the final heap; invariant of the bisection loop.
theorem integrate_value_eq (f : ℝ → Y) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          ‖(Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)‖₂ :=
    Spec.Quad.integrate_value_eq f a b cfg hab

/-- `SciLean.Quad.integrateOn` on the whole line is `SciLean.Quad.integrate` on $(-1, 1)$ after the
substitution $x = t / (1 - t^2)$. -/
theorem integrateOn_univ (f : ℝ → Y) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
    Spec.Quad.integrateOn_univ f cfg

end WithRNorm

end Lawful

/-- If `SciLean.Quad.Rule.gaussLegendre` reports `.success` at `R := ℝ`, every node is within `δ` of
the matching exact root of $P_n$ in increasing order, and every weight is the classical formula
$2 / ((1 - x^2) P_n'(x)^2)$ at the computed node. -/
-- Proof: the brackets are disjoint and each contains a sign change, so they capture the `n` roots
-- of `Pₙ` in order.
theorem Rule.gaussLegendre_certified (n : ℕ) (δ : ℝ)
    (h : (Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    (∀ i : Fin n, |(Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] -
        Theory.Quad.gaussLegendreNodes n i| < δ) ∧
    ∀ i : Fin n, (Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] =
        Theory.Quad.gaussLegendreWeightFormula n (Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] :=
    Spec.Quad.Rule.gaussLegendre_certified n δ h

/-- If `SciLean.Quad.Rule.gaussLegendre` reports `.success` at `R := ℝ` with `0 < n`, the nodes lie
inside $(-1, 1)$ and the weights are positive. For small `δ` the weights sum to `2` up to `C * δ`,
where `C` and the bound on `δ` depend on `n` and are not explicit. -/
-- Proof: `Rule.gaussLegendre_certified` with `Theory.Quad.gaussLegendre_perturb_sum`.
theorem Rule.gaussLegendre_nodes_weights (n : ℕ) (hn : 0 < n) :
    (∀ δ : ℝ, (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      (∀ i : Fin n, (Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i : Fin n, 0 < (Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i]) ∧
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |∑ i : Fin n, (Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] - 2| ≤ C * δ :=
    Spec.Quad.Rule.gaussLegendre_nodes_weights n hn

/-- If `SciLean.Quad.Rule.gaussLegendre` reports `.success` at `R := ℝ` for a small `δ`, the rule
integrates scalar polynomials of degree below $2n$ correctly on any interval up to an error of
`C * δ`. `C` and the bound on `δ` depend on `n`, the polynomial and the interval, and are not
explicit. -/
-- Proof: `Rule.gaussLegendre_certified` with `Theory.Quad.gaussLegendre_perturb_exact`: the exact
-- rule is exact on degree `≤ 2n - 1` by `Theory.Quad.gaussLegendre_exact`, and the computed nodes
-- and weights are within `δ` of it. The vector-valued case follows from `Rule.apply_eq`
-- componentwise.
theorem Rule.gaussLegendre_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ)
    (hp : p.natDegree < 2 * n) (a b : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |(Rule.gaussLegendre (R := ℝ) n δ).rule.apply p.eval a b - ∫ x in a..b, p.eval x| ≤ C * δ :=
    Spec.Quad.Rule.gaussLegendre_exact n hn p hp a b

section Normed

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The substitution used by `SciLean.Quad.integrateOn` on the whole line is exact: for an
integrable `f`, the transformed integral over $(-1, 1)$ equals the integral of `f` over the line. -/
-- Proof: `x = t / (1 - t²)` is a smooth increasing bijection `(-1, 1) → ℝ` with derivative
-- `(1 + t²)/(1 - t²)²`; `intervalIntegral.integral_comp_mul_deriv` and
-- `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.
theorem integral_univ_eq_transformed (f : ℝ → Y) (hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) :=
    Theory.Quad.integral_univ_eq_transformed f hf

end Normed

end SciLean.Quad
