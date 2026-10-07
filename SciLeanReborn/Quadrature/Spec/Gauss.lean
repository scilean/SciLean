module

public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Impl.Rule
public import SciLeanReborn.Quadrature.Impl.Gauss
public import SciLeanReborn.Quadrature.Theory.Rule
public import SciLeanReborn.Quadrature.Theory.Gauss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Spec: Gauss–Legendre

`Impl.Quad.Rule.gaussLegendre` satisfies the Gauss–Legendre theorems of `SciLeanReborn.Quadrature`,
at `ℝ`: the a posteriori check certifies the computed rule, and the perturbation theorem about the
exact rule gives the quadrature statements.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- A checked Gauss–Legendre rule is within `δ` of the exact one. Proof: routine. -/
theorem Rule.gaussLegendre_certified (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    (∀ i : Fin n, |(Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] -
        Theory.Quad.gaussLegendreNodes n i| < δ) ∧
    ∀ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] =
        Theory.Quad.gaussLegendreWeightFormula n
          (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] := by
  sorry

/-- A checked Gauss–Legendre rule has interior nodes and positive weights, and its weights sum to
`2` up to `C δ`. Proof: planned (check + perturbation theorem). -/
theorem Rule.gaussLegendre_nodes_weights (n : ℕ) (hn : 0 < n) :
    (∀ δ : ℝ, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      (∀ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] ∈
        Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i : Fin n, 0 < (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i]) ∧
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ →
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |∑ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] - 2| ≤ C * δ := by
  sorry

/-- A checked `n`-point Gauss–Legendre rule integrates polynomials of degree `< 2n` up to `C δ`.
Proof: planned (check + perturbation theorem). -/
theorem Rule.gaussLegendre_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ)
    (hp : p.natDegree < 2 * n) (a b : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ →
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule p.eval a b -
        ∫ x in a..b, p.eval x| ≤ C * δ := by
  sorry

/-- Error of the composite `n`-point Gauss–Legendre rule with `m` subintervals, plus `C δ`.
Proof: planned (Peano kernel / Hermite interpolation error on each subinterval, summed, for the
exact rule; plus the perturbation theorem); uses the `Proof: hard` exact-rule bound. -/
theorem Rule.gaussLegendre_composite_error_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : ℝ → ℝ^[J]) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * n) f x‖ ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ →
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      ‖Impl.Quad.Rule.composite (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule m f a b -
          ∫ x in a..b, f x‖ ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ := by
  sorry

end SciLeanReborn.Spec.Quad
