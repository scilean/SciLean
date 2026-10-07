module

public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Impl.Rule
public import SciLeanReborn.Quadrature.Impl.Gauss
public import SciLeanReborn.Quadrature.Impl.ClenshawCurtis
public import SciLeanReborn.Quadrature.Theory.Rule
public import SciLeanReborn.Quadrature.Theory.Gauss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Spec: quadrature rules

The `Impl.Quad.Rule` functions satisfy the rule theorems of `SciLeanReborn.Quadrature`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- What `Rule.apply` computes. Proof: routine. -/
theorem Rule.apply_eq {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    Impl.Quad.Rule.apply r f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) := by
  sorry

/-- What `Rule.composite` computes. Proof: routine. -/
theorem Rule.composite_eq {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    Impl.Quad.Rule.composite r m f a b =
      ∑ k : Fin m, Impl.Quad.Rule.apply r f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) := by
  sorry

/-- Gauss–Legendre nodes lie in `(-1, 1)` and its weights are positive and sum to `2`.
Proof: planned (the nodes are the roots of `Pₙ`, which are simple and interior; positivity from the
classical formula `wᵢ = 2 / ((1 - xᵢ²) Pₙ'(xᵢ)²)`). -/
theorem Rule.gaussLegendre_nodes_weights (n : ℕ) :
    (∀ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n).nodes[i] ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (∀ i : Fin n, 0 < (Impl.Quad.Rule.gaussLegendre (R := ℝ) n).weights[i]) ∧
    ∑ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n).weights[i] = 2 := by
  sorry

/-- `n`-point Gauss–Legendre is exact on polynomials of degree `≤ 2n - 1` (scalar integrands;
the vector-valued case follows from `Rule.apply_eq` componentwise).
Proof: planned (divide `p` by `Pₙ`; the quotient integrates to zero by orthogonality and the remainder is
interpolated exactly at the nodes). -/
theorem Rule.gaussLegendre_exact (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ 2 * n - 1)
    (a b : ℝ) :
    Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussLegendre n) p.eval a b = ∫ x in a..b, p.eval x := by
  sorry

/-- Error of the composite `n`-point Gauss–Legendre rule with `m` subintervals, for
`f ∈ C^{2n}[a, b]` with `‖f^{(2n)}‖ ≤ M` there:
`(b - a) * h^{2n} * (n!)⁴ / ((2n + 1) ((2n)!)³) * M`, `h = (b - a)/m`.
Proof: planned (Peano kernel / Hermite interpolation error on each subinterval, summed). -/
theorem Rule.gaussLegendre_composite_error_le (n m : ℕ) (hm : 0 < m)
    (f : ℝ → ℝ^[J]) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * n) f x‖ ≤ M) :
    ‖Impl.Quad.Rule.composite (Impl.Quad.Rule.gaussLegendre n) m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ (2 * n) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M := by
  sorry

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `‖f''‖ ≤ M`.
Proof: planned (linear interpolation error on each subinterval, integrated). -/
theorem Rule.trapezoid_composite_error_le (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ^[J])
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖Impl.Quad.Rule.composite Impl.Quad.Rule.trapezoid m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  sorry

end SciLeanReborn.Spec.Quad
