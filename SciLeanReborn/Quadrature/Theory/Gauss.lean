module

public import SciLeanReborn.Quadrature.Theory.Legendre
public import SciLeanReborn.Quadrature.Theory.Rule
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Gauss–Legendre: the exact nodes and weights

The exact `n`-point Gauss–Legendre rule on `[-1, 1]`: nodes are the roots of `Pₙ`, weights are the
integrals of the Lagrange basis polynomials (interpolatory weights). Mathlib only: no NumLean, no
`Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Quad

open Polynomial

/-- The exact Gauss–Legendre nodes: the roots of `Pₙ` in increasing order. The `else` branch
never happens: a later theorem proves that `Pₙ` has `n` distinct real roots. -/
noncomputable def gaussLegendreNodes (n : ℕ) (i : Fin n) : ℝ :=
  if h : (legendre n).roots.toFinset.card = n then
    (legendre n).roots.toFinset.orderEmbOfFin h i
  else 0

/-- The exact Gauss–Legendre weights: the integrals over `[-1, 1]` of the Lagrange basis
polynomials of the nodes `gaussLegendreNodes n` (interpolatory weights). -/
noncomputable def gaussLegendreWeights (n : ℕ) (i : Fin n) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLegendreNodes n) i).eval x

/-- The classical weight formula `2 / ((1 - x²) Pₙ'(x)²)`, evaluated at any `x`. At the exact
nodes it equals `gaussLegendreWeights`. -/
noncomputable def gaussLegendreWeightFormula (n : ℕ) (x : ℝ) : ℝ :=
  2 / ((1 - x ^ 2) * ((Polynomial.derivative (legendre n)).eval x) ^ 2)

end SciLeanReborn.Theory.Quad
