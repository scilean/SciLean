/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Quadrature rules: the formula

The formula a rule with nodes `x` and weights `w` on `[-1, 1]` computes on `[a, b]`, and its
composite version on `m` equal subintervals, on Mathlib types. Mathlib only: no NumLean, no `Impl`.
The rule theorems of `Spec` and later phases are stated with these.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open scoped BigOperators

/-- The rule with nodes `x` and weights `w` on `[-1, 1]`, applied on `[a, b]` by the affine map:
`(b - a)/2 • ∑ i, wᵢ • f ((a + b)/2 + (b - a)/2 * xᵢ)`. -/
noncomputable def ruleApply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (x w : Fin n → ℝ) (f : ℝ → E) (a b : ℝ) : E :=
  ((b - a) / 2) • ∑ i, w i • f ((a + b) / 2 + (b - a) / 2 * x i)

/-- The composite rule: `[a, b]` split into `m` equal subintervals, `ruleApply` on each. -/
noncomputable def ruleComposite {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (x w : Fin n → ℝ) (m : ℕ) (f : ℝ → E) (a b : ℝ) : E :=
  ∑ k : Fin m, ruleApply x w f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m))

end SciLean.Theory.Quad
