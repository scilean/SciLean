/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Internal.Spec.Rule

/-!
# Quadrature: what applying a rule computes

The formulas of `SciLean.Quad.Rule.apply` and `SciLean.Quad.Rule.composite`, at `R := ℝ`.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

section Lawful

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- `SciLean.Quad.Rule.apply` is the weighted sum of the integrand at the nodes mapped affinely from
$[-1, 1]$ onto $[a, b]$, scaled by half the length of the interval. -/
theorem Rule.apply_eq {n : ℕ} (r : Rule ℝ n)
    (f : ℝ → Y) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
    Spec.Quad.Rule.apply_eq r f a b

/-- `SciLean.Quad.Rule.composite` is the sum of `SciLean.Quad.Rule.apply` over the `m` equal
subintervals of $[a, b]$. -/
theorem Rule.composite_eq {n : ℕ} (r : Rule ℝ n)
    (m : ℕ) (f : ℝ → Y) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
    Spec.Quad.Rule.composite_eq r m f a b

end Lawful

end SciLean.Quad
