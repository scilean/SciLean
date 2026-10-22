module

public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.Internal.Spec.Rule

/-!
# Quadrature: specification of applying a rule

Statement category: specification (design §2.2). What `Rule.apply` and `Rule.composite`
compute, at `R := ℝ` and a value type `Y` with only `AddCommGroup Y` and `Module ℝ Y`.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

section Lawful

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- What `Rule.apply` computes. Proof: by definition. -/
theorem Rule.apply_eq {n : ℕ} (r : Rule ℝ n)
    (f : ℝ → Y) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
    Spec.Quad.Rule.apply_eq r f a b

/-- What `Rule.composite` computes. Proof: by definition. -/
theorem Rule.composite_eq {n : ℕ} (r : Rule ℝ n)
    (m : ℕ) (f : ℝ → Y) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
    Spec.Quad.Rule.composite_eq r m f a b

end Lawful

end SciLean.Quad
