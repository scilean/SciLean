module

public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Impl.Rule
public import SciLeanReborn.Quadrature.Impl.Gauss
public import SciLeanReborn.Quadrature.Impl.Adaptive
public import SciLeanReborn.Quadrature.Theory.ChangeOfVariables
public import SciLeanReborn.Quadrature.Theory.Partition

/-!
# Spec: adaptive and improper integration

`Impl.Quad.integrate` and `Impl.Quad.integrateOn` satisfy the theorems of
`SciLeanReborn.Quadrature`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- A converged `integrate` has met its tolerance. Proof: routine. -/
theorem integrate_converged (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (Impl.Quad.integrate f a b cfg).status = .converged) :
    (Impl.Quad.integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * ‖(Impl.Quad.integrate f a b cfg).value‖ := by
  sorry

/-- What `integrate` computes: the Kronrod rule summed over a partition of `[a, b]` into
`subintervals` pieces, and the error estimate is the sum of `‖Kronrod - Gauss‖` over them.
Proof: planned (the partition is the final heap; invariant of the bisection loop). -/
theorem integrate_value_eq (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((Impl.Quad.integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (Impl.Quad.integrate f a b cfg).value =
        ∑ k : Fin (Impl.Quad.integrate f a b cfg).subintervals,
          Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).2 f (t k.castSucc) (t k.succ) ∧
      (Impl.Quad.integrate f a b cfg).errorEstimate =
        ∑ k : Fin (Impl.Quad.integrate f a b cfg).subintervals,
          ‖Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).2 f (t k.castSucc) (t k.succ) -
            Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).1 f (t k.castSucc) (t k.succ)‖ := by
  sorry

/-- The whole-line integral is computed through `x = t / (1 - t²)`. Proof: routine. -/
theorem integrateOn_univ (f : ℝ → ℝ^[J]) (cfg : Config ℝ) :
    Impl.Quad.integrateOn f .univ cfg =
      Impl.Quad.integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg := by
  sorry

end SciLeanReborn.Spec.Quad
