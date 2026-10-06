module

public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.RootFinding.Impl.Open
public import SciLeanReborn.RootFinding.Theory.Newton

/-!
# Spec: open root finders

`Impl.Roots.newton` satisfies the theorems of `SciLeanReborn.RootFinding` about open methods,
at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Roots

open NumLean SciLeanReborn.Roots

/-- Residual bookkeeping: `fx` is the function value at the returned point (all scalar methods).
Proof: routine. -/
theorem newton_fx (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (Impl.Roots.newton fdf x0 cfg).fx = (fdf (Impl.Roots.newton fdf x0 cfg).x).1 := by
  sorry

/-- `newton` computes the textbook recurrence: with the tolerances off (so only `maxIter`
stops it) and no zero derivative met, the result is the `maxIter`-th Newton iterate of `x0`.
Proof: planned (unfold the loop). -/
theorem newton_eq_iterate (f : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0) (hf : cfg.ftol = 0)
    (h : (Impl.Roots.newton (fun x => (f x, deriv f x)) x0 cfg).status = .maxIter) :
    (Impl.Roots.newton (fun x => (f x, deriv f x)) x0 cfg).x =
      Nat.iterate (newtonStep f) cfg.maxIter x0 := by
  sorry

/-- A converged Newton result has a small residual. Proof: routine. -/
theorem newton_converged (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
    (h : (Impl.Roots.newton fdf x0 cfg).status = .converged) :
    |(fdf (Impl.Roots.newton fdf x0 cfg).x).1| ≤ cfg.ftol := by
  sorry

end SciLeanReborn.Spec.Roots
