module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Impl.Minimize
public import SciLeanReborn.Optimization.Spec.Defs
public import SciLeanReborn.Optimization.Theory.LineSearch
public import SciLeanReborn.Optimization.Spec.Descent
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Spec: first-order minimization

`Impl.Optim.minimize` satisfies the theorems of `SciLeanReborn.Optimization`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- A converged `minimize` with the `f`/`x` tests off has a small gradient. Proof: routine. -/
theorem minimize_converged (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (Impl.Optim.minimize (fun x => (f x, gradient f x)) x0 method cfg).status =
      .converged) :
    ‖gradient f (Impl.Optim.minimize (fun x => (f x, gradient f x)) x0 method cfg).x‖ ≤
      cfg.gtol := by
  sorry

/-- `f` is reported at the returned point. Proof: routine. -/
theorem minimize_f (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) :
    (Impl.Optim.minimize fg x0 method cfg).f =
      (fg (Impl.Optim.minimize fg x0 method cfg).x).1 := by
  sorry

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically along the
iterates, whatever the method, and the returned point is the last iterate. Proof: planned (every
accepted step satisfies the Armijo condition with `φ' 0 < 0`). -/
theorem minimize_antitone (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (Impl.Optim.minimize fg x0 method cfg).iterations,
        (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (Impl.Optim.minimize fg x0 method cfg).x =
        xs (Impl.Optim.minimize fg x0 method cfg).iterations := by
  sorry

/-- Plain gradient descent computes the textbook recurrence: with the tolerances off, the result
after `maxIter` iterations is `gdStep^[maxIter] x0`. Proof: planned (unfold the loop). -/
theorem minimize_gradientDescent_fixed_eq (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (Impl.Optim.minimize (fun x => (f x, gradient f x)) x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (gdStep f α) cfg.maxIter x0 := by
  sorry

end SciLeanReborn.Spec.Optim
