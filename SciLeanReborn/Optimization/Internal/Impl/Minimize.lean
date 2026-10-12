module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.BFGS
public import SciLeanReborn.Optimization.Internal.Impl.Descent
public import SciLeanReborn.Optimization.Internal.Impl.LBFGS
public import SciLeanReborn.Optimization.Internal.Impl.LineSearch

/-!
# First-order minimization

Implementations of `minimize`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Gradient descent with the line search `ls`: the descent loop (`descentLoop`) with no memory and
the
direction `-g`, where `(f, g) = fg x`. With `.fixed α` the new point is `x + α • (-g)`, which at ℝ
is `x - α • ∇f x`.

Exit order of each pass: (1) `0 < gtol ∧ ‖g‖ ≤ gtol` gives `.converged`; (2) no iteration left
(`cfg.maxIter` accepted steps taken) gives `.maxIter`; (3) a failed line search gives
`.lineSearchFailed` and keeps the current point; (4) otherwise the step is accepted
(`iterations + 1`), and `.converged` follows if `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or
`0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`. The result is the current point with `f` from its stored
oracle output, `iterations` = accepted steps and `evals` = oracle calls (`1` plus all trials). -/
def gradientDescent (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (ls : LineSearch R)
    (cfg : Config R) : Result R (R^[I]) :=
  descentLoop fg Prod.fst Prod.snd (fun (_ : Unit) _ o => some (-o.2)) (fun m _ _ _ _ => m) ls cfg
    cfg.maxIter { x := x0, o := fg x0, mem := (), iterations := 0, evals := 1 }

/-- Minimize `f` from `x0` with a first-order method. Implements `Optim.minimize`; its docstring is
the contract. `.gradientDescent ls` is `gradientDescent`, `.bfgs ls` is `bfgs`, `.lbfgs memory ls`
is `lbfgs`. -/
def minimize (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R (R^[I]) :=
  match method with
  | .gradientDescent ls => gradientDescent fg x0 ls cfg
  | .bfgs ls => bfgs fg x0 ls cfg
  | .lbfgs memory ls => lbfgs fg x0 memory ls cfg

end SciLeanReborn.Impl.Optim
