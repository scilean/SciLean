/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.LinearAlgebra.Internal.Impl.LU
public import SciLean.Optimization.Internal.Impl.Descent

/-!
# Newton minimization

Implementations of `minimizeNewton`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Optim

open NumLean SciLean.Optim SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Whether a line search may replace a non-descent Newton direction by `-g`: `backtracking` and
`strongWolfe` (the Armijo searches, which need `⟪g, d⟫ < 0`); `fixed α` never does. -/
def newtonFallback : LineSearch R → Bool
  | .fixed _ => false
  | .backtracking _ _ => true
  | .strongWolfe _ _ => true

/-- The Newton direction at the oracle output `o = (f, g, H)`: factor `H` by `LU.factor` (`none`, a
zero pivot, gives `none`, hence `.singular`) and solve `H d = -g` by `LU.solve`. If the line search
has a fallback (`newtonFallback`) and `d` is not a descent direction (`0 ≤ ⟪g, d⟫`), the direction
is `-g` instead. -/
def newtonDirection (ls : LineSearch R) (o : R × R^[I] × R^[I, I]) : Option (R^[I]) :=
  match LU.factor o.2.2 with
  | none => none
  | some lu =>
    let d := LU.solve lu (-o.2.1)
    if newtonFallback ls && decide (0 ≤ Tensor.dot o.2.1 d) then some (-o.2.1) else some d

/-- Newton's method with a line search. Implements `Optim.minimizeNewton`; its docstring is the
contract.

It is the descent loop (`descentLoop`) with oracle output `(f, g, H) = fgh x` and no memory. Each
step factors `H` with `LU.factor` (a zero pivot gives `.singular`) and solves
`H d = -g` with `LU.solve`. With `backtracking` or `strongWolfe`, if `d` is not a descent direction
(`0 ≤ ⟪g, d⟫`) the direction becomes `-g`; with `fixed α` the step is always `x + α • d`, with no
fallback. Then the line search runs along `d`.

The exit order, the tests and the counts are those of the descent loop: (1) `0 < gtol ∧ ‖g‖ ≤ gtol`
gives `.converged`; (2) no iteration left gives `.maxIter`; (3) a singular `H` gives `.singular`;
(4) a failed line search gives `.lineSearchFailed`; (5) an accepted step (`iterations + 1`) gives
`.converged` if the f-test `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or the x-test
`0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)` passes. `evals` counts the calls of `fgh`: `1` plus all
line-search trials. -/
def minimizeNewton (fgh : R^[I] → R × R^[I] × R^[I, I]) (x0 : R^[I])
    (ls : LineSearch R := .backtracking) (cfg : Config R := {}) : Result R (R^[I]) :=
  descentLoop fgh Prod.fst (fun o => o.2.1) (fun (_ : Unit) _ o => newtonDirection ls o)
    (fun m _ _ _ _ => m) ls cfg cfg.maxIter
    { x := x0, o := fgh x0, mem := (), iterations := 0, evals := 1 }

end SciLean.Impl.Optim
