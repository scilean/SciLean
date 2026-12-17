/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.Optimization.Internal.Impl.Descent
public import SciLean.Optimization.Internal.Impl.LBFGS
public import SciLean.Optimization.Internal.Impl.LineSearch

/-!
# First-order minimization

Implementations of `minimize`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Optim

open NumLean SciLean.Optim

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]

/-- Gradient descent with the line search `ls`: the descent loop (`descentLoop`) with no memory and
the
direction `-g`, where `(f, g) = fg x`. With `.fixed α` the new point is `x + α • (-g)`, which at ℝ
is `x - α • ∇f x`.

Exit order of each pass: (1) `0 < gtol ∧ ‖g‖₂ ≤ gtol` gives `.converged`; (2) no iteration left
(`cfg.maxIter` accepted steps taken) gives `.maxIter`; (3) a failed line search gives
`.lineSearchFailed` and keeps the current point; (4) otherwise the step is accepted
(`iterations + 1`), and `.converged` follows if `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or
`0 < xtol ∧ ‖x' - x‖₂ ≤ xtol * (1 + ‖x'‖₂)`. The result is the current point with `f` from its stored
oracle output, `iterations` = accepted steps and `evals` = oracle calls (`1` plus all trials). -/
def gradientDescent (fg : X → R × X) (x0 : X) (ls : LineSearch R)
    (cfg : Config R) : Result R X :=
  descentLoop fg Prod.fst Prod.snd (fun (_ : Unit) _ o => some (-o.2)) (fun m _ _ _ _ => m) ls cfg
    cfg.maxIter { x := x0, o := fg x0, mem := (), iterations := 0, evals := 1 }

/-- Minimize `f` from `x0` with a first-order method. Implements `Optim.minimize`.
`.gradientDescent ls` is `gradientDescent`, `.lbfgs memory ls` is `lbfgs`. `fg x = (f x, ∇f x)`,
`∇f x : X` the gradient for the inner product of `Inner R X` (the Riesz representative of the
derivative). As for the Krylov solvers, the method assumes
`‖v‖₂ = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at `ℝ`; at `Float` the analogue), so that
`‖g‖₂² = ⟪g, g⟫`. They agree at `R^[I]`, products, `R^[I, J]` and `Complex64^[I]` over `Float`; with a
different `RNorm` the stopping tests mix two norms (`gtol` is tested in `‖·‖₂`, the line search and
the directions use `⟪·, ·⟫`).

**Iteration.** At the iterate `x` with `(f, g) = fg x`: the direction is `d = -g` for
`gradientDescent`, and `d = -H g` by the L-BFGS two-loop recursion for `lbfgs`; the step `α` comes
from the line search on `φ α = f (x + α • d)` with the slope `φ' 0 = ⟪g, d⟫`, and the new point is
`x' = x + α • d` (`axpy`).
* *Line searches* (`LineSearch`), each trial computing `x + α • d` once and calling `fg` on it:
  `fixed α` accepts the step `α` without a test; `backtracking c₁ ρ` starts at `α = 1` and shrinks
  by `ρ` until the Armijo condition `φ α ≤ φ 0 + c₁ α φ' 0` (and `φ α ≤ φ 0`) holds; `strongWolfe c₁
  c₂` also asks `|φ' α| ≤ c₂ |φ' 0|`, `φ' α = ⟪∇f (x + α • d), d⟫` (bracketing and zoom,
  Nocedal–Wright 3.5, 3.6). If `φ' 0 ≥ 0` (not a descent direction) no trial is made and the
  search fails.
* *L-BFGS history.* A ring of `memory` slots of pairs `(s, y) = (x' - x, g' - g)`, held as
  `S Y : Array X` of size `memory` (slot `k` of each), with `ρ : Array R`, `ρₖ = 1 / ⟪sₖ, yₖ⟫`, the
  next slot to write `head`, the number of stored pairs `count ≤ memory`, and the scaling `γ`. After
  an accepted step with `sy = ⟪s, y⟫ > 0` the pair is stored in slot `head` (overwriting the oldest
  when full), `head ← (head + 1) % memory`, `count ← min (count + 1) memory`, `γ ← sy / ‖y‖₂²`;
  a pair with `sy ≤ 0` is skipped (the memory is unchanged), which keeps `H` positive definite.
  The two-loop recursion is `q ← g`; from the newest pair to the oldest `αₖ ← ρₖ ⟪sₖ, q⟫`,
  `q ← q - αₖ yₖ`; `r ← γ q` (`γ = 1` before the first pair); from the oldest to the newest
  `β ← ρₖ ⟪yₖ, r⟫`, `r ← r + (αₖ - β) sₖ`; `d = -r`. With `memory = 0` (or before the first pair) it
  is steepest descent.

**Stopping.** Exit order of each pass: (1) `0 < gtol ∧ ‖g‖₂ ≤ gtol` gives `.converged`; (2) no
iteration left (`cfg.maxIter` accepted steps taken) gives `.maxIter`; (3) a failed line search
gives `.lineSearchFailed` and keeps the current point; (4) otherwise the step is accepted
(`iterations + 1`), and `.converged` follows if `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or
`0 < xtol ∧ ‖x' - x‖₂ ≤ xtol * (1 + ‖x'‖₂)`. The result is the current point with `f` from its stored
oracle output, `iterations` = accepted steps and `evals` = oracle calls (`1` plus all trials). -/
def minimize (fg : X → R × X) (x0 : X) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R X :=
  match method with
  | .gradientDescent ls => gradientDescent fg x0 ls cfg
  | .lbfgs memory ls => lbfgs fg x0 memory ls cfg

end SciLean.Impl.Optim
