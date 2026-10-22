import SciLeanReborn
import SciLeanReborn.Examples

/-!
# Generalization review skeleton

The generalized public API of SciLeanReborn under review (generalization plan, Phase 1; owner's
decision (b), 2026-10-21): one section per area, with `sorry` bodies. The library keeps its working,
proved `R^[I]` entry points. Phases 2–6 replace each library entry point in place with the reviewed
signature (no twins) and delete its section from this module. The only section left is `Optim`.

## Binder conventions

From NumLean's `Interfaces/Algebra/README.md` ("Vector spaces"); one mixin per operation used, no
bundle:
* ODE: `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X]`, plus `[CopyInto X]`
  (`SciLeanReborn.CopyInto`, a local proposal) for the in-place solvers; the error norm is an
  `ErrorNorm R X` argument;
* Krylov: `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`.

## The three classes of entry points

1. General `X`: only the mixins above (Quadrature values, ODE states, Krylov vectors).
2. `X` with `HasFlatRepr X Ks n`: needs flat storage (`Y^[n]` tables of interpolation and
   `solveTridiagonal`, the component-wise WRMS error norm, finite-difference Jacobians).
3. Stays `R^[I]`: genuinely coordinate-based (dense matrices, root finding in `R^[n]`, …).

## Sections, as built

The area sections end with `Calls`: `example`s at `Float^[n]` (the call shapes of the tests and of
`Examples`), `Float^[I] × Float^[J]`, `Float^[I, J]`, `Complex64^[I]` over `Float` and `ℝ^[I]`.
The section comments record the findings; `ai/notes/scilean_reborn_generalization_plan.md`,
`## Questions for review`, collects them. The `sorry` body (1, `minimize`) is listed there.
* `Instances`: `inferInstance` checks of the mixins and of the flat representations, with the
  missing ones commented out. No `sorry`.
* No `Values` section any more: Phase 3 moved the call shapes of `Quad.Rule.apply`,
  `Quad.integrate`, `Interp.interp1D` and `solveTridiagonal(Cyclic)` to
  `SciLeanRebornTests/ValuesGeneral.lean`, with their run-time tests.
* No `LinearAlgebra` section any more: Phase 2 moved every Krylov entry point to the library
  (`KrylovConfig`, `cg`, `cgInPlace`, `gmres`, `gmresInPlace`, `Arnoldi K X k`, `Lanczos R X k`,
  `arnoldi`, `lanczos`, `lanczosCoeffs`, the basis accessors and the Ritz values), and
  `SciLeanRebornTests/LinearAlgebraGeneral.lean` has their call shapes. Its findings (binders, the
  named scalar `K`, `KrylovConfig`, the storage of `K`) are recorded in the plan note and in
  `design.md` §12 (N23).
* No `ODE` section any more: Phase 4 moved the explicit solvers to the library (`CopyInto` and
  `LawfulCopyInto` in `SciLeanReborn/Basic.lean`, `ErrorNorm` (`wrms`, `normwise`, `Default`) in
  `ODE/ErrorNorm.lean`, and `step`, `stepError`, `errorNorm`, `solve`, `solveFixed`, `Result.eval`,
  `solveUntil` and the final-state solvers, all on a general `X`), and
  `SciLeanRebornTests/ODEGeneral.lean` has their call shapes.
* No `ODE.Implicit` section any more: Phase 5 moved `StageSolver R X σ`, `stepImplicit`,
  `stepBDF2`, the implicit solvers (with the trailing `errNorm`) and the adapters
  `StageSolver.dense` and `StageSolver.krylov` (`ODE/ImplicitAdapters.lean`) to the library, with
  `sorry` bodies until the stiff plan's Phase 2, and `SciLeanRebornTests/ODEGeneral.lean` has their
  call shapes.
* No `RootFinding` section any more: Phase 5 moved `newtonKrylov(InPlace)` and
  `NewtonKrylov.Config.ofDim` to the library (general `X`; the body of `newtonKrylovInPlace` stays
  `sorry` until the stiff plan's Phase 2), and `SciLeanRebornTests/RootFinding.lean` has their call
  shapes.
* No `FinDiff` section any more: Phase 5 moved `Derivatives.jvp` and `jvpInPlace` to the library
  (vector operations on a general `X`, `Y`; `jvpInPlace` with `CopyInto`), and
  `SciLeanRebornTests/FiniteDifferences.lean` has their call shapes and the former `R^[I]` forms.
* `Optim` (Phase 6): `minimize` on `X`, the split of `Method` and `minimizeBFGS`. 1 `sorry` body.
-/

namespace SciLeanReborn.Skeleton

open NumLean

noncomputable section Instances

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! ### `Float^[I]`, `Float^[I] × Float^[J]`, `Float^[I, J]` -/

example : AddGroupOps (Float^[I]) := inferInstance
example : SMul Float (Float^[I]) := inferInstance
example : Axpy Float (Float^[I]) := inferInstance
example : Inner Float (Float^[I]) := inferInstance
example : RNorm (Float^[I]) Float := inferInstance

example : AddGroupOps (Float^[I] × Float^[J]) := inferInstance
example : SMul Float (Float^[I] × Float^[J]) := inferInstance
example : Axpy Float (Float^[I] × Float^[J]) := inferInstance
example : Inner Float (Float^[I] × Float^[J]) := inferInstance
example : RNorm (Float^[I] × Float^[J]) Float := inferInstance

example : AddGroupOps (Float^[I, J]) := inferInstance
example : SMul Float (Float^[I, J]) := inferInstance
example : Axpy Float (Float^[I, J]) := inferInstance
example : Inner Float (Float^[I, J]) := inferInstance
example : RNorm (Float^[I, J]) Float := inferInstance

/-! ### `Complex64^[I]` over `Float` and over `Complex64` -/

example : AddGroupOps (Complex64^[I]) := inferInstance
example : SMul Float (Complex64^[I]) := inferInstance
example : Axpy Float (Complex64^[I]) := inferInstance
example : Inner Float (Complex64^[I]) := inferInstance
example : RNorm (Complex64^[I]) Float := inferInstance

example : RCOps Float Complex64 := inferInstance
example : SMul Complex64 (Complex64^[I]) := inferInstance
example : Axpy Complex64 (Complex64^[I]) := inferInstance
example : Inner Complex64 (Complex64^[I]) := inferInstance

/-! ### At `ℝ` -/

example : AddGroupOps (ℝ^[I]) := inferInstance
example : SMul ℝ (ℝ^[I]) := inferInstance
example : Axpy ℝ (ℝ^[I]) := inferInstance
example : Inner ℝ (ℝ^[I]) := inferInstance
example : RNorm (ℝ^[I]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I] × ℝ^[J]) := inferInstance
example : SMul ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Axpy ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Inner ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : RNorm (ℝ^[I] × ℝ^[J]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I, J]) := inferInstance
example : SMul ℝ (ℝ^[I, J]) := inferInstance
example : Axpy ℝ (ℝ^[I, J]) := inferInstance
example : Inner ℝ (ℝ^[I, J]) := inferInstance
example : RNorm (ℝ^[I, J]) ℝ := inferInstance

example : AddGroupOps (ℂ^[I]) := inferInstance
example : SMul ℝ (ℂ^[I]) := inferInstance
example : RNorm (ℂ^[I]) ℝ := inferInstance
example : Inner ℂ (ℂ^[I]) := inferInstance
-- NumLean deliberately has no `Inner ℝ (ℂ^[I])` (the real part of the Hermitian inner product is
-- not a `Inner` mixin of the complex tensor), and no `Axpy ℝ (ℂ^[I])`: both fail to synthesize
-- as of NumLean 2be7e9c. Real-scalar algorithms on complex vectors go through `Complex64^[I]` over
-- `Float` (where `Axpy Float` and `Inner Float` exist) or through `Inner ℂ`.

/-! ### Flat representations

`HasFlatRepr` resolves at every type below except the complex tensors. `HasDefaultFlatRepr`
(needed for `Y^[n]` storage of the values) is missing, as of NumLean 2be7e9c, at
* `Float^[I] × Float^[J]` over `Buffer Float` and `ℝ^[I] × ℝ^[J]` over `Array ℝ` (no product
  instance; the `HasFlatRepr` of the product exists),
* `Complex64^[I]`, `Complex64` over `Buffer Float`, `ℂ^[I]` over `Array ℝ` (no `HasFlatRepr` either).
Consequence: tables `Y^[n]` (interpolation, `solveTridiagonal`) exist for `Y := Float`,
`Float^[J]`, `Float^[I, J]` and the real analogues only. -/

example : ∃ n, Nonempty (HasFlatRepr (Float^[I]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I] × Float^[J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I, J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I, J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩

example : HasDefaultFlatRepr (Float^[I]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (Float^[I, J]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I]) (Array ℝ) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I, J]) (Array ℝ) := inferInstance

-- Missing (the checks are commented out; each fails to synthesize):
-- example : HasDefaultFlatRepr (Float^[I] × Float^[J]) (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) := inferInstance
-- example : HasDefaultFlatRepr Complex64 (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (Complex64^[I]) (Buffer Float) := inferInstance
-- example : HasFlatRepr (Complex64^[I]) (Buffer Float) _ := inferInstance
-- example : HasFlatRepr (ℂ^[I]) (Array ℝ) _ := inferInstance

end Instances

namespace Optim

/-! ## Optim: gradient descent and L-BFGS on a general `X` (Phase 6 replaces this section)

The generalized signature of `minimize` (`Optimization/Basic.lean`) for the two methods that need
only vector operations, and the split of the library's `Method`. `LineSearch R`, `Config R`,
`Status` and `Result R X` are reused unchanged (the result is already generic in `X`).

### Binders

`{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]`,
with the oracle `fg : X → R × X`, `fg x = (f x, ∇f x)`. The gradient `g` and the directions `d` live
in `X` (the Riesz representative of the derivative for the inner product of `Inner R X`); the line
search needs the slope `φ' 0 = ⟪g, d⟫` (`Inner R X`), the iterates are `axpy`s, and the tests use
the norm `rnorm` of `X`: `‖∇f‖ ≤ gtol` and `‖x' - x‖ ≤ xtol * (1 + ‖x'‖)` (the contract of
`minimize` below). There is no `CopyInto`: the oracle and the iterates are pure values. As for the
Krylov solvers, `rnorm` and the Hilbert norm of `Inner R X` are assumed to agree (at `R^[I]`,
products and
`Complex64^[I]` over `Float` they do), so that `‖g‖² = ⟪g, g⟫`.

### The split of `Method`

Today's `Method` has `gradientDescent`, `bfgs` and `lbfgs`. `bfgs` keeps a dense inverse-Hessian
approximation `H : R^[I, I]` (`O(n²)` memory, a matrix-vector product per step), which needs an
indexing of the components: it is coordinate-based by nature, like `newtonSystem`, and does not
generalize to a vector space `X` with only `axpy`, `inner` and `rnorm`. Recommended split:
* `Method R` of `minimize` on `X`: `gradientDescent ls | lbfgs memory ls` (below);
* `.bfgs` leaves `Method` and becomes its own entry point `minimizeBFGS` at `R^[I]`, with
  `ls := .strongWolfe` and the same `Config` and `Result`; its body is the library's `bfgs`.
Alternatives, for the questions:
* (b) keep `Method` with `.bfgs` and gate it by `[HasFlatRepr X Rs n]`: an inductive constructor
  cannot carry an instance condition, so either `minimize` takes `HasFlatRepr` for every method
  (which excludes `Complex64^[I]` and any state without flat storage, though it keeps one entry
  point) or `.bfgs` is rejected at run time on a state that cannot support it;
* (c) keep `minimize` as it is at `R^[I]` for all three methods and add a second `minimize` on `X`
  for the two (a twin, against the plan's no-twins rule).
The split changes existing call sites only for `.bfgs`: `Optim.minimize q x0 (.bfgs ls) cfg` becomes
`Optim.minimizeBFGS q x0 ls cfg` (`SciLeanRebornTests/Optimization.lean`: the `.bfgs` tests and
`Examples`); `.gradientDescent ls` and `.lbfgs memory ls` calls are unchanged.

### Unchanged

`minimizeNewton` (a dense Hessian `R^[I, I]` solved by LU), `nelderMead` (a simplex of coordinates,
the max norm of its diameter), `minimize1D` and `goldenSection` (scalar) stay at `R^[I]` and `R`;
examples below show them elaborating. `LineSearch`, `Config` and `Status` are unchanged.
-/

open SciLeanReborn.Optim (LineSearch Config Status Result)

/-- First-order methods for `minimize` on a general `X`: the library's `Method` without `bfgs`. -/
inductive Method (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Steepest descent. -/
  | gradientDescent (ls : LineSearch R := .backtracking)
  /-- Limited-memory BFGS keeping the last `memory` pairs (two-loop recursion). -/
  | lbfgs (memory : ℕ := 10) (ls : LineSearch R := .strongWolfe)

/-- The line search a method uses. -/
def Method.lineSearch {R Rs : Type} [RealModelOps R Rs] : Method R → LineSearch R
  | .gradientDescent ls | .lbfgs _ ls => ls

/-- Minimize `f` from `x0` with a first-order method. `fg x = (f x, ∇f x)`, `∇f x : X` the
gradient for the inner product of `Inner R X`. `‖·‖` is `rnorm` of `X`.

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
  when full), `head ← (head + 1) % memory`, `count ← min (count + 1) memory`, `γ ← sy / ⟪y, y⟫`;
  a pair with `sy ≤ 0` is skipped (the memory is unchanged), which keeps `H` positive definite.
  The two-loop recursion is `q ← g`; from the newest pair to the oldest `αₖ ← ρₖ ⟪sₖ, q⟫`,
  `q ← q - αₖ yₖ`; `r ← γ q` (`γ = 1` before the first pair); from the oldest to the newest
  `β ← ρₖ ⟪yₖ, r⟫`, `r ← r + (αₖ - β) sₖ`; `d = -r`. With `memory = 0` (or before the first pair) it
  is steepest descent.

**Stopping.** Exit order of each pass: (1) `0 < gtol ∧ ‖g‖ ≤ gtol` gives `.converged`; (2) no
iteration left (`cfg.maxIter` accepted steps taken) gives `.maxIter`; (3) a failed line search
gives `.lineSearchFailed` and keeps the current point; (4) otherwise the step is accepted
(`iterations + 1`), and `.converged` follows if `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or
`0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`. The result is the current point with `f` from its stored
oracle output, `iterations` = accepted steps and `evals` = oracle calls (`1` plus all trials). -/
def minimize {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    [Inner R X] [RNorm X R] (fg : X → R × X) (x0 : X) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R X :=
  sorry

/-- BFGS with a dense inverse-Hessian approximation `H : R^[I, I]` (`O(n²)` memory) and the line
search `ls` (default strong Wolfe, which gives the positive curvature BFGS needs), at `R^[I]`: the
library's `Method.bfgs` as its own entry point (section docstring, *The split of `Method`*). The
direction is `d = -H g`; after an accepted step `H` gets the BFGS update with `s = x' - x`,
`y = g' - g`; the stopping rules, `Config` and `Result` are those of `minimize`. -/
def minimizeBFGS {R Rs : Type} [RealModelOps R Rs] {I : Type} {nI : ℕ} [IndexType I nI]
    (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (ls : LineSearch R := .strongWolfe)
    (cfg : Config R := {}) : Result R (R^[I]) :=
  SciLeanReborn.Impl.Optim.bfgs fg x0 ls cfg

section Calls

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! `Float^[n]`: the Rosenbrock calls of `Examples` and the tests (`testGradientDescent`,
`testBFGS`, `testLBFGS`). -/

example : Result Float (Float^[2]) := minimize Examples.rosenbrock ⊞[-1.2, 1.0]
example : Result Float (Float^[2]) :=
  minimize Examples.rosenbrock ⊞[-1.2, 1.0] (.gradientDescent (.backtracking (c₁ := 1e-4)))
    { gtol := 1e-6, maxIter := 10000 }
example (memory : ℕ) (ls : LineSearch Float) : Result Float (Float^[2]) :=
  minimize Examples.rosenbrock ⊞[-1.2, 1.0] (.lbfgs memory ls) { gtol := 1e-8 }
example (q : Float^[2] → Float × Float^[2]) (α : Float) : Result Float (Float^[2]) :=
  minimize q ⊞[-3.0, 4.0] (.gradientDescent (.fixed α)) { gtol := 0, maxIter := 25 }
example (q : Float^[2] → Float × Float^[2]) : Result Float (Float^[2]) :=
  minimize q ⊞[-3.0, 4.0] (.gradientDescent .backtracking) { gtol := 0, xtol := 1e-9 }
example (ls : LineSearch Float) : Result Float (Float^[2]) :=
  minimizeBFGS Examples.rosenbrock ⊞[-1.2, 1.0] ls { gtol := 1e-8 }
example (q : Float^[2] → Float × Float^[2]) : Result Float (Float^[2]) :=
  minimizeBFGS q ⊞[-3.0, 4.0] (.strongWolfe (c₂ := 1e-6)) { gtol := 1e-8 }
example (q : Float^[2] → Float × Float^[2]) : Result Float (Float^[2]) :=
  minimizeBFGS q ⊞[-3.0, 4.0]
/-- With the finite-difference gradient (`Examples.rosenbrockFD`). -/
example : Result Float (Float^[2]) :=
  minimize
    (fun x => ((Examples.rosenbrock x).1,
      SciLeanReborn.FinDiff.Derivatives.gradient (fun y => (Examples.rosenbrock y).1) x))
    ⊞[-1.2, 1.0] .lbfgs { gtol := 1e-5 }

/-! `Float^[I] × Float^[J]`: the quadratic `f (u, w) = ½ ‖u - a‖² + 2 ‖w - b‖²`. -/

section Quadratic

variable (a : Float^[I]) (b : Float^[J])

/-- The oracle `(f, ∇f)` of the quadratic at a product point. -/
def quadFG (p : Float^[I] × Float^[J]) : Float × (Float^[I] × Float^[J]) :=
  let u := p.1 - a
  let w := p.2 - b
  (0.5 * (RNorm.rnorm u * RNorm.rnorm u) + 2 * (RNorm.rnorm w * RNorm.rnorm w),
    (u, (4 : Float) • w))

example (x0 : Float^[I] × Float^[J]) : Result Float (Float^[I] × Float^[J]) :=
  minimize (quadFG a b) x0
example (x0 : Float^[I] × Float^[J]) : Result Float (Float^[I] × Float^[J]) :=
  minimize (quadFG a b) x0 (.gradientDescent (.fixed 0.2)) { gtol := 0, maxIter := 25 }
example (x0 : Float^[I] × Float^[J]) : Result Float (Float^[I] × Float^[J]) :=
  minimize (quadFG a b) x0 (.lbfgs 5 (.strongWolfe (c₂ := 0.5))) { gtol := 1e-10 }

end Quadratic

/-! `Float^[I, J]` and `Complex64^[I]` over `Float` (the real part of the Hermitian product). -/

example (fg : Float^[I, J] → Float × Float^[I, J]) (x0 : Float^[I, J]) :
    Result Float (Float^[I, J]) :=
  minimize fg x0 (.lbfgs 10)
example (fg : Complex64^[I] → Float × Complex64^[I]) (x0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  minimize fg x0 (.gradientDescent .backtracking)

/-! Unchanged: `minimizeNewton`, `nelderMead` at `R^[I]`; `minimize1D`, `goldenSection` at `R`. -/

example (fgh : Float^[2] → Float × Float^[2] × Float^[2, 2]) :
    Result Float (Float^[2]) :=
  SciLeanReborn.Optim.minimizeNewton fgh ⊞[-1.2, 1.0] .backtracking {}
example : Result Float (Float^[2]) :=
  SciLeanReborn.Optim.nelderMead (fun x => (Examples.rosenbrock x).1) ⊞[-1.2, 1.0]
example : Result Float Float :=
  SciLeanReborn.Optim.minimize1D (fun x : Float => (x - 1) * (x - 1) + Float.sin x) 0 3
example : Result Float Float :=
  SciLeanReborn.Optim.goldenSection (fun x : Float => (x - 1) * (x - 1)) 0 3

end Calls

end Optim

end SciLeanReborn.Skeleton
