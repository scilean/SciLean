import SciLeanReborn
import SciLeanReborn.Examples

/-!
# Optimization on a general point type `X` (generalization plan, Phase 6)

Call shapes of `Optim.minimize`, which takes `{X} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]
[RNorm X R]` and the oracle `fg : X → R × X`, and of `Optim.minimizeBFGS`, which stays at `R^[I]`.
The `example`s only have to elaborate; the iterates are tested in `Optimization.lean`.

* `Float^[2]`: the Rosenbrock calls of `Examples` and of the tests (`testGradientDescent`,
  `testBFGS`, `testLBFGS`) with `.gradientDescent` (`.fixed`, `.backtracking`) and `.lbfgs`, the
  `minimizeBFGS` calls that replace the former `.bfgs`, and the finite-difference gradient;
* the product `Float^[I] × Float^[J]`, with the quadratic `f (u, w) = ½ ‖u - a‖² + 2 ‖w - b‖²`;
* `Float^[I, J]` and `Complex64^[I]` over `Float` (the real part of the Hermitian product);
* unchanged: `minimizeNewton` and `nelderMead` at `R^[I]`, `minimize1D` and `goldenSection` at `R`.

The Spec statements of `Optimization/Spec.lean` stay at `ℝ^[I]` (`Optimization.lean`).
-/

namespace SciLeanRebornTests.OptimizationGeneral

open NumLean SciLeanReborn SciLeanReborn.Optim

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
      FinDiff.Derivatives.gradient (fun y => (Examples.rosenbrock y).1) x))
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
  minimizeNewton fgh ⊞[-1.2, 1.0] .backtracking {}
example : Result Float (Float^[2]) :=
  nelderMead (fun x => (Examples.rosenbrock x).1) ⊞[-1.2, 1.0]
example : Result Float Float :=
  minimize1D (fun x : Float => (x - 1) * (x - 1) + Float.sin x) 0 3
example : Result Float Float :=
  goldenSection (fun x : Float => (x - 1) * (x - 1)) 0 3

end SciLeanRebornTests.OptimizationGeneral
