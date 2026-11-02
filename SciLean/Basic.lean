module

public import NumLean
public import NumLean.Interfaces.RealModel

/-!
# SciLean: shared conventions

This file is deliberately small. The areas (`RootFinding`, `Optimization`, `Quadrature`,
`Interpolation`, `LinearAlgebra`, `ODE`, `FiniteDifferences`) share only three things:

1. **The scalar.** Every algorithm is generic in `{R : Type} {Rs : Type} [RealModelOps R Rs]`
   and runs at `Float`. Specifications and theorems are stated at `R := ℝ` on the *same*
   functions, using Mathlib's analysis (`ContinuousOn`, `intervalIntegral`, `gradient`, …).
   NumLean provides the `ℝ` model, so that this is possible.
2. **Scientific literals.** NumLean scalars have `RatCast`; Mathlib's `NNRatCast.toOfScientific`
   serves generic scalars (option defaults read `1e-8`), `Float` and `ℝ` keep their own.
3. **States and values are general vector spaces.** Integrands, interpolated data and solver
   states take values in `X` (or `Y`), and generic code takes one NumLean mixin per operation it
   uses: `[AddGroupOps X] [SMul R X]`, `[Axpy R X]`, `[Inner K X]`, `[RNorm X R]` where a norm is
   taken, `[CopyInto X]` for in-place forms. There is no bundle class. Instances: `R`, `R^[I]`, nested tensors, products, and `Complex64^[I]` over `Float`.
   Component-wise algorithms stay at `R^[I]` or take `[HasFlatRepr X Rs n]`; `Y^[n]` tables need
   `HasDefaultFlatRepr Y`. Statements are at `ℝ` on a generic `X`/`Y`, with exactly one of three
   sets of instance arguments, each in its own `section` of the Spec file, from `variable`:

   | Level (section) | Instance arguments | For which statements | Example theorems |
   |---|---|---|---|
   | `NumLeanOps` | `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`, + `[CopyInto X]` for in-place forms, `[Inner ℝ X] [RNorm X ℝ]` where the Impl needs them | structural statements that use no law (sizes, end points, `…Final_eq`, `…InPlace_eq`) | `ODE.solve_sizes`, `ODE.solveFinal_eq`, `Roots.newtonKrylov_fx` |
   | `Lawful` | `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`; for error bounds also `[RNorm X ℝ] [LawfulRNorm X]` (and `[NormedAddCommGroup X] [NormedSpace ℝ X]` in the sibling section `ErrorBounds`, only where derivatives or `∫` need the topology); for `minimize` also `[Inner ℝ X] [RNorm X ℝ]`, with `[LawfulRNormInner ℝ X]` for `minimize_converged` | formulas of the algorithm over a vector space, and error bounds in `rnorm` | `ODE.step_eq`, `ODE.solveFixed_error_le`, `Optim.minimize_converged` |
   | `Krylov` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`; for Newton–Krylov also `[RNorm X ℝ] [LawfulRNormInner ℝ X]` | Krylov methods and optimization rates, in `norm₂ ℝ x = √⟪x, x⟫` | `LinearAlgebra.cg_minimizes`, `LinearAlgebra.arnoldi_orthonormal`, `Roots.newtonKrylov_local_convergence`, `Optim.gdStep_rate` |

   `X` is not an `InnerProductSpace`: the Mathlib norm of a product `X × Y` is the max norm, while
   `rnorm` (NumLean's `instRNormProd`) and `norm₂` are the L2 norm, so the Mathlib structure on
   a product does not carry the norm the algorithms use. The norm of a `Normed…` binder is
   only the topology (continuity, derivatives, `∫`). Norm statements are therefore written in
   `RNorm.rnorm` with the instance `[LawfulRNorm X]` (a continuous seminorm: triangle inequality,
   `rnorm (c • v) = |c| * rnorm v`, continuity) instead of laws such as `hsmul` as hypotheses, or
   in `norm₂ ℝ` over `AdjointSpace` for Krylov, with `[LawfulRNormInner ℝ X]` (`rnorm v = norm₂ ℝ v`)
   where a method mixes the two; they never use Mathlib's `‖·‖`. The Quadrature `Composite` bounds are the exception: they are stated in Mathlib's `‖·‖` (owner, PR 17 review), with the Theory in a continuous seminorm. These are `Lawful*` classes
   because rounded `Float` norms break the laws (as `LawfulAxpy`). `ℝ^[I]` is an
   instance of every level.

There is no shared problem/algorithm/options/result abstraction, no common return-code type and
no common statistics record: each area has one small `Config`, one `Result` and one `Status`
with only the outcomes that area can produce.

The in-place solvers (ODE, implicit, `newtonKrylovInPlace`, `jvpInPlace`) take one more mixin,
NumLean's `CopyInto X`, whose law `copyInto_eq` is a field.
-/

@[expose] public section

namespace SciLean

open NumLean

end SciLean
