/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# SciLean: conventions

What every area of the library has in common. For what the library offers, start at `SciLean`.

## Scalars

Every algorithm is generic in a scalar `R`, through `{R : Type} {Rs : Type} [RealModelOps R Rs]`.
You run it at `Float`. Its theorems are stated about the same functions at `R := ℝ`, using Mathlib's
analysis (`ContinuousOn`, `intervalIntegral`, `gradient`, …).

Scientific literals work at a generic scalar, so option defaults can read `1e-8`.

## Points and values

Integrands, interpolated data and solver states can be any vector space `X` (or `Y`) with the
operations a function needs. Each is a separate NumLean class, and a signature lists only what it
uses:

| Class | Needed for |
|---|---|
| `[AddGroupOps X] [SMul R X]` | adding and scaling |
| `[Axpy R X]` | the update $y + α x$ |
| `[Inner K X]` | inner products |
| `[RNorm X R]` | taking a norm |
| `[CopyInto X]` | the in-place functions |

These work at `R`, `R^[I]`, nested tensors, products, and `Complex64^[I]` over `Float`. The one gap
is `Inner` at `R` itself, so a bare scalar cannot be the state of a function that needs an inner
product, such as `SciLean.Optim.minimize`.
Component-wise algorithms stay at `R^[I]` or take `[HasFlatRepr X Rs n]`, and `Y^[n]` tables need
`HasDefaultFlatRepr Y Rs`.

## Results

Each area that iterates has its own small `Config`, `Result` and `Status`, with only the outcomes
that area can produce; Interpolation has none of them, since it cannot fail this way. There is no
common solver abstraction. Check the `status` of a result before using it.

## Reading the theorems

Theorems are stated at `ℝ` on a general `X` or `Y`, at one of three levels of assumptions. The
sections of the theorem files are named after them.

| Level | Assumes | Used for | Examples |
|---|---|---|---|
| `NumLeanOps` | `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`, plus `[CopyInto X]` for in-place forms and `[Inner ℝ X] [RNorm X ℝ]` where the function uses them | statements needing no algebraic laws: sizes, end points, agreement of the final-state and in-place forms | `SciLean.ODE.solve_sizes`, `SciLean.ODE.solveFinal_eq` |
| `Lawful` | `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`; for error bounds also `[RNorm X ℝ] [LawfulRNorm X]`, and `[NormedAddCommGroup X] [NormedSpace ℝ X]` in the section `ErrorBounds` where derivatives or integrals need the topology; for `SciLean.Optim.minimize` also `[Inner ℝ X] [RNorm X ℝ]` | the formulas of an algorithm, and error bounds in $‖·‖_2$ | `SciLean.ODE.step_eq`, `SciLean.ODE.solveFixed_error_le`, `SciLean.Optim.minimize_converged` |
| `Krylov` | `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]` | Krylov methods and optimization rates, in $‖x‖_2 = √⟪x, x⟫$ | `SciLean.LinearAlgebra.cg_minimizes`, `SciLean.LinearAlgebra.arnoldi_orthonormal`, `SciLean.Optim.gdStep_rate` |

`ℝ^[I]` satisfies every level.

## Norms

The norm of the algorithms is NumLean's `‖x‖₂` (`NumLean.RNorm`), and its square `‖x‖₂²`, which is
computed without a square root. Norm statements on a general `X` use it, not Mathlib's $‖·‖$,
because Mathlib's norm on a product `X × Y` is the max norm while `‖·‖₂` is the L2 norm. For the
same reason `X` is not an `InnerProductSpace`. The norm of a
`Normed…` argument only supplies the topology, for continuity, derivatives and integrals.

* `[LawfulRNorm X]` says `‖·‖₂` is a continuous seminorm: it satisfies the triangle inequality,
  `‖c • v‖₂ = |c| * ‖v‖₂` and `‖v‖₂ ^ 2 = ‖v‖₂²`.
* `[LawfulRNormInner ℝ X]` says that `‖v‖₂²` is `⟪v, v⟫`, so $‖v‖_2 = √⟪v, v⟫$, for methods that
  also use the inner product.

These are `Lawful…` classes, separate from the operations, because rounded `Float` norms break the
laws. The exceptions use $‖·‖$: statements at fixed types (scalars, `ℝ^[I]`, `ℝ^[I, J]`), where it
is the L2 norm, and a few on a normed space, such as the Quadrature `Composite` bounds and the
implicit ODE bounds.
-/

@[expose] public section

namespace SciLean

open NumLean

-- GAP: NumLean has `LawfulRNorm ℝ` and `LawfulRNorm ℂ` but none of these three. They belong next to
-- `NumLean.instLawfulRNormReal`.

/-- The norm of `ℝ` is the one of its inner product. With it, `ℝ^[I] × ℝ` and `ι → ℝ` are lawful
too. -/
instance instLawfulRNormInnerReal : LawfulRNormInner ℝ ℝ where
  rnormSq_eq_re_inner v := by
    rw [← LawfulRNorm.rnorm_sq]; change |v| ^ 2 = _; simp [sq]
  rnorm_eq_norm₂ v := (norm₂_eq_norm (𝕜 := ℝ) v).symm

/-- The norm of `ℂ` is the one of its real inner product. -/
instance instLawfulRNormInnerRealComplex : LawfulRNormInner ℝ ℂ where
  rnormSq_eq_re_inner v := by
    rw [← LawfulRNorm.rnorm_sq]; change ‖v‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]; rfl
  rnorm_eq_norm₂ v := (norm₂_eq_norm (𝕜 := ℝ) v).symm

/-- On a real inner product space of Mathlib, such as `EuclideanSpace ℝ ι`, where `‖x‖₂` is
Mathlib's norm, it is the one of the inner product. -/
instance (priority := low) instLawfulRNormInnerOfInnerProductSpace {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : LawfulRNormInner ℝ E where
  rnormSq_eq_re_inner v := by
    change ‖v‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]; rfl
  rnorm_eq_norm₂ v := (norm₂_eq_norm (𝕜 := ℝ) v).symm

end SciLean
