module

public import SciLean.Basic
public import SciLean.ODE.Types
public import SciLean.LinearAlgebra.Direct
public import SciLean.LinearAlgebra.Iterative

/-!
# ODE: stage solvers

Builds the `SciLean.ODE.StageSolver` that the implicit solvers of `SciLean.ODE.Implicit` take.
Neither is implemented yet.

* `StageSolver.dense`: LU factorization. It needs flat storage (`[HasFlatRepr X Rs n]`), which
  covers `R^[I]`, products and `R^[I, J]`. A dense Jacobian has one row per flat component, so it
  is typed by the flat length `n`: `nI` at `R^[I]`, `nI * nJ` at `R^[I, J]`, and `nI + nJ` at a
  product.
* `StageSolver.krylov`: matrix-free GMRES. It works with `[Inner R X]`. Use it for large problems
  and for `Complex64^[I]`, which has no flat storage.

Both take the mass operator as `mass`, the identity by default.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

section Dense

-- `StageSolver.dense` keeps `[HasFlatRepr X Rs n]` inline: a `def` includes a section instance
-- variable only if its body uses it, and the body is `sorry`.
variable {X : Type} {n : ℕ}

/-- Will build a stage solver that assembles $W = M - hγ J$ and factors it by LU
(`SciLean.LinearAlgebra.LU.factor`). The factorization is reused by every stage and Newton
iteration until the next `jacobian` or `factor`.

* `jac`: `jac t x` is the Jacobian of the right-hand side, in the flat components of the state.
* `mass`: `mass v dst` writes $M v$ into `dst`. The identity by default. The dense $M$ will be
  assembled once by applying it to the unit vectors.

`factor` will report `breakdown` on a tiny pivot: an exactly singular $W$ at `ℝ`, or
`|pivot| ≤ machinePrec · ‖W‖` at `Float`. `solve` will ignore its tolerance, as it is direct.

Not implemented yet. -/
def StageSolver.dense [HasFlatRepr X Rs n] (jac : R → X → R^[n, n]) (mass : X → X → X := fun v _ => v) :
    StageSolver R X (R^[n, n] × Option (SciLean.LinearAlgebra.LU R (Fin n))) :=
  sorry

end Dense

section Krylov

-- As for `StageSolver.dense`, the instance binders stay inline.
variable {X : Type}

/-- Will build a matrix-free stage solver that solves $W v = M v - hγ J v$ by GMRES with right
preconditioning (`SciLean.LinearAlgebra.gmresInPlace`), starting from zero.

* `jvp`: `jvp t x v dst` writes the Jacobian at time `t` and state `x` applied to `v` into `dst`.
* `maxIter`: the iteration limit of GMRES, with no default since the dimension is not known here.
  At `R^[I]`, `10 * nI` is customary.
* `mass`: `mass v dst` writes $M v$ into `dst`. The identity by default.
* `prec`: the right preconditioner, `prec t x hγ r z` writes $P r ≈ W^{-1} r$ into `z`. None by
  default.
* `restart`: the GMRES restart length.

GMRES will stop at $‖r - W δ‖ ≤ tol ‖r‖$, in the norm $√⟪v, v⟫$, and report its status as it is.
The solvers measure in `rnorm`, so this assumes `rnorm v = √⟪v, v⟫`, which holds at `R^[I]`,
products and `Complex64^[I]` over `Float`. With another `RNorm` on the state, the linear
tolerance is measured differently from the error tests.

Not implemented yet. -/
def StageSolver.krylov [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [CopyInto X] (jvp : R → X → X → X → X) (maxIter : ℕ)
    (mass : X → X → X := fun v _ => v) (prec : R → X → R → X → X → X := fun _ _ _ r _ => r)
    (restart : ℕ := 20) : StageSolver R X (R × X × R) :=
  sorry

end Krylov

end SciLean.ODE
