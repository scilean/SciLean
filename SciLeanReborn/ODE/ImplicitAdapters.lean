module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Types
public import SciLeanReborn.LinearAlgebra.Direct
public import SciLeanReborn.LinearAlgebra.Iterative

/-!
# ODE: stage-solver adapters

The two oracles `StageSolver` (types in `SciLeanReborn.ODE.Types`) for the implicit solvers of
`SciLeanReborn.ODE.Implicit`, on a general state `X`:

* `StageSolver.dense`: LU of `W = M - hγ J` on the flat components of the state, for any `X` with
  flat storage `[HasFlatRepr X Rs n]`.
* `StageSolver.krylov`: matrix-free GMRES on `v ↦ M v - hγ J v`, for any `X` with the binders of
  GMRES (`[Inner R X]`), with the iteration limit `maxIter` explicit.

Both take the mass operator `mass` (default: the identity), which is also the oracle's
`applyMass`, so that `M` has one source of truth. The bodies are `sorry`: they are the stiff
plan's Phases 2+.

**The choice of `.dense` on flat storage.** A dense matrix needs an indexing of the components,
and `HasFlatRepr` is exactly that (the same hypothesis as `ErrorNorm.wrms` and the finite-difference
Jacobians); it covers product states (a coupled position/velocity system with a Jacobian) and
`R^[I, J]`. `Complex64^[I]` has no `HasFlatRepr` and a complex LU is out of scope, so it needs
`.krylov`. The price is the type of `n` (gap N25): `HasFlatRepr` of `R^[I]` has `n = nI * 1`, of
`R^[I, J]` `nI * (nJ * 1)` and of a product `nI * 1 + nJ * 1`, so at a generic `I` the Jacobian is
typed `R^[nI * 1, nI * 1]` (at a numeral `n`, `n * 1` reduces to `n`).
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

section Dense

-- `StageSolver.dense` keeps `[HasFlatRepr X Rs n]` inline: a `def` includes a section instance
-- variable only if its body uses it, and the body is a `sorry` skeleton.
variable {X : Type} {n : ℕ}

/-- The **dense** stage solver, on any state with flat storage `[HasFlatRepr X Rs n]` (module
docstring: the choice and its price, gap N25: the Jacobian is typed by the flat length, `nI * 1` at
`R^[I]`). `jac t x` is the Jacobian `∂f/∂x (t, x)` in the flat components, `R^[n, n]`; `mass v dst`
writes `M v` into `dst` (in place, default: the identity), which is also the oracle's `applyMass`,
so `M` has one source of truth. The dense `M` is assembled by applying `mass` to the unit vectors
(`HasFlatRepr.fromVector`) once, at the first `factor`. State: the last Jacobian, the assembled `M`
and the factorization of the last `factor`. `jacobian st t x` stores `jac t x` and drops the
factorization. `factor st hγ` assembles `W = M - hγ J` and factors it once by
`LinearAlgebra.LU.factor` on `Fin n`: `converged` with the factorization stored, or `breakdown` when
`LU.factor` returns `none`, a zero pivot (exactly singular `W` at `ℝ`, an exact `0` at `Float`;
GAP(N18): the test should be `|pivot| ≤ machinePrec · ‖W‖`). `solve st r tol dst` is
`LinearAlgebra.LU.solve` on the stored factorization, between the flat vector
`HasFlatRepr.toVector r` and the result written back into `dst`, status `converged`; `tol` is
ignored (the solve is direct); without a factorization it returns `dst` unchanged with `breakdown`.
The factorization is reused by every stage and Newton iteration until the next `jacobian` or
`factor`. -/
def StageSolver.dense [HasFlatRepr X Rs n] (jac : R → X → R^[n, n]) (mass : X → X → X := fun v _ => v) :
    StageSolver R X (R^[n, n] × Option (SciLeanReborn.LinearAlgebra.LU R (Fin n))) :=
  sorry

end Dense

section Krylov

-- As for `StageSolver.dense`, the instance binders stay inline.
variable {X : Type}

/-- The **Krylov** (matrix-free) stage solver, in place, on any `X` with the binders of GMRES
(`[Inner R X]`: the Krylov scalar is the real `R`). `jvp t x v dst` writes `J(t, x) v` into `dst`,
`mass v dst` writes `M v` (default: the identity; it is also the oracle's `applyMass`), and the
right preconditioner `prec t x hγ r z` writes `P r ≈ W⁻¹ r` into `z` (default: none). State: the
frozen point `(t, x)` (a copy of `x`, by `CopyInto.copyInto`) and the last `hγ`; `jacobian st t x`
records the point, `factor st hγ` records `hγ` and returns `converged` (nothing is factored; a
preconditioner that factors would do so here). `solve st r tol dst` is
`LinearAlgebra.gmresInPlace` with right preconditioning for `W δ = r`, `W v = M v - hγ J(t, x) v`
(one scratch vector), zero initial guess, `restart`, the iteration limit `maxIter` (explicit: the
dimension of `X` is not known here, so there is no default; at `R^[I]` `10 * nI` is customary) and
the **tolerance mapping** `rtol := tol`, `atol := 0`: GMRES stops at `‖r - W δ‖ ≤ tol ‖r‖` in the
Hilbert norm `√⟪v, v⟫` of `Inner R X`, which is the contract of `StageSolver.solve` when it agrees
with `rnorm`: the method assumes `rnorm v = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at `ℝ`; at
`Float` the analogue), which holds at `R^[I]`, products and `Complex64^[I]` over `Float`. No `RNorm`
binder is needed here, but with a different `RNorm` on `X` the solver's `tol` is measured in another
norm than the solver's own error tests. The forcing is therefore the solver's
`tol ≤ cfg.linearRtol`; an Eisenstat–Walker choice per Newton iteration would be a smaller `tol`
passed by the solver. GMRES's status (`converged`, `maxIter`, `breakdown`) is returned as is. -/
def StageSolver.krylov [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [CopyInto X] (jvp : R → X → X → X → X) (maxIter : ℕ)
    (mass : X → X → X := fun v _ => v) (prec : R → X → R → X → X → X := fun _ _ _ r _ => r)
    (restart : ℕ := 20) : StageSolver R X (R × X × R) :=
  sorry

end Krylov

end SciLeanReborn.ODE
