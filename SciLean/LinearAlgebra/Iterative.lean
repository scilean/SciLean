/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.CG
public import SciLean.LinearAlgebra.Internal.Impl.GMRES

/-!
# Linear algebra: iterative solvers

Solves $A x = b$ using only applications of the operator $A$, on any vector space `X`: `R^[I]`,
products, nested tensors, `Complex64^[I]`.

* `cg`: conjugate gradients, for a symmetric (Hermitian) positive definite operator.
* `gmres`: restarted GMRES, for a general operator.
* `cgInPlace`, `gmresInPlace`: the same, reusing buffers to avoid allocations.

Each takes a `SciLean.LinearAlgebra.KrylovConfig` and returns a `SciLean.LinearAlgebra.Result`. The
scalar `K` of the inner product is not determined by `X`, so name it at the call: `K := Float` for
real vectors and `K := Complex64` for complex ones. The norm of the stopping tests is `‖x‖₂`; for a
state type of your own it must be the norm of the inner product, $‖x‖_2 = √⟪x, x⟫$.
`SciLean.LinearAlgebra.IterativeSpec` states what these functions guarantee. -/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Krylov solvers: conjugate gradients and GMRES -/

section Krylov

-- `[SMul K X]` stays inline: `cg` and `cgInPlace` do not use it in their bodies (the Impl needs
-- only `Axpy`), and a `def` includes a section instance variable only if its body uses it.
variable {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [Axpy K X] [Inner K X] [RNorm X R]

/-- Conjugate gradients with an in-place operator: `cg`, but reusing buffers to avoid allocations.
The parameters, the result and the traps are those of `cg`, except:

* `A`: `A x y` returns $A x$, written into the buffer `y`.
* `M`: `M r z` returns $M r$, written into the buffer `z`.

The solver owns the buffers and allocates each one once; memory is $O(n)$. A buffer holds old
values, so overwrite all of it and never read it. `x0` is consumed as the buffer of the iterate.

```lean
def applyInto (x y : Float^[2]) : Float^[2] :=
  let y := y.set 0 (2 * x[0] + x[1])
  y.set 1 (x[0] + 3 * x[1])

LinearAlgebra.cgInPlace (K := Float) applyInto ⊞[3.0, 5.0] 0
  { rtol := 1e-10, maxIter := 10 }
```
-/
def cgInPlace [SMul K X] (A : X → X → X) (b x0 : X) (cfg : KrylovConfig R)
    (M : X → X → X := fun r _ => r) : Result R X :=
  Impl.LinearAlgebra.cgInPlace (K := K) A b x0 cfg M

/-- Solves $A x = b$ with preconditioned conjugate gradients (Saad, Algorithm 9.1), for a symmetric
positive definite $A$, or Hermitian positive definite in the complex case. Each iteration costs one
application of `A`, one of `M`, and $O(n)$.

* `A`: the operator.
* `b`: the right-hand side.
* `x0`: the starting point, often `0`.
* `cfg` (`SciLean.LinearAlgebra.KrylovConfig`): the tolerances and the iteration limit.
* `M`: a preconditioner, approximating $A^{-1}$ and also positive definite. The default is none.

Returns a `SciLean.LinearAlgebra.Result` whose `status` (`SciLean.LinearAlgebra.Status`) is:
* `.converged`: $‖r‖ ≤ max(rtol ‖b‖, atol)$ for the residual $r$, tested for `x0` and after every
  step.
* `.maxIter`: `cfg.maxIter` iterations passed without meeting the test. `x` is the last iterate.
* `.breakdown`: `A` or `M` is not positive definite along the current direction, up to rounding. `x`
  is the last iterate.

`matvecs` is `iterations + 2`, counting the initial and the final residual. If $⟪p, A p⟫$ fails the
test, that iteration is counted although `x` did not change.

Traps:
* Symmetry is not checked. On a nonsymmetric `A` the iterates can diverge, ending with `.maxIter`,
  even when $⟪p, A p⟫ > 0$ throughout; use `gmres` there. Positive definiteness is checked only
  along the directions the method visits.
* The test uses the residual that the recurrence updates, so at `Float` the recomputed
  `residualNorm` can differ from it.
* The default `cfg.rtol` is only `1e-5`.

```lean
LinearAlgebra.cg (K := Float)
  (fun v : Float^[2] => ⊞[2 * v[0] + v[1], v[0] + 3 * v[1]])
  ⊞[3.0, 5.0] 0 { rtol := 1e-10, maxIter := 10 }
-- status .converged, x close to (0.8, 1.4), 2 iterations

-- With a diagonal preconditioner.
LinearAlgebra.cg (K := Float)
  (fun v : Float^[2] => ⊞[2 * v[0] + v[1], v[0] + 3 * v[1]])
  ⊞[3.0, 5.0] 0 { rtol := 1e-10, maxIter := 10 }
  (fun r => ⊞[r[0] / 2, r[1] / 3])
```
-/
def cg [SMul K X] (A : X → X) (b x0 : X) (cfg : KrylovConfig R) (M : X → X := fun r => r) :
    Result R X :=
  cgInPlace (K := K) (fun x _ => A x) b x0 cfg (fun r _ => M r)

/-- Restarted GMRES with an in-place operator: `gmres`, but reusing buffers to avoid allocations.
The parameters, the result and the traps are those of `gmres`, except:

* `A`: `A x y` returns $A x$, written into the buffer `y`.
* `M`: `M r z` returns $M r$, written into the buffer `z`.

The solver owns the two operator buffers and allocates them once; each step still allocates a new
basis vector. A buffer holds old values, so overwrite all of it and never read it. `x0` is consumed
as the buffer of the iterate. -/
def gmresInPlace [SMul K X] (A : X → X → X) (b x0 : X) (cfg : KrylovConfig R)
    (M : X → X → X := fun r _ => r) (restart : ℕ := 20) : Result R X :=
  Impl.LinearAlgebra.gmresInPlace (K := K) A b x0 cfg M restart

/-- Solves $A x = b$ with restarted GMRES (Saad, Algorithms 6.9 and 9.5), for a general $A$. Each
iteration minimizes the residual over a growing Krylov space. It costs one application of `A`, one
of `M`, and $O(j n)$ at step $j$ of a cycle.

* `A`: the operator.
* `b`: the right-hand side.
* `x0`: the starting point, often `0`.
* `cfg` (`SciLean.LinearAlgebra.KrylovConfig`): the tolerances, and the iteration limit over all
  cycles.
* `M`: a right preconditioner, approximating $A^{-1}$. The result is still $x$ of the original
  system,
  and the test is still on the true residual. The default is none.
* `restart`: the number of steps of a cycle, after which the method restarts from the current `x`.
  `0` means no restart. The default is `20`.

Memory is $O(m n + m^2)$ for a cycle length $m$: basis vectors as the steps reach them, and $(m + 1)
m$ scalars allocated up front. With `restart := 0` then $m$ is `cfg.maxIter`, so a large limit
allocates $O(m^2)$ memory even if few steps are used.

Returns a `SciLean.LinearAlgebra.Result` whose `status` (`SciLean.LinearAlgebra.Status`) is:
* `.converged`: the residual passed $‖r‖ ≤ max(rtol ‖b‖, atol)$, or a step reached the exact
  solution, or a cycle starts with $‖r‖$ at most machine precision times $‖b‖$.
* `.maxIter`: `cfg.maxIter` iterations passed without meeting the test. `x` is the last iterate.
* `.breakdown`: $A M$ is singular on the Krylov space. `x` is the best solution over the earlier
  steps.

`iterations` counts the steps over all cycles, the breakdown step included. `matvecs` is
`iterations + cycles + 1`, since each started cycle computes a residual.

Traps:
* A small `restart` can stagnate without any error: a rotation of the plane with `restart := 1`
  never improves, and ends with `.maxIter`.
* Within a cycle the test uses the estimate of the recurrence, so at `Float` the recomputed
  `residualNorm` can differ from it. For a nearly singular `A`, `.converged` can come with a large
  `residualNorm`, so check it.
* An ill-conditioned `A` can end with `.breakdown` at `Float`, being numerically singular.
* The default `cfg.rtol` is only `1e-5`.

```lean
LinearAlgebra.gmres (K := Float)
  (fun v : Float^[2] => ⊞[v[0] + 2 * v[1], 3 * v[1]])
  ⊞[3.0, 3.0] 0 { rtol := 1e-10, maxIter := 10 }
-- status .converged, x close to (1, 1)
```
-/
def gmres [SMul K X] (A : X → X) (b x0 : X) (cfg : KrylovConfig R) (M : X → X := fun r => r)
    (restart : ℕ := 20) : Result R X :=
  gmresInPlace (K := K) (fun x _ => A x) b x0 cfg (fun r _ => M r) restart

end Krylov

end SciLean.LinearAlgebra
