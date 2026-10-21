module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.CG
public import SciLeanReborn.LinearAlgebra.Internal.Impl.GMRES

/-!
# Linear algebra: Iterative

* `cgInPlace`, `cg`: preconditioned conjugate gradients on a general state type `X`, with the scalar
  `K` of its inner product named at the call and a `KrylovConfig`.
* `gmresInPlace`, `gmres`: restarted GMRES with right preconditioning, on a general state type `X`
  with the scalar `K` named at the call and a `KrylovConfig`.
* Both are matrix-free; the in-place variants write into solver-owned buffers and the pure variants are defined from them.

The statements about these functions are in `SciLeanReborn.LinearAlgebra.IterativeSpec`; the bodies delegate to
`LinearAlgebra/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Krylov solvers: conjugate gradients and GMRES

Matrix-free, in the API style of `ODE.solveFinalInPlace`: the operator and the preconditioner are
given in place, `A x y` returns `A x` written into the scratch buffer `y` and `M r z` returns
`M r` written into `z`; the solver owns these buffers, allocates all its buffers once, and
consumes `x0`, whose buffer becomes the iterate. The pure `cg` and `gmres` are defined from the
in-place ones, so their equality is definitional (`cgInPlace_eq`, `gmresInPlace_eq`).

**Stopping test** (both, as SciPy): `‖r‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol`, for the residual
`r = b - A x` that the recurrence tracks (equal to the true residual at `ℝ`), checked for `x0`
before the first step and after every step. Both take a `KrylovConfig` whose `maxIter` has no
default (`KrylovConfig.ofDim n` is `10 * n`). The result
(`Result`) has the recomputed `residualNorm = ‖b - A x‖`, the status, the number of steps in
`iterations`, and in `matvecs` the applications of `A`, the initial and final residuals
included; applications of `M` are not counted. Restarts, preconditioners and further solvers
(MINRES, BiCGSTAB) are review questions; the recommendation is CG and restarted GMRES only. -/

/-- Preconditioned conjugate gradients (Saad, Alg. 9.1) for a Hermitian positive definite `A`
(`⟪A u, v⟫ = ⟪u, A v⟫`, `re ⟪u, A u⟫ > 0` for `u ≠ 0`; symmetric positive definite for `K = R`),
in place, with a Hermitian positive definite preconditioner `M ≈ A⁻¹` (default: none). The inner
product `⟪·, ·⟫` is that of `Inner K X`, conjugate-linear in the first argument, and
`‖v‖ = √(re ⟪v, v⟫)`. With `r₀ = b - A x₀`, `z₀ = M r₀`, `p₀ = z₀`, `ρ₀ = ⟪r₀, z₀⟫`, one
**iteration** is `q = A p`, `δ = ⟪p, q⟫`, `α = ρ / δ`, `x ← x + α p`, `r ← r - α q` (`axpy`),
then the stopping test, then `z = M r`, `ρ' = ⟪r, z⟫`, `p ← z + (ρ' / ρ) p`. For Hermitian `A`
and `M`, `δ` and `ρ` are real. **Breakdown** (status `breakdown`, returning the current `x`) when
`re ρ₀ ≤ 0`, `re δ ≤ 0` or `re ρ' ≤ 0`; it does not happen for Hermitian positive definite `A`
and `M` before `r = 0`. **Stopping test** `‖r‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol` for the
recurrence's residual, checked for `x0` and after every step. Status `converged` when it passes,
`maxIter` after `cfg.maxIter` iterations. The result has the recomputed
`residualNorm = ‖b - A x‖` and `matvecs = iterations + 2`; applications of `M` are not counted.
`A x y` returns `A x` written into the scratch buffer `y`, `M r z` returns `M r` written into `z`;
the solver owns the buffers `x` (from `x0`), `r`, `z`, `p`, `q`; memory `O(n)`. Cost per
iteration: one `A`, one `M` and `O(n)`. The scalar `K` of the inner product is not determined by
`X`: name it at the call, `cg (K := Float) …`. -/
-- GAP(N18): the breakdown tests should be relative to `machinePrec`:
-- `re δ ≤ machinePrec · ‖p‖ ‖q‖` and `re ρ ≤ machinePrec · ‖r‖ ‖z‖` (for `ρ₀` and `ρ'`).
def cgInPlace {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X]
    [Inner K X] (A : X → X → X) (b x0 : X) (cfg : KrylovConfig R)
    (M : X → X → X := fun r _ => r) : Result R X :=
  Impl.LinearAlgebra.cgInPlace (K := K) A b x0 cfg M

/-- Conjugate gradients for a pure operator and preconditioner, defined from `cgInPlace` (which
then ignores its buffers). -/
def cg {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]
    (A : X → X) (b x0 : X) (cfg : KrylovConfig R) (M : X → X := fun r => r) : Result R X :=
  cgInPlace (K := K) (fun x _ => A x) b x0 cfg (fun r _ => M r)

/-- Restarted GMRES(`restart`) (Saad, Alg. 6.9 and 9.5) with **right preconditioning**, in place:
it solves `A M u = b` and returns `x = x₀ + M V y`, so the stopping test is on the true residual
`b - A x` (left preconditioning would test `M (b - A x)`). The inner product `⟪·, ·⟫` is that of
`Inner K X`, conjugate-linear in the first argument, and `‖v‖ = √(re ⟪v, v⟫)`. A **cycle** starts
from `r₀ = b - A x`, `β = ‖r₀‖`, `v₀ = r₀ / β`; its step `j` (one **iteration**) is an Arnoldi
step on `A M` with modified Gram–Schmidt (as `arnoldi`): `w = A (M vⱼ)`, `hᵢⱼ = ⟪vᵢ, w⟫`,
`w ← w - hᵢⱼ vᵢ`, `hⱼ₊₁ⱼ = ‖w‖` (real). The earlier **complex Givens rotations**
`G = [c, s; -conj s, c]` (`c` real, `c² + |s|² = 1`; the real rotations `givens` for `K = R`) are
applied to column `j` of `H̄`, a new one zeroes `hⱼ₊₁ⱼ` and updates `g = β e₀`, so that `|gⱼ₊₁|`
is the residual norm of the least squares solution over the cycle's Krylov space. Then the
stopping test `|gⱼ₊₁| ≤ max (cfg.rtol * ‖b‖) cfg.atol`. A cycle ends when the test passes, after
`restart` steps (`0`: no restart), at `cfg.maxIter` iterations in total, or when `hⱼ₊₁ⱼ = 0`;
then `y` solves the triangular system by back substitution and `x ← x + M (V y)`. A step with
`hⱼ₊₁ⱼ = 0` is a **lucky breakdown**: if the rotated diagonal `rⱼⱼ ≠ 0` the residual is zero and
the status is `converged`; if `rⱼⱼ = 0` (`A M` singular on the Krylov space) the status is
`breakdown` and `x` is the minimizer over the previous steps (which minimizes over this Krylov
space too). A cycle with `β = 0` (possible only with a negative stopping threshold) takes no step
and reports `converged`, since `x` is exact. Otherwise `converged` when the test passes and
`maxIter` after `cfg.maxIter` iterations (counted over all cycles). `iterations` counts the
Arnoldi steps, the breakdown step included; `matvecs = iterations + cycles + 1`, where every
started cycle computes one residual; applications of `M` are not counted. Buffers, allocated
once: the basis of `restart + 1` vectors, `H̄` of size `(restart + 1) × restart` in `K`, the
rotations, `g`, `w`, `z = M vⱼ` and `x` (from `x0`); memory `O(restart · n)`. The scalar `K` of the
inner product is not determined by `X`: name it at the call, `gmres (K := Float) …`. -/
-- GAP(N18): the breakdown tests should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A (M vⱼ)‖` and
-- `|rⱼⱼ| ≤ machinePrec · ‖H̄‖`; the start test `β = 0` should be `β ≤ machinePrec · ‖b‖`.
def gmresInPlace {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X]
    [Inner K X] (A : X → X → X) (b x0 : X) (cfg : KrylovConfig R)
    (M : X → X → X := fun r _ => r) (restart : ℕ := 20) : Result R X :=
  Impl.LinearAlgebra.gmresInPlace (K := K) A b x0 cfg M restart

/-- Restarted GMRES for a pure operator and preconditioner, defined from `gmresInPlace` (which
then ignores its buffers). -/
def gmres {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]
    (A : X → X) (b x0 : X) (cfg : KrylovConfig R) (M : X → X := fun r => r)
    (restart : ℕ := 20) : Result R X :=
  gmresInPlace (K := K) (fun x _ => A x) b x0 cfg (fun r _ => M r) restart

end SciLeanReborn.LinearAlgebra
