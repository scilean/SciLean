module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.CG
public import SciLeanReborn.LinearAlgebra.Internal.Impl.GMRES

/-!
# Linear algebra: Iterative

* `cgInPlace`, `cg`: preconditioned conjugate gradients.
* `gmresInPlace`, `gmres`: restarted GMRES with right preconditioning.
* Both are matrix-free; the in-place variants write into solver-owned buffers and the pure variants are defined from them.

The statements about these functions are in `SciLeanReborn.LinearAlgebra.IterativeSpec`; the bodies delegate to
`LinearAlgebra/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## Krylov solvers: conjugate gradients and GMRES

Matrix-free, in the API style of `ODE.solveFinalInPlace`: the operator and the preconditioner are
given in place, `A x y` returns `A x` written into the scratch buffer `y` and `M r z` returns
`M r` written into `z`; the solver owns these buffers, allocates all its buffers once, and
consumes `x0`, whose buffer becomes the iterate. The pure `cg` and `gmres` are defined from the
in-place ones, so their equality is definitional (`cgInPlace_eq`, `gmresInPlace_eq`).

**Stopping test** (both, as SciPy): `‖r‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol`, for the residual
`r = b - A x` that the recurrence tracks (equal to the true residual at `ℝ`), checked for `x0`
before the first step and after every step. `cfg.maxIter = 0` selects `10 * n`. The result
(`Result`) has the recomputed `residualNorm = ‖b - A x‖`, the status, the number of steps in
`iterations`, and in `matvecs` the applications of `A`, the initial and final residuals
included; applications of `M` are not counted. Restarts, preconditioners and further solvers
(MINRES, BiCGSTAB) are review questions; the recommendation is CG and restarted GMRES only. -/

/-- Preconditioned conjugate gradients (Saad, Alg. 9.1) for a symmetric positive definite `A`,
in place, with a symmetric positive definite preconditioner `M ≈ A⁻¹` (default: none). With
`r₀ = b - A x₀`, `z₀ = M r₀`, `p₀ = z₀`, `ρ₀ = r₀ᵀ z₀`, one **iteration** is
`q = A p`, `δ = pᵀ q`, `α = ρ / δ`, `x ← x + α p`, `r ← r - α q`, then the stopping test, then
`z = M r`, `ρ' = rᵀ z`, `p ← z + (ρ' / ρ) p`. **Breakdown** (status `breakdown`, returning the
current `x`) when `ρ₀ ≤ 0`, `δ ≤ 0` or `ρ' ≤ 0`, i.e. `A` or `M` is not positive definite on the
current direction, or `r = 0` without passing a negative stopping threshold; it does not happen
for symmetric positive definite `A` and `M` before `r = 0`. Status
`converged` when the stopping test passes, `maxIter` after `cfg.maxIter` iterations.
`matvecs = iterations + 2`. Buffers: `x` (from `x0`), `r`, `z`, `p`, `q`; memory `O(n)`.
Cost per iteration: one `A`, one `M` and `O(n)`. -/
-- GAP(N18): the breakdown tests should be `δ ≤ machinePrec · ‖p‖ ‖q‖` and
-- `ρ ≤ machinePrec · ‖r‖ ‖z‖` (for `ρ₀` and `ρ'`).
def cgInPlace (A : R^[I] → R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] → R^[I] := fun r _ => r) : Result R (R^[I]) :=
  Impl.LinearAlgebra.cgInPlace A b x0 cfg M

/-- Conjugate gradients for a pure operator and preconditioner, defined from `cgInPlace` (which
then ignores its buffers). -/
def cg (A : R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] := fun r => r) : Result R (R^[I]) :=
  cgInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r)

/-- Restarted GMRES(`restart`) (Saad, Alg. 6.9 and 9.5) with **right preconditioning**, in place:
it solves `A M u = b` and returns `x = x₀ + M V y`, so the stopping test is on the true
residual `b - A x` (the recommendation for the review; left preconditioning would test
`M (b - A x)`). A **cycle** starts from `r₀ = b - A x`, `β = ‖r₀‖`, `v₀ = r₀ / β`; its step `j`
(one **iteration**) is an Arnoldi step on `A M` with modified Gram–Schmidt (as `arnoldi`),
`w = A (M vⱼ)`, `hᵢⱼ`, `hⱼ₊₁ⱼ = ‖w‖`; the earlier Givens rotations (`givens`) are applied to
column `j` of `H̄`, a new one zeroes `hⱼ₊₁ⱼ` and updates `g = β e₀`, so that `|gⱼ₊₁|` is the
residual norm of the least squares solution over the cycle's Krylov space. Then the stopping
test with `‖r‖ = |gⱼ₊₁|`. A cycle ends when the test passes, after `restart` steps (`0` means no
restart), at `cfg.maxIter` iterations in total, or when `hⱼ₊₁ⱼ = 0`; then `y` solves the
triangular system by back substitution and `x ← x + M (V y)`. A step with `hⱼ₊₁ⱼ = 0` is a
**lucky breakdown**: if the rotated diagonal `rⱼⱼ ≠ 0` the residual is zero and the status is
`converged`; if `rⱼⱼ = 0` (`A M` singular on the Krylov space) the status is `breakdown` and `x`
is the minimizer over the previous steps (which minimizes over this Krylov space too). A cycle
with `β = 0` (possible only with a negative stopping threshold) takes no step and reports
`converged`, since `x` is exact. Otherwise `converged` when the test passes and `maxIter` after
`cfg.maxIter` iterations (counted over all cycles). `iterations` counts the Arnoldi steps, the
breakdown step included; `matvecs = iterations + cycles + 1`, where every started cycle computes
one residual. Buffers, allocated once: the basis of `restart + 1` vectors, `H̄` of size
`(restart + 1) × restart`, the rotations, `g`, `w`, `z = M vⱼ` and `x` (from `x0`); memory
`O(restart · n)`. -/
-- GAP(N18): the breakdown tests should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A (M vⱼ)‖` and
-- `|rⱼⱼ| ≤ machinePrec · ‖H̄‖`; the start test `β = 0` should be `β ≤ machinePrec · ‖b‖`.
def gmresInPlace (A : R^[I] → R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] → R^[I] := fun r _ => r) (restart : ℕ := 20) : Result R (R^[I]) :=
  Impl.LinearAlgebra.gmresInPlace A b x0 cfg M restart

/-- Restarted GMRES for a pure operator and preconditioner, defined from `gmresInPlace` (which
then ignores its buffers). -/
def gmres (A : R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] := fun r => r) (restart : ℕ := 20) : Result R (R^[I]) :=
  gmresInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r) restart

end SciLeanReborn.LinearAlgebra
