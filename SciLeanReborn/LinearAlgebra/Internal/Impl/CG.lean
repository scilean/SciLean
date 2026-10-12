module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Preconditioned conjugate gradients

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 9.1). The operator
`A` and the preconditioner `M` are in place and matrix-free: `A x y` returns `A x` written into the
scratch buffer `y`, `M r z` returns `M r` written into `z`, and the solver owns the buffers
`x` (from `x0`), `r`, `z`, `p` and `q`, each allocated once and passed to the operators as the
buffer to write to. The state of the recurrence is `x, r, z, p, q, ρ` and the number of iterations.

Every event of an iteration is its own function (or one clearly marked line of `CG.loop`), so that
a `Theory` copy follows it formula by formula:

* `CG.maxIters` is the iteration limit, `10 * n` for `cfg.maxIter = 0`.
* `CG.threshold` is `thr = max (cfg.rtol * ‖b‖) cfg.atol` and `CG.converged` the stopping test
  `‖r‖ ≤ thr`.
* `CG.loop` is the loop over the iterations, with fuel (structural recursion on the iterations
  left): `q = A p`, `δ = pᵀ q`, the breakdown test `δ ≤ 0` (the iteration is counted, `x` is
  unchanged), `α = ρ / δ`, `x ← x + α p`, `r ← r - α q`, the iteration is counted, the stopping
  test, the budget test, `z = M r`, `ρ' = rᵀ z`, the breakdown test `ρ' ≤ 0`,
  `p ← z + (ρ' / ρ) p`.
* `cgInPlace` is `r₀ = b - A x₀`, the stopping test for `x₀`, `z₀ = M r₀`, `ρ₀ = r₀ᵀ z₀`, the
  breakdown test `ρ₀ ≤ 0`, `p₀ = z₀`, the loop, and the recomputed residual `‖b - A x‖` with one
  more application of `A` into the `q` buffer, so that `matvecs = iterations + 2`.

The stopping test always comes before a breakdown test, for `x₀` and after each update: at `ℝ`, a
zero residual with a nonnegative threshold is always `converged`, never a breakdown. The budget
test comes before any application of `M`.

Comparisons go only through `rle`/`rlt` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no Krylov kernels, so these are Lean loops.

-- GAP(N7): the vector updates `x + α • p`, `r - α • q` and `z + β • p` allocate the scaled
-- temporary (`Tensor.axpy` is missing), one per update and iteration.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace CG

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The iteration limit of `cgInPlace`: `cfg.maxIter`, or `10 * n` for `cfg.maxIter = 0`. -/
def maxIters (n maxIter : ℕ) : ℕ := if maxIter = 0 then 10 * n else maxIter

/-- The threshold of the stopping test, `max (rtol * ‖b‖) atol`. -/
def threshold (cfg : SciLeanReborn.LinearAlgebra.Config R) (b : R^[I]) : R :=
  rmax (cfg.rtol * RNorm.rnorm b) cfg.atol

/-- The stopping test `‖r‖ ≤ thr`. -/
def converged (thr : R) (r : R^[I]) : Bool := rle (RNorm.rnorm r) thr

/-- The loop over the iterations, with `fuel` iterations left (called with `fuel =
CG.maxIters n cfg.maxIter`, the iteration count `its = 0`, and the state after `ρ₀` and `p₀ = z₀`).
Returns the iterate, the buffer `q` (so that the final residual is computed into it), the status
and the number of iterations, the one that broke down included. With no fuel left the status is
`maxIter`. -/
def loop (A M : R^[I] → R^[I] → R^[I]) (thr : R) :
    (fuel its : ℕ) → (x r z p q : R^[I]) → (rho : R) →
      R^[I] × R^[I] × SciLeanReborn.LinearAlgebra.Status × ℕ
  | 0, its, x, _, _, _, q, _ => (x, q, .maxIter, its)
  | fuel + 1, its, x, r, z, p, q, rho =>
    let q : R^[I] := A p q
    let delta : R := Tensor.dot p q
    -- GAP(N18): the breakdown test `δ ≤ 0` should be `δ ≤ machinePrec · ‖p‖ ‖q‖`.
    if rle delta 0 then (x, q, .breakdown, its + 1)
    else
      let alpha : R := rho / delta
      -- GAP(N7): `α • p` and `α • q` are temporaries.
      let x : R^[I] := x + alpha • p
      let r : R^[I] := r - alpha • q
      let its := its + 1
      if converged thr r then (x, q, .converged, its)
      else if fuel = 0 then (x, q, .maxIter, its)
      else
        let z : R^[I] := M r z
        let rho' : R := Tensor.dot r z
        -- GAP(N18): the breakdown test `ρ' ≤ 0` should be `ρ' ≤ machinePrec · ‖r‖ ‖z‖`.
        if rle rho' 0 then (x, q, .breakdown, its)
        else
          -- GAP(N7): `(ρ' / ρ) • p` is a temporary.
          let p : R^[I] := z + (rho' / rho) • p
          loop A M thr fuel its x r z p q rho'

end CG

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Preconditioned conjugate gradients, in place (see the module docstring and the base
`SciLeanReborn.LinearAlgebra.cgInPlace`, whose docstring is the contract): `q = A x₀` and
`r₀ = b - q`; if `‖r₀‖ ≤ thr` the status is `converged` with `0` iterations; otherwise `z₀ = M r₀`,
`ρ₀ = r₀ᵀ z₀` (`breakdown` with `0` iterations if `ρ₀ ≤ 0`), `p₀ = z₀` and `CG.loop` with
`CG.maxIters nI cfg.maxIter` iterations. The result has `residualNorm = ‖b - A x‖`, one more
application of `A`, into the `q` buffer, and `matvecs = iterations + 2`. -/
def cgInPlace (A : R^[I] → R^[I] → R^[I]) (b x0 : R^[I])
    (cfg : SciLeanReborn.LinearAlgebra.Config R := {})
    (M : R^[I] → R^[I] → R^[I] := fun r _ => r) :
    SciLeanReborn.LinearAlgebra.Result R (R^[I]) :=
  let thr : R := CG.threshold cfg b
  let q : R^[I] := A x0 0
  let r : R^[I] := b - q
  let (x, q, status, its) :=
    if CG.converged thr r then (x0, q, .converged, 0)
    else
      let z : R^[I] := M r 0
      let rho : R := Tensor.dot r z
      -- GAP(N18): the breakdown test `ρ₀ ≤ 0` should be `ρ₀ ≤ machinePrec · ‖r‖ ‖z‖`.
      if rle rho 0 then (x0, q, .breakdown, 0)
      else CG.loop A M thr (CG.maxIters nI cfg.maxIter) 0 x0 r z z q rho
  let q : R^[I] := A x q
  { x := x, residualNorm := RNorm.rnorm (b - q), status := status, iterations := its,
    matvecs := its + 2 }

end SciLeanReborn.Impl.LinearAlgebra
