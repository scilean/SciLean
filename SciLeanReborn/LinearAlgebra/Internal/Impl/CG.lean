module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar
public import SciLeanReborn.LinearAlgebra.Internal.Impl.InnerNorm

/-!
# Preconditioned conjugate gradients

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 9.1), on a general
state type `X` with the scalar `K` of its inner product: `{R Rs} [RealModelOps R Rs] {K} [RCOps R K]
{X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]` (`R` is the real scalar of `K`: `K := R` for
real vectors, `K := Complex64` over `R := Float` for complex ones). The operator
`A` and the preconditioner `M` are in place and matrix-free: `A x y` returns `A x` written into the
scratch buffer `y`, `M r z` returns `M r` written into `z`, and the solver owns the buffers
`x` (from `x0`), `r`, `z`, `p` and `q`, each allocated once and passed to the operators as the
buffer to write to. The state of the recurrence is `x, r, z, p, q, ρ` and the number of iterations.
The inner products `ρ = ⟪r, z⟫`, `δ = ⟪p, q⟫` and `α = ρ / δ` are in `K`; the norm is
`innerNorm K = √(re ⟪v, v⟫)`.

Every event of an iteration is its own function (or one clearly marked line of `CG.loop`), so that
a `Theory` copy follows it formula by formula:

* `CG.threshold` is `thr = max (cfg.rtol * ‖b‖) cfg.atol` and `CG.converged` the stopping test
  `‖r‖ ≤ thr`.
* `CG.loop` is the loop over the iterations, with fuel (structural recursion on the iterations
  left): `q = A p`, `δ = ⟪p, q⟫`, the breakdown test `re δ ≤ 0` (the iteration is counted, `x` is
  unchanged), `α = ρ / δ`, `x ← α p + x`, `r ← (-α) q + r` (`Axpy.axpy`, in place), the iteration
  is counted, the stopping test, the budget test, `z = M r`, `ρ' = ⟪r, z⟫`, the breakdown test
  `re ρ' ≤ 0`, `p ← (ρ' / ρ) p + z` (written into the buffer of `z`; the old buffer of `p` is the
  `z` buffer of the next iteration).
* `cgInPlace` is `r₀ = b - A x₀`, the stopping test for `x₀`, `z₀ = M r₀`, `ρ₀ = ⟪r₀, z₀⟫`, the
  breakdown test `re ρ₀ ≤ 0`, `p₀ = z₀`, the loop with `cfg.maxIter` iterations, and the recomputed
  residual `‖b - A x‖` with one more application of `A` into the `q` buffer, so that
  `matvecs = iterations + 2`.

The stopping test always comes before a breakdown test, for `x₀` and after each update: at `ℝ`, a
zero residual with a nonnegative threshold is always `converged`, never a breakdown. The budget
test comes before any application of `M`.

Comparisons go only through `rle`/`rlt` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no Krylov kernels, so these are Lean loops.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K]
  {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]

namespace CG

/-- The threshold of the stopping test, `max (rtol * ‖b‖) atol`. -/
def threshold (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig R) (b : X) : R :=
  rmax (cfg.rtol * innerNorm K b) cfg.atol

/-- The stopping test `‖r‖ ≤ thr`. -/
def converged (thr : R) (r : X) : Bool := rle (innerNorm K r) thr

/-- The loop over the iterations, with `fuel` iterations left (called with `fuel = cfg.maxIter`,
the iteration count `its = 0`, and the state after `ρ₀` and `p₀ = z₀`). Returns the iterate, the
buffer `q` (so that the final residual is computed into it), the status and the number of
iterations, the one that broke down included. With no fuel left the status is `maxIter`. -/
def loop (A M : X → X → X) (thr : R) :
    (fuel its : ℕ) → (x r z p q : X) → (rho : K) →
      X × X × SciLeanReborn.LinearAlgebra.Status × ℕ
  | 0, its, x, _, _, _, q, _ => (x, q, .maxIter, its)
  | fuel + 1, its, x, r, z, p, q, rho =>
    let q : X := A p q
    let delta : K := inner K p q
    -- GAP(N18): the breakdown test `re δ ≤ 0` should be `re δ ≤ machinePrec · ‖p‖ ‖q‖`.
    if rle (RCOps.re delta) 0 then (x, q, .breakdown, its + 1)
    else
      let alpha : K := rho / delta
      let x : X := Axpy.axpy alpha p x
      let r : X := Axpy.axpy (-alpha) q r
      let its := its + 1
      if converged (K := K) thr r then (x, q, .converged, its)
      else if fuel = 0 then (x, q, .maxIter, its)
      else
        let z : X := M r z
        let rho' : K := inner K r z
        -- GAP(N18): the breakdown test `re ρ' ≤ 0` should be `re ρ' ≤ machinePrec · ‖r‖ ‖z‖`.
        if rle (RCOps.re rho') 0 then (x, q, .breakdown, its)
        else
          -- `p' = z + (ρ' / ρ) p` is written into `z`; the old `p` is the next `z` buffer.
          let p' : X := Axpy.axpy (rho' / rho) p z
          loop A M thr fuel its x r p p' q rho'

end CG

/-- Preconditioned conjugate gradients, in place (see the module docstring and the base
`SciLeanReborn.LinearAlgebra.cgInPlace`, whose docstring is the contract): `q = A x₀` and
`r₀ = b - q`; if `‖r₀‖ ≤ thr` the status is `converged` with `0` iterations; otherwise `z₀ = M r₀`,
`ρ₀ = ⟪r₀, z₀⟫` (`breakdown` with `0` iterations if `re ρ₀ ≤ 0`), `p₀ = z₀` and `CG.loop` with
`cfg.maxIter` iterations. The result has `residualNorm = ‖b - A x‖`, one more application of `A`,
into the `q` buffer, and `matvecs = iterations + 2`. -/
def cgInPlace (A : X → X → X) (b x0 : X) (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig R)
    (M : X → X → X := fun r _ => r) : SciLeanReborn.LinearAlgebra.Result R X :=
  let thr : R := CG.threshold (K := K) cfg b
  let q : X := A x0 0
  let r : X := b - q
  let (x, q, status, its) :=
    if CG.converged (K := K) thr r then (x0, q, .converged, 0)
    else
      let z : X := M r 0
      let rho : K := inner K r z
      -- GAP(N18): the breakdown test `re ρ₀ ≤ 0` should be `re ρ₀ ≤ machinePrec · ‖r‖ ‖z‖`.
      if rle (RCOps.re rho) 0 then (x0, q, .breakdown, 0)
      else CG.loop A M thr cfg.maxIter 0 x0 r z z q rho
  let q : X := A x q
  { x := x, residualNorm := innerNorm K (b - q), status := status, iterations := its,
    matvecs := its + 2 }

end SciLeanReborn.Impl.LinearAlgebra
