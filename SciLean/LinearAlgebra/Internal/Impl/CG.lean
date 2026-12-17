/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Preconditioned conjugate gradients

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 9.1), on a general
state type `X` with the scalar `K` of its inner product: `{R Rs} [RealModelOps R Rs] {K} [RCOps R K]
{X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]` (`R` is the real scalar of `K`:
`K := R` for real vectors, `K := Complex64` over `R := Float` for complex ones). The operator `A`
and the preconditioner `M` are in place and matrix-free: `A x y` returns `A x` written into the
scratch buffer `y`, `M r z` returns `M r` written into `z`, and the solver owns the buffers `x`
(from `x0`), `r`, `z`, `p` and `q`, each allocated once and passed to the operators as the buffer to
write to. The state of the recurrence is `x, r, z, p, q, ρ` and the number of iterations. The inner
products `ρ = ⟪r, z⟫`, `δ = ⟪p, q⟫` and `α = ρ / δ` are in `K`; the norm is `‖v‖₂` (`RNorm X R`),
which the methods assume is `√(re ⟪v, v⟫)`.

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

Comparisons are `≤` and `<`.

The breakdown tests are `re δ ≤ machinePrec · scale` and `re ρ ≤ machinePrec · scale`, and they cost
no inner product per iteration; at `ℝ`, where `machinePrec = 0`, they are `re δ ≤ 0` and `re ρ ≤ 0`.
The first iteration and `ρ₀` have the full scales `‖p‖ ‖q‖` and `‖r‖ ‖z‖`. After that, `δ / ρ = 1 / α`
and `ρ / ‖r‖²` are Rayleigh quotients of `M A` and `M`, so the scales are their values at the
previous iteration: `(δ_prev / ρ_prev) ρ` and `(ρ_prev / ‖r_prev‖²) ‖r‖²`. They catch a quotient
that falls by `1 / machinePrec` in one iteration, not a slowly falling one.

-- GAP(N9): NumLean has no Krylov kernels, so these are Lean loops.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K]
  {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]

namespace CG

/-- The threshold of the stopping test, `max (rtol * ‖b‖) atol`. -/
def threshold (cfg : SciLean.LinearAlgebra.KrylovConfig R) (b : X) : R :=
  ROps.max (cfg.rtol * ‖b‖₂) cfg.atol

/-- The stopping test `‖r‖ ≤ thr`, on the norm `rn = ‖r‖`. -/
def converged (thr rn : R) : Bool := decide (rn ≤ thr)

/-- The loop over the iterations, with `fuel` iterations left (called with `fuel = cfg.maxIter`,
the iteration count `its = 0`, the state after `ρ₀` and `p₀ = z₀`, `rn = ‖r‖`, and `curv`, the
quotient `re δ / re ρ` of the previous iteration, not read at `its = 0`). Returns the iterate, the
buffer `q` (so that the final residual is computed into it), the status and the number of
iterations, the one that broke down included. With no fuel left the status is `maxIter`. -/
def loop (A M : X → X → X) (thr : R) :
    (fuel its : ℕ) → (x r z p q : X) → (rho : K) → (rn curv : R) →
      X × X × SciLean.LinearAlgebra.Status × ℕ
  | 0, its, x, _, _, _, q, _, _, _ => (x, q, .maxIter, its)
  | fuel + 1, its, x, r, z, p, q, rho, rn, curv =>
    let q : X := A p q
    let delta : K := inner K p q
    let deltaScale : R :=
      if its = 0 then ‖p‖₂ * ‖q‖₂ else curv * RCOps.re rho
    if RCOps.re delta ≤ machineEps * deltaScale then (x, q, .breakdown, its + 1)
    else
      let alpha : K := rho / delta
      let x : X := Axpy.axpy alpha p x
      let r : X := Axpy.axpy (-alpha) q r
      let its := its + 1
      let rn' : R := ‖r‖₂
      if converged thr rn' then (x, q, .converged, its)
      else if fuel = 0 then (x, q, .maxIter, its)
      else
        let z : X := M r z
        let rho' : K := inner K r z
        if RCOps.re rho' ≤ machineEps * (RCOps.re rho / rn ^ 2 * rn' ^ 2) then
            (x, q, .breakdown, its)
        else
          -- `p' = z + (ρ' / ρ) p` is written into `z`; the old `p` is the next `z` buffer.
          let p' : X := Axpy.axpy (rho' / rho) p z
          loop A M thr fuel its x r p p' q rho' rn' (RCOps.re delta / RCOps.re rho)

end CG

/-- Preconditioned conjugate gradients, in place (see the module docstring and the base
`SciLean.LinearAlgebra.cgInPlace`, whose docstring is the contract): `q = A x₀` and
`r₀ = b - q`; if `‖r₀‖ ≤ thr` the status is `converged` with `0` iterations; otherwise `z₀ = M r₀`,
`ρ₀ = ⟪r₀, z₀⟫` (`breakdown` with `0` iterations if `re ρ₀ ≤ 0`), `p₀ = z₀` and `CG.loop` with
`cfg.maxIter` iterations. The result has `residualNorm = ‖b - A x‖`, one more application of `A`,
into the `q` buffer, and `matvecs = iterations + 2`.

With `r₀ = b - A x₀`, `z₀ = M r₀`, `p₀ = z₀`, `ρ₀ = ⟪r₀, z₀⟫`, one **iteration** is `q = A p`,
`δ = ⟪p, q⟫`, `α = ρ / δ`, `x ← x + α p`, `r ← r - α q` (`axpy`), then the stopping test, then
`z = M r`, `ρ' = ⟪r, z⟫`, `p ← z + (ρ' / ρ) p`. For Hermitian `A` and `M`, `δ` and `ρ` are real.
**Breakdown** (status `breakdown`, returning the current `x`) when `re ρ₀ ≤ 0`, `re δ ≤ 0` or
`re ρ' ≤ 0`; it does not happen for Hermitian positive definite `A` and `M` before `r = 0`. The solver
owns the buffers `x` (from `x0`), `r`, `z`, `p`, `q`. The breakdown tests are relative to
`machinePrec`, with `‖p‖ ‖q‖` and `‖r‖ ‖z‖` at the first iteration and `ρ₀`, and the previous Rayleigh
quotients afterwards. -/
def cgInPlace (A : X → X → X) (b x0 : X) (cfg : SciLean.LinearAlgebra.KrylovConfig R)
    (M : X → X → X := fun r _ => r) : SciLean.LinearAlgebra.Result R X :=
  let thr : R := CG.threshold cfg b
  let q : X := A x0 0
  let r : X := b - q
  let (x, q, status, its) :=
    let rn : R := ‖r‖₂
    if CG.converged thr rn then (x0, q, .converged, 0)
    else
      let z : X := M r 0
      let rho : K := inner K r z
      if RCOps.re rho ≤ machineEps * (rn * ‖z‖₂) then (x0, q, .breakdown, 0)
      else CG.loop A M thr cfg.maxIter 0 x0 r z z q rho rn 0
  let q : X := A x q
  { x := x, residualNorm := ‖b - q‖₂, status := status, iterations := its,
    matvecs := its + 2 }

end SciLean.Impl.LinearAlgebra
