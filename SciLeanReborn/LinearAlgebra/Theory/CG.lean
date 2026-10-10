module

public import SciLeanReborn.LinearAlgebra.Theory.Krylov

/-!
# Theory: preconditioned conjugate gradients as a recurrence

Mathlib only: no NumLean, no `Impl`. The functions of `Impl/CG.lean` (`CG.threshold`, `CG.loop`,
`cgInPlace`) mirrored on an abstract real inner product space `E` with an operator and a
preconditioner `A M : E → E`, formula by formula: `inner ℝ` where the Impl has `Tensor.dot`, `‖·‖`
for `rnorm`, `max` for `rmax`, and the decisions of `≤` for `rle`. The buffers (`z`, `q`) do not
exist here: an in-place operator that ignores its buffer is a function `E → E`, which is the case
of the base `cg`.

* `CGOutcome` is the status of the run, as `Status` of the base file (which lives over NumLean):
  `converged`, `breakdown`, `maxIter`.
* `cgLoopT A M thr fuel its x r p ρ` is the loop over the iterations, with `fuel` iterations left:
  `q = A p`, `δ = ⟪p, q⟫`, breakdown if `δ ≤ 0` (the iteration is counted, `x` is unchanged),
  `α = ρ / δ`, `x ← x + α p`, `r ← r - α q`, the iteration is counted, the stopping test
  `‖r‖ ≤ thr` (`converged`), the budget (`maxIter`, before any application of `M`), `z = M r`,
  `ρ' = ⟪r, z⟫`, breakdown if `ρ' ≤ 0`, `p ← z + (ρ' / ρ) p`. Returns `x`, the outcome and the
  number of iterations.
* `cgT A M b x₀ rtol atol maxIt` is `r₀ = b - A x₀`, the stopping test for `x₀`, `z₀ = M r₀`,
  `ρ₀ = ⟪r₀, z₀⟫`, breakdown if `ρ₀ ≤ 0`, `p₀ = z₀` and the loop with `maxIt` iterations.

The stopping test always comes before a breakdown test, for `x₀` and after each update.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The outcome of a CG run: the stopping test passed (`converged`), a denominator `δ`, `ρ₀` or
`ρ'` was not positive (`breakdown`), or the iteration budget ran out (`maxIter`). It is `Status` of
the base file, which Theory cannot use.
Proof: not applicable (definition). -/
inductive CGOutcome where
  /-- The stopping test passed. -/
  | converged
  /-- One of `δ`, `ρ₀`, `ρ'` was `≤ 0`. -/
  | breakdown
  /-- The budget of iterations was used up without passing the stopping test. -/
  | maxIter
  deriving DecidableEq

/-- The mirror of `Impl.LinearAlgebra.CG.threshold`: `max (rtol * ‖b‖) atol`.
Proof: not applicable (definition). -/
noncomputable def cgThresholdT (b : E) (rtol atol : ℝ) : ℝ := max (rtol * ‖b‖) atol

/-- The mirror of `Impl.LinearAlgebra.CG.loop`, with `fuel` iterations left, the iteration count
`its`, the iterate `x`, the residual `r`, the direction `p` and `ρ = ⟪r, z⟫`. Returns `x`, the
outcome and the number of iterations, the one that broke down included; with no fuel left the
outcome is `maxIter`.
Proof: not applicable (definition). -/
noncomputable def cgLoopT (A M : E → E) (thr : ℝ) :
    (fuel its : ℕ) → E → E → E → ℝ → E × CGOutcome × ℕ
  | 0, its, x, _, _, _ => (x, .maxIter, its)
  | fuel + 1, its, x, r, p, rho =>
    let q : E := A p
    let delta : ℝ := inner ℝ p q
    if delta ≤ 0 then (x, .breakdown, its + 1)
    else
      let alpha : ℝ := rho / delta
      let x : E := x + alpha • p
      let r : E := r - alpha • q
      let its := its + 1
      if ‖r‖ ≤ thr then (x, .converged, its)
      else if fuel = 0 then (x, .maxIter, its)
      else
        let z : E := M r
        let rho' : ℝ := inner ℝ r z
        if rho' ≤ 0 then (x, .breakdown, its)
        else cgLoopT A M thr fuel its x r (z + (rho' / rho) • p) rho'

/-- The mirror of `Impl.LinearAlgebra.cgInPlace` for operators that ignore their buffers:
`r₀ = b - A x₀`; `converged` with `0` iterations if `‖r₀‖ ≤ thr`; otherwise `z₀ = M r₀`,
`ρ₀ = ⟪r₀, z₀⟫` (`breakdown` with `0` iterations if `ρ₀ ≤ 0`), `p₀ = z₀` and `cgLoopT` with `maxIt`
iterations. Returns `x`, the outcome and the number of iterations.
Proof: not applicable (definition). -/
noncomputable def cgT (A M : E → E) (b x₀ : E) (rtol atol : ℝ) (maxIt : ℕ) :
    E × CGOutcome × ℕ :=
  let thr : ℝ := cgThresholdT b rtol atol
  let r : E := b - A x₀
  if ‖r‖ ≤ thr then (x₀, .converged, 0)
  else
    let z : E := M r
    let rho : ℝ := inner ℝ r z
    if rho ≤ 0 then (x₀, .breakdown, 0)
    else cgLoopT A M thr maxIt 0 x₀ r z rho

end SciLeanReborn.Theory.LinearAlgebra.Krylov
