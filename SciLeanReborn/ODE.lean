module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Types
public import SciLeanReborn.ODE.ErrorNorm
public import SciLeanReborn.ODE.Basic
public import SciLeanReborn.ODE.Spec
public import SciLeanReborn.ODE.Implicit
public import SciLeanReborn.ODE.ImplicitAdapters
public import SciLeanReborn.ODE.ImplicitMethodsSpec
public import SciLeanReborn.ODE.ImplicitSpec

/-!
# ODE

Initial value problems `x' = f t x`, `x t0 = x0` on `[t0, t1]`, states in a general `X` with
`[AddGroupOps X] [SMul R X] [Axpy R X]` (`R^[I]`, products, `R^[I, J]`, `Complex64^[I]` over
`Float`); the in-place solvers also take `[CopyInto X]`.

* `solve f t0 t1 x0 method cfg`: adaptive explicit Runge–Kutta (`heunEuler`, `dopri5`, `tsit5`,
  a `custom` tableau with `bHat`; the other methods by step doubling), error control by the error
  norm `ErrorNorm` (`errorNorm`, weighted RMS by default).
* `solveFixed f t0 t1 x0 steps method`: equal steps, no error control.
* `Result.eval r t`: dense output by cubic Hermite interpolation of the accepted points.
* `solveUntil f t0 t1 x0 g`: `solve` stopped at the first sign change of `g t x`.
* `solveFinal`, `solveFixedFinal`, `solveUntilFinal`: the same without the `ts`/`xs`/`dxs`
  arrays, returning a `FinalResult` (memory `O(state)`, for large states and many steps).
* `solveFinalInPlace`, `solveFixedFinalInPlace`, `solveUntilFinalInPlace`: the final-state
  solvers for an in-place right-hand side `f t x dx`; the pure ones are defined from them.
* `step`, `stepError`, `errorNorm`: one step, its error estimate and the acceptance test.
* `ErrorNorm` (`ODE/ErrorNorm.lean`): the pluggable error norm of that test, `ErrorNorm.wrms`
  (component-wise WRMS, the default for a state with flat storage) and `ErrorNorm.normwise`
  (`rnorm`-based, never chosen implicitly); `ErrorNorm.Default` (instance search) exists only for a
  state with flat storage and is `wrms`; a state without flat storage passes
  `errNorm := ErrorNorm.normwise`. The adaptive solvers take it as their trailing argument `errNorm`.
* `ODE.Implicit` (skeleton): mass-matrix problems `M x' = f t x` on a general state `X` with the
  implicit methods `ImplicitMethod` (θ-method, SDIRK/ESDIRK, BDF) and a stage-solver oracle
  `StageSolver R X σ`; the method data (`ImplicitMethod.tableau?`, …), one step `stepImplicit` by
  simplified Newton, the adaptive and fixed-step solvers `solveImplicit`, `solveImplicitFixed`,
  their final-state forms `solveImplicitFinal`, `solveImplicitFixedFinal` and the in-place
  `solveImplicitFinalInPlace`, `solveImplicitFixedFinalInPlace` they are defined from (these take
  `[CopyInto X]`); `stepBDF2`, one variable-step BDF2 step. The error test, the Newton norm and the
  initial step use the trailing argument `errNorm : ErrorNorm R X` (default `ErrorNorm.Default`, for a state with flat storage only).
  `M` lives only in the oracle (`StageSolver.applyMass`; the adapters take the mass operator,
  default the identity). The mass operator `M` is assumed invertible (singular `M`, i.e. DAEs, is
  left to a later plan). Skeleton (stiff ODE plan, Phase 1, awaiting the owner's review): the types, the
  method data and the tableaus of `theta`, `backwardEuler`, `crankNicolson` and `sdirk2`, and the
  pure solvers defined from the in-place ones are implemented; every other body is `sorry`, and
  the ESDIRK coefficients are typed in Phase 4. The algorithms are fixed in the docstrings.
* `ODE.ImplicitAdapters` (skeleton): the oracle adapters `StageSolver.dense` (LU of `M - hγ J`, on
  any state with flat storage `[HasFlatRepr X Rs n]`, the Jacobian typed by the flat length) and
  `StageSolver.krylov` (GMRES on `v ↦ M v - hγ J v`, with the iteration limit `maxIter` explicit).
* `ODE.ImplicitMethodsSpec` (skeleton): the statements about the methods of `ODE.Implicit` at
  `ℝ`, on the Mathlib-only Theory of DIRK and θ steps in mass-matrix form: the closed-form
  one-step relations, order conditions and stiff accuracy of the tableaus, stability functions and
  `R(∞)`, and the zero stability of variable-step BDF2.
* `ODE.ImplicitSpec` (skeleton): the statements about the solvers of `ODE.Implicit` at `ℝ`
  (global errors, accepted steps, the `…InPlace_eq` equalities).
  Proofs are `sorry` except the stage residual bound and the `…InPlace_eq` equalities; the
  `Proof: hard` statements are BDF2 zero stability and the DIRK order theorem.

Implemented: `Method.tableau`, `step`, `stepError`, `errorNorm`, the fixed-step solvers
`solveFixed`, `solveFixedFinal` and `solveFixedFinalInPlace`, the adaptive solvers `solve`,
`solveFinal` and `solveFinalInPlace`, the dense output `Result.eval`, and the event solvers `solveUntil` and
`solveUntilFinalInPlace` (`solveUntilFinal` is defined from it). Proved at `ℝ`: the one-step
theorems (`step_eq`, the method formulas `step_euler` … `step_heunEuler`, `step_polynomial`,
`Method.quadrature_conditions`), the fixed-step theorems `solveFixed_eq_iterate`,
`solveFixed_sizes`, `solveFixedFinal_eq`, `solveFixedFinalInPlace_eq` and `solveFixed_error_le`,
and the adaptive ones `solve_sizes`, `solve_success_end`, `solve_accepted`, `solve_ts_strictMono`,
`solve_error_le`, `solveFinal_eq` and `solveFinalInPlace_eq`, the dense output theorems
`solve_eval_node` and `solve_eval_error_le`, and `solveUntilFinal_eq` (`Internal/Spec/Event.lean`).
`solve_tendsto` stays `sorry` (`Proof: hard`), the only `sorry` here. `Result.eval` is in
`Internal/Impl/Dense.lean` and the event check in `Internal/Impl/Event.lean`.
-/
