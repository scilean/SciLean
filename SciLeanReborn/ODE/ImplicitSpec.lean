module

public import SciLeanReborn.ODE.Implicit
public import SciLeanReborn.ODE.Internal.Theory.Implicit
public import SciLeanReborn.ODE.Internal.Theory.ImplicitStability
public import SciLeanReborn.ODE.Internal.Theory.BDF
public import SciLeanReborn.ODE.Internal.Theory.DAE

/-!
# ODE: specification of the implicit methods

What the solvers of `SciLeanReborn.ODE.Implicit` compute and what they guarantee (the statements
about the methods themselves, their tableaus and stability, are in `ODE.ImplicitMethodsSpec`),
stated at `ℝ`
(`R = ℝ`, where `machinePrec = 0`): the one-step formulas against the Theory relations
(`Theory.ODE.IsDIRKStep`, `IsThetaStep`, `IsBDF2Step`), the stage equation residual bound, the
global errors of the θ-method and of SDIRK/ESDIRK for invertible `M`, every accepted adaptive step
a spec step, the order conditions (`HasOrder`) and stiff accuracy (`IsStifflyAccurate`) of the
tableaus, the stability functions (`stabilityFunction`, `thetaStability`), BDF2 zero stability
(`BDF2ZeroStable`), index-1 convergence of the stiffly accurate methods (`IsIndexOne`,
`underlyingODE`), and the `…InPlace_eq` equalities.

Each statement delegates in one line to `ODE/Internal/Spec` (the implementation at `ℝ` is the
Theory step) or to `ODE/Internal/Theory` (Mathlib-only mathematics: `Theory/Implicit.lean`,
`Theory/ImplicitStability.lean`, `Theory/BDF.lean`, `Theory/DAE.lean`). The statements are added
by the following steps of the plan's Phase 1.
-/
