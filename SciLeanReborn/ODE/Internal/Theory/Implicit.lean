module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Theory: implicit Runge–Kutta steps for `M x' = f t x`

Diagonally implicit Runge–Kutta (DIRK) steps and the θ-method for `M x' = f t x` with a mass
operator `M : E →L[ℝ] E` on a real normed space `E`, in the Z-form of Hairer–Wanner IV.8 (8.2)
(unchecked, from memory): the stages are the increments `zᵢ = Xᵢ - x`, with
`M zᵢ = h • ∑ⱼ≤ᵢ aᵢⱼ • f (t + cⱼ h) (x + zⱼ)`. Definitions only; the theorems (uniqueness, the
stiffly accurate update `y = x + z_last` for injective `M`, the residual bound) come with the
statements of `ODE.ImplicitSpec`. Mathlib only: no NumLean.

* `IsDIRKStages`, `IsDIRKStep`: the stage and step relations (any `M`, singular included).
* `IsThetaStep`: the θ step `M (y - x) = h • (θ • f (t + h) y + (1 - θ) • f t x)`.
* `dirkStageMap`, `dirkStages`, `dirkStep`: for an invertible `M` (`M : E ≃L[ℝ] E`), the stage `i`
  is the fixed point of `z ↦ M⁻¹ (h • (rᵢ + aᵢᵢ • f (t + cᵢ h) (x + z)))`, `rᵢ` the sum over the
  earlier stages; it is a contraction when `h |aᵢᵢ| L ‖M⁻¹‖ < 1`, and the step is defined under
  that hypothesis, given as an argument (`ContractingWith.fixedPoint`).
* `thetaStepMap`, `thetaStep`: the same for the θ-method.
* `rowSum`, `HasOrder`, `HasEmbeddedOrder`, `IsStifflyAccurate`: the order conditions up to order
  4 (Hairer–Wanner IV.3, II.2 Table 2.2; unchecked) and stiff accuracy (Hairer–Wanner IV.6) of a
  tableau as real identities.

`rkStages`/`rkStep` (`Theory/RungeKutta.lean`) are the explicit case `M = 1`, `aᵢᵢ = 0`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.ODE

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

/-! ## Relations (any mass operator) -/

/-- The DIRK stage relation in mass-matrix Z-form: for every stage `i`,
`M (z i) = h • ∑ⱼ≤ᵢ aᵢⱼ • f (t + cⱼ h) (x + z j)`; the entries of `a` above the diagonal are not
read. For singular `M` the rows in the kernel of `M` are algebraic equations. -/
def IsDIRKStages (M : E →L[ℝ] E) (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ) (f : ℝ → E → E)
    (t h : ℝ) (x : E) (z : Fin s → E) : Prop :=
  ∀ i, M (z i) = h • ∑ j ∈ univ.filter (· ≤ i), a i j • f (t + c j * h) (x + z j)

/-- The DIRK step relation: `y` is a step from `x` iff there are stages `z` satisfying
`IsDIRKStages` with `M (y - x) = h • ∑ᵢ bᵢ • f (t + cᵢ h) (x + zᵢ)`. For a stiffly accurate
tableau (`IsStifflyAccurate`) this gives `M (y - x) = M (z last)`, so `y = x + z last` when `M` is
injective; for singular `M` the solvers take `y = x + z last` as the step. -/
def IsDIRKStep (M : E →L[ℝ] E) (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E)
    (t h : ℝ) (x y : E) : Prop :=
  ∃ z : Fin s → E, IsDIRKStages M a c f t h x z ∧
    M (y - x) = h • ∑ i, b i • f (t + c i * h) (x + z i)

/-- The θ step relation `M (y - x) = h • (θ • f (t + h) y + (1 - θ) • f t x)`: backward Euler at
`θ = 1`, Crank–Nicolson (the trapezoidal rule) at `θ = ½`. It is `IsDIRKStep` of the two-stage
tableau `c = (0, 1)`, `a = [[0, 0], [1 - θ, θ]]`, `b = (1 - θ, θ)` with `y = x + z₁`. -/
def IsThetaStep (M : E →L[ℝ] E) (θ : ℝ) (f : ℝ → E → E) (t h : ℝ) (x y : E) : Prop :=
  M (y - x) = h • (θ • f (t + h) y + (1 - θ) • f t x)

/-! ## The unique step for an invertible mass operator -/

/-- The map whose fixed point is a DIRK stage, for an invertible `M`: with the sum `r` over the
earlier stages, `z ↦ M⁻¹ (h • (r + aᵢᵢ • f (t + cᵢ h) (x + z)))`. For an `L`-Lipschitz `f t` it
is `h |aᵢᵢ| L ‖M⁻¹‖`-Lipschitz, a contraction when that is `< 1`. -/
noncomputable def dirkStageMap (M : E ≃L[ℝ] E) (aii ci : ℝ) (f : ℝ → E → E) (t h : ℝ) (x r : E)
    (z : E) : E :=
  M.symm (h • (r + aii • f (t + ci * h) (x + z)))

/-- The DIRK stages for an invertible `M`, by recursion on the stage index: stage `i` is the fixed
point of `dirkStageMap` with `r = ∑ⱼ<ᵢ aᵢⱼ • f (t + cⱼ h) (x + zⱼ)`. The contraction hypothesis
`hK` (for every stage and every `r`, with one constant `K < 1`) is an argument; it holds when
`h |aᵢᵢ| L ‖M⁻¹‖ ≤ K` for an `L`-Lipschitz `f t`. The stages satisfy `IsDIRKStages` and are the
only solution (theorems with the statements). -/
noncomputable def dirkStages [CompleteSpace E] (M : E ≃L[ℝ] E) (a : Fin s → Fin s → ℝ)
    (c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ) (x : E) (K : NNReal)
    (hK : ∀ (i : Fin s) (r : E), ContractingWith K (dirkStageMap M (a i i) (c i) f t h x r))
    (i : Fin s) : E :=
  ContractingWith.fixedPoint
    (dirkStageMap M (a i i) (c i) f t h x
      (∑ j ∈ (univ.filter (· < i)).attach,
        a i j.1 • f (t + c j.1 * h) (x + dirkStages M a c f t h x K hK j.1)))
    (hK i _)
termination_by i.val
decreasing_by
  have hj := (Finset.mem_filter.mp j.2).2
  exact hj

/-- The DIRK step for an invertible `M`: `x + M⁻¹ (h • ∑ᵢ bᵢ • f (t + cᵢ h) (x + zᵢ))` with the
stages `dirkStages`; it satisfies `IsDIRKStep`, and equals `x + z last` for a stiffly accurate
tableau. -/
noncomputable def dirkStep [CompleteSpace E] (M : E ≃L[ℝ] E) (a : Fin s → Fin s → ℝ)
    (b c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ) (x : E) (K : NNReal)
    (hK : ∀ (i : Fin s) (r : E), ContractingWith K (dirkStageMap M (a i i) (c i) f t h x r)) :
    E :=
  x + M.symm (h • ∑ i, b i • f (t + c i * h) (x + dirkStages M a c f t h x K hK i))

/-- The map whose fixed point is the θ step, for an invertible `M`:
`y ↦ x + M⁻¹ (h • (θ • f (t + h) y + (1 - θ) • f t x))`, `h |θ| L ‖M⁻¹‖`-Lipschitz for an
`L`-Lipschitz `f (t + h)`. -/
noncomputable def thetaStepMap (M : E ≃L[ℝ] E) (θ : ℝ) (f : ℝ → E → E) (t h : ℝ) (x y : E) : E :=
  x + M.symm (h • (θ • f (t + h) y + (1 - θ) • f t x))

/-- The θ step for an invertible `M`: the fixed point of `thetaStepMap`, under the contraction
hypothesis `hK` (it holds when `h |θ| L ‖M⁻¹‖ ≤ K < 1`). It satisfies `IsThetaStep` and is its
only solution (theorems with the statements). -/
noncomputable def thetaStep [CompleteSpace E] (M : E ≃L[ℝ] E) (θ : ℝ) (f : ℝ → E → E) (t h : ℝ)
    (x : E) (K : NNReal) (hK : ContractingWith K (thetaStepMap M θ f t h x)) : E :=
  ContractingWith.fixedPoint (thetaStepMap M θ f t h x) hK

/-! ## Order conditions and stiff accuracy -/

/-- The row sum `∑ⱼ aᵢⱼ`; the order conditions below use it for `cᵢ` (the condition
`cᵢ = ∑ⱼ aᵢⱼ`, as in every tableau of the plan). -/
def rowSum (a : Fin s → Fin s → ℝ) (i : Fin s) : ℝ := ∑ j, a i j

/-- The order conditions of order at most `min p 4` of the weights `b` with the matrix `a`, with
`cᵢ = rowSum a i`: order 1 `∑ bᵢ = 1`; order 2 `∑ bᵢ cᵢ = 1/2`; order 3 `∑ bᵢ cᵢ² = 1/3`,
`∑ bᵢ aᵢⱼ cⱼ = 1/6`; order 4 `∑ bᵢ cᵢ³ = 1/4`, `∑ bᵢ cᵢ aᵢⱼ cⱼ = 1/8`, `∑ bᵢ aᵢⱼ cⱼ² = 1/12`,
`∑ bᵢ aᵢⱼ aⱼₖ cₖ = 1/24` (1, 1, 2 and 4 conditions, 8 in all; Hairer–Nørsett–Wanner II.2 Table 2.2,
Hairer–Wanner IV.3; unchecked). With `cᵢ = ∑ⱼ aᵢⱼ` they are the order conditions of the
Runge–Kutta method for `x' = f t x` (`M = 1`); conditions of order `≥ 5` are not part of this
predicate. -/
def HasOrder (a : Fin s → Fin s → ℝ) (b : Fin s → ℝ) (p : ℕ) : Prop :=
  let c := rowSum a
  (1 ≤ p → ∑ i, b i = 1) ∧
  (2 ≤ p → ∑ i, b i * c i = 1 / 2) ∧
  (3 ≤ p → ∑ i, b i * c i ^ 2 = 1 / 3 ∧ ∑ i, ∑ j, b i * a i j * c j = 1 / 6) ∧
  (4 ≤ p → ∑ i, b i * c i ^ 3 = 1 / 4 ∧ ∑ i, ∑ j, b i * c i * a i j * c j = 1 / 8 ∧
    ∑ i, ∑ j, b i * a i j * c j ^ 2 = 1 / 12 ∧
    ∑ i, ∑ j, ∑ k, b i * a i j * a j k * c k = 1 / 24)

/-- The embedded weights `b̂` have order `q`: `HasOrder a bHat q` (the embedded solution uses the
same stages). -/
def HasEmbeddedOrder (a : Fin s → Fin s → ℝ) (bHat : Fin s → ℝ) (q : ℕ) : Prop :=
  HasOrder a bHat q

/-- Stiff accuracy (Hairer–Wanner IV.6; unchecked): `s > 0` and the last row of `a` is `b`,
`a (s - 1) j = b j` for every `j`. Then the step is the last stage value, `y = x + z last`, and
for an invertible `a` the stability function has `R(∞) = 1 - bᵀ a⁻¹ 𝟙 = 0`, since
`bᵀ = e_lastᵀ a` (theorems with the statements). -/
def IsStifflyAccurate (a : Fin s → Fin s → ℝ) (b : Fin s → ℝ) : Prop :=
  ∃ hs : 0 < s, ∀ j, a ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ j = b j

end SciLeanReborn.Theory.ODE
