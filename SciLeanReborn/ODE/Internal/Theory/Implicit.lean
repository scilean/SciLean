module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Theory: implicit Runge–Kutta steps for `M x' = f t x`

Diagonally implicit Runge–Kutta (DIRK) steps and the θ-method for `M x' = f t x` with a mass
operator `M : E →L[ℝ] E` on a real normed space `E`, in the Z-form of Hairer–Wanner IV.8 (8.2)
(unchecked, from memory): the stages are the increments `zᵢ = Xᵢ - x`, with
`M zᵢ = h • ∑ⱼ≤ᵢ aᵢⱼ • f (t + cⱼ h) (x + zⱼ)`. Definitions, the stage residual bound
`stage_residual_le` (proved) and the convergence of DIRK methods from their order conditions
`dirk_error_le` (`Proof: hard`); the other theorems come with the statements of `ODE.ImplicitSpec`. Mathlib only: no NumLean.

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
* `stage_residual_le`: a stage solved up to a residual `r` is within `‖M⁻¹‖ r / (1 - |hγ| L ‖M⁻¹‖)`
  of the exact stage (`design.md` §5; for `M = 1`, backward Euler: `r / (1 - h L)`).
* `dirk_error_le`: global error `O(hᵖ)` of a DIRK of order `p ≤ 4` for invertible `M`
  (`Proof: hard`).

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

/-! ## The stage residual bound and convergence -/

/-- **Stage equation residual** (`design.md` §5). Let `zs` solve the stage equation
`M z - hγ • g z = rhs` exactly, with `g` `L`-Lipschitz (for a DIRK stage `g z = f (t + cᵢ h) (x + z)`,
`hγ = h aᵢᵢ`, `rhs` the earlier stages), and let `z` solve it up to a residual of norm `≤ r`. If
`|hγ| L ‖M⁻¹‖ < 1`, then `‖z - zs‖ ≤ ‖M⁻¹‖ r / (1 - |hγ| L ‖M⁻¹‖)`. This is where the Newton
tolerance meets the ODE error: for `M = 1` and backward Euler, `‖y - y*‖ ≤ r / (1 - h L)`.
Proof: routine (`z - zs = M⁻¹ (ρ + hγ (g z - g zs))` with `ρ` the residual, so
`‖z - zs‖ ≤ ‖M⁻¹‖ (r + |hγ| L ‖z - zs‖)`, then solve for `‖z - zs‖`). -/
theorem stage_residual_le (M : E ≃L[ℝ] E) (g : E → E) (L : NNReal) (hg : LipschitzWith L g)
    (hγ r : ℝ) (rhs z zs : E) (hzs : M zs - hγ • g zs = rhs) (hz : ‖M z - hγ • g z - rhs‖ ≤ r)
    (hc : |hγ| * L * ‖(M.symm : E →L[ℝ] E)‖ < 1) :
    ‖z - zs‖ ≤ ‖(M.symm : E →L[ℝ] E)‖ * r / (1 - |hγ| * L * ‖(M.symm : E →L[ℝ] E)‖) := by
  set m := ‖(M.symm : E →L[ℝ] E)‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hdiff : M z - hγ • g z - rhs + hγ • (g z - g zs) = M (z - zs) := by
    rw [← hzs, map_sub, smul_sub]; abel
  have hlip : ‖hγ • (g z - g zs)‖ ≤ |hγ| * L * ‖z - zs‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.norm_sub_le z zs) (abs_nonneg _)
  have key : ‖z - zs‖ ≤ m * (r + |hγ| * L * ‖z - zs‖) := by
    have h1 : z - zs = (M.symm : E →L[ℝ] E) (M z - hγ • g z - rhs + hγ • (g z - g zs)) := by
      rw [hdiff]; simp
    calc ‖z - zs‖ = ‖(M.symm : E →L[ℝ] E) (M z - hγ • g z - rhs + hγ • (g z - g zs))‖ := by
          rw [← h1]
      _ ≤ m * ‖M z - hγ • g z - rhs + hγ • (g z - g zs)‖ := (M.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ m * (r + |hγ| * L * ‖z - zs‖) := by
          apply mul_le_mul_of_nonneg_left _ hm0
          exact (norm_add_le _ _).trans (add_le_add hz hlip)
  have hpos : 0 < 1 - |hγ| * L * m := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [key]

/-- **Convergence of DIRK methods from the order conditions**, for an invertible `M`: if the
tableau has order `p ≤ 4` (`HasOrder a b p`, with `cᵢ = ∑ⱼ aᵢⱼ`), `f` is `C^(p+1)` and
`L`-Lipschitz in `x`, and `y` solves `M y' = f t y`, then the iterates of any DIRK step relation
on the grid `tₙ = t0 + n h`, `h = (t1 - t0) / steps`, from `y t0` are within `C hᵖ` of `y t1`
for all small enough `h` (then the stages are unique: `h |aᵢᵢ| L ‖M⁻¹‖ < 1`). This gives the
orders of SDIRK2 (2), ESDIRK3(2) (3) and ESDIRK4(3) (4) (Hairer–Nørsett–Wanner II.3, Theorem 3.6;
Hairer–Wanner IV.3; unchecked).
Proof: hard (local error `O(hᵖ⁺¹)` from the order conditions by B-series of the implicit stages,
then the discrete Grönwall bound of `Theory/Gronwall.lean` with the Lipschitz step map). -/
theorem dirk_error_le (M : E ≃L[ℝ] E) (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (p : ℕ)
    (hp : p ≤ 4) (hord : HasOrder a b p) (hc : ∀ i, c i = rowSum a i) (f : ℝ → E → E)
    (hf : ContDiff ℝ (p + 1) fun q : ℝ × E => f q.1 q.2) (L : NNReal)
    (hL : ∀ t, LipschitzWith L (f t)) (y : ℝ → E) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t, HasDerivAt y (M.symm (f t (y t))) t) :
    ∃ C h0 : ℝ, 0 < h0 ∧ ∀ steps : ℕ, 0 < steps → (t1 - t0) / steps ≤ h0 →
      ∀ x : ℕ → E, x 0 = y t0 →
        (∀ n < steps, IsDIRKStep (M : E →L[ℝ] E) a b c f (t0 + n * ((t1 - t0) / steps))
          ((t1 - t0) / steps) (x n) (x (n + 1))) →
        ‖x steps - y t1‖ ≤ C * ((t1 - t0) / steps) ^ p := by
  sorry

end SciLeanReborn.Theory.ODE
