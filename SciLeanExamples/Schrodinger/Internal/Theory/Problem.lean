module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Theory: the problem definitions, scaling and the Rayleigh lower bound

Mathlib-only copies of the definitions of the ground-state example (`energy`, `IsState`,
`groundEnergy`, `IsGroundState`), with the same bodies and field names, and the first facts about
them.

* `energy_const_mul`, `integral_norm_const_mul_sq`: scaling the wavefunction by a constant `c`
  multiplies the energy and the squared norm by `‖c‖ ^ 2`.
* `IsGroundState.const_mul`: a ground state times a phase is a ground state.
* `mul_integral_le_energy`: `m ≤ V` on the cell gives `m ∫ ‖ψ‖² ≤ energy`.
* `groundEnergy_mul_le_energy`: the Rayleigh bound `E₀ ∫ ‖φ‖² ≤ energy φ` for every `C²` periodic
  function `φ`.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open MeasureTheory

noncomputable section

/-- The energy of the wavefunction `ψ` on one cell of the crystal, in units with $ħ = m = 1$. -/
def energy (V : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ‖deriv ψ x‖ ^ 2 / 2 + V x * ‖ψ x‖ ^ 2

/-- A state: a smooth wavefunction with the period of the crystal, normalized on one cell. -/
structure IsState (L : ℝ) (ψ : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  periodic : Function.Periodic ψ L
  normalized : ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2 = 1

/-- The ground-state energy: the least energy of a state. -/
def groundEnergy (V : ℝ → ℝ) (L : ℝ) : ℝ :=
  ⨅ ψ : {ψ : ℝ → ℂ // IsState L ψ}, energy V L ψ

/-- A ground state: a state of least energy. -/
structure IsGroundState (V : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℂ) : Prop extends IsState L ψ where
  energy_eq : energy V L ψ = groundEnergy V L

end

section

variable {V : ℝ → ℝ} {L : ℝ} {ψ φ : ℝ → ℂ}

/-- Scaling the wavefunction by `c` scales the energy by `‖c‖ ^ 2`. -/
theorem energy_const_mul (V : ℝ → ℝ) (L : ℝ) (c : ℂ) (ψ : ℝ → ℂ) :
    energy V L (fun x => c * ψ x) = ‖c‖ ^ 2 * energy V L ψ := by
  unfold energy
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext x
  rw [deriv_const_mul_field', norm_mul, norm_mul]
  ring

/-- Scaling the wavefunction by `c` scales its squared norm integral by `‖c‖ ^ 2`. -/
theorem integral_norm_const_mul_sq (L : ℝ) (c : ℂ) (ψ : ℝ → ℂ) :
    ∫ x in (0 : ℝ)..L, ‖c * ψ x‖ ^ 2 = ‖c‖ ^ 2 * ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext x
  rw [norm_mul]
  ring

/-- A state times a phase `c`, `‖c‖ = 1`, is a state. -/
theorem IsState.const_mul {c : ℂ} (hψ : IsState L ψ) (hc : ‖c‖ = 1) :
    IsState L (fun x => c * ψ x) where
  contDiff := contDiff_const.mul hψ.contDiff
  periodic := fun x => by simp only [hψ.periodic x]
  normalized := by rw [integral_norm_const_mul_sq, hc, hψ.normalized]; norm_num

/-- Phase invariance: a ground state times a phase `c`, `‖c‖ = 1`, is a ground state. -/
theorem IsGroundState.const_mul {c : ℂ} (hψ : IsGroundState V L ψ) (hc : ‖c‖ = 1) :
    IsGroundState V L (fun x => c * ψ x) where
  toIsState := hψ.toIsState.const_mul hc
  energy_eq := by rw [energy_const_mul, hc, hψ.energy_eq]; norm_num

/-- If `V ≥ m` on the cell, then `m ∫ ‖ψ‖²` is a lower bound of the energy of a `C¹` function. -/
theorem mul_integral_le_energy {m : ℝ} (hL : 0 ≤ L) (hV : Continuous V)
    (hψ : ContDiff ℝ 1 ψ) (hm : ∀ x ∈ Set.Icc 0 L, m ≤ V x) :
    m * ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2 ≤ energy V L ψ := by
  have hψc : Continuous ψ := hψ.continuous
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hi1 : IntervalIntegrable (fun x => ‖ψ x‖ ^ 2) MeasureTheory.volume 0 L :=
    (by fun_prop : Continuous fun x => ‖ψ x‖ ^ 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => ‖deriv ψ x‖ ^ 2 / 2 + V x * ‖ψ x‖ ^ 2)
      MeasureTheory.volume 0 L :=
    (by fun_prop : Continuous fun x => ‖deriv ψ x‖ ^ 2 / 2 + V x * ‖ψ x‖ ^ 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hL (hi1.const_mul m) hi2 fun x hx => ?_
  have := hm x hx
  have h2 : 0 ≤ ‖ψ x‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖deriv ψ x‖ ^ 2 / 2 := by positivity
  nlinarith

/-- The energies of states are bounded below when `V` is continuous. -/
theorem bddBelow_energy (hV : Continuous V) (hL : 0 < L) :
    BddBelow (Set.range fun ψ : {ψ : ℝ → ℂ // IsState L ψ} => energy V L ψ) := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hL.le) hV.continuousOn
  refine ⟨V x₀, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  have := mul_integral_le_energy (V := V) (ψ := ψ.1) hL.le hV
    (ψ.2.contDiff.of_le (by norm_num)) (m := V x₀) fun x hx => hx₀ hx
  rwa [ψ.2.normalized, mul_one] at this

/-- The ground-state energy is at most the energy of every state. -/
theorem groundEnergy_le_energy (hV : Continuous V) (hL : 0 < L) (hφ : IsState L φ) :
    groundEnergy V L ≤ energy V L φ :=
  ciInf_le (f := fun ψ : {ψ : ℝ → ℂ // IsState L ψ} => energy V L ψ) (bddBelow_energy hV hL)
    ⟨φ, hφ⟩

/-- The Rayleigh bound: `E₀ ∫ ‖φ‖² ≤ energy φ` for every `C²` periodic function `φ`. -/
theorem groundEnergy_mul_le_energy (hV : Continuous V) (hL : 0 < L) (hφ : ContDiff ℝ 2 φ)
    (hφp : Function.Periodic φ L) :
    groundEnergy V L * ∫ x in (0 : ℝ)..L, ‖φ x‖ ^ 2 ≤ energy V L φ := by
  set N := ∫ x in (0 : ℝ)..L, ‖φ x‖ ^ 2 with hN
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hL.le fun x _ => by positivity
  rcases hN0.eq_or_lt with h0 | hpos
  · obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hL.le) hV.continuousOn
    have := mul_integral_le_energy (V := V) (ψ := φ) (m := V x₀) hL.le hV
      (hφ.of_le (by norm_num)) fun x hx => hx₀ hx
    rw [← hN, ← h0] at this
    rw [← h0]
    simpa using this
  · have hs : 0 < √N := Real.sqrt_pos.2 hpos
    set c : ℂ := ((1 / √N : ℝ) : ℂ) with hc
    have hcn : ‖c‖ = 1 / √N := by
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hst : IsState L (fun x => c * φ x) :=
      { contDiff := contDiff_const.mul hφ
        periodic := fun x => by simp only [hφp x]
        normalized := by
          rw [integral_norm_const_mul_sq, hcn, ← hN, div_pow, Real.sq_sqrt hpos.le]
          field_simp }
    have h1 := groundEnergy_le_energy hV hL hst
    rw [energy_const_mul, hcn, div_pow, Real.sq_sqrt hpos.le] at h1
    have h2 : groundEnergy V L * N ≤ 1 / N * energy V L φ * N := by
      exact mul_le_mul_of_nonneg_right (by simpa using h1) hpos.le
    calc groundEnergy V L * N ≤ 1 / N * energy V L φ * N := h2
      _ = energy V L φ := by field_simp

end

end SciLean.Theory.Examples.Schrodinger
