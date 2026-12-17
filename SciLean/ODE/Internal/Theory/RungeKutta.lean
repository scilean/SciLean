/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Theory: the explicit Runge–Kutta step

The explicit Runge–Kutta step with the coefficients `a`, `b`, `c` (a Butcher tableau as plain
functions on `Fin s`) for `x' = f t x` with values in a real vector space `E`, as a recurrence on
the stages: `kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)`, step `x + h • ∑ᵢ bᵢ • kᵢ`. Only the
entries `aᵢⱼ` with `j < i` are read, so the stages exist and are unique whatever the other entries
are. Mathlib only: no NumLean, no implementation.

* `rkStages`, `rkIncrement`, `rkStep`: the definitions.
* `rkStages_eq`, `rkStages_unique`: the recurrence characterizes the stages.
* `rkIncrement_zero`, `rkIncrement_zero_of_sum_eq_one`, `rkStep_zero`: consistency.
* `rkStep_one`, `rkStep_two`: the unrolled forms for one and two stages.
-/

@[expose] public section

namespace SciLean.Theory.ODE

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}

/-- The stages of the explicit Runge–Kutta step: `kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)`,
by recursion on the stage index; only `aᵢⱼ` with `j < i` is read. -/
noncomputable def rkStages (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ)
    (x : E) (i : Fin s) : E :=
  f (t + c i * h)
    (x + h • ∑ j ∈ (Finset.univ.filter (· < i)).attach, a i j.1 • rkStages a c f t h x j.1)
termination_by i.val
decreasing_by
  have hj := (Finset.mem_filter.mp j.2).2
  exact hj

/-- The increment `∑ᵢ bᵢ • kᵢ` of the step. -/
noncomputable def rkIncrement (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E)
    (t h : ℝ) (x : E) : E :=
  ∑ i, b i • rkStages a c f t h x i

/-- The explicit Runge–Kutta step `x + h • ∑ᵢ bᵢ • kᵢ`. -/
noncomputable def rkStep (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E)
    (t h : ℝ) (x : E) : E :=
  x + h • rkIncrement a b c f t h x

/-- The stages satisfy the recurrence `kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)`.
Proof: routine (unfold the definition, `Finset.sum_attach`). -/
theorem rkStages_eq (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ) (x : E)
    (i : Fin s) :
    rkStages a c f t h x i =
      f (t + c i * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x j) := by
  rw [rkStages]
  rw [Finset.sum_attach (Finset.univ.filter (· < i)) (fun j => a i j • rkStages a c f t h x j)]

/-- The recurrence determines the stages: any `k` with `kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)`
for all `i` is `rkStages a c f t h x`. Proof: routine (strong induction on the index). -/
theorem rkStages_unique (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ)
    (x : E) (k : Fin s → E)
    (hk : ∀ i, k i = f (t + c i * h)
      (x + h • ∑ j ∈ Finset.univ.filter (· < i), a i j • k j)) :
    k = rkStages a c f t h x := by
  funext i
  induction i using WellFounded.induction (r := fun i j : Fin s => i < j) with
  | h i ih =>
    rw [hk i, rkStages_eq]
    congr 3
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih j (Finset.mem_filter.mp hj).2]
  | hwf => exact wellFounded_lt

/-- With step `0` every stage is `f t x`, so the increment is `(∑ᵢ bᵢ) • f t x`.
Proof: routine. -/
theorem rkIncrement_zero (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E) (t : ℝ)
    (x : E) : rkIncrement a b c f t 0 x = (∑ i, b i) • f t x := by
  have hk : ∀ i, rkStages a c f t 0 x i = f t x := fun i => by
    rw [rkStages_eq]; simp
  simp only [rkIncrement, hk, Finset.sum_smul]

/-- A method with `∑ᵢ bᵢ = 1` has the increment `f t x` at step `0` (consistency).
Proof: routine. -/
theorem rkIncrement_zero_of_sum_eq_one (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ)
    (f : ℝ → E → E) (t : ℝ) (x : E) (hb : ∑ i, b i = 1) :
    rkIncrement a b c f t 0 x = f t x := by
  rw [rkIncrement_zero, hb, one_smul]

/-- The step of size `0` is the identity. Proof: routine. -/
theorem rkStep_zero (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    rkStep a b c f t 0 x = x := by
  simp only [rkStep, zero_smul, add_zero]

/-- One stage: `rkStep a b c f t h x = x + h • (b₀ • f (t + c₀ h) x)`. Proof: routine. -/
theorem rkStep_one (a : Fin 1 → Fin 1 → ℝ) (b c : Fin 1 → ℝ) (f : ℝ → E → E) (t h : ℝ) (x : E) :
    rkStep a b c f t h x = x + h • (b 0 • f (t + c 0 * h) x) := by
  have h0 : rkStages a c f t h x 0 = f (t + c 0 * h) x := by
    rw [rkStages_eq]; simp
  simp [rkStep, rkIncrement, h0]

/-- Two stages: with `k₀ = f (t + c₀ h) x`,
`rkStep a b c f t h x = x + h • (b₀ • k₀ + b₁ • f (t + c₁ h) (x + h • (a₁₀ • k₀)))`.
Proof: routine. -/
theorem rkStep_two (a : Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ) (f : ℝ → E → E) (t h : ℝ) (x : E) :
    rkStep a b c f t h x =
      x + h • (b 0 • f (t + c 0 * h) x +
        b 1 • f (t + c 1 * h) (x + h • (a 1 0 • f (t + c 0 * h) x))) := by
  have h0 : rkStages a c f t h x 0 = f (t + c 0 * h) x := by
    rw [rkStages_eq]; simp
  have h1 : rkStages a c f t h x 1 =
      f (t + c 1 * h) (x + h • (a 1 0 • f (t + c 0 * h) x)) := by
    rw [rkStages_eq]
    have : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
    rw [this, Finset.sum_singleton, h0]
  simp only [rkStep, rkIncrement, Fin.sum_univ_two, h0, h1]

end SciLean.Theory.ODE
