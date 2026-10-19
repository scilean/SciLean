module

public import SciLeanReborn.FiniteDifferences.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Impl.SSP
public import SciLeanReborn.FiniteDifferences.Internal.Theory.SSP
public import SciLeanReborn.ODE.Basic
public import SciLeanReborn.ODE.Internal.Spec.Step
public import Mathlib.Tactic.Module

/-!
# Spec: the SSP tableaus and their Shu–Osher identities at `ℝ`

* `sspRK3_a10`, `sspRK3_a20`, `sspRK3_a21`, `sspRK3_b`, `sspRK3_c`: the coefficients of `Method.tableau` of `.custom sspRK3 3`.
* `sspRK2_step`, `sspRK3_step`: the `ODE.step` of the custom tableaus is the convex combination of
  forward Euler steps (`step_heun`, `step_euler`, `rkStep_three`).
* `sspRK3_step_tv`: SSP-RK3 does not increase a convex functional that forward Euler does not
  increase (`tv_sspRK3_le`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.ODE

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The weights `b = 1/6, 1/6, 2/3` of `sspRK3` at `ℝ`. Proof: by computation. -/
theorem sspRK3_b :
    (fun i : Fin (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).stages =>
      (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).tableau.b[i]) =
      ![1 / 6, 1 / 6, 2 / 3] := by
  funext ⟨i, hi⟩
  have hi' : i < 3 := hi
  show (Impl.FinDiff.sspRK3B : ℝ^[3])[(⟨i, hi'⟩ : Fin 3)] = _
  unfold Impl.FinDiff.sspRK3B
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The nodes `c = 0, 1, 1/2` of `sspRK3` at `ℝ`. Proof: by computation. -/
theorem sspRK3_c :
    (fun i : Fin (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).stages =>
      (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).tableau.c[i]) =
      ![0, 1, 1 / 2] := by
  funext ⟨i, hi⟩
  have hi' : i < 3 := hi
  show (Impl.FinDiff.sspRK3C : ℝ^[3])[(⟨i, hi'⟩ : Fin 3)] = _
  unfold Impl.FinDiff.sspRK3C
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The entry `a_10 = 1` of `sspRK3` at `ℝ`; the indices are `Fin (stages)` with values
`1`, `0`. Proof: by computation. -/
theorem sspRK3_a10 (i j : Fin (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).stages)
    (hi : i.val = 1) (hj : j.val = 0) :
    (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).tableau.a[i, j] = 1 := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hi hj
  subst hi hj
  show (Impl.FinDiff.sspRK3A : ℝ^[3, 3])[((⟨1, hi'⟩ : Fin 3), (⟨0, hj'⟩ : Fin 3))] = _
  unfold Impl.FinDiff.sspRK3A
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  rfl

/-- The entry `a_20 = 1 / 4` of `sspRK3` at `ℝ`; the indices are `Fin (stages)` with values
`2`, `0`. Proof: by computation. -/
theorem sspRK3_a20 (i j : Fin (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).stages)
    (hi : i.val = 2) (hj : j.val = 0) :
    (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).tableau.a[i, j] = 1 / 4 := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hi hj
  subst hi hj
  show (Impl.FinDiff.sspRK3A : ℝ^[3, 3])[((⟨2, hi'⟩ : Fin 3), (⟨0, hj'⟩ : Fin 3))] = _
  unfold Impl.FinDiff.sspRK3A
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  rfl

/-- The entry `a_21 = 1 / 4` of `sspRK3` at `ℝ`; the indices are `Fin (stages)` with values
`2`, `1`. Proof: by computation. -/
theorem sspRK3_a21 (i j : Fin (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).stages)
    (hi : i.val = 2) (hj : j.val = 1) :
    (Method.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ).tableau.a[i, j] = 1 / 4 := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hi hj
  subst hi hj
  show (Impl.FinDiff.sspRK3A : ℝ^[3, 3])[((⟨2, hi'⟩ : Fin 3), (⟨1, hj'⟩ : Fin 3))] = _
  unfold Impl.FinDiff.sspRK3A
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  rfl

/-- The step of `.custom sspRK2 2` is Heun's step: the arrays of `sspRK2` are those of `heun`.
Proof: `rfl`. -/
theorem sspRK2_eq_heun (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    Impl.ODE.step (.custom (sspRK2 : Tableau ℝ 2) 2 : Method ℝ) f t h x =
      Impl.ODE.step (.heun : Method ℝ) f t h x :=
  rfl

/-- The SSP-RK2 step is the Shu–Osher convex combination of two forward Euler steps.
Proof: routine (`sspRK2_eq_heun`, `step_heun`, `step_euler`, module algebra). -/
theorem sspRK2_step (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    ODE.step (.custom (sspRK2 : Tableau ℝ 2) 2 : Method ℝ) f t h x =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) •
        (ODE.step (.euler : Method ℝ) f (t + h) h (ODE.step (.euler : Method ℝ) f t h x)) := by
  change Impl.ODE.step (.custom (sspRK2 : Tableau ℝ 2) 2 : Method ℝ) f t h x = _
  rw [sspRK2_eq_heun, SciLeanReborn.Spec.ODE.step_heun]
  change _ = _ + _ • (Impl.ODE.step (.euler : Method ℝ) f (t + h) h
    (Impl.ODE.step (.euler : Method ℝ) f t h x))
  rw [SciLeanReborn.Spec.ODE.step_euler, SciLeanReborn.Spec.ODE.step_euler]
  module

/-- The SSP-RK3 step is the Shu–Osher convex combination of three forward Euler steps.
Proof: routine (`step_eq_rkStep`, `rkStep_three`, the coefficients, `step_euler`, module
algebra). -/
theorem sspRK3_step (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    ODE.step (.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ) f t h x =
      (1 / 3 : ℝ) • x + (2 / 3 : ℝ) •
        (ODE.step (.euler : Method ℝ) f (t + h / 2) h
          ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) •
            ODE.step (.euler : Method ℝ) f (t + h) h
              (ODE.step (.euler : Method ℝ) f t h x))) := by
  change Impl.ODE.step (.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ) f t h x = _
  rw [SciLeanReborn.Spec.ODE.step_eq_rkStep, sspRK3_b, sspRK3_c]
  refine Eq.trans (Theory.FinDiff.rkStep_three _ _ _ f t h x) ?_
  erw [sspRK3_a10 _ _ rfl rfl, sspRK3_a20 _ _ rfl rfl, sspRK3_a21 _ _ rfl rfl]
  change _ = _ + _ • (Impl.ODE.step (.euler : Method ℝ) f (t + h / 2) h
    ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) • Impl.ODE.step (.euler : Method ℝ) f (t + h) h
      (Impl.ODE.step (.euler : Method ℝ) f t h x)))
  simp only [SciLeanReborn.Spec.ODE.step_euler]
  have e1 : (t + (![0, 1, 1 / 2] : Fin 3 → ℝ) 1 * h) = t + h := by simp
  have e2 : (t + (![0, 1, 1 / 2] : Fin 3 → ℝ) 2 * h) = t + h / 2 := by simp; ring
  have e0 : (t + (![0, 1, 1 / 2] : Fin 3 → ℝ) 0 * h) = t := by simp
  rw [e0, e1, e2]
  have e3 : x + h • ((1 : ℝ) • f t x) = x + h • f t x := by simp
  have e4 : x + h • ((1 / 4 : ℝ) • f t x + (1 / 4 : ℝ) • f (t + h) (x + h • f t x)) =
      (3 / 4 : ℝ) • x + (1 / 4 : ℝ) • (x + h • f t x + h • f (t + h) (x + h • f t x)) := by
    module
  simp only [e3]
  rw [e4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  module

/-- SSP-RK3 is TVD whenever forward Euler is.
Proof: routine (`sspRK3_step`, `tv_sspRK3_le`). -/
theorem sspRK3_step_tv (TV : ℝ^[I] → ℝ)
    (hadd : ∀ x y, TV (x + y) ≤ TV x + TV y) (hsmul : ∀ (c : ℝ) x, 0 ≤ c → TV (c • x) = c * TV x)
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ)
    (heuler : ∀ s x, TV (ODE.step (.euler : Method ℝ) f s h x) ≤ TV x) (x : ℝ^[I]) :
    TV (ODE.step (.custom (sspRK3 : Tableau ℝ 3) 3 : Method ℝ) f t h x) ≤ TV x := by
  rw [sspRK3_step]
  exact Theory.FinDiff.tv_sspRK3_le TV hadd hsmul _ _ _ (heuler t) (heuler (t + h))
    (heuler (t + h / 2)) x

end SciLeanReborn.Spec.FinDiff
