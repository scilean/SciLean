module

public import SciLeanReborn.ODE.Basic

/-!
# Spec: coefficients of the named methods at `ℝ`

The weights `b`, nodes `c` and the used entry `a₁₀` of the two-stage methods, read off
`Method.tableau` at `ℝ`, for the one-step formulas `step_euler`, `step_midpoint`, `step_heun`,
`step_ralston`, `step_heunEuler`; and `b`, `c` of `rk4` and `dopri5`, for the quadrature
conditions. `heunEuler` has the tensors of `heun` (it differs by `bHat` only). `tsit5` has no
lemma: its coefficients get no theorem.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE

/-- The weights `b = 1` of Euler's method at `ℝ`. Proof: by computation. -/
theorem euler_b :
    (fun i : Fin (Method.euler : Method ℝ).stages => (Method.euler : Method ℝ).tableau.b[i]) =
      ![1] := by
  funext ⟨i, hi⟩
  have hi' : i < 1 := hi
  show (Impl.ODE.eulerB : ℝ^[1])[(⟨i, hi'⟩ : Fin 1)] = _
  unfold Impl.ODE.eulerB
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i; rfl

/-- The nodes `c = 0` of Euler's method at `ℝ`. Proof: by computation. -/
theorem euler_c :
    (fun i : Fin (Method.euler : Method ℝ).stages => (Method.euler : Method ℝ).tableau.c[i]) =
      ![0] := by
  funext ⟨i, hi⟩
  have hi' : i < 1 := hi
  show (Impl.ODE.eulerC : ℝ^[1])[(⟨i, hi'⟩ : Fin 1)] = _
  unfold Impl.ODE.eulerC
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i; rfl

/-- The weights `b = 0, 1` of the midpoint method at `ℝ`. Proof: by computation. -/
theorem midpoint_b :
    (fun i : Fin (Method.midpoint : Method ℝ).stages => (Method.midpoint : Method ℝ).tableau.b[i]) =
      ![0, 1] := by
  funext ⟨i, hi⟩
  have hi' : i < 2 := hi
  show (Impl.ODE.midpointB : ℝ^[2])[(⟨i, hi'⟩ : Fin 2)] = _
  unfold Impl.ODE.midpointB
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The nodes `c = 0, 1/2` of the midpoint method at `ℝ`. Proof: by computation. -/
theorem midpoint_c :
    (fun i : Fin (Method.midpoint : Method ℝ).stages => (Method.midpoint : Method ℝ).tableau.c[i]) =
      ![0, 1 / 2] := by
  funext ⟨i, hi⟩
  have hi' : i < 2 := hi
  show (Impl.ODE.midpointC : ℝ^[2])[(⟨i, hi'⟩ : Fin 2)] = _
  unfold Impl.ODE.midpointC
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The entry `a₁₀` of the midpoint method at `ℝ` is `1 / 2`; the indices are `Fin (stages)` with values `1`, `0`.
Proof: by computation. -/
theorem midpoint_a (i j : Fin (Method.midpoint : Method ℝ).stages) (hi : i.val = 1) (hj : j.val = 0) :
    (Method.midpoint : Method ℝ).tableau.a[i, j] = 1 / 2 := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hi hj
  subst hi hj
  show (Impl.ODE.midpointA : ℝ^[2, 2])[((⟨1, hi'⟩ : Fin 2), (⟨0, hj'⟩ : Fin 2))] = _
  unfold Impl.ODE.midpointA
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  rfl

/-- The weights `b = 1/2, 1/2` of Heun's method at `ℝ`. Proof: by computation. -/
theorem heun_b :
    (fun i : Fin (Method.heun : Method ℝ).stages => (Method.heun : Method ℝ).tableau.b[i]) =
      ![1 / 2, 1 / 2] := by
  funext ⟨i, hi⟩
  have hi' : i < 2 := hi
  show (Impl.ODE.heunB : ℝ^[2])[(⟨i, hi'⟩ : Fin 2)] = _
  unfold Impl.ODE.heunB
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The nodes `c = 0, 1` of Heun's method at `ℝ`. Proof: by computation. -/
theorem heun_c :
    (fun i : Fin (Method.heun : Method ℝ).stages => (Method.heun : Method ℝ).tableau.c[i]) =
      ![0, 1] := by
  funext ⟨i, hi⟩
  have hi' : i < 2 := hi
  show (Impl.ODE.heunC : ℝ^[2])[(⟨i, hi'⟩ : Fin 2)] = _
  unfold Impl.ODE.heunC
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The entry `a₁₀` of Heun's method at `ℝ` is `1`; the indices are `Fin (stages)` with values `1`, `0`.
Proof: by computation. -/
theorem heun_a (i j : Fin (Method.heun : Method ℝ).stages) (hi : i.val = 1) (hj : j.val = 0) :
    (Method.heun : Method ℝ).tableau.a[i, j] = 1 := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hi hj
  subst hi hj
  show (Impl.ODE.heunA : ℝ^[2, 2])[((⟨1, hi'⟩ : Fin 2), (⟨0, hj'⟩ : Fin 2))] = _
  unfold Impl.ODE.heunA
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  rfl

/-- The weights `b = 1/4, 3/4` of Ralston's method at `ℝ`. Proof: by computation. -/
theorem ralston_b :
    (fun i : Fin (Method.ralston : Method ℝ).stages => (Method.ralston : Method ℝ).tableau.b[i]) =
      ![1 / 4, 3 / 4] := by
  funext ⟨i, hi⟩
  have hi' : i < 2 := hi
  show (Impl.ODE.ralstonB : ℝ^[2])[(⟨i, hi'⟩ : Fin 2)] = _
  unfold Impl.ODE.ralstonB
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The nodes `c = 0, 2/3` of Ralston's method at `ℝ`. Proof: by computation. -/
theorem ralston_c :
    (fun i : Fin (Method.ralston : Method ℝ).stages => (Method.ralston : Method ℝ).tableau.c[i]) =
      ![0, 2 / 3] := by
  funext ⟨i, hi⟩
  have hi' : i < 2 := hi
  show (Impl.ODE.ralstonC : ℝ^[2])[(⟨i, hi'⟩ : Fin 2)] = _
  unfold Impl.ODE.ralstonC
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The entry `a₁₀` of Ralston's method at `ℝ` is `2 / 3`; the indices are `Fin (stages)` with values `1`, `0`.
Proof: by computation. -/
theorem ralston_a (i j : Fin (Method.ralston : Method ℝ).stages) (hi : i.val = 1) (hj : j.val = 0) :
    (Method.ralston : Method ℝ).tableau.a[i, j] = 2 / 3 := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hi hj
  subst hi hj
  show (Impl.ODE.ralstonA : ℝ^[2, 2])[((⟨1, hi'⟩ : Fin 2), (⟨0, hj'⟩ : Fin 2))] = _
  unfold Impl.ODE.ralstonA
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  rfl

/-- The weights `b = 1/6, 1/3, 1/3, 1/6` of the classical Runge–Kutta method at `ℝ`. Proof: by computation. -/
theorem rk4_b :
    (fun i : Fin (Method.rk4 : Method ℝ).stages => (Method.rk4 : Method ℝ).tableau.b[i]) =
      ![1 / 6, 1 / 3, 1 / 3, 1 / 6] := by
  funext ⟨i, hi⟩
  have hi' : i < 4 := hi
  show (Impl.ODE.rk4B : ℝ^[4])[(⟨i, hi'⟩ : Fin 4)] = _
  unfold Impl.ODE.rk4B
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The nodes `c = 0, 1/2, 1/2, 1` of the classical Runge–Kutta method at `ℝ`. Proof: by computation. -/
theorem rk4_c :
    (fun i : Fin (Method.rk4 : Method ℝ).stages => (Method.rk4 : Method ℝ).tableau.c[i]) =
      ![0, 1 / 2, 1 / 2, 1] := by
  funext ⟨i, hi⟩
  have hi' : i < 4 := hi
  show (Impl.ODE.rk4C : ℝ^[4])[(⟨i, hi'⟩ : Fin 4)] = _
  unfold Impl.ODE.rk4C
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The weights `b` of Dormand–Prince 5(4) at `ℝ`. Proof: by computation. -/
theorem dopri5_b :
    (fun i : Fin (Method.dopri5 : Method ℝ).stages => (Method.dopri5 : Method ℝ).tableau.b[i]) =
      ![35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0] := by
  funext ⟨i, hi⟩
  have hi' : i < 7 := hi
  show (Impl.ODE.dopri5B : ℝ^[7])[(⟨i, hi'⟩ : Fin 7)] = _
  unfold Impl.ODE.dopri5B
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- The nodes `c` of Dormand–Prince 5(4) at `ℝ`. Proof: by computation. -/
theorem dopri5_c :
    (fun i : Fin (Method.dopri5 : Method ℝ).stages => (Method.dopri5 : Method ℝ).tableau.c[i]) =
      ![0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1] := by
  funext ⟨i, hi⟩
  have hi' : i < 7 := hi
  show (Impl.ODE.dopri5C : ℝ^[7])[(⟨i, hi'⟩ : Fin 7)] = _
  unfold Impl.ODE.dopri5C
  rw [Tensor.getElem_eq_get, Tensor.get_ofVector]
  interval_cases i <;> rfl

/-- Heun–Euler has the matrix, weights and nodes of Heun's method (only `bHat` differs).
Proof: `rfl` (`Method.tableau` uses the same tensors). -/
theorem heunEuler_tableau :
    (Method.heunEuler : Method ℝ).tableau.a = (Method.heun : Method ℝ).tableau.a ∧
    (Method.heunEuler : Method ℝ).tableau.b = (Method.heun : Method ℝ).tableau.b ∧
    (Method.heunEuler : Method ℝ).tableau.c = (Method.heun : Method ℝ).tableau.c :=
  ⟨rfl, rfl, rfl⟩

end SciLeanReborn.Spec.ODE
