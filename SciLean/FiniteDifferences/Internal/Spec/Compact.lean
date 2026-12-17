/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Compact
public import SciLean.FiniteDifferences.Internal.Spec.Stencils
public import SciLean.FiniteDifferences.Internal.Theory.Compact

/-!
# Spec: the data of the compact schemes at `ℝ`

* `Compact.first4_α`, …, `Compact.second4_closure`: the coupling, the derivative order, the
  offsets, the weights and the closure of the named schemes `first4`, `first6`, `second4`.
* `Compact.Closure.first3_α₀`, …: the same for the closures `first3` and `second3`.
* `Compact.first4_rhs_applyAt`, …, `Compact.Closure.second3_rhs_applyAt`: the closed forms of the
  right sides (the statements of `CompactSpec.lean`), through `Stencil.applyAt_eq`.
* `Compact.first4_residual_poly`, …, `Compact.Closure.second3_residual_poly`: the equations of the
  five schemes are exact on polynomials (the statements of `CompactSpec.lean` with `residual`
  unfolded, since `CompactSpec.lean` imports this file), from `Theory.FinDiff.Compact`.
* `Compact.first4_residual_bound`, `Compact.first6_residual_bound`, `Compact.second4_residual_bound`:
  the Taylor bounds of the three interior equations (the statements of `CompactSpec.lean` with
  `residual` unfolded), with `C = 1/30`, `1/378`, `7/600`.
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff

/-! ### The data of the named schemes -/

@[simp] theorem Compact.first4_α : (Compact.first4 : Compact ℝ 2).α = 1 / 4 := rfl
@[simp] theorem Compact.first6_α : (Compact.first6 : Compact ℝ 4).α = 1 / 3 := rfl
@[simp] theorem Compact.second4_α : (Compact.second4 : Compact ℝ 3).α = 1 / 10 := rfl

@[simp] theorem Compact.first4_derivative : (Compact.first4 : Compact ℝ 2).rhs.derivative = 1 :=
  rfl
@[simp] theorem Compact.first6_derivative : (Compact.first6 : Compact ℝ 4).rhs.derivative = 1 :=
  rfl
@[simp] theorem Compact.second4_derivative : (Compact.second4 : Compact ℝ 3).rhs.derivative = 2 :=
  rfl

@[simp] theorem Compact.first4_offsets :
    (Compact.first4 : Compact ℝ 2).rhs.offsets = #v[-1, 1] := rfl
@[simp] theorem Compact.first6_offsets :
    (Compact.first6 : Compact ℝ 4).rhs.offsets = #v[-2, -1, 1, 2] := rfl
@[simp] theorem Compact.second4_offsets :
    (Compact.second4 : Compact ℝ 3).rhs.offsets = #v[-1, 0, 1] := rfl

@[simp] theorem Compact.first4_closure :
    (Compact.first4 : Compact ℝ 2).closure = some Compact.Closure.first3 := rfl
@[simp] theorem Compact.first6_closure :
    (Compact.first6 : Compact ℝ 4).closure = some Compact.Closure.first3 := rfl
@[simp] theorem Compact.second4_closure :
    (Compact.second4 : Compact ℝ 3).closure = some Compact.Closure.second3 := rfl

/-- The weights of `first4`. Proof: by computation. -/
@[simp] theorem Compact.first4_weights (j : Fin 2) :
    (Compact.first4 : Compact ℝ 2).rhs.weights.get j = ![-3 / 4, 3 / 4] j := by
  show (⊞[-3 / 4, 3 / 4] : ℝ^[2]).get j = _
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofVector]
  fin_cases j <;> rfl

/-- The weights of `first6`. Proof: by computation. -/
@[simp] theorem Compact.first6_weights (j : Fin 4) :
    (Compact.first6 : Compact ℝ 4).rhs.weights.get j = ![-1 / 36, -7 / 9, 7 / 9, 1 / 36] j := by
  show (⊞[-1 / 36, -7 / 9, 7 / 9, 1 / 36] : ℝ^[4]).get j = _
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofVector]
  fin_cases j <;> rfl

/-- The weights of `second4`. Proof: by computation. -/
@[simp] theorem Compact.second4_weights (j : Fin 3) :
    (Compact.second4 : Compact ℝ 3).rhs.weights.get j = ![6 / 5, -12 / 5, 6 / 5] j := by
  show (⊞[6 / 5, -12 / 5, 6 / 5] : ℝ^[3]).get j = _
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofVector]
  fin_cases j <;> rfl

/-! ### The data of the closures -/

@[simp] theorem Compact.Closure.first3_α₀ : (Compact.Closure.first3 : Compact.Closure ℝ).α₀ = 2 :=
  rfl
@[simp] theorem Compact.Closure.second3_α₀ :
    (Compact.Closure.second3 : Compact.Closure ℝ).α₀ = 11 := rfl

@[simp] theorem Compact.Closure.first3_derivative :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.derivative = 1 := rfl
@[simp] theorem Compact.Closure.second3_derivative :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.derivative = 2 := rfl

@[simp] theorem Compact.Closure.first3_offsets :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.offsets = #v[0, 1, 2, 3] := rfl
@[simp] theorem Compact.Closure.second3_offsets :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.offsets = #v[0, 1, 2, 3] := rfl

/-- The weights of `Closure.first3`. Proof: by computation. -/
@[simp] theorem Compact.Closure.first3_weights (j : Fin 4) :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.weights.get j = ![-5 / 2, 2, 1 / 2, 0] j := by
  show (⊞[-5 / 2, 2, 1 / 2, 0] : ℝ^[4]).get j = _
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofVector]
  fin_cases j <;> rfl

/-- The weights of `Closure.second3`. Proof: by computation. -/
@[simp] theorem Compact.Closure.second3_weights (j : Fin 4) :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.weights.get j = ![13, -27, 15, -1] j := by
  show (⊞[13, -27, 15, -1] : ℝ^[4]).get j = _
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofVector]
  fin_cases j <;> rfl

/-! ### The closed forms of the right sides -/

/-- The closed form of the right side of `first4`.
Proof: routine (`Stencil.applyAt_eq`, the data evaluated). -/
theorem Compact.first4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ 2).rhs.applyAt f x h =
      3 / 2 * (f (x + h) - f (x - h)) / (2 * h) := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_two]
  field_simp
  simp only [← sub_eq_add_neg]
  ring

/-- The closed form of the right side of `first6`.
Proof: routine. -/
theorem Compact.first6_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).rhs.applyAt f x h =
      14 / 9 * (f (x + h) - f (x - h)) / (2 * h) +
        1 / 9 * (f (x + 2 * h) - f (x - 2 * h)) / (4 * h) := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_four]
  field_simp
  simp only [← sub_eq_add_neg]
  ring

/-- The closed form of the right side of `second4`.
Proof: routine. -/
theorem Compact.second4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).rhs.applyAt f x h =
      6 / 5 * (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_three]
  field_simp
  simp only [← sub_eq_add_neg]
  ring

/-- The closed form of the right side of `Closure.first3`.
Proof: routine. -/
theorem Compact.Closure.first3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (_hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (-5 / 2 * f x + 2 * f (x + h) + 1 / 2 * f (x + 2 * h)) / h := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_four]

/-- The closed form of the right side of `Closure.second3`.
Proof: routine. -/
theorem Compact.Closure.second3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (13 * f x - 27 * f (x + h) + 15 * f (x + 2 * h) - f (x + 3 * h)) / h ^ 2 := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_four]
  field_simp
  simp only [← sub_eq_add_neg]

/-! ### Exactness on polynomials -/

/-- The interior equation of `first4` is exact on polynomials of degree `≤ 4`, the residual
written out.
Proof: routine (`Theory.FinDiff.Compact.first4_residual_poly`, the data and `Stencil.applyAt_eq`). -/
theorem Compact.first4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ 2).α *
          iteratedDeriv (Compact.first4 : Compact ℝ 2).rhs.derivative (fun y => p.eval y) (x - h) +
        iteratedDeriv (Compact.first4 : Compact ℝ 2).rhs.derivative (fun y => p.eval y) x +
        (Compact.first4 : Compact ℝ 2).α *
          iteratedDeriv (Compact.first4 : Compact ℝ 2).rhs.derivative (fun y => p.eval y) (x + h) -
      (Compact.first4 : Compact ℝ 2).rhs.applyAt (fun y => p.eval y) x h = 0 := by
  have h0 := Theory.FinDiff.Compact.first4_residual_poly p hp x h hh
  unfold Theory.FinDiff.Compact.residual at h0
  show _ - Impl.FinDiff.Stencil.applyAt _ _ x h = 0
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_two] using h0

/-- The interior equation of `first6` is exact on polynomials of degree `≤ 6`, the residual
written out.
Proof: routine. -/
theorem Compact.first6_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 6) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).α *
          iteratedDeriv (Compact.first6 : Compact ℝ 4).rhs.derivative (fun y => p.eval y) (x - h) +
        iteratedDeriv (Compact.first6 : Compact ℝ 4).rhs.derivative (fun y => p.eval y) x +
        (Compact.first6 : Compact ℝ 4).α *
          iteratedDeriv (Compact.first6 : Compact ℝ 4).rhs.derivative (fun y => p.eval y) (x + h) -
      (Compact.first6 : Compact ℝ 4).rhs.applyAt (fun y => p.eval y) x h = 0 := by
  have h0 := Theory.FinDiff.Compact.first6_residual_poly p hp x h hh
  unfold Theory.FinDiff.Compact.residual at h0
  show _ - Impl.FinDiff.Stencil.applyAt _ _ x h = 0
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_four] using h0

/-- The interior equation of `second4` is exact on polynomials of degree `≤ 5`, the residual
written out.
Proof: routine. -/
theorem Compact.second4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).α *
          iteratedDeriv (Compact.second4 : Compact ℝ 3).rhs.derivative (fun y => p.eval y) (x - h) +
        iteratedDeriv (Compact.second4 : Compact ℝ 3).rhs.derivative (fun y => p.eval y) x +
        (Compact.second4 : Compact ℝ 3).α *
          iteratedDeriv (Compact.second4 : Compact ℝ 3).rhs.derivative (fun y => p.eval y) (x + h) -
      (Compact.second4 : Compact ℝ 3).rhs.applyAt (fun y => p.eval y) x h = 0 := by
  have h0 := Theory.FinDiff.Compact.second4_residual_poly p hp x h hh
  unfold Theory.FinDiff.Compact.residual at h0
  show _ - Impl.FinDiff.Stencil.applyAt _ _ x h = 0
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_three] using h0

/-- The closure of the first derivative is exact on polynomials of degree `≤ 3`, the residual
written out.
Proof: routine. -/
theorem Compact.Closure.first3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) (x h : ℝ)
    (hh : h ≠ 0) :
    iteratedDeriv (Compact.Closure.first3 : Compact.Closure ℝ).rhs.derivative
          (fun y => p.eval y) x +
        (Compact.Closure.first3 : Compact.Closure ℝ).α₀ *
          iteratedDeriv (Compact.Closure.first3 : Compact.Closure ℝ).rhs.derivative
            (fun y => p.eval y) (x + h) -
      (Compact.Closure.first3 : Compact.Closure ℝ).rhs.applyAt (fun y => p.eval y) x h = 0 := by
  have h0 := Theory.FinDiff.Compact.first3_closureResidual_poly p hp x h hh
  unfold Theory.FinDiff.Compact.closureResidual at h0
  show _ - Impl.FinDiff.Stencil.applyAt _ _ x h = 0
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_four] using h0

/-- The closure of the second derivative is exact on polynomials of degree `≤ 3`, the residual
written out.
Proof: routine. -/
theorem Compact.Closure.second3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    iteratedDeriv (Compact.Closure.second3 : Compact.Closure ℝ).rhs.derivative
          (fun y => p.eval y) x +
        (Compact.Closure.second3 : Compact.Closure ℝ).α₀ *
          iteratedDeriv (Compact.Closure.second3 : Compact.Closure ℝ).rhs.derivative
            (fun y => p.eval y) (x + h) -
      (Compact.Closure.second3 : Compact.Closure ℝ).rhs.applyAt (fun y => p.eval y) x h = 0 := by
  have h0 := Theory.FinDiff.Compact.second3_closureResidual_poly p hp x h hh
  unfold Theory.FinDiff.Compact.closureResidual at h0
  show _ - Impl.FinDiff.Stencil.applyAt _ _ x h = 0
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_four] using h0

/-! ### The Taylor bounds -/

/-- The Taylor bound of `first4` with the residual written out, `C = 1 / 30`.
Proof: routine (`Theory.FinDiff.Compact.first4_residual_bound`, `Stencil.applyAt_eq`). -/
theorem Compact.first4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 6 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 5 f y| ≤ M) →
      |(Compact.first4 : Compact ℝ 2).α * iteratedDeriv (Compact.first4 : Compact ℝ 2).rhs.derivative f (x - h) +
          iteratedDeriv (Compact.first4 : Compact ℝ 2).rhs.derivative f x +
          (Compact.first4 : Compact ℝ 2).α * iteratedDeriv (Compact.first4 : Compact ℝ 2).rhs.derivative f (x + h) -
        (Compact.first4 : Compact ℝ 2).rhs.applyAt f x h| ≤ C * h ^ 4 * M := by
  refine ⟨1 / 30, fun f hf x h M hh hM => ?_⟩
  have h0 := Theory.FinDiff.Compact.first4_residual_bound f (hf.of_le (by norm_num)) x h M hh
    (fun y hy => hM y (by linarith))
  unfold Theory.FinDiff.Compact.residual at h0
  show |_ - Impl.FinDiff.Stencil.applyAt _ f x h| ≤ _
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_two] using h0

/-- The Taylor bound of `first6` with the residual written out, `C = 1 / 378`.
Proof: routine (`Theory.FinDiff.Compact.first6_residual_bound`, `Stencil.applyAt_eq`). -/
theorem Compact.first6_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 8 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 7 f y| ≤ M) →
      |(Compact.first6 : Compact ℝ 4).α * iteratedDeriv (Compact.first6 : Compact ℝ 4).rhs.derivative f (x - h) +
          iteratedDeriv (Compact.first6 : Compact ℝ 4).rhs.derivative f x +
          (Compact.first6 : Compact ℝ 4).α * iteratedDeriv (Compact.first6 : Compact ℝ 4).rhs.derivative f (x + h) -
        (Compact.first6 : Compact ℝ 4).rhs.applyAt f x h| ≤ C * h ^ 6 * M := by
  refine ⟨1 / 378, fun f hf x h M hh hM => ?_⟩
  have h0 := Theory.FinDiff.Compact.first6_residual_bound f (hf.of_le (by norm_num)) x h M hh
    (fun y hy => hM y (by linarith))
  unfold Theory.FinDiff.Compact.residual at h0
  show |_ - Impl.FinDiff.Stencil.applyAt _ f x h| ≤ _
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_four] using h0

/-- The Taylor bound of `second4` with the residual written out, `C = 7 / 600`.
Proof: routine (`Theory.FinDiff.Compact.second4_residual_bound`, `Stencil.applyAt_eq`). -/
theorem Compact.second4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 7 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 6 f y| ≤ M) →
      |(Compact.second4 : Compact ℝ 3).α * iteratedDeriv (Compact.second4 : Compact ℝ 3).rhs.derivative f (x - h) +
          iteratedDeriv (Compact.second4 : Compact ℝ 3).rhs.derivative f x +
          (Compact.second4 : Compact ℝ 3).α * iteratedDeriv (Compact.second4 : Compact ℝ 3).rhs.derivative f (x + h) -
        (Compact.second4 : Compact ℝ 3).rhs.applyAt f x h| ≤ C * h ^ 4 * M := by
  refine ⟨7 / 600, fun f hf x h M hh hM => ?_⟩
  have h0 := Theory.FinDiff.Compact.second4_residual_bound f (hf.of_le (by norm_num)) x h M hh
    (fun y hy => hM y (by linarith))
  unfold Theory.FinDiff.Compact.residual at h0
  show |_ - Impl.FinDiff.Stencil.applyAt _ f x h| ≤ _
  rw [Stencil.applyAt_eq]
  simpa [Fin.sum_univ_three] using h0

end SciLean.Spec.FinDiff
