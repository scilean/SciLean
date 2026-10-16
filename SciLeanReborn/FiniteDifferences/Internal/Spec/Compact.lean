module

public import SciLeanReborn.FiniteDifferences.Compact
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils

/-!
# Spec: the data of the compact schemes at `ℝ`

* `Compact.first4_α`, …, `Compact.second4_closure`: the coupling, the derivative order, the
  offsets, the weights and the closure of the named schemes `first4`, `first6`, `second4`.
* `Compact.Closure.first3_α₀`, …: the same for the closures `first3` and `second3`.
* `Compact.first4_rhs_applyAt`, …, `Compact.Closure.second3_rhs_applyAt`: the closed forms of the
  right sides (the statements of `CompactSpec.lean`), through `Stencil.applyAt_eq`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff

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
  rw [Tensor.get_ofVector]
  fin_cases j <;> rfl

/-- The weights of `first6`. Proof: by computation. -/
@[simp] theorem Compact.first6_weights (j : Fin 4) :
    (Compact.first6 : Compact ℝ 4).rhs.weights.get j = ![-1 / 36, -7 / 9, 7 / 9, 1 / 36] j := by
  show (⊞[-1 / 36, -7 / 9, 7 / 9, 1 / 36] : ℝ^[4]).get j = _
  rw [Tensor.get_ofVector]
  fin_cases j <;> rfl

/-- The weights of `second4`. Proof: by computation. -/
@[simp] theorem Compact.second4_weights (j : Fin 3) :
    (Compact.second4 : Compact ℝ 3).rhs.weights.get j = ![6 / 5, -12 / 5, 6 / 5] j := by
  show (⊞[6 / 5, -12 / 5, 6 / 5] : ℝ^[3]).get j = _
  rw [Tensor.get_ofVector]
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
  rw [Tensor.get_ofVector]
  fin_cases j <;> rfl

/-- The weights of `Closure.second3`. Proof: by computation. -/
@[simp] theorem Compact.Closure.second3_weights (j : Fin 4) :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.weights.get j = ![13, -27, 15, -1] j := by
  show (⊞[13, -27, 15, -1] : ℝ^[4]).get j = _
  rw [Tensor.get_ofVector]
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
  try field_simp
  try simp only [← sub_eq_add_neg]
  try ring

/-- The closed form of the right side of `first6`.
Proof: routine. -/
theorem Compact.first6_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).rhs.applyAt f x h =
      14 / 9 * (f (x + h) - f (x - h)) / (2 * h) +
        1 / 9 * (f (x + 2 * h) - f (x - 2 * h)) / (4 * h) := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_four]
  try field_simp
  try simp only [← sub_eq_add_neg]
  try ring

/-- The closed form of the right side of `second4`.
Proof: routine. -/
theorem Compact.second4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).rhs.applyAt f x h =
      6 / 5 * (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_three]
  try field_simp
  try simp only [← sub_eq_add_neg]
  try ring

/-- The closed form of the right side of `Closure.first3`.
Proof: routine. -/
theorem Compact.Closure.first3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (_hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (-5 / 2 * f x + 2 * f (x + h) + 1 / 2 * f (x + 2 * h)) / h := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_four]
  try field_simp
  try simp only [← sub_eq_add_neg]
  try ring

/-- The closed form of the right side of `Closure.second3`.
Proof: routine. -/
theorem Compact.Closure.second3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (13 * f x - 27 * f (x + h) + 15 * f (x + 2 * h) - f (x + 3 * h)) / h ^ 2 := by
  show Impl.FinDiff.Stencil.applyAt _ f x h = _
  rw [Stencil.applyAt_eq]
  simp [Fin.sum_univ_four]
  try field_simp
  try simp only [← sub_eq_add_neg]
  try ring

end SciLeanReborn.Spec.FinDiff
