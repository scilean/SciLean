module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.Givens
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: Givens rotations at `ℝ`

`givens_spec`: the rotation `(c, s) = givens a b` satisfies `c² + s² = 1`, `c a + s b = √(a² + b²)`
and `-s a + c b = 0`. For `m = max (|a|, |b|) > 0` the scaled radius is
`m √((a / m)² + (b / m)²) = √(a² + b²)` (`scaled_radius`), which is positive; then `c = a / r`,
`s = b / r` give the three equations by field algebra. For `a = b = 0` the result is `(1, 0)`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Impl.LinearAlgebra

/-- For `m > 0`, `m √((a / m)² + (b / m)²) = √(a² + b²)`: the scaling does not change the radius.
Proof: routine (`m = √(m²)` and `Real.sqrt_mul_self`). -/
theorem scaled_radius (a b m : ℝ) (hm : 0 < m) :
    m * Real.sqrt ((a / m) * (a / m) + (b / m) * (b / m)) = Real.sqrt (a ^ 2 + b ^ 2) := by
  have h : m * m * ((a / m) * (a / m) + (b / m) * (b / m)) = a ^ 2 + b ^ 2 := by
    field_simp
  rw [← h, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hm.le]

/-- A rotation by the radius `r > 0` with `r² = a² + b²`: `(a / r, b / r)` satisfies the three
equations of `givens_spec`.
Proof: routine (field algebra). -/
theorem rotation_of_radius (a b r : ℝ) (hr : 0 < r) (h : r ^ 2 = a ^ 2 + b ^ 2) :
    (a / r) ^ 2 + (b / r) ^ 2 = 1 ∧ (a / r) * a + (b / r) * b = r ∧
      -(b / r) * a + (a / r) * b = 0 := by
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    ring

/-- `givens a b` at `ℝ` is a rotation that maps `(a, b)` to `(√(a² + b²), 0)`.
Proof: routine (`m = max |a| |b|`; if `m = 0` then `a = b = 0`; otherwise `r = √(a² + b²) > 0`
by `scaled_radius`, and `rotation_of_radius`). -/
theorem givens_spec (a b : ℝ) :
    (givens a b).1 ^ 2 + (givens a b).2 ^ 2 = 1 ∧
      (givens a b).1 * a + (givens a b).2 * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -(givens a b).2 * a + (givens a b).1 * b = 0 := by
  unfold givens
  simp only [rmax_real, rabs_real, req_real]
  by_cases hm : max |a| |b| = 0
  · have ha : a = 0 := abs_nonpos_iff.mp (hm ▸ le_max_left _ _)
    have hb : b = 0 := abs_nonpos_iff.mp (hm ▸ le_max_right _ _)
    simp [ha, hb]
  · have hpos : 0 < max |a| |b| := lt_of_le_of_ne (le_trans (abs_nonneg a) (le_max_left _ _))
      (Ne.symm hm)
    have hr : max |a| |b| * NumLean.ROps.sqrt ((a / max |a| |b|) * (a / max |a| |b|) +
        (b / max |a| |b|) * (b / max |a| |b|)) = Real.sqrt (a ^ 2 + b ^ 2) :=
      scaled_radius a b _ hpos
    have hab : 0 < a ^ 2 + b ^ 2 := by
      rcases lt_or_ge 0 (a ^ 2 + b ^ 2) with h | h
      · exact h
      · exfalso
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        simp [ha, hb] at hm
    have hrpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab
    simp only [hm, decide_false, Bool.false_eq_true, ite_false, hr]
    exact rotation_of_radius a b _ hrpos (Real.sq_sqrt hab.le)

end SciLeanReborn.Spec.LinearAlgebra
