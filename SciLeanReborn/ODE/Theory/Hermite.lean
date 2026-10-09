module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Theory: the cubic Hermite interpolant

The cubic `hermite a b ya yb da db` with values `ya`, `yb` and derivatives `da`, `db` at `a`, `b`,
in the basis `hermite00, hermite01, hermite10, hermite11` of the unit interval. It is the dense
output of the ODE solvers. Everything is over a real normed space `E`. Mathlib only: no NumLean.

* `hermite00`, `hermite01`, `hermite10`, `hermite11`: the basis on `[0, 1]`.
* `hermite`: the interpolant on `[a, b]`.
* `hermite_left`, `hermite_right`: the values at `a` and `b`.
* `hasDerivAt_hermite_left`, `hasDerivAt_hermite_right`: the derivatives at `a` and `b`.
* `apply_hermite`: continuous linear functionals commute with `hermite`.
* `hermite00_add_hermite01`, `hermite00_nonneg`, `hermite01_nonneg`, `abs_hermite10_le`,
  `abs_hermite11_le`: the bounds on the basis.
* `norm_hermite_sub_hermite_le`: the bound for the difference of two interpolants (perturbed data).
* `sub_sq_mul_sub_sq_le`: `(t − a)² (b − t)² ≤ (b − a)⁴ / 16` on `[a, b]`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.ODE

/-- The Hermite basis function for the value at `0`: `(1 + 2 s) (1 − s)²`. Proof: n/a (definition). -/
def hermite00 (s : ℝ) : ℝ := (1 + 2 * s) * (1 - s) ^ 2

/-- The Hermite basis function for the value at `1`: `s² (3 − 2 s)`. Proof: n/a (definition). -/
def hermite01 (s : ℝ) : ℝ := s ^ 2 * (3 - 2 * s)

/-- The Hermite basis function for the derivative at `0`: `s (1 − s)²`. Proof: n/a (definition). -/
def hermite10 (s : ℝ) : ℝ := s * (1 - s) ^ 2

/-- The Hermite basis function for the derivative at `1`: `s² (s − 1)`. Proof: n/a (definition). -/
def hermite11 (s : ℝ) : ℝ := s ^ 2 * (s - 1)

/-- The cubic on `[a, b]` with values `ya`, `yb` and derivatives `da`, `db` at `a`, `b`, written in
the Hermite basis of `s = (t − a) / (b − a)`. Proof: n/a (definition). -/
noncomputable def hermite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (ya yb da db : E) (t : ℝ) : E :=
  let h := b - a
  let s := (t - a) / h
  hermite00 s • ya + hermite01 s • yb + (h * hermite10 s) • da + (h * hermite11 s) • db

section Basis

/-- The basis functions of the values sum to one. Proof: routine (`ring`). -/
theorem hermite00_add_hermite01 (s : ℝ) : hermite00 s + hermite01 s = 1 := by
  unfold hermite00 hermite01; ring

/-- `hermite00` is nonnegative on `[0, 1]`. Proof: routine (product of nonnegatives). -/
theorem hermite00_nonneg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hermite00 s := by
  unfold hermite00
  exact mul_nonneg (by linarith [hs.1]) (sq_nonneg _)

/-- `hermite01` is nonnegative on `[0, 1]`. Proof: routine (product of nonnegatives). -/
theorem hermite01_nonneg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hermite01 s := by
  unfold hermite01
  exact mul_nonneg (sq_nonneg _) (by linarith [hs.2])

/-- `|hermite10| ≤ 4 / 27` on `[0, 1]`. Proof: routine (`4 − 27 s (1 − s)² = (1 − 3 s)² (4 − 3 s)`). -/
theorem abs_hermite10_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |hermite10 s| ≤ 4 / 27 := by
  obtain ⟨h0, h1⟩ := hs
  have hnn : 0 ≤ hermite10 s := mul_nonneg h0 (sq_nonneg _)
  rw [abs_of_nonneg hnn]
  unfold hermite10
  nlinarith [mul_nonneg (sq_nonneg (1 - 3 * s)) (show (0 : ℝ) ≤ 4 - 3 * s by linarith)]

/-- `|hermite11| ≤ 4 / 27` on `[0, 1]`. Proof: routine (`4 − 27 s² (1 − s) = (2 − 3 s)² (1 + 3 s)`). -/
theorem abs_hermite11_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |hermite11 s| ≤ 4 / 27 := by
  obtain ⟨h0, h1⟩ := hs
  have hnn : hermite11 s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  rw [abs_of_nonpos hnn]
  unfold hermite11
  nlinarith [mul_nonneg (sq_nonneg (2 - 3 * s)) (show (0 : ℝ) ≤ 1 + 3 * s by linarith)]

end Basis

section Interpolant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interpolant takes the value `ya` at `a`. Proof: routine (`s = 0`, unfold and simplify). -/
theorem hermite_left {a b : ℝ} (_hab : a ≠ b) (ya yb da db : E) :
    hermite a b ya yb da db a = ya := by
  simp [hermite, hermite00, hermite01, hermite10, hermite11]

/-- The interpolant takes the value `yb` at `b`. Proof: routine (`s = 1`, unfold and simplify). -/
theorem hermite_right {a b : ℝ} (hab : a ≠ b) (ya yb da db : E) :
    hermite a b ya yb da db b = yb := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [hermite, hermite00, hermite01, hermite10, hermite11, div_self h]
  norm_num

/-- The derivative of `hermite00`. Proof: routine (product and power rules). -/
private theorem hasDerivAt_hermite00 (s : ℝ) :
    HasDerivAt hermite00 (2 * (1 - s) ^ 2 - 2 * (1 + 2 * s) * (1 - s)) s := by
  have := (((hasDerivAt_id s).const_mul 2).const_add 1).mul
    (((hasDerivAt_id s).const_sub 1).fun_pow 2)
  convert this using 1
  · ext x; simp [hermite00]
  · simp; ring

/-- The derivative of `hermite01`. Proof: routine (product and power rules). -/
private theorem hasDerivAt_hermite01 (s : ℝ) :
    HasDerivAt hermite01 (6 * s - 6 * s ^ 2) s := by
  have := ((hasDerivAt_id s).fun_pow 2).mul (((hasDerivAt_id s).const_mul 2).const_sub 3)
  convert this using 1
  · ext x; simp [hermite01]
  · simp; ring

/-- The derivative of `hermite10`. Proof: routine (product and power rules). -/
private theorem hasDerivAt_hermite10 (s : ℝ) :
    HasDerivAt hermite10 ((1 - s) ^ 2 - 2 * s * (1 - s)) s := by
  have := (hasDerivAt_id s).mul (((hasDerivAt_id s).const_sub 1).fun_pow 2)
  convert this using 1
  · ext x; simp [hermite10]
  · simp; ring

/-- The derivative of `hermite11`. Proof: routine (product and power rules). -/
private theorem hasDerivAt_hermite11 (s : ℝ) :
    HasDerivAt hermite11 (3 * s ^ 2 - 2 * s) s := by
  have := ((hasDerivAt_id s).fun_pow 2).mul ((hasDerivAt_id s).sub_const 1)
  convert this using 1
  · ext x; simp [hermite11]
  · simp; ring

/-- The derivative of the interpolant at `t`, in terms of the derivatives of the basis.
Proof: routine (chain rule through `s = (t − a) / (b − a)`). -/
private theorem hasDerivAt_hermite_aux {a b : ℝ} (ya yb da db : E) (t : ℝ) :
    HasDerivAt (hermite a b ya yb da db)
      ((((2 * (1 - (t - a) / (b - a)) ^ 2 - 2 * (1 + 2 * ((t - a) / (b - a))) *
            (1 - (t - a) / (b - a))) * (1 / (b - a))) • ya) +
        (((6 * ((t - a) / (b - a)) - 6 * ((t - a) / (b - a)) ^ 2) * (1 / (b - a))) • yb) +
        (((b - a) * (((1 - (t - a) / (b - a)) ^ 2 - 2 * ((t - a) / (b - a)) *
            (1 - (t - a) / (b - a))) * (1 / (b - a)))) • da) +
        (((b - a) * ((3 * ((t - a) / (b - a)) ^ 2 - 2 * ((t - a) / (b - a))) *
            (1 / (b - a)))) • db)) t := by
  have hs : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have h00 := (hasDerivAt_hermite00 ((t - a) / (b - a))).comp t hs
  have h01 := (hasDerivAt_hermite01 ((t - a) / (b - a))).comp t hs
  have h10 := ((hasDerivAt_hermite10 ((t - a) / (b - a))).comp t hs).const_mul (b - a)
  have h11 := ((hasDerivAt_hermite11 ((t - a) / (b - a))).comp t hs).const_mul (b - a)
  exact ((h00.smul_const ya).add (h01.smul_const yb)).add (h10.smul_const da) |>.add
    (h11.smul_const db)

/-- The interpolant has derivative `da` at `a`. Proof: routine (differentiate the basis, `s = 0`). -/
theorem hasDerivAt_hermite_left {a b : ℝ} (hab : a ≠ b) (ya yb da db : E) :
    HasDerivAt (hermite a b ya yb da db) da a := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  convert hasDerivAt_hermite_aux ya yb da db a using 1
  simp [mul_inv_cancel₀ h]

/-- The interpolant has derivative `db` at `b`. Proof: routine (differentiate the basis, `s = 1`). -/
theorem hasDerivAt_hermite_right {a b : ℝ} (hab : a ≠ b) (ya yb da db : E) :
    HasDerivAt (hermite a b ya yb da db) db b := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  convert hasDerivAt_hermite_aux ya yb da db b using 1
  · simp [div_self h]
    norm_num
    exact (mul_inv_cancel₀ h ▸ (one_smul ℝ db)).symm

/-- A continuous linear functional commutes with `hermite`. Proof: routine (linearity). -/
theorem apply_hermite (φ : E →L[ℝ] ℝ) (a b : ℝ) (ya yb da db : E) (t : ℝ) :
    φ (hermite a b ya yb da db t) = hermite a b (φ ya) (φ yb) (φ da) (φ db) t := by
  simp [hermite]

/-- `hermite` is affine in the data: the difference of two interpolants is the interpolant of the
differences. Proof: routine (`smul_sub` and `ring`-style regrouping). -/
theorem hermite_sub_hermite (a b : ℝ) (xa xb dxa dxb ya yb da db : E) (t : ℝ) :
    hermite a b xa xb dxa dxb t - hermite a b ya yb da db t =
      hermite a b (xa - ya) (xb - yb) (dxa - da) (dxb - db) t := by
  simp only [hermite, smul_sub]
  abel

/-- For `a < b` and `t ∈ [a, b]` the interpolants of two data sets differ by at most the larger
value error plus `(b − a) * 4 / 27` times the sum of the derivative errors. Proof: routine (the
difference is the interpolant of the differences, the triangle inequality, and
`hermite00_add_hermite01 = 1`, `|hermite10|, |hermite11| ≤ 4 / 27`). -/
theorem norm_hermite_sub_hermite_le {a b : ℝ} (hab : a < b) (xa xb dxa dxb ya yb da db : E)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖hermite a b xa xb dxa dxb t - hermite a b ya yb da db t‖ ≤
      max ‖xa - ya‖ ‖xb - yb‖ + (b - a) * (4 / 27) * (‖dxa - da‖ + ‖dxb - db‖) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  set s := (t - a) / (b - a) with hsdef
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [ht.1]) hpos.le, ?_⟩
    rw [hsdef, div_le_one hpos]; linarith [ht.2]
  rw [hermite_sub_hermite]
  have h00 := hermite00_nonneg hs
  have h01 := hermite01_nonneg hs
  have h10 := abs_hermite10_le hs
  have h11 := abs_hermite11_le hs
  have hsum := hermite00_add_hermite01 s
  set M := max ‖xa - ya‖ ‖xb - yb‖ with hM
  have hMa : ‖xa - ya‖ ≤ M := le_max_left _ _
  have hMb : ‖xb - yb‖ ≤ M := le_max_right _ _
  have n1 : ‖hermite00 s • (xa - ya)‖ ≤ hermite00 s * M := by
    rw [norm_smul, Real.norm_of_nonneg h00]
    exact mul_le_mul_of_nonneg_left hMa h00
  have n2 : ‖hermite01 s • (xb - yb)‖ ≤ hermite01 s * M := by
    rw [norm_smul, Real.norm_of_nonneg h01]
    exact mul_le_mul_of_nonneg_left hMb h01
  have n3 : ‖((b - a) * hermite10 s) • (dxa - da)‖ ≤ (b - a) * (4 / 27) * ‖dxa - da‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 hpos.le) (norm_nonneg _)
  have n4 : ‖((b - a) * hermite11 s) • (dxb - db)‖ ≤ (b - a) * (4 / 27) * ‖dxb - db‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 hpos.le) (norm_nonneg _)
  have key : ‖hermite a b (xa - ya) (xb - yb) (dxa - da) (dxb - db) t‖ ≤
      ‖hermite00 s • (xa - ya)‖ + ‖hermite01 s • (xb - yb)‖ +
        ‖((b - a) * hermite10 s) • (dxa - da)‖ + ‖((b - a) * hermite11 s) • (dxb - db)‖ := by
    simp only [hermite]
    set A := hermite00 s • (xa - ya)
    set B := hermite01 s • (xb - yb)
    set C := ((b - a) * hermite10 s) • (dxa - da)
    set D := ((b - a) * hermite11 s) • (dxb - db)
    calc ‖A + B + C + D‖ ≤ ‖A + B + C‖ + ‖D‖ := norm_add_le _ _
      _ ≤ ‖A + B‖ + ‖C‖ + ‖D‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by gcongr; exact norm_add_le _ _
  have hMM : hermite00 s * M + hermite01 s * M = M := by rw [← add_mul, hsum, one_mul]
  have hd : (b - a) * (4 / 27) * (‖dxa - da‖ + ‖dxb - db‖) =
      (b - a) * (4 / 27) * ‖dxa - da‖ + (b - a) * (4 / 27) * ‖dxb - db‖ := by ring
  linarith

/-- For `t ∈ [a, b]`: `(t − a)² (b − t)² ≤ (b − a)⁴ / 16`. Proof: routine (`(t − a)(b − t) ≤
(b − a)² / 4` by AM–GM, both sides nonnegative, then square). -/
theorem sub_sq_mul_sub_sq_le {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    (t - a) ^ 2 * (b - t) ^ 2 ≤ (b - a) ^ 4 / 16 := by
  obtain ⟨h0, h1⟩ := ht
  have hnn : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith) (by linarith)
  have hle : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - a - b)]
  calc (t - a) ^ 2 * (b - t) ^ 2 = ((t - a) * (b - t)) ^ 2 := by ring
    _ ≤ ((b - a) ^ 2 / 4) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = (b - a) ^ 4 / 16 := by ring

end Interpolant

end SciLeanReborn.Theory.ODE
