/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.ComputeDegree
public import SciLean.Interpolation.Internal.Theory.Lagrange
public import SciLean.Quadrature.Internal.Theory.Seminorm

/-!
# Theory: the cubic Hermite interpolant

The cubic `hermite a b ya yb da db` with values `ya`, `yb` and derivatives `da`, `db` at `a`, `b`,
in the basis `hermite00, hermite01, hermite10, hermite11` of the unit interval. It is the dense
output of the ODE solvers. The definition and the lemmas that only use `+` and `•` (`hermite_left`,
`hermite_right`, `hermite_sub_hermite`, and `norm_hermite_sub_hermite_le` in a seminorm) are over a
real vector space `E`; the rest is over a real normed space. The bounds are in a seminorm `p` (the
remainder in a continuous one), so that they hold for a norm other than Mathlib's, such as the L2
`‖·‖₂` of a product; the norm itself is `normSeminorm ℝ E`. Mathlib only: no NumLean.

* `hermite00`, `hermite01`, `hermite10`, `hermite11`: the basis on `[0, 1]`.
* `hermite`: the interpolant on `[a, b]`.
* `hermite_left`, `hermite_right`: the values at `a` and `b`.
* `hasDerivAt_hermite_left`, `hasDerivAt_hermite_right`: the derivatives at `a` and `b`.
* `apply_hermite`: continuous linear functionals commute with `hermite`.
* `hermite00_add_hermite01`, `hermite00_nonneg`, `hermite01_nonneg`, `abs_hermite10_le`,
  `abs_hermite11_le`: the bounds on the basis.
* `norm_hermite_sub_hermite_le`: the bound for the difference of two interpolants (perturbed data),
  in a seminorm.
* `sub_sq_mul_sub_sq_le`: `(t − a)² (b − t)² ≤ (b − a)⁴ / 16` on `[a, b]`.
* `hermite_eq_eval`: the scalar interpolant is a polynomial of degree at most `3`.
* `exists_hermite_error_eq`: the remainder `g t − hermite … t = g⁗(ξ)/24 (t − a)² (t − b)²`.
* `norm_sub_hermite_le`, `norm_sub_hermite_le'`: the remainder in a continuous seminorm `p`,
  `≤ M/24 (t − a)² (b − t)²` and `≤ (b − a)⁴/384 M` for `p y⁗ ≤ M` on `[a, b]`.
* `norm_hermite_error_le`: the dense-output bound, perturbed data plus remainder (the shape of the
  base theorem `solve_eval_error_le`).

The interpolation error is proved by Cauchy's remainder, not by integrating the Peano kernel: the
kernel of the cubic Hermite remainder does not change sign, so both give the same bound, and this
route needs no integration. `F = g − hermite − K (τ − a)² (τ − b)²` vanishes at `a < t < b`; its
derivative within `[a, b]` vanishes at `a`, `b` (double zeros) and, by Rolle, at some
`c₁ ∈ (a, t)`, `c₂ ∈ (t, b)`. The generalized Rolle theorem
`Theory.Interp.exists_iteratedDeriv_eq_zero_of_zeros` with `k = 3` on `derivWithin F [a, b]` gives
`F⁗(ξ) = 0`, and `hermite⁗ = 0`, `((τ − a)² (τ − b)²)⁗ = 24` give `K = g⁗(ξ)/24`. The vector form
applies this to `φ ∘ y` for a functional `φ` with `φ e = p e` on the error `e` and `|φ| ≤ p`
(Hahn–Banach, `Theory.Quad.exists_dual_le_seminorm`), as `Theory.Interp.norm_sub_lagrangeVec_le`
does with a norming functional. The Interpolation and Quadrature Theory modules imported for this
are Mathlib only.
-/

@[expose] public section

namespace SciLean.Theory.ODE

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
noncomputable def hermite {E : Type*} [AddCommGroup E] [Module ℝ E]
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

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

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

/-- `hermite` is affine in the data: the difference of two interpolants is the interpolant of the
differences. Proof: routine (`smul_sub` and `ring`-style regrouping). -/
theorem hermite_sub_hermite (a b : ℝ) (xa xb dxa dxb ya yb da db : E) (t : ℝ) :
    hermite a b xa xb dxa dxb t - hermite a b ya yb da db t =
      hermite a b (xa - ya) (xb - yb) (dxa - da) (dxb - db) t := by
  simp only [hermite, smul_sub]
  abel

/-- For `a < b` and `t ∈ [a, b]` the interpolants of two data sets differ, in a seminorm `p`, by
at most the larger value error plus `(b − a) * 4 / 27` times the sum of the derivative errors.
Proof: routine (the difference is the interpolant of the differences, the triangle inequality, and
`hermite00_add_hermite01 = 1`, `|hermite10|, |hermite11| ≤ 4 / 27`). -/
theorem norm_hermite_sub_hermite_le (p : Seminorm ℝ E) {a b : ℝ} (hab : a < b)
    (xa xb dxa dxb ya yb da db : E) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    p (hermite a b xa xb dxa dxb t - hermite a b ya yb da db t) ≤
      max (p (xa - ya)) (p (xb - yb)) + (b - a) * (4 / 27) * (p (dxa - da) + p (dxb - db)) := by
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
  set M := max (p (xa - ya)) (p (xb - yb)) with hM
  have hMa : p (xa - ya) ≤ M := le_max_left _ _
  have hMb : p (xb - yb) ≤ M := le_max_right _ _
  have n1 : p (hermite00 s • (xa - ya)) ≤ hermite00 s * M := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg h00]
    exact mul_le_mul_of_nonneg_left hMa h00
  have n2 : p (hermite01 s • (xb - yb)) ≤ hermite01 s * M := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg h01]
    exact mul_le_mul_of_nonneg_left hMb h01
  have n3 : p (((b - a) * hermite10 s) • (dxa - da)) ≤ (b - a) * (4 / 27) * p (dxa - da) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 hpos.le) (apply_nonneg _ _)
  have n4 : p (((b - a) * hermite11 s) • (dxb - db)) ≤ (b - a) * (4 / 27) * p (dxb - db) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 hpos.le) (apply_nonneg _ _)
  have key : p (hermite a b (xa - ya) (xb - yb) (dxa - da) (dxb - db) t) ≤
      p (hermite00 s • (xa - ya)) + p (hermite01 s • (xb - yb)) +
        p (((b - a) * hermite10 s) • (dxa - da)) + p (((b - a) * hermite11 s) • (dxb - db)) := by
    simp only [hermite]
    set A := hermite00 s • (xa - ya)
    set B := hermite01 s • (xb - yb)
    set C := ((b - a) * hermite10 s) • (dxa - da)
    set D := ((b - a) * hermite11 s) • (dxb - db)
    calc p (A + B + C + D) ≤ p (A + B + C) + p D := map_add_le_add p _ _
      _ ≤ p (A + B) + p C + p D := by gcongr; exact map_add_le_add p _ _
      _ ≤ p A + p B + p C + p D := by gcongr; exact map_add_le_add p _ _
  have hMM : hermite00 s * M + hermite01 s * M = M := by rw [← add_mul, hsum, one_mul]
  have hd : (b - a) * (4 / 27) * (p (dxa - da) + p (dxb - db)) =
      (b - a) * (4 / 27) * p (dxa - da) + (b - a) * (4 / 27) * p (dxb - db) := by ring
  linarith

end Algebraic

section Interpolant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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

section Remainder

open Polynomial Set

/-- The scalar interpolant is the evaluation of a polynomial of degree at most `3`.
Proof: routine (the basis in `s = C (1 / (b − a)) * (X − C a)`; `compute_degree`, `ring`). -/
theorem hermite_eq_eval (a b ya yb da db : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ hermite a b ya yb da db = fun τ => p.eval τ := by
  set S : ℝ[X] := C (1 / (b - a)) * (X - C a)
  refine ⟨C ya * ((1 + 2 * S) * (1 - S) ^ 2) + C yb * (S ^ 2 * (3 - 2 * S)) +
    C ((b - a) * da) * (S * (1 - S) ^ 2) + C ((b - a) * db) * (S ^ 2 * (S - 1)), ?_, ?_⟩
  · simp only [S]; compute_degree
  · funext τ
    simp [S, hermite, hermite00, hermite01, hermite10, hermite11, div_eq_inv_mul]
    ring

/-- The derivative of the weight `(τ − a)² (τ − b)²`. Proof: routine (product and power rules). -/
private theorem hasDerivAt_weight (a b τ : ℝ) :
    HasDerivAt (fun τ : ℝ => (τ - a) ^ 2 * (τ - b) ^ 2)
      (2 * (τ - a) * (τ - b) ^ 2 + (τ - a) ^ 2 * (2 * (τ - b))) τ := by
  have := (((hasDerivAt_id' τ).sub_const a).fun_pow 2).fun_mul
    (((hasDerivAt_id' τ).sub_const b).fun_pow 2)
  convert this using 1
  simp

/-- Cauchy's form of the cubic Hermite remainder: for `g` of class `C⁴` on `[a, b]` with
derivatives `da`, `db` within `[a, b]` at the ends and `t ∈ [a, b]`, there is `ξ ∈ (a, b)` with
`g t − hermite a b (g a) (g b) da db t = g⁗(ξ)/24 · (t − a)² (t − b)²`.
Proof: planned (trivial at `t = a`, `t = b`; otherwise `F = g − hermite − K (τ − a)² (τ − b)²`
vanishes at `a < t < b`, `derivWithin F [a, b]` vanishes at `a`, `b` and by Rolle at
`c₁ ∈ (a, t)`, `c₂ ∈ (t, b)`; the generalized Rolle theorem with `k = 3` gives `F⁗(ξ) = 0`, and
`hermite⁗ = 0`, `((τ − a)² (τ − b)²)⁗ = 4! = 24`). -/
theorem exists_hermite_error_eq {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 4 g (Icc a b)) {da db : ℝ} (hda : HasDerivWithinAt g da (Icc a b) a)
    (hdb : HasDerivWithinAt g db (Icc a b) b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ ξ ∈ Ioo a b, g t - hermite a b (g a) (g b) da db t =
      iteratedDeriv 4 g ξ / 24 * ((t - a) ^ 2 * (t - b) ^ 2) := by
  have hne : a ≠ b := hab.ne
  rcases eq_or_ne t a with rfl | hta
  · exact ⟨(t + b) / 2, ⟨by linarith, by linarith⟩, by simp [hermite_left hne]⟩
  rcases eq_or_ne t b with rfl | htb
  · exact ⟨(a + t) / 2, ⟨by linarith, by linarith⟩, by simp [hermite_right hne]⟩
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
  have htb' : t < b := lt_of_le_of_ne ht.2 htb
  obtain ⟨p, hpdeg, hpH⟩ := hermite_eq_eval a b (g a) (g b) da db
  set Wp : ℝ[X] := (X - C a) ^ 2 * (X - C b) ^ 2 with hWp
  have hWe : ∀ τ, Wp.eval τ = (τ - a) ^ 2 * (τ - b) ^ 2 := fun τ => by simp [hWp]
  have hWt : Wp.eval t ≠ 0 := by
    rw [hWe]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hta)) (pow_ne_zero _ (sub_ne_zero.mpr htb))
  set K := (g t - p.eval t) / Wp.eval t with hK
  set F : ℝ → ℝ := fun τ => g τ - p.eval τ - K * Wp.eval τ with hF
  have hH : ∀ τ, hermite a b (g a) (g b) da db τ = p.eval τ := fun τ => by rw [hpH]
  -- the zeros of `F`
  have hFa : F a = 0 := by simp only [hF, ← hH, hermite_left hne, hWe]; ring
  have hFb : F b = 0 := by simp only [hF, ← hH, hermite_right hne, hWe]; ring
  have hFt : F t = 0 := by simp only [hF, hK]; field_simp; ring
  have hFc : ContDiffOn ℝ 4 F (Icc a b) :=
    (hg.sub (Interp.contDiff_eval p 4).contDiffOn).sub
      ((contDiff_const.mul (Interp.contDiff_eval Wp 4)).contDiffOn)
  -- the derivative of `F` within `[a, b]` vanishes at the ends
  have hW' : ∀ τ, HasDerivAt (fun τ => Wp.eval τ)
      (2 * (τ - a) * (τ - b) ^ 2 + (τ - a) ^ 2 * (2 * (τ - b))) τ := fun τ => by
    have : (fun τ => Wp.eval τ) = fun τ : ℝ => (τ - a) ^ 2 * (τ - b) ^ 2 := funext hWe
    rw [this]; exact hasDerivAt_weight a b τ
  have hp' : ∀ {τ d}, HasDerivAt (hermite a b (g a) (g b) da db) d τ →
      HasDerivAt (fun τ => p.eval τ) d τ := fun h => by rwa [hpH] at h
  have hFa' : HasDerivWithinAt F 0 (Icc a b) a := by
    have := (hda.sub (hp' (hasDerivAt_hermite_left hne (g a) (g b) da db)).hasDerivWithinAt).sub
      (((hW' a).const_mul K).hasDerivWithinAt)
    convert this using 1; simp
  have hFb' : HasDerivWithinAt F 0 (Icc a b) b := by
    have := (hdb.sub (hp' (hasDerivAt_hermite_right hne (g a) (g b) da db)).hasDerivWithinAt).sub
      (((hW' b).const_mul K).hasDerivWithinAt)
    convert this using 1; simp
  have hU := uniqueDiffOn_Icc hab
  set G := derivWithin F (Icc a b) with hG
  have hGa : G a = 0 := hFa'.derivWithin (hU a ⟨le_rfl, hab.le⟩)
  have hGb : G b = 0 := hFb'.derivWithin (hU b ⟨hab.le, le_rfl⟩)
  have hGint : ∀ c ∈ Ioo a b, G c = deriv F c := fun c hc =>
    derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)
  -- Rolle on `[a, t]` and `[t, b]`
  obtain ⟨c₁, hc₁, hc₁z⟩ := exists_deriv_eq_zero hat
    (hFc.continuousOn.mono (Icc_subset_Icc le_rfl htb'.le)) (hFa.trans hFt.symm)
  obtain ⟨c₂, hc₂, hc₂z⟩ := exists_deriv_eq_zero htb'
    (hFc.continuousOn.mono (Icc_subset_Icc hat.le le_rfl)) (hFt.trans hFb.symm)
  have hc₁ab : c₁ ∈ Ioo a b := ⟨hc₁.1, hc₁.2.trans htb'⟩
  have hc₂ab : c₂ ∈ Ioo a b := ⟨hat.trans hc₂.1, hc₂.2⟩
  -- the generalized Rolle theorem on `G`, with zeros `a < c₁ < c₂ < b`
  have hGc : ContDiffOn ℝ 3 G (Icc a b) := hFc.derivWithin hU (by norm_num)
  set v : Fin 4 → ℝ := ![a, c₁, c₂, b] with hv
  have hvm : StrictMono v := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact hc₁.1
    · exact hc₁.2.trans hc₂.1
    · exact hc₂.2
  have hva : ∀ i, v i ∈ Icc a b := by
    intro i; fin_cases i
    · exact ⟨le_rfl, hab.le⟩
    · exact Ioo_subset_Icc_self hc₁ab
    · exact Ioo_subset_Icc_self hc₂ab
    · exact ⟨hab.le, le_rfl⟩
  have hvz : ∀ i, G (v i) = 0 := by
    intro i; fin_cases i
    · exact hGa
    · simp only [hv]; exact (hGint c₁ hc₁ab).trans hc₁z
    · simp only [hv]; exact (hGint c₂ hc₂ab).trans hc₂z
    · exact hGb
  obtain ⟨ξ, hξ, hξz⟩ :=
    Interp.exists_iteratedDeriv_eq_zero_of_zeros (by norm_num) hGc hvm hva hvz
  have hξab : ξ ∈ Ioo a b := by simpa [hv] using hξ
  refine ⟨ξ, hξab, ?_⟩
  -- `G` is `deriv F` near `ξ`, so `G‴(ξ) = F⁗(ξ)`
  have hGF : iteratedDeriv 3 G ξ = iteratedDeriv 4 F ξ := by
    have hev : G =ᶠ[nhds ξ] deriv F :=
      Filter.eventually_of_mem (Ioo_mem_nhds hξab.1 hξab.2) hGint
    rw [iteratedDeriv_succ' (n := 3) (f := F)]
    exact Filter.EventuallyEq.iteratedDeriv_eq (f := G) (g := deriv F) 3 hev
  -- `F⁗(ξ) = g⁗(ξ) − 24 K`
  have hgξ : ContDiffAt ℝ 4 g ξ := hg.contDiffAt (Icc_mem_nhds hξab.1 hξab.2)
  have hpn : derivative^[4] p = 0 := iterate_derivative_eq_zero (by omega)
  have hWn : derivative^[4] Wp = C ((4 : ℕ).factorial : ℝ) := by
    refine Interp.iterate_derivative_monic (((monic_X_sub_C a).pow 2).mul
      ((monic_X_sub_C b).pow 2)) ?_
    rw [hWp, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) (pow_ne_zero _ (X_sub_C_ne_zero b)),
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
  have hFξ : iteratedDeriv 4 F ξ = iteratedDeriv 4 g ξ - K * 24 := by
    have e1 : F = (fun τ => g τ - p.eval τ) - fun τ => K * Wp.eval τ := rfl
    have e2 : (fun τ => g τ - p.eval τ) = g - fun τ => p.eval τ := rfl
    rw [e1, iteratedDeriv_sub (hgξ.sub (Interp.contDiff_eval p 4).contDiffAt)
      (contDiff_const.mul (Interp.contDiff_eval Wp 4)).contDiffAt, e2,
      iteratedDeriv_sub hgξ (Interp.contDiff_eval p 4).contDiffAt, iteratedDeriv_const_mul_field,
      Interp.iteratedDeriv_eval, Interp.iteratedDeriv_eval, hpn, hWn]
    simp [Nat.factorial]
  rw [hξz, hFξ] at hGF
  have hKv : K = iteratedDeriv 4 g ξ / 24 := by linarith
  rw [hH, ← hWe, ← hKv, hK]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cubic Hermite remainder in a continuous seminorm `p` (for example the norm, `normSeminorm`):
for `y` of class `C⁴` on `[a, b]` with derivatives `da`, `db` within `[a, b]` at the ends,
`p y⁗ ≤ M` on `[a, b]` and `t ∈ [a, b]`,
`p (y t − hermite a b (y a) (y b) da db t) ≤ M/24 · (t − a)² (b − t)²`.
Proof: routine (`exists_hermite_error_eq` for `φ ∘ y`, `φ` a functional with `φ e = p e` for the
error `e` and `|φ| ≤ p`, from `Theory.Quad.exists_dual_le_seminorm`; `apply_hermite`,
`(φ ∘ y)⁗ = φ (y⁗)`, and at the interior point `ξ` `iteratedDerivWithin` on `[a, b]` is
`iteratedDeriv`). -/
theorem norm_sub_hermite_le (p : Seminorm ℝ E) (hp : Continuous p) {y : ℝ → E} {a b : ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 4 y (Icc a b)) {da db : E}
    (hda : HasDerivWithinAt y da (Icc a b) a) (hdb : HasDerivWithinAt y db (Icc a b) b) {M : ℝ}
    (hM : ∀ s ∈ Icc a b, p (iteratedDerivWithin 4 y (Icc a b) s) ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    p (y t - hermite a b (y a) (y b) da db t) ≤ M / 24 * ((t - a) ^ 2 * (b - t) ^ 2) := by
  obtain ⟨φ, hφe, hφ⟩ :=
    Theory.Quad.exists_dual_le_seminorm p hp (y t - hermite a b (y a) (y b) da db t)
  have hg : ContDiffOn ℝ 4 (φ ∘ y) (Icc a b) := φ.contDiff.comp_contDiffOn hy
  obtain ⟨ξ, hξ, hξe⟩ := exists_hermite_error_eq hab hg
    (φ.hasFDerivAt.comp_hasDerivWithinAt a hda) (φ.hasFDerivAt.comp_hasDerivWithinAt b hdb) ht
  have hξy : ContDiffAt ℝ 4 y ξ := hy.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
  have hlhs : (φ ∘ y) t - hermite a b ((φ ∘ y) a) ((φ ∘ y) b) (φ da) (φ db) t =
      p (y t - hermite a b (y a) (y b) da db t) := by
    rw [← hφe, map_sub, apply_hermite]
    rfl
  rw [← hlhs, hξe, Interp.iteratedDeriv_clm_comp φ hξy,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hξy (Ioo_subset_Icc_self hξ)]
  have hD : |φ (iteratedDerivWithin 4 y (Icc a b) ξ)| ≤ M :=
    (hφ _).trans (hM ξ (Ioo_subset_Icc_self hξ))
  have hW : (t - a) ^ 2 * (t - b) ^ 2 = (t - a) ^ 2 * (b - t) ^ 2 := by ring
  rw [hW]
  calc φ (iteratedDerivWithin 4 y (Icc a b) ξ) / 24 * ((t - a) ^ 2 * (b - t) ^ 2)
      ≤ |φ (iteratedDerivWithin 4 y (Icc a b) ξ)| / 24 * ((t - a) ^ 2 * (b - t) ^ 2) := by
        gcongr; exact le_abs_self _
    _ ≤ M / 24 * ((t - a) ^ 2 * (b - t) ^ 2) := by gcongr

/-- The cubic Hermite remainder in a continuous seminorm, uniformly on `[a, b]`:
`≤ (b − a)⁴/384 · M`.
Proof: routine (`norm_sub_hermite_le` and `sub_sq_mul_sub_sq_le`; `M ≥ 0` from the bound at `a`). -/
theorem norm_sub_hermite_le' (p : Seminorm ℝ E) (hp : Continuous p) {y : ℝ → E} {a b : ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 4 y (Icc a b)) {da db : E}
    (hda : HasDerivWithinAt y da (Icc a b) a) (hdb : HasDerivWithinAt y db (Icc a b) b) {M : ℝ}
    (hM : ∀ s ∈ Icc a b, p (iteratedDerivWithin 4 y (Icc a b) s) ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    p (y t - hermite a b (y a) (y b) da db t) ≤ (b - a) ^ 4 / 384 * M := by
  have hM0 : 0 ≤ M := (apply_nonneg _ _).trans (hM a ⟨le_rfl, hab.le⟩)
  calc p (y t - hermite a b (y a) (y b) da db t) ≤ M / 24 * ((t - a) ^ 2 * (b - t) ^ 2) :=
        norm_sub_hermite_le p hp hab hy hda hdb hM ht
    _ ≤ M / 24 * ((b - a) ^ 4 / 16) := by gcongr; exact sub_sq_mul_sub_sq_le ht
    _ = (b - a) ^ 4 / 384 * M := by ring

/-- The dense-output bound in a continuous seminorm `p`, in the shape of the base theorem
`solve_eval_error_le`: the interpolant of data `xa`, `xb`, `dxa`, `dxb` with
`p (dxa − da) ≤ L p (xa − y a)`, `p (dxb − db) ≤ L p (xb − y b)` is within
`max eₐ e_b + (b − a)(4/27) L (eₐ + e_b) + (b − a)⁴/384 M` of `y` on `[a, b]`, where
`eₐ = p (xa − y a)`, `e_b = p (xb − y b)`.
Proof: routine (triangle inequality through `hermite a b (y a) (y b) da db t`;
`norm_hermite_sub_hermite_le` for the data and `norm_sub_hermite_le'` for the remainder). -/
theorem norm_hermite_error_le (p : Seminorm ℝ E) (hp : Continuous p) {y : ℝ → E} {a b : ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 4 y (Icc a b)) {da db : E}
    (hda : HasDerivWithinAt y da (Icc a b) a) (hdb : HasDerivWithinAt y db (Icc a b) b) {M : ℝ}
    (hM : ∀ s ∈ Icc a b, p (iteratedDerivWithin 4 y (Icc a b) s) ≤ M) (xa xb dxa dxb : E) {L : ℝ}
    (hLa : p (dxa - da) ≤ L * p (xa - y a)) (hLb : p (dxb - db) ≤ L * p (xb - y b)) {t : ℝ}
    (ht : t ∈ Icc a b) :
    p (hermite a b xa xb dxa dxb t - y t) ≤
      max (p (xa - y a)) (p (xb - y b)) + (b - a) * (4 / 27) * L * (p (xa - y a) + p (xb - y b)) +
        (b - a) ^ 4 / 384 * M := by
  have h1 := norm_hermite_sub_hermite_le p hab xa xb dxa dxb (y a) (y b) da db ht
  have h2 := norm_sub_hermite_le' p hp hab hy hda hdb hM ht
  rw [← map_neg_eq_map, neg_sub] at h2
  have hc : 0 ≤ (b - a) * (4 / 27) := by nlinarith
  have h3 : (b - a) * (4 / 27) * (p (dxa - da) + p (dxb - db)) ≤
      (b - a) * (4 / 27) * L * (p (xa - y a) + p (xb - y b)) := by
    rw [mul_assoc _ L, mul_add L]
    exact mul_le_mul_of_nonneg_left (add_le_add hLa hLb) hc
  calc p (hermite a b xa xb dxa dxb t - y t)
      ≤ p (hermite a b xa xb dxa dxb t - hermite a b (y a) (y b) da db t) +
          p (hermite a b (y a) (y b) da db t - y t) := by
        rw [← sub_add_sub_cancel _ (hermite a b (y a) (y b) da db t)]; exact map_add_le_add p _ _
    _ ≤ _ := by linarith

end Remainder

end SciLean.Theory.ODE
