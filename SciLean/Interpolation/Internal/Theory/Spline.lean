/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Theory.Mesh
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Interpolation: cubic spline pieces in moment form

On `[a, b]` with `h = b - a`, `A = (b - t)/h`, `B = (t - a)/h`, the cubic with values `yₐ`, `y_b`
and
second derivatives `Mₐ`, `M_b` (the moments) at the ends is
`momentCubic a b yₐ y_b Mₐ M_b t = A • yₐ + B • y_b + (h²/6) • ((A³ − A) • Mₐ + (B³ − B) • M_b)`.
`splinePiece x y M i t` is this on the piece `[x i, x (i + 1)]`, and `splineEval` picks the piece of
`t` with `pieceIndex`. `SplineMomentEq` is the system that makes the first derivatives of
consecutive pieces agree (`splinePiece_deriv_eq_of_momentEq`), and `ClampedMomentEq` adds the two
end equations for prescribed end slopes. Values live in a real normed space `E`; Mathlib only, no
NumLean.

The derivatives are given in closed form: `momentCubic'` (first), `momentCubic''` (second,
`A • Mₐ + B • M_b`, equal to `Mₐ`, `M_b` at the ends) and the third `(M_b − Mₐ)/h`. The coefficients
of the monomial form are `momentCoef0` … `momentCoef3`.

`splineEval_contDiffOn`: under the moment equations the spline is `C²` on the span. On the span it
equals `splineTrunc`, the first piece plus `∑ₖ (t − xₖ)₊³ • κₖ` with the jumps
`κₖ = (Mₖ₊₁ − Mₖ)/(6 hₖ) − (Mₖ − Mₖ₋₁)/(6 hₖ₋₁)` (`splineJump`), because consecutive pieces differ
by `(t − xₖ)³ • κₖ` (`splinePiece_succ_sub`); the truncated cube is `C²`
(`contDiff_two_truncCube`).
-/

@[expose] public section

namespace SciLean.Theory.Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The moment-form cubic on `[a, b]`: values `ya`, `yb` and second derivatives `Ma`, `Mb` at the
ends. -/
noncomputable def momentCubic (a b : ℝ) (ya yb Ma Mb : E) (t : ℝ) : E :=
  ((b - t) / (b - a)) • ya + ((t - a) / (b - a)) • yb +
    ((b - a) ^ 2 / 6) • ((((b - t) / (b - a)) ^ 3 - (b - t) / (b - a)) • Ma +
      (((t - a) / (b - a)) ^ 3 - (t - a) / (b - a)) • Mb)

/-- The first derivative of `momentCubic`:
`(yb − ya)/h + (h/6) • ((3B² − 1) • Mb − (3A² − 1) • Ma)`. -/
noncomputable def momentCubic' (a b : ℝ) (ya yb Ma Mb : E) (t : ℝ) : E :=
  (1 / (b - a)) • (yb - ya) + ((b - a) / 6) • ((3 * ((t - a) / (b - a)) ^ 2 - 1) • Mb -
    (3 * ((b - t) / (b - a)) ^ 2 - 1) • Ma)

/-- The second derivative of `momentCubic`: `A • Ma + B • Mb`, which is linear in `t`. -/
noncomputable def momentCubic'' (a b : ℝ) (Ma Mb : E) (t : ℝ) : E :=
  ((b - t) / (b - a)) • Ma + ((t - a) / (b - a)) • Mb

/-- The constant coefficient of the monomial form of `momentCubic`. -/
noncomputable def momentCoef0 (a b : ℝ) (ya yb Ma Mb : E) : E :=
  (b / (b - a)) • ya - (a / (b - a)) • yb + (1 / (6 * (b - a))) • (b ^ 3 • Ma - a ^ 3 • Mb) -
    ((b - a) / 6) • (b • Ma - a • Mb)

/-- The linear coefficient of the monomial form of `momentCubic`. -/
noncomputable def momentCoef1 (a b : ℝ) (ya yb Ma Mb : E) : E :=
  (1 / (b - a)) • (yb - ya) + (1 / (2 * (b - a))) • (a ^ 2 • Mb - b ^ 2 • Ma) -
    ((b - a) / 6) • (Mb - Ma)

/-- The quadratic coefficient of the monomial form of `momentCubic`. -/
noncomputable def momentCoef2 (a b : ℝ) (Ma Mb : E) : E :=
  (1 / (2 * (b - a))) • (b • Ma - a • Mb)

/-- The cubic coefficient of the monomial form of `momentCubic`. -/
noncomputable def momentCoef3 (a b : ℝ) (Ma Mb : E) : E :=
  (1 / (6 * (b - a))) • (Mb - Ma)

variable {a b : ℝ} {ya yb Ma Mb : E} {t : ℝ}

/-- The cubic takes the value `ya` at `a`.
Proof: routine (`A = 1`, `B = 0`). -/
theorem momentCubic_left (hab : a < b) : momentCubic a b ya yb Ma Mb a = ya := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp [momentCubic, div_self h]

/-- The cubic takes the value `yb` at `b`.
Proof: routine (`A = 0`, `B = 1`). -/
theorem momentCubic_right (hab : a < b) : momentCubic a b ya yb Ma Mb b = yb := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp [momentCubic, div_self h]

/-- The monomial form of `momentCubic`.
Proof: routine (expand `A`, `B` in `t`; `match_scalars` and `field_simp`). -/
theorem momentCubic_eq_poly (hab : a < b) (t : ℝ) :
    momentCubic a b ya yb Ma Mb t = momentCoef0 a b ya yb Ma Mb + t • momentCoef1 a b ya yb Ma Mb +
      t ^ 2 • momentCoef2 a b Ma Mb + t ^ 3 • momentCoef3 a b Ma Mb := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold momentCubic momentCoef0 momentCoef1 momentCoef2 momentCoef3
  match_scalars <;> field_simp <;> ring

/-- The closed form of the first derivative.
Proof: routine (the chain and product rules on `A`, `B`, then `match_scalars`). -/
theorem hasDerivAt_momentCubic (hab : a < b) (t : ℝ) :
    HasDerivAt (momentCubic a b ya yb Ma Mb) (momentCubic' a b ya yb Ma Mb t) t := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hA : HasDerivAt (fun t : ℝ => (b - t) / (b - a)) (-1 / (b - a)) t :=
    ((hasDerivAt_id t).const_sub b).div_const _
  have hB : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  have key := ((hA.smul_const ya).add (hB.smul_const yb)).add
    ((((hA.pow 3).sub hA).smul_const Ma |>.add (((hB.pow 3).sub hB).smul_const Mb)).const_smul
      ((b - a) ^ 2 / 6))
  refine key.congr_deriv ?_
  unfold momentCubic'
  match_scalars <;> (try simp only [Nat.reduceSub]; field_simp) <;> ring

/-- The closed form of the second derivative.
Proof: routine (as `hasDerivAt_momentCubic`). -/
theorem hasDerivAt_momentCubic' (hab : a < b) (t : ℝ) :
    HasDerivAt (momentCubic' a b ya yb Ma Mb) (momentCubic'' a b Ma Mb t) t := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hA : HasDerivAt (fun t : ℝ => (b - t) / (b - a)) (-1 / (b - a)) t :=
    ((hasDerivAt_id t).const_sub b).div_const _
  have hB : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  have hB2 : HasDerivAt (fun t : ℝ => 3 * ((t - a) / (b - a)) ^ 2 - 1) _ t :=
    ((hB.pow 2).const_mul 3).sub_const 1
  have hA2 : HasDerivAt (fun t : ℝ => 3 * ((b - t) / (b - a)) ^ 2 - 1) _ t :=
    ((hA.pow 2).const_mul 3).sub_const 1
  have key := (((hB2.smul_const Mb).sub (hA2.smul_const Ma)).const_smul ((b - a) / 6)).const_add
    ((1 / (b - a)) • (yb - ya))
  refine key.congr_deriv ?_
  unfold momentCubic''
  match_scalars <;> (simp only [Nat.reduceSub]) <;> field_simp <;> ring

/-- The third derivative: `momentCubic''` is linear, with slope `(Mb − Ma)/h`.
Proof: routine. -/
theorem hasDerivAt_momentCubic'' (hab : a < b) (t : ℝ) :
    HasDerivAt (momentCubic'' a b Ma Mb) ((1 / (b - a)) • (Mb - Ma)) t := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hA : HasDerivAt (fun t : ℝ => (b - t) / (b - a)) (-1 / (b - a)) t :=
    ((hasDerivAt_id t).const_sub b).div_const _
  have hB : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  refine ((hA.smul_const Ma).add (hB.smul_const Mb)).congr_deriv ?_
  match_scalars <;> field_simp

/-- The second derivative is `Ma` at `a`. Proof: routine. -/
theorem momentCubic''_left (hab : a < b) : momentCubic'' a b Ma Mb a = Ma := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp [momentCubic'', div_self h]

/-- The second derivative is `Mb` at `b`. Proof: routine. -/
theorem momentCubic''_right (hab : a < b) : momentCubic'' a b Ma Mb b = Mb := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp [momentCubic'', div_self h]

/-- The first derivative at `a`: `(yb − ya)/h − (h/6) • (2 Ma + Mb)`. Proof: routine. -/
theorem momentCubic'_left (hab : a < b) : momentCubic' a b ya yb Ma Mb a =
    (1 / (b - a)) • (yb - ya) - ((b - a) / 6) • ((2 : ℝ) • Ma + Mb) := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold momentCubic'
  simp only [sub_self, zero_div, div_self h]
  module

/-- The first derivative at `b`: `(yb − ya)/h + (h/6) • (Ma + 2 Mb)`. Proof: routine. -/
theorem momentCubic'_right (hab : a < b) : momentCubic' a b ya yb Ma Mb b =
    (1 / (b - a)) • (yb - ya) + ((b - a) / 6) • (Ma + (2 : ℝ) • Mb) := by
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold momentCubic'
  simp only [sub_self, zero_div, div_self h]
  module


/-! ### The pieces of a spline on nodes `x : Fin n → ℝ` -/

section Pieces

variable {n : ℕ} {x : Fin n → ℝ} {y M : Fin n → E}

/-- The spline piece `i` on `[x i, x (i + 1)]` with values `y` and moments `M` at the nodes:
`A • yᵢ + B • yᵢ₊₁ + (hᵢ²/6) • ((A³ − A) • Mᵢ + (B³ − B) • Mᵢ₊₁)`, `hᵢ = x (i+1) − x i`,
`A = (x (i+1) − t)/hᵢ`, `B = (t − x i)/hᵢ`. -/
noncomputable def splinePiece (x : Fin n → ℝ) (y M : Fin n → E) (i : ℕ) (hi : i + 1 < n)
    (t : ℝ) : E :=
  momentCubic (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩)
    (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) t

open Classical in
/-- The spline with values `y` and moments `M`, evaluated at `t`: the piece of
`pieceIndex x t` (`0` for fewer than two nodes). The first and last pieces are extended outside
the span. -/
noncomputable def splineEval (x : Fin n → ℝ) (y M : Fin n → E) (t : ℝ) : E :=
  if hn : 2 ≤ n then
    splinePiece x y M (pieceIndex x t) (by have := pieceIndex_le x t; omega) t
  else 0

/-- The moment equations of a spline with values `y` and moments `M`: for `1 ≤ i ≤ n − 2`,
`hᵢ₋₁ • Mᵢ₋₁ + 2 (hᵢ₋₁ + hᵢ) • Mᵢ + hᵢ • Mᵢ₊₁ = 6 • ((yᵢ₊₁ − yᵢ)/hᵢ − (yᵢ − yᵢ₋₁)/hᵢ₋₁)`.
They say that the first derivatives of consecutive pieces agree. -/
def SplineMomentEq (x : Fin n → ℝ) (y M : Fin n → E) : Prop :=
  ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < n),
    (x ⟨i, by omega⟩ - x ⟨i - 1, by omega⟩) • M ⟨i - 1, by omega⟩ +
      (2 * ((x ⟨i, by omega⟩ - x ⟨i - 1, by omega⟩) + (x ⟨i + 1, h2⟩ - x ⟨i, by omega⟩))) •
        M ⟨i, by omega⟩ + (x ⟨i + 1, h2⟩ - x ⟨i, by omega⟩) • M ⟨i + 1, h2⟩ =
      (6 : ℝ) • ((x ⟨i + 1, h2⟩ - x ⟨i, by omega⟩)⁻¹ • (y ⟨i + 1, h2⟩ - y ⟨i, by omega⟩) -
        (x ⟨i, by omega⟩ - x ⟨i - 1, by omega⟩)⁻¹ • (y ⟨i, by omega⟩ - y ⟨i - 1, by omega⟩))

/-- The moment equations of the clamped spline with end slopes `d0`, `dn`: `SplineMomentEq` and
`2 h₀ • M₀ + h₀ • M₁ = 6 • ((y₁ − y₀)/h₀ − d0)`,
`h • Mₙ₋₂ + 2 h • Mₙ₋₁ = 6 • (dn − (yₙ₋₁ − yₙ₋₂)/h)` with `h = hₙ₋₂`. -/
def ClampedMomentEq (hn : 2 ≤ n) (x : Fin n → ℝ) (y : Fin n → E) (d0 dn : E) (M : Fin n → E) :
    Prop :=
  SplineMomentEq x y M ∧
    (2 * (x ⟨1, by omega⟩ - x ⟨0, by omega⟩)) • M ⟨0, by omega⟩ +
        (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) • M ⟨1, by omega⟩ =
      (6 : ℝ) • ((x ⟨1, by omega⟩ - x ⟨0, by omega⟩)⁻¹ • (y ⟨1, by omega⟩ - y ⟨0, by omega⟩) - d0) ∧
    (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩) • M ⟨n - 2, by omega⟩ +
        (2 * (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩)) • M ⟨n - 1, by omega⟩ =
      (6 : ℝ) • (dn - (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩)⁻¹ •
        (y ⟨n - 1, by omega⟩ - y ⟨n - 2, by omega⟩))

/-- The piece takes the value `yᵢ` at `x i`. Proof: routine (`momentCubic_left`). -/
theorem splinePiece_left (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) :
    splinePiece x y M i hi (x ⟨i, by omega⟩) = y ⟨i, by omega⟩ :=
  momentCubic_left (hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def]))

/-- The piece takes the value `yᵢ₊₁` at `x (i + 1)`. Proof: routine (`momentCubic_right`). -/
theorem splinePiece_right (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) :
    splinePiece x y M i hi (x ⟨i + 1, hi⟩) = y ⟨i + 1, hi⟩ :=
  momentCubic_right (hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def]))

/-- The piece is a cubic polynomial in `t`: `c₀ + t • c₁ + t² • c₂ + t³ • c₃`, with the explicit
coefficients `momentCoef0` … `momentCoef3` of its end data.
Proof: routine (`momentCubic_eq_poly`). -/
theorem splinePiece_eq_poly (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) (t : ℝ) :
    splinePiece x y M i hi t =
      momentCoef0 (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩)
          (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) +
        t • momentCoef1 (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩)
          (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) +
        t ^ 2 • momentCoef2 (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) +
        t ^ 3 • momentCoef3 (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) :=
  momentCubic_eq_poly
    (hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def])) t

/-- The derivative of the piece `i`, in closed form (`momentCubic'`). Proof: routine. -/
theorem hasDerivAt_splinePiece (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) (t : ℝ) :
    HasDerivAt (splinePiece x y M i hi)
      (momentCubic' (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩)
        (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) t) t :=
  hasDerivAt_momentCubic
    (hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def])) t

/-- The second derivative of the piece `i` (`momentCubic''`: `A • Mᵢ + B • Mᵢ₊₁`), equal to `Mᵢ`
at `x i` and `Mᵢ₊₁` at `x (i + 1)`. Proof: routine. -/
theorem hasDerivAt_splinePiece' (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) (t : ℝ) :
    HasDerivAt (momentCubic' (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩)
        (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩))
      (momentCubic'' (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) t) t :=
  hasDerivAt_momentCubic'
    (hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def])) t

/-- The third derivative of the piece `i` is the constant `(Mᵢ₊₁ − Mᵢ)/hᵢ`. Proof: routine. -/
theorem hasDerivAt_splinePiece'' (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) (t : ℝ) :
    HasDerivAt (momentCubic'' (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) (M ⟨i, by omega⟩)
        (M ⟨i + 1, hi⟩))
      ((1 / (x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩)) • (M ⟨i + 1, hi⟩ - M ⟨i, by omega⟩)) t :=
  hasDerivAt_momentCubic''
    (hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def])) t

/-- Under the moment equations, the first derivatives of consecutive pieces `i - 1` and `i` agree
at the node `x i` (written with `i = k + 1`).
Proof: routine (`momentCubic'_right` for the piece `k`, `momentCubic'_left` for the piece `k + 1`,
then the moment equation at `k + 1` by `module`). -/
theorem splinePiece_deriv_eq_of_momentEq (hx : StrictMono x) (hmom : SplineMomentEq x y M)
    {k : ℕ} (hk : k + 2 < n) :
    deriv (splinePiece x y M k (by omega)) (x ⟨k + 1, by omega⟩) =
      deriv (splinePiece x y M (k + 1) hk) (x ⟨k + 1, by omega⟩) := by
  rw [(hasDerivAt_splinePiece hx (by omega) _).deriv, (hasDerivAt_splinePiece hx hk _).deriv]
  have hab : x ⟨k, by omega⟩ < x ⟨k + 1, by omega⟩ :=
    hx (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, by omega⟩ from by simp [Fin.lt_def])
  have hbc : x ⟨k + 1, by omega⟩ < x ⟨k + 1 + 1, hk⟩ :=
    hx (show (⟨k + 1, by omega⟩ : Fin n) < ⟨k + 1 + 1, hk⟩ from by simp [Fin.lt_def])
  rw [momentCubic'_right hab, momentCubic'_left hbc]
  have e := hmom (k + 1) (by omega) hk
  simp only [Nat.add_sub_cancel] at e
  linear_combination (norm := module) (1 / 6 : ℝ) • e

/-- Evaluating the spline at the piece index `p` of `t`, for any `p` equal to a given number.
Proof: routine (`subst`). -/
theorem splineEval_of_pieceIndex_eq (hn : 2 ≤ n) {t : ℝ} {i : ℕ} (hi : i + 1 < n)
    (h : pieceIndex x t = i) : splineEval x y M t = splinePiece x y M i hi t := by
  unfold splineEval
  simp only [hn, ↓reduceDIte]
  have : ∀ (p : ℕ) (hp : p = i) (hp1 : p + 1 < n), splinePiece x y M p hp1 t =
      splinePiece x y M i hi t := by
    intro p hp hp1
    subst hp
    rfl
  exact this _ h _

/-- The spline interpolates the data at the nodes.
Proof: routine (`pieceIndex_eq_of` for the piece `i` (or `n - 2` at the last node), then
`splinePiece_left` (resp. `splinePiece_right`)). -/
theorem splineEval_node (hx : StrictMono x) (hn : 2 ≤ n) (i : Fin n) :
    splineEval x y M (x i) = y i := by
  by_cases hi : i.1 + 1 < n
  · have hp : pieceIndex x (x i) = i.1 := by
      refine pieceIndex_eq_of hx (by omega) (Or.inr le_rfl) ?_
      by_cases h2 : i.1 + 2 = n
      · exact Or.inl h2
      · exact Or.inr (hx (show i < ⟨i.1 + 1, hi⟩ from by simp [Fin.lt_def]))
    rw [splineEval_of_pieceIndex_eq hn hi hp]
    exact splinePiece_left hx hi
  · have hp : pieceIndex x (x i) = n - 2 := by
      refine pieceIndex_eq_of hx (by omega) ?_ (Or.inl (by omega))
      by_cases h0 : n - 2 = 0
      · exact Or.inl h0
      · exact Or.inr (hx.monotone (by simp [Fin.le_def]; omega))
    have hi1 : n - 2 + 1 < n := by omega
    rw [splineEval_of_pieceIndex_eq hn hi1 hp]
    have : i = ⟨n - 2 + 1, hi1⟩ := Fin.ext (by simp; omega)
    subst this
    exact splinePiece_right hx hi1

/-- On the piece `[x i, x (i + 1)]` the spline is the piece `i` (at the right end node the next
piece takes the same value `yᵢ₊₁`).
Proof: routine (`pieceIndex_eq_of`; at `t = x (i + 1)`, `splinePiece_left` and `splinePiece_right`
agree). -/
theorem splineEval_eq_piece (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩)) :
    splineEval x y M t = splinePiece x y M i hi t := by
  have hn : 2 ≤ n := by omega
  by_cases hc : i + 2 = n ∨ t < x ⟨i + 1, hi⟩
  · have hp : pieceIndex x t = i := pieceIndex_eq_of hx (by omega) (Or.inr ht.1) hc
    exact splineEval_of_pieceIndex_eq hn hi hp
  · have hlast : ¬i + 2 = n := fun h => hc (Or.inl h)
    have hte : t = x ⟨i + 1, hi⟩ := le_antisymm ht.2 (not_lt.mp fun h => hc (Or.inr h))
    have hi2 : i + 1 + 1 < n := by omega
    have hp : pieceIndex x t = i + 1 := by
      refine pieceIndex_eq_of hx (by omega) (Or.inr hte.ge) ?_
      by_cases h3 : i + 1 + 2 = n
      · exact Or.inl h3
      · exact Or.inr (by
          rw [hte]
          exact hx (show (⟨i + 1, hi⟩ : Fin n) < ⟨i + 1 + 1, hi2⟩ from by simp [Fin.lt_def]))
    rw [splineEval_of_pieceIndex_eq hn hi2 hp, hte, splinePiece_left hx hi2,
      splinePiece_right hx hi]

/-- On `[x i, x (i + 1)]` the spline is a cubic polynomial in `t`: there are `c₀ … c₃` with
`splineEval x y M t = c₀ + t • c₁ + t² • c₂ + t³ • c₃` (the coefficients of `splinePiece_eq_poly`).
Proof: routine (`splineEval_eq_piece`, `splinePiece_eq_poly`). -/
theorem exists_splineEval_poly (hx : StrictMono x) {i : ℕ} (hi : i + 1 < n) :
    ∃ c₀ c₁ c₂ c₃ : E, ∀ t ∈ Set.Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩),
      splineEval x y M t = c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ :=
  ⟨_, _, _, _, fun t ht =>
    (splineEval_eq_piece hx hi ht).trans (splinePiece_eq_poly hx hi t)⟩

end Pieces

/-! ### `C²` on the span, through truncated cubes -/

section Smooth

/-- The truncated power `(t − c)₊^(k+1)` has derivative `(k + 1) (t − c)₊^k` everywhere (`1 ≤ k`).
Proof: routine (it is `0` left of `c` and `(t − c)^(k+1)` right of `c`; at `c`,
`hasDerivAt_of_hasDerivAt_of_ne'` from continuity of both sides). -/
theorem hasDerivAt_truncPow (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (fun t => max (t - c) 0 ^ (k + 1)) ((k + 1 : ℝ) * max (t - c) 0 ^ k) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (f := fun t => max (t - c) 0 ^ (k + 1))
    (g := fun t => (k + 1 : ℝ) * max (t - c) 0 ^ k) (x := c) (fun s hs => ?_) (by fun_prop)
    (by fun_prop) t
  rcases lt_or_gt_of_ne hs with h | h
  · have hev : (fun t => max (t - c) 0 ^ (k + 1)) =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      rw [max_eq_right (by linarith [show u < c from hu])]
      simp
    rw [max_eq_right (by linarith), zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : (fun t => max (t - c) 0 ^ (k + 1)) =ᶠ[nhds s] fun t => (t - c) ^ (k + 1) := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      rw [max_eq_left (by linarith [show c < u from hu])]
    rw [max_eq_left (by linarith)]
    refine ((((hasDerivAt_id s).sub_const c).pow (k + 1)).congr_of_eventuallyEq hev).congr_deriv ?_
    simp

/-- The truncated cube `t ↦ (t − c)₊³` is `C²`; its derivatives are `3 (t − c)₊²` and
`6 (t − c)₊`.
Proof: routine (`contDiff_succ_iff_deriv` with `hasDerivAt_truncPow` twice). -/
theorem contDiff_two_truncCube (c : ℝ) : ContDiff ℝ 2 fun t => max (t - c) 0 ^ 3 := by
  have h2 : ∀ t, HasDerivAt (fun t => max (t - c) 0 ^ 3) (3 * max (t - c) 0 ^ 2) t := by
    intro t
    have := hasDerivAt_truncPow c (k := 2) (by norm_num) t
    norm_num at this
    exact this
  have h1 : ∀ t, HasDerivAt (fun t => max (t - c) 0 ^ 2) (2 * max (t - c) 0) t := by
    intro t
    have := hasDerivAt_truncPow c (k := 1) le_rfl t
    norm_num at this
    exact this
  have hC1 : ContDiff ℝ 1 fun t => max (t - c) 0 ^ 2 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (h1 t).differentiableAt, ?_⟩
    rw [show deriv (fun t => max (t - c) 0 ^ 2) = fun t => 2 * max (t - c) 0 from
      funext fun t => (h1 t).deriv]
    fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (h2 t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t => max (t - c) 0 ^ 3) = fun t => 3 * max (t - c) 0 ^ 2 from
    funext fun t => (h2 t).deriv]
  exact contDiff_const.mul hC1

variable {n : ℕ} {x : Fin n → ℝ} {y M : Fin n → E}

/-- The node `x k` for a natural index (`0` past the end). -/
noncomputable def nodeAt (x : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then x ⟨k, h⟩ else 0

/-- The jump `κₖ = (Mₖ₊₁ − Mₖ)/(6 hₖ) − (Mₖ − Mₖ₋₁)/(6 hₖ₋₁)` of the cubic coefficient at the
interior node `k` (`1 ≤ k ≤ n − 2`; `0` otherwise). -/
noncomputable def splineJump (x : Fin n → ℝ) (M : Fin n → E) (k : ℕ) : E :=
  if h : 1 ≤ k ∧ k + 1 < n then
    (1 / (6 * (x ⟨k + 1, h.2⟩ - x ⟨k, by omega⟩))) • (M ⟨k + 1, h.2⟩ - M ⟨k, by omega⟩) -
      (1 / (6 * (x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩))) •
        (M ⟨k, by omega⟩ - M ⟨k - 1, by omega⟩)
  else 0

/-- Under the moment equation at the node `j + 1`, consecutive pieces differ by a cube at that
node: `piece (j + 1) t − piece j t = (t − x (j + 1))³ • κⱼ₊₁` (value, first and second derivative
agree at the node; the third derivatives differ by `6 κⱼ₊₁`).
Proof: routine (the moment equation times `−(t − x (j + 1))/6`; `match_scalars`, `field_simp`,
`ring`). -/
theorem splinePiece_succ_sub (hx : StrictMono x) (hmom : SplineMomentEq x y M) {j : ℕ}
    (hj : j + 2 < n) (t : ℝ) :
    splinePiece x y M (j + 1) hj t - splinePiece x y M j (by omega) t =
      (t - x ⟨j + 1, by omega⟩) ^ 3 • splineJump x M (j + 1) := by
  have hab : x ⟨j, by omega⟩ < x ⟨j + 1, by omega⟩ :=
    hx (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, by omega⟩ from by simp [Fin.lt_def])
  have hbc : x ⟨j + 1, by omega⟩ < x ⟨j + 1 + 1, hj⟩ :=
    hx (show (⟨j + 1, by omega⟩ : Fin n) < ⟨j + 1 + 1, hj⟩ from by simp [Fin.lt_def])
  have h1 : x ⟨j + 1, by omega⟩ - x ⟨j, by omega⟩ ≠ 0 := (sub_pos.mpr hab).ne'
  have h2 : x ⟨j + 1 + 1, hj⟩ - x ⟨j + 1, by omega⟩ ≠ 0 := (sub_pos.mpr hbc).ne'
  have e := hmom (j + 1) (by omega) hj
  simp only [Nat.add_sub_cancel] at e
  unfold splineJump
  split_ifs with hc
  · simp only [Nat.add_sub_cancel]
    unfold splinePiece momentCubic
    linear_combination (norm := skip) (-(t - x ⟨j + 1, by omega⟩) / 6) • e
    match_scalars <;> field_simp <;> ring
  · exact absurd ⟨by omega, hj⟩ hc

/-- On the piece `i`, the spline is the first piece plus the cubes of the jumps at the nodes
`1, …, i`.
Proof: routine (induction on `i`, `splinePiece_succ_sub`). -/
theorem splinePiece_eq_sum (hx : StrictMono x) (hmom : SplineMomentEq x y M) (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi : i + 1 < n) (t : ℝ), splinePiece x y M i hi t =
      splinePiece x y M 0 (by omega) t +
        ∑ k ∈ Finset.range (i + 1), (t - nodeAt x k) ^ 3 • splineJump x M k := by
  intro i
  induction i with
  | zero =>
    intro hi t
    simp [splineJump]
  | succ i ih =>
    intro hi t
    have hs := splinePiece_succ_sub hx hmom hi t
    have hnode : nodeAt x (i + 1) = x ⟨i + 1, by omega⟩ := by
      simp [nodeAt, show i + 1 < n by omega]
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega) t, hnode, ← hs]
    abel

/-- The spline as a first piece plus truncated cubes: `piece₀ t + ∑ₖ (t − xₖ)₊³ • κₖ`. -/
noncomputable def splineTrunc (x : Fin n → ℝ) (y M : Fin n → E) (hn : 2 ≤ n) (t : ℝ) : E :=
  splinePiece x y M 0 (by omega) t +
    ∑ k ∈ Finset.range (n - 1), max (t - nodeAt x k) 0 ^ 3 • splineJump x M k

/-- Every point of the span lies in some piece `[x i, x (i + 1)]`.
Proof: routine (`pieceIndex` and its characterization lemmas). -/
theorem exists_piece_of_mem_span (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ span x (by omega)) :
    ∃ (i : ℕ) (hi : i + 1 < n), t ∈ Set.Icc (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) := by
  have hple := pieceIndex_le x t
  set p := pieceIndex x t with hp
  have hpn : p + 1 < n := by omega
  refine ⟨p, hpn, ?_, ?_⟩
  · by_cases h0 : p = 0
    · have : (⟨p, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp [h0])
      rw [this]
      exact ht.1
    · exact pieceIndex_le_of_ne_zero hn h0
  · by_cases h1 : p = n - 2
    · have : (⟨p + 1, hpn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]
      exact ht.2
    · exact (lt_pieceIndex_succ hn h1).le

/-- On the span, the spline equals its truncated-cube form.
Proof: routine (on the piece `i` of `t`, `splineEval_eq_piece` and `splinePiece_eq_sum`; the
truncation is inactive at the nodes `k ≤ i` and the cube vanishes at the nodes `k > i`). -/
theorem splineEval_eq_trunc (hx : StrictMono x) (hmom : SplineMomentEq x y M) (hn : 2 ≤ n)
    {t : ℝ} (ht : t ∈ span x (by omega)) : splineEval x y M t = splineTrunc x y M hn t := by
  obtain ⟨i, hi, hti⟩ := exists_piece_of_mem_span hn ht
  rw [splineEval_eq_piece hx hi hti, splinePiece_eq_sum hx hmom hn i hi t, splineTrunc,
    ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n - 1 by omega),
    Finset.sum_eq_zero (s := Finset.Ico (i + 1) (n - 1)), add_zero]
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < i + 1 := Finset.mem_range.mp hk
    have hxk : nodeAt x k ≤ t := by
      simp only [nodeAt, show k < n by omega, ↓reduceDIte]
      exact (hx.monotone (show (⟨k, by omega⟩ : Fin n) ≤ ⟨i, by omega⟩ from by
        simp [Fin.le_def]; omega)).trans hti.1
    rw [max_eq_left (sub_nonneg.mpr hxk)]
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hxk : t ≤ nodeAt x k := by
      simp only [nodeAt, show k < n by omega, ↓reduceDIte]
      exact hti.2.trans (hx.monotone (show (⟨i + 1, hi⟩ : Fin n) ≤ ⟨k, by omega⟩ from by
        simp [Fin.le_def]; omega))
    rw [max_eq_right (sub_nonpos.mpr hxk)]
    simp

/-- The truncated-cube form is `C²` on all of `ℝ`.
Proof: routine (the first piece is a cubic polynomial, `splinePiece_eq_poly`; each truncated cube
is `contDiff_two_truncCube`). -/
theorem contDiff_splineTrunc (hx : StrictMono x) (hn : 2 ≤ n) :
    ContDiff ℝ 2 (splineTrunc x y M hn) := by
  unfold splineTrunc
  refine ContDiff.add ?_ (ContDiff.sum fun k _ => (contDiff_two_truncCube _).smul contDiff_const)
  rw [show splinePiece x y M 0 (by omega) = fun t => _ from
    funext fun t => splinePiece_eq_poly hx (by omega) t]
  fun_prop

/-- A spline in moment form whose moments solve the moment equations is `C²` on the span.
Proof: routine (`splineEval_eq_trunc` on the span and `contDiff_splineTrunc`, by
`ContDiffOn.congr`). -/
theorem splineEval_contDiffOn (hx : StrictMono x) (hn : 2 ≤ n) (hmom : SplineMomentEq x y M) :
    ContDiffOn ℝ 2 (splineEval x y M) (span x (by omega)) :=
  (contDiff_splineTrunc (y := y) (M := M) hx hn).contDiffOn.congr fun _ ht =>
    splineEval_eq_trunc hx hmom hn ht

end Smooth

end SciLean.Theory.Interp
