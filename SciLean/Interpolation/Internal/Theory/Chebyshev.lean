/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Theory.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Interpolation: Chebyshev nodes and the interpolation error

The Chebyshev nodes of `[a, b]` are `(a + b)/2 − (b − a)/2 cos((2i + 1) π/(2n))`, increasing in `i`
and inside `[a, b]`. Their nodal polynomial is the Chebyshev polynomial `Tₙ` rescaled to `[a, b]`
(`prod_sub_chebyshevNode`): `Tₙ = 2ⁿ⁻¹ ∏ (X − cos θₖ)` from the roots of `Tₙ` in Mathlib
(`roots_T_real`) and `leadingCoeff_T`, and the nodes are `−cos θₖ` (`Tₙ(−t) = (−1)ⁿ Tₙ(t)`).
Since `|Tₙ| ≤ 1` on `[−1, 1]`, `|∏ (x − xᵢ)| ≤ 2 ((b − a)/4)ⁿ` on `[a, b]`
(`abs_prod_sub_chebyshevNode_le`), and `norm_sub_lagrangeVec_le` gives the interpolation error
`(b − a)ⁿ/(2²ⁿ⁻¹ n!) M` (`lagrange_chebyshev_error_le`). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Interp

open Polynomial Set

/-- The `i`-th of the `n` Chebyshev nodes of `[a, b]`. -/
noncomputable def chebyshevNode (n : ℕ) (a b : ℝ) (i : Fin n) : ℝ :=
  (a + b) / 2 - (b - a) / 2 * Real.cos ((2 * i + 1) * Real.pi / (2 * n))

/-- The Chebyshev nodes increase with the index for `a < b`.
Proof: routine (`Real.strictAntiOn_cos` on `[0, π]`, and `b - a > 0`). -/
theorem chebyshevNode_strictMono {n : ℕ} {a b : ℝ} (hab : a < b) :
    StrictMono (chebyshevNode n a b) := by
  intro i j hij
  unfold chebyshevNode
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := i.2; omega : 0 < n)
  have hn : (0 : ℝ) < 2 * n := by linarith
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hcos : Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * n)) <
      Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n)) := by
    refine Real.strictAntiOn_cos ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
    · positivity
    · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
    · have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      positivity
    · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_right hn]; nlinarith [Real.pi_pos]
  nlinarith

/-- The Chebyshev nodes lie in `[a, b]` for `a ≤ b`.
Proof: routine (`|cos| ≤ 1`). -/
theorem chebyshevNode_mem_Icc {n : ℕ} {a b : ℝ} (hab : a ≤ b) (i : Fin n) :
    chebyshevNode n a b i ∈ Icc a b := by
  unfold chebyshevNode
  have h1 := Real.neg_one_le_cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n))
  have h2 := Real.cos_le_one ((2 * (i : ℝ) + 1) * Real.pi / (2 * n))
  have hba : 0 ≤ (b - a) / 2 := by linarith
  constructor <;> nlinarith

/-- `Tₙ = 2ⁿ⁻¹ ∏ₖ (X − cos θₖ)` (for `n = 0` both sides are `1`).
Proof: routine (`C (leadingCoeff) * ∏ (X − C root) = p` when `p` has as many roots as its degree;
the roots are `roots_T_real`, distinct, and `leadingCoeff_T`). -/
theorem T_real_eq_prod {n : ℕ} :
    Chebyshev.T ℝ (n : ℤ) = C (2 ^ (n - 1) : ℝ) *
      ∏ i : Fin n, (X - C (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n)))) := by
  have hinj : Set.InjOn (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)))
      (Finset.range n : Finset ℕ) :=
    (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup n)
  have hroots := Chebyshev.roots_T_real n
  have hcard : Multiset.card (Chebyshev.T ℝ (n : ℤ)).roots = (Chebyshev.T ℝ (n : ℤ)).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_image_of_injOn hinj, Finset.card_range]
    simp
  have key := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hroots] at key
  refine key.symm.trans ?_
  rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  congr 1
  have e : (Multiset.map (fun a => (X : ℝ[X]) - C a)
      (Finset.image (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)))
        (Finset.range n)).val).prod =
      ∏ k ∈ Finset.range n, (X - C (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)))) := by
    rw [← Finset.prod_image (f := fun a => (X : ℝ[X]) - C a) hinj]
    rfl
  rw [e, ← Fin.prod_univ_eq_prod_range
    (fun k : ℕ => (X : ℝ[X]) - C (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)))) n]

/-- The nodal polynomial of the Chebyshev nodes is `Tₙ` rescaled to `[a, b]`:
`∏ (x − xᵢ) = ((b − a)/2)ⁿ / 2ⁿ⁻¹ · Tₙ((2x − a − b)/(b − a))`, for `a < b`.
Proof: routine (`x − xᵢ = (b−a)/2 (t + cos θᵢ)` for `t = (2x−a−b)/(b−a)`; `T_real_eq_prod` at `−t`,
and `Tₙ(−t) = (−1)ⁿ Tₙ(t)`). -/
theorem prod_sub_chebyshevNode {n : ℕ} {a b : ℝ} (hab : a < b) (x : ℝ) :
    ∏ i, (x - chebyshevNode n a b i) =
      ((b - a) / 2) ^ n / 2 ^ (n - 1) *
        (Chebyshev.T ℝ (n : ℤ)).eval ((2 * x - a - b) / (b - a)) := by
  set t : ℝ := (2 * x - a - b) / (b - a) with ht
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hx : ∀ i : Fin n, x - chebyshevNode n a b i =
      (b - a) / 2 * (t + Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n))) := by
    intro i
    unfold chebyshevNode
    rw [ht]
    field_simp
    ring
  simp only [hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := congrArg (Polynomial.eval (-t)) (T_real_eq_prod (n := n))
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at h1
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  have h2 : ∏ i : Fin n, (t + Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n))) =
      (-1) ^ n * ∏ i : Fin n, (-t - Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n))) := by
    rw [show (-1 : ℝ) ^ n = ∏ _i : Fin n, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have h3 := Chebyshev.T_eval_neg (R := ℝ) (n : ℤ) t
  rw [h1] at h3
  have hneg : (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1) ^ n := by
    simp [Int.coe_negOnePow_natCast]
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have h2n : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [h2]
  set P := ∏ x : Fin n, (-t - Real.cos ((2 * (x : ℝ) + 1) * Real.pi / (2 * n))) with hP
  have hP' : P = (-1) ^ n * (Chebyshev.T ℝ (n : ℤ)).eval t / 2 ^ (n - 1) := by
    rw [eq_div_iff h2n]
    rw [hneg] at h3
    linarith
  rw [hP']
  calc _ = ((b - a) / 2) ^ n * ((((-1 : ℝ) ^ n * (-1) ^ n) * (Chebyshev.T ℝ (n : ℤ)).eval t) /
        2 ^ (n - 1)) := by ring
    _ = _ := by rw [hsq]; ring

/-- On `[a, b]`, the nodal polynomial of the Chebyshev nodes is at most `2 ((b − a)/4)ⁿ`.
Proof: routine (`prod_sub_chebyshevNode`, `|Tₙ| ≤ 1` on `[−1, 1]` (`abs_eval_T_real_le_one`), and
`((b − a)/2)ⁿ / 2ⁿ⁻¹ = 2 ((b − a)/4)ⁿ`). -/
theorem abs_prod_sub_chebyshevNode_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : x ∈ Icc a b) :
    |∏ i, (x - chebyshevNode n a b i)| ≤ 2 * ((b - a) / 4) ^ n := by
  rw [prod_sub_chebyshevNode hab x]
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht : |(2 * x - a - b) / (b - a)| ≤ 1 := by
    rw [abs_div, abs_of_pos hba, div_le_one hba, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hT := Chebyshev.abs_eval_T_real_le_one (n : ℤ) ht
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((b - a) / 2) ^ n / 2 ^ (n - 1))]
  have e : ((b - a) / 2) ^ n / 2 ^ (n - 1) = 2 * ((b - a) / 4) ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h4 : (4 : ℝ) ^ (m + 1) = 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [← mul_pow]; norm_num
    rw [div_pow, div_pow, h4]
    field_simp
    ring
  calc _ ≤ ((b - a) / 2) ^ n / 2 ^ (n - 1) * 1 := by gcongr
    _ = _ := by rw [mul_one, e]

/-- Polynomial interpolation error at Chebyshev nodes, for values in a real normed space:
`(b − a)ⁿ / (2²ⁿ⁻¹ n!) · M` for `‖f⁽ⁿ⁾‖ ≤ M` on `(a, b)`.
Proof: routine (`norm_sub_lagrangeVec_le` with the nodal bound `abs_prod_sub_chebyshevNode_le`;
`M ≥ 0` since the interval is nonempty). -/
theorem lagrange_chebyshev_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ n f (Icc a b)) {M : ℝ}
    (hM : ∀ t ∈ Ioo a b, ‖iteratedDeriv n f t‖ ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x - lagrangeVec (chebyshevNode n a b) (f ∘ chebyshevNode n a b) x‖ ≤
      (b - a) ^ n / (2 ^ (2 * n - 1) * n.factorial) * M := by
  have h1 := norm_sub_lagrangeVec_le hn hab hf (chebyshevNode_strictMono hab).injective
    (chebyshevNode_mem_Icc hab.le) hx hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have h2 := abs_prod_sub_chebyshevNode_le hn hab hx
  refine h1.trans ?_
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc M / n.factorial * |∏ i, (x - chebyshevNode n a b i)|
      ≤ M / n.factorial * (2 * ((b - a) / 4) ^ n) := by gcongr
    _ = (b - a) ^ n / (2 ^ (2 * n - 1) * n.factorial) * M := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, div_pow, pow_succ 2 (2 * m),
          pow_mul, show ((4 : ℝ) ^ (m + 1)) = (2 ^ 2) ^ (m + 1) by norm_num, ← pow_mul,
          ← pow_mul]
        field_simp
        ring

end SciLean.Theory.Interp
