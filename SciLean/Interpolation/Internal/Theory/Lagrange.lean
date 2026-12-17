/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Interpolation: the generalized Rolle theorem and Cauchy's remainder

`exists_iteratedDeriv_eq_zero_of_zeros` is the generalized Rolle theorem: a `Cᵏ` function with
`k + 1` zeros has a `k`-th derivative zero strictly between the first and the last.
`exists_lagrange_error_eq` is Cauchy's form of the interpolation error of
`Lagrange.interpolate` on `n` nodes: `f x − p(x) = f⁽ⁿ⁾(ξ)/n! ∏ (x − vᵢ)` for some `ξ ∈ (a, b)`.
`lagrangeVec` is the interpolant for values in a real normed space `E`, with the basis
polynomials of `Lagrange.basis`; `apply_lagrangeVec` says that a continuous linear functional turns
it into the scalar interpolant, and `norm_sub_lagrangeVec_le` is the error bound in norm, from the
scalar Cauchy remainder applied to a norming functional of the error.
Mathlib only: no NumLean, no `Impl`.

The generalized Rolle theorem is proved through `rolle_step` (the zeros of `g⁽ʲ⁾` give, by
`exists_deriv_eq_zero` between consecutive ones, one fewer zeros of `g⁽ʲ⁺¹⁾`, inside the span).
The `j`-th derivative is continuous on `[a, b]` for `j = 0` and on `(a, b)` for `j ≤ k`
(`continuousOn_iteratedDeriv_Ioo`), which is where all zeros of `g⁽ʲ⁾` lie for `j ≥ 1`.
-/

@[expose] public section

namespace SciLean.Theory.Interp

open Polynomial Set

/-! ### Generalized Rolle theorem -/

/-- For a `Cᵏ` function on `[a, b]`, the `j`-th derivative (`j ≤ k`) is continuous on `(a, b)`.
Proof: routine (on the open interval `iteratedDerivWithin` is `iteratedDeriv`). -/
theorem continuousOn_iteratedDeriv_Ioo {k j : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (Icc a b)) (hj : j ≤ k) :
    ContinuousOn (iteratedDeriv j g) (Ioo a b) := by
  have h := (hg.mono Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin
    (m := j) (by exact_mod_cast hj) isOpen_Ioo.uniqueDiffOn
  exact h.congr fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

/-- One step of the generalized Rolle theorem: if `g⁽ʲ⁾` (`j < k`) vanishes at the increasing
points `w 0 < … < w (m + 1)` in `[l, r] ⊆ [a, b]`, lying in `(l, r)` when `j ≥ 1`, then
`g⁽ʲ⁺¹⁾` vanishes at increasing points `c 0 < … < c m` in `(l, r)`.
Proof: routine (`exists_deriv_eq_zero` on each `[w i, w (i + 1)]`; `g⁽ʲ⁾` is continuous there,
on `[a, b]` for `j = 0` and on `(a, b)` otherwise). -/
theorem rolle_step {k j m : ℕ} (hj : j < k) {a b l r : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (Icc a b)) (hal : a ≤ l) (hrb : r ≤ b) (w : ℕ → ℝ)
    (hw : ∀ i < m + 1, w i < w (i + 1))
    (hz : ∀ i ≤ m + 1, iteratedDeriv j g (w i) = 0 ∧ l ≤ w i ∧ w i ≤ r ∧
      (0 < j → l < w i ∧ w i < r)) :
    ∃ c : ℕ → ℝ, (∀ i < m, c i < c (i + 1)) ∧
      ∀ i ≤ m, iteratedDeriv (j + 1) g (c i) = 0 ∧ l < c i ∧ c i < r := by
  have hex : ∀ i, i ≤ m → ∃ c ∈ Ioo (w i) (w (i + 1)), iteratedDeriv (j + 1) g c = 0 := by
    intro i hi
    have hcont : ContinuousOn (iteratedDeriv j g) (Icc (w i) (w (i + 1))) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        rw [iteratedDeriv_zero]
        exact hg.continuousOn.mono (Icc_subset_Icc (by linarith [(hz i (by omega)).2.1])
          (by linarith [(hz (i + 1) (by omega)).2.2.1]))
      · refine (continuousOn_iteratedDeriv_Ioo hg hj.le).mono (Icc_subset_Ioo ?_ ?_)
        · linarith [((hz i (by omega)).2.2.2 h0).1]
        · linarith [((hz (i + 1) (by omega)).2.2.2 h0).2]
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero (hw i (by omega)) hcont
      (by rw [(hz i (by omega)).1, (hz (i + 1) (by omega)).1])
    exact ⟨c, hc, by rw [iteratedDeriv_succ]; exact hd⟩
  choose! c hc hcz using hex
  refine ⟨c, fun i hi => ?_, fun i hi => ⟨hcz i hi, ?_, ?_⟩⟩
  · exact (hc i (by omega)).2.trans (hc (i + 1) (by omega)).1
  · exact lt_of_le_of_lt (hz i (by omega)).2.1 (hc i hi).1
  · exact lt_of_lt_of_le (hc i hi).2 (hz (i + 1) (by omega)).2.2.1

/-- The generalized Rolle theorem: if `g` is `Cᵏ` on `[a, b]` (`1 ≤ k`) and vanishes at `k + 1`
strictly increasing points `v` of `[a, b]`, then `g⁽ᵏ⁾` vanishes somewhere strictly between the
first and the last point.
Proof: routine (induction on `j ≤ k`: `g⁽ʲ⁾` has `k − j + 1` increasing zeros in
`[v 0, v k]`, inside `(v 0, v k)` for `j ≥ 1`; each step is `rolle_step`). -/
theorem exists_iteratedDeriv_eq_zero_of_zeros {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (Icc a b)) {v : Fin (k + 1) → ℝ} (hv : StrictMono v)
    (hva : ∀ i, v i ∈ Icc a b) (hz : ∀ i, g (v i) = 0) :
    ∃ ξ ∈ Ioo (v 0) (v (Fin.last k)), iteratedDeriv k g ξ = 0 := by
  set l := v 0
  set r := v (Fin.last k)
  have hal : a ≤ l := (hva 0).1
  have hrb : r ≤ b := (hva (Fin.last k)).2
  have key : ∀ j ≤ k, ∃ w : ℕ → ℝ, (∀ i < k - j, w i < w (i + 1)) ∧
      ∀ i ≤ k - j, iteratedDeriv j g (w i) = 0 ∧ l ≤ w i ∧ w i ≤ r ∧
        (0 < j → l < w i ∧ w i < r) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun i => if h : i < k + 1 then v ⟨i, h⟩ else 0, fun i hi => ?_, fun i hi => ?_⟩
      · simp only [show i < k + 1 by omega, show i + 1 < k + 1 by omega, dite_true]
        exact hv (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      · simp only [show i < k + 1 by omega, dite_true, iteratedDeriv_zero, lt_irrefl,
          IsEmpty.forall_iff, and_true]
        refine ⟨hz _, hv.monotone (Fin.zero_le _), hv.monotone (Fin.le_last _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨w, hw, hwz⟩ := ih (by omega)
      have e : k - j = k - (j + 1) + 1 := by omega
      rw [e] at hw hwz
      obtain ⟨c, hc, hcz⟩ := rolle_step (by omega) hg hal hrb w hw hwz
      exact ⟨c, hc, fun i hi => ⟨(hcz i hi).1, (hcz i hi).2.1.le, (hcz i hi).2.2.le,
        fun _ => (hcz i hi).2⟩⟩
  obtain ⟨w, -, hwz⟩ := key k le_rfl
  obtain ⟨h0, -, -, hlr⟩ := hwz 0 (by omega)
  exact ⟨w 0, hlr (by omega), h0⟩

/-! ### Cauchy's interpolation remainder -/

/-- Polynomial evaluation is smooth.
Proof: routine (`Polynomial.contDiff_aeval`). -/
theorem contDiff_eval (p : ℝ[X]) (n : WithTop ℕ∞) : ContDiff ℝ n (fun x => p.eval x) := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) n

/-- The `n`-th derivative of polynomial evaluation is evaluation of the `n`-th formal derivative.
Proof: routine (induction on `n`, `Polynomial.deriv`). -/
theorem iteratedDeriv_eval (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- The `n`-th formal derivative of a monic polynomial of degree `n` is the constant `n!`.
Proof: routine (it has degree `0`, and its constant coefficient is `n! · 1`). -/
theorem iterate_derivative_monic {q : ℝ[X]} {n : ℕ} (hq : q.Monic) (hn : q.natDegree = n) :
    derivative^[n] q = C (n.factorial : ℝ) := by
  have hdeg : (derivative^[n] q).natDegree ≤ 0 :=
    (natDegree_iterate_derivative q n).trans (by omega)
  rw [eq_C_of_natDegree_le_zero hdeg, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, ← hn, hq.coeff_natDegree, nsmul_eq_mul, mul_one]

/-- Cauchy's form of the Lagrange interpolation error: for `f` of class `Cⁿ` on `[a, b]`
(`1 ≤ n`), injective nodes `v` in `[a, b]` and `x ∈ [a, b]`, there is `ξ ∈ (a, b)` with
`f x − p(x) = f⁽ⁿ⁾(ξ)/n! · ∏ᵢ (x − vᵢ)`, `p` the interpolating polynomial.
Proof: routine (at a node both sides vanish; otherwise the generalized Rolle theorem on the
`n + 1` sorted zeros of `g t = f t − p(t) − K · nodal(t)`, `K = (f x − p(x))/nodal(x)`; `p` has
degree `< n`, so `p⁽ⁿ⁾ = 0`, and `nodal⁽ⁿ⁾ = n!`). -/
theorem exists_lagrange_error_eq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b)) {v : Fin n → ℝ} (hv : Function.Injective v)
    (hva : ∀ i, v i ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Ioo a b, f x - (Lagrange.interpolate Finset.univ v (f ∘ v)).eval x =
      iteratedDeriv n f ξ / n.factorial * ∏ i, (x - v i) := by
  set p := Lagrange.interpolate Finset.univ v (f ∘ v) with hp
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin n)) := hv.injOn
  by_cases hnode : ∃ j, x = v j
  · obtain ⟨j, rfl⟩ := hnode
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hp, Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ j),
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)]
    simp
  push Not at hnode
  set N := Lagrange.nodal (Finset.univ : Finset (Fin n)) v with hN
  have hNx : N.eval x = ∏ i, (x - v i) := Lagrange.eval_nodal
  have hNx0 : N.eval x ≠ 0 := by
    rw [hNx]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hnode i)
  set K := (f x - p.eval x) / N.eval x with hK
  set g : ℝ → ℝ := fun t => f t - p.eval t - K * N.eval t with hg
  -- `g` vanishes at the nodes and at `x`
  have hgv : ∀ i, g (v i) = 0 := by
    intro i
    simp only [hg, hp, hN, Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i),
      Lagrange.eval_nodal_at_node (Finset.mem_univ i), Function.comp_apply]
    ring
  have hgx : g x = 0 := by
    simp only [hg, hK]
    field_simp
    ring
  -- the `n + 1` zeros, sorted
  set S : Finset ℝ := insert x (Finset.univ.image v) with hS
  have hcard : S.card = n + 1 := by
    rw [hS, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hv, Finset.card_univ,
      Fintype.card_fin]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i e => hnode i e.symm
  set w := S.orderEmbOfFin hcard with hw
  have hwS : ∀ i, w i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  have hwI : ∀ i, w i ∈ Icc a b := by
    intro i
    have := hwS i
    simp only [hS, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at this
    rcases this with h | ⟨j, h⟩
    · rw [h]; exact hx
    · rw [← h]; exact hva j
  have hwz : ∀ i, g (w i) = 0 := by
    intro i
    have := hwS i
    simp only [hS, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at this
    rcases this with h | ⟨j, h⟩
    · rw [h]; exact hgx
    · rw [← h]; exact hgv j
  have hgc : ContDiffOn ℝ n g (Icc a b) :=
    (hf.sub (contDiff_eval p n).contDiffOn).sub
      ((contDiff_const.mul (contDiff_eval N n)).contDiffOn)
  obtain ⟨ξ, hξ, hξz⟩ := exists_iteratedDeriv_eq_zero_of_zeros hn hgc w.strictMono hwI hwz
  have hξab : ξ ∈ Ioo a b := ⟨lt_of_le_of_lt (hwI 0).1 hξ.1, lt_of_lt_of_le hξ.2 (hwI _).2⟩
  refine ⟨ξ, hξab, ?_⟩
  -- the `n`-th derivative of `g` at `ξ`
  have hfξ : ContDiffAt ℝ n f ξ := hf.contDiffAt (Icc_mem_nhds hξab.1 hξab.2)
  have hpn : derivative^[n] p = 0 := by
    apply iterate_derivative_eq_zero_of_degree_lt
    have := Lagrange.degree_interpolate_lt (r := f ∘ v) hinj
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hNn : derivative^[n] N = C (n.factorial : ℝ) :=
    iterate_derivative_monic Lagrange.nodal_monic (by simp [hN, Lagrange.natDegree_nodal])
  have hgξ : iteratedDeriv n g ξ = iteratedDeriv n f ξ - K * n.factorial := by
    have e1 : g = (fun t => f t - p.eval t) - fun t => K * N.eval t := rfl
    have e2 : (fun t => f t - p.eval t) = f - fun t => p.eval t := rfl
    rw [e1, iteratedDeriv_sub (hfξ.sub (contDiff_eval p n).contDiffAt)
      (contDiff_const.mul (contDiff_eval N n)).contDiffAt, e2,
      iteratedDeriv_sub hfξ (contDiff_eval p n).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_eval, iteratedDeriv_eval, hpn, hNn]
    simp
  rw [hξz] at hgξ
  have hKv : K = iteratedDeriv n f ξ / n.factorial := by
    field_simp
    linarith
  rw [← hNx, ← hKv, hK]
  field_simp

/-! ### Values in a normed space -/

section Vec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lagrange interpolant of the values `y i` at the nodes `v i`, with values in `E`:
`∑ᵢ ℓᵢ(t) • yᵢ`. -/
noncomputable def lagrangeVec {n : ℕ} (v : Fin n → ℝ) (y : Fin n → E) (t : ℝ) : E :=
  ∑ i, (Lagrange.basis Finset.univ v i).eval t • y i

/-- A continuous linear functional turns `lagrangeVec` into the scalar Lagrange interpolant.
Proof: routine (`Lagrange.interpolate_apply`, linearity of `φ`). -/
theorem apply_lagrangeVec {n : ℕ} (φ : E →L[ℝ] ℝ) (v : Fin n → ℝ) (y : Fin n → E) (t : ℝ) :
    φ (lagrangeVec v y t) = (Lagrange.interpolate Finset.univ v (φ ∘ y)).eval t := by
  simp only [lagrangeVec, map_sum, map_smul, smul_eq_mul, Lagrange.interpolate_apply,
    eval_finsetSum, eval_mul, eval_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The `n`-th iterated derivative commutes with a continuous linear functional.
Proof: routine (`ContinuousLinearMap.iteratedFDeriv_comp_left`). -/
theorem iteratedDeriv_clm_comp {n : ℕ} (φ : E →L[ℝ] ℝ) {f : ℝ → E} {ξ : ℝ}
    (hf : ContDiffAt ℝ n f ξ) : iteratedDeriv n (φ ∘ f) ξ = φ (iteratedDeriv n f ξ) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    φ.iteratedFDeriv_comp_left hf le_rfl]
  rfl

/-- Error of vector-valued Lagrange interpolation: if `‖f⁽ⁿ⁾‖ ≤ M` on `(a, b)`, then
`‖f x − lagrangeVec v (f ∘ v) x‖ ≤ M / n! · |∏ (x − vᵢ)|`, for `f` that is `Cⁿ` on `[a, b]` and
distinct nodes `vᵢ ∈ [a, b]`, `x ∈ [a, b]`.
Proof: routine (a functional `φ` of norm `≤ 1` with `φ e = ‖e‖` for the error `e`; apply
`exists_lagrange_error_eq` to `φ ∘ f`, whose `n`-th derivative is `φ (f⁽ⁿ⁾)` of norm `≤ M`). -/
theorem norm_sub_lagrangeVec_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b)) {v : Fin n → ℝ} (hv : Function.Injective v)
    (hva : ∀ i, v i ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) {M : ℝ}
    (hM : ∀ t ∈ Ioo a b, ‖iteratedDeriv n f t‖ ≤ M) :
    ‖f x - lagrangeVec v (f ∘ v) x‖ ≤ M / n.factorial * |∏ i, (x - v i)| := by
  obtain ⟨φ, hφ, hφe⟩ := exists_dual_vector'' ℝ (f x - lagrangeVec v (f ∘ v) x)
  have hg : ContDiffOn ℝ n (φ ∘ f) (Icc a b) := φ.contDiff.comp_contDiffOn hf
  obtain ⟨ξ, hξ, hξe⟩ := exists_lagrange_error_eq hn hab hg hv hva hx
  have hξf : ContDiffAt ℝ n f ξ := hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
  have hφe' : φ (f x - lagrangeVec v (f ∘ v) x) = ‖f x - lagrangeVec v (f ∘ v) x‖ := by
    simpa using hφe
  have hlhs : (φ ∘ f) x - (Lagrange.interpolate Finset.univ v ((φ ∘ f) ∘ v)).eval x =
      ‖f x - lagrangeVec v (f ∘ v) x‖ := by
    rw [← hφe', map_sub, apply_lagrangeVec]
    rfl
  rw [← hlhs, hξe, iteratedDeriv_clm_comp φ hξf]
  have hD : |φ (iteratedDeriv n f ξ)| ≤ M :=
    calc |φ (iteratedDeriv n f ξ)| = ‖φ (iteratedDeriv n f ξ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖iteratedDeriv n f ξ‖ := φ.le_opNorm _
      _ ≤ 1 * M := mul_le_mul hφ (hM ξ hξ) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc φ (iteratedDeriv n f ξ) / n.factorial * ∏ i, (x - v i)
      ≤ |φ (iteratedDeriv n f ξ) / n.factorial * ∏ i, (x - v i)| := le_abs_self _
    _ = |φ (iteratedDeriv n f ξ)| / n.factorial * |∏ i, (x - v i)| := by
        rw [abs_mul, abs_div, abs_of_pos hfac]
    _ ≤ M / n.factorial * |∏ i, (x - v i)| := by gcongr

end Vec

end SciLean.Theory.Interp
