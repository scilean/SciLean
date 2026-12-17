/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Internal.Theory.Legendre
public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.Seminorm
public import SciLean.Interpolation.Internal.Theory.Lagrange
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Gauss–Legendre: the exact nodes and weights

The exact `n`-point Gauss–Legendre rule on `[-1, 1]`: nodes are the roots of `Pₙ`, weights are the
integrals of the Lagrange basis polynomials (interpolatory weights). The rule is exact on degree
`< 2n` (`gaussLegendre_exact`), its nodes lie in `(-1, 1)` and its weights are positive and sum to
`2` (`gaussLegendre_nodes_weights`), and the weights are `2 / ((1 - xᵢ²) Pₙ'(xᵢ)²)`
(`gaussLegendreWeights_eq_formula`). Nodes within `δ` of the exact ones with formula weights give
an error `≤ C δ` for `δ < δ₀`, with existential constants (`gaussLegendre_perturb_sum`,
`gaussLegendre_perturb_exact`, `gaussLegendre_perturb_composite`). Mathlib only: no NumLean,
no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Polynomial

/-- The exact Gauss–Legendre nodes: the roots of `Pₙ` in increasing order. The `else` branch
never happens: `card_roots_toFinset_legendre` proves that `Pₙ` has `n` distinct real roots. -/
noncomputable def gaussLegendreNodes (n : ℕ) (i : Fin n) : ℝ :=
  if h : (legendre n).roots.toFinset.card = n then
    (legendre n).roots.toFinset.orderEmbOfFin h i
  else 0

/-- The exact Gauss–Legendre weights: the integrals over `[-1, 1]` of the Lagrange basis
polynomials of the nodes `gaussLegendreNodes n` (interpolatory weights). -/
noncomputable def gaussLegendreWeights (n : ℕ) (i : Fin n) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLegendreNodes n) i).eval x

/-- The classical weight formula `2 / ((1 - x²) Pₙ'(x)²)`, evaluated at any `x`. At the exact
nodes it equals `gaussLegendreWeights` (`gaussLegendreWeights_eq_formula`). -/
noncomputable def gaussLegendreWeightFormula (n : ℕ) (x : ℝ) : ℝ :=
  2 / ((1 - x ^ 2) * ((Polynomial.derivative (legendre n)).eval x) ^ 2)

/-! ### The exact nodes -/

/-- The nodes are the increasing enumeration of the `n` distinct roots of `Pₙ`.
Proof: routine (`card_roots_toFinset_legendre`). -/
theorem gaussLegendreNodes_eq (n : ℕ) :
    gaussLegendreNodes n =
      (legendre n).roots.toFinset.orderEmbOfFin (card_roots_toFinset_legendre n) := by
  funext i
  unfold gaussLegendreNodes
  simp only [card_roots_toFinset_legendre, ↓reduceDIte]

/-- The nodes are strictly increasing. Proof: routine (`gaussLegendreNodes_eq`). -/
theorem gaussLegendreNodes_strictMono (n : ℕ) : StrictMono (gaussLegendreNodes n) := by
  rw [gaussLegendreNodes_eq]
  exact (Finset.orderEmbOfFin _ _).strictMono

/-- The nodes are roots of `Pₙ`. Proof: routine (`gaussLegendreNodes_eq`). -/
theorem eval_legendre_gaussLegendreNodes (n : ℕ) (i : Fin n) :
    (legendre n).eval (gaussLegendreNodes n i) = 0 := by
  rw [gaussLegendreNodes_eq]
  have h := Finset.orderEmbOfFin_mem _ (card_roots_toFinset_legendre n) i
  exact (Polynomial.mem_roots (legendre_ne_zero n)).mp (Multiset.mem_toFinset.mp h)

/-- The nodes lie in `(-1, 1)`. Proof: routine (`mem_Ioo_of_isRoot_legendre`). -/
theorem gaussLegendreNodes_mem_Ioo (n : ℕ) (i : Fin n) :
    gaussLegendreNodes n i ∈ Set.Ioo (-1 : ℝ) 1 :=
  mem_Ioo_of_isRoot_legendre (eval_legendre_gaussLegendreNodes n i)

/-- The nodes are simple roots: `Pₙ'` does not vanish there.
Proof: routine (`nodup_roots_legendre`: root multiplicity `1`). -/
theorem eval_derivative_legendre_gaussLegendreNodes_ne_zero (n : ℕ) (i : Fin n) :
    (Polynomial.derivative (legendre n)).eval (gaussLegendreNodes n i) ≠ 0 := by
  classical
  intro hd
  have hlt : 1 < (legendre n).rootMultiplicity (gaussLegendreNodes n i) :=
    (one_lt_rootMultiplicity_iff_isRoot (legendre_ne_zero n)).mpr
      ⟨eval_legendre_gaussLegendreNodes n i, hd⟩
  have hle := Multiset.nodup_iff_count_le_one.mp (nodup_roots_legendre n)
    (gaussLegendreNodes n i)
  rw [count_roots] at hle
  omega

/-- A strictly increasing enumeration of roots of `Pₙ` is the node sequence.
Proof: routine (the increasing enumeration of a finset is unique). -/
theorem eq_gaussLegendreNodes_of_strictMono {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hr : ∀ i, (legendre n).eval (x i) = 0) : x = gaussLegendreNodes n := by
  rw [gaussLegendreNodes_eq]
  exact Finset.orderEmbOfFin_unique (card_roots_toFinset_legendre n)
    (fun i => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (legendre_ne_zero n)).mpr (hr i)))
    hx

/-! ### Exactness, interior nodes and positive weights -/

/-- The weighted node sum of a polynomial of degree `< n` is its integral over `[-1, 1]`
(interpolatory weights). Proof: routine (`Lagrange.eq_interpolate`, the nodes are distinct). -/
theorem sum_weights_mul_eval_of_degree_lt (n : ℕ) (r : Polynomial ℝ) (hr : r.degree < n) :
    ∑ i, gaussLegendreWeights n i * r.eval (gaussLegendreNodes n i) =
      ∫ x in (-1 : ℝ)..1, r.eval x := by
  have hinj : Set.InjOn (gaussLegendreNodes n) (Finset.univ : Finset (Fin n)) :=
    (gaussLegendreNodes_strictMono n).injective.injOn
  have hdeg : r.degree < (Finset.univ : Finset (Fin n)).card := by simpa using hr
  have hr' := Lagrange.eq_interpolate hinj hdeg
  conv_rhs => rw [hr']
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    ((Lagrange.basis _ _ i).continuous.const_mul _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, gaussLegendreWeights, mul_comm]

/-- The exact rule integrates polynomials of degree `< 2n` exactly on `[-1, 1]`.
Proof: routine (`p = Pₙ q + r`; `∫ Pₙ q = 0` by orthogonality and `Pₙ` vanishes at the nodes;
`r` has degree `< n`). -/
theorem sum_weights_mul_eval_eq_integral (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ)
    (hp : p.natDegree < 2 * n) :
    ∑ i, gaussLegendreWeights n i * p.eval (gaussLegendreNodes n i) =
      ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hP : legendre n ≠ 0 := legendre_ne_zero n
  set q := p / legendre n
  set r := p % legendre n
  have hdiv : legendre n * q + r = p := EuclideanDomain.div_add_mod p (legendre n)
  have hrdeg : r.degree < n := by
    have := degree_mod_lt p hP
    rwa [degree_eq_natDegree hP, natDegree_legendre] at this
  have hrnat : r.natDegree < n := by
    by_cases hr0 : r = 0
    · rw [hr0, natDegree_zero]; exact hn
    · exact (natDegree_lt_iff_degree_lt hr0).mpr hrdeg
  have hqdeg : q.natDegree < n := by
    by_cases hq0 : q = 0
    · rw [hq0, natDegree_zero]; exact hn
    have h1 : (legendre n * q).natDegree = n + q.natDegree := by
      rw [natDegree_mul hP hq0, natDegree_legendre]
    have h2 : (legendre n * q).natDegree < 2 * n := by
      have : legendre n * q = p - r := by rw [← hdiv]; ring
      rw [this]
      exact (natDegree_sub_le _ _).trans_lt (max_lt hp (by omega))
    omega
  calc ∑ i, gaussLegendreWeights n i * p.eval (gaussLegendreNodes n i)
      = ∑ i, gaussLegendreWeights n i * r.eval (gaussLegendreNodes n i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hdiv, eval_add, eval_mul, eval_legendre_gaussLegendreNodes, zero_mul, zero_add]
    _ = ∫ x in (-1 : ℝ)..1, r.eval x := sum_weights_mul_eval_of_degree_lt n r hrdeg
    _ = ∫ x in (-1 : ℝ)..1, p.eval x := by
        conv_rhs => rw [← hdiv]
        simp only [eval_add, eval_mul]
        have hc : Continuous fun x => (legendre n).eval x * q.eval x :=
          (legendre n).continuous.mul q.continuous
        rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
          (r.continuous.intervalIntegrable _ _), integral_legendre_mul_eq_zero n q hqdeg, zero_add]

/-- The exact `n`-point Gauss–Legendre rule integrates polynomials of degree `< 2n` exactly on any
`[a, b]`. Proof: planned (`p = Pₙ q + r` with orthogonality of `Pₙ` and interpolation of `r` on
`[-1, 1]`, then the affine map onto `[a, b]`). -/
theorem gaussLegendre_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ) (hp : p.natDegree < 2 * n)
    (a b : ℝ) :
    ruleApply (gaussLegendreNodes n) (gaussLegendreWeights n) p.eval a b =
      ∫ x in a..b, p.eval x := by
  set c := (b - a) / 2 with hc
  set d := (a + b) / 2 with hd
  set p' := p.comp (C d + C c * X) with hp'
  have hdeg : p'.natDegree < 2 * n := by
    refine lt_of_le_of_lt (natDegree_comp_le.trans ?_) hp
    have : (C d + C c * X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    simpa using Nat.mul_le_mul_left p.natDegree this
  have hsum := sum_weights_mul_eval_eq_integral n hn p' hdeg
  simp only [hp', eval_comp, eval_add, eval_mul, eval_C, eval_X] at hsum
  unfold ruleApply
  simp only [smul_eq_mul]
  rw [← hc, ← hd, hsum]
  by_cases hc0 : c = 0
  · have hab : b = a := by rw [hc] at hc0; linarith
    rw [hc0, zero_mul, hab, intervalIntegral.integral_same]
  · have h := intervalIntegral.integral_comp_mul_add (f := fun x => p.eval x) (a := (-1 : ℝ))
      (b := 1) hc0 d
    rw [show c * -1 + d = a by rw [hc, hd]; ring, show c * 1 + d = b by rw [hc, hd]; ring,
      smul_eq_mul] at h
    simp only [add_comm d] at h ⊢
    rw [h, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

/-- The exact `n`-point Gauss–Legendre rule has nodes in `(-1, 1)`, positive weights, and the
weights sum to `2`. Proof: planned (the nodes are the roots of `Pₙ`; `wᵢ = ∑ⱼ wⱼ ℓᵢ(xⱼ)² = ∫ ℓᵢ²`
by exactness on degree `2n - 2`; the sum is exactness on `1`). -/
theorem gaussLegendre_nodes_weights (n : ℕ) (hn : 0 < n) :
    (∀ i, gaussLegendreNodes n i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, 0 < gaussLegendreWeights n i) ∧ ∑ i, gaussLegendreWeights n i = 2 := by
  have hinj : Set.InjOn (gaussLegendreNodes n) (Finset.univ : Finset (Fin n)) :=
    (gaussLegendreNodes_strictMono n).injective.injOn
  refine ⟨gaussLegendreNodes_mem_Ioo n, fun i => ?_, ?_⟩
  · set l := Lagrange.basis Finset.univ (gaussLegendreNodes n) i
    have hl : l.natDegree = n - 1 := by
      rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hdeg : (l ^ 2).natDegree < 2 * n := by
      refine (natDegree_pow_le).trans_lt ?_
      rw [hl]
      omega
    have hex := sum_weights_mul_eval_eq_integral n hn (l ^ 2) hdeg
    have hlhs : ∑ j, gaussLegendreWeights n j * (l ^ 2).eval (gaussLegendreNodes n j) =
        gaussLegendreWeights n i := by
      rw [Finset.sum_eq_single i]
      · rw [eval_pow, Lagrange.eval_basis_self hinj (Finset.mem_univ i), one_pow, mul_one]
      · intro j _ hji
        rw [eval_pow, Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j)]
        simp
      · simp
    rw [hlhs] at hex
    rw [hex]
    have hx := gaussLegendreNodes_mem_Ioo n i
    refine intervalIntegral.integral_pos (by norm_num) (l ^ 2).continuous.continuousOn
      (fun x _ => by rw [eval_pow]; positivity) ⟨gaussLegendreNodes n i, ⟨hx.1.le, hx.2.le⟩, ?_⟩
    rw [eval_pow, Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
    norm_num
  · have h := sum_weights_mul_eval_eq_integral n hn 1 (by simp; omega)
    simp only [eval_one, mul_one] at h
    rw [h]
    simp
    norm_num

/-! ### The weight formula -/

/-- At the exact nodes the weights are given by the classical formula
`wᵢ = 2 / ((1 - xᵢ²) Pₙ'(xᵢ)²)`. Proof: routine (with `q = Pₙ / (X - xᵢ)` of degree `n - 1`:
`q(xⱼ) = 0` for `j ≠ i` and `q(xᵢ) = Pₙ'(xᵢ)`, so exactness on `Pₙ' q` gives
`wᵢ Pₙ'(xᵢ)² = ∫ q Pₙ'`; integration by parts with `∫ q' Pₙ = 0` and `Pₙ(±1) = (±1)ⁿ` gives
`q(1) - (-1)ⁿ q(-1) = 1/(1 - xᵢ) + 1/(1 + xᵢ) = 2/(1 - xᵢ²)`). -/
theorem gaussLegendreWeights_eq_formula (n : ℕ) (hn : 0 < n) (i : Fin n) :
    gaussLegendreWeights n i = gaussLegendreWeightFormula n (gaussLegendreNodes n i) := by
  set P := legendre n with hPdef
  set x := gaussLegendreNodes n i with hxdef
  set q := P /ₘ (X - C x) with hqdef
  have hPq : (X - C x) * q = P :=
    mul_divByMonic_eq_iff_isRoot.mpr (eval_legendre_gaussLegendreNodes n i)
  have hqdeg : q.natDegree < n := by
    rw [hqdef, natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C, hPdef,
      natDegree_legendre]
    omega
  -- `q(xᵢ) = Pₙ'(xᵢ)` and `q(xⱼ) = 0` for `j ≠ i`
  have hqx : q.eval x = (derivative P).eval x := by
    have h := congrArg (fun p => (derivative p).eval x) hPq
    simpa [derivative_mul] using h
  have hqj : ∀ j, j ≠ i → q.eval (gaussLegendreNodes n j) = 0 := by
    intro j hj
    have h := congrArg (eval (gaussLegendreNodes n j)) hPq
    rw [eval_mul, eval_sub, eval_X, eval_C, hPdef, eval_legendre_gaussLegendreNodes] at h
    have hne : gaussLegendreNodes n j - x ≠ 0 :=
      sub_ne_zero.mpr ((gaussLegendreNodes_strictMono n).injective.ne hj)
    exact (mul_eq_zero.mp h).resolve_left hne
  -- exactness on `Pₙ' q`, of degree `2n - 2`
  have hdeg : (derivative P * q).natDegree < 2 * n := by
    refine natDegree_mul_le.trans_lt ?_
    have h1 := natDegree_derivative_le P
    have h2 : P.natDegree = n := natDegree_legendre n
    omega
  have hex := sum_weights_mul_eval_eq_integral n hn _ hdeg
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [eval_mul, hqj j hj, mul_zero, mul_zero])
    (by simp), eval_mul, hqx] at hex
  -- integration by parts: `∫ q Pₙ' = q(1) Pₙ(1) - q(-1) Pₙ(-1) - ∫ q' Pₙ`, and `∫ q' Pₙ = 0`
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun y => q.eval y) (v := fun y => P.eval y) (u' := fun y => (derivative q).eval y)
    (v' := fun y => (derivative P).eval y) (fun y _ => q.hasDerivAt y)
    (fun y _ => P.hasDerivAt y) ((derivative q).continuous.intervalIntegrable _ _)
    ((derivative P).continuous.intervalIntegrable _ _)
  have horth : ∫ y in (-1 : ℝ)..1, (derivative q).eval y * P.eval y = 0 := by
    rw [show (fun y => (derivative q).eval y * P.eval y) =
      fun y => P.eval y * (derivative q).eval y from funext fun y => mul_comm _ _]
    exact integral_legendre_mul_eq_zero n _
      ((natDegree_derivative_le q).trans_lt (by omega))
  rw [horth, sub_zero, hPdef, eval_one_legendre, eval_neg_one_legendre] at hparts
  simp only [eval_mul] at hex
  rw [show (fun y => (derivative P).eval y * q.eval y) =
    fun y => q.eval y * (derivative P).eval y from funext fun y => mul_comm _ _, hparts] at hex
  -- `(1 - x) q(1) = 1` and `(-1 - x) q(-1) = (-1)ⁿ`
  have h1 : (1 - x) * q.eval 1 = 1 := by
    have h := congrArg (eval 1) hPq
    rwa [eval_mul, eval_sub, eval_X, eval_C, hPdef, eval_one_legendre] at h
  have h2 : (-1 - x) * q.eval (-1) = (-1) ^ n := by
    have h := congrArg (eval (-1)) hPq
    rwa [eval_mul, eval_sub, eval_X, eval_C, hPdef, eval_neg_one_legendre] at h
  have hs : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hxI := gaussLegendreNodes_mem_Ioo n i
  have hd := eval_derivative_legendre_gaussLegendreNodes_ne_zero n i
  rw [← hxdef] at hxI hd hex
  have hden : (1 - x ^ 2) * ((derivative P).eval x) ^ 2 ≠ 0 := by
    have : 0 < 1 - x ^ 2 := by nlinarith [hxI.1, hxI.2]
    positivity
  unfold gaussLegendreWeightFormula
  rw [← hPdef, eq_div_iff hden]
  linear_combination (1 - x ^ 2) * hex + (1 + x) * h1 + (1 - x) * (-1) ^ n * h2 + (1 - x) * hs


/-! ### Perturbation of the exact rule

If the nodes are only known within `δ` of the exact ones and the weights are computed by the
formula at those nodes, the rule is off by at most `C δ`, for `δ < δ₀`. The constants are
existential: they come from local Lipschitz constants of the weight formula and a bound of the
integrand on the interval. -/

/-- The weight formula is smooth at the exact nodes (the denominator `(1 - x²) Pₙ'(x)²` does not
vanish there). Proof: routine (`ContDiffAt.div`, `Polynomial.contDiff_aeval`). -/
theorem contDiffAt_gaussLegendreWeightFormula (n : ℕ) (i : Fin n) :
    ContDiffAt ℝ 1 (gaussLegendreWeightFormula n) (gaussLegendreNodes n i) := by
  have hP : ContDiff ℝ 1 (fun x : ℝ => ((Polynomial.derivative (legendre n)).eval x)) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (Polynomial.derivative (legendre n)) 1
  have hden : ContDiffAt ℝ 1 (fun x : ℝ => (1 - x ^ 2) *
      ((Polynomial.derivative (legendre n)).eval x) ^ 2) (gaussLegendreNodes n i) :=
    ((contDiff_const.sub (contDiff_id.pow 2)).mul (hP.pow 2)).contDiffAt
  have hxI := gaussLegendreNodes_mem_Ioo n i
  have h1 : 0 < 1 - gaussLegendreNodes n i ^ 2 := by nlinarith [hxI.1, hxI.2]
  have hd := eval_derivative_legendre_gaussLegendreNodes_ne_zero n i
  exact contDiffAt_const.div hden (by positivity)

/-- Local control of the weight formula near the exact nodes: for `δ₀ > 0`, `L, W ≥ 0`, every
`x` within `δ₀` of the `i`-th exact node lies in `(-1, 1)`, and the formula changes by at most
`L |x - xᵢ|` from its value at the node, which is at most `W` in absolute value.
Proof: routine (`ContDiffAt.exists_lipschitzOnWith` at each of the finitely many nodes). -/
theorem exists_local_bounds_gaussLegendreWeightFormula (n : ℕ) (hn : 0 < n) :
    ∃ δ₀ L W : ℝ, 0 < δ₀ ∧ 0 ≤ L ∧ 0 ≤ W ∧
      (∀ i : Fin n, |gaussLegendreWeightFormula n (gaussLegendreNodes n i)| ≤ W) ∧
      ∀ (i : Fin n) (x : ℝ),
      |x - gaussLegendreNodes n i| < δ₀ → x ∈ Set.Ioo (-1 : ℝ) 1 ∧
        |gaussLegendreWeightFormula n x - gaussLegendreWeightFormula n (gaussLegendreNodes n i)|
          ≤ L * |x - gaussLegendreNodes n i| := by
  have hloc : ∀ i : Fin n, ∃ (ε : ℝ) (K : NNReal), 0 < ε ∧ ∀ x : ℝ,
      |x - gaussLegendreNodes n i| < ε → x ∈ Set.Ioo (-1 : ℝ) 1 ∧
        |gaussLegendreWeightFormula n x - gaussLegendreWeightFormula n (gaussLegendreNodes n i)|
          ≤ K * |x - gaussLegendreNodes n i| := by
    intro i
    obtain ⟨K, t, ht, hK⟩ := (contDiffAt_gaussLegendreWeightFormula n i).exists_lipschitzOnWith
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp ht
    have hxI := gaussLegendreNodes_mem_Ioo n i
    refine ⟨min ε₁ (min (gaussLegendreNodes n i + 1) (1 - gaussLegendreNodes n i)), K,
      lt_min hε₁ (lt_min (by linarith [hxI.1]) (by linarith [hxI.2])), fun x hx => ?_⟩
    have hx₁ : |x - gaussLegendreNodes n i| < ε₁ := hx.trans_le (min_le_left _ _)
    have hx₂ : |x - gaussLegendreNodes n i| < gaussLegendreNodes n i + 1 :=
      hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx₃ : |x - gaussLegendreNodes n i| < 1 - gaussLegendreNodes n i :=
      hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [(abs_lt.mp hx₂).1]
    · linarith [(abs_lt.mp hx₃).2]
    · have hxt : x ∈ t := hball (by simpa [Real.dist_eq] using hx₁)
      have hct : gaussLegendreNodes n i ∈ t := hball (by simpa using hε₁)
      have := hK.dist_le_mul x hxt _ hct
      simpa [Real.dist_eq] using this
  choose ε K hε hK using hloc
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne ε, ∑ i, (K i : ℝ),
    ∑ i, |gaussLegendreWeightFormula n (gaussLegendreNodes n i)|,
    (Finset.lt_inf'_iff hne).mpr fun i _ => hε i,
    Finset.sum_nonneg fun i _ => (K i).coe_nonneg, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i => Finset.single_le_sum (f := fun j => |gaussLegendreWeightFormula n
      (gaussLegendreNodes n j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i),
    fun i x hx => ?_⟩
  obtain ⟨hI, hL⟩ := hK i x (hx.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
  refine ⟨hI, hL.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  exact Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun j _ => (K j).coe_nonneg)
    (Finset.mem_univ i)

/-- The sum of the formula weights at the exact nodes is `2`.
Proof: routine (`gaussLegendreWeights_eq_formula`, `gaussLegendre_nodes_weights`). -/
theorem sum_gaussLegendreWeightFormula_nodes (n : ℕ) (hn : 0 < n) :
    ∑ i, gaussLegendreWeightFormula n (gaussLegendreNodes n i) = 2 := by
  rw [← (gaussLegendre_nodes_weights n hn).2.2]
  exact Finset.sum_congr rfl fun i _ => (gaussLegendreWeights_eq_formula n hn i).symm

/-- A `C¹` function on a compact interval is bounded and Lipschitz there.
Proof: routine (`ContDiffOn.exists_lipschitzOnWith`, `IsCompact.exists_bound_of_continuousOn`). -/
theorem exists_bound_lipschitz_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ (∀ y ∈ Set.Icc a b, ‖f y‖ ≤ M) ∧
      ∀ y ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, ‖f y - f y'‖ ≤ K * |y - y'| := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, K, le_max_right _ _, K.coe_nonneg, fun y hy => (hM y hy).trans
    (le_max_left _ _), fun y hy y' hy' => ?_⟩
  have := hK.dist_le_mul y hy y' hy'
  simpa [dist_eq_norm, Real.dist_eq] using this

/-- The perturbation estimate for one application of the rule on `[a, b]`: with nodes within `δ`
of the exact ones (`δ < δ₀`, `δ₀, L` as in `exists_local_bounds_gaussLegendreWeightFormula`) and
formula weights, `f` bounded by `M` and `K`-Lipschitz on a set `T` containing the image of
`(-1, 1)` under the affine map, the rule differs from the exact rule by at most
`(|b - a|/2) * n * (L M + W K |b - a|/2) * δ`. Proof: routine (triangle inequality per node). -/
theorem norm_ruleApply_perturb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (δ δ₀ L W M K : ℝ) (hL : 0 ≤ L) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hδ₀ : δ < δ₀)
    (hloc : ∀ (i : Fin n) (x : ℝ), |x - gaussLegendreNodes n i| < δ₀ → x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      |gaussLegendreWeightFormula n x - gaussLegendreWeightFormula n (gaussLegendreNodes n i)|
        ≤ L * |x - gaussLegendreNodes n i|)
    (hWb : ∀ i, |gaussLegendreWeightFormula n (gaussLegendreNodes n i)| ≤ W)
    (x : Fin n → ℝ) (hx : ∀ i, |x i - gaussLegendreNodes n i| ≤ δ)
    (f : ℝ → E) (a b : ℝ) (T : Set ℝ)
    (hT : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (a + b) / 2 + (b - a) / 2 * t ∈ T)
    (hfM : ∀ y ∈ T, ‖f y‖ ≤ M)
    (hfK : ∀ y ∈ T, ∀ y' ∈ T, ‖f y - f y'‖ ≤ K * |y - y'|) :
    ‖ruleApply x (fun i => gaussLegendreWeightFormula n (x i)) f a b -
        ruleApply (gaussLegendreNodes n) (fun i => gaussLegendreWeightFormula n
          (gaussLegendreNodes n i)) f a b‖ ≤
      |b - a| / 2 * (n * (L * M + W * K * (|b - a| / 2))) * δ := by
  have hδ0 : ∀ i, 0 ≤ δ := fun i => (abs_nonneg _).trans (hx i)
  set c := (b - a) / 2 with hc
  have hterm : ∀ i : Fin n, ‖gaussLegendreWeightFormula n (x i) •
        f ((a + b) / 2 + c * x i) -
      gaussLegendreWeightFormula n (gaussLegendreNodes n i) •
        f ((a + b) / 2 + c * gaussLegendreNodes n i)‖ ≤ (L * M + W * K * |c|) * δ := by
    intro i
    have hxd : |x i - gaussLegendreNodes n i| < δ₀ := lt_of_le_of_lt (hx i) hδ₀
    obtain ⟨hxI, hFx⟩ := hloc i (x i) hxd
    have hxsI := gaussLegendreNodes_mem_Ioo n i
    have hy := hT _ hxI
    have hy0 := hT _ hxsI
    have hdi := hx i
    set F₁ := gaussLegendreWeightFormula n (x i)
    set F₀ := gaussLegendreWeightFormula n (gaussLegendreNodes n i)
    set y₁ := (a + b) / 2 + c * x i
    set y₀ := (a + b) / 2 + c * gaussLegendreNodes n i
    have e : F₁ • f y₁ - F₀ • f y₀ = (F₁ - F₀) • f y₁ + F₀ • (f y₁ - f y₀) := by
      rw [sub_smul, smul_sub]; abel
    have hyy : |y₁ - y₀| ≤ |c| * δ := by
      have : y₁ - y₀ = c * (x i - gaussLegendreNodes n i) := by simp only [y₁, y₀]; ring
      rw [this, abs_mul]
      exact mul_le_mul_of_nonneg_left hdi (abs_nonneg _)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |F₁ - F₀| * ‖f y₁‖ ≤ L * δ * M :=
      mul_le_mul (hFx.trans (mul_le_mul_of_nonneg_left hdi hL)) (hfM _ hy) (norm_nonneg _)
        (mul_nonneg hL (hδ0 i))
    have h2 : |F₀| * ‖f y₁ - f y₀‖ ≤ W * (K * (|c| * δ)) :=
      mul_le_mul (hWb i) ((hfK _ hy _ hy0).trans (mul_le_mul_of_nonneg_left hyy hK))
        (norm_nonneg _) hW
    nlinarith [h1, h2]
  unfold ruleApply
  rw [← hc, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    show |b - a| / 2 = |c| by rw [hc, abs_div, abs_two]]
  have hsum : ‖∑ i, (gaussLegendreWeightFormula n (x i) • f ((a + b) / 2 + c * x i) -
        gaussLegendreWeightFormula n (gaussLegendreNodes n i) •
          f ((a + b) / 2 + c * gaussLegendreNodes n i))‖ ≤ n * ((L * M + W * K * |c|) * δ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc |c| * _ ≤ |c| * (n * ((L * M + W * K * |c|) * δ)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = _ := by ring

/-- The exact weights are the formula at the exact nodes, as functions.
Proof: routine (`gaussLegendreWeights_eq_formula`). -/
theorem gaussLegendreWeights_eq_formula_fun (n : ℕ) (hn : 0 < n) :
    gaussLegendreWeights n = fun i => gaussLegendreWeightFormula n (gaussLegendreNodes n i) :=
  funext (gaussLegendreWeights_eq_formula n hn)

/-- A point of `(-1, 1)` is mapped by the affine map of `[a, b]` into `[min a b, max a b]`.
Proof: routine. -/
theorem affine_mem_Icc_min_max (a b t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (a + b) / 2 + (b - a) / 2 * t ∈ Set.Icc (min a b) (max a b) := by
  obtain ⟨h1, h2⟩ := ht
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith

/-- The weights computed by the formula at nodes within `δ` of the exact ones sum to `2` up to
`C δ`, for `δ < δ₀` (existential `C`, `δ₀`).
Proof: routine (local Lipschitz bound of the formula at each node, triangle inequality). -/
theorem gaussLegendre_perturb_sum (n : ℕ) (hn : 0 < n) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → ∀ x : Fin n → ℝ,
      (∀ i, |x i - gaussLegendreNodes n i| ≤ δ) →
        |∑ i, gaussLegendreWeightFormula n (x i) - 2| ≤ C * δ := by
  obtain ⟨δ₀, L, W, hδ₀, hL, hW, hWb, hloc⟩ := exists_local_bounds_gaussLegendreWeightFormula n hn
  refine ⟨n * L, δ₀, hδ₀, fun δ hδ x hx => ?_⟩
  rw [← sum_gaussLegendreWeightFormula_nodes n hn, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |gaussLegendreWeightFormula n (x i) -
        gaussLegendreWeightFormula n (gaussLegendreNodes n i)|
      ≤ ∑ _i : Fin n, L * δ := Finset.sum_le_sum fun i _ =>
        (hloc i (x i) (lt_of_le_of_lt (hx i) hδ)).2.trans
          (mul_le_mul_of_nonneg_left (hx i) hL)
    _ = n * L * δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The rule with nodes within `δ` of the exact ones and formula weights integrates a polynomial
of degree `< 2n` up to `C δ`, for `δ < δ₀` (existential `C`, `δ₀`).
Proof: routine (`norm_ruleApply_perturb_le` with `T = [min a b, max a b]`, and
`gaussLegendre_exact` for the exact rule). -/
theorem gaussLegendre_perturb_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ)
    (hp : p.natDegree < 2 * n) (a b : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → ∀ x : Fin n → ℝ,
      (∀ i, |x i - gaussLegendreNodes n i| ≤ δ) →
        |ruleApply x (fun i => gaussLegendreWeightFormula n (x i)) p.eval a b -
          ∫ t in a..b, p.eval t| ≤ C * δ := by
  obtain ⟨δ₀, L, W, hδ₀, hL, hW, hWb, hloc⟩ := exists_local_bounds_gaussLegendreWeightFormula n hn
  have hpc : ContDiffOn ℝ 1 (fun y => p.eval y) (Set.Icc (min a b) (max a b)) := by
    have : ContDiff ℝ 1 (fun y : ℝ => p.eval y) := by
      simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
    exact this.contDiffOn
  obtain ⟨M, K, hM, hK, hfM, hfK⟩ := exists_bound_lipschitz_of_contDiffOn hpc
  refine ⟨|b - a| / 2 * (n * (L * M + W * K * (|b - a| / 2))), δ₀, hδ₀,
    fun δ hδ x hx => ?_⟩
  have hexact := gaussLegendre_exact n hn p hp a b
  rw [gaussLegendreWeights_eq_formula_fun n hn] at hexact
  rw [← hexact]
  have := norm_ruleApply_perturb_le n δ δ₀ L W M K hL hW hK hδ
    hloc hWb x hx (fun y => p.eval y) a b
    (Set.Icc (min a b) (max a b)) (affine_mem_Icc_min_max a b) hfM hfK
  simpa [Real.norm_eq_abs] using this

/-- The `k`-th of `m` equal subintervals of `[a, b]` (`a ≤ b`) lies in `[a, b]`: the affine image
of `(-1, 1)` stays inside. Proof: routine. -/
theorem affine_subinterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin m)
    (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ((a + k * ((b - a) / m)) + (a + (k + 1) * ((b - a) / m))) / 2 +
        ((a + (k + 1) * ((b - a) / m)) - (a + k * ((b - a) / m))) / 2 * t ∈ Set.Icc a b := by
  obtain ⟨h1, h2⟩ := ht
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; exact k.elim0)
  have hh : 0 ≤ (b - a) / m := div_nonneg (by linarith) hm.le
  have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmh : (m : ℝ) * ((b - a) / m) = b - a := by field_simp
  set h := (b - a) / m
  constructor
  · nlinarith [mul_nonneg hk0 hh, mul_nonneg hh (by linarith : 0 ≤ 1 + t)]
  · nlinarith [mul_nonneg hh (by linarith : 0 ≤ 1 - t), mul_nonneg hh (sub_nonneg.mpr hk)]

/-- The composite rule with nodes within `δ` of the exact ones and formula weights differs from
the composite exact rule by at most `C δ`, for `δ < δ₀` (existential `C`, `δ₀`), for a `C¹`
integrand on `[a, b]`.
Proof: routine (`norm_ruleApply_perturb_le` on each subinterval with `T = [a, b]`). -/
theorem gaussLegendre_perturb_composite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n m : ℕ) (hn : 0 < n) (f : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → ∀ x : Fin n → ℝ,
      (∀ i, |x i - gaussLegendreNodes n i| ≤ δ) →
        ‖ruleComposite x (fun i => gaussLegendreWeightFormula n (x i)) m f a b -
          ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b‖ ≤ C * δ := by
  obtain ⟨δ₀, L, W, hδ₀, hL, hW, hWb, hloc⟩ :=
    exists_local_bounds_gaussLegendreWeightFormula n hn
  obtain ⟨M, K, hM, hK, hfM, hfK⟩ := exists_bound_lipschitz_of_contDiffOn hf
  set h := (b - a) / m with hh
  have hh0 : 0 ≤ h := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hh]
    · exact div_nonneg (by linarith) (by exact_mod_cast hm.le)
  refine ⟨m * (h / 2 * (n * (L * M + W * K * (h / 2)))), δ₀, hδ₀, fun δ hδ x hx => ?_⟩
  rw [gaussLegendreWeights_eq_formula_fun n hn]
  unfold ruleComposite
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin m, _ ≤ ∑ _k : Fin m, h / 2 * (n * (L * M + W * K * (h / 2))) * δ :=
        Finset.sum_le_sum fun k _ => by
          have hk : (a + (k + 1) * h) - (a + k * h) = h := by ring
          have := norm_ruleApply_perturb_le n δ δ₀ L W M K hL hW hK hδ hloc hWb x hx f
            (a + k * h) (a + (k + 1) * h) (Set.Icc a b)
            (affine_subinterval_mem_Icc hab m k) hfM hfK
          rwa [hk, abs_of_nonneg hh0] at this
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The perturbation bound `gaussLegendre_perturb_composite` in a continuous seminorm `p`
(existential `C`, `δ₀`).
Proof: routine (`p ≤ K ‖·‖`, `Seminorm.bound_of_continuous_normedSpace`). -/
theorem gaussLegendre_perturb_composite_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : Seminorm ℝ E) (hp : Continuous p) (n m : ℕ) (hn : 0 < n) (f : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → ∀ x : Fin n → ℝ,
      (∀ i, |x i - gaussLegendreNodes n i| ≤ δ) →
        p (ruleComposite x (fun i => gaussLegendreWeightFormula n (x i)) m f a b -
          ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b) ≤ C * δ := by
  obtain ⟨K, hK0, hK⟩ := p.bound_of_continuous_normedSpace hp
  obtain ⟨C, δ₀, hδ₀, hC⟩ := gaussLegendre_perturb_composite n m hn f a b hab hf
  refine ⟨K * C, δ₀, hδ₀, fun δ hδ x hx => ?_⟩
  calc _ ≤ K * ‖ruleComposite x (fun i => gaussLegendreWeightFormula n (x i)) m f a b -
          ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b‖ := hK _
    _ ≤ K * (C * δ) := mul_le_mul_of_nonneg_left (hC δ hδ x hx) hK0.le
    _ = K * C * δ := by ring

/-! ### The error of the exact rule: Hermite interpolation at the nodes -/

section HermiteError

open Set SciLean.Theory.Interp

/-- A polynomial of degree `< 2n` with a double root at each of `n` distinct points is zero. -/
private theorem eq_zero_of_double_roots {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) {p : ℝ[X]}
    (hp : p.degree < 2 * n) (h0 : ∀ i, p.eval (t i) = 0)
    (h1 : ∀ i, (derivative p).eval (t i) = 0) : p = 0 := by
  by_contra hne
  have hdvd : ∀ i, (X - C (t i)) ^ 2 ∣ p := fun i =>
    (le_rootMultiplicity_iff hne).1 ((one_lt_rootMultiplicity_iff_isRoot hne).2 ⟨h0 i, h1 i⟩)
  have hcop : Pairwise fun i j => IsCoprime ((X - C (t i)) ^ 2) ((X - C (t j)) ^ 2) :=
    fun i j hij => ((pairwise_coprime_X_sub_C ht) hij).pow
  have hprod : ∏ i, (X - C (t i)) ^ 2 ∣ p := Fintype.prod_dvd_of_coprime hcop hdvd
  have hdeg := natDegree_le_of_dvd hprod hne
  rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hdeg
  have := (degree_eq_natDegree hne) ▸ hp
  have : p.natDegree < 2 * n := by exact_mod_cast this
  omega

/-- Hermite interpolation: values `y` and slopes `d` at `n` distinct points are matched by a
polynomial of degree `< 2n`. -/
private theorem exists_hermite {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) (y d : Fin n → ℝ) :
    ∃ H : ℝ[X], H.degree < 2 * n ∧ ∀ i, H.eval (t i) = y i ∧ (derivative H).eval (t i) = d i := by
  let L : degreeLT ℝ (2 * n) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    LinearMap.prod (LinearMap.pi fun i => (leval (t i)).comp (degreeLT ℝ (2 * n)).subtype)
      (LinearMap.pi fun i => ((leval (t i)).comp derivative).comp (degreeLT ℝ (2 * n)).subtype)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h := Prod.ext_iff.1 hp
    apply Subtype.ext
    refine eq_zero_of_double_roots ht (mem_degreeLT.1 p.2) (fun i => ?_) (fun i => ?_)
    · simpa [L] using congrFun h.1 i
    · simpa [L] using congrFun h.2 i
  have hrank : Module.finrank ℝ (degreeLT ℝ (2 * n)) =
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
    rw [(degreeLTEquiv ℝ (2 * n)).finrank_eq, Module.finrank_prod]; simp; ring
  have : FiniteDimensional ℝ (degreeLT ℝ (2 * n)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (2 * n)).symm
  obtain ⟨H, hH⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj (y, d)
  refine ⟨H, mem_degreeLT.1 H.2, fun i => ⟨?_, ?_⟩⟩
  · simpa [L] using congrFun (Prod.ext_iff.1 hH).1 i
  · simpa [L] using congrFun (Prod.ext_iff.1 hH).2 i

/-- The Hermite interpolation error: for `g ∈ C²ⁿ[l, r]` and `H` of degree `< 2n` matching `g`
and `g'` at `n` increasing points of `(l, r)`, `g x - H(x) = g⁽²ⁿ⁾(ξ)/(2n)! · ∏ᵢ (x - tᵢ)²`. -/
private theorem exists_hermite_error_eq {n : ℕ} (hn : 1 ≤ n) {l r : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * n) g (Icc l r)) {t : Fin n → ℝ} (ht : StrictMono t)
    (htI : ∀ i, t i ∈ Ioo l r) {H : ℝ[X]} (hH : H.degree < 2 * n)
    (hH0 : ∀ i, H.eval (t i) = g (t i)) (hH1 : ∀ i, (derivative H).eval (t i) = deriv g (t i))
    {x : ℝ} (hx : x ∈ Icc l r) :
    ∃ ξ ∈ Ioo l r, g x - H.eval x =
      iteratedDeriv (2 * n) g ξ / (2 * n).factorial * ∏ i, (x - t i) ^ 2 := by
  have hlr : l < r := (htI ⟨0, hn⟩).1.trans (htI ⟨0, hn⟩).2
  by_cases hnode : ∃ j, x = t j
  · obtain ⟨j, rfl⟩ := hnode
    refine ⟨(l + r) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hH0, sub_self, Finset.prod_eq_zero (Finset.mem_univ j) (by ring), mul_zero]
  push Not at hnode
  set N1 := Lagrange.nodal (Finset.univ : Finset (Fin n)) t with hN1
  set N2 := N1 ^ 2 with hN2
  have hN1t : ∀ i, N1.eval (t i) = 0 := fun i => Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  have hN2x : N2.eval x = ∏ i, (x - t i) ^ 2 := by
    rw [hN2, eval_pow, hN1, Lagrange.eval_nodal, Finset.prod_pow]
  have hN2x0 : N2.eval x ≠ 0 := by
    rw [hN2x]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hnode i))
  set K := (g x - H.eval x) / N2.eval x with hK
  set φ : ℝ → ℝ := fun s => g s - H.eval s - K * N2.eval s with hφ
  have hφt : ∀ i, φ (t i) = 0 := fun i => by
    simp only [hφ, hN2, eval_pow, hN1t, hH0]; ring
  have hφx : φ x = 0 := by simp only [hφ, hK]; field_simp; ring
  have hφc : ContDiffOn ℝ (2 * n) φ (Icc l r) :=
    (hg.sub (contDiff_eval H _).contDiffOn).sub
      ((contDiff_const.mul (contDiff_eval N2 _)).contDiffOn)
  -- `φ'` vanishes at the nodes
  have hφ't : ∀ i, deriv φ (t i) = 0 := by
    intro i
    have hgd : DifferentiableAt ℝ g (t i) :=
      (hg.contDiffAt (Icc_mem_nhds (htI i).1 (htI i).2)).differentiableAt (by norm_cast; omega)
    have hd : HasDerivAt φ (deriv g (t i) - (derivative H).eval (t i) -
        K * (derivative N2).eval (t i)) (t i) :=
      (hgd.hasDerivAt.sub (H.hasDerivAt _)).sub ((N2.hasDerivAt _).const_mul K)
    rw [hd.deriv, hH1, hN2, derivative_pow]
    simp [hN1t]
  -- the `n + 1` sorted zeros of `φ`, and Rolle between them
  set P : Finset ℝ := insert x (Finset.univ.image t) with hP
  have hPcard : P.card = n + 1 := by
    rw [hP, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ ht.injective,
      Finset.card_univ, Fintype.card_fin]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i e => hnode i e.symm
  set u := P.orderEmbOfFin hPcard with hu
  have huP : ∀ k, u k ∈ P := fun k => P.orderEmbOfFin_mem hPcard k
  have huI : ∀ k, u k ∈ Icc l r := by
    intro k
    have := huP k
    simp only [hP, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at this
    rcases this with h | ⟨j, h⟩
    · rw [h]; exact hx
    · rw [← h]; exact Ioo_subset_Icc_self (htI j)
  have huz : ∀ k, φ (u k) = 0 := by
    intro k
    have := huP k
    simp only [hP, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at this
    rcases this with h | ⟨j, h⟩
    · rw [h]; exact hφx
    · rw [← h]; exact hφt j
  have hrolle : ∀ j : Fin n, ∃ c ∈ Ioo (u j.castSucc) (u j.succ), deriv φ c = 0 := by
    intro j
    exact exists_deriv_eq_zero (u.strictMono Fin.castSucc_lt_succ)
      (hφc.continuousOn.mono (Icc_subset_Icc (huI _).1 (huI _).2))
      (by rw [huz, huz])
  choose c hc hcz using hrolle
  have hcI : ∀ j, c j ∈ Ioo l r := fun j =>
    ⟨lt_of_le_of_lt (huI _).1 (hc j).1, lt_of_lt_of_le (hc j).2 (huI _).2⟩
  have hcmono : StrictMono c := by
    intro j j' hjj
    have h1 : u j.succ ≤ u j'.castSucc :=
      u.monotone (Fin.le_def.2 (by simp; omega))
    exact (hc j).2.trans_le h1 |>.trans (hc j').1
  -- the `2n` zeros of `φ'`: the Rolle points and the nodes
  set Z : Finset ℝ := Finset.univ.image c ∪ Finset.univ.image t with hZ
  have hdisj : Disjoint (Finset.univ.image c) (Finset.univ.image t) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨j, rfl⟩ i hi
    have htP : t i ∈ P := by simp [hP]
    obtain ⟨k, hk⟩ : ∃ k, u k = t i := by
      have : t i ∈ Set.range u := by rw [hu, Finset.range_orderEmbOfFin]; exact htP
      exact this
    have h1 := (hc j).1
    have h2 := (hc j).2
    rw [← hi, ← hk] at h1 h2
    have := u.lt_iff_lt.1 h1
    have := u.lt_iff_lt.1 h2
    simp [Fin.lt_def] at *
    omega
  have hZcard : Z.card = 2 * n - 1 + 1 := by
    rw [hZ, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hcmono.injective,
      Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
    omega
  set v := Z.orderEmbOfFin hZcard with hv
  have hvZ : ∀ k, v k ∈ Z := fun k => Z.orderEmbOfFin_mem hZcard k
  have hZI : ∀ z ∈ Z, z ∈ Ioo l r ∧ deriv φ z = 0 := by
    intro z hz
    simp only [hZ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨hcI j, hcz j⟩
    · exact ⟨htI i, hφ't i⟩
  -- the generalized Rolle theorem for `φ'` on `[v 0, v last]`
  have hsub : Icc (v 0) (v (Fin.last _)) ⊆ Ioo l r :=
    Icc_subset_Ioo (hZI _ (hvZ 0)).1.1 (hZI _ (hvZ _)).1.2
  have hψ : ContDiffOn ℝ (2 * n - 1 : ℕ) (deriv φ) (Icc (v 0) (v (Fin.last _))) := by
    refine ((hφc.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo ?_).mono hsub
    exact_mod_cast (by omega : 2 * n - 1 + 1 ≤ 2 * n)
  obtain ⟨ξ, hξ, hξz⟩ := exists_iteratedDeriv_eq_zero_of_zeros (by omega) hψ v.strictMono
    (fun k => ⟨v.monotone (Fin.zero_le _), v.monotone (Fin.le_last _)⟩)
    (fun k => (hZI _ (hvZ k)).2)
  have hξI : ξ ∈ Ioo l r := hsub (Ioo_subset_Icc_self hξ)
  refine ⟨ξ, hξI, ?_⟩
  have hφξ : iteratedDeriv (2 * n) φ ξ = 0 := by
    rw [show 2 * n = 2 * n - 1 + 1 by omega, iteratedDeriv_succ']
    exact hξz
  -- the `2n`-th derivative of `φ`
  have hgξ : ContDiffAt ℝ (2 * n) g ξ := hg.contDiffAt (Icc_mem_nhds hξI.1 hξI.2)
  have hHn : derivative^[2 * n] H = 0 := iterate_derivative_eq_zero_of_degree_lt hH
  have hNn : derivative^[2 * n] N2 = C ((2 * n).factorial : ℝ) := by
    refine iterate_derivative_monic (Lagrange.nodal_monic.pow 2) ?_
    rw [hN2, natDegree_pow, hN1, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin,
      mul_comm]
  have hφξ' : iteratedDeriv (2 * n) φ ξ = iteratedDeriv (2 * n) g ξ - K * (2 * n).factorial := by
    have e1 : φ = (fun s => g s - H.eval s) - fun s => K * N2.eval s := rfl
    have e2 : (fun s => g s - H.eval s) = g - fun s => H.eval s := rfl
    rw [e1, iteratedDeriv_sub (hgξ.sub (contDiff_eval H _).contDiffAt)
      (contDiff_const.mul (contDiff_eval N2 _)).contDiffAt, e2,
      iteratedDeriv_sub hgξ (contDiff_eval H _).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_eval, iteratedDeriv_eval, hHn, hNn]
    simp
  rw [hφξ] at hφξ'
  have hKv : K = iteratedDeriv (2 * n) g ξ / (2 * n).factorial := by
    field_simp
    linarith
  rw [← hN2x, ← hKv, hK]
  field_simp



/-- `Pₙ = lc · ∏ᵢ (X - xᵢ)` over the Gauss–Legendre nodes. -/
private theorem legendre_eq_prod (n : ℕ) :
    legendre n = C (legendre n).leadingCoeff * ∏ i, (X - C (gaussLegendreNodes n i)) := by
  have hnd := nodup_roots_legendre n
  have hcard : Multiset.card (legendre n).roots = (legendre n).natDegree := by
    rw [natDegree_legendre, ← Multiset.toFinset_card_of_nodup hnd]
    exact card_roots_toFinset_legendre n
  have himg : Finset.univ.image (gaussLegendreNodes n) = (legendre n).roots.toFinset := by
    rw [gaussLegendreNodes_eq, Finset.image_orderEmbOfFin_univ]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  congr 1
  rw [← Finset.prod_image (f := fun a => X - C a)
    (fun i _ j _ h => (gaussLegendreNodes_strictMono n).injective h), himg]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

/-- `∫ₗʳ ∏ᵢ (x - tᵢ)² = (r - l)²ⁿ⁺¹ (n!)⁴ / ((2n + 1) ((2n)!)²)` at the Gauss–Legendre nodes
`tᵢ` of `[l, r]`. -/
private theorem integral_prod_sq_gaussLegendreNodes (n : ℕ) (l r : ℝ) :
    ∫ x in l..r, ∏ i, (x - ((l + r) / 2 + (r - l) / 2 * gaussLegendreNodes n i)) ^ 2 =
      (r - l) ^ (2 * n + 1) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 2)) := by
  set c := (r - l) / 2 with hc
  set d := (l + r) / 2 with hd
  set lc := (legendre n).leadingCoeff with hlc
  have hlc0 : lc ≠ 0 := leadingCoeff_ne_zero.2 (legendre_ne_zero n)
  -- on `[-1, 1]`
  have hprod : ∀ s : ℝ, ∏ i, (s - gaussLegendreNodes n i) ^ 2 = ((legendre n).eval s) ^ 2 / lc ^ 2 := by
    intro s
    have h := congrArg (eval s) (legendre_eq_prod n)
    rw [eval_mul, eval_C, eval_prod] at h
    simp only [eval_sub, eval_X, eval_C] at h
    rw [Finset.prod_pow, h, ← hlc]
    field_simp
  have hstd : ∫ s in (-1 : ℝ)..1, ∏ i, (s - gaussLegendreNodes n i) ^ 2 =
      2 / (2 * n + 1) / lc ^ 2 := by
    simp_rw [hprod]
    rw [intervalIntegral.integral_div, integral_legendre_sq]
  rcases eq_or_ne c 0 with hc0 | hc0
  · have hrl : r = l := by rw [hc] at hc0; linarith
    subst hrl
    simp
  -- the affine change of variables `x = c s + d`
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun x => ∏ i, (x - (d + c * gaussLegendreNodes n i)) ^ 2) (a := (-1 : ℝ)) (b := 1) hc0 d
  rw [show c * -1 + d = l by rw [hc, hd]; ring, show c * 1 + d = r by rw [hc, hd]; ring,
    smul_eq_mul] at hsub
  have hint : ∀ s : ℝ, ∏ i, (c * s + d - (d + c * gaussLegendreNodes n i)) ^ 2 =
      c ^ (2 * n) * ∏ i, (s - gaussLegendreNodes n i) ^ 2 := by
    intro s
    rw [show c ^ (2 * n) = ∏ _i : Fin n, c ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  simp_rw [hint] at hsub
  rw [intervalIntegral.integral_const_mul, hstd] at hsub
  have hval : ∫ x in l..r, ∏ i, (x - (d + c * gaussLegendreNodes n i)) ^ 2 =
      c * (c ^ (2 * n) * (2 / (2 * n + 1) / lc ^ 2)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [hval, hlc, leadingCoeff_legendre]
  have hB := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hB
  have hB' : ((2 * n).choose n : ℝ) * n.factorial * n.factorial = (2 * n).factorial := by
    exact_mod_cast hB
  rw [← hB', show r - l = 2 * c by rw [hc]; ring]
  have hF : (n.factorial : ℝ) ≠ 0 := by positivity
  have hC : ((2 * n).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  field_simp
  ring_nf


/-- One subinterval: the exact Gauss–Legendre rule on `[l, r]` errs by at most
`(r - l)²ⁿ⁺¹ (n!)⁴ / ((2n + 1) ((2n)!)³) M` for `|g⁽²ⁿ⁾| ≤ M` on `(l, r)`. -/
private theorem abs_ruleApply_gaussLegendre_sub_integral_le {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hg : ContDiffOn ℝ (2 * n) g (Icc l r)) {M : ℝ}
    (hM : ∀ ξ ∈ Ioo l r, |iteratedDeriv (2 * n) g ξ| ≤ M) :
    |ruleApply (gaussLegendreNodes n) (gaussLegendreWeights n) g l r - ∫ x in l..r, g x| ≤
      (r - l) ^ (2 * n + 1) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M := by
  set t : Fin n → ℝ := fun i => (l + r) / 2 + (r - l) / 2 * gaussLegendreNodes n i with htdef
  have hc : 0 < (r - l) / 2 := by linarith
  have ht : StrictMono t := fun i j hij => by
    have := gaussLegendreNodes_strictMono n hij
    simp only [htdef]; nlinarith
  have htI : ∀ i, t i ∈ Ioo l r := by
    intro i
    obtain ⟨h1, h2⟩ := gaussLegendreNodes_mem_Ioo n i
    constructor <;> simp only [htdef] <;> nlinarith
  obtain ⟨H, hHdeg, hH⟩ := exists_hermite ht.injective (fun i => g (t i)) (fun i => deriv g (t i))
  have hHnat : H.natDegree < 2 * n := by
    rcases eq_or_ne H 0 with h0 | h0
    · rw [h0, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt h0).2 hHdeg
  -- the rule does not see the difference between `g` and `H`
  have hQ : ruleApply (gaussLegendreNodes n) (gaussLegendreWeights n) g l r =
      ∫ x in l..r, H.eval x := by
    rw [← gaussLegendre_exact n hn H hHnat l r]
    unfold ruleApply
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : H.eval ((l + r) / 2 + (r - l) / 2 * gaussLegendreNodes n i) =
        g ((l + r) / 2 + (r - l) / 2 * gaussLegendreNodes n i) := (hH i).1
    simp only [h1]
  have hgi : IntervalIntegrable g MeasureTheory.volume l r :=
    hg.continuousOn.intervalIntegrable_of_Icc hlr.le
  have hHi : IntervalIntegrable (fun x => H.eval x) MeasureTheory.volume l r :=
    (contDiff_eval H 0).continuous.intervalIntegrable _ _
  rw [hQ, ← intervalIntegral.integral_sub hHi hgi]
  -- the pointwise Hermite bound
  have hpt : ∀ x ∈ Icc l r, |H.eval x - g x| ≤
      M / (2 * n).factorial * ∏ i, (x - t i) ^ 2 := by
    intro x hx
    obtain ⟨ξ, hξ, he⟩ := exists_hermite_error_eq hn hg ht htI hHdeg (fun i => (hH i).1)
      (fun i => (hH i).2) hx
    rw [abs_sub_comm, he, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg (x - t i)),
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * n).factorial)]
    gcongr
    exact hM ξ hξ
  calc _ ≤ ∫ x in l..r, |H.eval x - g x| := intervalIntegral.abs_integral_le_integral_abs hlr.le
    _ ≤ ∫ x in l..r, M / (2 * n).factorial * ∏ i, (x - t i) ^ 2 := by
        refine intervalIntegral.integral_mono_on hlr.le ?_ ?_ hpt
        · exact ((hHi.sub hgi).abs)
        · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_prod_sq_gaussLegendreNodes]
        have : (0 : ℝ) < (2 * n).factorial := by positivity
        field_simp

/-- The composite bound for a scalar integrand. -/
private theorem abs_gaussLegendre_composite_error_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (g : ℝ → ℝ)
    (a b : ℝ) (hab : a ≤ b) (hg : ContDiffOn ℝ (2 * n) g (Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Icc a b, |iteratedDerivWithin (2 * n) g (Icc a b) x| ≤ M) :
    |ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m g a b -
        ∫ x in a..b, g x| ≤
      (b - a) * ((b - a) / m) ^ (2 * n) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M := by
  rcases hab.lt_or_eq with hlt | rfl
  swap
  · simp [ruleComposite, ruleApply]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set h := (b - a) / m with hh
  have hh0 : 0 < h := div_pos (by linarith) hmR
  set pt : ℕ → ℝ := fun k => a + k * h with hpt
  have hptm : pt m = b := by simp only [hpt, hh]; field_simp; ring
  have hpt_le : ∀ k ≤ m, a ≤ pt k ∧ pt k ≤ b := fun k hk => by
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    rw [← hptm]; simp only [hpt]; nlinarith
  have hgi : IntervalIntegrable g MeasureTheory.volume a b :=
    hg.continuousOn.intervalIntegrable_of_Icc hlt.le
  have hsub : ∀ k < m, Set.uIcc (pt k) (pt (k + 1)) ⊆ Set.uIcc a b := by
    intro k hk
    rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le (by simp only [hpt]; push_cast; nlinarith)]
    exact Icc_subset_Icc (hpt_le k hk.le).1 (hpt_le (k + 1) hk).2
  have hint : ∫ x in a..b, g x = ∑ k ∈ Finset.range m, ∫ x in pt k..pt (k + 1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k hk => hgi.mono_set (hsub k hk)), hptm]
    simp [hpt]
  have hrule : ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m g a b =
      ∑ k ∈ Finset.range m,
        ruleApply (gaussLegendreNodes n) (gaussLegendreWeights n) g (pt k) (pt (k + 1)) := by
    rw [ruleComposite, Fin.sum_univ_eq_sum_range
      (fun k => ruleApply (gaussLegendreNodes n) (gaussLegendreWeights n) g (a + k * h)
        (a + (k + 1) * h)) m]
    simp [hpt]
  rw [hrule, hint, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range m, |ruleApply (gaussLegendreNodes n) (gaussLegendreWeights n) g
          (pt k) (pt (k + 1)) - ∫ x in pt k..pt (k + 1), g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range m, h ^ (2 * n + 1) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have hlen : pt (k + 1) - pt k = h := by simp only [hpt]; push_cast; ring
        have hlr : pt k < pt (k + 1) := by linarith
        rw [← hlen]
        refine abs_ruleApply_gaussLegendre_sub_integral_le hn hlr
          (hg.mono (Icc_subset_Icc (hpt_le k hk'.le).1 (hpt_le (k + 1) hk').2)) fun ξ hξ => ?_
        have hξI : ξ ∈ Ioo a b :=
          ⟨lt_of_le_of_lt (hpt_le k hk'.le).1 hξ.1, lt_of_lt_of_le hξ.2 (hpt_le (k + 1) hk').2⟩
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
          (hg.contDiffAt (Icc_mem_nhds hξI.1 hξI.2)) (Ioo_subset_Icc_self hξI)]
        exact hM ξ (Ioo_subset_Icc_self hξI)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show b - a = m * h by simp only [hh]; field_simp]
        ring

/-- Error of the composite exact `n`-point Gauss–Legendre rule with `m` subintervals, for an
integrand in `C^{2n}[a, b]` whose `2n`-th derivative within `[a, b]` has norm `≤ M` there:
`(b - a) h^{2n} (n!)⁴ / ((2n + 1) ((2n)!)³) M`, `h = (b - a)/m`. The derivative is the one within
`[a, b]`, which `ContDiffOn` controls up to the endpoints (the global `iteratedDeriv` need not exist
there). Proof: on each subinterval the rule integrates the Hermite interpolant `H` of `f` at the
nodes exactly (`gaussLegendre_exact`), so its error is `∫ (H - f)`, bounded pointwise by
`M/(2n)! ∏ (x - tᵢ)²` (generalized Rolle on `f - H - K ∏ (· - tᵢ)²`), whose integral is the
explicit constant (`integral_legendre_sq`); a dual vector reduces values in `E` to scalars. -/
theorem gaussLegendre_composite_error_le_within {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (f : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * n) f (Set.Icc a b) x‖ ≤ M) :
    ‖ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b -
        ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ (2 * n) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M := by
  rcases hab.lt_or_eq with hlt | rfl
  swap
  · simp [ruleComposite, ruleApply]
  set v := ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b -
    ∫ x in a..b, f x with hv_def
  obtain ⟨φ, hφ, hφv⟩ := exists_dual_vector'' ℝ v
  have hint : IntervalIntegrable f MeasureTheory.volume a b :=
    hf.continuousOn.intervalIntegrable_of_Icc hab
  have hcomp : φ v = ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m (φ ∘ f) a b -
      ∫ x in a..b, (φ ∘ f) x := by
    rw [hv_def, map_sub, ← φ.intervalIntegral_comp_comm hint]
    congr 1
    simp only [ruleComposite, ruleApply, map_sum, map_smul, Function.comp_apply]
  have hf' : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) f (Set.Icc a b) := by exact_mod_cast hf
  have hφf : ContDiffOn ℝ (2 * n) (φ ∘ f) (Set.Icc a b) := φ.contDiff.comp_contDiffOn hf
  have hD : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (2 * n) (φ ∘ f) (Set.Icc a b) x| ≤ M := by
    intro x hx
    have h1 := hM x hx
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      φ.iteratedFDerivWithin_comp_left (hf' x hx) (uniqueDiffOn_Icc hlt) hx le_rfl]
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin] at h1
    calc _ = ‖φ (iteratedFDerivWithin ℝ (2 * n) f (Set.Icc a b) x fun _ => 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖iteratedFDerivWithin ℝ (2 * n) f (Set.Icc a b) x fun _ => 1‖ := φ.le_opNorm _
      _ ≤ 1 * M := mul_le_mul hφ h1 (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hv : ‖v‖ = φ v := by simpa using hφv.symm
  calc ‖v‖ = φ v := hv
    _ ≤ |φ v| := le_abs_self _
    _ ≤ _ := hcomp ▸ abs_gaussLegendre_composite_error_le n m hn hm (φ ∘ f) a b hab hφf M hD

end HermiteError

/-- Error of the composite exact `n`-point Gauss–Legendre rule with `m` subintervals, for an
integrand in `C^{2n}[a, b]` with values in a real Banach space, measured in a continuous seminorm
`p`, with `p (f^{(2n)}) ≤ M` on `[a, b]`: `(b - a) h^{2n} (n!)⁴ / ((2n + 1) ((2n)!)³) M`,
`h = (b - a)/m`.
Proof: routine (a functional `φ` with `φ v = p v` and `|φ w| ≤ p w`, `exists_dual_le_seminorm`,
reduces it to the scalar `gaussLegendre_composite_error_le_within` for `φ ∘ f`, whose derivative
within `[a, b]` is bounded by `seminorm_iteratedDerivWithin_le`; for `a = b` both sides are `0`). -/
theorem gaussLegendre_composite_error_le_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (f : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, p (iteratedDeriv (2 * n) f x) ≤ M) :
    p (ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b -
        ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ (2 * n) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M := by
  rcases hab.lt_or_eq with hlt | rfl
  swap
  · simp [ruleComposite, ruleApply]
  set v := ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b -
    ∫ x in a..b, f x with hv_def
  obtain ⟨φ, hφv, hφp⟩ := exists_dual_le_seminorm p hp v
  have hint : IntervalIntegrable f MeasureTheory.volume a b :=
    hf.continuousOn.intervalIntegrable_of_Icc hab
  have hcomp : φ v = ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m (φ ∘ f) a b -
      ∫ x in a..b, (φ ∘ f) x := by
    rw [hv_def, map_sub, ← φ.intervalIntegral_comp_comm hint]
    congr 1
    simp only [ruleComposite, ruleApply, map_sum, map_smul, Function.comp_apply]
  have hf' : ContDiffOn ℝ ((2 * n : ℕ) : WithTop ℕ∞) f (Set.Icc a b) := by exact_mod_cast hf
  have hφf : ContDiffOn ℝ (2 * n) (φ ∘ f) (Set.Icc a b) := φ.contDiff.comp_contDiffOn hf
  have hD : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * n) (φ ∘ f) (Set.Icc a b) x‖ ≤ M := by
    intro x hx
    have hfD := seminorm_iteratedDerivWithin_le p hp (2 * n) f hlt hf' M hM x hx
    rw [Real.norm_eq_abs, iteratedDerivWithin_eq_iteratedFDerivWithin,
      φ.iteratedFDerivWithin_comp_left (hf' x hx) (uniqueDiffOn_Icc hlt) hx le_rfl]
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin] at hfD
    exact (hφp _).trans hfD
  calc p v = φ v := hφv.symm
    _ ≤ ‖φ v‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ _ := hcomp ▸ gaussLegendre_composite_error_le_within n m hn hm (φ ∘ f) a b hab hφf M hD

/-- Error of the composite exact `n`-point Gauss–Legendre rule with `m` subintervals, for an
integrand in `C^{2n}[a, b]` with `‖f^{(2n)}‖ ≤ M`: `(b - a) h^{2n} (n!)⁴ / ((2n + 1) ((2n)!)³) M`,
`h = (b - a)/m`. Proof: routine (`gaussLegendre_composite_error_le_seminorm` for the norm
seminorm). -/
theorem gaussLegendre_composite_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (f : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * n) f x‖ ≤ M) :
    ‖ruleComposite (gaussLegendreNodes n) (gaussLegendreWeights n) m f a b -
        ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ (2 * n) *
        ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M :=
  gaussLegendre_composite_error_le_seminorm (normSeminorm ℝ E) continuous_norm n m hn hm f a b hab
    hf M hM

/-! ### Sign-changing brackets capture the roots -/

/-- A bracket `(c - δ, c + δ)` on whose endpoints `Pₙ` has opposite signs contains a root of `Pₙ`.
Proof: routine (intermediate value theorem). -/
theorem exists_root_of_bracket (n : ℕ) (c δ : ℝ) (hδ : 0 < δ)
    (hsign : (legendre n).eval (c - δ) * (legendre n).eval (c + δ) < 0) :
    ∃ r ∈ Set.Ioo (c - δ) (c + δ), (legendre n).eval r = 0 := by
  have hle : c - δ ≤ c + δ := by linarith
  have hcon : ContinuousOn (fun t => (legendre n).eval t) (Set.Icc (c - δ) (c + δ)) :=
    (legendre n).continuous.continuousOn
  rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h0 : (0 : ℝ) ∈ Set.Ioo ((legendre n).eval (c + δ)) ((legendre n).eval (c - δ)) := ⟨hb, ha⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hle hcon h0
    exact ⟨r, hr, hr0⟩
  · have h0 : (0 : ℝ) ∈ Set.Ioo ((legendre n).eval (c - δ)) ((legendre n).eval (c + δ)) := ⟨ha, hb⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hle hcon h0
    exact ⟨r, hr, hr0⟩

/-- The roots found in the brackets: they are strictly increasing, and they are all the roots of
`Pₙ`, which has exactly `n` of them.
Proof: routine (the brackets are ordered and disjoint; `Pₙ` has at most `n` roots). -/
private theorem exists_roots_of_brackets {n : ℕ} (x : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hord : ∀ i j : Fin n, i < j → x i + δ < x j - δ)
    (hsign : ∀ i, (legendre n).eval (x i - δ) * (legendre n).eval (x i + δ) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (x i - δ) (x i + δ)) ∧
      (legendre n).roots.toFinset = Finset.univ.image r := by
  choose r hr hr0 using fun i => exists_root_of_bracket n (x i) δ hδ (hsign i)
  have hmono : StrictMono r := fun i j hij =>
    calc r i < x i + δ := (hr i).2
      _ < x j - δ := hord i j hij
      _ < r j := (hr j).1
  have hsub : Finset.univ.image r ⊆ (legendre n).roots.toFinset := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (legendre_ne_zero n)).mpr (hr0 i))
  have hcard : (legendre n).roots.toFinset.card ≤ (Finset.univ.image r).card := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    calc (legendre n).roots.toFinset.card ≤ (legendre n).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (legendre n).natDegree := Polynomial.card_roots' _
      _ = n := natDegree_legendre n
  exact ⟨r, hmono, hr, (Finset.eq_of_subset_of_card_le hsub hcard).symm⟩

/-- Disjoint sign-changing brackets `[xᵢ - δ, xᵢ + δ]` capture all `n` roots of `Pₙ`: it has exactly
`n` distinct roots. Proof: routine (`exists_roots_of_brackets`). -/
theorem card_roots_toFinset_legendre_of_brackets {n : ℕ} (x : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hord : ∀ i j : Fin n, i < j → x i + δ < x j - δ)
    (hsign : ∀ i, (legendre n).eval (x i - δ) * (legendre n).eval (x i + δ) < 0) :
    (legendre n).roots.toFinset.card = n := by
  obtain ⟨r, hmono, -, hroots⟩ := exists_roots_of_brackets x δ hδ hord hsign
  rw [hroots, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
    Fintype.card_fin]

/-- Each node `xᵢ` of disjoint sign-changing brackets is within `δ` of the `i`-th exact
Gauss–Legendre node (the `i`-th smallest root of `Pₙ`).
Proof: routine (`exists_roots_of_brackets`; the increasing enumeration of a finset is unique). -/
theorem abs_sub_gaussLegendreNodes_lt_of_brackets {n : ℕ} (x : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hord : ∀ i j : Fin n, i < j → x i + δ < x j - δ)
    (hsign : ∀ i, (legendre n).eval (x i - δ) * (legendre n).eval (x i + δ) < 0) :
    ∀ i, |x i - gaussLegendreNodes n i| < δ := by
  obtain ⟨r, hmono, hr, hroots⟩ := exists_roots_of_brackets x δ hδ hord hsign
  have hcard := card_roots_toFinset_legendre_of_brackets x δ hδ hord hsign
  have hnodes : gaussLegendreNodes n = r := by
    funext i
    unfold gaussLegendreNodes
    simp only [hcard, ↓reduceDIte]
    have := Finset.orderEmbOfFin_unique hcard (f := r)
      (fun i => by rw [hroots]; exact Finset.mem_image_of_mem r (Finset.mem_univ i)) hmono
    rw [← this]
  intro i
  rw [hnodes, abs_lt]
  have := hr i
  constructor <;> linarith [this.1, this.2]

end SciLean.Theory.Quad
