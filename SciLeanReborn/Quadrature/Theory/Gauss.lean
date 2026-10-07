module

public import SciLeanReborn.Quadrature.Theory.Legendre
public import SciLeanReborn.Quadrature.Theory.Rule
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
(`gaussLegendreWeights_eq_formula`). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Quad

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

/-! ### Sign-changing brackets capture the roots -/

/-- A bracket `(c - δ, c + δ)` on whose endpoints `Pₙ` has opposite signs contains a root of `Pₙ`.
Proof: routine (intermediate value theorem). -/
theorem exists_root_of_bracket (n : ℕ) (c δ : ℝ) (hδ : 0 < δ)
    (hsign : (legendre n).eval (c - δ) * (legendre n).eval (c + δ) < 0) :
    ∃ r ∈ Set.Ioo (c - δ) (c + δ), (legendre n).eval r = 0 := by
  have hle : c - δ ≤ c + δ := by linarith
  have hcont : ContinuousOn (fun t => (legendre n).eval t) (Set.Icc (c - δ) (c + δ)) :=
    (legendre n).continuous.continuousOn
  rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h0 : (0 : ℝ) ∈ Set.Ioo ((legendre n).eval (c + δ)) ((legendre n).eval (c - δ)) := ⟨hb, ha⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hle hcont h0
    exact ⟨r, hr, hr0⟩
  · have h0 : (0 : ℝ) ∈ Set.Ioo ((legendre n).eval (c - δ)) ((legendre n).eval (c + δ)) := ⟨ha, hb⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hle hcont h0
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

end SciLeanReborn.Theory.Quad
