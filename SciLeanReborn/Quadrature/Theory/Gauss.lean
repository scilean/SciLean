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
integrals of the Lagrange basis polynomials (interpolatory weights). Mathlib only: no NumLean, no
`Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Quad

open Polynomial

/-- The exact Gauss–Legendre nodes: the roots of `Pₙ` in increasing order. The `else` branch
never happens: a later theorem proves that `Pₙ` has `n` distinct real roots. -/
noncomputable def gaussLegendreNodes (n : ℕ) (i : Fin n) : ℝ :=
  if h : (legendre n).roots.toFinset.card = n then
    (legendre n).roots.toFinset.orderEmbOfFin h i
  else 0

/-- The exact Gauss–Legendre weights: the integrals over `[-1, 1]` of the Lagrange basis
polynomials of the nodes `gaussLegendreNodes n` (interpolatory weights). -/
noncomputable def gaussLegendreWeights (n : ℕ) (i : Fin n) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLegendreNodes n) i).eval x

/-- The classical weight formula `2 / ((1 - x²) Pₙ'(x)²)`, evaluated at any `x`. At the exact
nodes it equals `gaussLegendreWeights`. -/
noncomputable def gaussLegendreWeightFormula (n : ℕ) (x : ℝ) : ℝ :=
  2 / ((1 - x ^ 2) * ((Polynomial.derivative (legendre n)).eval x) ^ 2)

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
