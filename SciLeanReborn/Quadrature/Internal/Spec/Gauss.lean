module

public import SciLeanReborn.Quadrature.Types
public import SciLeanReborn.Quadrature.Internal.Impl.Rule
public import SciLeanReborn.Quadrature.Internal.Impl.Gauss
public import SciLeanReborn.Quadrature.Internal.Spec.Rule
public import SciLeanReborn.Quadrature.Internal.Theory.Rule
public import SciLeanReborn.Quadrature.Internal.Theory.Gauss
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Spec: Gauss–Legendre

`Impl.Quad.Rule.gaussLegendre` satisfies the Gauss–Legendre theorems of `SciLeanReborn.Quadrature`,
at `ℝ`: the a posteriori check certifies the computed rule, and the perturbation theorem about the
exact rule gives the quadrature statements.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad SciLeanReborn.Impl.LinearAlgebra SciLeanReborn.Spec.LinearAlgebra

/-! ### `legendreEval` at `ℝ` -/

/-- The loop `legendreLoop` started at step `k + 1` from the values of `Pₖ, P'ₖ, Pₖ₊₁, P'ₖ₊₁`
returns the values of `Pₖ₊₁₊fuel` and its derivative.
Proof: routine (induction on `fuel`, with Bonnet's recurrence and its derivative form). -/
theorem legendreLoop_real (x : ℝ) (fuel : ℕ) :
    ∀ k : ℕ, Impl.Quad.legendreLoop x fuel (k + 1)
        ((Theory.Quad.legendre k).eval x) ((Polynomial.derivative (Theory.Quad.legendre k)).eval x)
        ((Theory.Quad.legendre (k + 1)).eval x)
        ((Polynomial.derivative (Theory.Quad.legendre (k + 1))).eval x) =
      ((Theory.Quad.legendre (k + 1 + fuel)).eval x,
        (Polynomial.derivative (Theory.Quad.legendre (k + 1 + fuel))).eval x) := by
  induction fuel with
  | zero => intro k; rfl
  | succ fuel ih =>
    intro k
    have hp := congrArg (Polynomial.eval x) (Theory.Quad.legendre_succ_succ k)
    have hd := congrArg (Polynomial.eval x) (Theory.Quad.derivative_legendre_succ_succ k)
    simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, smul_eq_mul] at hp hd
    have e : k + 1 + (fuel + 1) = k + 1 + 1 + fuel := by omega
    rw [e, ← ih (k + 1)]
    simp only [Impl.Quad.legendreLoop]
    have hk : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hk0 : ((k : ℝ) + 2) ≠ 0 := by positivity
    congr 2
    · rw [hk, div_eq_iff hk0]
      push_cast
      linarith
    · rw [hk, div_eq_iff hk0]
      push_cast
      linarith

/-- At `ℝ`, `legendreEval n x` is `(Pₙ(x), P'ₙ(x))`.
Proof: routine (`legendreLoop_real`). -/
theorem legendreEval_real (n : ℕ) (x : ℝ) :
    Impl.Quad.legendreEval n x = ((Theory.Quad.legendre n).eval x,
      (Polynomial.derivative (Theory.Quad.legendre n)).eval x) := by
  cases n with
  | zero => simp [Impl.Quad.legendreEval, Theory.Quad.legendre_zero]
  | succ n =>
    have h := legendreLoop_real x n 0
    simpa [Impl.Quad.legendreEval, Theory.Quad.legendre_zero, Theory.Quad.legendre_one,
      add_comm] using h

/-! ### The check at `ℝ` -/

/-- `Nat.all n f = true` means that `f i h = true` for every `i < n`.
Proof: routine (induction on `n`). -/
theorem nat_all_imp : ∀ (n : ℕ) (f : (i : ℕ) → i < n → Bool), Nat.all n f = true →
    ∀ i (h : i < n), f i h = true := by
  intro n
  induction n with
  | zero => intro f _ i h; omega
  | succ n ih =>
    intro f hf i h
    rw [Nat.all_succ, Bool.and_eq_true] at hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact ih _ hf.1 i hlt
    · exact hf.2

/-- What the check `gaussLegendreCheck` says about `nodes` at `ℝ`: `0 < δ`, for every node `x`
`-1 < x - δ`, `x + δ < 1`, `Pₙ` changes sign on `[x - δ, x + δ]` and `0 < (1 - x²) P'ₙ(x)²`, and
the brackets are disjoint and increasing. Proof: routine (`rlt_real`, `legendreEval_real`; the
check compares only neighbours, the rest follows by transitivity). -/
theorem gaussLegendreCheck_real {n : ℕ} (δ : ℝ) (nodes : ℝ^[n])
    (h : Impl.Quad.Rule.gaussLegendreCheck n δ nodes = true) :
    0 < δ ∧
    (∀ i : Fin n, -1 < nodes[i] - δ ∧ nodes[i] + δ < 1 ∧
      (Theory.Quad.legendre n).eval (nodes[i] - δ) * (Theory.Quad.legendre n).eval (nodes[i] + δ) <
        0 ∧
      0 < (1 - nodes[i] ^ 2) *
        ((Polynomial.derivative (Theory.Quad.legendre n)).eval nodes[i]) ^ 2) ∧
    ∀ i j : Fin n, i < j → nodes[i] + δ < nodes[j] - δ := by
  unfold Impl.Quad.Rule.gaussLegendreCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  have hδ : 0 < δ := by simpa only [rlt_real, decide_eq_true_eq] using h0
  have hnode := nat_all_imp n _ hall
  refine ⟨hδ, fun i => ?_, ?_⟩
  · have hi := hnode i.1 i.2
    simp only [Impl.Quad.Rule.gaussLegendreCheckNode, Bool.and_eq_true, rlt_real,
      decide_eq_true_eq, legendreEval_real] at hi
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hi
    refine ⟨h1, h2, h3, ?_⟩
    have : nodes.get ⟨i.1, i.2⟩ = nodes[i] := rfl
    rw [this] at h4
    nlinarith [h4]
  · -- neighbours
    have hnb : ∀ i : ℕ, ∀ hi : i + 1 < n,
        nodes.get ⟨i, by omega⟩ + δ < nodes.get ⟨i + 1, hi⟩ - δ := by
      intro i hi
      have := hnode i (by omega)
      simp only [Impl.Quad.Rule.gaussLegendreCheckNode, Bool.and_eq_true, hi, dite_true,
        rlt_real, decide_eq_true_eq] at this
      exact this.2
    have key : ∀ d i : ℕ, ∀ hi : i + d + 1 < n,
        nodes.get ⟨i, by omega⟩ + δ < nodes.get ⟨i + d + 1, hi⟩ - δ := by
      intro d
      induction d with
      | zero => intro i hi; exact hnb i hi
      | succ d ih =>
        intro i hi
        have h1 := ih i (by omega)
        have h2 := hnb (i + d + 1) hi
        have e : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
        simp only [e]
        linarith
    intro i j hij
    obtain ⟨d, hd⟩ : ∃ d, j.1 = i.1 + d + 1 := ⟨j.1 - i.1 - 1, by have := Fin.lt_def.mp hij; omega⟩
    have := key d i.1 (by omega)
    have ej : (⟨i.1 + d + 1, by omega⟩ : Fin n) = j := Fin.ext hd.symm
    rw [ej] at this
    exact this

/-! ### The computed rule at `ℝ` -/

/-- A `.success` status means that the check holds for the computed nodes.
Proof: routine (unfold `gaussLegendre`). -/
theorem Rule.gaussLegendre_check_of_success (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    Impl.Quad.Rule.gaussLegendreCheck n δ (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes =
      true := by
  unfold Impl.Quad.Rule.gaussLegendre at h ⊢
  simp only at h ⊢
  split at h
  · assumption
  · exact absurd h (by simp)

/-- The computed weights are the classical formula at the computed nodes (whatever the status).
Proof: routine (`legendreEval_real`). -/
theorem Rule.gaussLegendre_weights_eq (n : ℕ) (δ : ℝ) (i : Fin n) :
    (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] =
      Theory.Quad.gaussLegendreWeightFormula n
        (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] := by
  have key : ∀ x : ℝ, 2 / ((1 - x * x) * ((Impl.Quad.legendreEval n x).2 *
      (Impl.Quad.legendreEval n x).2)) = Theory.Quad.gaussLegendreWeightFormula n x := by
    intro x
    rw [legendreEval_real]
    unfold Theory.Quad.gaussLegendreWeightFormula
    congr 1
    ring
  unfold Impl.Quad.Rule.gaussLegendre
  simp only
  rw [Tensor.getElem_ofFn]
  exact key _

/-- What `status = .success` says about the computed nodes `xᵢ` at `ℝ`: `0 < δ`; for every `i`,
`-1 < xᵢ - δ`, `xᵢ + δ < 1`, `Pₙ` changes sign on `[xᵢ - δ, xᵢ + δ]` and
`0 < (1 - xᵢ²) P'ₙ(xᵢ)²`; and `xᵢ + δ < xⱼ - δ` for `i < j`.
Proof: routine (`gaussLegendreCheck_real`). -/
theorem Rule.gaussLegendre_success_spec (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    0 < δ ∧
    (∀ i : Fin n, -1 < (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] - δ ∧
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] + δ < 1 ∧
      (Theory.Quad.legendre n).eval
          ((Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] - δ) *
        (Theory.Quad.legendre n).eval
          ((Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] + δ) < 0 ∧
      0 < (1 - (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] ^ 2) *
        ((Polynomial.derivative (Theory.Quad.legendre n)).eval
          (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i]) ^ 2) ∧
    ∀ i j : Fin n, i < j → (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] + δ <
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[j] - δ :=
  gaussLegendreCheck_real δ _ (Rule.gaussLegendre_check_of_success n δ h)

/-- A checked Gauss–Legendre rule is within `δ` of the exact one. Proof: routine. -/
theorem Rule.gaussLegendre_certified (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    (∀ i : Fin n, |(Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] -
        Theory.Quad.gaussLegendreNodes n i| < δ) ∧
    ∀ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] =
        Theory.Quad.gaussLegendreWeightFormula n
          (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] := by
  obtain ⟨hδ, hi, hord⟩ := Rule.gaussLegendre_success_spec n δ h
  exact ⟨Theory.Quad.abs_sub_gaussLegendreNodes_lt_of_brackets
    (fun i => (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i]) δ hδ hord
    fun i => (hi i).2.2.1, Rule.gaussLegendre_weights_eq n δ⟩

/-- The computed nodes of a `.success` rule lie in `(-1, 1)`. Proof: routine (the brackets lie in
`(-1, 1)`). -/
theorem Rule.gaussLegendre_nodes_mem_Ioo (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) (i : Fin n) :
    (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hδ, hi, -⟩ := Rule.gaussLegendre_success_spec n δ h
  obtain ⟨h1, h2, -⟩ := hi i
  exact ⟨by linarith, by linarith⟩

/-- The computed weights of a `.success` rule are positive. Proof: routine (the weight is
`2 / ((1 - x²) P'ₙ(x)²)` with a positive denominator, by the check). -/
theorem Rule.gaussLegendre_weights_pos (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) (i : Fin n) :
    0 < (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] := by
  obtain ⟨-, hi, -⟩ := Rule.gaussLegendre_success_spec n δ h
  rw [Rule.gaussLegendre_weights_eq]
  exact div_pos two_pos (hi i).2.2.2

/-- The weights of a `.success` rule, as a function, are the weight formula at the computed nodes.
Proof: routine (`Rule.gaussLegendre_certified`). -/
theorem Rule.gaussLegendre_weights_fun (n : ℕ) (δ : ℝ)
    (h : (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success) :
    (fun i : Fin n => (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i]) =
      fun i => Theory.Quad.gaussLegendreWeightFormula n
        ((Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i]) :=
  funext (Rule.gaussLegendre_certified n δ h).2

/-- A checked Gauss–Legendre rule has interior nodes and positive weights, and its weights sum to
`2` up to `C δ`. Proof: routine (`Rule.gaussLegendre_nodes_mem_Ioo`,
`Rule.gaussLegendre_weights_pos`; `Rule.gaussLegendre_certified` with
`Theory.Quad.gaussLegendre_perturb_sum`). -/
theorem Rule.gaussLegendre_nodes_weights (n : ℕ) (hn : 0 < n) :
    (∀ δ : ℝ, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      (∀ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i] ∈
        Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i : Fin n, 0 < (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i]) ∧
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ →
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |∑ i : Fin n, (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.weights[i] - 2| ≤ C * δ := by
  refine ⟨fun δ h => ⟨Rule.gaussLegendre_nodes_mem_Ioo n δ h, Rule.gaussLegendre_weights_pos n δ h⟩,
    ?_⟩
  obtain ⟨C, δ₀, hδ₀, hC⟩ := Theory.Quad.gaussLegendre_perturb_sum n hn
  refine ⟨C, δ₀, hδ₀, fun δ hδ h => ?_⟩
  obtain ⟨hnear, hw⟩ := Rule.gaussLegendre_certified n δ h
  have := hC δ hδ (fun i => (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i])
    fun i => (hnear i).le
  simpa only [← hw] using this

/-- A checked `n`-point Gauss–Legendre rule integrates polynomials of degree `< 2n` up to `C δ`.
Proof: routine (`Rule.apply_eq_real`, `Rule.gaussLegendre_certified` with
`Theory.Quad.gaussLegendre_perturb_exact`). -/
theorem Rule.gaussLegendre_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ)
    (hp : p.natDegree < 2 * n) (a b : ℝ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ →
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      |Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule p.eval a b -
        ∫ x in a..b, p.eval x| ≤ C * δ := by
  obtain ⟨C, δ₀, hδ₀, hC⟩ := Theory.Quad.gaussLegendre_perturb_exact n hn p hp a b
  refine ⟨C, δ₀, hδ₀, fun δ hδ h => ?_⟩
  obtain ⟨hnear, -⟩ := Rule.gaussLegendre_certified n δ h
  have := hC δ hδ (fun i => (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i])
    fun i => (hnear i).le
  rw [Spec.Quad.Rule.apply_eq_real, Rule.gaussLegendre_weights_fun n δ h]
  exact this

/-- Error of the composite `n`-point Gauss–Legendre rule with `m` subintervals, plus `C δ`, at a
value type whose `rnorm` is a continuous seminorm (`hadd`, `hsmul`, `hcont`).
Proof: routine (`Rule.composite_eq_ruleComposite`, `Rule.gaussLegendre_certified`,
`Theory.Quad.gaussLegendre_perturb_composite_seminorm`, triangle inequality, for the seminorm built
from `rnorm`); depends on the `Proof: hard` exact-rule bound
`Theory.Quad.gaussLegendre_composite_error_le_within`, through
`Theory.Quad.gaussLegendre_composite_error_le_seminorm`. -/
theorem Rule.gaussLegendre_composite_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ]
    (hadd : ∀ u v : Y, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : Y), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (hcont : Continuous (RNorm.rnorm : Y → ℝ)) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (2 * n) f x) ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ →
      (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      RNorm.rnorm (Impl.Quad.Rule.composite (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule m f
          a b - ∫ x in a..b, f x) ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ := by
  let p : Seminorm ℝ Y :=
    Seminorm.of (RNorm.rnorm : Y → ℝ) hadd fun c v => by rw [hsmul, Real.norm_eq_abs]
  have hp : Continuous p := hcont
  have hf1 : ContDiffOn ℝ 1 f (Set.Icc a b) := by
    refine hf.of_le ?_
    exact_mod_cast (by omega : 1 ≤ 2 * n)
  obtain ⟨C, δ₀, hδ₀, hC⟩ :=
    Theory.Quad.gaussLegendre_perturb_composite_seminorm p hp n m hn f a b hab hf1
  refine ⟨C, δ₀, hδ₀, fun δ hδ h => ?_⟩
  obtain ⟨hnear, -⟩ := Rule.gaussLegendre_certified n δ h
  have hpert := hC δ hδ (fun i => (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i])
    fun i => (hnear i).le
  have hexact := Theory.Quad.gaussLegendre_composite_error_le_seminorm p hp n m hn hm f a b hab hf
    M hM
  rw [Spec.Quad.Rule.composite_eq_ruleComposite, Rule.gaussLegendre_weights_fun n δ h]
  set A := Theory.Quad.ruleComposite
    (fun i : Fin n => (Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i])
    (fun i => Theory.Quad.gaussLegendreWeightFormula n
      ((Impl.Quad.Rule.gaussLegendre (R := ℝ) n δ).rule.nodes[i])) m f a b
  set B := Theory.Quad.ruleComposite (Theory.Quad.gaussLegendreNodes n)
    (Theory.Quad.gaussLegendreWeights n) m f a b
  calc p (A - ∫ x in a..b, f x) ≤ p (A - B) + p (B - ∫ x in a..b, f x) := by
        rw [show A - ∫ x in a..b, f x = (A - B) + (B - ∫ x in a..b, f x) by abel]
        exact map_add_le_add p _ _
    _ ≤ _ := by linarith

end SciLeanReborn.Spec.Quad
