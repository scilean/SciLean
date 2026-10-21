module

public import SciLeanReborn.Quadrature.Types
public import SciLeanReborn.Quadrature.Internal.Impl.Rule
public import SciLeanReborn.Quadrature.Internal.Impl.Gauss
public import SciLeanReborn.Quadrature.Internal.Impl.ClenshawCurtis
public import SciLeanReborn.Quadrature.Internal.Theory.Rule
public import SciLeanReborn.Quadrature.Internal.Theory.Trapezoid
public import SciLeanReborn.Quadrature.Internal.Theory.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Spec: quadrature rules

The `Impl.Quad.Rule` functions satisfy the rule theorems of `SciLeanReborn.Quadrature`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### `for_all_fast` loops over `0...m` -/

/-- The loop of `forAllInRcoNatLoop (0...m)` from `i`, with a body that adds `c j` to the
accumulator, returns the accumulator plus `∑ j ∈ [i, m), c j`.
Proof: routine (induction on `m - i`). -/
theorem rcoNatLoop_add_sum {β : Type} [AddCommMonoid β] (m : ℕ) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    ∀ (k i : ℕ) (hlo : 0 ≤ i), m - i = k → ∀ acc,
      Meta.ForAll.forAllInRcoNatLoop (0...m : Std.Rco ℕ) i hlo acc g =
        acc + ∑ j ∈ Finset.Ico i m, c j := by
  intro k
  induction k with
  | zero =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rename_i h
      change i < m at h
      omega
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero]
  | succ k ih =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rw [ih (i + 1) _ (by omega), hg, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m),
        add_assoc]
    · rename_i h
      change ¬ i < m at h
      omega

/-- A `for_all_fast` loop over `0...m` whose body adds `c j` to the accumulator returns the
initial value plus `∑ j < m, c j`.
Proof: routine (`rcoNatLoop_add_sum`). -/
theorem forAllIn'_add_sum {β : Type} [AddCommMonoid β] (m : ℕ) (init : β) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    Meta.ForAll.ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) init g =
      init + ∑ j ∈ Finset.range m, c j := by
  rw [Finset.range_eq_Ico]
  exact rcoNatLoop_add_sum m c g hg m 0 (Nat.zero_le _) (by omega) init

/-- What `Rule.apply` computes. Proof: routine. -/
theorem Rule.apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (r : Rule ℝ n)
    (f : ℝ → Y) (a b : ℝ) :
    Impl.Quad.Rule.apply r f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) := by
  unfold Impl.Quad.Rule.apply
  simp only [Id.run, pure, bind]
  congr 1
  refine (forAllIn'_add_sum n _ (fun j => if h : j < n then
      r.weights.get ⟨j, h⟩ • f ((a + b) / 2 + (b - a) / 2 * r.nodes.get ⟨j, h⟩) else 0) _ ?_).trans
    ?_
  · intro j hj acc
    have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, zero_add, Tensor.getElem_eq_get]

/-- What `Rule.composite` computes. Proof: routine. -/
theorem Rule.composite_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (r : Rule ℝ n)
    (m : ℕ) (f : ℝ → Y) (a b : ℝ) :
    Impl.Quad.Rule.composite r m f a b =
      ∑ k : Fin m,
        Impl.Quad.Rule.apply r f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) := by
  unfold Impl.Quad.Rule.composite
  simp only [Id.run, pure, bind]
  refine (forAllIn'_add_sum m _ (fun j => if h : j < m then
      Impl.Quad.Rule.apply r f (a + (j : ℝ) * ((b - a) / m))
        (a + ((j : ℝ) + 1) * ((b - a) / m)) else 0) _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < m := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, zero_add]

/-- `Rule.apply` is the Theory formula `ruleApply` at the nodes and weights of the rule.
Proof: routine (`Rule.apply_eq`). -/
theorem Rule.apply_eq_ruleApply {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (r : Rule ℝ n)
    (f : ℝ → Y) (a b : ℝ) :
    Impl.Quad.Rule.apply r f a b =
      Theory.Quad.ruleApply (fun i : Fin n => r.nodes[i]) (fun i : Fin n => r.weights[i]) f a b :=
  Rule.apply_eq r f a b

/-- `Rule.composite` is the Theory formula `ruleComposite` at the nodes and weights of the rule.
Proof: routine (`Rule.composite_eq`, `Rule.apply_eq_ruleApply`). -/
theorem Rule.composite_eq_ruleComposite {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}
    (r : Rule ℝ n) (m : ℕ) (f : ℝ → Y) (a b : ℝ) :
    Impl.Quad.Rule.composite r m f a b =
      Theory.Quad.ruleComposite (fun i : Fin n => r.nodes[i]) (fun i : Fin n => r.weights[i]) m f
        a b := by
  rw [Rule.composite_eq]
  exact Finset.sum_congr rfl fun k _ => Rule.apply_eq_ruleApply r f _ _

/-- What `Rule.apply` computes on a scalar integrand. Proof: routine (`Rule.apply_eq_ruleApply`
at `Y := ℝ`). -/
theorem Rule.apply_eq_real {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ) (a b : ℝ) :
    Impl.Quad.Rule.apply r f a b =
      Theory.Quad.ruleApply (fun i : Fin n => r.nodes[i]) (fun i : Fin n => r.weights[i]) f a
        b :=
  Rule.apply_eq_ruleApply r f a b

/-- The nodes of `Rule.trapezoid` at `ℝ` are `-1, 1`. Proof: by computation. -/
theorem Rule.trapezoid_nodes :
    (fun i : Fin 2 => (Impl.Quad.Rule.trapezoid : Rule ℝ 2).nodes[i]) = ![-1, 1] := by
  funext i
  fin_cases i <;> simp [Impl.Quad.Rule.trapezoid, Tensor.getElem_eq_get] <;> rfl

/-- The weights of `Rule.trapezoid` at `ℝ` are `1, 1`. Proof: by computation. -/
theorem Rule.trapezoid_weights :
    (fun i : Fin 2 => (Impl.Quad.Rule.trapezoid : Rule ℝ 2).weights[i]) = ![1, 1] := by
  funext i
  fin_cases i <;> simp [Impl.Quad.Rule.trapezoid, Tensor.getElem_eq_get] <;> rfl

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `rnorm f'' ≤ M`, at a
value type whose `rnorm` is a continuous seminorm (`hadd`, `hsmul`, `hcont`).
Proof: routine (`Rule.composite_eq_ruleComposite`, `Theory.Quad.trapezoid_composite_error_le_seminorm`
for the seminorm built from `rnorm`). -/
theorem Rule.trapezoid_composite_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ]
    (hadd : ∀ u v : Y, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : Y), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (hcont : Continuous (RNorm.rnorm : Y → ℝ)) (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv 2 f x) ≤ M) :
    RNorm.rnorm (Impl.Quad.Rule.composite Impl.Quad.Rule.trapezoid m f a b -
        ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  rw [Rule.composite_eq_ruleComposite, Rule.trapezoid_nodes, Rule.trapezoid_weights]
  exact Theory.Quad.trapezoid_composite_error_le_seminorm
    (Seminorm.of (RNorm.rnorm : Y → ℝ) hadd fun c v => by rw [hsmul, Real.norm_eq_abs])
    hcont m hm f a b hab hf M hM

end SciLeanReborn.Spec.Quad
