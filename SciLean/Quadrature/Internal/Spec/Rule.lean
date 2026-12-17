/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Internal.Spec.Loop
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Internal.Impl.Rule
public import SciLean.Quadrature.Internal.Impl.Gauss
public import SciLean.Quadrature.Internal.Impl.ClenshawCurtis
public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.Trapezoid
public import SciLean.Quadrature.Internal.Theory.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Spec: quadrature rules

The `Impl.Quad.Rule` functions satisfy the rule theorems of `SciLean.Quadrature`, at `ℝ`.
-/

@[expose] public section

namespace SciLean.Spec.Quad

open NumLean SciLean.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

section Lawful

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- What `Rule.apply` computes. Proof: routine. -/
theorem Rule.apply_eq {n : ℕ} (r : Rule ℝ n)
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
    simp only [Fin.is_lt, dite_true, zero_add, Tensor.Lemmas.getElem_eq_get]

/-- What `Rule.composite` computes. Proof: routine. -/
theorem Rule.composite_eq {n : ℕ} (r : Rule ℝ n)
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
theorem Rule.apply_eq_ruleApply {n : ℕ} (r : Rule ℝ n)
    (f : ℝ → Y) (a b : ℝ) :
    Impl.Quad.Rule.apply r f a b =
      Theory.Quad.ruleApply (fun i : Fin n => r.nodes[i]) (fun i : Fin n => r.weights[i]) f a b :=
  Rule.apply_eq r f a b

/-- `Rule.composite` is the Theory formula `ruleComposite` at the nodes and weights of the rule.
Proof: routine (`Rule.composite_eq`, `Rule.apply_eq_ruleApply`). -/
theorem Rule.composite_eq_ruleComposite {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → Y) (a b : ℝ) :
    Impl.Quad.Rule.composite r m f a b =
      Theory.Quad.ruleComposite (fun i : Fin n => r.nodes[i]) (fun i : Fin n => r.weights[i]) m f
        a b := by
  rw [Rule.composite_eq]
  exact Finset.sum_congr rfl fun k _ => Rule.apply_eq_ruleApply r f _ _

end Lawful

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
  fin_cases i <;> simp [Impl.Quad.Rule.trapezoid] <;> rfl

/-- The weights of `Rule.trapezoid` at `ℝ` are `1, 1`. Proof: by computation. -/
theorem Rule.trapezoid_weights :
    (fun i : Fin 2 => (Impl.Quad.Rule.trapezoid : Rule ℝ 2).weights[i]) = ![1, 1] := by
  funext i
  fin_cases i <;> simp [Impl.Quad.Rule.trapezoid] <;> rfl

section ErrorBounds

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `‖f''‖ ≤ M`, in
Mathlib's norm (the Theory proves it for any continuous seminorm).
Proof: routine (`Rule.composite_eq_ruleComposite`, `Theory.Quad.trapezoid_composite_error_le_seminorm`
at `normSeminorm ℝ Y`). -/
theorem Rule.trapezoid_composite_error_le (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖Impl.Quad.Rule.composite Impl.Quad.Rule.trapezoid m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  rw [Rule.composite_eq_ruleComposite, Rule.trapezoid_nodes, Rule.trapezoid_weights]
  exact Theory.Quad.trapezoid_composite_error_le_seminorm
    (normSeminorm ℝ Y) continuous_norm m hm f a b hab hf M hM

end ErrorBounds

end SciLean.Spec.Quad
