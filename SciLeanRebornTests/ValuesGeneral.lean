import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# Quadrature values on a general type `Y` (generalization plan, Phase 3)

The quadrature rule formulas `Rule.apply_eq` and `Rule.composite_eq` are stated at any
`{Y : Type} [AddCommGroup Y] [Module ℝ Y]`, and `integral_univ_eq_transformed` at any
`[NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]`; NumLean's priority-50 bridges supply
the `AddGroupOps Y` of the implementation. This module has `example`s that

* derive the former `ℝ^[J]` statements from the new ones;
* apply them to the library's `Rule.apply` and `Rule.composite` (with exactly the library's
  instances) at `ℝ^[I] × ℝ^[J]`, `ℝ^[I, J]` and `ℂ^[I]`;
* `#guard_msgs` check the axioms of the generalized public theorems (only `propext`,
  `Classical.choice`, `Quot.sound`).
-/

namespace SciLeanRebornTests.ValuesGeneral

open NumLean SciLeanReborn SciLeanReborn.Quad

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! ### The former `ℝ^[J]` statements -/

example {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
  Rule.apply_eq r f a b

example {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
  Rule.composite_eq r m f a b

example (f : ℝ → ℝ^[J]) (hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) :=
  integral_univ_eq_transformed f hf

/-! ### Products `ℝ^[I] × ℝ^[J]` -/

example {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ^[I] × ℝ^[J]) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
  Rule.apply_eq r f a b

example {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℝ^[I] × ℝ^[J]) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
  Rule.composite_eq r m f a b

/-! ### Matrices `ℝ^[I, J]` -/

example {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ^[I, J]) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
  Rule.apply_eq r f a b

example {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℝ^[I, J]) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
  Rule.composite_eq r m f a b

/-! ### Complex tensors `ℂ^[I]` -/

example {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℂ^[I]) (a b : ℝ) :
    r.apply f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) :=
  Rule.apply_eq r f a b

example {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℂ^[I]) (a b : ℝ) :
    r.composite m f a b =
      ∑ k : Fin m, r.apply f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) :=
  Rule.composite_eq r m f a b

/-! ### The instances the statements find

The `AddGroupOps Y` the implementation takes is NumLean's bridge of the Mathlib `AddCommGroup Y`, and
the `SMul ℝ Y` is the one of `Module ℝ Y`, at instance transparency, at every value type tested
(including the real structure of `ℂ^[I]`: no instance equality is needed). -/

section Instances

open NumLean.Interfaces.Algebra

example : (inferInstance : AddGroupOps (ℝ^[I] × ℝ^[J])) =
    @instAddGroupOpsOfAddCommGroup (ℝ^[I] × ℝ^[J]) _ := by with_reducible_and_instances rfl
example : (inferInstance : AddGroupOps (ℝ^[I, J])) =
    @instAddGroupOpsOfAddCommGroup (ℝ^[I, J]) _ := by with_reducible_and_instances rfl
example : (inferInstance : AddGroupOps (ℂ^[I])) =
    @instAddGroupOpsOfAddCommGroup (ℂ^[I]) _ := by with_reducible_and_instances rfl

example : (inferInstance : SMul ℝ (ℝ^[I] × ℝ^[J])) =
    (inferInstance : Module ℝ (ℝ^[I] × ℝ^[J])).toSMul := by with_reducible_and_instances rfl
example : (inferInstance : SMul ℝ (ℝ^[I, J])) =
    (inferInstance : Module ℝ (ℝ^[I, J])).toSMul := by with_reducible_and_instances rfl
example : (inferInstance : SMul ℝ (ℂ^[I])) =
    (inferInstance : Module ℝ (ℂ^[I])).toSMul := by with_reducible_and_instances rfl

end Instances

/-! ### Axioms -/

/--
info: 'SciLeanReborn.Quad.Rule.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.apply_eq

/--
info: 'SciLeanReborn.Quad.Rule.composite_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.composite_eq

/--
info: 'SciLeanReborn.Quad.integral_univ_eq_transformed' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integral_univ_eq_transformed

end SciLeanRebornTests.ValuesGeneral
