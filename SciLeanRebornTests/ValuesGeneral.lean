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
* the same for `integrate_converged`, `integrate_value_eq` and `integrateOn_univ`, which are stated
  in `RNorm.rnorm` at a generic `Y` with an explicit `[RNorm Y ℝ]` (the L2 `instRNormProd` at a
  product); `integrate_converged` takes `rnorm (-v) = rnorm v` as a hypothesis, proved at each type;
* `Rule.trapezoid_composite_error_le`, in `rnorm` at a generic `Y` with the laws `hadd`, `hsmul`,
  `hcont` as hypotheses (a continuous seminorm): the former `ℝ^[J]` statement with `‖·‖`, the laws
  proved at `ℝ^[I] × ℝ^[J]` (L2) and `ℂ^[I]`, and the theorem applied at `ℝ^[I] × ℝ^[J]`, `ℝ^[I, J]`
  and `ℂ^[I]`;
* `Rule.gaussLegendre_composite_error_le`, with the same laws: the former `ℝ^[J]` statement with
  `‖·‖`, and the theorem applied at `ℝ^[I] × ℝ^[J]`, `ℝ^[I, J]` and `ℂ^[I]`;
* `#guard_msgs` check the axioms of the generalized public theorems (only `propext`,
  `Classical.choice`, `Quot.sound`, plus `sorryAx` for the Gauss–Legendre bound, through the one
  `Proof: hard` Theory theorem).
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

/-! ### The adaptive integration theorems

`integrate_converged`, `integrate_value_eq` and `integrateOn_univ` are stated at a generic `Y` with an
explicit `[RNorm Y ℝ]`, in `RNorm.rnorm`. The former `ℝ^[J]` forms with `‖·‖` follow through
`rnorm_eq_norm_tensor`. At a product the library's `rnorm` is NumLean's L2 `instRNormProd`, and the
law `rnorm (-v) = rnorm v` is proved there from the components. -/

section Adaptive

open SciLeanReborn.Spec.LinearAlgebra

example (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * ‖(integrate f a b cfg).value‖ := by
  rw [← rnorm_eq_norm_tensor]
  exact integrate_converged (fun v => by rw [rnorm_eq_norm_tensor, rnorm_eq_norm_tensor, norm_neg])
    f a b cfg h

example (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          ‖(Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)‖ := by
  simpa only [rnorm_eq_norm_tensor] using integrate_value_eq f a b cfg hab

example (f : ℝ → ℝ^[J]) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
  integrateOn_univ f cfg

/-! `ℝ^[I] × ℝ^[J]`, the L2 `rnorm`. -/

theorem rnorm_neg_prod (v : ℝ^[I] × ℝ^[J]) : RNorm.rnorm (-v) = RNorm.rnorm v := by
  simp only [rnorm_prod_def]
  simp [rnorm_eq_norm_tensor]

example (f : ℝ → ℝ^[I] × ℝ^[J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * RNorm.rnorm (integrate f a b cfg).value :=
  integrate_converged rnorm_neg_prod f a b cfg h

example (f : ℝ → ℝ^[I] × ℝ^[J]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          RNorm.rnorm ((Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)) :=
  integrate_value_eq f a b cfg hab

example (f : ℝ → ℝ^[I] × ℝ^[J]) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
  integrateOn_univ f cfg

/-! `ℝ^[I, J]`. -/

example (f : ℝ → ℝ^[I, J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * RNorm.rnorm (integrate f a b cfg).value :=
  integrate_converged (fun v => by simp [rnorm_eq_norm_tensor]) f a b cfg h

example (f : ℝ → ℝ^[I, J]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          RNorm.rnorm ((Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)) :=
  integrate_value_eq f a b cfg hab

example (f : ℝ → ℝ^[I, J]) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
  integrateOn_univ f cfg

/-! `ℂ^[I]`: the library's `rnorm` is `√(re ⟪x, x⟫)` with the Hermitian product, and the law is
NumLean's `LawfulNormedAddGroupOps.rnorm_neg`. -/

example (f : ℝ → ℂ^[I]) (a b : ℝ) (cfg : Config ℝ)
    (h : (integrate f a b cfg).status = .converged) :
    (integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * RNorm.rnorm (integrate f a b cfg).value :=
  integrate_converged LawfulNormedAddGroupOps.rnorm_neg f a b cfg h

example (f : ℝ → ℂ^[I]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (integrate f a b cfg).value =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          (Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) ∧
      (integrate f a b cfg).errorEstimate =
        ∑ k : Fin (integrate f a b cfg).subintervals,
          RNorm.rnorm ((Rule.gaussKronrod cfg.order).2.apply f (t k.castSucc) (t k.succ) -
            (Rule.gaussKronrod cfg.order).1.apply f (t k.castSucc) (t k.succ)) :=
  integrate_value_eq f a b cfg hab

example (f : ℝ → ℂ^[I]) (cfg : Config ℝ) :
    integrateOn f .univ cfg =
      integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg :=
  integrateOn_univ f cfg

end Adaptive

/-! ### The composite trapezoid bound

`Rule.trapezoid_composite_error_le` is stated in `RNorm.rnorm` at a generic `Y` with the three laws
`hadd`, `hsmul`, `hcont` (`rnorm` is a continuous seminorm). At `ℝ^[J]` the laws are those of the
Mathlib norm, and the former statement with `‖·‖` follows. At a product the laws are proved from the
components (the library's `rnorm` is the L2 norm there); at `ℝ^[I, J]` and `ℂ^[I]` they follow from
`rnorm = ‖·‖` (`rnorm_eq_norm_tensor`, `LawfulRNormOver.requiv_eq`). -/

section Trapezoid

open SciLeanReborn.Spec.LinearAlgebra

theorem rnorm_add_tensor (u v : ℝ^[J]) :
    RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v := by
  simp only [rnorm_eq_norm_tensor]; exact norm_add_le u v

theorem rnorm_smul_tensor (c : ℝ) (v : ℝ^[J]) : RNorm.rnorm (c • v) = |c| * RNorm.rnorm v := by
  simp only [rnorm_eq_norm_tensor]; rw [norm_smul, Real.norm_eq_abs]

theorem rnorm_cont_tensor : Continuous (RNorm.rnorm : ℝ^[J] → ℝ) := by
  have : (RNorm.rnorm : ℝ^[J] → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm_tensor
  rw [this]; exact continuous_norm

example (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ^[J]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖Rule.trapezoid.composite m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  simp only [← rnorm_eq_norm_tensor] at hM ⊢
  exact Rule.trapezoid_composite_error_le rnorm_add_tensor rnorm_smul_tensor rnorm_cont_tensor
    m hm f a b hab hf M hM

/-! `ℝ^[I] × ℝ^[J]`, the L2 `rnorm`: `√(rnorm x.1² + rnorm x.2²)`. -/

theorem rnorm_smul_prod (c : ℝ) (v : ℝ^[I] × ℝ^[J]) :
    RNorm.rnorm (c • v) = |c| * RNorm.rnorm v := by
  rw [rnorm_prod_def, rnorm_prod_def, Prod.smul_fst, Prod.smul_snd, rnorm_smul_tensor,
    rnorm_smul_tensor]
  change Real.sqrt _ = |c| * Real.sqrt _
  rw [show |c| * RNorm.rnorm v.1 * (|c| * RNorm.rnorm v.1) + |c| * RNorm.rnorm v.2 *
      (|c| * RNorm.rnorm v.2) = (|c| * |c|) * (RNorm.rnorm v.1 * RNorm.rnorm v.1 +
      RNorm.rnorm v.2 * RNorm.rnorm v.2) by ring,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (abs_nonneg c)]

theorem rnorm_add_prod (u v : ℝ^[I] × ℝ^[J]) :
    RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v :=
  LawfulNormedAddGroupOps.rnorm_add_le u v

theorem rnorm_cont_prod : Continuous (RNorm.rnorm : ℝ^[I] × ℝ^[J] → ℝ) := by
  have h : (RNorm.rnorm : ℝ^[I] × ℝ^[J] → ℝ) = fun x => Real.sqrt
      (RNorm.rnorm x.1 * RNorm.rnorm x.1 + RNorm.rnorm x.2 * RNorm.rnorm x.2) :=
    funext fun x => rnorm_prod_def x
  rw [h]
  exact Real.continuous_sqrt.comp
    ((rnorm_cont_tensor.comp continuous_fst).mul (rnorm_cont_tensor.comp continuous_fst) |>.add
      ((rnorm_cont_tensor.comp continuous_snd).mul (rnorm_cont_tensor.comp continuous_snd)))

example (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ^[I] × ℝ^[J]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv 2 f x) ≤ M) :
    RNorm.rnorm (Rule.trapezoid.composite m f a b - ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
  Rule.trapezoid_composite_error_le rnorm_add_prod rnorm_smul_prod rnorm_cont_prod m hm f a b hab
    hf M hM

/-! `ℝ^[I, J]`. -/

example (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ^[I, J]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv 2 f x) ≤ M) :
    RNorm.rnorm (Rule.trapezoid.composite m f a b - ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
  Rule.trapezoid_composite_error_le rnorm_add_tensor rnorm_smul_tensor rnorm_cont_tensor m hm f a b
    hab hf M hM

/-! `ℂ^[I]`. -/

theorem rnorm_eq_norm_complex (w : ℂ^[I]) : RNorm.rnorm w = ‖w‖ :=
  (LawfulRNormOver.requiv_eq (R := ℝ) (E := ℂ^[I]) _).symm

theorem rnorm_add_complex (u v : ℂ^[I]) :
    RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v :=
  LawfulNormedAddGroupOps.rnorm_add_le u v

theorem rnorm_smul_complex (c : ℝ) (v : ℂ^[I]) : RNorm.rnorm (c • v) = |c| * RNorm.rnorm v := by
  simp only [rnorm_eq_norm_complex]; rw [norm_smul, Real.norm_eq_abs]

theorem rnorm_cont_complex : Continuous (RNorm.rnorm : ℂ^[I] → ℝ) := by
  have : (RNorm.rnorm : ℂ^[I] → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm_complex
  rw [this]; exact continuous_norm

example (m : ℕ) (hm : 0 < m) (f : ℝ → ℂ^[I]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv 2 f x) ≤ M) :
    RNorm.rnorm (Rule.trapezoid.composite m f a b - ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
  Rule.trapezoid_composite_error_le rnorm_add_complex rnorm_smul_complex rnorm_cont_complex m hm f
    a b hab hf M hM

end Trapezoid

/-! ### The composite Gauss–Legendre bound

`Rule.gaussLegendre_composite_error_le` is stated in `RNorm.rnorm` at a generic `Y` with the same
three laws as the trapezoid bound, and is applied with the laws proved above. At `ℝ^[J]` the former
statement with `‖·‖` follows. -/

section Gauss

open SciLeanReborn.Spec.LinearAlgebra

example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (f : ℝ → ℝ^[J]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * n) f x‖ ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      ‖(Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x‖ ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ := by
  simp only [← rnorm_eq_norm_tensor] at hM ⊢
  exact Rule.gaussLegendre_composite_error_le rnorm_add_tensor rnorm_smul_tensor rnorm_cont_tensor
    n m hn hm f a b hab hf M hM

/-! `ℝ^[I] × ℝ^[J]`, the L2 `rnorm`. -/

example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (f : ℝ → ℝ^[I] × ℝ^[J]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (2 * n) f x) ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      RNorm.rnorm ((Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x) ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
  Rule.gaussLegendre_composite_error_le rnorm_add_prod rnorm_smul_prod rnorm_cont_prod n m hn hm f
    a b hab hf M hM

/-! `ℝ^[I, J]`. -/

example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (f : ℝ → ℝ^[I, J]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (2 * n) f x) ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      RNorm.rnorm ((Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x) ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
  Rule.gaussLegendre_composite_error_le rnorm_add_tensor rnorm_smul_tensor rnorm_cont_tensor n m hn
    hm f a b hab hf M hM

/-! `ℂ^[I]`. -/

example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (f : ℝ → ℂ^[I]) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (2 * n) f x) ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      RNorm.rnorm ((Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x) ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
  Rule.gaussLegendre_composite_error_le rnorm_add_complex rnorm_smul_complex rnorm_cont_complex n m
    hn hm f a b hab hf M hM

end Gauss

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

/--
info: 'SciLeanReborn.Quad.integrate_converged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integrate_converged

/--
info: 'SciLeanReborn.Quad.integrate_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integrate_value_eq

/--
info: 'SciLeanReborn.Quad.integrateOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.integrateOn_univ

/--
info: 'SciLeanReborn.Quad.Rule.trapezoid_composite_error_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.trapezoid_composite_error_le

/-! `sorryAx` comes only through the `Proof: hard` exact-rule bound
`Theory.Quad.gaussLegendre_composite_error_le_within`, the one `sorry` of the area. -/

/--
info: 'SciLeanReborn.Quad.Rule.gaussLegendre_composite_error_le' depends on axioms: [propext,
sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Quad.Rule.gaussLegendre_composite_error_le

/--
info: 'SciLeanReborn.Theory.Quad.gaussLegendre_composite_error_le_seminorm' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Theory.Quad.gaussLegendre_composite_error_le_seminorm

/--
info: 'SciLeanReborn.Theory.Quad.gaussLegendre_perturb_composite_seminorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Theory.Quad.gaussLegendre_perturb_composite_seminorm

end SciLeanRebornTests.ValuesGeneral
