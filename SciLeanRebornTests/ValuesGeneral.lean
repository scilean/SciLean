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

`run` (called from `Main.lean`) tests the unchanged entry points `Quad.Rule.apply`,
`Quad.Rule.composite`, `Quad.integrate` and `Quad.integrateOn` at value types other than
`Float^[n]`, and that the results have the value types (`Quad.Result Float (Float^[3] × Float^[2])`
and so on, by the ascriptions in the code). The integrand is `x ↦ (xᵏ e^{-x})ₖ`; the closed forms
are `∫₀⁶ xᵏ e^{-x} = k! (1 - e^{-6} ∑_{j ≤ k} 6ʲ/j!)` and `∫₀^∞ = k!`.

* `Float^[3] × Float^[2]` (components `0, 1, 2 | 3, 4`) against the concatenation in `Float^[5]`,
  and `Float^[2, 3]` against `Float^[6]` (component `3 i + j`):
  * `Rule.apply` and `Rule.composite` (`m = 7`) of `simpson`, `trapezoid` and `gaussLegendre 5` on
    `[0, 6]`, bit for bit (tolerance `0`): every scalar operation is the same, elementwise;
  * `integrate` on `[0, 6]` (2 subintervals, 45 evaluations: not a single segment, and not
    borderline, the estimate being far below the tolerance) and `integrateOn` `.Ici 0` (6
    subintervals, 165 evaluations): same `status`, `subintervals` and `evals` as the flat run, and
    values within `1e-14` of it (observed `0`: the product `rnorm` `√(‖u‖² + ‖v‖²)` and the flat one
    differ by rounding only, which does not change a bisection here), and within `1e-14` (product,
    components `≤ 17`) and `1e-13` (nested, components `≤ 67`, so a few ulp) of the closed form
    on `[0, 6]`, `1e-10` on `[0, ∞)` (the stopping test only asks the estimate for `1e-8`; observed
    `3e-14`); `integrateOn (.Icc 0 6)` equals `integrate` exactly.
* `Complex64^[3]`, `x ↦ (e^{i k x})ₖ` against the interleaved `Float^[6]` (`re, im` per component),
  and `x ↦ (e^{-(x-1)²} e^{i k x})ₖ`:
  * `Rule.apply` and `Rule.composite` on `[0, 1]`, bit for bit (the real scalar acts on both parts);
  * `integrate` on `[0, 1]` against `(e^{ik} - 1)/(ik)` (`1` for `k = 0`), tolerance `1e-14`
    (observed `2e-16`), and `integrateOn .univ` against `√π e^{-k²/4} e^{ik}`, tolerance `1e-10` (as
    above; observed `3e-15`); the same `status`, `subintervals` and `evals` and values within
    `1e-14` as the interleaved run. The closed forms are checked against SciPy
    `quad(..., complex_func=True)` in `reference/plan_values.py`.
* Interpolation and tridiagonal solves at matrix-valued data `(Float^[2, 3])^[7]` (component
  `3 a + b`), against the six scalar tables, tolerance `1e-14` (the operations are the same, so
  `0` is expected): `interp1D` with `nearest`, `linear`, `lagrange` and `cubicSpline` with
  `notAKnot`, `natural`, `clamped` (matrix-valued end slopes) and `periodic`: `eval`, `deriv` and
  `integral` at points inside and outside the nodes; `solveTridiagonal` and
  `solveCyclicTridiagonal` with a matrix-valued right-hand side. Product values are not tables
  (N21/N22): `interpPair` is the two-table idiom, tested against the five scalar interpolants.
  The call shapes (`Shapes`) are `example`s at `Float`, `Float^[J]`, `Float^[I, J]` and `ℝ`, with
  the unavailable product and `Complex64^[J]` shapes commented out.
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


/-! ### Interpolation and tridiagonal values: call shapes

Tables are `Y^[n]` with `[HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY]` (settled 5), so `Y` is
`Float`, `Float^[J]` or `Float^[I, J]` (and the `ℝ` analogues). The Spec stays at `ℝ^[J]`. -/

section Shapes

example (xs : Float^[3]) (ys : Float^[3]) : Float :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[J])^[3]) : Float^[J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[I, J])^[3]) : Float^[I, J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[I, J])^[3]) : Float^[I, J] :=
  (Interp.interp1D (Interp.Method.cubicSpline (.clamped 0 0)) xs ys).integral 0 1

noncomputable example (xs : ℝ^[3]) (ys : ℝ^[3]) : ℝ :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
noncomputable example (xs : ℝ^[3]) (ys : (ℝ^[J])^[3]) : ℝ^[J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
noncomputable example (xs : ℝ^[3]) (ys : (ℝ^[I, J])^[3]) : ℝ^[I, J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5

example (l d u : Float^[3]) (b : Float^[3]) : Option (Float^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[J])^[3]) : Option ((Float^[J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[I, J])^[3]) : Option ((Float^[I, J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[I, J])^[3]) : Option ((Float^[I, J])^[3]) :=
  LinearAlgebra.solveCyclicTridiagonal l d u b

noncomputable example (l d u : ℝ^[3]) (b : (ℝ^[I, J])^[3]) : Option ((ℝ^[I, J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
noncomputable example (l d u : ℝ^[3]) (b : (ℝ^[J])^[3]) : Option ((ℝ^[J])^[3]) :=
  LinearAlgebra.solveCyclicTridiagonal l d u b

-- Not available (N21, N22): `Y := Float^[I] × Float^[J]` and `Y := Complex64^[J]` have no
-- `HasDefaultFlatRepr Y`, so `Y^[n]` is not a table type. A product value is two tables (see
-- `interpPair` below); a complex value is stored as an interleaved `Float^[2 n]`.
-- example (xs : Float^[3]) (ys : (Float^[I] × Float^[J])^[3]) :=
--   (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
-- example (xs : Float^[3]) (ys : (Complex64^[J])^[3]) :=
--   (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
-- example (l d u : Float^[3]) (b : (Float^[I] × Float^[J])^[3]) :=
--   LinearAlgebra.solveTridiagonal l d u b

/-- The idiom for a product value `(u, p) : Float^[3] × Float^[2]` sampled at the nodes `xs`: two
tables `us : (Float^[3])^[n]` and `ps : (Float^[2])^[n]`, interpolated separately with the same
method and nodes, and paired. This is what a product-valued interpolant would compute, since the
interpolation methods are linear in the data and act component by component. -/
def interpPair {n : ℕ} (m₁ : Interp.Method (Float^[3])) (m₂ : Interp.Method (Float^[2]))
    (xs : Float^[n]) (us : (Float^[3])^[n]) (ps : (Float^[2])^[n]) (x : Float) :
    Float^[3] × Float^[2] :=
  ((Interp.interp1D m₁ xs us).eval x, (Interp.interp1D m₂ xs ps).eval x)

end Shapes


/-! ### Run-time tests -/

section Run

/-- The `k`-th component `xᵏ e^{-x}` of the test integrand. -/
def gComp (x : Float) (k : Nat) : Float := Float.pow x k.toFloat * Float.exp (-x)

/-- The integrand in `Float^[3] × Float^[2]`: components `0, 1, 2` and `3, 4`. -/
def prodF (x : Float) : Float^[3] × Float^[2] :=
  (Tensor.ofFn fun i : Fin 3 => gComp x i.val, Tensor.ofFn fun j : Fin 2 => gComp x (3 + j.val))

/-- The same integrand concatenated in `Float^[5]`. -/
def flat5F (x : Float) : Float^[5] := Tensor.ofFn fun k : Fin 5 => gComp x k.val

/-- The integrand in `Float^[2, 3]`: component `3 i + j`. -/
def nestF (x : Float) : Float^[2, 3] :=
  Tensor.ofFn fun ij : Fin 2 × Fin 3 => gComp x (3 * ij.1.val + ij.2.val)

/-- The same integrand in `Float^[6]`. -/
def flat6F (x : Float) : Float^[6] := Tensor.ofFn fun k : Fin 6 => gComp x k.val

/-- The entries of a product value, in order. -/
def eProd (p : Float^[3] × Float^[2]) : List Float :=
  (List.finRange 3).map (fun i => p.1[i]) ++ (List.finRange 2).map (fun j => p.2[j])

/-- The entries of a flat value. -/
def eFlat {n : Nat} (v : Float^[n]) : List Float := (List.finRange n).map (fun i => v[i])

/-- The entries of a `Float^[2, 3]` value, row by row. -/
def eNest (v : Float^[2, 3]) : List Float :=
  (List.finRange 2).flatMap fun i => (List.finRange 3).map fun j => v[(i, j)]

/-- The entries of a `Complex64^[3]` value, as `re, im` pairs in order. -/
def eCplx (v : Complex64^[3]) : List Float :=
  (List.finRange 3).flatMap fun i => [v[i].re, v[i].im]

/-- The largest entrywise deviation of two entry lists (`NaN` propagates; different lengths are
infinitely far apart). -/
def dev (a b : List Float) : Float :=
  if a.length != b.length then 1.0 / 0.0 else
    (List.zipWith (fun x y => (x - y).abs) a b).foldl
      (fun m e => if e.isNaN || m < e then e else m) 0

/-- `∫₀⁶ xᵏ e^{-x} = k! (1 - e^{-6} ∑_{j ≤ k} 6ʲ / j!)`. -/
def mom2 (k : Nat) : Float :=
  let fact (n : Nat) : Float := (List.range n).foldl (fun a i => a * (i + 1).toFloat) 1
  fact k * (1 - Float.exp (-6) *
    (List.range (k + 1)).foldl (fun s j => s + Float.pow 6 j.toFloat / fact j) 0)

/-- `∫₀^∞ xᵏ e^{-x} = k!`. -/
def momInf (k : Nat) : Float := (List.range k).foldl (fun a i => a * (i + 1).toFloat) 1

/-- `Rule.apply` and `Rule.composite` of `r` on `[0, 6]` at the product, the nested tensor and the
complex tensor are bit for bit those on the flat tensor: every scalar operation is the same, so a
last-bit difference would be a bug (tolerance `0`). -/
def checkRule {n : Nat} (name : String) (r : Quad.Rule Float n) : IO Unit := do
  let ap : Float^[3] × Float^[2] := r.apply prodF 0 6
  let af := r.apply flat5F 0 6
  expect s!"{name} apply: product = flat" (dev (eProd ap) (eFlat af) == 0)
    s!"{dev (eProd ap) (eFlat af)}"
  let cp : Float^[3] × Float^[2] := r.composite 7 prodF 0 6
  let cf := r.composite 7 flat5F 0 6
  expect s!"{name} composite: product = flat" (dev (eProd cp) (eFlat cf) == 0)
    s!"{dev (eProd cp) (eFlat cf)}"
  let an : Float^[2, 3] := r.apply nestF 0 6
  let af6 := r.apply flat6F 0 6
  expect s!"{name} apply: nested = flat" (dev (eNest an) (eFlat af6) == 0)
  let cn : Float^[2, 3] := r.composite 7 nestF 0 6
  let cf6 := r.composite 7 flat6F 0 6
  expect s!"{name} composite: nested = flat" (dev (eNest cn) (eFlat cf6) == 0)

/-- Checks `d ≤ tol` for a deviation `d` and prints it in units of `1e-15`. -/
def expectDev (name : String) (d tol : Float) : IO Unit := do
  IO.println s!"{name}: deviation {d * 1e15} (units of 1e-15, tolerance {tol * 1e15})"
  expect name (d ≤ tol) s!"{d}"

/-- The statistics of two results agree: status, subintervals, evaluations. -/
def sameStats {Y Z : Type} (a : Quad.Result Float Y) (b : Quad.Result Float Z) : Bool :=
  a.status == b.status && a.subintervals == b.subintervals && a.evals == b.evals

def showStats {Y : Type} (name : String) (r : Quad.Result Float Y) : IO Unit :=
  IO.println s!"{name}: status {repr r.status}, subintervals {r.subintervals}, evals {r.evals}, \
    estimate {r.errorEstimate * 1e15} (units of 1e-15)"

/-- `Quad.integrate` and `integrateOn` at `Float^[3] × Float^[2]` against `Float^[5]`. -/
def checkProductAdaptive : IO Unit := do
  let rp : Quad.Result Float (Float^[3] × Float^[2]) := Quad.integrate prodF 0 6
  let rf : Quad.Result Float (Float^[5]) := Quad.integrate flat5F 0 6
  showStats "integrate product ∫₀⁶" rp
  expect "integrate product converged" (rp.status == .converged)
  expect "integrate product = flat: statistics" (sameStats rp rf)
  expectDev "integrate product = flat: value within 1e-14" (dev (eProd rp.value) (eFlat rf.value)) 1e-14
  let want := (List.range 5).map mom2
  expectDev "integrate product ∫₀⁶ xᵏ e^{-x}" (dev (eProd rp.value) want) 1e-14
  let ip : Quad.Result Float (Float^[3] × Float^[2]) := Quad.integrateOn prodF (.Icc 0 6)
  expect "integrateOn Icc product = integrate" (sameStats ip rp &&
    dev (eProd ip.value) (eProd rp.value) == 0)
  let hp : Quad.Result Float (Float^[3] × Float^[2]) := Quad.integrateOn prodF (.Ici 0)
  let hf : Quad.Result Float (Float^[5]) := Quad.integrateOn flat5F (.Ici 0)
  showStats "integrateOn product Ici 0" hp
  expect "integrateOn Ici product converged" (hp.status == .converged)
  expect "integrateOn Ici product = flat: statistics" (sameStats hp hf)
  expectDev "integrateOn Ici product = flat: value within 1e-14"
    (dev (eProd hp.value) (eFlat hf.value)) 1e-14
  let wantI := (List.range 5).map momInf
  expectDev "integrateOn Ici product ∫₀^∞ xᵏ e^{-x}" (dev (eProd hp.value) wantI) 1e-10

/-- `Quad.integrate` and `integrateOn` at `Float^[2, 3]` against `Float^[6]`. -/
def checkNestedAdaptive : IO Unit := do
  let rn : Quad.Result Float (Float^[2, 3]) := Quad.integrate nestF 0 6
  let rf : Quad.Result Float (Float^[6]) := Quad.integrate flat6F 0 6
  showStats "integrate nested ∫₀⁶" rn
  expect "integrate nested converged" (rn.status == .converged)
  expect "integrate nested = flat: statistics" (sameStats rn rf)
  expectDev "integrate nested = flat: value within 1e-14" (dev (eNest rn.value) (eFlat rf.value)) 1e-14
  let want := (List.range 6).map mom2
  expectDev "integrate nested ∫₀⁶ xᵏ e^{-x}" (dev (eNest rn.value) want) 1e-13
  let hn : Quad.Result Float (Float^[2, 3]) := Quad.integrateOn nestF (.Ici 0)
  let hf : Quad.Result Float (Float^[6]) := Quad.integrateOn flat6F (.Ici 0)
  showStats "integrateOn nested Ici 0" hn
  expect "integrateOn Ici nested converged" (hn.status == .converged)
  expect "integrateOn Ici nested = flat: statistics" (sameStats hn hf)
  expectDev "integrateOn Ici nested = flat: value within 1e-14"
    (dev (eNest hn.value) (eFlat hf.value)) 1e-14
  let wantI := (List.range 6).map momInf
  expectDev "integrateOn Ici nested ∫₀^∞ xᵏ e^{-x}" (dev (eNest hn.value) wantI) 1e-10

/-- The phases `e^{i k x}` in `Complex64^[3]`, `k = 0, 1, 2`. -/
def phaseF (x : Float) : Complex64^[3] :=
  Tensor.ofFn fun k : Fin 3 =>
    (⟨Float.cos (k.val.toFloat * x), Float.sin (k.val.toFloat * x)⟩ : Complex64)

/-- The same on the interleaved `Float^[6]`: `re, im` per component. -/
def phaseFlat (x : Float) : Float^[6] :=
  Tensor.ofFn fun j : Fin 6 =>
    if j.val % 2 == 0 then Float.cos ((j.val / 2).toFloat * x) else Float.sin ((j.val / 2).toFloat * x)

/-- `∫₀¹ e^{i k x} = (e^{ik} - 1) / (ik) = sin k / k + i (1 - cos k) / k`, and `1` for `k = 0`. -/
def phaseExact : List Float :=
  [1, 0, Float.sin 1, 1 - Float.cos 1, Float.sin 2 / 2, (1 - Float.cos 2) / 2]

/-- The Gaussian times a phase, `e^{-(x-1)²} e^{i k x}` in `Complex64^[3]`. -/
def gaussPhaseF (x : Float) : Complex64^[3] :=
  Tensor.ofFn fun k : Fin 3 =>
    let w := Float.exp (-((x - 1) * (x - 1)))
    (⟨w * Float.cos (k.val.toFloat * x), w * Float.sin (k.val.toFloat * x)⟩ : Complex64)

/-- The same on the interleaved `Float^[6]`. -/
def gaussPhaseFlat (x : Float) : Float^[6] :=
  Tensor.ofFn fun j : Fin 6 =>
    let w := Float.exp (-((x - 1) * (x - 1)))
    if j.val % 2 == 0 then w * Float.cos ((j.val / 2).toFloat * x)
    else w * Float.sin ((j.val / 2).toFloat * x)

/-- `∫ℝ e^{-(x-1)²} e^{i k x} = √π e^{-k²/4} e^{i k}`. -/
def gaussPhaseExact : List Float :=
  (List.range 3).flatMap fun k =>
    let a := Float.sqrt 3.141592653589793 * Float.exp (-(k.toFloat * k.toFloat) / 4)
    [a * Float.cos k.toFloat, a * Float.sin k.toFloat]

/-- `Rule.apply` and `Rule.composite` of `r` on `[0, 1]` at `Complex64^[3]` are bit for bit those on
the interleaved `Float^[6]` (tolerance `0`: the real scalar acts on both parts separately). -/
def checkRuleComplex {n : Nat} (name : String) (r : Quad.Rule Float n) : IO Unit := do
  let a : Complex64^[3] := r.apply phaseF 0 1
  expect s!"{name} apply: Complex64 = interleaved" (dev (eCplx a) (eFlat (r.apply phaseFlat 0 1)) == 0)
  let c : Complex64^[3] := r.composite 7 phaseF 0 1
  expect s!"{name} composite: Complex64 = interleaved"
    (dev (eCplx c) (eFlat (r.composite 7 phaseFlat 0 1)) == 0)

/-- `Complex64^[3]` against the interleaved `Float^[6]` and the closed forms. -/
def checkComplex : IO Unit := do
  checkRuleComplex "simpson" (Quad.Rule.simpson : Quad.Rule Float 3)
  checkRuleComplex "trapezoid" (Quad.Rule.trapezoid : Quad.Rule Float 2)
  checkRuleComplex "gaussLegendre 5" (Quad.Rule.gaussLegendre 5 1e-12).rule
  let rc : Quad.Result Float (Complex64^[3]) := Quad.integrate phaseF 0 1
  let rf : Quad.Result Float (Float^[6]) := Quad.integrate phaseFlat 0 1
  showStats "integrate e^{ikx} ∫₀¹" rc
  expect "integrate e^{ikx} converged" (rc.status == .converged)
  expect "integrate e^{ikx} = interleaved: statistics" (sameStats rc rf)
  expectDev "integrate e^{ikx} = interleaved: value within 1e-14"
    (dev (eCplx rc.value) (eFlat rf.value)) 1e-14
  expectDev "integrate e^{ikx} = (e^{ik} - 1)/(ik)" (dev (eCplx rc.value) phaseExact) 1e-14
  let gc : Quad.Result Float (Complex64^[3]) := Quad.integrateOn gaussPhaseF .univ
  let gf : Quad.Result Float (Float^[6]) := Quad.integrateOn gaussPhaseFlat .univ
  showStats "integrateOn e^{-(x-1)²} e^{ikx} univ" gc
  expect "integrateOn Gaussian phase converged" (gc.status == .converged)
  expect "integrateOn Gaussian phase = interleaved: statistics" (sameStats gc gf)
  expectDev "integrateOn Gaussian phase = interleaved: value within 1e-14"
    (dev (eCplx gc.value) (eFlat gf.value)) 1e-14
  expectDev "integrateOn Gaussian phase = √π e^{-k²/4} e^{ik}"
    (dev (eCplx gc.value) gaussPhaseExact) 1e-10

/-! #### Interpolation and tridiagonal solves at matrix-valued data -/

/-- Number of nodes of the interpolation tables. -/
abbrev nI1 : Nat := 7

/-- Non-uniform nodes in `[0, 1.5]`, strictly increasing. -/
def nodesF : Float^[nI1] := Tensor.ofFn fun i : Fin nI1 =>
  let t := i.val.toFloat; 0.2 * t + 0.01 * t * t

/-- Component `c` of the data at node `i`; the periodic tables wrap the last node to the first. -/
def dataC (per : Bool) (c : Fin 6) (i : Fin nI1) : Float :=
  let j : Fin nI1 := if per && i.val + 1 == nI1 then ⟨0, by decide⟩ else i
  let x := nodesF[j]
  Float.sin ((c.val.toFloat + 1) * x) + 0.3 * c.val.toFloat

/-- The matrix-valued table `(Float^[2, 3])^[n]` whose `(a, b)` entry is component `3 a + b`. -/
def tableM (per : Bool) : (Float^[2, 3])^[nI1] :=
  Tensor.ofFn fun i : Fin nI1 =>
    (Tensor.ofFn fun ab : Fin 2 × Fin 3 => dataC per ⟨3 * ab.1.val + ab.2.val, by omega⟩ i : Float^[2, 3])

/-- The scalar table of component `c`. -/
def tableS (per : Bool) (c : Fin 6) : Float^[nI1] := Tensor.ofFn fun i => dataC per c i

/-- Component `c` of a matrix value. -/
def comp (v : Float^[2, 3]) (c : Fin 6) : Float := v[((⟨c.val / 3, by omega⟩, ⟨c.val % 3, by omega⟩) : Fin 2 × Fin 3)]

/-- Component `c` of the matrix-valued end slope `s0` (resp. `sn`). -/
def slope (k : Float) (c : Fin 6) : Float := k * (c.val.toFloat + 1)

def slopeM (k : Float) : Float^[2, 3] :=
  Tensor.ofFn fun ab : Fin 2 × Fin 3 => slope k ⟨3 * ab.1.val + ab.2.val, by omega⟩

/-- Sample points inside and outside the nodes. -/
def samples : List Float := [-0.1, 0.0, 0.13, 0.5, 0.77, 1.2, 1.5, 1.7]

/-- `eval`, `deriv` and `integral` of the matrix-valued interpolant against the six scalar ones. -/
def checkInterp (name : String) (per : Bool) (mM : Interp.Method (Float^[2, 3]))
    (mS : Fin 6 → Interp.Method Float) : IO Unit := do
  let pM := Interp.interp1D mM nodesF (tableM per)
  let pS := fun c : Fin 6 => Interp.interp1D (mS c) nodesF (tableS per c)
  let mut d := 0.0
  for x in samples do
    for c in List.finRange 6 do
      d := max d ((comp (pM.eval x) c - (pS c).eval x).abs)
      d := max d ((comp (pM.deriv x) c - (pS c).deriv x).abs)
      d := max d ((comp (pM.integral 0.1 x) c - (pS c).integral 0.1 x).abs)
  expectDev s!"interp1D {name}: Float^[2, 3] table = six scalar tables" d 1e-14

def checkInterpAll : IO Unit := do
  checkInterp "nearest" false .nearest fun _ => .nearest
  checkInterp "linear" false .linear fun _ => .linear
  checkInterp "lagrange" false .lagrange fun _ => .lagrange
  checkInterp "cubicSpline notAKnot" false (.cubicSpline .notAKnot) fun _ =>
    .cubicSpline .notAKnot
  checkInterp "cubicSpline natural" false (.cubicSpline .natural) fun _ => .cubicSpline .natural
  checkInterp "cubicSpline clamped" false (.cubicSpline (.clamped (slopeM 1) (slopeM (-0.5))))
    fun c => .cubicSpline (.clamped (slope 1 c) (slope (-0.5) c))
  checkInterp "cubicSpline periodic" true (.cubicSpline .periodic) fun _ =>
    .cubicSpline .periodic

/-- The tridiagonal matrix of the solves: diagonally dominant, non-constant coefficients. -/
def triL : Float^[nI1] := Tensor.ofFn fun i => 0.3 + 0.1 * i.val.toFloat
def triD : Float^[nI1] := Tensor.ofFn fun i => 4.0 + 0.2 * i.val.toFloat
def triU : Float^[nI1] := Tensor.ofFn fun i => -0.5 + 0.05 * i.val.toFloat

/-- Entry `(i, c)` of a solve result: `none` gives `NaN`. -/
def checkTridiagonal (name : String)
    (solveM : Float^[nI1] → Float^[nI1] → Float^[nI1] → (Float^[2, 3])^[nI1] →
      Option ((Float^[2, 3])^[nI1]))
    (solveS : Float^[nI1] → Float^[nI1] → Float^[nI1] → Float^[nI1] → Option (Float^[nI1])) :
    IO Unit := do
  match solveM triL triD triU (tableM false) with
  | none => expect s!"{name}: solve succeeds" false
  | some xm =>
    let mut d := 0.0
    for c in List.finRange 6 do
      match solveS triL triD triU (tableS false c) with
      | none => expect s!"{name}: scalar solve succeeds" false
      | some xs =>
        for i in List.finRange nI1 do
          d := max d ((comp xm[i] c - xs[i]).abs)
    expectDev s!"{name}: Float^[2, 3] right-hand side = six scalar solves" d 1e-14

/-- The two-table idiom: a product value interpolated as two tables equals the scalar
interpolants of its five components. -/
def checkPair : IO Unit := do
  let us : (Float^[3])^[nI1] := Tensor.ofFn fun i : Fin nI1 =>
    (Tensor.ofFn fun a : Fin 3 => dataC false ⟨a.val, by omega⟩ i : Float^[3])
  let ps : (Float^[2])^[nI1] := Tensor.ofFn fun i : Fin nI1 =>
    (Tensor.ofFn fun a : Fin 2 => dataC false ⟨3 + a.val, by omega⟩ i : Float^[2])
  let mut d := 0.0
  for x in samples do
    let (u, p) := interpPair (.cubicSpline .natural) (.cubicSpline .natural) nodesF us ps x
    for a in List.finRange 3 do
      let s := Interp.interp1D (.cubicSpline .natural : Interp.Method Float) nodesF
        (tableS false ⟨a.val, by omega⟩)
      d := max d ((u[a] - s.eval x).abs)
    for a in List.finRange 2 do
      let s := Interp.interp1D (.cubicSpline .natural : Interp.Method Float) nodesF
        (tableS false ⟨3 + a.val, by omega⟩)
      d := max d ((p[a] - s.eval x).abs)
  expectDev "interpPair: product value = two tables = five scalar interpolants" d 1e-14

def checkInterpTri : IO Unit := do
  checkInterpAll
  checkTridiagonal "solveTridiagonal"
    (fun l d u b => LinearAlgebra.solveTridiagonal l d u b)
    (fun l d u b => LinearAlgebra.solveTridiagonal l d u b)
  checkTridiagonal "solveCyclicTridiagonal"
    (fun l d u b => LinearAlgebra.solveCyclicTridiagonal l d u b)
    (fun l d u b => LinearAlgebra.solveCyclicTridiagonal l d u b)
  checkPair

def run : IO Unit := do
  checkRule "simpson" (Quad.Rule.simpson : Quad.Rule Float 3)
  checkRule "trapezoid" (Quad.Rule.trapezoid : Quad.Rule Float 2)
  checkRule "gaussLegendre 5" (Quad.Rule.gaussLegendre 5 1e-12).rule
  checkProductAdaptive
  checkNestedAdaptive
  checkComplex
  checkInterpTri

end Run

end SciLeanRebornTests.ValuesGeneral
