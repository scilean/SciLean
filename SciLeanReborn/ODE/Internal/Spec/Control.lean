module

public import SciLeanReborn.ODE.Basic
public import SciLeanReborn.ODE.Internal.Impl.Control
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: positivity of the step size controller at `ℝ`

The facts about the pieces of `Impl/Control.lean` that the adaptive loop's proofs use: the error
norm is nonnegative, the initial step and the cap keep a positive step positive, the controller's
factor is at least `0.2` (so the step size never reaches `0`), and `stepDir` is `±1` in the
direction of `t1`.

* `errorNorm_nonneg`: `0 ≤ errorNorm cfg x x' e`.
* `capStep_pos`, `capStep_initStep_pos`: `capStep` keeps `0 < habs` positive, including for the
  user's `|cfg.initStep|`.
* `initialStep_pos`: for `t0 ≠ t1` the initial step is positive, by the branches of
  `select_initial_step`.
* `stepFactor_ge`, `stepFactor_pos`: for the controller `Controller.ofOrder q`, the factor is
  `≥ 0.2`.
* `stepDir_eq`, `stepDir_mul_pos`: `stepDir t0 t1 = ±1` and `0 < (t1 - t0) * stepDir t0 t1`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE
open SciLeanReborn.Spec.LinearAlgebra
open SciLeanReborn.Impl.LinearAlgebra (rlt req)

variable {X : Type} {n : ℕ} [HasFlatRepr X (Array ℝ) n]

/-- The weighted RMS error norm is nonnegative at every state `X` with flat storage (`ROps.sqrt` at `ℝ`
is `Real.sqrt`, nonnegative also for a negative argument). Proof: routine. -/
theorem wrmsNorm_nonneg (rtol atol : ℝ) (x x' e : X) :
    0 ≤ Impl.ODE.wrmsNorm rtol atol x x' e := by
  unfold Impl.ODE.wrmsNorm
  split
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- The public `errorNorm` with the default norm of a state with flat storage is `Impl.ODE.wrmsNorm`. Proof: `rfl`
(`ErrorNorm.Default` is `ErrorNorm.wrms` there). -/
theorem errorNorm_eq (cfg : Config ℝ) (x x' e : X) :
    errorNorm cfg x x' e = Impl.ODE.wrmsNorm cfg.rtol cfg.atol x x' e := rfl

/-- The default error norm is nonnegative. Proof: routine (`errorNorm_eq`, `wrmsNorm_nonneg`). -/
theorem errorNorm_nonneg (cfg : Config ℝ) (x x' e : X) : 0 ≤ errorNorm cfg x x' e := by
  rw [errorNorm_eq]
  exact wrmsNorm_nonneg _ _ _ _ _

/-- `capStep` keeps a positive step size positive: it is `habs`, or `min habs cfg.maxStep` with
`0 < cfg.maxStep`. Proof: routine (`rlt_real`, `rmin_real`). -/
theorem capStep_pos (cfg : Config ℝ) (habs : ℝ) (h : 0 < habs) :
    0 < Impl.ODE.capStep cfg habs := by
  unfold Impl.ODE.capStep
  by_cases hc : cfg.maxStep > 0
  · simp only [rlt_real, hc, decide_true, ite_true, rmin_real]
    exact lt_min h hc
  · simp only [rlt_real, hc, decide_false, Bool.false_eq_true, ite_false]
    exact h

/-- The first step of a solve with a given `cfg.initStep ≠ 0`, `capStep cfg |initStep|`, is
positive. Proof: routine (`capStep_pos`, `rabs_real`). -/
theorem capStep_initStep_pos (cfg : Config ℝ) (h : cfg.initStep ≠ 0) :
    0 < Impl.ODE.capStep cfg (Impl.LinearAlgebra.rabs cfg.initStep) := by
  rw [rabs_real]
  exact capStep_pos cfg _ (abs_pos.mpr h)

section Lawful

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Axpy ℝ Y] [CopyInto Y]

-- The statement does not mention `AddCommGroup Y` and `Module ℝ Y`, but the callers (`Lawful` level)
-- pass them, so the theorem keeps accepting them.
set_option linter.unusedSectionVars false in
/-- The initial step is positive for `t0 ≠ t1`, for every error norm: `h0` is `1e-6` or
`0.01 d0 / d1` with `d0, d1 ≥ 1e-5`, and `min h0 |t1 − t0| > 0`; `h1` is `max 1e-6 …` when
`max d1 d2 ≤ 0` and otherwise a positive real power (its base `0.01 / max d1 d2` has a positive
denominator); and `capStep` keeps positivity. No sign of the norm is needed, and the state is a
general `Y`: the result is a scalar, so the copy needs no law.
Proof: routine (`Real.rpow_pos_of_pos`, `capStep_pos`). -/
theorem initialStep_pos (f : ℝ → Y → Y → Y) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ Y) (q : ℕ)
    (t0 t1 : ℝ) (ht : t0 ≠ t1) (x0 f0 arg err : Y) :
    0 < (Impl.ODE.initialStep f cfg errNorm q t0 t1 x0 f0 arg err).1 := by
  have hspan : 0 < |t1 - t0| := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  unfold Impl.ODE.initialStep
  simp only []
  refine capStep_pos cfg _ ?_
  simp only [rmin_real, rabs_real]
  generalize errNorm.eval cfg.rtol cfg.atol x0 x0 x0 = d0
  generalize errNorm.eval cfg.rtol cfg.atol x0 x0 f0 = d1
  -- the first guess `h0`
  have h0pos : 0 < min (if rlt d0 (1e-5 : ℝ) || rlt d1 (1e-5 : ℝ) then (1e-6 : ℝ)
      else (0.01 : ℝ) * d0 / d1) |t1 - t0| := by
    refine lt_min ?_ hspan
    split_ifs with hc
    · norm_num
    · simp only [Bool.or_eq_true, rlt_real, decide_eq_true_eq, not_or, not_lt] at hc
      have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1e-5) hc.2
      exact div_pos (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hc.1)) this
  generalize min (if rlt d0 (1e-5 : ℝ) || rlt d1 (1e-5 : ℝ) then (1e-6 : ℝ)
      else (0.01 : ℝ) * d0 / d1) |t1 - t0| = h0 at h0pos ⊢
  refine lt_min (lt_min (mul_pos (by norm_num) h0pos) ?_) hspan
  generalize errNorm.eval cfg.rtol cfg.atol x0 x0 _ = d2
  split_ifs with hc
  · rw [rmax_real]
    exact lt_max_of_lt_left (by norm_num)
  · refine Real.rpow_pos_of_pos (div_pos (by norm_num) ?_) _
    simpa only [rle_real, rmax_real, decide_eq_true_eq, not_le] using hc

end Lawful

/-- For the controller `Controller.ofOrder q` the step factor is at least `0.2`, for every error
norm and rejection flag: `10` for `err = 0`, else `min (max (…) 0.2) 10 ≥ 0.2`, and `min 1 …`
after a rejection. Proof: routine (`rmin_real`, `rmax_real`, `req_real`). -/
theorem stepFactor_ge (q : ℕ) (rejected : Bool) (err : ℝ) :
    (0.2 : ℝ) ≤ Impl.ODE.stepFactor (Impl.ODE.Controller.ofOrder q : Impl.ODE.Controller ℝ)
      rejected err := by
  unfold Impl.ODE.stepFactor Impl.ODE.Controller.ofOrder
  simp only [req_real, rmin_real, rmax_real, decide_eq_true_eq]
  by_cases he : err = 0
  · simp only [he, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [he, ↓reduceIte]
    have h1 : (0.2 : ℝ) ≤ min (max ((0.9 : ℝ) * ROps.pow err (-1 / (q : ℝ))) 0.2) 10 :=
      le_min (le_max_right _ _) (by norm_num)
    split_ifs <;> first | exact h1 | exact le_min (by norm_num) h1

/-- The step factor of the controller `Controller.ofOrder q` is positive: the step size is never
driven to `0` by the controller. Proof: routine (`stepFactor_ge`). -/
theorem stepFactor_pos (q : ℕ) (rejected : Bool) (err : ℝ) :
    0 < Impl.ODE.stepFactor (Impl.ODE.Controller.ofOrder q : Impl.ODE.Controller ℝ) rejected err :=
  lt_of_lt_of_le (by norm_num) (stepFactor_ge q rejected err)

/-- The direction of integration is `1` or `-1`. Proof: routine. -/
theorem stepDir_eq (t0 t1 : ℝ) : Impl.ODE.stepDir t0 t1 = 1 ∨ Impl.ODE.stepDir t0 t1 = -1 := by
  unfold Impl.ODE.stepDir
  split_ifs <;> simp

/-- For `t0 ≠ t1` the steps go towards `t1`: `0 < (t1 - t0) * stepDir t0 t1`.
Proof: routine (`rlt_real`, cases on `t0 < t1`). -/
theorem stepDir_mul_pos (t0 t1 : ℝ) (ht : t0 ≠ t1) : 0 < (t1 - t0) * Impl.ODE.stepDir t0 t1 := by
  unfold Impl.ODE.stepDir
  rcases lt_or_gt_of_ne ht with h | h
  · simp [rlt_real, h]
  · have : ¬ t0 < t1 := not_lt.mpr h.le
    simp [rlt_real, this]
    linarith

end SciLeanReborn.Spec.ODE
