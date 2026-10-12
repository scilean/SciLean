module

public import SciLeanReborn.RootFinding.Types
public import SciLeanReborn.RootFinding.Internal.Impl.Open
public import SciLeanReborn.RootFinding.Internal.Theory.Newton
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: open root finders

`Impl.Roots.newton` satisfies the theorems of `SciLeanReborn.RootFinding` about open methods,
at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Roots

open NumLean SciLeanReborn.Roots SciLeanReborn.Spec.LinearAlgebra

/-- At `ℝ`, started with the value and derivative that `fdf` returns at `x`, every exit of
`newtonLoop` returns the value that `fdf` computes at the returned point.
Proof: routine (induction on the fuel). -/
theorem newtonLoop_fx (fdf : ℝ → ℝ × ℝ) (cfg : Config ℝ) (fuel : ℕ) :
    ∀ (k : ℕ) (x : ℝ),
      (Impl.Roots.newtonLoop fdf cfg fuel k x (fdf x).1 (fdf x).2).fx =
        (fdf (Impl.Roots.newtonLoop fdf cfg fuel k x (fdf x).1 (fdf x).2).x).1 := by
  induction fuel with
  | zero =>
    intro k x
    by_cases h : |(fdf x).1| ≤ cfg.ftol <;>
      simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, decide_eq_true_eq, h, ite_true,
        ite_false]
  | succ n ih =>
    intro k x
    by_cases h : |(fdf x).1| ≤ cfg.ftol
    · simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, decide_eq_true_eq, h, ite_true]
    · by_cases hd : (fdf x).2 = 0
      · simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, req_real, decide_eq_true_eq, h,
          hd, ite_true, ite_false]
      · by_cases hs : 0 < cfg.xtol + cfg.rtol * |x - (fdf x).1 / (fdf x).2| ∧
            |x - (fdf x).1 / (fdf x).2 - x| ≤ cfg.xtol + cfg.rtol * |x - (fdf x).1 / (fdf x).2|
        · simp only [Impl.Roots.newtonLoop, rle_real, rlt_real, rabs_real, req_real,
            decide_eq_true_eq, Bool.and_eq_true, h, hd, hs, and_self, ite_true, ite_false]
        · simpa only [Impl.Roots.newtonLoop, rle_real, rlt_real, rabs_real, req_real,
            decide_eq_true_eq, Bool.and_eq_true, h, hd, hs, ite_false]
            using ih (k + 1) (x - (fdf x).1 / (fdf x).2)

/-- Residual bookkeeping: `fx` is the function value at the returned point (all scalar methods).
Proof: routine. -/
theorem newton_fx (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ) :
    (Impl.Roots.newton fdf x0 cfg).fx = (fdf (Impl.Roots.newton fdf x0 cfg).x).1 :=
  newtonLoop_fx fdf cfg cfg.maxIter 0 x0

/-- At `ℝ` with `xtol = rtol = 0`, the step test never passes, so a `converged` exit of
`newtonLoop` is the residual test `|fx| ≤ ftol` at the returned point.
Proof: routine (induction on the fuel). -/
theorem newtonLoop_converged (fdf : ℝ → ℝ × ℝ) (cfg : Config ℝ) (hx : cfg.xtol = 0)
    (hr : cfg.rtol = 0) (fuel : ℕ) :
    ∀ (k : ℕ) (x fx dfx : ℝ),
      (Impl.Roots.newtonLoop fdf cfg fuel k x fx dfx).status = .converged →
        |(Impl.Roots.newtonLoop fdf cfg fuel k x fx dfx).fx| ≤ cfg.ftol := by
  induction fuel with
  | zero =>
    intro k x fx dfx
    by_cases h : |fx| ≤ cfg.ftol <;>
      simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, decide_eq_true_eq, h, ite_true,
        ite_false, reduceCtorEq, imp_self]
  | succ n ih =>
    intro k x fx dfx
    by_cases h : |fx| ≤ cfg.ftol
    · simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, decide_eq_true_eq, h, ite_true,
        imp_self]
    · by_cases hd : dfx = 0
      · simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, req_real, decide_eq_true_eq, h,
          hd, ite_true, ite_false, reduceCtorEq, imp_self]
      · simpa only [Impl.Roots.newtonLoop, rle_real, rlt_real, rabs_real, req_real,
          decide_eq_true_eq, Bool.and_eq_true, h, hd, hx, hr, zero_mul, add_zero,
          lt_self_iff_false, false_and, ite_false]
          using ih (k + 1) (x - fx / dfx) (fdf (x - fx / dfx)).1 (fdf (x - fx / dfx)).2

/-- At `ℝ` with `fdf x = (f x, deriv f x)` and `xtol = rtol = 0`, the step test never passes, and
the residual test and a zero derivative end the loop with another status, so an exit with
`maxIter` is the `fuel`-th Newton iterate of the start (for every `ftol`).
Proof: routine (induction on the fuel). -/
theorem newtonLoop_maxIter (f : ℝ → ℝ) (cfg : Config ℝ) (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
    (fuel : ℕ) :
    ∀ (k : ℕ) (x : ℝ),
      (Impl.Roots.newtonLoop (fun x => (f x, deriv f x)) cfg fuel k x (f x) (deriv f x)).status =
          .maxIter →
        (Impl.Roots.newtonLoop (fun x => (f x, deriv f x)) cfg fuel k x (f x) (deriv f x)).x =
          Nat.iterate (newtonStep f) fuel x := by
  induction fuel with
  | zero =>
    intro k x
    by_cases h : |f x| ≤ cfg.ftol <;>
      simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, decide_eq_true_eq, h, ite_true,
        ite_false, reduceCtorEq, Function.iterate_zero, id, forall_const, implies_true]
  | succ n ih =>
    intro k x
    by_cases h : |f x| ≤ cfg.ftol
    · simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, decide_eq_true_eq, h, ite_true,
        reduceCtorEq, false_implies]
    · by_cases hd : deriv f x = 0
      · simp only [Impl.Roots.newtonLoop, rle_real, rabs_real, req_real, decide_eq_true_eq, h,
          hd, ite_true, ite_false, reduceCtorEq, false_implies]
      · rw [Function.iterate_succ_apply]
        simpa only [Impl.Roots.newtonLoop, rle_real, rlt_real, rabs_real, req_real,
          decide_eq_true_eq, Bool.and_eq_true, h, hd, hx, hr, zero_mul, add_zero,
          lt_self_iff_false, false_and, ite_false, newtonStep]
          using ih (k + 1) (x - f x / deriv f x)

-- `hf` is not needed: a residual exit reports `converged`, so `maxIter` already excludes it.
set_option linter.unusedVariables false in
/-- `newton` computes the textbook recurrence: with the tolerances off (so only `maxIter`
stops it) and no zero derivative met, the result is the `maxIter`-th Newton iterate of `x0`.
Proof: routine (`newtonLoop_maxIter`). -/
theorem newton_eq_iterate (f : ℝ → ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0) (hf : cfg.ftol = 0)
    (h : (Impl.Roots.newton (fun x => (f x, deriv f x)) x0 cfg).status = .maxIter) :
    (Impl.Roots.newton (fun x => (f x, deriv f x)) x0 cfg).x =
      Nat.iterate (newtonStep f) cfg.maxIter x0 :=
  newtonLoop_maxIter f cfg hx hr cfg.maxIter 0 x0 h

/-- A converged Newton result has a small residual.
Proof: routine. -/
theorem newton_converged (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Config ℝ)
    (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
    (h : (Impl.Roots.newton fdf x0 cfg).status = .converged) :
    |(fdf (Impl.Roots.newton fdf x0 cfg).x).1| ≤ cfg.ftol := by
  rw [← newton_fx]
  exact newtonLoop_converged fdf cfg hx hr cfg.maxIter 0 x0 (fdf x0).1 (fdf x0).2 h

end SciLeanReborn.Spec.Roots
