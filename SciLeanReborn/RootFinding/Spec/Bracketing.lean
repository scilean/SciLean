module

public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.RootFinding.Impl.Bracketing
public import SciLeanReborn.RootFinding.Theory.Newton
public import SciLeanReborn.RootFinding.Theory.Bracketing
public import SciLeanReborn.RootFinding.Theory.Brent
public import SciLeanReborn.LinearAlgebra.Spec.Scalar

/-!
# Spec: bracketing root finders

`Impl.Roots.bisection` and `Impl.Roots.brent` satisfy the bracketing theorems of
`SciLeanReborn.RootFinding`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Roots

open NumLean SciLeanReborn.Roots SciLeanReborn.Theory.Roots SciLeanReborn.Spec.LinearAlgebra

/-- The loop of `Impl.Roots.bisection` at `ℝ`, started with `k` halvings done on the bracket
`(a, b)` (with the cached `f a`), ends after `j` more halvings: it reports `converged` or
`maxIter`, its point is the midpoint of the `j`-th `bisectStep` iterate, and `converged` means
that the iterate's width passes the stopping test.
Proof: routine (induction on the fuel). -/
theorem bisectionLoop_eq_iterate (f : ℝ → ℝ) (xtol rtol : ℝ) (fuel k : ℕ) (a b : ℝ) :
    ∃ j, (Impl.Roots.bisectionLoop f xtol rtol fuel k a b (f a)).iterations = k + j ∧
      (Impl.Roots.bisectionLoop f xtol rtol fuel k a b (f a)).status ≠ .noBracket ∧
      (Impl.Roots.bisectionLoop f xtol rtol fuel k a b (f a)).x =
        ((Nat.iterate (bisectStep f) j (a, b)).1 + (Nat.iterate (bisectStep f) j (a, b)).2) / 2 ∧
      ((Impl.Roots.bisectionLoop f xtol rtol fuel k a b (f a)).status = .converged →
        |(Nat.iterate (bisectStep f) j (a, b)).2 - (Nat.iterate (bisectStep f) j (a, b)).1| ≤
          xtol + rtol * |(Impl.Roots.bisectionLoop f xtol rtol fuel k a b (f a)).x|) := by
  induction fuel generalizing k a b with
  | zero =>
    by_cases h : |b - a| ≤ xtol + rtol * |(a + b) / 2|
    · refine ⟨0, ?_⟩
      simp [Impl.Roots.bisectionLoop, h]
    · refine ⟨0, ?_⟩
      simp [Impl.Roots.bisectionLoop, h]
  | succ n ih =>
    by_cases h : |b - a| ≤ xtol + rtol * |(a + b) / 2|
    · refine ⟨0, ?_⟩
      simp [Impl.Roots.bisectionLoop, h]
    · by_cases hm : f a * f ((a + b) / 2) ≤ 0
      · obtain ⟨j, hj⟩ := ih (k + 1) a ((a + b) / 2)
        refine ⟨j + 1, ?_⟩
        have e : bisectStep f (a, b) = (a, (a + b) / 2) := by simp [bisectStep, hm]
        simp only [Impl.Roots.bisectionLoop, h, hm, rle_real, rabs_real, decide_eq_true_eq,
          ite_false, ite_true, Function.iterate_succ_apply, e]
        convert hj using 2
        omega
      · obtain ⟨j, hj⟩ := ih (k + 1) ((a + b) / 2) b
        refine ⟨j + 1, ?_⟩
        have e : bisectStep f (a, b) = ((a + b) / 2, b) := by simp [bisectStep, hm]
        simp only [Impl.Roots.bisectionLoop, h, hm, rle_real, rabs_real, decide_eq_true_eq,
          ite_false, Function.iterate_succ_apply, e]
        convert hj using 2
        omega

/-- At `ℝ`, `Impl.Roots.bisection` on a bracket with `f a * f b ≤ 0` does not report `noBracket`,
and returns the midpoint of the `iterations`-th `bisectStep` iterate of `(a, b)`; if it reports
`converged`, that iterate's width passes the stopping test.
Proof: routine (`bisectionLoop_eq_iterate` with `k = 0`). -/
theorem bisection_eq_iterate (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hs : f a * f b ≤ 0) :
    (Impl.Roots.bisection f a b cfg).status ≠ .noBracket ∧
      (Impl.Roots.bisection f a b cfg).x =
        ((Nat.iterate (bisectStep f) (Impl.Roots.bisection f a b cfg).iterations (a, b)).1 +
          (Nat.iterate (bisectStep f) (Impl.Roots.bisection f a b cfg).iterations (a, b)).2) / 2 ∧
      ((Impl.Roots.bisection f a b cfg).status = .converged →
        |(Nat.iterate (bisectStep f) (Impl.Roots.bisection f a b cfg).iterations (a, b)).2 -
          (Nat.iterate (bisectStep f) (Impl.Roots.bisection f a b cfg).iterations (a, b)).1| ≤
          cfg.xtol + cfg.rtol * |(Impl.Roots.bisection f a b cfg).x|) := by
  have e : Impl.Roots.bisection f a b cfg =
      Impl.Roots.bisectionLoop f cfg.xtol cfg.rtol cfg.maxIter 0 a b (f a) := by
    simp [Impl.Roots.bisection, not_lt.mpr hs]
  obtain ⟨j, hj, h1, h2, h3⟩ := bisectionLoop_eq_iterate f cfg.xtol cfg.rtol cfg.maxIter 0 a b
  rw [e]
  rw [zero_add] at hj
  rw [hj]
  exact ⟨h1, h2, h3⟩

/-- Bisection always returns the midpoint of a bracket that has been halved `iterations` times,
so a root is within `(b - a) / 2 ^ (iterations + 1)` of the result, whatever the status.
Proof: routine (`bisection_eq_iterate`, then the Theory error bound for the iterates). -/
theorem bisection_error_le (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.bisection f a b cfg).x - x| ≤
        (b - a) / 2 ^ ((Impl.Roots.bisection f a b cfg).iterations + 1) := by
  obtain ⟨-, hx, -⟩ := bisection_eq_iterate f a b cfg hs
  rw [hx]
  exact bisectStep_iterate_error_le hab hs hc _

/-- When bisection reports `converged`, the result is within the requested tolerance of a root.
Proof: routine (the root in the final bracket is within half its width of the midpoint, and the
width passes the stopping test). -/
theorem bisection_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (Impl.Roots.bisection f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.bisection f a b cfg).x - x| ≤
        cfg.xtol + cfg.rtol * |(Impl.Roots.bisection f a b cfg).x| := by
  obtain ⟨-, hx, hw⟩ := bisection_eq_iterate f a b cfg hs
  have hw := hw h
  set k := (Impl.Roots.bisection f a b cfg).iterations
  obtain ⟨h1, h2, h3⟩ := bisectStep_iterate_mem f a b hab k
  obtain ⟨x, hxm, hfx, hxe⟩ := exists_root_midpoint_error_le h2
    (hc.mono (Set.Icc_subset_Icc h1 h3)) (bisectStep_iterate_mul_nonpos f a b hs k)
  refine ⟨x, ⟨h1.trans hxm.1, hxm.2.trans h3⟩, hfx, ?_⟩
  rw [hx] at hw ⊢
  have hnn : 0 ≤
      (Nat.iterate (bisectStep f) k (a, b)).2 - (Nat.iterate (bisectStep f) k (a, b)).1 :=
    sub_nonneg.mpr h2
  rw [abs_of_nonneg hnn] at hw
  linarith

/-- Brent maintains a sign-changing bracket inside `[a, b]`, so a converged result is within the
requested tolerance of a root.
Proof: planned (bracket invariant of every Brent step: interpolation, secant and bisection all
land inside the current bracket; then the intermediate value theorem). -/
theorem brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (Impl.Roots.brent f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.brent f a b cfg).x - x| ≤
        cfg.xtol + cfg.rtol * |(Impl.Roots.brent f a b cfg).x| := by
  sorry

/-- Bracketing methods report `noBracket` exactly when the endpoint values have the same strict
sign. Proof: routine. -/
theorem brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) :
    (Impl.Roots.brent f a b cfg).status = .noBracket ↔ 0 < f a * f b := by
  sorry

end SciLeanReborn.Spec.Roots
