module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Impl.Scalar
public import SciLeanReborn.Optimization.Theory.BrentMin
public import SciLeanReborn.Optimization.Theory.Golden
public import SciLeanReborn.Optimization.Theory.Unimodal
public import SciLeanReborn.LinearAlgebra.Spec.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spec: scalar minimization

`Impl.Optim.goldenSection` and `Impl.Optim.minimize1D` satisfy the theorems of
`SciLeanReborn.Optimization`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Theory.Optim SciLeanReborn.Spec.LinearAlgebra
  SciLeanReborn.Impl.LinearAlgebra

/-- At `ℝ`, `(√5 - 1) / 2` computed by `ROps.sqrt` is `invPhi`.
Proof: routine (`ROps.sqrt` is `Real.sqrt` at `ℝ`). -/
theorem ip_real : ((ROps.sqrt (5 : ℝ) - 1) / 2 : ℝ) = invPhi := rfl

/-- A golden-section step keeps the bracket ordered.
Proof: routine (the width is multiplied by `invPhi > 0`). -/
theorem goldenStep_le (f : ℝ → ℝ) {p : ℝ × ℝ} (h : p.1 ≤ p.2) :
    (goldenStep f p).1 ≤ (goldenStep f p).2 := by
  have := goldenStep_width f p
  have := invPhi_pos
  nlinarith

/-- The loop of `Impl.Optim.goldenSection` at `ℝ`, started with `k` steps done on the bracket
`[a, b]` whose interior points and their values are cached, ends after `j` more steps: its
`iterations` is `k + j` and its point lies in the `j`-th `goldenStep` iterate of `(a, b)`.
Proof: routine (induction on the fuel; the reused interior point is
`goldenRight_goldenRight` / `goldenLeft_goldenLeft`). -/
theorem goldenSectionLoop_eq_iterate (f : ℝ → ℝ) (xtol rtol : ℝ) (fuel k : ℕ) :
    ∀ (a b c d : ℝ), a ≤ b → c = goldenLeft a b → d = goldenRight a b →
    ∃ j, (Impl.Optim.goldenSectionLoop f invPhi xtol rtol fuel k a b c (f c) d (f d)).iterations
        = k + j ∧
      (Impl.Optim.goldenSectionLoop f invPhi xtol rtol fuel k a b c (f c) d (f d)).x ∈
        Set.Icc (Nat.iterate (goldenStep f) j (a, b)).1 (Nat.iterate (goldenStep f) j (a, b)).2 := by
  induction fuel generalizing k with
  | zero =>
    intro a b c d hab hc hd
    refine ⟨0, ?_⟩
    have hcm := goldenLeft_mem hab
    have hdm := goldenRight_mem hab
    subst hc hd
    rw [Impl.Optim.goldenSectionLoop]
    simp only [rle_real, rlt_real, rabs_real, decide_eq_true_eq]
    split_ifs <;> simp [hcm, hdm]
  | succ n ih =>
    intro a b c d hab hc hd
    have hcm := goldenLeft_mem hab
    have hdm := goldenRight_mem hab
    subst hc hd
    rw [Impl.Optim.goldenSectionLoop]
    simp only [rle_real, rlt_real, rabs_real, decide_eq_true_eq]
    by_cases h : b - a ≤ xtol + rtol * |if f (goldenLeft a b) < f (goldenRight a b)
        then goldenLeft a b else goldenRight a b|
    · refine ⟨0, ?_⟩
      simp only [h, ↓reduceIte]
      split_ifs <;> simp [hcm, hdm]
    · simp only [h, ↓reduceIte]
      by_cases h2 : f (goldenLeft a b) < f (goldenRight a b)
      · have e : goldenStep f (a, b) = (a, goldenRight a b) := by simp [goldenStep, h2]
        obtain ⟨j, hj1, hj2⟩ := ih (k + 1) a (goldenRight a b)
          (goldenRight a b - (goldenRight a b - a) * invPhi) (goldenLeft a b) hdm.1 rfl
          (goldenRight_goldenRight a b).symm
        refine ⟨j + 1, ?_, ?_⟩
        · simp only [h2, ↓reduceIte]
          omega
        · rw [Function.iterate_succ_apply, e]
          simp only [h2, ↓reduceIte]
          exact hj2
      · have e : goldenStep f (a, b) = (goldenLeft a b, b) := by simp [goldenStep, h2]
        obtain ⟨j, hj1, hj2⟩ := ih (k + 1) (goldenLeft a b) b (goldenRight a b)
          (goldenLeft a b + (b - goldenLeft a b) * invPhi) hcm.2 (goldenLeft_goldenLeft a b).symm
          rfl
        refine ⟨j + 1, ?_, ?_⟩
        · simp only [h2, ↓reduceIte]
          omega
        · rw [Function.iterate_succ_apply, e]
          simp only [h2, ↓reduceIte]
          exact hj2

/-- Golden-section search on a strictly unimodal function: the minimizer stays in the bracket, which
shrinks by `1/φ` per iteration, so the result is within `(b - a) / φ ^ iterations` of the
minimizer. Proof: routine (`goldenSectionLoop_eq_iterate`, the iterates of `goldenStep_mem` and
`goldenStep_iterate_width`). -/
theorem goldenSection_error_le (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ) :
    |(Impl.Optim.goldenSection f a b xtol rtol maxIter).x - z| ≤
      (b - a) / ((1 + Real.sqrt 5) / 2) ^
        (Impl.Optim.goldenSection f a b xtol rtol maxIter).iterations := by
  have e : Impl.Optim.goldenSection f a b xtol rtol maxIter =
      Impl.Optim.goldenSectionLoop f invPhi xtol rtol maxIter 0 a b (goldenLeft a b)
        (f (goldenLeft a b)) (goldenRight a b) (f (goldenRight a b)) := by
    simp only [Impl.Optim.goldenSection, rmin_real, rmax_real, min_eq_left hab, max_eq_right hab]
    rfl
  rw [e]
  obtain ⟨j, hj1, hj2⟩ := goldenSectionLoop_eq_iterate f xtol rtol maxIter 0 a b _ _ hab rfl rfl
  obtain ⟨-, -, -, hz⟩ := goldenStep_iterate_mem hu (p := (a, b)) le_rfl hab le_rfl hu.1 j
  have hq : (b - a) / ((1 + Real.sqrt 5) / 2) ^ j = (b - a) * invPhi ^ j := by
    rw [invPhi_eq, one_div_pow, mul_one_div]
  rw [hj1, zero_add, hq]
  have hw := goldenStep_iterate_width f (a, b) j
  simp only at hw
  rw [abs_le]
  constructor <;> linarith [hj2.1, hj2.2, hz.1, hz.2]

/-- A converged `minimize1D` on a strictly unimodal function is within the tolerance of
the minimizer. Proof: planned (Brent's method maintains a bracket containing the minimizer of a unimodal
function; the stopping test bounds its width). -/
theorem minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ)
    (h : (Impl.Optim.minimize1D f a b xtol rtol maxIter).status = .converged) :
    |(Impl.Optim.minimize1D f a b xtol rtol maxIter).x - z| ≤
      xtol + rtol * |(Impl.Optim.minimize1D f a b xtol rtol maxIter).x| := by
  sorry

end SciLeanReborn.Spec.Optim
