module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.Scalar
public import SciLeanReborn.Optimization.Internal.Theory.BrentMin
public import SciLeanReborn.Optimization.Internal.Theory.Golden
public import SciLeanReborn.Optimization.Internal.Theory.Unimodal
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar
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
        Set.Icc (Nat.iterate (goldenStep f) j (a, b)).1
          (Nat.iterate (goldenStep f) j (a, b)).2 := by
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

/-- At `ℝ`, `Impl.Optim.brentBracket` with `fu = f u` and `fx = f x` is
`Theory.Optim.brentMinUpdate`.
Proof: routine (unfold; `rle_real`, `rlt_real`). -/
theorem brentBracket_eq (f : ℝ → ℝ) (a b x u : ℝ) :
    Impl.Optim.brentBracket a b x u (f u) (f x) = brentMinUpdate f a b x u := by
  simp only [Impl.Optim.brentBracket, brentMinUpdate, rle_real, rlt_real, decide_eq_true_eq]

/-- A bracket update with `f u ≤ f x` makes `u` the best point.
Proof: routine. -/
theorem brentMinUpdate_x_of_le (f : ℝ → ℝ) (a b x u : ℝ) (h : f u ≤ f x) :
    (brentMinUpdate f a b x u).2.2 = u := by
  unfold brentMinUpdate
  split_ifs <;> rfl

/-- A bracket update with `f x < f u` keeps the best point.
Proof: routine. -/
theorem brentMinUpdate_x_of_not_le (f : ℝ → ℝ) (a b x u : ℝ) (h : ¬ f u ≤ f x) :
    (brentMinUpdate f a b x u).2.2 = x := by
  unfold brentMinUpdate
  split_ifs <;> rfl

/-- The loop of `Impl.Optim.minimize1D` at `ℝ` keeps `BrentMinInv` with the cached `fx = f x`,
whatever the trial points are, so a `.converged` exit is within the bracket width of the minimizer,
which passed the width test.
Proof: routine (induction on the fuel; the clamped trial point is in the bracket by `clamp_mem`, and
the update is `brentMinUpdate_inv`, or the unchanged state when `u = x`). -/
theorem minimize1DLoop_converged {f : ℝ → ℝ} {a₀ b₀ z : ℝ} (hu : StrictUnimodalOn f a₀ b₀ z)
    (xtol rtol gs : ℝ) (fuel : ℕ) :
    ∀ (k : ℕ) (a b x w v fx fw fv e d : ℝ), BrentMinInv f a₀ b₀ z a b x → fx = f x →
      (Impl.Optim.minimize1DLoop f xtol rtol gs fuel k a b x w v fx fw fv e d).status
        = .converged →
      |(Impl.Optim.minimize1DLoop f xtol rtol gs fuel k a b x w v fx fw fv e d).x - z| ≤
        xtol + rtol *
          |(Impl.Optim.minimize1DLoop f xtol rtol gs fuel k a b x w v fx fw fv e d).x| := by
  induction fuel with
  | zero =>
    intro k a b x w v fx fw fv e d hinv hfx hst
    rw [Impl.Optim.minimize1DLoop] at hst ⊢
    simp only [rle_real, rabs_real, decide_eq_true_eq] at hst ⊢
    by_cases h : b - a ≤ xtol + rtol * |x|
    · simp only [h, ↓reduceIte]
      exact (hinv.abs_sub_le).trans h
    · simp [h] at hst
  | succ n ih =>
    intro k a b x w v fx fw fv e d hinv hfx hst
    have hab : a ≤ b := hinv.2.1.trans hinv.2.2.1
    subst hfx
    rw [Impl.Optim.minimize1DLoop] at hst ⊢
    simp only [rle_real, rabs_real, decide_eq_true_eq] at hst ⊢
    by_cases h : b - a ≤ xtol + rtol * |x|
    · simp only [h, ↓reduceIte]
      exact (hinv.abs_sub_le).trans h
    · simp only [h, ↓reduceIte] at hst ⊢
      set t := Impl.Optim.brentTrial gs ((xtol + rtol * |x|) / 4) a b x w v (f x) fw fv e d with ht
      simp only [req_real, rmax_real, rmin_real, decide_eq_true_eq] at hst ⊢
      set u := max a (min b t.1) with hu_def
      have hum : u ∈ Set.Icc a b := clamp_mem hab t.1
      by_cases hux : u = x
      · simp only [hux, ↓reduceIte] at hst ⊢
        exact ih _ a b x w v (f x) fw fv t.2.1 t.2.2 hinv rfl hst
      · simp only [hux, ↓reduceIte] at hst ⊢
        have hbr := brentBracket_eq f a b x u
        have hinv' := brentMinUpdate_inv hu hinv hum hux
        rw [← hbr] at hinv'
        by_cases hle : f u ≤ f x
        · have hx' := brentMinUpdate_x_of_le f a b x u hle
          rw [← hbr] at hx'
          simp only [hle, ↓reduceIte] at hst ⊢
          exact ih _ _ _ _ _ _ _ _ _ _ _ hinv' (by rw [hx']) hst
        · have hx' := brentMinUpdate_x_of_not_le f a b x u hle
          rw [← hbr] at hx'
          simp only [hle, ↓reduceIte] at hst ⊢
          split_ifs at hst ⊢ <;>
            exact ih _ _ _ _ _ _ _ _ _ _ _ hinv' (by rw [hx']) hst

/-- At `ℝ`, the golden ratio constant `(3 - √5) / 2` of `Impl.Optim.minimize1D` is `1 - invPhi`.
Proof: routine. -/
theorem gs_real : ((3 - ROps.sqrt (5 : ℝ)) / 2 : ℝ) = 1 - invPhi := by
  show (3 - Real.sqrt 5) / 2 = 1 - (Real.sqrt 5 - 1) / 2
  ring

/-- A converged `minimize1D` on a strictly unimodal function is within the tolerance of
the minimizer. Proof: routine (`minimize1DLoop_converged`: the loop keeps the bracket invariant
of `brentMinUpdate_inv`, and a converged exit passed the width test, which bounds `|x - z|` by
`BrentMinInv.abs_sub_le`). -/
theorem minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ)
    (h : (Impl.Optim.minimize1D f a b xtol rtol maxIter).status = .converged) :
    |(Impl.Optim.minimize1D f a b xtol rtol maxIter).x - z| ≤
      xtol + rtol * |(Impl.Optim.minimize1D f a b xtol rtol maxIter).x| := by
  have hx0 : a + (1 - invPhi) * (b - a) ∈ Set.Icc a b := by
    have := invPhi_pos; have := invPhi_lt_one
    constructor <;> nlinarith
  have e : Impl.Optim.minimize1D f a b xtol rtol maxIter =
      Impl.Optim.minimize1DLoop f xtol rtol ((3 - ROps.sqrt (5 : ℝ)) / 2) maxIter 0 a b
        (a + (1 - invPhi) * (b - a)) (a + (1 - invPhi) * (b - a)) (a + (1 - invPhi) * (b - a))
        (f (a + (1 - invPhi) * (b - a))) (f (a + (1 - invPhi) * (b - a)))
        (f (a + (1 - invPhi) * (b - a))) 0 0 := by
    simp only [Impl.Optim.minimize1D, rmin_real, rmax_real, min_eq_left hab, max_eq_right hab,
      gs_real]
  rw [e] at h ⊢
  exact minimize1DLoop_converged hu xtol rtol _ maxIter 0 a b _ _ _ _ _ _ 0 0
    (brentMinInv_init hab hx0 hu) rfl h

end SciLeanReborn.Spec.Optim
