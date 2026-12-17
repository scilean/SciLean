/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Types
public import SciLean.RootFinding.Internal.Impl.Bracketing
public import SciLean.RootFinding.Internal.Theory.Newton
public import SciLean.RootFinding.Internal.Theory.Bracketing
public import SciLean.RootFinding.Internal.Theory.Brent
public import SciLean.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: bracketing root finders

`Impl.Roots.bisection` and `Impl.Roots.brent` satisfy the bracketing theorems of
`SciLean.RootFinding`, at `ℝ`.
-/

@[expose] public section

namespace SciLean.Spec.Roots

open NumLean SciLean.Roots SciLean.Theory.Roots SciLean.Spec.LinearAlgebra
  SciLean.Impl.LinearAlgebra
open SciLean.Spec.LinearAlgebra (abs_real max_real min_real)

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
        simp only [Impl.Roots.bisectionLoop, h, hm, abs_real,
          SciLean.Spec.LinearAlgebra.isNaN_real, Bool.false_eq_true, ite_false, ite_true,
          Function.iterate_succ_apply, e]
        convert hj using 2
        omega
      · obtain ⟨j, hj⟩ := ih (k + 1) ((a + b) / 2) b
        refine ⟨j + 1, ?_⟩
        have e : bisectStep f (a, b) = ((a + b) / 2, b) := by simp [bisectStep, hm]
        simp only [Impl.Roots.bisectionLoop, h, hm, abs_real,
          SciLean.Spec.LinearAlgebra.isNaN_real, Bool.false_eq_true, ite_false,
          Function.iterate_succ_apply, e]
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

/-! ### Brent–Dekker -/

/-- An `Impl.Roots.BrentState` at `ℝ` as a `Theory.Roots.BrentState`, field by field. -/
def brentStateToTheory (st : Impl.Roots.BrentState ℝ) : Theory.Roots.BrentState :=
  { a := st.a, b := st.b, c := st.c, d := st.d, fa := st.fa, fb := st.fb, fc := st.fc,
    mflag := st.mflag }

/-- At `ℝ`, `Impl.Roots.BrentState.orient` is `Theory.Roots.BrentState.orient`.
Proof: routine. -/
theorem brentStateToTheory_orient (st : Impl.Roots.BrentState ℝ) :
    brentStateToTheory st.orient = (brentStateToTheory st).orient := by
  unfold Impl.Roots.BrentState.orient Theory.Roots.BrentState.orient
  by_cases h : |st.fa| < |st.fb| <;> simp [h, brentStateToTheory]

/-- At `ℝ`, `Impl.Roots.brentInit` is `Theory.Roots.brentInit`.
Proof: routine. -/
theorem brentStateToTheory_brentInit (a b fa fb : ℝ) :
    brentStateToTheory (Impl.Roots.brentInit a b fa fb) = Theory.Roots.brentInit a b fa fb := by
  unfold Impl.Roots.brentInit Theory.Roots.brentInit
  by_cases h : |fa| < |fb| <;>
    simp [h, brentStateToTheory, Impl.Roots.BrentState.orient, Theory.Roots.BrentState.orient]

/-- At `ℝ`, the interpolation candidate of `Impl.Roots.brentStep` is
`Theory.Roots.brentCandidate`.
Proof: routine. -/
theorem brentCandidate_toTheory (st : Impl.Roots.BrentState ℝ) :
    brentCandidate (brentStateToTheory st) =
      if (!req st.fa st.fc && !req st.fb st.fc) = true then
        st.a * st.fb * st.fc / ((st.fa - st.fb) * (st.fa - st.fc)) +
          st.b * st.fa * st.fc / ((st.fb - st.fa) * (st.fb - st.fc)) +
          st.c * st.fa * st.fb / ((st.fc - st.fa) * (st.fc - st.fb))
      else st.b - st.fb * (st.b - st.a) / (st.fb - st.fa) := by
  simp [brentCandidate, brentStateToTheory]
  rfl

/-- At `ℝ`, `Theory.Roots.brentChoice` is the choice of the evaluated point in
`Impl.Roots.brentStep`, written with the comparison helpers.
Proof: routine (rewrite the helpers, then split on `mflag`). -/
theorem brentChoice_toTheory (xtol rtol : ℝ) (st : Impl.Roots.BrentState ℝ) :
    brentChoice xtol rtol (brentStateToTheory st) =
      let s₀ := brentCandidate (brentStateToTheory st)
      let u := (3 * st.a + st.b) / 4
      let lo := ROps.min u st.b
      let hi := ROps.max u st.b
      let δ := xtol + rtol * ROps.abs st.b
      let bisect :=
        !(decide (lo < s₀) && decide (s₀ < hi)) ||
        (st.mflag && decide (ROps.abs (st.b - st.c) / 2 ≤ ROps.abs (s₀ - st.b))) ||
        (!st.mflag && decide (ROps.abs (st.c - st.d) / 2 ≤ ROps.abs (s₀ - st.b))) ||
        (st.mflag && decide (ROps.abs (st.b - st.c) ≤ δ)) ||
        (!st.mflag && decide (ROps.abs (st.c - st.d) ≤ δ))
      (if bisect then (st.a + st.b) / 2 else s₀, bisect) := by
  obtain ⟨a, b, c, d, fa, fb, fc, _ | _⟩ := st <;>
    simp only [brentChoice, brentStateToTheory, abs_real, min_real,
      max_real, Bool.decide_or, Bool.decide_and, decide_not, Bool.decide_eq_true,
      Bool.decide_eq_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.false_or, decide_true, Bool.or_assoc]
  all_goals rfl

/-- At `ℝ`, `Impl.Roots.brentStep` is `Theory.Roots.brentStep` with the tolerances of `cfg`.
Proof: routine (unfold both and rewrite the comparison helpers). -/
theorem brentStateToTheory_brentStep (f : ℝ → ℝ) (cfg : Config ℝ)
    (st : Impl.Roots.BrentState ℝ) :
    brentStateToTheory (Impl.Roots.brentStep f cfg st) =
      Theory.Roots.brentStep f cfg.xtol cfg.rtol (brentStateToTheory st) := by
  unfold Impl.Roots.brentStep Theory.Roots.brentStep
  rw [brentChoice_toTheory, brentCandidate_toTheory]
  dsimp only
  rw [brentStateToTheory_orient]
  congr 1
  simp only [brentStateToTheory]
  split_ifs <;> rfl


/-- At `ℝ`, the Brent–Dekker loop started on a state whose Theory image satisfies `BrentInv`
either reports `converged` at a reached state `s` satisfying `BrentInv`, with `x = s.b` and one of
the two stopping tests (an exact zero with a nonnegative tolerance, or the bracket width), or
reports `maxIter`.
Proof: routine (induction on the fuel, with `brentStep_inv` for the invariant). -/
theorem brentLoop_spec (f : ℝ → ℝ) (a₀ b₀ : ℝ) (cfg : Config ℝ) (fuel k : ℕ)
    (st : Impl.Roots.BrentState ℝ) (h : BrentInv f a₀ b₀ (brentStateToTheory st)) :
    ((Impl.Roots.brentLoop f cfg fuel k st).status = .converged ∧
      ∃ s : Theory.Roots.BrentState, BrentInv f a₀ b₀ s ∧
        (Impl.Roots.brentLoop f cfg fuel k st).x = s.b ∧
        ((s.fb = 0 ∧ 0 ≤ cfg.xtol + cfg.rtol * |s.b|) ∨
          |s.b - s.a| ≤ cfg.xtol + cfg.rtol * |s.b|)) ∨
      (Impl.Roots.brentLoop f cfg fuel k st).status = .maxIter := by
  induction fuel generalizing k st with
  | zero =>
    by_cases hz : st.fb = 0
    · by_cases hδ : 0 ≤ cfg.xtol + cfg.rtol * |st.b|
      · left
        refine ⟨by simp [Impl.Roots.brentLoop, hz, hδ], brentStateToTheory st, h,
          by simp [Impl.Roots.brentLoop, hz, brentStateToTheory], Or.inl ⟨hz, hδ⟩⟩
      · right
        simp [Impl.Roots.brentLoop, hz, hδ]
    · by_cases hw : |st.b - st.a| ≤ cfg.xtol + cfg.rtol * |st.b|
      · left
        refine ⟨by simp [Impl.Roots.brentLoop, hz, hw], brentStateToTheory st, h,
          by simp [Impl.Roots.brentLoop, hz, hw, brentStateToTheory], Or.inr hw⟩
      · right
        simp [Impl.Roots.brentLoop, hz, hw]
  | succ n ih =>
    by_cases hz : st.fb = 0
    · by_cases hδ : 0 ≤ cfg.xtol + cfg.rtol * |st.b|
      · left
        refine ⟨by simp [Impl.Roots.brentLoop, hz, hδ], brentStateToTheory st, h,
          by simp [Impl.Roots.brentLoop, hz, brentStateToTheory], Or.inl ⟨hz, hδ⟩⟩
      · right
        simp [Impl.Roots.brentLoop, hz, hδ]
    · by_cases hw : |st.b - st.a| ≤ cfg.xtol + cfg.rtol * |st.b|
      · left
        refine ⟨by simp [Impl.Roots.brentLoop, hz, hw], brentStateToTheory st, h,
          by simp [Impl.Roots.brentLoop, hz, hw, brentStateToTheory], Or.inr hw⟩
      · have e : Impl.Roots.brentLoop f cfg (n + 1) k st =
            Impl.Roots.brentLoop f cfg n (k + 1) (Impl.Roots.brentStep f cfg st) := by
          simp [Impl.Roots.brentLoop, hz, hw]
        rw [e]
        apply ih
        rw [brentStateToTheory_brentStep]
        exact brentStep_inv f a₀ b₀ cfg.xtol cfg.rtol _ h hz

/-- At `ℝ`, the Brent–Dekker loop never reports `noBracket`.
Proof: routine (induction on the fuel). -/
theorem brentLoop_ne_noBracket (f : ℝ → ℝ) (cfg : Config ℝ) (fuel k : ℕ)
    (st : Impl.Roots.BrentState ℝ) :
    (Impl.Roots.brentLoop f cfg fuel k st).status ≠ .noBracket := by
  induction fuel generalizing k st with
  | zero =>
    simp only [Impl.Roots.brentLoop]
    split_ifs <;> simp
  | succ n ih =>
    simp only [Impl.Roots.brentLoop]
    split_ifs <;> first | exact ih _ _ | simp

/-- At `ℝ`, `Impl.Roots.brent` on a bracket with `f a * f b ≤ 0` is `Impl.Roots.brentLoop` from
`Impl.Roots.brentInit`.
Proof: routine. -/
theorem brent_eq_brentLoop (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hs : f a * f b ≤ 0) :
    Impl.Roots.brent f a b cfg =
      Impl.Roots.brentLoop f cfg cfg.maxIter 0 (Impl.Roots.brentInit a b (f a) (f b)) := by
  simp [Impl.Roots.brent, not_lt.mpr hs]

/-- Brent maintains a sign-changing bracket inside `[a, b]`, so a converged result is within the
requested tolerance of a root.
Proof: routine (`brentLoop_spec` from `brentInit_inv`: at the stopping state either `b` is an exact
zero, or a root in the final bracket is within its width `|b - a|` of `b`). -/
theorem brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (Impl.Roots.brent f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.brent f a b cfg).x - x| ≤
        cfg.xtol + cfg.rtol * |(Impl.Roots.brent f a b cfg).x| := by
  rw [brent_eq_brentLoop f a b cfg hs] at h ⊢
  have hinv : BrentInv f a b (brentStateToTheory (Impl.Roots.brentInit a b (f a) (f b))) := by
    rw [brentStateToTheory_brentInit]
    exact brentInit_inv f a b hs
  rcases brentLoop_spec f a b cfg cfg.maxIter 0 _ hinv with ⟨-, s, hsi, hx, hstop⟩ | hm
  · rw [hx]
    rcases hstop with ⟨hz, hδ⟩ | hw
    · refine ⟨s.b, ?_, ?_, ?_⟩
      · rw [← Set.uIcc_of_le hab]
        exact hsi.2.2.2.2 Set.right_mem_uIcc
      · rw [← hsi.2.1, hz]
      · simpa using hδ
    · rw [← Set.uIcc_of_le hab] at hc
      obtain ⟨x, hxm, hfx⟩ := brentInv_exists_root hc hsi
      refine ⟨x, ?_, hfx, (Set.abs_sub_right_of_mem_uIcc hxm).trans hw⟩
      rw [← Set.uIcc_of_le hab]
      exact hsi.2.2.2.2 hxm
  · rw [hm] at h
    exact absurd h (by decide)

/-- Bracketing methods report `noBracket` exactly when the endpoint values have the same strict
sign. Proof: routine. -/
theorem brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) :
    (Impl.Roots.brent f a b cfg).status = .noBracket ↔ 0 < f a * f b := by
  by_cases hs : 0 < f a * f b
  · simp [Impl.Roots.brent, hs]
  · rw [brent_eq_brentLoop f a b cfg (not_lt.mp hs), iff_false_intro hs, iff_false]
    exact brentLoop_ne_noBracket f cfg cfg.maxIter 0 _

end SciLean.Spec.Roots
