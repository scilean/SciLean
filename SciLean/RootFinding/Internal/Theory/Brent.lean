/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Internal.Theory.Bracketing

/-!
# Brent–Dekker: the exact recurrence

`brentStep` is one Brent–Dekker step on ℝ, a field-by-field transcription of
`Impl.Roots.brentStep` (with `<`, `≤`, `|·|`, `min`, `max` in place of the comparison helpers),
split into `brentCandidate` (the interpolation step `s₀`), `brentChoice` (the safeguards: the
evaluated point and whether it is a bisection) and `brentStep` itself. The invariant `BrentInv`
says that the state is a sign-changing bracket, nested in the original one, with the best point in
`b`; it is preserved by every step that does not start at an exact zero. Mathlib only: no scalar
class or `Impl` imports.
-/

@[expose] public section

namespace SciLean.Theory.Roots

/-- The state of Brent–Dekker: the contrapoint `a`, the best point `b`, the previous best point
`c` and the one before it `d`, the values of `f` at `a`, `b`, `c`, and whether the last step was a
bisection. -/
structure BrentState where
  /-- The contrapoint. -/
  a : ℝ
  /-- The best point. -/
  b : ℝ
  /-- The previous best point. -/
  c : ℝ
  /-- The best point before `c`. -/
  d : ℝ
  /-- `f a`. -/
  fa : ℝ
  /-- `f b`. -/
  fb : ℝ
  /-- `f c`. -/
  fc : ℝ
  /-- Whether the last step was a bisection. -/
  mflag : Bool

/-- The state oriented so that `|fb| ≤ |fa|`: swap `(a, fa)` and `(b, fb)` if `|fa| < |fb|`, else
keep it. -/
noncomputable def BrentState.orient (s : BrentState) : BrentState :=
  if |s.fa| < |s.fb| then { s with a := s.b, b := s.a, fa := s.fb, fb := s.fa } else s

/-- The initial state on `(a, b)` with `fa = f a` and `fb = f b`: orient so that `|fb| ≤ |fa|`,
then `c := a`, `fc := fa`, `d := a` and `mflag := true`. -/
noncomputable def brentInit (a b fa fb : ℝ) : BrentState :=
  let s := BrentState.orient { a, b, c := a, d := a, fa, fb, fc := fa, mflag := true }
  { s with c := s.a, d := s.a, fc := s.fa }

/-- The interpolation candidate `s₀` of a Brent step: inverse quadratic interpolation through
`(a, fa)`, `(b, fb)`, `(c, fc)` if `fa ≠ fc` and `fb ≠ fc`, else the secant step
`b - fb * (b - a) / (fb - fa)`. -/
noncomputable def brentCandidate (s : BrentState) : ℝ :=
  if s.fa ≠ s.fc ∧ s.fb ≠ s.fc then
    s.a * s.fb * s.fc / ((s.fa - s.fb) * (s.fa - s.fc)) +
      s.b * s.fa * s.fc / ((s.fb - s.fa) * (s.fb - s.fc)) +
      s.c * s.fa * s.fb / ((s.fc - s.fa) * (s.fc - s.fb))
  else s.b - s.fb * (s.b - s.a) / (s.fb - s.fa)

/-- The point at which a Brent step evaluates `f`, and whether it is a bisection. With
`u := (3 * a + b) / 4`, `δ := xtol + rtol * |b|` and `s₀ := brentCandidate s`, the candidate is
rejected, and the midpoint `(a + b) / 2` taken (flag `true`), if any of these holds: `s₀` is not
strictly between `u` and `b`; `mflag ∧ |s₀ - b| ≥ |b - c| / 2`; `¬mflag ∧ |s₀ - b| ≥ |c - d| / 2`;
`mflag ∧ |b - c| ≤ δ`; `¬mflag ∧ |c - d| ≤ δ`. Otherwise the point is `s₀` (flag `false`). -/
noncomputable def brentChoice (xtol rtol : ℝ) (s : BrentState) : ℝ × Bool :=
  let s₀ := brentCandidate s
  let u := (3 * s.a + s.b) / 4
  let lo := min u s.b
  let hi := max u s.b
  let δ := xtol + rtol * |s.b|
  let bisect : Bool := decide (
    ¬(lo < s₀ ∧ s₀ < hi) ∨
    (s.mflag = true ∧ |s.b - s.c| / 2 ≤ |s₀ - s.b|) ∨
    (s.mflag = false ∧ |s.c - s.d| / 2 ≤ |s₀ - s.b|) ∨
    (s.mflag = true ∧ |s.b - s.c| ≤ δ) ∨
    (s.mflag = false ∧ |s.c - s.d| ≤ δ))
  (if bisect then (s.a + s.b) / 2 else s₀, bisect)

/-- One Brent–Dekker step, as `Impl.Roots.brentStep`. With `(p, bis) := brentChoice xtol rtol s`
and `fs := f p`: `d := c`, `(c, fc) := (b, fb)`, `mflag := bis`, and `(b, fb) := (p, fs)` if
`fa * fs < 0`, else `(a, fa) := (p, fs)`; finally `orient`. -/
noncomputable def brentStep (f : ℝ → ℝ) (xtol rtol : ℝ) (s : BrentState) : BrentState :=
  let p := (brentChoice xtol rtol s).1
  let bis := (brentChoice xtol rtol s).2
  let fs := f p
  BrentState.orient <|
    if s.fa * fs < 0 then
      { a := s.a, b := p, c := s.b, d := s.c, fa := s.fa, fb := fs, fc := s.fb, mflag := bis }
    else
      { a := p, b := s.b, c := s.b, d := s.c, fa := fs, fb := s.fb, fc := s.fb, mflag := bis }

/-- The invariant of Brent–Dekker for `f` started on `(a₀, b₀)`: the cached values are `f` at
`a` and `b`, `f a * f b ≤ 0`, `b` is the best point (`|fb| ≤ |fa|`), and the bracket is inside the
original one. -/
def BrentInv (f : ℝ → ℝ) (a₀ b₀ : ℝ) (s : BrentState) : Prop :=
  s.fa = f s.a ∧ s.fb = f s.b ∧ s.fa * s.fb ≤ 0 ∧ |s.fb| ≤ |s.fa| ∧
    Set.uIcc s.a s.b ⊆ Set.uIcc a₀ b₀

/-- `orient` does not change the bracket as a set.
Proof: routine. -/
theorem uIcc_orient (s : BrentState) :
    Set.uIcc (BrentState.orient s).a (BrentState.orient s).b = Set.uIcc s.a s.b := by
  unfold BrentState.orient
  split_ifs
  · exact Set.uIcc_comm _ _
  · rfl

/-- Orienting a sign-changing bracket of `f` inside `[a₀, b₀]` gives a state satisfying `BrentInv`.
Proof: routine. -/
theorem brentInv_orient (f : ℝ → ℝ) (a₀ b₀ : ℝ) (s : BrentState) (h1 : s.fa = f s.a)
    (h2 : s.fb = f s.b) (h3 : s.fa * s.fb ≤ 0) (h4 : Set.uIcc s.a s.b ⊆ Set.uIcc a₀ b₀) :
    BrentInv f a₀ b₀ (BrentState.orient s) := by
  unfold BrentState.orient
  split_ifs with h
  · refine ⟨h2, h1, by simpa [mul_comm] using h3, h.le, ?_⟩
    simpa [Set.uIcc_comm] using h4
  · exact ⟨h1, h2, h3, not_lt.mp h, h4⟩

/-- The initial state of Brent–Dekker on a sign-changing bracket satisfies `BrentInv`.
Proof: routine. -/
theorem brentInit_inv (f : ℝ → ℝ) (a b : ℝ) (hs : f a * f b ≤ 0) :
    BrentInv f a b (brentInit a b (f a) (f b)) := by
  unfold brentInit
  let t : BrentState := { a, b, c := a, d := a, fa := f a, fb := f b, fc := f a, mflag := true }
  exact brentInv_orient f a b t rfl rfl hs subset_rfl

/-- The point at which a Brent step evaluates `f` (midpoint or accepted candidate) lies in the
current bracket.
Proof: routine. -/
theorem brentStep_mem (xtol rtol : ℝ) (s : BrentState) :
    (brentChoice xtol rtol s).1 ∈ Set.uIcc s.a s.b := by
  unfold brentChoice
  dsimp only
  generalize brentCandidate s = s₀
  split_ifs with h
  · rcases le_total s.a s.b with hab | hab
    · rw [Set.uIcc_of_le hab]
      constructor <;> linarith
    · rw [Set.uIcc_of_ge hab]
      constructor <;> linarith
  · simp only [decide_eq_true_eq, not_or, not_not] at h
    obtain ⟨⟨hlo, hhi⟩, -⟩ := h
    rcases le_total s.a s.b with hab | hab
    · rw [Set.uIcc_of_le hab]
      rcases le_total ((3 * s.a + s.b) / 4) s.b with hu | hu
      · rw [min_eq_left hu] at hlo
        rw [max_eq_right hu] at hhi
        constructor <;> linarith
      · rw [min_eq_right hu] at hlo
        rw [max_eq_left hu] at hhi
        constructor <;> linarith
    · rw [Set.uIcc_of_ge hab]
      rcases le_total ((3 * s.a + s.b) / 4) s.b with hu | hu
      · rw [min_eq_left hu] at hlo
        rw [max_eq_right hu] at hhi
        constructor <;> linarith
      · rw [min_eq_right hu] at hlo
        rw [max_eq_left hu] at hhi
        constructor <;> linarith

/-- The bracket after a Brent step lies inside the bracket before it.
Proof: routine. -/
theorem brentStep_subset (f : ℝ → ℝ) (xtol rtol : ℝ) (s : BrentState) :
    Set.uIcc (brentStep f xtol rtol s).a (brentStep f xtol rtol s).b ⊆ Set.uIcc s.a s.b := by
  have hp := brentStep_mem xtol rtol s
  unfold brentStep
  dsimp only
  rw [uIcc_orient]
  split_ifs
  · exact Set.uIcc_subset_uIcc_left hp
  · exact Set.uIcc_subset_uIcc_right hp

/-- A Brent step that does not start at an exact zero preserves the invariant: the new bracket is
nested, still changes sign (or holds an exact zero in `b`), and `b` is again the best point.
Proof: routine. -/
theorem brentStep_inv (f : ℝ → ℝ) (a₀ b₀ xtol rtol : ℝ) (s : BrentState)
    (h : BrentInv f a₀ b₀ s) (hb : s.fb ≠ 0) : BrentInv f a₀ b₀ (brentStep f xtol rtol s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hp := brentStep_mem xtol rtol s
  have hfa : s.fa ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h4
    exact hb (abs_nonpos_iff.mp h4)
  unfold brentStep
  dsimp only
  split_ifs with hs
  · refine brentInv_orient f a₀ b₀ _ h1 rfl hs.le ?_
    exact (Set.uIcc_subset_uIcc_left hp).trans h5
  · refine brentInv_orient f a₀ b₀ _ rfl h2 ?_ ?_
    · have h6 : 0 ≤ s.fa * f (brentChoice xtol rtol s).1 := not_lt.mp hs
      by_contra hc
      have h7 := mul_pos (mul_self_pos.mpr hfa) (not_le.mp hc)
      have h8 : (s.fa * f (brentChoice xtol rtol s).1) * (s.fa * s.fb) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h6 h3
      nlinarith
    · exact (Set.uIcc_subset_uIcc_right hp).trans h5

/-- A continuous function has a root in the bracket of every state satisfying `BrentInv`.
Proof: routine. -/
theorem brentInv_exists_root {f : ℝ → ℝ} {a₀ b₀ : ℝ} {s : BrentState}
    (hc : ContinuousOn f (Set.uIcc a₀ b₀)) (h : BrentInv f a₀ b₀ s) :
    ∃ x ∈ Set.uIcc s.a s.b, f x = 0 := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  rw [h1, h2] at h3
  exact exists_root_of_mul_nonpos_uIcc (hc.mono h5) h3
