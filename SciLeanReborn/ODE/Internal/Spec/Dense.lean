module

public import SciLeanReborn.ODE.Internal.Impl.Dense
public import SciLeanReborn.ODE.Internal.Spec.Vec
public import SciLeanReborn.ODE.Internal.Spec.Adaptive
public import SciLeanReborn.ODE.Internal.Theory.Hermite

/-!
# Spec: dense output at `ℝ`

`Impl.ODE.hermite` is `Theory.ODE.hermite` (`hermite_eq`), for a general state `X` with the Mathlib
structure and a lawful `Axpy ℝ X`. The binary search `Impl.ODE.findStep`
on times that are strictly monotone in a direction `d = ±1` returns a piece `i ≤ n − 2` with
`d tᵢ ≤ d t` (or `i = 0`) and `d t < d tᵢ₊₁` (or `i = n − 2`) (`findStep_spec`, by the window
invariant of the loop, as `Spec.Interp.findIntervalLoop_eq`). So `Result.eval` is the Theory
Hermite interpolant of the piece that contains `t` (`eval_eq_hermite`; at a shared node the
neighbouring piece gives the same value, by `hermite_left` and `hermite_right`), and it is the
stored state at every node (`eval_node`, including the one-point result). `solve_eval_node` is the
base statement, from `solve_ts_strictMono` and `solve_sizes`.

* `hermite_eq`: `Impl.ODE.hermite` is `Theory.ODE.hermite` at `ℝ`.
* `findStepLoop_spec`, `findStep_spec`: the invariant of the search and its contract.
* `eval_eq_hermite`, `eval_node`: `Result.eval` on a result with strictly monotone times.
* `solve_eval_node`: `solve`'s dense output interpolates the accepted states.
* `solve_eval_error_le_seminorm`, `solve_eval_error_le`: the error of the dense output on a step,
  in a continuous seminorm and in `rnorm`, from `solve_dxs` and `Theory.ODE.norm_hermite_error_le`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean
open SciLeanReborn.ODE (Result)
open SciLeanReborn.Spec.LinearAlgebra (rle_real)
open SciLeanReborn.Impl.LinearAlgebra (rle)

section Hermite

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- At `ℝ`, `Impl.ODE.hermite` is `Theory.ODE.hermite`. Proof: routine (`axpy_eq` four times, and
the factored basis of the Impl is the basis of the Theory by `ring`). -/
theorem hermite_eq (ta tb : ℝ) (xa xb dxa dxb : X) (t : ℝ) :
    Impl.ODE.hermite ta tb xa xb dxa dxb t = Theory.ODE.hermite ta tb xa xb dxa dxb t := by
  have e00 : (1 + 2 * ((t - ta) / (tb - ta))) * ((1 - (t - ta) / (tb - ta)) *
      (1 - (t - ta) / (tb - ta))) = Theory.ODE.hermite00 ((t - ta) / (tb - ta)) := by
    simp only [Theory.ODE.hermite00]; ring
  have e01 : ((t - ta) / (tb - ta) * ((t - ta) / (tb - ta))) * (3 - 2 * ((t - ta) / (tb - ta))) =
      Theory.ODE.hermite01 ((t - ta) / (tb - ta)) := by
    simp only [Theory.ODE.hermite01]; ring
  have e10 : (t - ta) / (tb - ta) * ((1 - (t - ta) / (tb - ta)) * (1 - (t - ta) / (tb - ta))) =
      Theory.ODE.hermite10 ((t - ta) / (tb - ta)) := by
    simp only [Theory.ODE.hermite10]; ring
  have e11 : ((t - ta) / (tb - ta) * ((t - ta) / (tb - ta))) * ((t - ta) / (tb - ta) - 1) =
      Theory.ODE.hermite11 ((t - ta) / (tb - ta)) := by
    simp only [Theory.ODE.hermite11]; ring
  simp only [Impl.ODE.hermite, Theory.ODE.hermite, axpy_eq_add_smul, e00, e01, e10, e11]

end Hermite

section Search

/-- In range, `getD` (whatever the default) is `[]!`. Proof: routine. -/
theorem getD_eq_getElem! {α : Type} [Inhabited α] (a : Array α) (v : α) {i : ℕ}
    (h : i < a.size) : a.getD i v = a[i]! := by
  simp [Array.getD, h, getElem!_pos]

variable {ts : Array ℝ} {d : ℝ}

/-- The times are strictly monotone in the direction `d`: later times are further along `d`.
Proof: routine (induction on the distance). -/
theorem dir_lt (hts : ∀ i, i + 1 < ts.size → 0 < d * (ts[i + 1]! - ts[i]!)) :
    ∀ k i, i + k + 1 < ts.size → d * ts[i]! < d * ts[i + k + 1]! := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have := hts i (by omega)
    simp only [Nat.add_zero]
    nlinarith
  | succ k ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := hts (i + k + 1) (by omega)
    have : i + (k + 1) + 1 = i + k + 1 + 1 := by omega
    rw [this]
    nlinarith

/-- `dir_lt` for indices `i < j`. Proof: routine. -/
theorem dir_lt' (hts : ∀ i, i + 1 < ts.size → 0 < d * (ts[i + 1]! - ts[i]!)) {i j : ℕ}
    (hij : i < j) (hj : j < ts.size) : d * ts[i]! < d * ts[j]! := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  exact dir_lt hts k i hj

/-- `dir_lt` for indices `i ≤ j`. Proof: routine. -/
theorem dir_le (hts : ∀ i, i + 1 < ts.size → 0 < d * (ts[i + 1]! - ts[i]!)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < ts.size) : d * ts[i]! ≤ d * ts[j]! := by
  rcases hij.lt_or_eq with h | rfl
  · exact (dir_lt' hts h hj).le
  · exact le_rfl

/-- The invariant of the search loop: from a window `lo < hi ≤ n − 1` around `t` (`lo = 0` or
`d tₗₒ ≤ d t`; `hi = n − 1` or `d t < d tₕᵢ`) that fits in the fuel, it returns a piece `i ≤ n − 2`
with `d tᵢ ≤ d t` (or `i = 0`) and `d t < d tᵢ₊₁` (or `i = n − 2`). Proof: routine (induction on
the fuel; the midpoint has `lo < mid < hi`, and the comparison moves `lo` or `hi` to it; the
window halves, and at width one it is the piece). -/
theorem findStepLoop_spec (t : ℝ) :
    ∀ (fuel lo hi : ℕ), hi - lo ≤ fuel + 1 → lo < hi → hi ≤ ts.size - 1 →
      (lo = 0 ∨ d * ts[lo]! ≤ d * t) → (hi = ts.size - 1 ∨ d * t < d * ts[hi]!) →
      Impl.ODE.findStepLoop ts d t fuel lo hi ≤ ts.size - 2 ∧
      (Impl.ODE.findStepLoop ts d t fuel lo hi = 0 ∨
        d * ts[Impl.ODE.findStepLoop ts d t fuel lo hi]! ≤ d * t) ∧
      (Impl.ODE.findStepLoop ts d t fuel lo hi = ts.size - 2 ∨
        d * t < d * ts[Impl.ODE.findStepLoop ts d t fuel lo hi + 1]!) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hw hlt hn hlo hhi
    simp only [Impl.ODE.findStepLoop]
    refine ⟨by omega, hlo, ?_⟩
    have : hi = lo + 1 := by omega
    subst this
    rcases hhi with h | h
    · left; omega
    · right; exact h
  | succ fuel ih =>
    intro lo hi hw hlt hn hlo hhi
    unfold Impl.ODE.findStepLoop
    by_cases h : hi ≤ lo + 1
    · simp only [h, ↓reduceIte]
      refine ⟨by omega, hlo, ?_⟩
      have : hi = lo + 1 := by omega
      subst this
      rcases hhi with h | h
      · left; omega
      · right; exact h
    · simp only [h, ↓reduceIte]
      have hmid : (lo + hi) / 2 < ts.size := by omega
      rw [getD_eq_getElem! ts 0 hmid]
      simp only [rle_real, decide_eq_true_eq]
      by_cases hc : d * ts[(lo + hi) / 2]! ≤ d * t
      · simp only [hc, ↓reduceIte]
        exact ih _ _ (by omega) (by omega) hn (Or.inr hc) hhi
      · simp only [hc, ↓reduceIte]
        exact ih _ _ (by omega) (by omega) (by omega) hlo (Or.inr (lt_of_not_ge hc))

/-- The search returns the piece of `t`: for times that are strictly monotone in the direction
`d = ±1` and `2 ≤ n`, the result `i` has `i ≤ n − 2`, `d tᵢ ≤ d t` (or `i = 0`) and
`d t < d tᵢ₊₁` (or `i = n − 2`). Proof: routine (the direction `Impl.ODE.findStep` decides from the
first and the last time is `d`; `findStepLoop_spec` with the window `[0, n − 1]` and the fuel `n`). -/
theorem findStep_spec (hn : 2 ≤ ts.size) (hd : d = 1 ∨ d = -1)
    (hts : ∀ i, i + 1 < ts.size → 0 < d * (ts[i + 1]! - ts[i]!)) (t : ℝ) :
    Impl.ODE.findStep ts t ≤ ts.size - 2 ∧
    (Impl.ODE.findStep ts t = 0 ∨ d * ts[Impl.ODE.findStep ts t]! ≤ d * t) ∧
    (Impl.ODE.findStep ts t = ts.size - 2 ∨ d * t < d * ts[Impl.ODE.findStep ts t + 1]!) := by
  have h0 : 0 < ts.size := by omega
  have h1 : ts.size - 1 < ts.size := by omega
  have hlt := dir_lt' hts (show 0 < ts.size - 1 by omega) h1
  have hdir : (if rle (ts.getD 0 0) (ts.getD (ts.size - 1) 0) then (1 : ℝ) else -1) = d := by
    rw [getD_eq_getElem! ts 0 h0, getD_eq_getElem! ts 0 h1]
    simp only [rle_real, decide_eq_true_eq]
    rcases hd with rfl | rfl
    · have : ts[0]! ≤ ts[ts.size - 1]! := by linarith
      simp [this]
    · have : ¬ ts[0]! ≤ ts[ts.size - 1]! := by intro h; linarith
      simp [this]
  unfold Impl.ODE.findStep
  simp only [show ¬ ts.size < 2 by omega, ↓reduceIte]
  rw [hdir]
  exact findStepLoop_spec t ts.size 0 (ts.size - 1) (by omega) (by omega) le_rfl (Or.inl rfl)
    (Or.inl rfl)

end Search

section Eval

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- On a result with `2 ≤ n` points, `Result.eval` is the Theory Hermite interpolant of the piece
`j = findStep ts t`. Proof: routine (unfold, `getD` in range, `hermite_eq`). -/
theorem eval_eq_findStep [Inhabited X] (r : Result ℝ X) (hxs : r.xs.size = r.ts.size)
    (hdxs : r.dxs.size = r.ts.size) (hn : 2 ≤ r.ts.size) (t : ℝ)
    (hj : Impl.ODE.findStep r.ts t ≤ r.ts.size - 2) :
    Impl.ODE.Result.eval r t =
      Theory.ODE.hermite r.ts[Impl.ODE.findStep r.ts t]! r.ts[Impl.ODE.findStep r.ts t + 1]!
        r.xs[Impl.ODE.findStep r.ts t]! r.xs[Impl.ODE.findStep r.ts t + 1]!
        r.dxs[Impl.ODE.findStep r.ts t]! r.dxs[Impl.ODE.findStep r.ts t + 1]! t := by
  unfold Impl.ODE.Result.eval
  simp only [show r.ts.size ≠ 0 by omega, show r.ts.size ≠ 1 by omega, ↓reduceIte]
  rw [getD_eq_getElem! r.ts _ (by omega), getD_eq_getElem! r.ts _ (by omega),
    getD_eq_getElem! r.xs _ (by omega), getD_eq_getElem! r.xs _ (by omega),
    getD_eq_getElem! r.dxs _ (by omega), getD_eq_getElem! r.dxs _ (by omega), hermite_eq]

/-- Dense output is the Theory Hermite interpolant of the accepted piece that contains `t`: for a
result with arrays of the same size and times strictly monotone in a direction `d = ±1`, and
`t` between `tᵢ` and `tᵢ₊₁`, `Result.eval r t = Theory.ODE.hermite tᵢ tᵢ₊₁ xᵢ xᵢ₊₁ dxsᵢ dxsᵢ₊₁ t`.
At a shared node the neighbouring piece gives the same value (`hermite_left`, `hermite_right`).
Proof: routine (`findStep_spec` and the monotonicity of the times give `findStep = i`, or `i + 1`
with `t = tᵢ₊₁`; then the value is that of the neighbouring piece at its left end, which is
`xᵢ₊₁`, as is the value of piece `i` at its right end). -/
theorem eval_eq_hermite [Inhabited X] (r : Result ℝ X) (d : ℝ) (hd : d = 1 ∨ d = -1)
    (hxs : r.xs.size = r.ts.size) (hdxs : r.dxs.size = r.ts.size)
    (hts : ∀ i, i + 1 < r.ts.size → 0 < d * (r.ts[i + 1]! - r.ts[i]!))
    {i : ℕ} (hi : i + 1 < r.ts.size) {t : ℝ} (ht : t ∈ Set.uIcc r.ts[i]! r.ts[i + 1]!) :
    Impl.ODE.Result.eval r t =
      Theory.ODE.hermite r.ts[i]! r.ts[i + 1]! r.xs[i]! r.xs[i + 1]! r.dxs[i]! r.dxs[i + 1]! t := by
  have hn : 2 ≤ r.ts.size := by omega
  have hstep := hts i hi
  have hne : r.ts[i]! ≠ r.ts[i + 1]! := by
    intro h; rw [h] at hstep; simp at hstep
  -- `t` lies between the times, along `d`
  have hb : d * r.ts[i]! ≤ d * t ∧ d * t ≤ d * r.ts[i + 1]! := by
    rw [Set.mem_uIcc] at ht
    rcases hd with rfl | rfl <;> rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨hj, hj0, hj1⟩ := findStep_spec hn hd hts t
  set j := Impl.ODE.findStep r.ts t with hjdef
  have hdne : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hcases : j = i ∨ (j = i + 1 ∧ t = r.ts[i + 1]!) := by
    by_cases hji : j = i
    · exact Or.inl hji
    · refine Or.inr ?_
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exfalso
        have hne2 : j ≠ r.ts.size - 2 := by omega
        have := hj1.resolve_left hne2
        have := dir_le hts (show j + 1 ≤ i by omega) (by omega)
        linarith [hb.1]
      · have hj0' : j ≠ 0 := by omega
        have hge := hj0.resolve_left hj0'
        by_cases hj1' : j = i + 1
        · refine ⟨hj1', ?_⟩
          rw [hj1'] at hge
          have : d * t = d * r.ts[i + 1]! := le_antisymm hb.2 hge
          exact mul_left_cancel₀ hdne this
        · exfalso
          have := dir_lt' hts (show i + 1 < j by omega) (by omega)
          linarith [hb.2]
  rw [eval_eq_findStep r hxs hdxs hn t hj, ← hjdef]
  rcases hcases with h | ⟨h, ht'⟩
  · rw [h]
  · have hne2 : r.ts[i + 1]! ≠ r.ts[i + 1 + 1]! := by
      have := dir_lt' hts (show i + 1 < i + 1 + 1 by omega) (by omega)
      intro h'; rw [h'] at this; exact lt_irrefl _ this
    rw [h, ht', Theory.ODE.hermite_left hne2, Theory.ODE.hermite_right hne]

/-- Dense output interpolates the stored states: under the hypotheses of `eval_eq_hermite`,
`Result.eval r tᵢ = xᵢ` for every `i < n`, also for a one-point result. Proof: routine (a point has
a piece on its left or on its right; `eval_eq_hermite`, `hermite_left`, `hermite_right`; one point:
`Result.eval` reads `xs[0]`). -/
theorem eval_node [Inhabited X] (r : Result ℝ X) (d : ℝ) (hd : d = 1 ∨ d = -1)
    (hxs : r.xs.size = r.ts.size) (hdxs : r.dxs.size = r.ts.size)
    (hts : ∀ i, i + 1 < r.ts.size → 0 < d * (r.ts[i + 1]! - r.ts[i]!))
    {i : ℕ} (hi : i < r.ts.size) : Impl.ODE.Result.eval r r.ts[i]! = r.xs[i]! := by
  by_cases h1 : r.ts.size = 1
  · have hi0 : i = 0 := by omega
    subst hi0
    unfold Impl.ODE.Result.eval
    simp only [h1, one_ne_zero, ↓reduceIte]
    exact getD_eq_getElem! r.xs _ (by omega)
  · by_cases hlast : i + 1 < r.ts.size
    · rw [eval_eq_hermite r d hd hxs hdxs hts hlast Set.left_mem_uIcc]
      exact Theory.ODE.hermite_left (by
        have := hts i hlast
        intro h; rw [h] at this; simp at this) _ _ _ _
    · have hi1 : 1 ≤ i := by omega
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [eval_eq_hermite r d hd hxs hdxs hts (i := k) (by omega) Set.right_mem_uIcc]
      exact Theory.ODE.hermite_right (by
        have := hts k (by omega)
        intro h; rw [h] at this; simp at this) _ _ _ _

end Eval

section Solve

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inhabited X]

/-- Dense output of `solve` interpolates the accepted states: the implementation of the base
theorem `ODE.solve_eval_node`, at a general state. Proof: routine (`solve_sizes` and `solve_ts_strictMono` give the
hypotheses of `eval_node` with the direction `d = 1` for `t0 ≤ t1` and `-1` otherwise; for
`t0 = t1` there is one point and the monotonicity is vacuous). -/
theorem solve_eval_node (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : SciLeanReborn.ODE.Method ℝ) (cfg : SciLeanReborn.ODE.Config ℝ)
    (errNorm : SciLeanReborn.ODE.ErrorNorm ℝ X) (i : ℕ)
    (hi : i < (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts.size) :
    Impl.ODE.Result.eval (Impl.ODE.solve f t0 t1 x0 method cfg errNorm)
        (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i]! =
      (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[i]! := by
  obtain ⟨hs, hxs, hdxs⟩ := solve_sizes f t0 t1 x0 method cfg errNorm _ rfl
  obtain ⟨-, -, hmono, hone⟩ := solve_ts_strictMono f t0 t1 x0 method cfg errNorm _ rfl
  rcases lt_trichotomy t0 t1 with h | h | h
  · refine eval_node _ 1 (Or.inl rfl) hxs hdxs (fun j hj => ?_) hi
    have := hmono j hj
    nlinarith
  · have h1 := hone h
    refine eval_node _ 1 (Or.inl rfl) hxs hdxs (fun j hj => ?_) hi
    omega
  · refine eval_node _ (-1) (Or.inr rfl) hxs hdxs (fun j hj => ?_) hi
    have := hmono j hj
    nlinarith

end Solve

section Error

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [Inhabited X]

/-- Error of the dense output of `solve` on a step, in a continuous seminorm `p`, for an arbitrary
error norm `errNorm`; the Lipschitz bound of `f` and the bound `M4` of the fourth derivative are in
`p` too. Proof: routine (`solve_ts_strictMono` gives `t0 < t1` and the points of the step in
`[t0, t1]`; `eval_eq_hermite` turns the dense output into `Theory.ODE.hermite`; `solve_dxs` and
`hL` bound the derivative data by `L` times the node errors; `HasDerivWithinAt.mono` restricts `hy`
to the step; then `Theory.ODE.norm_hermite_error_le`). -/
theorem solve_eval_error_le_seminorm (p : Seminorm ℝ X) (hp : Continuous p) (f : ℝ → X → X)
    (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : SciLeanReborn.ODE.Method ℝ) (cfg : SciLeanReborn.ODE.Config ℝ)
    (errNorm : SciLeanReborn.ODE.ErrorNorm ℝ X) (x0 : X)
    (r : Result ℝ X) (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
    (hL : ∀ t u v, p (f t u - f t v) ≤ L * p (u - v))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      p (iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s) ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    p (Impl.ODE.Result.eval r t - y t) ≤
      max (p (r.xs[i]! - y r.ts[i]!)) (p (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (p (r.xs[i]! - y r.ts[i]!) + p (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 := by
  obtain ⟨hs, hxs, hdxs⟩ := solve_sizes f t0 t1 x0 method cfg errNorm r hr
  obtain ⟨-, hmem, hmono, hone⟩ := solve_ts_strictMono f t0 t1 x0 method cfg errNorm r hr
  have hdx := solve_dxs f t0 t1 x0 method cfg errNorm
  rw [← hr] at hdx
  have hlt : t0 < t1 := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · have := hone h; omega
  have hstep : r.ts[i]! < r.ts[i + 1]! := by
    have := hmono i hi
    have h1 : 0 < t1 - t0 := by linarith
    by_contra hc
    nlinarith
  have ha : r.ts[i]! ∈ Set.Icc t0 t1 := by
    simpa [Set.uIcc_of_le ht] using hmem i (by omega)
  have hb : r.ts[i + 1]! ∈ Set.Icc t0 t1 := by
    simpa [Set.uIcc_of_le ht] using hmem (i + 1) hi
  have hsub : Set.Icc r.ts[i]! r.ts[i + 1]! ⊆ Set.Icc t0 t1 :=
    Set.Icc_subset_Icc ha.1 hb.2
  have hLip : ∀ j, j < r.ts.size →
      p (r.dxs[j]! - f r.ts[j]! (y r.ts[j]!)) ≤ L * p (r.xs[j]! - y r.ts[j]!) := by
    intro j hj
    rw [hdx j hj]
    exact hL _ _ _
  have hdir : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hts1 : ∀ k, k + 1 < r.ts.size → 0 < 1 * (r.ts[k + 1]! - r.ts[k]!) := by
    intro k hk
    have := hmono k hk
    have h1 : 0 < t1 - t0 := by linarith
    by_contra hc
    nlinarith
  rw [eval_eq_hermite r 1 hdir hxs hdxs hts1 hi (by rwa [Set.uIcc_of_le hstep.le])]
  exact Theory.ODE.norm_hermite_error_le p hp hstep hy4 ((hy _ ha).mono hsub)
    ((hy _ hb).mono hsub) hM _ _ _ _ (hLip i (by omega)) (hLip (i + 1) hi) htm

/-- Error of the dense output of `solve` on a step in `RNorm.rnorm`: the implementation of the base
theorem `ODE.solve_eval_error_le`, whose docstring is the contract. Proof: routine
(`solve_eval_error_le_seminorm` for the seminorm built from `rnorm` by `hadd`, `hsmul`, continuous
by `hcont`). -/
theorem solve_eval_error_le [RNorm X ℝ]
    (hadd : ∀ u v : X, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v)
    (hsmul : ∀ (c : ℝ) (v : X), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v)
    (hcont : Continuous (RNorm.rnorm : X → ℝ)) (f : ℝ → X → X)
    (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : SciLeanReborn.ODE.Method ℝ) (cfg : SciLeanReborn.ODE.Config ℝ)
    (errNorm : SciLeanReborn.ODE.ErrorNorm ℝ X) (x0 : X)
    (r : Result ℝ X) (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
    (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      RNorm.rnorm (iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s) ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    RNorm.rnorm (Impl.ODE.Result.eval r t - y t) ≤
      max (RNorm.rnorm (r.xs[i]! - y r.ts[i]!)) (RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (RNorm.rnorm (r.xs[i]! - y r.ts[i]!) + RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 :=
  solve_eval_error_le_seminorm
    (Seminorm.of (RNorm.rnorm : X → ℝ) hadd fun c v => by rw [hsmul, Real.norm_eq_abs]) hcont
    f y t0 t1 ht hy method cfg errNorm x0 r hr L hL i hi hy4 M4 hM t htm

end Error

end SciLeanReborn.Spec.ODE
