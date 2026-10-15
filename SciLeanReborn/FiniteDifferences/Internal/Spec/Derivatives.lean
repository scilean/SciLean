module

public import SciLeanReborn.FiniteDifferences.Internal.Impl.Derivatives
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Derivatives
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: `derivative` at `ℝ` computes the Richardson table

What `Impl.FinDiff.Derivatives.derivative` computes at `ℝ` with an explicit step
(`cfg.step = some h`): its value is the diagonal entry `richardson D h factor e r r` of the Theory
table (`Theory.FinDiff.richardson`) of the quotients `D = Stencil.applyAt s f x` with the exponents
`e = richardsonExponent s.order s.isSymmetric`, at the level `r = levels ≤ cfg.levels` it used.

* `machinePrec_real`, `isFinite_real`, `abs_real`: at `ℝ` the step test is `|h| ≤ 0` and every
  quotient is finite.
* `step_succ`: (a) the step of level `j + 1` is `h / factor ^ (j + 1)`, for every factor.
* `reuse_some`, `CacheOk`, `quotient_spec`: (b) every value in the cache is `f` at its point
  `x + oₗ (h / factor ^ j)` (a reused value matches: `oₗ = oₗ' factor ^ d`, and `factor ≠ 0` from
  the guard `1 < factor`), so the quotient of level `j` is `applyAt s f x (h / factor ^ j)`.
* `richardsonRow_spec`: the row update in place is the recurrence `richardson_succ_succ`.
* `LoopOk`, `levelsLoop_spec`, `derivative_loopOk`: (c) by induction on the levels left, the run
  returns the diagonal entry of its level; for `h ≠ 0` and `factor ≠ 0` there is no
  `stepTooSmall`, so all levels are used unless the run converged.
* `derivative_value`, `derivative_levels_le`, `derivative_status_ne`, `derivative_levels_eq`,
  `derivative_levels_pos`, `derivative_levels_zero`, `derivative_levels_one`: the statements of (c).
* `central2_isSymmetric`, `forward1_isSymmetric`, `derivative_central2_richardson`,
  `derivative_forward1_richardson`: one level of the two named stencils (the statements of
  `DerivativesSpec.lean`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff.Derivatives

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff.Derivatives
open SciLeanReborn.FinDiff.Derivatives (Config Result Status)

/-- At `ℝ` the machine precision is `0`, so the step test `|h| ≤ machinePrec · max 1 |x|` is
`h = 0`.
Proof: routine. -/
theorem machinePrec_real : RCOps.machinePrec (R := ℝ) (K := ℝ) = 0 := rfl

/-- At `ℝ` every number is finite.
Proof: routine. -/
theorem isFinite_real (a : ℝ) : ROps.isFinite a = true := rfl

/-- At `ℝ`, `ROps.abs` is the absolute value.
Proof: routine. -/
theorem abs_real (a : ℝ) : ROps.abs a = |a| := rfl

open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_inv)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (forAllIn'_rco_result₃ get_set_self get_set_of_ne)

/-- Distinct points have distinct cache indices.
Proof: routine (`Nat.mul_add_div`). -/
theorem cacheIdx_inj {k L j l j' l' : ℕ} (hj : j < L + 2) (hl : l < k) (hj' : j' < L + 2)
    (hl' : l' < k) (h : cacheIdx k L j l hj hl = cacheIdx k L j' l' hj' hl') :
    j = j' ∧ l = l' := by
  have h' : j * k + l = j' * k + l' := congrArg Fin.val h
  have e1 : (j * k + l) / k = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl]; simp
  have e2 : (j' * k + l') / k = j' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl']; simp
  have hjj : j = j' := by rw [← e1, ← e2, h']
  subst hjj
  exact ⟨rfl, by omega⟩

/-- The property of a reuse candidate: the stored value of `(j - d, l)` with `oₗ ≠ 0` and
`o = oₗ F ^ d`, `1 ≤ d ≤ j`. -/
def ReuseOk {k L : ℕ} (s : Stencil ℝ k) (F : ℝ) (cache : ℝ^[(L + 2) * k]) (j : ℕ)
    (hj : j < L + 2) (o : ℤ) (found : Option ℝ) : Prop :=
  ∀ w, found = some w → ∃ d l, ∃ (hd : 1 ≤ d ∧ d ≤ j) (hl : l < k), s.offsets[l] ≠ 0 ∧
    (o : ℝ) = (s.offsets[l] : ℝ) * F ^ d ∧
    w = cache.get (cacheIdx k L (j - d) l (by omega) hl)

/-- A value found by `reuse` is the stored value of a point `(j - d, l)` with `oₗ ≠ 0` and
`o = oₗ F ^ d`, `1 ≤ d ≤ j`.
Proof: routine (`forAllIn'_inv` on both loops; `rle_real`). -/
theorem reuse_some {k L : ℕ} (s : Stencil ℝ k) (F : ℝ) (cache : ℝ^[(L + 2) * k]) (j : ℕ)
    (hj : j < L + 2) (o : ℤ) : ReuseOk s F cache j hj o (reuse s F cache j hj o) := by
  unfold reuse
  simp only [Id.run]
  refine forAllIn'_inv _ _ _ _ (by intro w hw; cases hw) ?_
  intro d hd found hf
  refine forAllIn'_inv _ _ _ _ hf ?_
  intro l hl found' hf'
  have hd' : 1 ≤ d ∧ d < j + 1 := Std.Rco.mem_iff.mp hd
  have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
  split_ifs with _ hc
  · intro w hw
    simp only [pure, Option.some.injEq] at hw
    simp only [SciLeanReborn.Spec.LinearAlgebra.rle_real, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    exact ⟨d, l, ⟨by omega, by omega⟩, hl', hc.1.1, le_antisymm hc.1.2 hc.2, hw.symm⟩
  · exact hf'
  · exact hf'

/-- The cache holds `f` at the points of the levels `j' < j`: entry `(j', l)` with `oₗ ≠ 0` is
`f (x + oₗ (h₀ / F ^ j'))`. -/
def CacheOk {k L : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k) (F h0 : ℝ) (j : ℕ)
    (cache : ℝ^[(L + 2) * k]) : Prop :=
  ∀ j' l (hj' : j' < L + 2) (hl : l < k), j' < j → s.offsets[l] ≠ 0 →
    cache.get (cacheIdx k L j' l hj' hl) = f (x + (s.offsets[l] : ℝ) * (h0 / F ^ j'))

/-- The summand of `applyAt` at the offset `l` (`0` past `k`). -/
noncomputable def term {k : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k) (h : ℝ) (l : ℕ) : ℝ :=
  if hl : l < k then s.weights.get ⟨l, hl⟩ * f (x + (s.offsets[l]'hl : ℝ) * h) else 0

/-- (b) The quotient of level `j` with the step `h₀ / F ^ j`: if the cache holds `f` at the points
of the levels `< j` and `fx = f x` when an offset is zero, the quotient is
`applyAt s f x (h₀ / F ^ j)`, and afterwards the cache holds `f` at the points of the levels
`≤ j`. A reused value is `f (x + oₗ' h₀ / F ^ (j - d)) = f (x + oₗ h₀ / F ^ j)`, as
`oₗ = oₗ' F ^ d` and `F ≠ 0` (`useReuse` is `1 < F`).
Proof: routine (`forAllIn'_rco_result₃`: the sum over the first `m` offsets, and the cache entries
`(j, l)`, `l < m`; `reuse_some`, `get_set_self`, `get_set_of_ne`, `cacheIdx_inj`;
`Stencil.applyAt_eq`). -/
theorem quotient_spec {k L : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k) (F fx h0 : ℝ)
    (useReuse : Bool) (j : ℕ) (hj : j < L + 2) (cache : ℝ^[(L + 2) * k]) (evals : ℕ)
    (hfx : ∀ l (hl : l < k), s.offsets[l] = 0 → fx = f x) (hF : useReuse = true → F ≠ 0)
    (hc : CacheOk f x s F h0 j cache) :
    (quotient f x s F fx (h0 / F ^ j) useReuse j hj cache evals).1 =
        Impl.FinDiff.Stencil.applyAt s f x (h0 / F ^ j) ∧
      CacheOk f x s F h0 (j + 1)
        (quotient f x s F fx (h0 / F ^ j) useReuse j hj cache evals).2.1 := by
  unfold quotient
  simp only [Id.run, bind, pure]
  refine forAllIn'_rco_result₃ (Q := fun st : MProd ℝ (MProd (ℝ^[(L + 2) * k]) ℕ) =>
      st.fst / (h0 / F ^ j) ^ s.derivative = Impl.FinDiff.Stencil.applyAt s f x (h0 / F ^ j) ∧
        CacheOk f x s F h0 (j + 1) st.snd.fst) 0 k (Nat.zero_le _) _ _
    (fun m st => st.fst = ∑ l ∈ Finset.range m, term f x s (h0 / F ^ j) l ∧
      ∀ j' l (hj' : j' < L + 2) (hl : l < k), (j' < j ∨ (j' = j ∧ l < m)) → s.offsets[l] ≠ 0 →
        st.snd.fst.get (cacheIdx k L j' l hj' hl) = f (x + (s.offsets[l] : ℝ) * (h0 / F ^ j')))
    ⟨by simp, fun j' l hj' hl h1 h2 => hc j' l hj' hl (by omega) h2⟩ ?_ ?_
  · intro m hm st ⟨hacc, hst⟩
    have hm' : m < k := (Std.Rco.mem_iff.mp hm).2
    have hsum : ∑ l ∈ Finset.range (m + 1), term f x s (h0 / F ^ j) l =
        st.fst + s.weights.get ⟨m, hm'⟩ * f (x + (s.offsets[m] : ℝ) * (h0 / F ^ j)) := by
      simp only [Finset.sum_range_succ, hacc, term, hm', ↓reduceDIte]
    have hset : ∀ (c : ℝ^[(L + 2) * k]), (∀ j' l (hj' : j' < L + 2) (hl : l < k),
        (j' < j ∨ (j' = j ∧ l < m)) → s.offsets[l] ≠ 0 →
          c.get (cacheIdx k L j' l hj' hl) = f (x + (s.offsets[l] : ℝ) * (h0 / F ^ j'))) →
        ∀ j' l (hj' : j' < L + 2) (hl : l < k), (j' < j ∨ (j' = j ∧ l < m + 1)) →
          s.offsets[l] ≠ 0 →
          (c.set (cacheIdx k L j m hj hm') (f (x + (s.offsets[m] : ℝ) * (h0 / F ^ j)))).get
            (cacheIdx k L j' l hj' hl) = f (x + (s.offsets[l] : ℝ) * (h0 / F ^ j')) := by
      intro c hc' j' l hj' hl h1 h2
      by_cases he : j' = j ∧ l = m
      · obtain ⟨rfl, rfl⟩ := he
        exact get_set_self _ _ _
      · rw [get_set_of_ne _ _ (fun e => he (by
          have := cacheIdx_inj hj hm' hj' hl e
          exact ⟨this.1.symm, this.2.symm⟩))]
        exact hc' j' l hj' hl (by omega) h2
    by_cases ho : s.offsets[m] = 0
    · have hne : (s.offsets[m] != 0) = false := by simp [ho]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [hsum, ho, hfx m hm' ho]; simp, ?_⟩
      intro j' l hj' hl h1 h2
      refine hst j' l hj' hl ?_ h2
      rcases h1 with h1 | ⟨h1, h3⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h3 | h3
        · exact h3
        · subst h3; exact absurd ho h2
    · have hne : (s.offsets[m] != 0) = true := by simpa using ho
      simp only [hne, ↓reduceIte]
      have hreuse : ∀ w, (if useReuse = true then reuse s F st.snd.fst j hj s.offsets[m]
          else none) = some w → w = f (x + (s.offsets[m] : ℝ) * (h0 / F ^ j)) := by
        intro w hw
        cases useReuse with
        | false => simp at hw
        | true =>
          simp only [↓reduceIte] at hw
          obtain ⟨d, l, ⟨hd1, hd2⟩, hl, hol, heq, rfl⟩ :=
            reuse_some s F st.snd.fst j hj _ w hw
          rw [hst (j - d) l (by omega) hl (Or.inl (by omega)) hol, heq]
          have hF0 := hF rfl
          have hpow : F ^ j = F ^ (j - d) * F ^ d := by rw [← pow_add, Nat.sub_add_cancel hd2]
          congr 2
          rw [hpow]
          field_simp
      generalize (if useReuse = true then reuse s F st.snd.fst j hj s.offsets[m] else none) = r
        at hreuse ⊢
      rcases r with _ | w
      · exact ⟨hsum.symm, hset _ hst⟩
      · obtain rfl := hreuse w rfl
        exact ⟨hsum.symm, hset _ hst⟩
  · rintro st ⟨hacc, hst⟩
    refine ⟨?_, fun j' l hj' hl h1 h2 => hst j' l hj' hl (by omega) h2⟩
    rw [hacc, Spec.FinDiff.Stencil.applyAt_eq, Finset.sum_range]
    simp only [term, Fin.is_lt, dite_true]
    rfl


open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result forAllIn'_rco_mprod)
open SciLeanReborn.Theory.FinDiff (richardson richardsonExponent richardson_succ_succ
  richardson_zero_right)

/-- The exponents of the Impl are those of the Theory table.
Proof: routine. -/
theorem exponent_eq {k : ℕ} (s : Stencil ℝ k) (l : ℕ) :
    exponent s l = richardsonExponent s.order s.isSymmetric l := rfl

/-- The row update: from the row `j` of the table (entries `≤ j`) and the quotient
`D = T (j + 1) 0`, `richardsonRow` writes the row `j + 1` (entries `≤ j + 1`).
Proof: routine (`forAllIn'_rco_mprod`, `forAllIn'_rco_result`: after the pass `m`, the entries `< m`
are of the new row, those in `[m, j]` of the old one, and `prevOld` is the old entry `m - 1`;
`richardson_succ_succ`). -/
theorem richardsonRow_spec {k L : ℕ} (s : Stencil ℝ k) (Dq : ℝ → ℝ) (h0 F : ℝ) (j : ℕ)
    (hj : j + 1 < L + 1) (D : ℝ) (row : ℝ^[L + 1])
    (hrow : ∀ l (hl : l < L + 1), l ≤ j →
      row.get ⟨l, hl⟩ = richardson Dq h0 F (richardsonExponent s.order s.isSymmetric) j l)
    (hD : D = richardson Dq h0 F (richardsonExponent s.order s.isSymmetric) (j + 1) 0)
    (l : ℕ) (hl : l < L + 1) (hlj : l ≤ j + 1) :
    (richardsonRow s F (j + 1) hj D row).get ⟨l, hl⟩ =
      richardson Dq h0 F (richardsonExponent s.order s.isSymmetric) (j + 1) l := by
  unfold richardsonRow
  simp only [Id.run, bind, pure]
  rw [forAllIn'_rco_mprod]
  set e := richardsonExponent s.order s.isSymmetric
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[L + 1]) ℝ =>
      st.fst.get ⟨l, hl⟩ = richardson Dq h0 F e (j + 1) l) 1 (j + 1 + 1) (by omega) _ _
    (fun m st =>
      (∀ l (hl : l < L + 1), l < m → st.fst.get ⟨l, hl⟩ = richardson Dq h0 F e (j + 1) l) ∧
      (∀ l (hl : l < L + 1), m ≤ l → l ≤ j → st.fst.get ⟨l, hl⟩ = richardson Dq h0 F e j l) ∧
      (m ≤ j + 1 → st.snd = richardson Dq h0 F e j (m - 1))) ?_ ?_
    (fun st hst => hst.1 l hl (by omega))
  · refine ⟨fun l' hl' h1 => ?_, fun l' hl' h1 h2 => ?_, fun _ => hrow 0 _ (Nat.zero_le _)⟩
    · obtain rfl : l' = 0 := by omega
      rw [get_set_self, hD]
    · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
      exact hrow l' hl' h2
  · rintro m hm st ⟨h1, h2, h3⟩
    have hm' : 1 ≤ m ∧ m < j + 1 + 1 := Std.Rco.mem_iff.mp hm
    refine ⟨fun l' hl' hlm => ?_, fun l' hl' hlm hlj' => ?_, fun hmj => ?_⟩
    · by_cases he : l' = m
      · subst he
        rw [get_set_self]
        obtain ⟨i, rfl⟩ : ∃ i, l' = i + 1 := ⟨l' - 1, by omega⟩
        rw [richardson_succ_succ, ← h1 i (by omega) (by omega), h3 (by omega)]
        rfl
      · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
        exact h1 l' hl' (by omega)
    · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
      exact h2 l' hl' (by omega) hlj'
    · exact h2 m _ le_rfl (by omega)


/-- (a) The step of level `j + 1` from the step of level `j`: dividing `h / F ^ j` by `F` gives
`h / F ^ (j + 1)`, for every `F` (at `F = 0` both sides are `0`).
Proof: routine (`div_div`, `pow_succ`). -/
theorem step_succ (h F : ℝ) (j : ℕ) : h / F ^ j / F = h / F ^ (j + 1) := by
  rw [div_div, pow_succ]

/-- What a run of `levelsLoop` or `derivative` returns: the diagonal entry of its level, a level
`≤ L`, and, when no step can be too small (`tiny = 0`, `h₀ ≠ 0`, `F ≠ 0`), a status other than
`stepTooSmall`, all `L` levels unless it converged, and at least one level if `L > 0`. -/
def LoopOk {k : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k) (h0 F tiny : ℝ) (L : ℕ)
    (r : Result ℝ) : Prop :=
  r.value = richardson (Impl.FinDiff.Stencil.applyAt s f x) h0 F
      (richardsonExponent s.order s.isSymmetric) r.levels r.levels ∧
    r.levels ≤ L ∧
    (tiny = 0 → h0 ≠ 0 → F ≠ 0 → r.status ≠ .stepTooSmall ∧
      (r.status ≠ .converged → r.levels = L) ∧ (0 < L → 0 < r.levels))

/-- (c) The level loop: started at the level `j ≥ 1` with `n + j = L + 1` levels in all, with the
step `h₀ / F ^ (j - 1)`, the row `j - 1` of the table, the cache of the levels `< j` and the
previous diagonal entry, it returns `LoopOk`.
Proof: routine (induction on `n`; `step_succ`, `quotient_spec`, `richardsonRow_spec`;
`isFinite_real`, and `|h₀ / F ^ j| ≤ 0` is false for `h₀, F ≠ 0`). -/
theorem levelsLoop_spec {k L : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k)
    (F fx rtol atol tiny h0 : ℝ) (useReuse : Bool)
    (hfx : ∀ l (hl : l < k), s.offsets[l] = 0 → fx = f x) (hF : useReuse = true → F ≠ 0) :
    ∀ (n j : ℕ) (hnj : n + j ≤ L + 1) (hPrev : ℝ) (row : ℝ^[L + 1])
      (cache : ℝ^[(L + 2) * k]) (evals : ℕ) (prev prevErr : ℝ),
      n + j = L + 1 → 1 ≤ j → hPrev = h0 / F ^ (j - 1) →
      (∀ l (hl : l < L + 1), l ≤ j - 1 → row.get ⟨l, hl⟩ =
        richardson (Impl.FinDiff.Stencil.applyAt s f x) h0 F
          (richardsonExponent s.order s.isSymmetric) (j - 1) l) →
      CacheOk f x s F h0 j cache →
      prev = richardson (Impl.FinDiff.Stencil.applyAt s f x) h0 F
          (richardsonExponent s.order s.isSymmetric) (j - 1) (j - 1) →
      LoopOk f x s h0 F tiny L
        (levelsLoop f x s F fx rtol atol tiny useReuse n j hnj hPrev row cache evals prev
          prevErr) := by
  intro n
  induction n with
  | zero =>
    intro j hnj hPrev row cache evals prev prevErr hL hj1 hh hrow hc hprev
    simp only [levelsLoop]
    exact ⟨by rw [hprev], by simp only; omega, fun _ _ _ =>
      ⟨by simp, fun _ => by simp only; omega, fun _ => by simp only; omega⟩⟩
  | succ n ih =>
    intro j hnj hPrev row cache evals prev prevErr hL hj1 hh hrow hc hprev
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hh hrow hprev
    have hh' : hPrev / F = h0 / F ^ (j + 1) := by rw [hh, step_succ]
    simp only [levelsLoop, hh']
    obtain ⟨hq1, hq2⟩ :=
      quotient_spec f x s F fx h0 useReuse (j + 1) (by omega) cache evals hfx hF hc
    have hT := richardsonRow_spec s (Impl.FinDiff.Stencil.applyAt s f x) h0 F j (by omega)
      (quotient f x s F fx (h0 / F ^ (j + 1)) useReuse (j + 1) (by omega) cache evals).1
      row (fun l hl hlj => hrow l hl hlj) (by rw [hq1, richardson_zero_right])
    simp only [isFinite_real, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · refine ⟨by simp only [Nat.add_sub_cancel]; exact hprev, by simp only; omega, ?_⟩
      intro ht h00 hF0
      simp only [SciLeanReborn.Spec.LinearAlgebra.rle_real, abs_real, ht,
        decide_eq_true_eq] at h1
      exact absurd (abs_nonpos_iff.mp h1) (div_ne_zero h00 (pow_ne_zero _ hF0))
    · exact ⟨hT _ _ le_rfl, by simp only; omega, fun _ _ _ =>
        ⟨by simp, fun h => absurd rfl h, fun _ => by simp only; omega⟩⟩
    · refine ih (j + 1 + 1) _ _ _ _ _ _ _ (by omega) (by omega) (by simp) ?_ ?_ ?_
      · intro l hl hlj
        exact hT l hl (by omega)
      · exact hq2
      · exact hT _ _ le_rfl


/-- (c) `derivative` with the step `h` returns `LoopOk` (with `tiny = 0`).
Proof: routine (`quotient_spec` at the level `0`, the zero offset makes `contains 0` true; for
`levels = 0` every branch returns `D₀ = T 0 0`, otherwise `levelsLoop_spec` with `j = 1`). -/
theorem derivative_loopOk {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hs : cfg.step = some h) :
    LoopOk f x s h cfg.factor 0 cfg.levels (derivative f x s cfg) := by
  unfold derivative
  simp only [hs, Option.getD_some, machinePrec_real, zero_mul]
  have hfx : ∀ l (hl : l < k), s.offsets[l] = 0 →
      (if s.offsets.toArray.contains 0 = true then f x else 0) = f x := by
    intro l hl h0
    have hc : s.offsets.toArray.contains 0 = true := by
      simp only [Array.contains_iff_mem, ← h0]
      exact Array.getElem_mem _
    simp only [hc, ↓reduceIte]
  have hF : Impl.LinearAlgebra.rlt 1 cfg.factor = true → cfg.factor ≠ 0 := by
    intro hu
    simp only [SciLeanReborn.Spec.LinearAlgebra.rlt_real, decide_eq_true_eq] at hu
    linarith
  generalize (if s.offsets.toArray.contains 0 = true then f x else 0) = fx at hfx ⊢
  generalize (if s.offsets.toArray.contains 0 = true then 1 else 0) = evals0
  obtain ⟨hq1, hq2⟩ := quotient_spec (L := cfg.levels) f x s cfg.factor fx h _ 0 (by omega) 0
    evals0 hfx hF
    (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))
  simp only [pow_zero, div_one] at hq1 hq2
  split
  · rename_i hL
    split_ifs with h1 h2 <;> refine ⟨by simp only [hq1, richardson_zero_right, pow_zero, div_one],
      by simp only; omega, fun _ hh hF0 => ⟨?_, fun _ => by simp only; omega, by omega⟩⟩
    · simp only [SciLeanReborn.Spec.LinearAlgebra.rle_real, abs_real, decide_eq_true_eq] at h1
      exact absurd (abs_nonpos_iff.mp h1) (div_ne_zero hh hF0)
    · simp [isFinite_real] at h2
    all_goals simp
  · rename_i hL
    refine levelsLoop_spec f x s cfg.factor _ cfg.rtol cfg.atol 0 h _ hfx hF cfg.levels 1 _ h _ _
      _ _ _ (by omega) le_rfl (by simp) ?_ hq2
      (by simp only [Nat.sub_self, richardson_zero_right, pow_zero, div_one]; exact hq1)
    intro l hl hl0
    obtain rfl : l = 0 := by omega
    rw [get_set_self, hq1, richardson_zero_right, pow_zero, div_one]


/-- (c) The value is the diagonal entry of the Richardson table at the level used.
Proof: routine (`derivative_loopOk`). -/
theorem derivative_value {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hs : cfg.step = some h) :
    (derivative f x s cfg).value =
      richardson (Impl.FinDiff.Stencil.applyAt s f x) h cfg.factor
        (richardsonExponent s.order s.isSymmetric) (derivative f x s cfg).levels
        (derivative f x s cfg).levels :=
  (derivative_loopOk f x h s cfg hs).1

/-- (c) At most `cfg.levels` levels are used.
Proof: routine (`derivative_loopOk`). -/
theorem derivative_levels_le {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hs : cfg.step = some h) : (derivative f x s cfg).levels ≤ cfg.levels :=
  (derivative_loopOk f x h s cfg hs).2.1

/-- At `ℝ`, with `h ≠ 0` and `factor ≠ 0`, the status is not `stepTooSmall`.
Proof: routine (`derivative_loopOk`). -/
theorem derivative_status_ne {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hs : cfg.step = some h) (hh : h ≠ 0) (hF : cfg.factor ≠ 0) :
    (derivative f x s cfg).status ≠ .stepTooSmall :=
  ((derivative_loopOk f x h s cfg hs).2.2 rfl hh hF).1

/-- (c) With `h ≠ 0` and `factor ≠ 0`, all `cfg.levels` levels are used unless the run converged.
Proof: routine (`derivative_loopOk`). -/
theorem derivative_levels_eq {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hs : cfg.step = some h) (hh : h ≠ 0) (hF : cfg.factor ≠ 0)
    (hc : (derivative f x s cfg).status ≠ .converged) :
    (derivative f x s cfg).levels = cfg.levels :=
  ((derivative_loopOk f x h s cfg hs).2.2 rfl hh hF).2.1 hc

/-- With `h ≠ 0`, `factor ≠ 0` and `cfg.levels > 0`, at least one level is used.
Proof: routine (`derivative_loopOk`). -/
theorem derivative_levels_pos {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hs : cfg.step = some h) (hh : h ≠ 0) (hF : cfg.factor ≠ 0) (hL : 0 < cfg.levels) :
    0 < (derivative f x s cfg).levels :=
  ((derivative_loopOk f x h s cfg hs).2.2 rfl hh hF).2.2 hL

/-- (c) For `levels = 0` the value is `s.applyAt f x h` (the hypothesis `h ≠ 0` of the public
statement is not needed).
Proof: routine (`derivative_value`, `derivative_levels_le`, `richardson_zero_right`). -/
theorem derivative_levels_zero {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k)
    (cfg : Config ℝ) (hl : cfg.levels = 0) (hs : cfg.step = some h) (_hh : h ≠ 0) :
    (derivative f x s cfg).value = Impl.FinDiff.Stencil.applyAt s f x h := by
  have h0 : (derivative f x s cfg).levels = 0 := by
    have := derivative_levels_le f x h s cfg hs
    omega
  rw [derivative_value f x h s cfg hs, h0, richardson_zero_right, pow_zero, div_one]

/-- For `levels = 1`, `h ≠ 0` and `factor ≠ 0`, the value is the entry `(1, 1)` of the table.
Proof: routine (`derivative_value`, `derivative_levels_le`, `derivative_levels_pos`). -/
theorem derivative_levels_one {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k)
    (cfg : Config ℝ) (hl : cfg.levels = 1) (hs : cfg.step = some h) (hh : h ≠ 0)
    (hF : cfg.factor ≠ 0) :
    (derivative f x s cfg).value =
      richardson (Impl.FinDiff.Stencil.applyAt s f x) h cfg.factor
        (richardsonExponent s.order s.isSymmetric) 1 1 := by
  have h1 : (derivative f x s cfg).levels = 1 := by
    have := derivative_levels_le f x h s cfg hs
    have := derivative_levels_pos f x h s cfg hs hh hF (by omega)
    omega
  rw [derivative_value f x h s cfg hs, h1]

/-- The central quotient is symmetric (offsets `-1, 1`).
Proof: routine (`Stencil.uniform_offsets`). -/
theorem central2_isSymmetric : (Stencil.central2 : Stencil ℝ 2).isSymmetric = true := by
  unfold Stencil.isSymmetric
  rw [show (Stencil.central2 : Stencil ℝ 2).offsets = #v[-1, 1] from
    Spec.FinDiff.Stencil.uniform_offsets _ 1]
  simp

/-- The forward quotient is not symmetric (offsets `0, 1`).
Proof: routine (`Stencil.uniform_offsets`). -/
theorem forward1_isSymmetric : (Stencil.forward1 : Stencil ℝ 2).isSymmetric = false := by
  unfold Stencil.isSymmetric
  rw [show (Stencil.forward1 : Stencil ℝ 2).offsets = #v[0, 1] from
    Spec.FinDiff.Stencil.uniform_offsets _ 1]
  simp

/-- One level of the central quotient with the ratio `2`: `(4 D (h / 2) - D h) / 3` (exponent
`central2.order = 2`).
Proof: routine (`derivative_levels_one`, `richardson_one_one`). -/
theorem derivative_central2_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.central2 cfg).value =
      (4 * Impl.FinDiff.Stencil.applyAt Stencil.central2 f x (h / 2) -
        Impl.FinDiff.Stencil.applyAt Stencil.central2 f x h) / 3 := by
  have ho : (Stencil.central2 : Stencil ℝ 2).order = 2 := rfl
  have hsym := central2_isSymmetric
  rw [derivative_levels_one f x h _ cfg hl hs hh (by rw [hf]; norm_num), hf,
    Theory.FinDiff.richardson_one_one _ _ _ _ (by norm_num [ho, hsym, richardsonExponent]), ho,
    hsym]
  norm_num [richardsonExponent]

/-- One level of the forward quotient with the ratio `2`: `2 D (h / 2) - D h` (exponent
`forward1.order = 1`, not symmetric).
Proof: routine (`derivative_levels_one`, `richardson_one_one`). -/
theorem derivative_forward1_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.forward1 cfg).value =
      2 * Impl.FinDiff.Stencil.applyAt Stencil.forward1 f x (h / 2) -
        Impl.FinDiff.Stencil.applyAt Stencil.forward1 f x h := by
  have ho : (Stencil.forward1 : Stencil ℝ 2).order = 1 := rfl
  have hsym := forward1_isSymmetric
  rw [derivative_levels_one f x h _ cfg hl hs hh (by rw [hf]; norm_num), hf,
    Theory.FinDiff.richardson_one_one _ _ _ _ (by norm_num [ho, hsym, richardsonExponent]), ho,
    hsym]
  norm_num [richardsonExponent]

end SciLeanReborn.Spec.FinDiff.Derivatives
