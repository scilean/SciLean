/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Compact
public import SciLean.FiniteDifferences.Internal.Spec.Compact
public import SciLean.FiniteDifferences.Internal.Spec.CompactSystem

/-!
# Spec: Lele's closures are solvable

Lele's closures `α₀ = 2` (`Closure.first3`) and `α₀ = 11` (`Closure.second3`) are not diagonally
dominant, so `solveTridiagonal_isSome_of_dominant` does not apply. The Thomas sweep has no zero
pivot all the same, which is shown by an invariant on the eliminated coupling `c'ₖ = uₖ / βₖ`.

* `fwd_ok_of_invariant`, `solve_isSome_of_invariant`: the Thomas solve succeeds if a predicate
  `P k c'ₖ` holds for the first row and is carried from row `k - 1` to row `k` with a nonzero
  pivot `βₖ = dₖ - lₖ c'ₖ₋₁`.
* `Compact.applyClosed_isSome_of_first3`: a scheme for the first derivative with the closure
  `first3` and `0 ≤ α ≤ 1/3` (so `first4` and `first6`) is solvable for `n ≥ 4`: `c'₀ = 2`,
  `c'ₖ ∈ [0, 1/2]` for `1 ≤ k ≤ n - 2`, `c'ₙ₋₂ ≤ 2/7`, so the last pivot `1 - 2 c'ₙ₋₂ ≥ 3/7`.
* `Compact.applyClosed_first4_isSome`, `Compact.applyClosed_first6_isSome` (`4 ≤ n`),
  `Compact.applyClosed_second4_isSome` (`5 ≤ n`): the statements of `CompactSpec.lean`. For
  `second4`: `c'₀ = 11`, `β₁ = -1/10`, `c'₁ = -1`, `β₂ = 11/10`, `c'₂ = 1/11`, `c'ₖ ∈ [1/10, 1/9]`
  for `3 ≤ k ≤ n - 2`, so the last pivot `1 - 11 c'ₙ₋₂ ≤ -1/10` (it is `0` at `n = 4`).
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff SciLean.Impl.LinearAlgebra
open SciLean.Spec.LinearAlgebra.Tridiagonal (get_set_self pivot FwdStep
  fwd_body)

/-! ### The Thomas sweep under a pivot invariant -/

section Invariant

variable {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Array ℝ)]
  [HasFlatRepr Y (Array ℝ) nY] [AddGroupOps Y] [SMul ℝ Y]

/-- The forward sweep keeps its flag set if a predicate `P k c'ₖ` on the eliminated couplings
starts at row `0` (`d₀ ≠ 0`) and is carried from row `k - 1` to row `k` with a nonzero pivot
`dₖ - lₖ c'ₖ₋₁` (`P` is needed only for the rows that have a successor).
Proof: routine (`forAllIn'_rco_result₃`, as `Tridiagonal.fwd_ok`, with `P (k - 1) c'ₖ₋₁` in
place of `|c'ₖ₋₁| ≤ 1`). -/
theorem fwd_ok_of_invariant (lower diag upper : ℝ^[n]) (b : Y^[n]) (P : ℕ → ℝ → Prop)
    (h0 : ∀ hn : 0 < n, diag.get ⟨0, hn⟩ ≠ 0 ∧
      (1 < n → P 0 (upper.get ⟨0, hn⟩ / diag.get ⟨0, hn⟩)))
    (hstep : ∀ k (hk : k < n), 0 < k → ∀ c, P (k - 1) c →
      diag.get ⟨k, hk⟩ - lower.get ⟨k, hk⟩ * c ≠ 0 ∧
        (k + 1 < n → P k (upper.get ⟨k, hk⟩ / (diag.get ⟨k, hk⟩ - lower.get ⟨k, hk⟩ * c))))
    (body : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → MProd (ℝ^[n]) (MProd (Y^[n]) Bool) →
      MProd (ℝ^[n]) (MProd (Y^[n]) Bool))
    (hbody : ∀ i (hi : i ∈ (0...n : Std.Rco ℕ)) s,
      body i hi s = FwdStep lower diag upper b i (Std.Rco.mem_iff.mp hi).2 s) :
    (ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) ⟨upper, b, true⟩ body).snd.snd =
      true := by
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) ⟨upper, b, true⟩ body
    (fun k s => s.snd.snd = true ∧
      ∀ (h0 : 0 < k) (hk : k < n), P (k - 1) (s.fst.get ⟨k - 1, by omega⟩))
    (fun s => s.snd.snd = true) ⟨rfl, fun h0 => absurd h0 (lt_irrefl _)⟩ ?_ (fun _ h => h.1)
  intro k hk s ⟨hs, hc⟩
  have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
  have hpiv : pivot lower diag s.fst k hk' ≠ 0 ∧
      (k + 1 < n → P k (upper.get ⟨k, hk'⟩ * (1 / pivot lower diag s.fst k hk'))) := by
    unfold pivot
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := hstep k hk' hk0 _ (hc hk0 hk')
      exact ⟨h1, fun h => by rw [← div_eq_mul_one_div]; exact h2 h⟩
    · obtain rfl : k = 0 := by omega
      simp only [lt_irrefl, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := h0 hk'
      exact ⟨h1, fun h => by rw [← div_eq_mul_one_div]; exact h2 h⟩
  rw [hbody]
  refine ⟨by simp [FwdStep, hpiv.1, hs], fun _ hk1 => ?_⟩
  simp only [FwdStep, Nat.add_sub_cancel]
  rw [get_set_self]
  exact hpiv.2 hk1

/-- The Thomas solve succeeds under a pivot invariant (the hypotheses of `fwd_ok_of_invariant`),
for any value space.
Proof: routine (`fwd_ok_of_invariant`, as `Tridiagonal.solve_isSome_of_dominant`). -/
theorem solve_isSome_of_invariant (lower diag upper : ℝ^[n]) (b : Y^[n]) (P : ℕ → ℝ → Prop)
    (h0 : ∀ hn : 0 < n, diag.get ⟨0, hn⟩ ≠ 0 ∧
      (1 < n → P 0 (upper.get ⟨0, hn⟩ / diag.get ⟨0, hn⟩)))
    (hstep : ∀ k (hk : k < n), 0 < k → ∀ c, P (k - 1) c →
      diag.get ⟨k, hk⟩ - lower.get ⟨k, hk⟩ * c ≠ 0 ∧
        (k + 1 < n → P k (upper.get ⟨k, hk⟩ / (diag.get ⟨k, hk⟩ - lower.get ⟨k, hk⟩ * c)))) :
    (Tridiagonal.solve lower diag upper b).isSome := by
  unfold Tridiagonal.solve
  simp only [Id.run, bind, pure]
  rw [ite_eq_left_of_eq_true _ _
    (eq_true (fwd_ok_of_invariant lower diag upper b P h0 hstep _ ?_))]
  · rfl
  · exact fwd_body lower diag upper b

end Invariant

/-! ### The closure `first3` (`α₀ = 2`) -/

/-- One step of the sweep of `first3` in the rows `2 … n - 2`: a coupling `a ∈ [0, 1/3]` and
`c'ₖ₋₁ ≤ 1/2` give a positive pivot and `c'ₖ ∈ [0, 1/2]`.
Proof: routine (`1 - a x ≥ 5/6`). -/
theorem first3_step (a x : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3) (hx : x ≤ 1 / 2) :
    1 - a * x ≠ 0 ∧ 0 ≤ a / (1 - a * x) ∧ a / (1 - a * x) ≤ 1 / 2 := by
  have hp : 5 / 6 ≤ 1 - a * x := by nlinarith
  refine ⟨by linarith, div_nonneg ha0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The step of row `n - 2` (coupling `1/4`): `c'ₙ₋₂ ≤ 2/7`.
Proof: routine. -/
theorem first3_step_pen (x : ℝ) (hx : x ≤ 1 / 2) :
    1 / 4 / (1 - 1 / 4 * x) ≤ 2 / 7 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The coupling `α₀` of a scheme with the closure `first3` is `2`.
Proof: routine. -/
theorem Compact.closureCoupling_of_first3 {k : ℕ} (c : Compact ℝ k)
    (hc : c.closure = some Compact.Closure.first3) : Compact.closureCoupling c = 2 := by
  unfold Compact.closureCoupling
  rw [hc]
  rfl

/-- The coupling of rows `1` and `n - 2` of a first-derivative scheme is `1/4`.
Proof: routine. -/
theorem Compact.narrowCoupling_of_first {k : ℕ} (c : Compact ℝ k) (hm : c.rhs.derivative = 1) :
    Impl.FinDiff.Compact.narrowCoupling c = 1 / 4 := by
  unfold Impl.FinDiff.Compact.narrowCoupling
  simp [hm]

/-- A first-derivative scheme with the closure `first3` and `0 ≤ α ≤ 1/3` has no zero pivot in
its Thomas sweep for `n ≥ 4`, so `applyClosed` returns `some`.
Proof: medium (`solve_isSome_of_invariant` with `c'₀ = 2`, `c'ₖ ∈ [0, 1/2]` for `k ≥ 1` and
`c'ₙ₋₂ ≤ 2/7`: `β₁ = 1/2`, `c'₁ = 1/2`; for `2 ≤ k ≤ n - 2` a coupling `a ∈ [0, 1/3]` gives
`βₖ = 1 - a c'ₖ₋₁ ≥ 5/6` and `c'ₖ = a / βₖ ≤ 1/2`, and `≤ 2/7` for `a = 1/4`; the last pivot is
`1 - 2 c'ₙ₋₂ ≥ 3/7`). -/
theorem Compact.applyClosed_isSome_of_first3 {k n : ℕ} (c : Compact ℝ k)
    (hm : c.rhs.derivative = 1) (hc : c.closure = some Compact.Closure.first3)
    (hα0 : 0 ≤ c.α) (hα : c.α ≤ 1 / 3) (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    (c.applyClosed h u).isSome := by
  have hcc := Compact.closureCoupling_of_first3 c hc
  have hβ := Compact.narrowCoupling_of_first c hm
  unfold Compact.applyClosed
  simp only [show ¬ n < 4 by omega, ↓reduceIte, hc]
  refine solve_isSome_of_invariant _ _ _ _
    (fun k x => (k = 0 → x = 2) ∧ (0 < k → 0 ≤ x ∧ x ≤ 1 / 2) ∧ (k + 2 = n → x ≤ 2 / 7))
    (fun hn0 => ?_) (fun i hi hi0 x hx => ?_)
  · simp only [(Compact.bands_get c false _).2.1, (Compact.bands_get c false _).2.2, hcc,
      Bool.false_eq_true, ↓reduceIte, Theory.FinDiff.Compact.closedUpper]
    simp only [show (0 : ℕ) ≠ n - 1 by omega, ↓reduceIte]
    norm_num
    omega
  · obtain ⟨hx0, hx1, hx2⟩ := hx
    simp only [(Compact.bands_get c false _).1, (Compact.bands_get c false _).2.1,
      (Compact.bands_get c false _).2.2, hcc, hβ, Bool.false_eq_true, ↓reduceIte,
      Theory.FinDiff.Compact.closedUpper, Theory.FinDiff.Compact.closedLower]
    simp only [show i ≠ 0 by omega, ↓reduceIte]
    by_cases hl : i = n - 1
    · simp only [hl, ↓reduceIte]
      have := hx2 (by omega)
      have := (hx1 (by omega)).1
      refine ⟨by linarith, fun h => absurd h (by omega)⟩
    · simp only [hl, ↓reduceIte]
      by_cases h1 : i = 1
      · subst h1
        have := hx0 rfl
        subst this
        norm_num
        omega
      · obtain ⟨hy0, hy1⟩ := hx1 (by omega)
        by_cases h2 : i = n - 2
        · simp only [h2, or_true, ↓reduceIte]
          obtain ⟨e1, e2, e3⟩ := first3_step (1 / 4) x (by norm_num) (by norm_num) hy1
          exact ⟨e1, fun _ => ⟨fun h => h.elim, fun _ => ⟨e2, e3⟩,
            fun _ => first3_step_pen x hy1⟩⟩
        · simp only [h1, h2, or_self, ↓reduceIte]
          obtain ⟨e1, e2, e3⟩ := first3_step c.α x hα0 hα hy1
          exact ⟨e1, fun _ => ⟨fun h => h.elim, fun _ => ⟨e2, e3⟩,
            fun h => absurd h (by omega)⟩⟩

/-- The statement of `CompactSpec.lean` for `first4` (`α = 1/4`).
Proof: routine (`applyClosed_isSome_of_first3`). -/
theorem Compact.applyClosed_first4_isSome {n : ℕ} (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.first4 : Compact ℝ 2).applyClosed h u).isSome :=
  Compact.applyClosed_isSome_of_first3 _ Compact.first4_derivative Compact.first4_closure
    (by norm_num) (by norm_num) hn h u

/-- The statement of `CompactSpec.lean` for `first6` (`α = 1/3`).
Proof: routine (`applyClosed_isSome_of_first3`). -/
theorem Compact.applyClosed_first6_isSome {n : ℕ} (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.first6 : Compact ℝ 4).applyClosed h u).isSome :=
  Compact.applyClosed_isSome_of_first3 _ Compact.first6_derivative Compact.first6_closure
    (by norm_num) (by norm_num) hn h u

/-! ### The closure `second3` (`α₀ = 11`) of `second4` -/

/-- One step of the sweep of `second4` in the rows `3 … n - 2` (coupling `1/10`):
`c'ₖ₋₁ ∈ [1/11, 1/9]` gives a positive pivot and `c'ₖ ∈ [1/10, 1/9]`.
Proof: routine (`1 - x/10 ∈ [89/90, 109/110]`). -/
theorem second3_step (x : ℝ) (hx0 : 1 / 11 ≤ x) (hx : x ≤ 1 / 9) :
    1 - 1 / 10 * x ≠ 0 ∧ 1 / 10 ≤ 1 / 10 / (1 - 1 / 10 * x) ∧
      1 / 10 / (1 - 1 / 10 * x) ≤ 1 / 9 := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

/-- `second4` with Lele's closure has no zero pivot in its Thomas sweep for `n ≥ 5`, so
`applyClosed` returns `some`: the statement of `CompactSpec.lean`.
Proof: medium (`solve_isSome_of_invariant` with `c'₀ = 11`, `c'₁ = -1` (`β₁ = -1/10`),
`c'₂ = 1/11` (`β₂ = 11/10`) and `c'ₖ ∈ [1/10, 1/9]` for `k ≥ 3` (`second3_step`); the last
pivot `1 - 11 c'ₙ₋₂ ≤ -1/10`, as `n - 2 ≥ 3`). -/
theorem Compact.applyClosed_second4_isSome {n : ℕ} (hn : 5 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.second4 : Compact ℝ 3).applyClosed h u).isSome := by
  have hcc : Compact.closureCoupling (Compact.second4 : Compact ℝ 3) = 11 := by
    unfold Compact.closureCoupling
    simp
  have hβ : Impl.FinDiff.Compact.narrowCoupling (Compact.second4 : Compact ℝ 3) = 1 / 10 := by
    unfold Impl.FinDiff.Compact.narrowCoupling
    simp
  unfold Compact.applyClosed
  simp only [show ¬ n < 4 by omega, ↓reduceIte, Compact.second4_closure]
  refine solve_isSome_of_invariant _ _ _ _
    (fun k x => (k = 0 → x = 11) ∧ (k = 1 → x = -1) ∧ (k = 2 → x = 1 / 11) ∧
      (3 ≤ k → 1 / 10 ≤ x ∧ x ≤ 1 / 9))
    (fun hn0 => ?_) (fun i hi hi0 x hx => ?_)
  · simp only [(Compact.bands_get _ false _).2.1, (Compact.bands_get _ false _).2.2, hcc,
      Bool.false_eq_true, ↓reduceIte, Theory.FinDiff.Compact.closedUpper]
    simp only [show (0 : ℕ) ≠ n - 1 by omega, ↓reduceIte]
    norm_num
  · obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
    simp only [(Compact.bands_get _ false _).1, (Compact.bands_get _ false _).2.1,
      (Compact.bands_get _ false _).2.2, hcc, hβ, Compact.second4_α, Bool.false_eq_true,
      ↓reduceIte, ite_self, Theory.FinDiff.Compact.closedUpper,
      Theory.FinDiff.Compact.closedLower]
    simp only [show i ≠ 0 by omega, ↓reduceIte]
    by_cases hl : i = n - 1
    · simp only [hl, ↓reduceIte]
      obtain ⟨hy0, -⟩ := hx3 (by omega)
      exact ⟨by linarith, fun h => absurd h (by omega)⟩
    · simp only [hl, ↓reduceIte]
      by_cases h1 : i = 1
      · subst h1
        rw [hx0 rfl]
        norm_num
      · by_cases h2 : i = 2
        · subst h2
          rw [hx1 rfl]
          norm_num
        · have hy : 1 / 11 ≤ x ∧ x ≤ 1 / 9 := by
            by_cases h3 : i = 3
            · subst h3
              rw [hx2 rfl]
              norm_num
            · obtain ⟨hy0, hy1⟩ := hx3 (by omega)
              exact ⟨by linarith, hy1⟩
          obtain ⟨e1, e2, e3⟩ := second3_step x hy.1 hy.2
          exact ⟨e1, fun _ => ⟨fun h => h.elim, fun h => absurd h (by omega),
            fun h => absurd h (by omega), fun _ => ⟨e2, e3⟩⟩⟩

end SciLean.Spec.FinDiff
