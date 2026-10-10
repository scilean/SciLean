module

public import SciLeanReborn.LinearAlgebra.Theory.Krylov
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Theory: the Arnoldi process as a recurrence

Mathlib only: no NumLean, no `Impl`. The functions of `Impl.LinearAlgebra.Arnoldi` (`mgs`, `step`,
`loop`, `arnoldi`) mirrored on an abstract real inner product space `E` with an operator
`A : E → E`, one definition per Impl function and formula by formula (`inner ℝ`, `-`, `•`, `‖·‖`
and `1 / β` exactly where the Impl has `Tensor.dot`, `-`, `•`, `rnorm` and `1 / β`; the exact
tests `req β 0` are `β = 0`), so that the Spec shows function by function that the Impl at `ℝ` is
this copy.

The mutable storage of the Impl is a pair of functions: the basis `V : ℕ → E` (row `i` is `vᵢ`)
and the Hessenberg storage `H : ℕ → ℕ → ℝ` (entry `H i j`), written by `Function.update` and
`setEntry`; `arnoldiT` returns them restricted to `Fin (k + 1)` and `Fin (k + 1) × Fin k`.

* `mgsStepT j V s i` is one iteration of the Gram–Schmidt loop of step `j` on the state
  `s = (w, H)`: `hᵢⱼ = ⟪vᵢ, w⟫`, `H[i, j] ← hᵢⱼ`, `w ← w - hᵢⱼ vᵢ`; `mgsT j V w H` runs it for
  `i = 0, …, j` as a `List.foldl` over `List.range (j + 1)`.
* `stepT A j V H` is step `j`: `w = A vⱼ`, `mgsT`, `hⱼ₊₁ⱼ = ‖w‖`, and `(V, H, false)` if
  `hⱼ₊₁ⱼ = 0` and `(V[j + 1] ← w / hⱼ₊₁ⱼ, H, true)` otherwise.
* `loopT A k fuel j V H` is the loop (structural recursion on the remaining steps) and
  `arnoldiT A b k` the process, with the structure `ArnoldiT`.

Facts proved here (no hypothesis on `A`): `mgsT_eq`, `mgsT_inner_eq_zero` (for orthonormal
`v₀, …, vⱼ` the pass is classical Gram–Schmidt: `hᵢⱼ = ⟪vᵢ, w₀⟫` and the result is
`w₀ - Σ hᵢⱼ vᵢ`, orthogonal to every `vᵢ`) and `mgsT_snd_of_ne` (only column `j` is written); the
bookkeeping of the recurrence: `arnoldiT_steps_le`, `arnoldiT_basis_zero`, `arnoldiT_h_zero`
(vectors after `steps` and columns after `steps` are zero), `arnoldiT_zero` (the case `b = 0`),
`arnoldiT_basis_zero_eq` (`v₀ = b / ‖b‖`), `arnoldiT_h_breakdown` (`steps < k` gives
`h[steps + 1, steps] = 0`).
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.Krylov

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessenberg storage after writing `x` at the entry `(i, j)`: the mirror of
`h.set (QR.flatIdx (k + 1) k i j _ _) x`.
Proof: not applicable (definition). -/
def setEntry (H : ℕ → ℕ → ℝ) (i j : ℕ) (x : ℝ) : ℕ → ℕ → ℝ :=
  fun a b => if a = i ∧ b = j then x else H a b

/-- The mirror of one iteration of `Impl.LinearAlgebra.Arnoldi.mgs`: from the state `s = (w, H)`
and the basis `V`, `hᵢⱼ = ⟪vᵢ, w⟫` (`Tensor.dot v w`), `H[i, j] ← hᵢⱼ` and `w ← w - hᵢⱼ • vᵢ`.
Proof: not applicable (definition). -/
noncomputable def mgsStepT (j : ℕ) (V : ℕ → E) (s : E × (ℕ → ℕ → ℝ)) (i : ℕ) :
    E × (ℕ → ℕ → ℝ) :=
  let hij : ℝ := inner ℝ (V i) s.1
  (s.1 - hij • V i, setEntry s.2 i j hij)

/-- The mirror of `Impl.LinearAlgebra.Arnoldi.mgs`: the Gram–Schmidt loop of step `j` on
`w = A vⱼ` for `i = 0, …, j`, as a `List.foldl` over `List.range (j + 1)`; returns `(w, H)`.
Proof: not applicable (definition). -/
noncomputable def mgsT (j : ℕ) (V : ℕ → E) (w : E) (H : ℕ → ℕ → ℝ) : E × (ℕ → ℕ → ℝ) :=
  (List.range (j + 1)).foldl (mgsStepT j V) (w, H)

/-- The mirror of `Impl.LinearAlgebra.Arnoldi.step`: step `j`. `w = A vⱼ`, then `mgsT`, then
`hⱼ₊₁ⱼ = ‖w‖` stored at `(j + 1, j)`. If `hⱼ₊₁ⱼ = 0` the step is a breakdown and returns
`(V, H, false)`; otherwise `V[j + 1] ← (1 / hⱼ₊₁ⱼ) • w` and the result is `(V, H, true)`.
Proof: not applicable (definition). -/
noncomputable def stepT (A : E → E) (j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) :
    (ℕ → E) × (ℕ → ℕ → ℝ) × Bool :=
  let p := mgsT j V (A (V j)) H
  let beta : ℝ := ‖p.1‖
  let H' := setEntry p.2 (j + 1) j beta
  if beta = 0 then (V, H', false) else (Function.update V (j + 1) ((1 / beta) • p.1), H', true)

/-- The mirror of `Impl.LinearAlgebra.Arnoldi.loop`: the loop over the steps `j, j + 1, …` with
`fuel` steps left (`stepT` is applied only while `j < k`); returns the basis, the storage and the
number of steps that produced a new vector.
Proof: not applicable (definition). -/
noncomputable def loopT (A : E → E) (k : ℕ) :
    (fuel j : ℕ) → (ℕ → E) → (ℕ → ℕ → ℝ) → (ℕ → E) × (ℕ → ℕ → ℝ) × ℕ
  | 0, j, V, H => (V, H, j)
  | fuel + 1, j, V, H =>
    if j < k then
      let r := stepT A j V H
      if r.2.2 then loopT A k fuel (j + 1) r.1 r.2.1 else (r.1, r.2.1, j)
    else (V, H, j)

/-- The result of the Arnoldi process of dimension `k`, with the layout of
`LinearAlgebra.Arnoldi`: the basis `vⱼ` (`j ≤ k`), the `(k + 1) × k` matrix `H̄ₖ` and `steps`.
Proof: not applicable (definition). -/
structure ArnoldiT (E : Type*) (k : ℕ) where
  /-- The vectors `v₀, …, vₖ` (zero after `steps`). -/
  basis : Fin (k + 1) → E
  /-- The upper Hessenberg matrix `H̄ₖ` (zero in the columns after `steps`). -/
  h : Matrix (Fin (k + 1)) (Fin k) ℝ
  /-- The number of steps that produced a new vector. -/
  steps : ℕ

/-- The mirror of `Impl.LinearAlgebra.arnoldi`: `v₀ = (1 / ‖b‖) • b` and `loopT` with `k` steps
from `j = 0` on zero storage; `b = 0` (`‖b‖ = 0`) gives the zero result with `steps = 0`.
Proof: not applicable (definition). -/
noncomputable def arnoldiT (A : E → E) (b : E) (k : ℕ) : ArnoldiT E k :=
  let nb : ℝ := ‖b‖
  if nb = 0 then { basis := fun _ => 0, h := 0, steps := 0 }
  else
    let r := loopT A k k 0 (Function.update (fun _ => (0 : E)) 0 ((1 / nb) • b)) (fun _ _ => 0)
    { basis := fun i => r.1 i, h := Matrix.of fun i j => r.2.1 i j, steps := r.2.2 }

/-! ### The Gram–Schmidt pass -/

/-- `if_neg` (the Mathlib name is deprecated in this toolchain).
Proof: routine. -/
theorem if_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {x y : α} :
    (if c then x else y) = y := by
  simp [h]

/-- `if_pos`.
Proof: routine. -/
theorem if_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) {x y : α} :
    (if c then x else y) = x := by
  simp [h]

/-- The Gram–Schmidt pass writes only column `j`: every other entry of the storage is unchanged.
Proof: routine (induction over the list: `setEntry` at `(i, j)` leaves `(a, b)` with `b ≠ j`). -/
theorem mgsT_snd_of_ne (j : ℕ) (V : ℕ → E) (w : E) (H : ℕ → ℕ → ℝ) {a b : ℕ} (hb : b ≠ j) :
    (mgsT j V w H).2 a b = H a b := by
  have key : ∀ (l : List ℕ) (s : E × (ℕ → ℕ → ℝ)),
      (l.foldl (mgsStepT j V) s).2 a b = s.2 a b := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
      intro s
      simp only [List.foldl_cons]
      rw [ih]
      simp [mgsStepT, setEntry, hb]
  exact key _ _

variable {j : ℕ} {V : ℕ → E}

/-- Orthonormality of `v₀, …, vⱼ` as a hypothesis on `V`.
Proof: not applicable (definition). -/
def OrthoUpTo (j : ℕ) (V : ℕ → E) : Prop :=
  ∀ a b, a ≤ j → b ≤ j → inner ℝ (V a) (V b) = if a = b then (1 : ℝ) else 0

/-- For orthonormal `v₀, …, vⱼ` and `n ≤ j + 1`, the projection of `w₀ - Σ_{i<n} cᵢ vᵢ` onto `vₘ`
is `0` for `m < n` and that of `w₀` for `n ≤ m ≤ j`.
Proof: routine (`inner_sub_right`, `inner_sum`, orthonormality). -/
theorem inner_sub_sum_proj (hV : OrthoUpTo j V) (w₀ : E) {n : ℕ} (hn : n ≤ j + 1) {m : ℕ}
    (hm : m ≤ j) :
    inner ℝ (V m) (w₀ - ∑ i ∈ Finset.range n, inner ℝ (V i) w₀ • V i) =
      if m < n then 0 else inner ℝ (V m) w₀ := by
  rw [inner_sub_right, inner_sum]
  have : ∀ i ∈ Finset.range n,
      inner ℝ (V m) (inner ℝ (V i) w₀ • V i) =
        if m = i then inner ℝ (V i) w₀ else 0 := by
    intro i hi
    have hi' : i ≤ j := by have := Finset.mem_range.mp hi; omega
    rw [real_inner_smul_right, hV m i hm hi']
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  by_cases h : m < n
  · simp [h, Finset.mem_range]
  · simp [h, Finset.mem_range]

/-- The fold of the first `n ≤ j + 1` Gram–Schmidt iterations: the vector is
`w₀ - Σ_{i<n} ⟪vᵢ, w₀⟫ vᵢ`, for orthonormal `v₀, …, vⱼ`.
Proof: routine (induction on `n`: the coefficient `⟪vₙ, wₙ⟫` is `⟪vₙ, w₀⟫` by
`inner_sub_sum_proj`). -/
theorem mgsFold_fst (hV : OrthoUpTo j V) (w₀ : E) (H : ℕ → ℕ → ℝ) :
    ∀ n, n ≤ j + 1 →
      ((List.range n).foldl (mgsStepT j V) (w₀, H)).1 =
        w₀ - ∑ i ∈ Finset.range n, inner ℝ (V i) w₀ • V i := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [mgsStepT]
    rw [ih', inner_sub_sum_proj hV w₀ (by omega) (by omega : n ≤ j)]
    simp [Finset.sum_range_succ, sub_sub]

/-- The fold of the first `n ≤ j + 1` Gram–Schmidt iterations: entry `(a, b)` of the storage is
`⟪vₐ, w₀⟫` for `a < n`, `b = j`, and unchanged otherwise.
Proof: routine (induction on `n`, `mgsFold_fst` and `inner_sub_sum_proj` for the coefficient). -/
theorem mgsFold_snd (hV : OrthoUpTo j V) (w₀ : E) (H : ℕ → ℕ → ℝ) :
    ∀ n, n ≤ j + 1 → ∀ a b : ℕ,
      ((List.range n).foldl (mgsStepT j V) (w₀, H)).2 a b =
        if a < n ∧ b = j then inner ℝ (V a) w₀ else H a b := by
  intro n
  induction n with
  | zero => intro _ a b; simp
  | succ n ih =>
    intro hn a b
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [mgsStepT, setEntry]
    rw [mgsFold_fst hV w₀ H n (by omega), inner_sub_sum_proj hV w₀ (by omega) (by omega : n ≤ j),
      ih (by omega) a b]
    by_cases hab : a = n ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · have : ¬ (a = n ∧ b = j) := hab
      simp only [this, ite_false]
      by_cases hb : b = j
      · subst hb
        have han : a ≠ n := fun h => this ⟨h, rfl⟩
        have : (a < n + 1) ↔ (a < n) := by omega
        simp [this]
      · simp [hb]

/-- Classical equals modified Gram–Schmidt for orthonormal vectors: if `v₀, …, vⱼ` are
orthonormal, the coefficients of `mgsT` are `hᵢⱼ = ⟪vᵢ, w₀⟫` (entries `(i, j)`, `i ≤ j`) and the
result is `w₀ - Σ_{i ≤ j} hᵢⱼ • vᵢ`. No hypothesis on `A` or on `w₀` (it is `A vⱼ` in the step).
Proof: routine (`mgsFold_fst` and `mgsFold_snd` at `n = j + 1`). -/
theorem mgsT_eq (hV : OrthoUpTo j V) (w₀ : E) (H : ℕ → ℕ → ℝ) :
    (mgsT j V w₀ H).1 = w₀ - ∑ i ∈ Finset.range (j + 1), inner ℝ (V i) w₀ • V i ∧
      ∀ i, i ≤ j → (mgsT j V w₀ H).2 i j = inner ℝ (V i) w₀ := by
  refine ⟨mgsFold_fst hV w₀ H (j + 1) le_rfl, fun i hi => ?_⟩
  unfold mgsT
  rw [mgsFold_snd hV w₀ H (j + 1) le_rfl]
  simp [Nat.lt_succ_of_le hi]

/-- The result of `mgsT` is orthogonal to `v₀, …, vⱼ` for orthonormal `v₀, …, vⱼ`.
Proof: routine (`mgsT_eq` and `inner_sub_sum_proj`). -/
theorem mgsT_inner_eq_zero (hV : OrthoUpTo j V) (w₀ : E) (H : ℕ → ℕ → ℝ) {m : ℕ} (hm : m ≤ j) :
    inner ℝ (V m) (mgsT j V w₀ H).1 = 0 := by
  rw [(mgsT_eq hV w₀ H).1, inner_sub_sum_proj hV w₀ le_rfl hm]
  simp [Nat.lt_succ_of_le hm]

/-! ### The recurrence: bookkeeping -/

/-- The storage invariant of the loop at step `j`: the vectors after `j` and the columns from `j`
on are zero.
Proof: not applicable (definition). -/
def LoopInv (j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, j < i → V i = 0) ∧ ∀ a b, j ≤ b → H a b = 0

/-- The shape of the result of the loop that stopped at `s`: the vectors after `s` and the
columns after `s` are zero.
Proof: not applicable (definition). -/
def LoopPost (s : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, s < i → V i = 0) ∧ ∀ a b, s < b → H a b = 0

/-- The step: the new `H` is `setEntry` of the Gram–Schmidt storage at `(j + 1, j)` with `‖w‖`,
in both branches.
Proof: routine (unfold, case split on the test). -/
theorem stepT_snd_fst (A : E → E) (j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) :
    (stepT A j V H).2.1 =
      setEntry (mgsT j V (A (V j)) H).2 (j + 1) j ‖(mgsT j V (A (V j)) H).1‖ := by
  simp only [stepT]
  split_ifs <;> rfl

/-- The step continues iff `‖w‖ ≠ 0` for the Gram–Schmidt result `w`.
Proof: routine (unfold, case split on the test). -/
theorem stepT_cont_iff (A : E → E) (j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) :
    (stepT A j V H).2.2 = true ↔ ‖(mgsT j V (A (V j)) H).1‖ ≠ 0 := by
  simp only [stepT]
  split_ifs with h <;> simp [h]

/-- Without a breakdown the step sets `v_{j+1} = (1 / ‖w‖) • w`; with one the basis is unchanged.
Proof: routine (unfold, case split on the test). -/
theorem stepT_fst (A : E → E) (j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) :
    (stepT A j V H).1 =
      if ‖(mgsT j V (A (V j)) H).1‖ = 0 then V
      else Function.update V (j + 1) ((1 / ‖(mgsT j V (A (V j)) H).1‖) • (mgsT j V (A (V j)) H).1) := by
  simp only [stepT]
  split_ifs <;> rfl

/-- A step keeps the invariant: after a continuing step the invariant holds at `j + 1`, and after a
breakdown the result has the shape of a loop stopped at `j`.
Proof: routine (`mgsT_snd_of_ne`, `stepT_snd_fst`, `stepT_fst`). -/
theorem stepT_inv (A : E → E) {j : ℕ} {V : ℕ → E} {H : ℕ → ℕ → ℝ} (h : LoopInv j V H) :
    ((stepT A j V H).2.2 = true → LoopInv (j + 1) (stepT A j V H).1 (stepT A j V H).2.1) ∧
      ((stepT A j V H).2.2 = false → LoopPost j (stepT A j V H).1 (stepT A j V H).2.1) := by
  have hH : ∀ a b, j < b → (stepT A j V H).2.1 a b = 0 := by
    intro a b hb
    rw [stepT_snd_fst]
    simp only [setEntry]
    rw [if_neg' (fun hh => by omega), mgsT_snd_of_ne j V _ H (by omega)]
    exact h.2 a b (by omega)
  refine ⟨fun hc => ⟨fun i hi => ?_, fun a b hb => hH a b (by omega)⟩, fun hc => ?_⟩
  · have hne := (stepT_cont_iff A j V H).mp hc
    rw [stepT_fst, if_neg' hne, Function.update_of_ne (by omega)]
    exact h.1 i (by omega)
  · have hz : ‖(mgsT j V (A (V j)) H).1‖ = 0 := by
      by_contra hne
      have := (stepT_cont_iff A j V H).mpr hne
      rw [this] at hc
      exact absurd hc (by simp)
    refine ⟨fun i hi => ?_, hH⟩
    rw [stepT_fst, if_pos' hz]
    exact h.1 i hi

/-- The loop result has the shape of a loop stopped at its step count, from the invariant.
Proof: routine (induction on the fuel, `stepT_inv`). -/
theorem loopT_post (A : E → E) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ), LoopInv j V H →
      LoopPost (loopT A k fuel j V H).2.2 (loopT A k fuel j V H).1 (loopT A k fuel j V H).2.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro j V H h
    exact ⟨h.1, fun a b hb => h.2 a b hb.le⟩
  | succ fuel ih =>
    intro j V H h
    simp only [loopT]
    split_ifs with hj hc
    · exact ih (j + 1) _ _ ((stepT_inv A h).1 hc)
    · exact (stepT_inv A h).2 (by simpa using hc)
    · exact ⟨h.1, fun a b hb => h.2 a b hb.le⟩

/-- The loop never counts more than `k` steps, from `j ≤ k`.
Proof: routine (induction on the fuel). -/
theorem loopT_steps_le (A : E → E) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ), j ≤ k → (loopT A k fuel j V H).2.2 ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro j V H h; exact h
  | succ fuel ih =>
    intro j V H h
    simp only [loopT]
    split_ifs with hj hc
    · exact ih (j + 1) _ _ hj
    · exact h
    · exact h

/-- The loop never changes the vector `v₀`.
Proof: routine (induction on the fuel: a step sets row `j + 1 ≠ 0`). -/
theorem loopT_apply_zero (A : E → E) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ), (loopT A k fuel j V H).1 0 = V 0 := by
  intro fuel
  induction fuel with
  | zero => intro j V H; rfl
  | succ fuel ih =>
    intro j V H
    simp only [loopT]
    split_ifs with hj hc
    · rw [ih, stepT_fst]
      split_ifs
      · rfl
      · exact Function.update_of_ne (by omega) _ _
    · rw [stepT_fst]
      split_ifs
      · rfl
      · exact Function.update_of_ne (by omega) _ _
    · rfl

/-- If the loop stopped at `s < k` with the fuel and the index adding to `k`, it stopped at a
breakdown: `H[s + 1, s] = 0`.
Proof: routine (induction on the fuel: the fuel never runs out before `k`; a stop before it is a
step with `‖w‖ = 0`, written at `(s + 1, s)`). -/
theorem loopT_breakdown (A : E → E) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ), j + fuel = k →
      (loopT A k fuel j V H).2.2 < k →
        (loopT A k fuel j V H).2.1 ((loopT A k fuel j V H).2.2 + 1) (loopT A k fuel j V H).2.2 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro j V H hk hs; simp only [loopT] at hs; omega
  | succ fuel ih =>
    intro j V H hk hs
    simp only [loopT] at hs ⊢
    have hj : j < k := by omega
    simp only [hj, ite_true] at hs ⊢
    split_ifs at hs ⊢ with hc
    · exact ih (j + 1) _ _ (by omega) hs
    · rw [stepT_snd_fst]
      have hz : ‖(mgsT j V (A (V j)) H).1‖ = 0 := by
        by_contra hne
        exact hc ((stepT_cont_iff A j V H).mpr hne)
      simp [setEntry, hz]

/-! ### The process -/

/-- The case `b = 0`: the zero result with `steps = 0`.
Proof: routine (`norm_zero`, the test is true). -/
theorem arnoldiT_zero (A : E → E) (k : ℕ) :
    arnoldiT A 0 k = { basis := fun _ => 0, h := 0, steps := 0 } := by
  simp [arnoldiT]

/-- The number of steps is at most `k`.
Proof: routine (`loopT_steps_le`). -/
theorem arnoldiT_steps_le (A : E → E) (b : E) (k : ℕ) : (arnoldiT A b k).steps ≤ k := by
  simp only [arnoldiT]
  split_ifs with h
  · exact Nat.zero_le _
  · exact loopT_steps_le A k k 0 _ _ (Nat.zero_le _)

/-- The vectors after `steps` are zero.
Proof: routine (`loopT_post` from the initial state, whose vectors after `0` and whose storage
are zero). -/
theorem arnoldiT_basis_zero (A : E → E) (b : E) (k : ℕ) (i : Fin (k + 1))
    (hi : (arnoldiT A b k).steps < i) : (arnoldiT A b k).basis i = 0 := by
  simp only [arnoldiT] at hi ⊢
  split_ifs at hi ⊢ with h
  · rfl
  · have hinv : LoopInv 0 (Function.update (fun _ => (0 : E)) 0 ((1 / ‖b‖) • b))
        (fun _ _ => (0 : ℝ)) := by
      refine ⟨fun i hi => ?_, fun a b _ => rfl⟩
      simp [Function.update_of_ne (Nat.pos_iff_ne_zero.mp hi)]
    exact (loopT_post A k k 0 _ _ hinv).1 i hi

/-- The columns after `steps` are zero.
Proof: routine (`loopT_post`, as for `arnoldiT_basis_zero`). -/
theorem arnoldiT_h_zero (A : E → E) (b : E) (k : ℕ) (i : Fin (k + 1)) (j : Fin k)
    (hj : (arnoldiT A b k).steps < j) : (arnoldiT A b k).h i j = 0 := by
  simp only [arnoldiT] at hj ⊢
  split_ifs at hj ⊢ with h
  · rfl
  · have hinv : LoopInv 0 (Function.update (fun _ => (0 : E)) 0 ((1 / ‖b‖) • b))
        (fun _ _ => (0 : ℝ)) := by
      refine ⟨fun i hi => ?_, fun a b _ => rfl⟩
      simp [Function.update_of_ne (Nat.pos_iff_ne_zero.mp hi)]
    exact (loopT_post A k k 0 _ _ hinv).2 i j hj

/-- For `b ≠ 0` the first vector is `v₀ = (1 / ‖b‖) • b`.
Proof: routine (`loopT_apply_zero`). -/
theorem arnoldiT_basis_zero_eq (A : E → E) {b : E} (hb : b ≠ 0) (k : ℕ) :
    (arnoldiT A b k).basis 0 = (1 / ‖b‖) • b := by
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  simp only [arnoldiT]
  rw [if_neg' hn]
  show (loopT A k k 0 _ _).1 0 = _
  rw [loopT_apply_zero]
  simp

/-- A recurrence that stopped before `k` steps broke down: `steps < k` gives
`h[steps + 1, steps] = 0` (also for `b = 0`).
Proof: routine (`loopT_breakdown` from `j = 0`, fuel `k`). -/
theorem arnoldiT_h_breakdown (A : E → E) (b : E) (k : ℕ) (hs : (arnoldiT A b k).steps < k) :
    (arnoldiT A b k).h ⟨(arnoldiT A b k).steps + 1, by omega⟩ ⟨(arnoldiT A b k).steps, hs⟩ = 0 := by
  simp only [arnoldiT] at hs ⊢
  split_ifs at hs ⊢ with h
  · rfl
  · exact loopT_breakdown A k k 0 _ _ (by omega) hs

end SciLeanReborn.Theory.LinearAlgebra.Krylov
