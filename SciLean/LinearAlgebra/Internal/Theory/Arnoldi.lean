/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Krylov
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Theory: the Arnoldi process as a recurrence

Mathlib only: no NumLean, no `Impl`. The functions of `Impl.LinearAlgebra.Arnoldi` (`mgs`, `step`,
`loop`, `arnoldi`) mirrored on an abstract real inner product space `E` with an operator
`A : E → E`, one definition per Impl function and formula by formula (`inner ℝ`, `-`, `•`, `‖·‖`
and `1 / β` exactly where the Impl has `Tensor.dot`, `-`, `•`, `‖·‖₂` and `1 / β`; the exact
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
`w₀ - Σ hᵢⱼ vᵢ`, orthogonal to every `vᵢ`), `mgsT_fst_congr` (so the vector part does not
depend on the storage) and `mgsT_snd_of_ne` (only column `j` is written); the bookkeeping of
the recurrence: `arnoldiT_steps_le`, `arnoldiT_basis_zero`, `arnoldiT_h_zero` (vectors after
`steps` and columns after `steps` are zero), `arnoldiT_zero` (the case `b = 0`),
`arnoldiT_basis_zero_eq` (`v₀ = b / ‖b‖`), `arnoldiT_h_breakdown` (`steps < k` gives
`h[steps + 1, steps] = 0`).

The Arnoldi invariant `ArnoldiInv A j V H` (orthonormal `v₀, …, vⱼ`, zero vectors after `j` and
zero columns from `j` on, the relation `A v_c = Σ_{i ≤ c + 1} H i c • vᵢ` for `c < j`, upper
Hessenberg storage, positive subdiagonal for `c < j`) is carried through the loop
(`arnoldiInv_init`, `stepT_arnoldiInv`) to the shape `ArnoldiPost` of the result
(`stepT_arnoldiPost` at a breakdown, `loopT_arnoldiPost`, `arnoldiT_post`). It gives the facts behind
the base theorems: `arnoldiT_orthonormal` (for `b ≠ 0`; no hypothesis on `A`),
`arnoldiT_relation` (for a linear `A`, every column `j < k`, also at and after a breakdown and
for `b = 0`), `arnoldiT_hessenberg` and `arnoldiT_subdiag_pos`.

With the Krylov lemmas (`Theory/Krylov.lean`) the vectors span the Krylov spaces:
`ArnoldiPost.span_eq_krylov` (on `ℕ`-indexed storage) and `arnoldiT_span`
(`span {v₀, …, vⱼ} = K_{j+1}(A, b)` for `j ≤ steps`, for every `b`: `b = 0` gives `⊥` on both
sides), and a breakdown gives an invariant Krylov space: `arnoldiT_invariant` (`steps < k`,
`b ≠ 0`: `A` maps `K_{steps+1}(A, b)` into itself).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Krylov

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessenberg storage after writing `x` at the entry `(i, j)`: the mirror of
`h.set (Arnoldi.flatIdx (k + 1) k i j _ _) x`.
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

/-- For orthonormal `v₀, …, vⱼ` the vector part of `mgsT` does not depend on the storage.
Proof: routine (`mgsT_eq` for both storages). -/
theorem mgsT_fst_congr (hV : OrthoUpTo j V) (w₀ : E) (H H' : ℕ → ℕ → ℝ) :
    (mgsT j V w₀ H).1 = (mgsT j V w₀ H').1 := by
  rw [(mgsT_eq hV w₀ H).1, (mgsT_eq hV w₀ H').1]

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

/-! ### The Arnoldi invariant -/

/-- The Gram–Schmidt storage, entry by entry, for orthonormal `v₀, …, vⱼ`: column `j` holds
`⟪vₐ, w₀⟫` in the rows `a ≤ j`, and every other entry is unchanged.
Proof: routine (`mgsFold_snd` at `n = j + 1`). -/
theorem mgsT_snd (hV : OrthoUpTo j V) (w₀ : E) (H : ℕ → ℕ → ℝ) (a b : ℕ) :
    (mgsT j V w₀ H).2 a b = if a < j + 1 ∧ b = j then inner ℝ (V a) w₀ else H a b :=
  mgsFold_snd hV w₀ H (j + 1) le_rfl a b

/-- The invariant of the Arnoldi loop at the start of step `j` (the vectors `v₀, …, vⱼ` are set and
the columns `0, …, j - 1` are written): `v₀, …, vⱼ` are orthonormal, the vectors after `j` and the
columns from `j` on are zero, the Arnoldi relation `A v_c = Σ_{i ≤ c + 1} H i c • vᵢ` holds for
`c < j`, the storage is upper Hessenberg and the subdiagonal entries `H (c + 1) c` with `c < j`
are positive.
Proof: not applicable (definition). -/
structure ArnoldiInv (A : E → E) (j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) : Prop where
  /-- `v₀, …, vⱼ` are orthonormal. -/
  ortho : OrthoUpTo j V
  /-- The vectors after `j` are zero. -/
  vec_zero : ∀ i, j < i → V i = 0
  /-- The columns from `j` on are zero. -/
  col_zero : ∀ a b, j ≤ b → H a b = 0
  /-- The Arnoldi relation for the columns `c < j`. -/
  rel : ∀ c, c < j → A (V c) = ∑ i ∈ Finset.range (c + 2), H i c • V i
  /-- The storage is upper Hessenberg. -/
  hess : ∀ a c, c + 1 < a → H a c = 0
  /-- The subdiagonal entries of the written columns are positive. -/
  subdiag : ∀ c, c < j → 0 < H (c + 1) c

/-- The shape of the result of the Arnoldi loop of dimension `k` that stopped after `s` steps:
`v₀, …, v_s` are orthonormal, the vectors and the columns after `s` are zero, the Arnoldi relation
holds for the columns `c ≤ s` with `c < k` (at a breakdown also for `c = s`), the storage is upper
Hessenberg and the subdiagonal entries `H (c + 1) c` with `c < s` are positive.
Proof: not applicable (definition). -/
structure ArnoldiPost (A : E → E) (k s : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ) : Prop where
  /-- `v₀, …, v_s` are orthonormal. -/
  ortho : OrthoUpTo s V
  /-- The vectors after `s` are zero. -/
  vec_zero : ∀ i, s < i → V i = 0
  /-- The columns after `s` are zero. -/
  col_zero : ∀ a b, s < b → H a b = 0
  /-- The Arnoldi relation for the columns `c ≤ s`, `c < k`. -/
  rel : ∀ c, c ≤ s → c < k → A (V c) = ∑ i ∈ Finset.range (c + 2), H i c • V i
  /-- The storage is upper Hessenberg. -/
  hess : ∀ a c, c + 1 < a → H a c = 0
  /-- The subdiagonal entries `H (c + 1) c` with `c < s` are positive. -/
  subdiag : ∀ c, c < s → 0 < H (c + 1) c

/-- The invariant at the start: for `b ≠ 0`, `v₀ = (1 / ‖b‖) • b`, the other vectors and the
storage zero.
Proof: routine (`‖(1 / ‖b‖) • b‖ = 1`). -/
theorem arnoldiInv_init (A : E → E) {b : E} (hb : b ≠ 0) :
    ArnoldiInv A 0 (Function.update (fun _ => (0 : E)) 0 ((1 / ‖b‖) • b)) (fun _ _ => 0) := by
  refine ⟨fun a c ha hc => ?_, fun i hi => ?_, fun _ _ _ => rfl, fun c hc => absurd hc (by omega),
    fun _ _ _ => rfl, fun c hc => absurd hc (by omega)⟩
  · obtain rfl : a = 0 := by omega
    obtain rfl : c = 0 := by omega
    have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    rw [Function.update_self, if_pos' rfl, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  · simp [Function.update_of_ne (Nat.pos_iff_ne_zero.mp hi)]

/-- The storage after step `j`, entry by entry, for orthonormal `v₀, …, vⱼ`: `‖w‖` at
`(j + 1, j)`, `⟪vₐ, A vⱼ⟫` in column `j` for `a ≤ j`, and unchanged elsewhere.
Proof: routine (`stepT_snd_fst`, `mgsT_snd`). -/
theorem stepT_snd_apply (A : E → E) (hV : OrthoUpTo j V) (H : ℕ → ℕ → ℝ) (a b : ℕ) :
    (stepT A j V H).2.1 a b =
      if a = j + 1 ∧ b = j then ‖(mgsT j V (A (V j)) H).1‖
      else if a < j + 1 ∧ b = j then inner ℝ (V a) (A (V j)) else H a b := by
  rw [stepT_snd_fst]
  simp only [setEntry]
  rw [mgsT_snd hV]

/-- The storage after step `j` is upper Hessenberg and zero in the columns after `j`, from the
invariant.
Proof: routine (`stepT_snd_apply`). -/
theorem stepT_snd_shape (A : E → E) {H : ℕ → ℕ → ℝ} (h : ArnoldiInv A j V H) :
    (∀ a b, j < b → (stepT A j V H).2.1 a b = 0) ∧
      ∀ a c, c + 1 < a → (stepT A j V H).2.1 a c = 0 := by
  refine ⟨fun a b hb => ?_, fun a c hac => ?_⟩
  · rw [stepT_snd_apply A h.ortho, if_neg' (by omega), if_neg' (by omega)]
    exact h.col_zero a b (by omega)
  · rw [stepT_snd_apply A h.ortho, if_neg' (by omega), if_neg' (by omega)]
    exact h.hess a c hac

/-- The storage after step `j` agrees with the old one outside column `j`.
Proof: routine (`stepT_snd_apply`). -/
theorem stepT_snd_of_ne (A : E → E) {H : ℕ → ℕ → ℝ} (hV : OrthoUpTo j V) {a c : ℕ} (hc : c ≠ j) :
    (stepT A j V H).2.1 a c = H a c := by
  rw [stepT_snd_apply A hV, if_neg' (by omega), if_neg' (by omega)]

/-- The Arnoldi relation of column `j` after step `j`, for any new basis `V'` that agrees with `V`
on `v₀, …, vⱼ` and has `‖w‖ • v'_{j+1} = w` for the Gram–Schmidt result `w`:
`A vⱼ = Σ_{i ≤ j + 1} H' i j • v'ᵢ`.
Proof: routine (`mgsT_eq`: `A vⱼ = w + Σ_{i ≤ j} ⟪vᵢ, A vⱼ⟫ vᵢ`; `stepT_snd_apply`). -/
theorem stepT_rel (A : E → E) {H : ℕ → ℕ → ℝ} (hV : OrthoUpTo j V) (V' : ℕ → E)
    (hV' : ∀ i, i ≤ j → V' i = V i)
    (hw : ‖(mgsT j V (A (V j)) H).1‖ • V' (j + 1) = (mgsT j V (A (V j)) H).1) :
    A (V j) = ∑ i ∈ Finset.range (j + 2), (stepT A j V H).2.1 i j • V' i := by
  rw [Finset.sum_range_succ, stepT_snd_apply A hV, if_pos' ⟨rfl, rfl⟩, hw,
    (mgsT_eq hV (A (V j)) H).1]
  have : ∀ i ∈ Finset.range (j + 1), (stepT A j V H).2.1 i j • V' i =
      inner ℝ (V i) (A (V j)) • V i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [stepT_snd_apply A hV, if_neg' (by omega), if_pos' ⟨hi', rfl⟩, hV' i (by omega)]
  rw [Finset.sum_congr rfl this]
  abel

/-- A continuing step keeps the invariant: from `ArnoldiInv A j` to `ArnoldiInv A (j + 1)`.
Proof: routine (the new vector `v_{j+1} = w / ‖w‖` is a unit vector orthogonal to `v₀, …, vⱼ` by
`mgsT_inner_eq_zero`; the relation of column `j` by `stepT_rel`; the other columns unchanged). -/
theorem stepT_arnoldiInv (A : E → E) {H : ℕ → ℕ → ℝ} (h : ArnoldiInv A j V H)
    (hc : (stepT A j V H).2.2 = true) :
    ArnoldiInv A (j + 1) (stepT A j V H).1 (stepT A j V H).2.1 := by
  have hne := (stepT_cont_iff A j V H).mp hc
  have hV := h.ortho
  obtain ⟨hcol, hhess⟩ := stepT_snd_shape A h
  set w := (mgsT j V (A (V j)) H).1 with hw
  have hV' : (stepT A j V H).1 = Function.update V (j + 1) ((1 / ‖w‖) • w) := by
    rw [stepT_fst, if_neg' hne]
  have hlow : ∀ i, i ≤ j → (stepT A j V H).1 i = V i := by
    intro i hi
    rw [hV', Function.update_of_ne (by omega)]
  have hnew : (stepT A j V H).1 (j + 1) = (1 / ‖w‖) • w := by
    rw [hV', Function.update_self]
  have horth : ∀ m, m ≤ j → inner ℝ (V m) w = 0 := fun m hm => mgsT_inner_eq_zero hV _ H hm
  refine ⟨fun a c ha hc => ?_, fun i hi => ?_, fun a b hb => hcol a b (by omega),
    fun c hc => ?_, hhess, fun c hc => ?_⟩
  · rcases Nat.lt_or_ge a (j + 1) with ha' | ha' <;> rcases Nat.lt_or_ge c (j + 1) with hc' | hc'
    · rw [hlow a (by omega), hlow c (by omega)]
      exact hV a c (by omega) (by omega)
    · obtain rfl : c = j + 1 := by omega
      rw [hlow a (by omega), hnew, real_inner_smul_right, horth a (by omega), mul_zero,
        if_neg' (by omega)]
    · obtain rfl : a = j + 1 := by omega
      rw [hlow c (by omega), hnew, real_inner_smul_left, real_inner_comm, horth c (by omega),
        mul_zero, if_neg' (by omega)]
    · obtain rfl : a = j + 1 := by omega
      obtain rfl : c = j + 1 := by omega
      rw [hnew, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        if_pos' rfl]
      field_simp
  · rw [hV', Function.update_of_ne (by omega)]
    exact h.vec_zero i (by omega)
  · rcases Nat.lt_or_ge c j with hcj | hcj
    · rw [hlow c (by omega), h.rel c hcj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [stepT_snd_of_ne A hV (by omega), hlow i (by omega)]
    · obtain rfl : c = j := by omega
      rw [hlow c le_rfl]
      refine stepT_rel A hV _ hlow ?_
      rw [hnew, smul_smul, mul_one_div_cancel hne, one_smul]
  · rcases Nat.lt_or_ge c j with hcj | hcj
    · rw [stepT_snd_of_ne A hV (by omega)]
      exact h.subdiag c hcj
    · obtain rfl : c = j := by omega
      rw [stepT_snd_apply A hV, if_pos' ⟨rfl, rfl⟩]
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)

/-- A breakdown step ends the loop with the shape `ArnoldiPost A k j`: the basis is unchanged, the
Gram–Schmidt result is `w = 0`, so the relation of column `j` holds with `H (j + 1) j = 0`.
Proof: routine (`stepT_rel` with `w = 0`; the other columns unchanged). -/
theorem stepT_arnoldiPost (A : E → E) (k : ℕ) {H : ℕ → ℕ → ℝ} (h : ArnoldiInv A j V H)
    (hc : (stepT A j V H).2.2 = false) :
    ArnoldiPost A k j (stepT A j V H).1 (stepT A j V H).2.1 := by
  have hz : ‖(mgsT j V (A (V j)) H).1‖ = 0 := by
    by_contra hne
    have := (stepT_cont_iff A j V H).mpr hne
    rw [this] at hc
    exact absurd hc (by simp)
  have hV := h.ortho
  obtain ⟨hcol, hhess⟩ := stepT_snd_shape A h
  have hV' : (stepT A j V H).1 = V := by rw [stepT_fst, if_pos' hz]
  refine ⟨?_, ?_, hcol, fun c hc _ => ?_, hhess, fun c hc => ?_⟩
  · rw [hV']; exact hV
  · rw [hV']; exact h.vec_zero
  · rw [hV']
    rcases Nat.lt_or_ge c j with hcj | hcj
    · rw [h.rel c hcj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [stepT_snd_of_ne A hV (by omega)]
    · obtain rfl : c = j := by omega
      refine stepT_rel A hV V (fun _ _ => rfl) ?_
      rw [hz, zero_smul, eq_comm, ← norm_eq_zero, hz]
  · rw [stepT_snd_of_ne A hV (by omega)]
    exact h.subdiag c hc

/-- The invariant at `j ≥ k` gives the shape of a loop stopped after `j` steps.
Proof: routine (the relation for `c < k ≤ j`). -/
theorem ArnoldiInv.post (A : E → E) {k : ℕ} {H : ℕ → ℕ → ℝ} (h : ArnoldiInv A j V H)
    (hk : k ≤ j) : ArnoldiPost A k j V H :=
  ⟨h.ortho, h.vec_zero, fun a b hb => h.col_zero a b hb.le, fun c _ hc => h.rel c (by omega),
    h.hess, h.subdiag⟩

/-- The Arnoldi loop keeps the invariant: from `ArnoldiInv A j` with `k ≤ j + fuel` the result has
the shape `ArnoldiPost A k` at its step count.
Proof: routine (induction on the fuel: `stepT_arnoldiInv` on a continuing step,
`stepT_arnoldiPost` on a breakdown, `ArnoldiInv.post` when the loop ends at `j ≥ k`). -/
theorem loopT_arnoldiPost (A : E → E) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ), k ≤ j + fuel → ArnoldiInv A j V H →
      ArnoldiPost A k (loopT A k fuel j V H).2.2 (loopT A k fuel j V H).1
        (loopT A k fuel j V H).2.1 := by
  intro fuel
  induction fuel with
  | zero => intro j V H hk h; exact h.post A (by omega)
  | succ fuel ih =>
    intro j V H hk h
    simp only [loopT]
    split_ifs with hj hc
    · exact ih (j + 1) _ _ (by omega) (stepT_arnoldiInv A h hc)
    · exact stepT_arnoldiPost A k h (by simpa using hc)
    · exact h.post A (by omega)

/-- For `b ≠ 0`, the result of the process has the shape `ArnoldiPost A k steps` (as functions
on `ℕ`, before the restriction to `Fin`).
Proof: routine (`arnoldiInv_init`, `loopT_arnoldiPost`). -/
theorem arnoldiT_post (A : E → E) {b : E} (hb : b ≠ 0) (k : ℕ) :
    ∃ (V : ℕ → E) (H : ℕ → ℕ → ℝ), ArnoldiPost A k (arnoldiT A b k).steps V H ∧
      (∀ i : Fin (k + 1), (arnoldiT A b k).basis i = V i) ∧
      ∀ (i : Fin (k + 1)) (j : Fin k), (arnoldiT A b k).h i j = H i j := by
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  simp only [arnoldiT, if_neg' hn]
  exact ⟨_, _, loopT_arnoldiPost A k k 0 _ _ (by omega) (arnoldiInv_init A hb),
    fun _ => rfl, fun _ _ => rfl⟩

/-! ### The Arnoldi invariant of the process -/

/-- Orthonormality: for `b ≠ 0`, `steps ≤ k`, the vectors `v₀, …, v_steps` are orthonormal, and
the vectors after `steps` are zero. No hypothesis on `A`.
Proof: routine (`arnoldiT_post`, `orthonormal_iff_ite`; `arnoldiT_steps_le`,
`arnoldiT_basis_zero`). -/
theorem arnoldiT_orthonormal (A : E → E) {b : E} (hb : b ≠ 0) (k : ℕ) :
    (arnoldiT A b k).steps ≤ k ∧
      Orthonormal ℝ (fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (arnoldiT A b k).steps} =>
        (arnoldiT A b k).basis j) ∧
      ∀ j : Fin (k + 1), (arnoldiT A b k).steps < (j : ℕ) → (arnoldiT A b k).basis j = 0 := by
  refine ⟨arnoldiT_steps_le A b k, ?_, arnoldiT_basis_zero A b k⟩
  obtain ⟨V, H, hp, hV, -⟩ := arnoldiT_post A hb k
  rw [orthonormal_iff_ite]
  intro x y
  rw [hV, hV, hp.ortho x.1 y.1 x.2 y.2]
  congr 1
  apply propext
  constructor
  · intro hxy; exact Subtype.ext (Fin.ext hxy)
  · intro hxy; rw [hxy]

/-- Upper Hessenberg: `h i j = 0` for `i > j + 1`. No hypothesis on `A` or `b`.
Proof: routine (`arnoldiT_post`; `b = 0` gives the zero matrix). -/
theorem arnoldiT_hessenberg (A : E → E) (b : E) (k : ℕ) (i : Fin (k + 1)) (j : Fin k)
    (hij : (j : ℕ) + 1 < i) : (arnoldiT A b k).h i j = 0 := by
  by_cases hb : b = 0
  · subst hb; simp [arnoldiT_zero]
  · obtain ⟨V, H, hp, -, hH⟩ := arnoldiT_post A hb k
    rw [hH]
    exact hp.hess i j hij

/-- The subdiagonal is positive before the breakdown: `0 < h (j + 1) j` for `j < steps`.
Proof: routine (`arnoldiT_post`; `b = 0` has `steps = 0`). -/
theorem arnoldiT_subdiag_pos (A : E → E) (b : E) (k : ℕ) (j : Fin k)
    (hj : (j : ℕ) < (arnoldiT A b k).steps) : 0 < (arnoldiT A b k).h j.succ j := by
  by_cases hb : b = 0
  · subst hb; simp [arnoldiT_zero] at hj
  · obtain ⟨V, H, hp, -, hH⟩ := arnoldiT_post A hb k
    rw [hH]
    exact hp.subdiag j hj

/-- The Arnoldi relation `A Vₖ = Vₖ₊₁ H̄ₖ`, column by column, for a linear `A`: for every `j < k`,
`A vⱼ = Σᵢ hᵢⱼ • vᵢ`. It holds at a breakdown too: at `j = steps` because
`h (steps + 1) steps = 0` (`arnoldiT_h_breakdown`), and for `j > steps` because `vⱼ = 0` and
column `j` is zero; and for `b = 0`, where everything is zero.
Proof: routine (`arnoldiT_post`: the relation as a sum over `i ≤ j + 1`, extended to `Fin (k + 1)`
by the Hessenberg zeros; `map_zero` for the columns after `steps`). -/
theorem arnoldiT_relation (A : E →ₗ[ℝ] E) (b : E) (k : ℕ) (j : Fin k) :
    A ((arnoldiT A b k).basis j.castSucc) =
      ∑ i : Fin (k + 1), (arnoldiT A b k).h i j • (arnoldiT A b k).basis i := by
  by_cases hb : b = 0
  · subst hb; simp [arnoldiT_zero]
  obtain ⟨V, H, hp, hV, hH⟩ := arnoldiT_post A hb k
  have hsum : ∑ i : Fin (k + 1), (arnoldiT A b k).h i j • (arnoldiT A b k).basis i =
      ∑ i ∈ Finset.range (k + 1), H i j • V i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => H i j • V i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hH, hV]
  rw [hsum, hV]
  by_cases hjs : (j : ℕ) ≤ (arnoldiT A b k).steps
  · rw [Fin.val_castSucc, hp.rel j hjs j.2]
    have hjk : (j : ℕ) + 2 ≤ k + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hjk]
    have : ∑ i ∈ Finset.Ico ((j : ℕ) + 2) (k + 1), H i j • V i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hp.hess i j (by have := (Finset.mem_Ico.mp hi).1; omega), zero_smul]
    rw [this, add_zero]
  · push Not at hjs
    rw [Fin.val_castSucc, hp.vec_zero j hjs, map_zero]
    exact (Finset.sum_eq_zero fun i _ => by rw [hp.col_zero i j hjs, zero_smul]).symm

/-! ### The Arnoldi vectors span the Krylov spaces -/

open SciLean.LinearAlgebra (krylov krylov_zero krylov_succ krylov_mono mem_krylov_iterate
  map_mem_krylov_succ)

/-- After the loop, `A vᶜ` lies in the span of `v₀, …, v_{c+1}`, for `c ≤ s`, `c < k`.
Proof: routine (the Arnoldi relation is a sum of multiples of `vᵢ`, `i ≤ c + 1`). -/
theorem ArnoldiPost.apply_mem {A : E → E} {k s : ℕ} {V : ℕ → E} {H : ℕ → ℕ → ℝ}
    (hp : ArnoldiPost A k s V H) {c : ℕ} (hc : c ≤ s) (hck : c < k) :
    A (V c) ∈ Submodule.span ℝ (V '' Set.Iic (c + 1)) := by
  rw [hp.rel c hc hck]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
  have := Finset.mem_range.mp hi
  exact Set.mem_Iic.mpr (by omega)

/-- After the loop, the vectors after `s` are zero, so `span {v₀, …, v_m} ≤ span {v₀, …, v_s}`
for `s ≤ m`.
Proof: routine (`Submodule.span_le`; a vector with index above `s` is `0`). -/
theorem ArnoldiPost.span_Iic_le {A : E → E} {k s : ℕ} {V : ℕ → E} {H : ℕ → ℕ → ℝ}
    (hp : ArnoldiPost A k s V H) {m : ℕ} :
    Submodule.span ℝ (V '' Set.Iic m) ≤ Submodule.span ℝ (V '' Set.Iic s) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  by_cases his : i ≤ s
  · exact Submodule.subset_span ⟨i, his, rfl⟩
  · rw [hp.vec_zero i (by omega)]
    exact Submodule.zero_mem _

/-- The Arnoldi vectors span the Krylov spaces, on `ℕ`-indexed storage: for a linear `A`, `b ≠ 0`,
`v₀ = b / ‖b‖` and the shape `ArnoldiPost A k s`, `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for
`j ≤ s`.
Proof: routine (induction on `j`: `H (j + 1) j • vⱼ₊₁ = A vⱼ - Σ_{i ≤ j} H i j • vᵢ` with
`H (j + 1) j > 0` gives `vⱼ₊₁ ∈ K_{j+2}` by `map_mem_krylov_succ`; conversely `A Kⱼ₊₁ ⊆
span {v₀, …, vⱼ₊₁}` by the relation, and `krylov_succ`). -/
theorem ArnoldiPost.span_eq_krylov (A : E →ₗ[ℝ] E) {b : E} (hb : b ≠ 0) {k s : ℕ} {V : ℕ → E}
    {H : ℕ → ℕ → ℝ} (hp : ArnoldiPost (A : E → E) k s V H) (hsk : s ≤ k)
    (hV0 : V 0 = (1 / ‖b‖) • b) :
    ∀ j, j ≤ s → Submodule.span ℝ (V '' Set.Iic j) = krylov (A : E → E) b (j + 1) := by
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  intro j
  induction j with
  | zero =>
    intro _
    have himg : V '' Set.Iic 0 = {V 0} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain rfl : i = 0 := Nat.le_zero.mp hi
        rfl
      · rintro rfl
        exact ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩
    rw [himg, krylov_succ, krylov_zero, bot_sup_eq, hV0, Function.iterate_zero, id_eq]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by simpa using hn)) b
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hjk : j < k := by omega
    have hjs : j < s := by omega
    have hpos : 0 < H (j + 1) j := hp.subdiag j hjs
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      by_cases hij : i ≤ j
      · have : V i ∈ Submodule.span ℝ (V '' Set.Iic j) := Submodule.subset_span ⟨i, hij, rfl⟩
        rw [ih'] at this
        exact krylov_mono (Nat.le_succ _) this
      · obtain rfl : i = j + 1 := by have := Set.mem_Iic.mp hi; omega
        have hVj : V j ∈ krylov (A : E → E) b (j + 1) := by
          rw [← ih']; exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
        have hA : A (V j) ∈ krylov (A : E → E) b (j + 2) := map_mem_krylov_succ A b hVj
        have hsum : ∑ i ∈ Finset.range (j + 1), H i j • V i ∈ krylov (A : E → E) b (j + 2) := by
          refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
          have hi' := Finset.mem_range.mp hi
          have : V i ∈ Submodule.span ℝ (V '' Set.Iic j) :=
            Submodule.subset_span ⟨i, Set.mem_Iic.mpr (by omega), rfl⟩
          rw [ih'] at this
          exact krylov_mono (Nat.le_succ _) this
        have hrel := hp.rel j (by omega) hjk
        rw [Finset.sum_range_succ] at hrel
        have hy : H (j + 1) j • V (j + 1) ∈ krylov (A : E → E) b (j + 2) := by
          have : H (j + 1) j • V (j + 1) =
              A (V j) - ∑ i ∈ Finset.range (j + 1), H i j • V i := by
            rw [hrel]; abel
          rw [this]
          exact Submodule.sub_mem _ hA hsum
        have hv : V (j + 1) = (H (j + 1) j)⁻¹ • (H (j + 1) j • V (j + 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [hv]
        exact Submodule.smul_mem _ _ hy
    · rw [krylov_succ]
      refine sup_le ?_ ?_
      · rw [← ih']
        exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ _)))
      · refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
        rw [Function.iterate_succ_apply']
        have hx : A^[j] b ∈ Submodule.span ℝ (V '' Set.Iic j) := by
          rw [ih']; exact mem_krylov_iterate (Nat.lt_succ_self j)
        have hmap : (Submodule.span ℝ (V '' Set.Iic j)).map A ≤
            Submodule.span ℝ (V '' Set.Iic (j + 1)) := by
          refine (Submodule.map_span_le A _ _).mpr ?_
          rintro _ ⟨i, hi, rfl⟩
          have hi' : i ≤ j := Set.mem_Iic.mp hi
          have := hp.apply_mem (A := (A : E → E)) (by omega) (by omega : i < k)
          exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (by omega))) this
        exact hmap (Submodule.mem_map_of_mem hx)

/-- `v₀ = b / ‖b‖` in `ℕ`-indexed storage, for the process result.
Proof: routine (`arnoldiT_basis_zero_eq`). -/
theorem arnoldiT_post_zero (A : E → E) {b : E} (hb : b ≠ 0) (k : ℕ) {V : ℕ → E}
    (hV : ∀ i : Fin (k + 1), (arnoldiT A b k).basis i = V i) : V 0 = (1 / ‖b‖) • b := by
  have := hV 0
  rw [arnoldiT_basis_zero_eq A hb k] at this
  simpa using this.symm

/-- **The Arnoldi vectors span the Krylov spaces**: for a linear `A` and every `b` (the case `b = 0`
has all vectors zero and `steps = 0`), `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for `j ≤ steps`.
Proof: routine (`ArnoldiPost.span_eq_krylov` from `arnoldiT_post`; for `b = 0` both sides are
`⊥`). -/
theorem arnoldiT_span (A : E →ₗ[ℝ] E) (b : E) (k : ℕ) (j : Fin (k + 1))
    (hj : (j : ℕ) ≤ (arnoldiT A b k).steps) :
    Submodule.span ℝ ((arnoldiT A b k).basis '' Set.Iic j) =
      krylov (A : E → E) b ((j : ℕ) + 1) := by
  by_cases hb : b = 0
  · subst hb
    have hbot : krylov (A : E → E) 0 ((j : ℕ) + 1) = ⊥ := by
      have hst : (arnoldiT (A : E → E) 0 k).steps = 0 := by rw [arnoldiT_zero]
      have hj0 : (j : ℕ) = 0 := by omega
      rw [hj0, zero_add, krylov_succ, krylov_zero, bot_sup_eq, Function.iterate_zero, id_eq,
        Submodule.span_zero_singleton]
    rw [hbot]
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨i, _, rfl⟩
    simp [arnoldiT_zero]
  · obtain ⟨V, H, hp, hV, -⟩ := arnoldiT_post (A : E → E) hb k
    have himg : (arnoldiT A b k).basis '' Set.Iic j = V '' Set.Iic (j : ℕ) := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, Fin.le_def.mp (Set.mem_Iic.mp hi), (hV i).symm⟩
      · rintro ⟨n, hn, rfl⟩
        have hn' : n < k + 1 := lt_of_le_of_lt (Set.mem_Iic.mp hn) j.2
        exact ⟨⟨n, hn'⟩, Fin.le_def.mpr (Set.mem_Iic.mp hn), hV ⟨n, hn'⟩⟩
    rw [himg]
    exact hp.span_eq_krylov A hb (arnoldiT_steps_le (A : E → E) b k)
      (arnoldiT_post_zero (A : E → E) hb k hV) j hj

/-- **A breakdown gives an invariant Krylov space**: for a linear `A`, `b ≠ 0` and `steps < k`,
`A` maps `K_{steps+1}(A, b)` into itself.
Proof: routine (`K_{steps+1} = span {v₀, …, v_steps}` by `ArnoldiPost.span_eq_krylov`; by the
relation `A vᵢ ∈ span {v₀, …, v_{i+1}}` and `v_{steps+1} = 0`, so `A` maps the span into
itself; `Submodule.map_span_le`). -/
theorem arnoldiT_invariant (A : E →ₗ[ℝ] E) {b : E} (hb : b ≠ 0) (k : ℕ)
    (hs : (arnoldiT A b k).steps < k) :
    ∀ x ∈ krylov (A : E → E) b ((arnoldiT A b k).steps + 1),
      A x ∈ krylov (A : E → E) b ((arnoldiT A b k).steps + 1) := by
  obtain ⟨V, H, hp, hV, -⟩ := arnoldiT_post (A : E → E) hb k
  set s := (arnoldiT A b k).steps with hsdef
  have hspan := hp.span_eq_krylov A hb (arnoldiT_steps_le (A : E → E) b k)
    (arnoldiT_post_zero (A : E → E) hb k hV) s le_rfl
  rw [← hspan]
  intro x hx
  have hmap : (Submodule.span ℝ (V '' Set.Iic s)).map A ≤ Submodule.span ℝ (V '' Set.Iic s) := by
    refine (Submodule.map_span_le A _ _).mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i ≤ s := Set.mem_Iic.mp hi
    have h1 := hp.apply_mem (A := (A : E → E)) hi' (by omega : i < k)
    by_cases hlt : i + 1 ≤ s
    · exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hlt)) h1
    · exact hp.span_Iic_le h1
  exact hmap (Submodule.mem_map_of_mem hx)

end SciLean.Theory.LinearAlgebra.Krylov
