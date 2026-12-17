/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Arnoldi
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Theory: the Lanczos recurrence as Arnoldi for symmetric operators

Mathlib only: no NumLean, no `Impl`. The functions of `Impl.LinearAlgebra.Lanczos` (`step`, `loop`,
`coeffsLoop`, `lanczos`, `lanczosCoeffs`) mirrored on an abstract real inner product space `E`
with an operator `A : E → E`, formula by formula (`inner ℝ`, `-`, `•`, `‖·‖` and `1 / β` where the
Impl has `Tensor.dot`, `-`, `•`, `‖·‖₂` and `1 / β`; the exact tests `req β 0` are `β = 0`).
The storage is a basis `V : ℕ → E` and the coefficients `α β : ℕ → ℝ`, written by
`Function.update`; `lanczosT` and `lanczosCoeffsT` return them restricted to `Fin`.

* `lanczosStepT A vPrev v βPrev` is one step: `w = A v - βPrev vPrev`, `α = ⟪v, w⟫`,
  `w ← w - α v`, `β = ‖w‖`, and `(α, β, w, false)` if `β = 0`, `(α, β, w / β, true)` otherwise.
* `lanczosLoopT` (with the basis) and `lanczosCoeffsLoopT` (storage-free) are the two loops,
  `lanczosT` and `lanczosCoeffsT` the processes.

Facts: `lanczosCoeffsT_eq` (the storage-free recurrence gives the coefficients of `lanczosT`, for
every `A`; `lanczosCoeffsLoopT_eq` by induction) and, for a symmetric linear `A`,
`lanczosT_eq_arnoldiT`: the same `steps` and vectors as `arnoldiT`, `αⱼ = hⱼⱼ`, `βⱼ = hⱼ₊₁ⱼ`,
and the square block of `H̄ₖ` symmetric and tridiagonal. The proof runs the two loops together
(`lanczosLoopT_eq`): along the Arnoldi invariant, `⟪vᵢ, A vⱼ⟫ = ⟪A vᵢ, vⱼ⟫` is `0` for
`i + 1 < j` and `h_{j, j-1}` for `i = j - 1` (`ArnoldiInv.inner_apply_lt`), so the Gram–Schmidt
result of `stepT` is the three-term `w` (`lanczosStepT_eq`). The symmetry of the block is
`hᵢⱼ = ⟪vᵢ, A vⱼ⟫` (`ArnoldiPost.inner_apply`) on `i, j ≤ steps`, and zeros elsewhere
(`arnoldiT_symm`, `arnoldiT_tridiag`).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mirror of `Impl.LinearAlgebra.Lanczos.step`: from `(vⱼ₋₁, vⱼ, βⱼ₋₁)`,
`w = A vⱼ - βⱼ₋₁ vⱼ₋₁`, `αⱼ = ⟪vⱼ, w⟫`, `w ← w - αⱼ vⱼ`, `βⱼ = ‖w‖`; returns
`(αⱼ, βⱼ, w, false)` if `βⱼ = 0` and `(αⱼ, βⱼ, (1 / βⱼ) • w, true)` otherwise.
Proof: not applicable (definition). -/
noncomputable def lanczosStepT (A : E → E) (vPrev v : E) (betaPrev : ℝ) : ℝ × ℝ × E × Bool :=
  let w : E := A v - betaPrev • vPrev
  let alpha : ℝ := inner ℝ v w
  let w : E := w - alpha • v
  let beta : ℝ := ‖w‖
  if beta = 0 then (alpha, beta, w, false) else (alpha, beta, (1 / beta) • w, true)

/-- The mirror of `Impl.LinearAlgebra.Lanczos.loop`: the loop with the basis `V` and the
coefficients `α`, `β`, with `fuel` steps left (`lanczosStepT` is applied only while `j < k`);
`vⱼ₋₁` and `βⱼ₋₁` are read from `V` and `β` (`0` for `j = 0`). Returns the basis, `α`, `β` and the
number of steps that produced a new vector.
Proof: not applicable (definition). -/
noncomputable def lanczosLoopT (A : E → E) (k : ℕ) :
    (fuel j : ℕ) → (ℕ → E) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → E) × (ℕ → ℝ) × (ℕ → ℝ) × ℕ
  | 0, j, V, α, β => (V, α, β, j)
  | fuel + 1, j, V, α, β =>
    if j < k then
      let v : E := V j
      let vPrev : E := if 0 < j then V (j - 1) else 0
      let betaPrev : ℝ := if 0 < j then β (j - 1) else 0
      let r := lanczosStepT A vPrev v betaPrev
      let α' := Function.update α j r.1
      let β' := Function.update β j r.2.1
      if r.2.2.2 then lanczosLoopT A k fuel (j + 1) (Function.update V (j + 1) r.2.2.1) α' β'
      else (V, α', β', j)
    else (V, α, β, j)

/-- The mirror of `Impl.LinearAlgebra.Lanczos.coeffsLoop`: the storage-free loop, keeping only
`vⱼ₋₁`, `vⱼ`, `βⱼ₋₁` and the coefficients. Returns `α`, `β` and the number of steps.
Proof: not applicable (definition). -/
noncomputable def lanczosCoeffsLoopT (A : E → E) (k : ℕ) :
    (fuel j : ℕ) → E → E → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) × (ℕ → ℝ) × ℕ
  | 0, j, _, _, _, α, β => (α, β, j)
  | fuel + 1, j, vPrev, v, betaPrev, α, β =>
    if j < k then
      let r := lanczosStepT A vPrev v betaPrev
      let α' := Function.update α j r.1
      let β' := Function.update β j r.2.1
      if r.2.2.2 then lanczosCoeffsLoopT A k fuel (j + 1) v r.2.2.1 r.2.1 α' β' else (α', β', j)
    else (α, β, j)

/-- The coefficients of a Lanczos recurrence of dimension `k`, with the layout of
`LinearAlgebra.LanczosCoeffs`.
Proof: not applicable (definition). -/
structure LanczosCoeffsT (k : ℕ) where
  /-- The diagonal `αⱼ`. -/
  alpha : Fin k → ℝ
  /-- The off-diagonal `βⱼ`. -/
  beta : Fin k → ℝ
  /-- The number of steps that produced a new vector. -/
  steps : ℕ

/-- The result of the Lanczos recurrence with the basis, with the layout of
`LinearAlgebra.Lanczos`.
Proof: not applicable (definition). -/
structure LanczosT (E : Type*) (k : ℕ) extends LanczosCoeffsT k where
  /-- The vectors `v₀, …, vₖ` (zero after `steps`). -/
  basis : Fin (k + 1) → E

/-- The mirror of `Impl.LinearAlgebra.lanczos`: `v₀ = (1 / ‖b‖) • b` and `lanczosLoopT` with `k`
steps from `j = 0` on zero storage; `b = 0` gives the zero result.
Proof: not applicable (definition). -/
noncomputable def lanczosT (A : E → E) (b : E) (k : ℕ) : LanczosT E k :=
  let nb : ℝ := ‖b‖
  if nb = 0 then { alpha := fun _ => 0, beta := fun _ => 0, steps := 0, basis := fun _ => 0 }
  else
    let r := lanczosLoopT A k k 0 (Function.update (fun _ => (0 : E)) 0 ((1 / nb) • b))
      (fun _ => 0) (fun _ => 0)
    { alpha := fun j => r.2.1 j, beta := fun j => r.2.2.1 j, steps := r.2.2.2,
      basis := fun i => r.1 i }

/-- The mirror of `Impl.LinearAlgebra.lanczosCoeffs`: `lanczosCoeffsLoopT` with `k` steps from
`v₋₁ = 0`, `v₀ = (1 / ‖b‖) • b`, `β₋₁ = 0`; `b = 0` gives the zero result.
Proof: not applicable (definition). -/
noncomputable def lanczosCoeffsT (A : E → E) (b : E) (k : ℕ) : LanczosCoeffsT k :=
  let nb : ℝ := ‖b‖
  if nb = 0 then { alpha := fun _ => 0, beta := fun _ => 0, steps := 0 }
  else
    let r := lanczosCoeffsLoopT A k k 0 0 ((1 / nb) • b) 0 (fun _ => 0) (fun _ => 0)
    { alpha := fun j => r.1 j, beta := fun j => r.2.1 j, steps := r.2.2 }

/-! ### The storage-free recurrence -/

/-- The storage-free loop computes the coefficients of the storing loop, when started from the
`vⱼ₋₁`, `vⱼ` and `βⱼ₋₁` that the storing loop reads at `j`. No hypothesis on `A`.
Proof: routine (induction on the fuel; after a continuing step the storing loop reads
`v'ⱼ = vⱼ`, `v'ⱼ₊₁ = v'` and `β'ⱼ = βⱼ`). -/
theorem lanczosCoeffsLoopT_eq (A : E → E) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (α β : ℕ → ℝ),
      lanczosCoeffsLoopT A k fuel j (if 0 < j then V (j - 1) else 0) (V j)
          (if 0 < j then β (j - 1) else 0) α β =
        ((lanczosLoopT A k fuel j V α β).2.1, (lanczosLoopT A k fuel j V α β).2.2.1,
          (lanczosLoopT A k fuel j V α β).2.2.2)
  | 0, j, V, α, β => rfl
  | fuel + 1, j, V, α, β => by
    simp only [lanczosCoeffsLoopT, lanczosLoopT]
    by_cases hj : j < k
    · simp only [hj, ↓reduceIte]
      generalize lanczosStepT A (if 0 < j then V (j - 1) else 0) (V j)
        (if 0 < j then β (j - 1) else 0) = r
      obtain ⟨a, b', v', c⟩ := r
      cases c
      · rfl
      · have := lanczosCoeffsLoopT_eq A k fuel (j + 1) (Function.update V (j + 1) v')
          (Function.update α j a) (Function.update β j b')
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Function.update_self,
          Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self j))] at this
        exact this
    · simp only [hj, ↓reduceIte]

/-- The storage-free recurrence gives the coefficients and `steps` of `lanczosT`, for every `A`.
Proof: routine (`lanczosCoeffsLoopT_eq` at `j = 0`). -/
theorem lanczosCoeffsT_eq (A : E → E) (b : E) (k : ℕ) :
    lanczosCoeffsT A b k = (lanczosT A b k).toLanczosCoeffsT := by
  simp only [lanczosCoeffsT, lanczosT]
  split_ifs with hb
  · rfl
  · have := lanczosCoeffsLoopT_eq A k k 0
      (Function.update (fun _ => (0 : E)) 0 ((1 / ‖b‖) • b)) (fun _ => 0) (fun _ => 0)
    simp only [lt_irrefl, ↓reduceIte, Function.update_self] at this
    rw [this]

/-! ### Symmetric operators: Lanczos is Arnoldi -/

/-- Along the Arnoldi loop with a symmetric `A`, for `i < j`:
`⟪vᵢ, A vⱼ⟫ = ⟪A vᵢ, vⱼ⟫` is `H j i` for `i + 1 = j` and `0` otherwise.
Proof: routine (`hA`, the relation `A vᵢ = Σ_{i' ≤ i + 1} H i' i • vᵢ'` and orthonormality). -/
theorem ArnoldiInv.inner_apply_lt (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) {j : ℕ} {V : ℕ → E}
    {H : ℕ → ℕ → ℝ} (h : ArnoldiInv (A : E → E) j V H) {i : ℕ} (hi : i < j) :
    inner ℝ (V i) (A (V j)) = if i + 1 = j then H j i else 0 := by
  rw [← hA, h.rel i hi, sum_inner]
  have : ∀ i' ∈ Finset.range (i + 2), inner ℝ (H i' i • V i') (V j) =
      if i' = j then H j i else 0 := by
    intro i' hi'
    have := Finset.mem_range.mp hi'
    rw [real_inner_smul_left, h.ortho i' j (by omega) le_rfl]
    split_ifs with he
    · subst he; simp
    · simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  by_cases he : i + 1 = j
  · rw [if_pos' (Finset.mem_range.mpr (by omega)), if_pos' he]
  · have : j ∉ Finset.range (i + 2) := by simp only [Finset.mem_range]; omega
    simp [he, this]

/-- One Lanczos step from `(vⱼ₋₁, vⱼ, hⱼ,ⱼ₋₁)` along the Arnoldi loop with a symmetric `A`:
`αⱼ = ⟪vⱼ, A vⱼ⟫`, `βⱼ = ‖w‖` and the new vector come from the Gram–Schmidt result `w` of `mgsT`
(the three-term `w` is the full one, since `⟪vᵢ, A vⱼ⟫ = 0` for `i + 1 < j`).
Proof: routine (`mgsT_eq`, `ArnoldiInv.inner_apply_lt`, orthonormality of `vⱼ₋₁`, `vⱼ`). -/
theorem lanczosStepT_eq (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) {j : ℕ} {V : ℕ → E}
    {H : ℕ → ℕ → ℝ} (h : ArnoldiInv (A : E → E) j V H) :
    lanczosStepT A (if 0 < j then V (j - 1) else 0) (V j)
        (if 0 < j then H (j - 1 + 1) (j - 1) else 0) =
      (inner ℝ (V j) (A (V j)), ‖(mgsT j V (A (V j)) H).1‖,
        if ‖(mgsT j V (A (V j)) H).1‖ = 0 then (mgsT j V (A (V j)) H).1
        else (1 / ‖(mgsT j V (A (V j)) H).1‖) • (mgsT j V (A (V j)) H).1,
        if ‖(mgsT j V (A (V j)) H).1‖ = 0 then false else true) := by
  have hw := (mgsT_eq h.ortho (A (V j)) H).1
  set vPrev : E := if 0 < j then V (j - 1) else 0 with hvP
  set bPrev : ℝ := if 0 < j then H (j - 1 + 1) (j - 1) else 0 with hbP
  have hsum : ∑ i ∈ Finset.range (j + 1), inner ℝ (V i) (A (V j)) • V i =
      bPrev • vPrev + inner ℝ (V j) (A (V j)) • V j := by
    rw [Finset.sum_range_succ]
    congr 1
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [hvP, hbP]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [Finset.sum_range_succ]
      have : ∑ i ∈ Finset.range m, inner ℝ (V i) (A (V (m + 1))) • V i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_range.mp hi
          rw [h.inner_apply_lt A hA (by omega : i < m + 1), if_neg' (by omega), zero_smul]
      rw [this, zero_add, h.inner_apply_lt A hA (by omega : m < m + 1), if_pos' rfl]
      simp [hvP, hbP]
  have hα : inner ℝ (V j) (A (V j) - bPrev • vPrev) = inner ℝ (V j) (A (V j)) := by
    rw [inner_sub_right, real_inner_smul_right]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hvP, hj]
    · simp only [hvP, hj, ↓reduceIte]
      rw [h.ortho j (j - 1) le_rfl (by omega), if_neg' (by omega)]
      ring
  have hwL : A (V j) - bPrev • vPrev - inner ℝ (V j) (A (V j)) • V j =
      (mgsT j V (A (V j)) H).1 := by
    rw [hw, hsum]; abel
  simp only [lanczosStepT]
  rw [hα, hwL]
  split_ifs <;> rfl

/-- The Lanczos loop runs along the Arnoldi loop for a symmetric `A`: from a state with the
Arnoldi invariant at `j`, with the Lanczos coefficients the diagonal and the subdiagonal of the
Arnoldi storage, the Lanczos loop returns the Arnoldi basis, the diagonal and the subdiagonal of
the Arnoldi result and the same number of steps.
Proof: routine (induction on the fuel; `lanczosStepT_eq` and `stepT_snd_apply`, `stepT_fst`,
`stepT_cont_iff` for one step, `stepT_snd_of_ne` for the other columns, `stepT_arnoldiInv` to
continue). -/
theorem lanczosLoopT_eq (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (k : ℕ) :
    ∀ (fuel j : ℕ) (V : ℕ → E) (H : ℕ → ℕ → ℝ), ArnoldiInv (A : E → E) j V H →
      lanczosLoopT A k fuel j V (fun i => H i i) (fun i => H (i + 1) i) =
        ((loopT A k fuel j V H).1, fun i => (loopT A k fuel j V H).2.1 i i,
          fun i => (loopT A k fuel j V H).2.1 (i + 1) i, (loopT A k fuel j V H).2.2)
  | 0, j, V, H, _ => rfl
  | fuel + 1, j, V, H, h => by
    simp only [lanczosLoopT, loopT]
    by_cases hj : j < k
    · simp only [hj, ↓reduceIte]
      rw [lanczosStepT_eq A hA h]
      have hV := h.ortho
      have hα : Function.update (fun i => H i i) j (inner ℝ (V j) (A (V j))) =
          fun i => (stepT A j V H).2.1 i i := by
        funext i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, stepT_snd_apply _ hV, if_neg' (by omega),
            if_pos' ⟨by omega, rfl⟩]
        · rw [Function.update_of_ne hij, stepT_snd_of_ne _ hV hij]
      have hβ : Function.update (fun i => H (i + 1) i) j ‖(mgsT j V (A (V j)) H).1‖ =
          fun i => (stepT A j V H).2.1 (i + 1) i := by
        funext i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, stepT_snd_apply _ hV, if_pos' ⟨rfl, rfl⟩]
        · rw [Function.update_of_ne hij, stepT_snd_of_ne _ hV hij]
      simp only [hα, hβ]
      by_cases hz : ‖(mgsT j V (A (V j)) H).1‖ = 0
      · have hc : (stepT A j V H).2.2 = false := by
          cases hc : (stepT A j V H).2.2
          · rfl
          · exact absurd ((stepT_cont_iff A j V H).mp hc) (not_not.mpr hz)
        simp only [hz, ↓reduceIte, hc, Bool.false_eq_true]
        rw [stepT_fst, if_pos' hz]
      · have hc : (stepT A j V H).2.2 = true := (stepT_cont_iff A j V H).mpr hz
        simp only [hz, ↓reduceIte, hc]
        have hV' : (stepT A j V H).1 = Function.update V (j + 1)
            ((1 / ‖(mgsT j V (A (V j)) H).1‖) • (mgsT j V (A (V j)) H).1) := by
          rw [stepT_fst, if_neg' hz]
        rw [← hV']
        exact lanczosLoopT_eq A hA k fuel (j + 1) _ _ (stepT_arnoldiInv _ h hc)
    · simp only [hj, ↓reduceIte]

/-- After the Arnoldi loop, the storage holds the inner products: `H i c = ⟪vᵢ, A v_c⟫` for
`i, c ≤ s`, `c < k`. No hypothesis on `A`.
Proof: routine (the relation `A v_c = Σ_{i' ≤ c + 1} H i' c • vᵢ'`; orthonormality for `i' ≤ s`,
`vᵢ' = 0` for `i' > s`; `H i c = 0` for `i > c + 1`). -/
theorem ArnoldiPost.inner_apply {A : E → E} {k s : ℕ} {V : ℕ → E} {H : ℕ → ℕ → ℝ}
    (hp : ArnoldiPost A k s V H) {i c : ℕ} (hi : i ≤ s) (hc : c ≤ s) (hck : c < k) :
    inner ℝ (V i) (A (V c)) = H i c := by
  rw [hp.rel c hc hck, inner_sum]
  have : ∀ i' ∈ Finset.range (c + 2), inner ℝ (V i) (H i' c • V i') =
      if i' = i then H i c else 0 := by
    intro i' _
    rw [real_inner_smul_right]
    by_cases hi' : i' ≤ s
    · rw [hp.ortho i i' hi hi']
      split_ifs with h1 h2 h2
      · subst h1; simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · rw [hp.vec_zero i' (by omega), inner_zero_right, mul_zero, if_neg' (by omega)]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  by_cases hic : i < c + 2
  · rw [if_pos' (Finset.mem_range.mpr hic)]
  · rw [if_neg' (fun hm => hic (Finset.mem_range.mp hm)), hp.hess i c (by omega)]

/-- For a symmetric `A`, the square block of `H̄ₖ` is symmetric: `h i j = h j i` for `i, j < k`.
Proof: routine (`arnoldiT_post`: for `i, j ≤ steps`, `hᵢⱼ = ⟪vᵢ, A vⱼ⟫ = ⟪A vᵢ, vⱼ⟫ = hⱼᵢ`
(`ArnoldiPost.inner_apply`); otherwise both entries are zero: a column after `steps`, an entry
below the subdiagonal, or the breakdown entry `h (steps + 1) steps` (`arnoldiT_h_breakdown`);
`b = 0` gives the zero matrix). -/
theorem arnoldiT_symm (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (b : E) (k : ℕ) (i j : Fin k) :
    (arnoldiT A b k).h i.castSucc j = (arnoldiT A b k).h j.castSucc i := by
  by_cases hb : b = 0
  · subst hb; simp [arnoldiT_zero]
  obtain ⟨V, H, hp, -, hH⟩ := arnoldiT_post (A : E → E) hb k
  set s := (arnoldiT (A : E → E) b k).steps with hs
  have hbr : s < k → H (s + 1) s = 0 := fun hsk => by
    have := arnoldiT_h_breakdown (A : E → E) b k hsk
    rw [hH] at this
    exact this
  -- an entry `(a, c)` with `c ≤ s < a < k` is zero
  have hlow : ∀ a c, s < a → c ≤ s → a < k → H a c = 0 := by
    intro a c hsa hcs hak
    by_cases hac : c + 1 < a
    · exact hp.hess a c hac
    · obtain rfl : a = s + 1 := by omega
      obtain rfl : c = s := by omega
      exact hbr (by omega)
  rw [hH, hH]
  simp only [Fin.val_castSucc]
  have hi := i.2
  have hj := j.2
  by_cases his : (i : ℕ) ≤ s <;> by_cases hjs : (j : ℕ) ≤ s
  · rw [← hp.inner_apply his hjs hj, ← hp.inner_apply hjs his hi, ← hA, real_inner_comm]
  · rw [hp.col_zero _ _ (by omega), hlow _ _ (by omega) his hj]
  · rw [hlow _ _ (by omega) hjs hi, hp.col_zero _ _ (by omega)]
  · rw [hp.col_zero _ _ (by omega), hp.col_zero _ _ (by omega)]

/-- For a symmetric `A`, the square block of `H̄ₖ` is tridiagonal: `h i j = 0` for `i + 1 < j`.
Proof: routine (`arnoldiT_symm`, then `arnoldiT_hessenberg` below the subdiagonal). -/
theorem arnoldiT_tridiag (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (b : E) (k : ℕ) (i j : Fin k)
    (hij : (i : ℕ) + 1 < j) : (arnoldiT A b k).h i.castSucc j = 0 := by
  rw [arnoldiT_symm A hA]
  exact arnoldiT_hessenberg (A : E → E) b k j.castSucc i (by simpa using hij)

/-- For a symmetric linear `A`, the Lanczos recurrence is the Arnoldi process: the same `steps`
and vectors, `αⱼ = hⱼⱼ` and `βⱼ = hⱼ₊₁ⱼ` for every `j < k` (both `0` after the breakdown), the
square block `Hₖ` of `H̄ₖ` symmetric and tridiagonal, and the storage-free recurrence gives the
coefficients of `lanczosT`.
Proof: routine (`lanczosLoopT_eq` from `arnoldiInv_init` (the Lanczos coefficients start at the
zero diagonal and subdiagonal); `arnoldiT_symm`, `arnoldiT_tridiag`, `lanczosCoeffsT_eq`; `b = 0`
gives the zero results on both sides). -/
theorem lanczosT_eq_arnoldiT (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (b : E) (k : ℕ) :
    (lanczosT A b k).steps = (arnoldiT A b k).steps ∧
      (lanczosT A b k).basis = (arnoldiT A b k).basis ∧
      (∀ j : Fin k, (lanczosT A b k).alpha j = (arnoldiT A b k).h j.castSucc j) ∧
      (∀ j : Fin k, (lanczosT A b k).beta j = (arnoldiT A b k).h j.succ j) ∧
      (∀ i j : Fin k, (arnoldiT A b k).h i.castSucc j = (arnoldiT A b k).h j.castSucc i) ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < j → (arnoldiT A b k).h i.castSucc j = 0) ∧
      lanczosCoeffsT A b k = (lanczosT A b k).toLanczosCoeffsT := by
  refine ⟨?_, ?_, ?_, ?_, arnoldiT_symm A hA b k, arnoldiT_tridiag A hA b k,
    lanczosCoeffsT_eq _ b k⟩ <;>
  · by_cases hb : b = 0
    · subst hb
      simp only [lanczosT, arnoldiT, norm_zero, ↓reduceIte]
      first | done | (intro j; rfl)
    · have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      have hl := lanczosLoopT_eq A hA k k 0
        (Function.update (fun _ => (0 : E)) 0 ((1 / ‖b‖) • b)) (fun _ _ => 0)
        (arnoldiInv_init (A : E → E) hb)
      simp only [lanczosT, arnoldiT, hn, ↓reduceIte]
      rw [hl]
      first | done | (intro j; rfl)

end SciLean.Theory.LinearAlgebra.Krylov
