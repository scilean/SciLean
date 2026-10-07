module

public import SciLeanReborn.LinearAlgebra.Impl.LU
public import SciLeanReborn.LinearAlgebra.Spec.Scalar
public import Mathlib.Data.Matrix.Mul

/-!
# Spec: the triangular solves of a packed LU at `ℝ`

For `f : Impl.LinearAlgebra.LU ℝ I`, `lower f` and `upper f` are the factors `L` and `U` packed in
`f.lu`, read through `Tensor.matrixEquiv` as matrices indexed by `Fin nI`, and `rowPerm f` is the
row map stored in `f.perm`. `solveLower_spec` says that `solveLower` solves `L y = P b`, and
`solveUpper_spec` that `solveUpper` solves `U x = y` when the diagonal of `U` has no zero.

The `for_all_fast` loops are unfolded to NumLean's `forAllInRcoNatLoop` and handled by the
invariant principle `forAllIn'_rco_induction` (induction on the loop counter). Each solve is
first proved for an abstract loop body with the right one-step equation (`solveLower_of_loop`,
`solveUpper_of_loop`); the actual body satisfies that equation by definition. Vectors and the
flat copy of `f.lu` are read through `Tensor.get`, as in `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.LU

open NumLean SciLeanReborn.Impl.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ### Flat storage at `ℝ` -/

/-- Reading the flat row-major copy of a matrix at `flatIdx n i j` reads the entry `(i, j)` of
its `Matrix`.
Proof: routine (both read the storage at offset `i * n + j`). -/
theorem get_reindex_flatIdx (A : ℝ^[I, I]) (i j : ℕ) (hi : i < nI) (hj : j < nI) :
    (A.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI i j hi hj) =
      Tensor.matrixEquiv (K := ℝ) A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [Tensor.matrixEquiv, Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1
  simp [Tensor.offset, LU.flatIdx, toFin, finProdFinEquiv_apply_val]
  ring

/-- Reading the `Fin nI`-indexed copy of a vector is `finvecEquiv`.
Proof: routine. -/
theorem get_reindex_fin (b : ℝ^[I]) (k : Fin nI) :
    (b.reindex (J := Fin nI)).get k = Tensor.finvecEquiv (K := ℝ) b k := by
  simp [Tensor.finvecEquiv, Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1
  simp [Tensor.offset]
  rfl

/-- `finvecEquiv` of a `Fin nI`-indexed vector reindexed to `I` reads the original vector.
Proof: routine. -/
theorem finvecEquiv_reindex (y : ℝ^[nI]) (k : Fin nI) :
    Tensor.finvecEquiv (K := ℝ) (y.reindex (J := I)) k = y.get k := by
  simp [Tensor.finvecEquiv, Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1
  simp [Tensor.offset]
  rfl

/-- Reading a vector at the index just written.
Proof: routine. -/
theorem get_set_self (y : ℝ^[nI]) (k : Fin nI) (v : ℝ) : (y.set k v).get k = v := by
  simpa [Tensor.getElem_eq_get, Tensor.setElem_eq_set] using Tensor.getElem_set_eq y k v trivial

/-- Reading a vector at an index other than the one written.
Proof: routine. -/
theorem get_set_of_ne (y : ℝ^[nI]) {k l : Fin nI} (v : ℝ) (h : k ≠ l) :
    (y.set k v).get l = y.get l := by
  simpa [Tensor.getElem_eq_get, Tensor.setElem_eq_set] using
    Tensor.getElem_set_ne y k l v trivial trivial h

/-- A row times a vector with entry `i` overwritten by `v`: the other entries contribute as
before, entry `i` contributes `L i * v`.
Proof: routine. -/
theorem sum_mul_get_set {n : ℕ} (L : Fin n → ℝ) (s : ℝ^[n]) (i : Fin n) (v : ℝ) :
    ∑ j, L j * (s.set i v).get j = (∑ j, if j = i then 0 else L j * s.get j) + L i * v := by
  have h : ∀ j, L j * (s.set i v).get j =
      (if j = i then 0 else L j * s.get j) + (if j = i then L i * v else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [get_set_self]
    · simp [hj, get_set_of_ne _ _ (Ne.symm hj)]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-! ### `for_all_fast` loops over `lo...hi` -/

/-- The invariant principle behind `forAllIn'_rco_induction`, for the loop started at any
`i` with `lo ≤ i ≤ hi` (by induction on `hi - i`).
Proof: routine. -/
theorem rcoNatLoop_induction {β : Type} (lo hi : ℕ)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (P : ℕ → β → Prop)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s)) :
    ∀ (n i : ℕ) (hlo : lo ≤ i), hi - i = n → i ≤ hi → ∀ acc, P i acc →
      P hi (Meta.ForAll.forAllInRcoNatLoop (lo...hi : Std.Rco ℕ) i hlo acc f) := by
  intro n
  induction n with
  | zero =>
    intro i hlo hn hih acc hP
    have hi : i = hi := by omega
    subst hi
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rename_i h
      exact absurd h (lt_irrefl _)
    · exact hP
  | succ n ih =>
    intro i hlo hn hih acc hP
    have hlt : i < hi := by omega
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · exact ih (i + 1) _ (by omega) (by omega) _ (hstep i ⟨hlo, hlt⟩ acc hP)
    · rename_i h
      exact absurd hlt h

/-- Invariant principle for a `for_all_fast` loop over `lo...hi`: if `P lo init` and each pass
`k ∈ lo...hi` takes `P k` to `P (k + 1)`, then the result satisfies `P hi`.
Proof: routine (`rcoNatLoop_induction`). -/
theorem forAllIn'_rco_induction {β : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : β)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (P : ℕ → β → Prop)
    (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s)) :
    P hi (Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) :=
  rcoNatLoop_induction lo hi f P hstep (hi - lo) lo le_rfl rfl hle init h0


/-- Splitting the last index off a sum over `lo ≤ m < k + 1`.
Proof: routine. -/
theorem sum_ite_Ico_succ {n : ℕ} (c : Fin n → ℝ) (lo k : ℕ) (hlo : lo ≤ k) (hk : k < n) :
    (∑ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < k + 1 then c m else 0) =
      (∑ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < k then c m else 0) + c ⟨k, hk⟩ := by
  have h : ∀ m : Fin n, (if lo ≤ (m : ℕ) ∧ (m : ℕ) < k + 1 then c m else 0) =
      (if lo ≤ (m : ℕ) ∧ (m : ℕ) < k then c m else 0) + (if m = ⟨k, hk⟩ then c m else 0) := by
    intro m
    by_cases hm : m = ⟨k, hk⟩
    · subst hm
      simp [hlo]
    · have hm' : (m : ℕ) ≠ k := fun e => hm (Fin.ext e)
      simp only [hm, ↓reduceIte, add_zero]
      split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- A `for_all_fast` loop over `lo...hi` that subtracts `c j` from an accumulator at every `j`
returns `init` minus the sum of `c` over `lo ≤ j < hi`.
Proof: routine (`forAllIn'_rco_induction`). -/
theorem forAllIn'_sub_sum {n : ℕ} (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ n) (init : ℝ)
    (c : Fin n → ℝ) (g : (j : ℕ) → j ∈ (lo...hi : Std.Rco ℕ) → ℝ → ℝ)
    (hg : ∀ j (hj : j ∈ (lo...hi : Std.Rco ℕ)) acc,
      g j hj acc = acc - c ⟨j, lt_of_lt_of_le (Std.Rco.mem_iff.mp hj).2 hhi⟩) :
    Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init g =
      init - ∑ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < hi then c m else 0 := by
  refine forAllIn'_rco_induction lo hi hle init g
    (fun k acc => acc = init - ∑ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < k then c m else 0)
    ?_ ?_
  · have : ∀ m : Fin n, ¬(lo ≤ (m : ℕ) ∧ (m : ℕ) < lo) := fun m h => by omega
    simp [this]
  · intro k hk acc hacc
    have hk' := Std.Rco.mem_iff.mp hk
    rw [hg, hacc, sum_ite_Ico_succ c lo k hk'.1 (lt_of_lt_of_le hk'.2 hhi)]
    ring

/-! ### The factors of a packed LU -/

/-- The unit lower factor `L` of `f`: `1` on the diagonal, the multipliers stored strictly below
the diagonal of `f.lu`, `0` above it. -/
noncomputable def lower (f : LU ℝ I) : Matrix (Fin nI) (Fin nI) ℝ :=
  Matrix.of fun i j =>
    if j < i then Tensor.matrixEquiv (K := ℝ) f.lu i j else if i = j then 1 else 0

/-- The upper factor `U` of `f`: the entries of `f.lu` on and above the diagonal, `0` below. -/
noncomputable def upper (f : LU ℝ I) : Matrix (Fin nI) (Fin nI) ℝ :=
  Matrix.of fun i j => if i ≤ j then Tensor.matrixEquiv (K := ℝ) f.lu i j else 0

/-- The row map of `f`: `rowPerm f i = f.perm[i]` is the original row now at row `i`, so
`(P A) i j = A (rowPerm f i) j`. -/
def rowPerm (f : LU ℝ I) : Fin nI → Fin nI := fun i => f.perm[(i : ℕ)]

/-! ### Forward substitution -/

/-- The forward-substitution loop of `solveLower`, with its body given abstractly: if each pass
`i` sets entry `i` to `b[perm[i]]` minus the inner loop that subtracts `L[i, j] * y[j]` for
`j < i`, the result `y` solves `L y = P b`.
Proof: routine (invariant: rows `k < i` of `L y = P b` hold; a pass only writes entry `i`,
where the earlier rows of `L` vanish). -/
theorem solveLower_of_loop (f : LU ℝ I) (b : ℝ^[I])
    (body : (i : ℕ) → i ∈ (0...nI : Std.Rco ℕ) → ℝ^[nI] → ℝ^[nI])
    (hbody : ∀ i (hi : i ∈ (0...nI : Std.Rco ℕ)) s,
      ∃ g : (j : ℕ) → j ∈ (0...i : Std.Rco ℕ) → ℝ → ℝ,
        (∀ j (hj : j ∈ (0...i : Std.Rco ℕ)) acc, g j hj acc = acc -
          (f.lu.reindex (J := Fin (nI * nI))).get
            (LU.flatIdx nI i j (Std.Rco.mem_iff.mp hi).2
              (lt_trans (Std.Rco.mem_iff.mp hj).2 (Std.Rco.mem_iff.mp hi).2)) *
          s.get ⟨j, lt_trans (Std.Rco.mem_iff.mp hj).2 (Std.Rco.mem_iff.mp hi).2⟩) ∧
        body i hi s = s.set ⟨i, (Std.Rco.mem_iff.mp hi).2⟩
          (Meta.ForAll.ForAllIn'.forAllIn' (0...i : Std.Rco ℕ)
            ((b.reindex (J := Fin nI)).get (getElem f.perm i (Std.Rco.mem_iff.mp hi).2)) g)) :
    (lower f).mulVec (Tensor.finvecEquiv (K := ℝ)
        ((Meta.ForAll.ForAllIn'.forAllIn' (0...nI : Std.Rco ℕ) (0 : ℝ^[nI]) body).reindex
          (J := I))) =
      fun i => Tensor.finvecEquiv (K := ℝ) b (rowPerm f i) := by
  have key := forAllIn'_rco_induction 0 nI (Nat.zero_le _) (0 : ℝ^[nI]) body
    (fun i y => ∀ k : Fin nI, (k : ℕ) < i →
      ∑ j, lower f k j * y.get j = Tensor.finvecEquiv (K := ℝ) b (rowPerm f k))
    (fun k hk => absurd hk (Nat.not_lt_zero _)) ?_
  · funext k
    simp only [Matrix.mulVec, dotProduct, finvecEquiv_reindex]
    exact key k k.2
  intro i hi s hP k hk
  have hi' := (Std.Rco.mem_iff.mp hi).2
  obtain ⟨g, hg, hb⟩ := hbody i hi s
  rw [hb, forAllIn'_sub_sum 0 i (Nat.zero_le _) hi'.le _
    (fun m : Fin nI => (f.lu.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI i m hi' m.2) *
      s.get m) g hg]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
  · rw [← hP k hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (⟨i, hi'⟩ : Fin nI) = j
    · subst hj
      have h1 : ¬((⟨i, hi'⟩ : Fin nI) < k) := by rw [Fin.lt_def]; simp only; omega
      have h2 : k ≠ ⟨i, hi'⟩ := fun e => by rw [e] at hk; exact lt_irrefl _ hk
      simp [lower, h1, h2]
    · rw [get_set_of_ne _ _ hj]
  · have hk' : k = ⟨i, hi'⟩ := Fin.ext hk
    subst hk'
    simp only [zero_le, true_and]
    rw [sum_mul_get_set]
    have hrow : (∑ j, if j = (⟨i, hi'⟩ : Fin nI) then 0 else lower f ⟨i, hi'⟩ j * s.get j) =
        ∑ m : Fin nI, if (m : ℕ) < i then
          (f.lu.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI i m hi' m.2) * s.get m
        else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨i, hi'⟩
      · subst hj
        simp
      · have hj' : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
        rcases lt_or_gt_of_ne hj' with hlt | hgt
        · have h1 : j < (⟨i, hi'⟩ : Fin nI) := by rw [Fin.lt_def]; exact hlt
          simp [lower, hj, hlt, h1, get_reindex_flatIdx]
        · have h1 : ¬(j < (⟨i, hi'⟩ : Fin nI)) := by rw [Fin.lt_def]; simp only; omega
          have h2 : (⟨i, hi'⟩ : Fin nI) ≠ j := Ne.symm hj
          have h3 : ¬((j : ℕ) < i) := by omega
          simp [lower, hj, h1, h2, h3]
    rw [hrow]
    simp only [lower, Matrix.of_apply, lt_irrefl, ↓reduceIte, one_mul, add_sub_cancel]
    exact get_reindex_fin b _

/-- `solveLower f b` solves `L y = P b`: forward substitution with the unit lower factor of `f`,
applied to `b` permuted by the row map of `f`.
Proof: routine (`solveLower_of_loop`; the loop body has the required form by definition). -/
theorem solveLower_spec (f : LU ℝ I) (b : ℝ^[I]) :
    (lower f).mulVec (Tensor.finvecEquiv (K := ℝ) (LU.solveLower f b)) =
      fun i => Tensor.finvecEquiv (K := ℝ) b (rowPerm f i) := by
  unfold LU.solveLower
  simp only [Id.run, bind_pure]
  refine solveLower_of_loop f b _ fun i hi s => ⟨_, ?_, rfl⟩
  intro j hj acc
  rfl

/-! ### Back substitution -/

/-- The back-substitution loop of `solveUpper`, with its body given abstractly: if pass `r`
works on row `i = nI - 1 - r` and sets entry `i` to `x[i]` minus the inner loop that subtracts
`U[i, j] * x[j]` for `j > i`, divided by `U[i, i]`, then the result `x` solves `U x = y`, provided
the diagonal of `U` has no zero.
Proof: routine (invariant after `r` passes: entries below `nI - r` are still those of `y`, and
rows from `nI - r` on of `U x = y` hold; a pass only writes entry `i`, where the later rows of
`U` vanish). -/
theorem solveUpper_of_loop (f : LU ℝ I) (y : ℝ^[I]) (hdiag : ∀ i, upper f i i ≠ 0)
    (body : (r : ℕ) → r ∈ (0...nI : Std.Rco ℕ) → ℝ^[nI] → ℝ^[nI])
    (hbody : ∀ r (hr : r ∈ (0...nI : Std.Rco ℕ)) x,
      ∃ g : (j : ℕ) → j ∈ ((nI - 1 - r + 1)...nI : Std.Rco ℕ) → ℝ → ℝ,
        (∀ j (hj : j ∈ ((nI - 1 - r + 1)...nI : Std.Rco ℕ)) acc, g j hj acc = acc -
          (f.lu.reindex (J := Fin (nI * nI))).get
            (LU.flatIdx nI (nI - 1 - r) j (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)
              (Std.Rco.mem_iff.mp hj).2) *
          x.get ⟨j, (Std.Rco.mem_iff.mp hj).2⟩) ∧
        body r hr x = x.set ⟨nI - 1 - r, by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega⟩
          (Meta.ForAll.ForAllIn'.forAllIn' ((nI - 1 - r + 1)...nI : Std.Rco ℕ)
              (x.get ⟨nI - 1 - r, by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega⟩) g /
            (f.lu.reindex (J := Fin (nI * nI))).get
              (LU.flatIdx nI (nI - 1 - r) (nI - 1 - r)
                (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)
                (by have : r < nI := (Std.Rco.mem_iff.mp hr).2; omega)))) :
    (upper f).mulVec (Tensor.finvecEquiv (K := ℝ)
        ((Meta.ForAll.ForAllIn'.forAllIn' (0...nI : Std.Rco ℕ) (y.reindex (J := Fin nI))
          body).reindex (J := I))) =
      Tensor.finvecEquiv (K := ℝ) y := by
  have key := forAllIn'_rco_induction 0 nI (Nat.zero_le _) (y.reindex (J := Fin nI)) body
    (fun r x => (∀ k : Fin nI, (k : ℕ) < nI - r → x.get k = Tensor.finvecEquiv (K := ℝ) y k) ∧
      (∀ k : Fin nI, nI - r ≤ (k : ℕ) →
        ∑ j, upper f k j * x.get j = Tensor.finvecEquiv (K := ℝ) y k))
    ⟨fun k _ => get_reindex_fin y k, fun k hk => absurd k.2 (by omega)⟩ ?_
  · funext k
    simp only [Matrix.mulVec, dotProduct, finvecEquiv_reindex]
    exact key.2 k (by omega)
  intro r hr x ⟨hP1, hP2⟩
  have hr' : r < nI := (Std.Rco.mem_iff.mp hr).2
  have hi : nI - 1 - r < nI := by omega
  obtain ⟨g, hg, hb⟩ := hbody r hr x
  rw [hb, forAllIn'_sub_sum (nI - 1 - r + 1) nI (by omega) le_rfl _
    (fun m : Fin nI =>
      (f.lu.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI (nI - 1 - r) m hi m.2) * x.get m)
    g hg]
  have hxi := hP1 ⟨nI - 1 - r, hi⟩ (by simp only; omega)
  have huii : (f.lu.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI (nI - 1 - r) (nI - 1 - r) hi hi)
      = upper f ⟨nI - 1 - r, hi⟩ ⟨nI - 1 - r, hi⟩ := by
    simp [upper, get_reindex_flatIdx]
  rw [huii]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hne : (⟨nI - 1 - r, hi⟩ : Fin nI) ≠ k := fun e => by
      rw [← e] at hk; simp only at hk; omega
    rw [get_set_of_ne _ _ hne]
    exact hP1 k (by omega)
  · rw [sum_mul_get_set]
    by_cases hki : (k : ℕ) = nI - 1 - r
    · have hk' : k = ⟨nI - 1 - r, hi⟩ := Fin.ext hki
      subst hk'
      have hrow : (∑ j, if j = (⟨nI - 1 - r, hi⟩ : Fin nI) then 0 else
            upper f ⟨nI - 1 - r, hi⟩ j * x.get j) =
          ∑ m : Fin nI, if nI - 1 - r + 1 ≤ (m : ℕ) ∧ (m : ℕ) < nI then
            (f.lu.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI (nI - 1 - r) m hi m.2) *
              x.get m
          else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = ⟨nI - 1 - r, hi⟩
        · subst hj
          simp
        · have hj' : (j : ℕ) ≠ nI - 1 - r := fun e => hj (Fin.ext e)
          rcases lt_or_gt_of_ne hj' with hlt | hgt
          · have h1 : ¬((⟨nI - 1 - r, hi⟩ : Fin nI) ≤ j) := by
              rw [Fin.le_def]; simp only; omega
            have h2 : ¬(nI - 1 - r < (j : ℕ)) := by omega
            simp [upper, hj, h1, h2]
          · have h1 : (⟨nI - 1 - r, hi⟩ : Fin nI) ≤ j := by
              rw [Fin.le_def]; simp only; omega
            have h2 : nI - 1 - r + 1 ≤ (j : ℕ) ∧ (j : ℕ) < nI := ⟨by omega, j.2⟩
            simp [upper, hj, h1, h2, get_reindex_flatIdx]
      rw [hrow, mul_div_cancel₀ _ (hdiag _), hxi]
      ring
    · have hgt : nI - 1 - r < (k : ℕ) := by omega
      have hzero : upper f k ⟨nI - 1 - r, hi⟩ = 0 := by
        have h1 : ¬(k ≤ (⟨nI - 1 - r, hi⟩ : Fin nI)) := by rw [Fin.le_def]; simp only; omega
        simp [upper, h1]
      rw [hzero, zero_mul, add_zero, ← hP2 k (by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨nI - 1 - r, hi⟩
      · subst hj
        simp [hzero]
      · simp [hj]

/-- `solveUpper f y` solves `U x = y` by back substitution with the upper factor of `f`, provided
the diagonal of `U` has no zero.
Proof: routine (`solveUpper_of_loop`; the loop body has the required form by definition). -/
theorem solveUpper_spec (f : LU ℝ I) (y : ℝ^[I]) (hdiag : ∀ i, upper f i i ≠ 0) :
    (upper f).mulVec (Tensor.finvecEquiv (K := ℝ) (LU.solveUpper f y)) =
      Tensor.finvecEquiv (K := ℝ) y := by
  unfold LU.solveUpper
  simp only [Id.run, bind_pure]
  refine solveUpper_of_loop f y hdiag _ fun r hr x => ⟨_, ?_, rfl⟩
  intro j hj acc
  rfl

end SciLeanReborn.Spec.LinearAlgebra.LU
