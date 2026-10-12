module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.LU
public import SciLeanReborn.LinearAlgebra.Internal.Theory.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar
public import Mathlib.Data.Matrix.Mul

/-!
# Spec: LU factorization with partial pivoting at `ℝ`

For `f : Impl.LinearAlgebra.LU ℝ I`, `lower f` and `upper f` are the factors `L` and `U` packed in
`f.lu`, read through `Tensor.matrixEquiv` as matrices indexed by `Fin nI` (they are
`Theory.LinearAlgebra.LU.lower` and `upper` of that matrix), and `rowPerm f` is the row map stored
in `f.perm`. `solveLower_spec` says that `solveLower` solves `L y = P b`, and `solveUpper_spec`
that `solveUpper` solves `U x = y` when the diagonal of `U` has no zero.
`factor_spec_packed` says that `factor A = some f` gives a bijective row map, a zero-free diagonal
of `U` and `L * U = P A`, for the Mathlib matrices `lower f` and `upper f`; `matrixEquiv_lower` and
`matrixEquiv_upper` say that the tensors `Impl.LinearAlgebra.LU.lower f` and `upper f` read through
`Tensor.matrixEquiv` are these matrices, and `factor_spec` is the statement about the tensors.
Together with `solveLower_spec` and `solveUpper_spec` they give the LU correctness lemma
`mulVec_solve`, `A *ᵥ solve f b = b`.

`det_eq` says that `Impl.LinearAlgebra.LU.det f` (the sign of the row map, counted by inversions,
times the diagonal of `U`) is the determinant of `A`; it combines `factor_spec` with
`Theory.LinearAlgebra.LU.det_eq_of_lu`.

The elimination algebra is in `Theory/LU.lean`: Gaussian elimination with partial pivoting as a
recurrence on packed matrices (`swapRows`, `eliminate`, the invariant `Inv` with `inv_zero`,
`inv_step`, `inv_final`). Here, `swapRows_ent` and `eliminate_ent` describe one column step of the
`Impl` loop entry by entry on the flat storage (`ent`); `mat_swapRows` and `mat_eliminate` say that
the flat state read as a matrix (`mat`) follows the Theory steps, and `rmap_swap` that the row map
follows `σ ∘ Equiv.swap k p`. So `FactorInv` is Theory's `Inv` of these readings, `factorInv_step`
is `Theory…inv_step`, `factorLoop_inv` is the induction on the fuel, and `factor_spec_packed` is
`Theory…inv_final`.

`factor_isSome_iff` says that `factor A` succeeds iff `A` is invertible. `⇒` is `factor_spec` with
`Theory…det_eq_of_lu`. For `⇐`, `pivotRow_isPartialPivot` says that `pivotRow` returns a row of
maximal modulus at or below the diagonal, so a zero pivot would make the whole column vanish
there, which `Theory…exists_pivot_of_isUnit` excludes; `factorLoop_isSome` is the induction on the
fuel.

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

/-- Splitting the last index off a product over `lo ≤ m < k + 1`.
Proof: routine. -/
theorem prod_ite_Ico_succ {n : ℕ} (c : Fin n → ℝ) (lo k : ℕ) (hlo : lo ≤ k) (hk : k < n) :
    (∏ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < k + 1 then c m else 1) =
      (∏ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < k then c m else 1) * c ⟨k, hk⟩ := by
  have h : ∀ m : Fin n, (if lo ≤ (m : ℕ) ∧ (m : ℕ) < k + 1 then c m else 1) =
      (if lo ≤ (m : ℕ) ∧ (m : ℕ) < k then c m else 1) * (if m = ⟨k, hk⟩ then c m else 1) := by
    intro m
    by_cases hm : m = ⟨k, hk⟩
    · subst hm
      simp [hlo]
    · have hm' : (m : ℕ) ≠ k := fun e => hm (Fin.ext e)
      simp only [hm, ↓reduceIte, mul_one]
      split_ifs <;> first | rfl | omega
  rw [Finset.prod_congr rfl fun m _ => h m, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- A `for_all_fast` loop over `lo...hi` that multiplies an accumulator by `c j` at every `j`
returns `init` times the product of `c` over `lo ≤ j < hi`.
Proof: routine (`forAllIn'_rco_induction`). -/
theorem forAllIn'_mul_prod {n : ℕ} (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ n) (init : ℝ)
    (c : Fin n → ℝ) (g : (j : ℕ) → j ∈ (lo...hi : Std.Rco ℕ) → ℝ → ℝ)
    (hg : ∀ j (hj : j ∈ (lo...hi : Std.Rco ℕ)) acc,
      g j hj acc = acc * c ⟨j, lt_of_lt_of_le (Std.Rco.mem_iff.mp hj).2 hhi⟩) :
    Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init g =
      init * ∏ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < hi then c m else 1 := by
  refine forAllIn'_rco_induction lo hi hle init g
    (fun k acc => acc = init * ∏ m : Fin n, if lo ≤ (m : ℕ) ∧ (m : ℕ) < k then c m else 1)
    ?_ ?_
  · have : ∀ m : Fin n, ¬(lo ≤ (m : ℕ) ∧ (m : ℕ) < lo) := fun m h => by omega
    simp [this]
  · intro k hk acc hacc
    have hk' := Std.Rco.mem_iff.mp hk
    rw [hg, hacc, prod_ite_Ico_succ c lo k hk'.1 (lt_of_lt_of_le hk'.2 hhi)]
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
  have huii : (f.lu.reindex (J := Fin (nI * nI))).get
        (LU.flatIdx nI (nI - 1 - r) (nI - 1 - r) hi hi)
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

/-! ### Flat `n × n` matrices -/

section Flat

variable {n : ℕ}

/-- In the `Id` monad, `pure x` is `x`.
Proof: routine. -/
theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- The entry `(i, j)` of a flat row-major `n × n` matrix, as stored by `LU`. -/
def ent (a : ℝ^[n * n]) (i j : Fin n) : ℝ := a.get (LU.flatIdx n i j i.2 j.2)

/-- A read at `flatIdx n i j` is `ent`.
Proof: routine. -/
theorem get_flatIdx (a : ℝ^[n * n]) (i j : ℕ) (hi : i < n) (hj : j < n) :
    a.get (LU.flatIdx n i j hi hj) = ent a ⟨i, hi⟩ ⟨j, hj⟩ := rfl

/-- `flatIdx n` is injective on `i < n`, `j < n`.
Proof: routine (`i * n + j` with `j < n` determines `i` and `j`). -/
theorem flatIdx_inj {i i' j j' : ℕ} (hi : i < n) (hj : j < n) (hi' : i' < n) (hj' : j' < n)
    (h : LU.flatIdx n i j hi hj = LU.flatIdx n i' j' hi' hj') : i = i' ∧ j = j' := by
  have h' : i * n + j = i' * n + j' := congrArg Fin.val h
  have hii : i = i' := by
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · exact h1
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  subst hii
  exact ⟨rfl, by omega⟩

/-- Reading a flat matrix after a write at `(i, j)`.
Proof: routine (`flatIdx_inj`). -/
theorem ent_set (a : ℝ^[n * n]) (i j : ℕ) (hi : i < n) (hj : j < n) (v : ℝ) (i' j' : Fin n) :
    ent (a.set (LU.flatIdx n i j hi hj) v) i' j' =
      if (i' : ℕ) = i ∧ (j' : ℕ) = j then v else ent a i' j' := by
  unfold ent
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact get_set_self _ _ _
  · apply get_set_of_ne
    intro e
    obtain ⟨h1, h2⟩ := flatIdx_inj hi hj i'.2 j'.2 e
    exact h ⟨h1.symm, h2.symm⟩

end Flat

/-! ### More loop principles -/

/-- `forAllIn'_rco_induction` with a final consequence: if the invariant `P hi` implies `Q`, the
loop result satisfies `Q`. Stated so that `refine` can find the loop in the goal.
Proof: routine. -/
theorem forAllIn'_rco_result {β : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : β)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (P : ℕ → β → Prop) (Q : β → Prop)
    (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) :=
  hQ _ (forAllIn'_rco_induction lo hi hle init f P h0 hstep)

/-- A property kept by every pass of a lawful `for_all_fast` loop holds for its result (through
`LawfulForAllIn'.forAllIn'_eq_foldl`, so it also covers the `MProd` states of several mutable
variables).
Proof: routine (induction on the list of entries). -/
theorem forAllIn'_inv {ρ α β : Type} {d : Membership α ρ} [Meta.ForAll.ForAllIn' ρ α β d]
    [Meta.ForAll.LawfulForAllIn' ρ α β d] (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β)
    (P : β → Prop) (h0 : P init) (hs : ∀ a (ha : a ∈ xs) s, P s → P (f a ha s)) :
    P (Meta.ForAll.ForAllIn'.forAllIn' xs init f) := by
  rw [Meta.ForAll.LawfulForAllIn'.forAllIn'_eq_foldl]
  generalize Meta.ForAll.LawfulForAllIn'.entries β xs = l
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih _ (hs _ _ _ h0)

/-- A `for_all_fast` loop over `lo...hi` with two mutable variables (NumLean's `MProd` instance)
is the plain loop on the `MProd` state, so `forAllIn'_rco_induction` applies to it.
Proof: routine (both are the fold over `rcoNatEntries`). -/
theorem forAllIn'_rco_mprod {β γ : Type} (xs : Std.Rco ℕ) (init : MProd β γ)
    (f : (a : ℕ) → a ∈ xs → MProd β γ → MProd β γ) :
    @Meta.ForAll.ForAllIn'.forAllIn' _ _ _ _ Meta.ForAll.instForAllIn'RcoNatMProd2 xs init f =
      @Meta.ForAll.ForAllIn'.forAllIn' _ _ _ _ Meta.ForAll.instForAllIn'RcoNat xs init f := by
  show Meta.ForAll.forAllInRcoNatMProd2Loop xs _ _ init.fst init.snd f =
    Meta.ForAll.forAllInRcoNatLoop xs _ _ init f
  rw [Meta.ForAll.forAllInRcoNatMProd2Loop_eq_foldl, Meta.ForAll.forAllInRcoNatLoop_eq_foldl]

/-! ### Pivot search, row swap and elimination -/

/-- The pivot row for column `k` is at or below row `k`.
Proof: routine (`forAllIn'_inv`: the candidate starts at `k` and is only replaced by rows `> k`). -/
theorem le_pivotRow (n : ℕ) (k : Fin n) (a : ℝ^[n * n]) : k ≤ LU.pivotRow n k a := by
  unfold LU.pivotRow
  simp only [Id.run]
  refine forAllIn'_inv (P := fun s : MProd (Fin n) ℝ => k ≤ s.fst) _ _ _ le_rfl ?_
  intro i hi s hs
  split
  · have h1 : (k : ℕ) + 1 ≤ i := (Std.Rco.mem_iff.mp hi).1
    have h2 : i < n := (Std.Rco.mem_iff.mp hi).2
    exact (show k ≤ (⟨i, h2⟩ : Fin n) by rw [Fin.le_def]; simp only; omega)
  · exact hs

/-- `swapRows n k p` exchanges the rows `k` and `p`: its row `i` is row `swap k p i` of `a`.
Proof: routine (loop invariant: the columns `j < j₀` are swapped, the others untouched). -/
theorem swapRows_ent (n : ℕ) (k p : Fin n) (a : ℝ^[n * n]) (i j : Fin n) :
    ent (LU.swapRows n k p a) i j = ent a (Equiv.swap k p i) j := by
  by_cases hpk : p = k
  · subst hpk
    unfold LU.swapRows
    simp [Id.run, id_pure]
  unfold LU.swapRows
  simp only [Id.run, bind_pure, ne_eq, hpk, not_false_eq_true, ↓reduceIte]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) a _
    (fun j₀ s => ∀ i j : Fin n,
      ent s i j = if (j : ℕ) < j₀ then ent a (Equiv.swap k p i) j else ent a i j)
    (fun s => ent s i j = ent a (Equiv.swap k p i) j) (fun i j => by simp) ?_
    (fun s hs => by simpa [j.2] using hs i j)
  intro j₀ hj₀ s hs i j
  simp only [id_pure, ent_set, get_flatIdx, hs]
  have hkp : (k : ℕ) ≠ p := fun e => hpk (Fin.ext e).symm
  by_cases hj : (j : ℕ) = j₀
  · subst hj
    by_cases hip : i = p
    · subst hip
      simp
    · by_cases hik : i = k
      · subst hik
        simp [hkp]
      · have h1 : (i : ℕ) ≠ p := fun e => hip (Fin.ext e)
        have h2 : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
        simp [h1, h2, Equiv.swap_apply_of_ne_of_ne hik hip]
  · have h1 : ((j : ℕ) < j₀ + 1) ↔ (j : ℕ) < j₀ := by omega
    simp [hj, h1]

/-- Row `i > k` of the flat matrix `a` after the elimination of column `k`: the multiplier
`a[i, k] / a[k, k]` in column `k`, `a[i, j] - l * a[k, j]` in the columns `j > k`, and the
columns `j < k` unchanged. -/
noncomputable def elimRow {n : ℕ} (a : ℝ^[n * n]) (k i j : Fin n) : ℝ :=
  if j = k then ent a i k / ent a k k
  else if (k : ℕ) < (j : ℕ) then ent a i j - ent a i k / ent a k k * ent a k j
  else ent a i j

/-- `eliminate n k a` changes only the rows `i > k`, which become `elimRow a k i`.
Proof: routine (outer invariant: the rows `k < i < i₀` are done; inner invariant on row `i₀`:
the multiplier is stored and the columns `k < j < j₀` are updated, reading only row `k` and the
entry being overwritten). -/
theorem eliminate_ent (n : ℕ) (k : Fin n) (a : ℝ^[n * n]) (i j : Fin n) :
    ent (LU.eliminate n k a) i j =
      if (k : ℕ) < (i : ℕ) then elimRow a k i j else ent a i j := by
  unfold LU.eliminate
  simp only [Id.run]
  refine forAllIn'_rco_result ((k : ℕ) + 1) n k.2 a _
    (fun i₀ s => ∀ i j : Fin n,
      ent s i j = if (k : ℕ) < (i : ℕ) ∧ (i : ℕ) < i₀ then elimRow a k i j else ent a i j)
    (fun s => ent s i j = if (k : ℕ) < (i : ℕ) then elimRow a k i j else ent a i j)
    (fun i j => by simp)
    ?_ (fun s hs => by simpa [i.2] using hs i j)
  intro i₀ hi₀ s hs
  have h1 : (k : ℕ) + 1 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
  have h2 : i₀ < n := (Std.Rco.mem_iff.mp hi₀).2
  have hsi : ∀ j : Fin n, ent s ⟨i₀, h2⟩ j = ent a ⟨i₀, h2⟩ j := fun j => by
    simp [hs]
  have hsk : ∀ j : Fin n, ent s k j = ent a k j := fun j => by
    simp [hs]
  refine forAllIn'_rco_result ((k : ℕ) + 1) n k.2 _ _
    (fun j₀ t => ∀ i j : Fin n, ent t i j =
      if (i : ℕ) = i₀ ∧ (k : ℕ) < (j : ℕ) ∧ (j : ℕ) < j₀ then
        ent a i j - ent a i k / ent a k k * ent a k j
      else if (i : ℕ) = i₀ ∧ j = k then ent a i k / ent a k k
      else ent s i j)
    (fun t => ∀ i j : Fin n, ent t i j =
      if (k : ℕ) < (i : ℕ) ∧ (i : ℕ) < i₀ + 1 then elimRow a k i j else ent a i j)
    ?_ ?_ ?_
  · intro i j
    simp only [ent_set, get_flatIdx, Fin.eta]
    by_cases hi : (i : ℕ) = i₀
    · have hi' : i = ⟨i₀, h2⟩ := Fin.ext hi
      subst hi'
      by_cases hj : j = k
      · subst hj
        simp [hsi]
      · have hj' : (j : ℕ) ≠ k := fun e => hj (Fin.ext e)
        simp [hj, hj']
    · simp [hi]
  · intro j₀ hj₀ t ht i j
    have h3 : (k : ℕ) + 1 ≤ j₀ := (Std.Rco.mem_iff.mp hj₀).1
    have h4 : j₀ < n := (Std.Rco.mem_iff.mp hj₀).2
    have hki : (k : ℕ) ≠ i₀ := by omega
    have ht1 : ent t ⟨i₀, h2⟩ ⟨j₀, h4⟩ = ent a ⟨i₀, h2⟩ ⟨j₀, h4⟩ := by
      have hne : (⟨j₀, h4⟩ : Fin n) ≠ k := fun e => by
        have := congrArg Fin.val e; simp only at this; omega
      simp [ht, hne, hsi]
    have ht2 : ent t k ⟨j₀, h4⟩ = ent a k ⟨j₀, h4⟩ := by
      simp [ht, hki, hsk]
    simp only [id_pure, ent_set, get_flatIdx, Fin.eta, ht1, ht2, hsi]
    by_cases hi : (i : ℕ) = i₀
    · have hi' : i = ⟨i₀, h2⟩ := Fin.ext hi
      subst hi'
      by_cases hj : (j : ℕ) = j₀
      · have hj' : j = ⟨j₀, h4⟩ := Fin.ext hj
        subst hj'
        have : (k : ℕ) < j₀ := by omega
        simp [this]
      · have e1 : (k < j ∧ (j : ℕ) ≤ j₀) ↔ (k < j ∧ (j : ℕ) < j₀) := by
          rw [Fin.lt_def]; omega
        simp [hj, ht]
        simp only [e1]
    · simp [hi, ht]
  · intro t ht i j
    rw [ht i j]
    by_cases hi : (i : ℕ) = i₀
    · have hi' : i = ⟨i₀, h2⟩ := Fin.ext hi
      subst hi'
      have : (k : ℕ) < i₀ := by omega
      unfold elimRow
      by_cases hj : j = k
      · subst hj
        simp [this]
      · by_cases hkj : (k : ℕ) < (j : ℕ)
        · simp [hj, hkj, this, j.2]
        · simp [hj, hkj, this, hs]
    · have e1 : (k < i ∧ (i : ℕ) ≤ i₀) ↔ (k < i ∧ (i : ℕ) < i₀) := by
        rw [Fin.lt_def]; omega
      simp [hi, hs]
      simp only [e1]

/-! ### The loop follows the Theory recurrence -/

section Factor

variable {n : ℕ}

/-- The flat row-major state `a`, read as a matrix. -/
def mat (a : ℝ^[n * n]) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (ent a)

/-- The row map of a permutation vector: `rmap perm i = perm[i]`. -/
def rmap (perm : Vector (Fin n) n) : Fin n → Fin n := fun i => perm[(i : ℕ)]

/-- Reading the flat state `a` as a matrix, entry by entry.
Proof: routine. -/
theorem mat_apply (a : ℝ^[n * n]) (i j : Fin n) : mat a i j = ent a i j := rfl

/-- One row swap of the flat state is `Theory.LinearAlgebra.LU.swapRows` of its reading.
Proof: routine (`swapRows_ent`). -/
theorem mat_swapRows (n : ℕ) (k p : Fin n) (a : ℝ^[n * n]) :
    mat (LU.swapRows n k p a) = Theory.LinearAlgebra.LU.swapRows (mat a) k p := by
  ext i j
  simp [mat_apply, swapRows_ent, Theory.LinearAlgebra.LU.swapRows]

/-- The flat `elimRow` is `Theory.LinearAlgebra.LU.elimRow` of the reading.
Proof: routine (unfold both). -/
theorem elimRow_eq (a : ℝ^[n * n]) (k i j : Fin n) :
    elimRow a k i j = Theory.LinearAlgebra.LU.elimRow (mat a) k i j := by
  simp only [elimRow, Theory.LinearAlgebra.LU.elimRow, mat_apply, Fin.lt_def]

/-- One elimination step of the flat state is `Theory.LinearAlgebra.LU.eliminate` of its reading.
Proof: routine (`eliminate_ent` and `elimRow_eq`). -/
theorem mat_eliminate (n : ℕ) (k : Fin n) (a : ℝ^[n * n]) :
    mat (LU.eliminate n k a) = Theory.LinearAlgebra.LU.eliminate (mat a) k := by
  ext i j
  simp only [mat_apply, eliminate_ent, elimRow_eq, Theory.LinearAlgebra.LU.eliminate,
    Matrix.of_apply, Fin.lt_def]

/-- The row map of `perm.swap k p` is the row map of `perm` after `Equiv.swap k p`.
Proof: routine (`Vector.getElem_swap`). -/
theorem rmap_swap (perm : Vector (Fin n) n) (k p : Fin n) :
    rmap (perm.swap k p k.2 p.2) = rmap perm ∘ Equiv.swap k p := by
  funext i
  simp only [rmap, Function.comp_apply, Vector.getElem_swap, Equiv.swap_apply_def]
  by_cases h1 : i = k
  · subst h1; simp
  · by_cases h2 : i = p
    · subst h2
      have h1' : (i : ℕ) ≠ k := fun e => h1 (Fin.ext e)
      simp [h1, h1']
    · have h1' : (i : ℕ) ≠ k := fun e => h1 (Fin.ext e)
      have h2' : (i : ℕ) ≠ p := fun e => h2 (Fin.ext e)
      simp [h1, h1', h2, h2']

/-- The pivot row for column `k` is a partial pivot: it is at or below row `k`, and no row at or
below `k` has a larger absolute entry in column `k`.
Proof: routine (`forAllIn'_rco_result`; invariant after the rows `< i₀`: the candidate is at or
below `k`, the best value is its absolute entry, and it bounds the rows `k ≤ i < i₀`). -/
theorem pivotRow_isPartialPivot (n : ℕ) (k : Fin n) (a : ℝ^[n * n]) :
    Theory.LinearAlgebra.LU.IsPartialPivot (mat a) k (LU.pivotRow n k a) := by
  unfold LU.pivotRow
  simp only [Id.run]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result ((k : ℕ) + 1) n k.2 _ _
    (fun i₀ (s : MProd (Fin n) ℝ) => k ≤ s.fst ∧ s.snd = |ent a s.fst k| ∧
      ∀ i : Fin n, k ≤ i → (i : ℕ) < i₀ → |ent a i k| ≤ s.snd)
    (fun s : MProd (Fin n) ℝ => Theory.LinearAlgebra.LU.IsPartialPivot (mat a) k s.fst) ?_ ?_ ?_
  · refine ⟨le_rfl, by simp [get_flatIdx], fun i hi hi' => ?_⟩
    have : i = k := le_antisymm (by rw [Fin.le_def]; omega) hi
    subst this
    simp [get_flatIdx]
  · intro i₀ hi₀ s ⟨hs1, hs2, hs3⟩
    have h1 : (k : ℕ) + 1 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < n := (Std.Rco.mem_iff.mp hi₀).2
    have hcase : ∀ i : Fin n, (i : ℕ) < i₀ + 1 → (i : ℕ) < i₀ ∨ i = ⟨i₀, h2⟩ := fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)
    simp only [rlt_real, rabs_real, get_flatIdx, id_pure, decide_eq_true_eq]
    split_ifs with hlt
    · refine ⟨?_, rfl, fun i hi hi' => ?_⟩
      · show k ≤ (⟨i₀, h2⟩ : Fin n)
        rw [Fin.le_def]
        simp only
        omega
      · rcases hcase i hi' with h | h
        · exact (hs3 i hi h).trans hlt.le
        · subst h
          exact le_rfl
    · refine ⟨hs1, hs2, fun i hi hi' => ?_⟩
      rcases hcase i hi' with h | h
      · exact hs3 i hi h
      · subst h
        exact not_lt.mp hlt
  · intro s ⟨hs1, hs2, hs3⟩
    refine ⟨hs1, fun i hi => ?_⟩
    rw [mat_apply, mat_apply, ← hs2]
    exact hs3 i hi i.2

/-- The invariant of `factorLoop` after `k` columns, for the original matrix `A₀`: Theory's `Inv`
for the reading of the flat state and the row map of `perm` (`perm` is a permutation, the pivots
of the first `k` columns are nonzero, and row `i` of the permuted `A₀` is
`Σ_{m < min k i} a[i, m] * U[m, ·]` plus the not-yet-factored part). -/
def FactorInv (A₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (a : ℝ^[n * n])
    (perm : Vector (Fin n) n) : Prop :=
  Theory.LinearAlgebra.LU.Inv A₀ k (mat a) (rmap perm)

/-- One column of `factorLoop` keeps the invariant: swapping the pivot row `p ≥ K` (with a nonzero
pivot) into row `K` and eliminating column `K` takes `FactorInv … K` to `FactorInv … (K + 1)`.
Proof: routine (`mat_swapRows`, `mat_eliminate` and `rmap_swap` turn the step into
`Theory.LinearAlgebra.LU.inv_step`). -/
theorem factorInv_step (A₀ : Matrix (Fin n) (Fin n) ℝ) (K : Fin n) (a : ℝ^[n * n])
    (perm : Vector (Fin n) n) (p : Fin n) (hkp : K ≤ p) (hpiv : ent a p K ≠ 0)
    (h : FactorInv A₀ K a perm) :
    FactorInv A₀ ((K : ℕ) + 1) (LU.eliminate n K (LU.swapRows n K p a))
      (perm.swap K p K.2 p.2) := by
  unfold FactorInv at h ⊢
  rw [mat_eliminate, mat_swapRows, rmap_swap]
  exact Theory.LinearAlgebra.LU.inv_step A₀ K (mat a) (rmap perm) p hkp hpiv h

/-- `factorLoop` started on a state satisfying the invariant, with `fuel + k = n`, returns (if it
succeeds) a state satisfying the invariant for all `n` columns.
Proof: routine (induction on the fuel with `le_pivotRow` and `factorInv_step`; a zero pivot
returns `none`). -/
theorem factorLoop_inv (A₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (fuel k : ℕ) (a : ℝ^[n * n]) (perm : Vector (Fin n) n) (a' : ℝ^[n * n])
      (perm' : Vector (Fin n) n), fuel + k = n → FactorInv A₀ k a perm →
      LU.factorLoop n fuel k a perm = some (a', perm') → FactorInv A₀ n a' perm'
  | 0, k, a, perm, a', perm', hfk, hinv, h => by
    simp only [LU.factorLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hkn : k = n := by omega
    subst hkn
    exact hinv
  | fuel + 1, k, a, perm, a', perm', hfk, hinv, h => by
    have hk : k < n := by omega
    simp only [LU.factorLoop, hk, ↓reduceDIte] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hpv
      have hpv' : ent a (LU.pivotRow n ⟨k, hk⟩ a) ⟨k, hk⟩ ≠ 0 := by
        simpa [req_real, get_flatIdx] using hpv
      exact factorLoop_inv A₀ fuel (k + 1) _ _ a' perm' (by omega)
        (factorInv_step A₀ ⟨k, hk⟩ a perm _ (le_pivotRow n ⟨k, hk⟩ a) hpv' hinv) h

/-- `factorLoop` on an invertible `A₀`, started on a state satisfying the invariant with
`fuel + k = n`, succeeds.
Proof: routine (induction on the fuel as `factorLoop_inv`: a zero pivot would be a zero partial
pivot (`pivotRow_isPartialPivot`), so column `k` would vanish at and below the diagonal, against
`Theory.LinearAlgebra.LU.exists_pivot_of_isUnit`). -/
theorem factorLoop_isSome (A₀ : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A₀) :
    ∀ (fuel k : ℕ) (a : ℝ^[n * n]) (perm : Vector (Fin n) n), fuel + k = n →
      FactorInv A₀ k a perm → (LU.factorLoop n fuel k a perm).isSome
  | 0, k, a, perm, _, _ => by simp [LU.factorLoop]
  | fuel + 1, k, a, perm, hfk, hinv => by
    have hk : k < n := by omega
    simp only [LU.factorLoop, hk, ↓reduceDIte]
    split
    · rename_i hz
      exfalso
      have hz' : ent a (LU.pivotRow n ⟨k, hk⟩ a) ⟨k, hk⟩ = 0 := by
        simpa [req_real, get_flatIdx] using hz
      obtain ⟨i, hi, hne⟩ := Theory.LinearAlgebra.LU.exists_pivot_of_isUnit ⟨k, hk⟩ hinv hA
      have hle := (pivotRow_isPartialPivot n ⟨k, hk⟩ a).2 i hi
      rw [mat_apply, mat_apply, hz', abs_zero] at hle
      exact hne (by rw [mat_apply]; exact abs_nonpos_iff.mp hle)
    · rename_i hpv
      have hpv' : ent a (LU.pivotRow n ⟨k, hk⟩ a) ⟨k, hk⟩ ≠ 0 := by
        simpa [req_real, get_flatIdx] using hpv
      exact factorLoop_isSome A₀ hA fuel (k + 1) _ _ (by omega)
        (factorInv_step A₀ ⟨k, hk⟩ a perm _ (le_pivotRow n ⟨k, hk⟩ a) hpv' hinv)

end Factor

/-! ### `factor` and the LU correctness lemma -/

/-- The packed factor `f.lu` read as a matrix is the flat result of `factorLoop`.
Proof: routine (`get_reindex_flatIdx`; reindexing twice is the identity on the storage). -/
theorem matrixEquiv_reindex (a : ℝ^[nI * nI]) (i j : Fin nI) :
    Tensor.matrixEquiv (K := ℝ) (a.reindex (J := I × I)) i j = ent a i j := by
  rw [← get_reindex_flatIdx]
  rfl

/-- The invariant holds for the starting state of `factor`: the flat copy of `A` and the identity
permutation.
Proof: routine (the flat copy read as a matrix is `matrixEquiv A`, then
`Theory.LinearAlgebra.LU.inv_zero`). -/
theorem factorInv_zero (A : ℝ^[I, I]) :
    FactorInv (Tensor.matrixEquiv (K := ℝ) A) 0 (A.reindex (J := Fin (nI * nI)))
      (Vector.ofFn fun i => i) := by
  have e1 : mat (A.reindex (J := Fin (nI * nI))) = Tensor.matrixEquiv (K := ℝ) A := by
    ext i j
    exact get_reindex_flatIdx A i j i.2 j.2
  have e2 : rmap (Vector.ofFn fun i : Fin nI => i) = id := by
    funext i
    simp [rmap]
  unfold FactorInv
  rw [e1, e2]
  exact Theory.LinearAlgebra.LU.inv_zero _

/-- `factor` computes a pivoted LU factorization: if `factor A = some f`, then the row map of
`f` is a bijection, the diagonal of `U` has no zero, and `L * U = P A`, i.e.
`(L * U) i j = A (rowPerm f i) j`.
Proof: routine (`factorLoop_inv` from `factorInv_zero`, then
`Theory.LinearAlgebra.LU.inv_final`). -/
theorem factor_spec_packed (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    Function.Bijective (rowPerm f) ∧ (∀ i, upper f i i ≠ 0) ∧
      lower f * upper f = Matrix.of fun i j => Tensor.matrixEquiv (K := ℝ) A (rowPerm f i) j := by
  unfold LU.factor at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i a' perm' hloop
    simp only [Option.some.injEq] at h
    have hlu : ∀ i j : Fin nI, Tensor.matrixEquiv (K := ℝ) f.lu i j = ent a' i j := by
      intro i j
      rw [← h, matrixEquiv_reindex]
    have hperm : f.perm = perm' := by rw [← h]
    have hfin := factorLoop_inv _ nI 0 _ _ a' perm' (by omega) (factorInv_zero A) hloop
    obtain ⟨hbij, hdiag, -, -, -, hLU⟩ := Theory.LinearAlgebra.LU.inv_final _ _ _ hfin
    have hlow : lower f = Theory.LinearAlgebra.LU.lower (mat a') := by
      ext i j
      simp [lower, Theory.LinearAlgebra.LU.lower, hlu, mat_apply]
    have hup : upper f = Theory.LinearAlgebra.LU.upper (mat a') := by
      ext i j
      simp [upper, Theory.LinearAlgebra.LU.upper, hlu, mat_apply]
    have hrow : rowPerm f = rmap perm' := by
      funext i
      simp [rowPerm, rmap, hperm]
    rw [hlow, hup, hrow]
    exact ⟨hbij, hdiag, hLU⟩

/-- The flat entry `(i, j)` of a tensor built by `Tensor.ofFn` over `Fin (nI * nI)` is the function
at the flat index `i * nI + j`.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem ent_ofFn (g : Fin (nI * nI) → ℝ) (i j : Fin nI) :
    ent (Tensor.ofFn g) i j = g (LU.flatIdx nI i j i.2 j.2) := by
  exact (Tensor.getElem_eq_get (Tensor.ofFn g) _).symm.trans (Tensor.getElem_ofFn g _)

/-- The flat index `i * nI + j` is the entry `(i, j)`: its division and remainder by `nI`.
Proof: routine. -/
theorem flatIdx_div_mod (i j : Fin nI) :
    (LU.flatIdx nI i j i.2 j.2).1 / nI = i ∧ (LU.flatIdx nI i j i.2 j.2).1 % nI = j := by
  have hn : 0 < nI := lt_of_le_of_lt (Nat.zero_le _) i.2
  simp only [LU.flatIdx]
  constructor
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt j.2

/-- The tensor `Impl.LinearAlgebra.LU.lower f`, read as a matrix, is the matrix `lower f`.
Proof: routine (`matrixEquiv_reindex`, `ent_ofFn` and the division and remainder of the flat
index). -/
theorem matrixEquiv_lower (f : LU ℝ I) :
    Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.lower f) = lower f := by
  ext i j
  obtain ⟨hd, hm⟩ := flatIdx_div_mod i j
  simp only [Impl.LinearAlgebra.LU.lower, matrixEquiv_reindex, ent_ofFn, hd, hm, lower,
    Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
  rw [get_reindex_flatIdx f.lu i j i.2 j.2]
  by_cases h : (j : ℕ) < i
  · simp [h]
  · have : ((j : ℕ) = i) ↔ ((i : ℕ) = j) := eq_comm
    simp [h, this]

/-- The tensor `Impl.LinearAlgebra.LU.upper f`, read as a matrix, is the matrix `upper f`.
Proof: routine (as `matrixEquiv_lower`). -/
theorem matrixEquiv_upper (f : LU ℝ I) :
    Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.upper f) = upper f := by
  ext i j
  obtain ⟨hd, hm⟩ := flatIdx_div_mod i j
  simp only [Impl.LinearAlgebra.LU.upper, matrixEquiv_reindex, ent_ofFn, hd, hm, upper,
    Matrix.of_apply, Fin.le_def]
  split_ifs with h1
  · have := get_reindex_flatIdx f.lu i j i.2 j.2
    simpa using this
  · rfl

/-- `factor` computes a pivoted LU factorization, for the unpacked factors: if `factor A = some f`,
then the row map of `f` is a bijection, `Impl.LinearAlgebra.LU.lower f` is unit lower triangular,
`Impl.LinearAlgebra.LU.upper f` is upper triangular with a nonzero diagonal, and `L * U = P A`,
i.e. `(L * U) i j = A (rowPerm f i) j`.
Proof: routine (`factor_spec_packed` with `matrixEquiv_lower` and `matrixEquiv_upper`; the
triangularity and the unit diagonal follow from the definitions of `lower` and `upper`). -/
theorem factor_spec (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    Function.Bijective (rowPerm f) ∧
      (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.lower f)).IsLowerTriangular ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.lower f) i i = 1) ∧
      (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.upper f)).IsUpperTriangular ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.upper f) i i ≠ 0) ∧
      Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.lower f) *
          Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.LU.upper f) =
        Matrix.of fun i j => Tensor.matrixEquiv (K := ℝ) A (rowPerm f i) j := by
  obtain ⟨hbij, hdiag, hLU⟩ := factor_spec_packed A f h
  rw [matrixEquiv_lower, matrixEquiv_upper]
  refine ⟨hbij, ?_, fun i => ?_, ?_, hdiag, hLU⟩
  · intro i j hij
    have hij' : i < j := hij
    simp [lower, hij'.not_gt, hij'.ne]
  · simp [lower]
  · intro i j hij
    have hij' : j < i := hij
    simp [upper, hij'.not_ge]

/-! ### The determinant -/

/-- `permSign` computes the sign of the permutation `σ` whose row map is `perm`: the loops
multiply `-1` for every inversion `i < j`, `σ j < σ i`, and by injectivity an inversion is a pair
with `¬ σ i < σ j`, which is Mathlib's `Equiv.Perm.sign_eq_prod_prod_Ioi`.
Proof: routine (`forAllIn'_mul_prod` for the inner and the outer loop). -/
theorem permSign_eq (σ : Equiv.Perm (Fin nI)) (perm : Vector (Fin nI) nI)
    (h : ∀ i : Fin nI, perm[(i : ℕ)] = σ i) :
    (LU.permSign nI perm : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  unfold LU.permSign
  simp only [Id.run, bind_pure]
  have hinner : ∀ (i : ℕ) (hi : i ∈ (0...nI : Std.Rco ℕ)) (acc : ℝ),
      Meta.ForAll.ForAllIn'.forAllIn' ((i + 1)...nI : Std.Rco ℕ) acc
        (fun j hj (s : ℝ) => (pure (if perm[j] < perm[i] then -s else s) : Id ℝ)) =
      acc * ∏ m : Fin nI, if i + 1 ≤ (m : ℕ) ∧ (m : ℕ) < nI then
        (if σ ⟨i, (Std.Rco.mem_iff.mp hi).2⟩ < σ m then 1 else -1) else 1 := by
    intro i hi acc
    have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
    refine forAllIn'_mul_prod (i + 1) nI (by omega) le_rfl acc _ _ ?_
    intro j hj s
    have hj' : j < nI := (Std.Rco.mem_iff.mp hj).2
    have e1 : perm[j] = σ ⟨j, hj'⟩ := h ⟨j, hj'⟩
    have e2 : perm[i] = σ ⟨i, hi'⟩ := h ⟨i, hi'⟩
    have hne : (⟨j, hj'⟩ : Fin nI) ≠ ⟨i, hi'⟩ := fun e => by
      have := congrArg Fin.val e
      have := (Std.Rco.mem_iff.mp hj).1
      simp_all
    show (if perm[j] < perm[i] then -s else s) = _
    rw [e1, e2]
    by_cases hlt : σ ⟨j, hj'⟩ < σ ⟨i, hi'⟩
    · have : ¬ σ ⟨i, hi'⟩ < σ ⟨j, hj'⟩ := not_lt.mpr hlt.le
      simp [hlt, this]
    · have : σ ⟨i, hi'⟩ < σ ⟨j, hj'⟩ := lt_of_le_of_ne (not_lt.mp hlt)
        (fun e => hne (σ.injective e).symm)
      simp [hlt, this]
  rw [forAllIn'_mul_prod 0 nI (Nat.zero_le _) le_rfl 1
    (fun i : Fin nI => ∏ m : Fin nI, if (i : ℕ) + 1 ≤ (m : ℕ) ∧ (m : ℕ) < nI then
        (if σ i < σ m then (1 : ℝ) else -1) else 1) _ ?_]
  · rw [Equiv.Perm.sign_eq_prod_prod_Ioi, one_mul]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Nat.zero_le, Fin.is_lt, and_true]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun m _ => by split_ifs <;> simp
    ext m
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.lt_def]
    omega
  · intro i hi acc
    exact hinner i hi acc

/-- `Impl.LinearAlgebra.LU.det f` is the sign of the permutation `σ` of the row map of `f` times
the product of the diagonal of `upper f`.
Proof: routine (`permSign_eq` for the starting value and `forAllIn'_mul_prod` for the product
loop, whose factor `i` is the entry `(i, i)` of the flat copy of `f.lu`). -/
theorem det_eq_sign_mul (f : LU ℝ I) (σ : Equiv.Perm (Fin nI)) (h : ∀ i, rowPerm f i = σ i) :
    LU.det f = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, upper f i i := by
  unfold LU.det
  simp only [Id.run, bind_pure]
  rw [forAllIn'_mul_prod 0 nI (Nat.zero_le _) le_rfl (LU.permSign nI f.perm)
    (fun i : Fin nI => upper f i i) _ ?_]
  · rw [permSign_eq σ f.perm h]
    simp
  · intro i hi acc
    have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
    show acc * (f.lu.reindex (J := Fin (nI * nI))).get (LU.flatIdx nI i i hi' hi') = _
    rw [get_reindex_flatIdx]
    simp [upper]

/-- `LU.det` computes the determinant: if `factor A = some f`, then `LU.det f` is the determinant
of `A`.
Proof: routine (`factor_spec` gives the bijective row map and `L U = P A`, `det_eq_sign_mul`
the formula for `LU.det f`, and `Theory.LinearAlgebra.LU.det_eq_of_lu` the determinant of `A`). -/
theorem det_eq (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    LU.det f = (Tensor.matrixEquiv (K := ℝ) A).det := by
  obtain ⟨hbij, hL, hL1, hU, hdiag, hLU⟩ := factor_spec A f h
  rw [matrixEquiv_lower] at hL hL1 hLU
  rw [matrixEquiv_upper] at hU hLU
  let σ : Equiv.Perm (Fin nI) := Equiv.ofBijective (rowPerm f) hbij
  rw [det_eq_sign_mul f σ (fun i => rfl),
    Theory.LinearAlgebra.LU.det_eq_of_lu σ _ (lower f) (upper f) hL hL1 hU hLU]

/-- Partial pivoting fails only for singular matrices: `factor A` succeeds iff `A` is invertible.
Proof: routine (`⇒`: `factor_spec` and `Theory.LinearAlgebra.LU.det_eq_of_lu` give
`det A = ±∏ U i i ≠ 0`; `⇐`: `factorLoop_isSome` from `factorInv_zero`, which uses
`pivotRow_isPartialPivot` and `Theory.LinearAlgebra.LU.exists_pivot_of_isUnit`). -/
theorem factor_isSome_iff (A : ℝ^[I, I]) :
    (LU.factor A).isSome ↔ IsUnit (Tensor.matrixEquiv (K := ℝ) A) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hbij, hL, hL1, hU, hdiag, hLU⟩ := factor_spec A f hf
    rw [matrixEquiv_lower] at hL hL1 hLU
    rw [matrixEquiv_upper] at hU hLU hdiag
    let σ : Equiv.Perm (Fin nI) := Equiv.ofBijective (rowPerm f) hbij
    rw [Matrix.isUnit_iff_isUnit_det,
      Theory.LinearAlgebra.LU.det_eq_of_lu σ _ (lower f) (upper f) hL hL1 hU hLU,
      isUnit_iff_ne_zero]
    exact mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i)
  · intro hA
    have h := factorLoop_isSome _ hA nI 0 _ _ (by omega) (factorInv_zero A)
    unfold LU.factor
    dsimp only
    split
    · rename_i hnone
      rw [hnone] at h
      exact absurd h (by simp)
    · simp

/-- The LU correctness lemma: if `factor A = some f`, then `solve f b` solves `A x = b`.
Proof: routine (`finvecEquiv_vecMatMul` moves to `Matrix`; `solveUpper_spec` and
`solveLower_spec` give `L (U x) = P b`, `factor_spec_packed` turns `L U` into `P A`, and `rowPerm f` is
onto). -/
theorem mulVec_solve (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) (b : ℝ^[I]) :
    A *ᵥ LU.solve f b = b := by
  obtain ⟨hbij, hdiag, hLU⟩ := factor_spec_packed A f h
  apply (Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).injective
  rw [Tensor.finvecEquiv_vecMatMul]
  have hU := solveUpper_spec f (LU.solveLower f b) hdiag
  have hL := solveLower_spec f b
  have hP : ∀ i, (Tensor.matrixEquiv (K := ℝ) A).mulVec
      (Tensor.finvecEquiv (K := ℝ) (LU.solve f b)) (rowPerm f i) =
      Tensor.finvecEquiv (K := ℝ) b (rowPerm f i) := by
    intro i
    have e := congrFun (Matrix.mulVec_mulVec
      (Tensor.finvecEquiv (K := ℝ) (LU.solve f b)) (lower f) (upper f)) i
    rw [LU.solve, hU, hL, hLU] at e
    simp only at e
    rw [e]
    simp [Matrix.mulVec, dotProduct, LU.solve]
  funext k
  obtain ⟨i, rfl⟩ := hbij.2 k
  exact hP i


end SciLeanReborn.Spec.LinearAlgebra.LU
