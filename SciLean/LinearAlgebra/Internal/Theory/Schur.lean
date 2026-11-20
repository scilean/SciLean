module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hessenberg and quasi-upper-triangular matrices

The shapes of the factors of `LinearAlgebra.Hessenberg` and `LinearAlgebra.Schur`. Mathlib only:
no NumLean, no `Impl`.

Mathlib has `Matrix.IsUpperTriangular` (the complex Schur form) and `Matrix.BlockTriangular`, but
no Hessenberg shape. A quasi-upper-triangular matrix is `Matrix.BlockTriangular` for the block
index that numbers its `1 × 1` and `2 × 2` diagonal blocks, so that
`Matrix.BlockTriangular.charpoly` factors its characteristic polynomial over the blocks; the
predicate below is stated directly on the subdiagonal instead, since the block index depends on
the matrix.

The eigenvalues of a quasi-upper-triangular `T` (in namespace `Theory.LinearAlgebra.Schur`):
`blockEigs T` is the Theory mirror of `Impl.LinearAlgebra.Schur.eigenvalues`, as `⟨re, im⟩`. It
reads the rows greedily from the top through the skip flag `secondRow` and the `2 × 2` values
`blockVal`, with the Impl's formulas and `Real.sqrt`. `ent T i j` is the total entry reader (`0`
out of range), shared with `Theory/QRAlgorithm.lean`. `blockIdx T` (the first row of the block of
row `i`) makes `T` block triangular (`blockTriangular_blockIdx`). Each block's characteristic
polynomial over `ℂ` is the product of `X - λ` over its rows (`charpoly_block`, with `blockVal_add`
and `blockVal_mul` for `2 × 2` blocks of either sign of `δ`). Hence
`charpoly_map_eq_prod_blockEigs`: `T.charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (blockEigs T i))`.
`charpoly_eq_of_orthogonal_conj`: `A = Q T Qᵀ` with `Q` orthogonal gives `A.charpoly = T.charpoly`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

/-- `H` is upper Hessenberg: the entries below the first subdiagonal are zero, `H i j = 0` for
`i > j + 1`. -/
def IsUpperHessenberg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) + 1 < i → H i j = 0

/-- `T` is quasi-upper-triangular (the real Schur form): upper Hessenberg, and no two consecutive
subdiagonal entries `T (i + 1) i` and `T (i + 2) (i + 1)` are both nonzero. Then `T` is block
upper triangular with `1 × 1` diagonal blocks and `2 × 2` diagonal blocks, a `2 × 2` block at
rows `i, i + 1` exactly where `T (i + 1) i ≠ 0`. Every upper triangular matrix is
quasi-upper-triangular. -/
def IsQuasiUpperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUpperHessenberg T ∧
    ∀ i j k : Fin n, (j : ℕ) = i + 1 → (k : ℕ) = i + 2 → T j i = 0 ∨ T k j = 0

end SciLean.LinearAlgebra

namespace SciLean.Theory.LinearAlgebra.Schur

open SciLean.LinearAlgebra

/-- Schur's theorem: every complex square matrix is unitarily similar to an upper triangular
matrix, `A = U T Uᴴ`.
Proof: hard (not in Mathlib for matrices: induction on `n`, with a unit eigenvector from
`Module.End.exists_eigenvalue` extended to an orthonormal basis
(`Orthonormal.exists_orthonormalBasis_extension`) and the theorem for the compression to its
orthogonal complement; the reindexing between `Fin (n + 1)` and `Fin 1 ⊕ Fin n` is the work). -/
theorem schur_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ T : Matrix (Fin n) (Fin n) ℂ,
      T.IsUpperTriangular ∧ A = U * T * star U := by
  induction n with
  | zero => exact ⟨1, one_mem _, A, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toEuclideanLin A)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 := hv.2
    have hAv := hv.apply_eq_smul
    set u : EuclideanSpace ℂ (Fin (n+1)) := ((‖v‖ : ℂ)⁻¹) • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, hv0]
    have hon : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict fun _ => u) :=
      ⟨fun _ => hu, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hb0 : b 0 = u := hb 0 rfl
    set W := (EuclideanSpace.basisFun (Fin (n+1)) ℂ).toBasis.toMatrix b
    have hW : W ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ := (EuclideanSpace.basisFun _ _).toMatrix_orthonormalBasis_mem_unitary b
    have hWij : ∀ i j, W i j = b j i := fun i j => by simp [W, Module.Basis.toMatrix_apply]
    have hAu : Matrix.toEuclideanLin A u = μ • u := by
      simp only [u, map_smul, hAv]; rw [smul_comm]
    have hcol : ∀ k, (A * W) k 0 = μ * u k := by
      intro k
      have := congrArg (fun x : EuclideanSpace ℂ (Fin (n+1)) => x k) hAu
      simp only [Matrix.mul_apply, hWij, hb0]
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
    have hB : ∀ i : Fin n, (star W * A * W) i.succ 0 = 0 := by
      intro i
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hcol, Matrix.star_apply, hWij]
      have ho := b.orthonormal
      rw [orthonormal_iff_ite] at ho
      have h := ho i.succ 0
      rw [ite_eq_right_iff.2 (fun h' => absurd h' (Fin.succ_ne_zero i)), hb0] at h
      simp only [PiLp.inner_apply, RCLike.inner_apply] at h
      rw [show (0 : ℂ) = μ * 0 by simp, ← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.star_def]; ring
    set B := star W * A * W with hBdef
    obtain ⟨U', hU', T', hT', hB'⟩ := ih (B.submatrix Fin.succ Fin.succ)
    -- `V = diag(1, U')`
    let V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hU'1 : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.1 hU'
    have hU'2 : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.1 hU'
    have hV : V ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
      · have := congrFun (congrFun hU'2 i') j'
        simpa [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
    have hW1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
    have hW2 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hW
    have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.1 hV
    have hT'' : star U' * B.submatrix Fin.succ Fin.succ * U' = T' := by
      rw [hB', show star U' * (U' * T' * star U') * U' = (star U' * U') * T' * (star U' * U') by
        simp only [Matrix.mul_assoc], hU'1, Matrix.one_mul, Matrix.mul_one]
    refine ⟨W * V, mul_mem hW hV, star V * B * V, ?_, ?_⟩
    · intro i j hji
      induction i using Fin.cases with
      | zero => exact absurd hji (Fin.not_lt_zero _)
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Fin.sum_univ_succ]
          simp [V, hB]
        | succ j' =>
          have hlt : j' < i' := Fin.succ_lt_succ_iff.1 hji
          rw [← hT' hlt, ← hT'']
          simp [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix_apply]
    · calc A = W * B * star W := by
            rw [hBdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1, Matrix.one_mul,
              Matrix.mul_assoc, hW1, Matrix.mul_one]
        _ = W * V * (star V * B * V) * star (W * V) := by
            rw [star_mul]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc V (star V), hV1, Matrix.one_mul,
              ← Matrix.mul_assoc V (star V), hV1, Matrix.one_mul]

/-- Schur's theorem, real form: every real square matrix is orthogonally similar to a
quasi-upper-triangular matrix, `A = Q T Qᵀ` (`IsQuasiUpperTriangular`).
Proof: hard (induction on `n` as `schur_theorem`, splitting off a real invariant subspace of
dimension `1` (a real eigenvalue and eigenvector) or `2` (for a nonreal eigenvalue with
eigenvector `u + i v`, the span of `u` and `v`), so that the diagonal blocks are `1 × 1` or
`2 × 2`; it does not follow from `schur_theorem` directly, since `U` is complex). -/
theorem schur_theorem_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
      IsQuasiUpperTriangular T ∧ A = Q * T * Matrix.transpose Q :=
  sorry

/-! ### The eigenvalues of a quasi-upper-triangular matrix -/

variable {n : ℕ}

/-- The entry `(i, j)` of `T`, `0` out of range.
Proof: not applicable (definition). -/
noncomputable def ent (T : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n then T ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- `ent` in range is the entry.
Proof: routine (unfold). -/
theorem ent_eq (T : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent T i j = T ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [ent, hi, hj]

/-- The skip flag of `Impl.LinearAlgebra.Schur.eigenvaluesCore`: row `i` is the second row of a
`2 × 2` block. The rows are read greedily from the top: row `i + 1` is a second row exactly when
row `i` is not one and `t[i+1, i] ≠ 0`.
Proof: not applicable (definition). -/
def secondRow (T : Matrix (Fin n) (Fin n) ℝ) : ℕ → Prop
  | 0 => False
  | i + 1 => ¬ secondRow T i ∧ i + 1 < n ∧ ent T (i + 1) i ≠ 0

/-- The two eigenvalues of the `2 × 2` block `[[a, b], [c, d]]` as `Impl…Schur.eigenvaluesCore`
reads them, the `first` one or the second: with `p = (a - d) / 2`, `δ = p² + b c`,
`mid = (a + d) / 2`, `(mid, ±√(-δ))` for `δ < 0` (positive imaginary part first) and
`(mid ± √δ, 0)` otherwise (`+` first).
Proof: not applicable (definition). -/
noncomputable def blockVal (a b c d : ℝ) (first : Bool) : ℂ :=
  let p : ℝ := (a - d) / 2
  let δ : ℝ := p * p + b * c
  let mid : ℝ := (a + d) / 2
  if δ < 0 then
    let w : ℝ := Real.sqrt (-δ)
    ⟨mid, if first then w else -w⟩
  else
    let w : ℝ := Real.sqrt δ
    ⟨if first then mid + w else mid - w, 0⟩

open Classical in
/-- The eigenvalues read from the diagonal blocks of `T`, the Theory mirror of
`Impl.LinearAlgebra.Schur.eigenvalues` (as `⟨re, im⟩`): the rows are read greedily from the top
(`secondRow`); a row that starts a `2 × 2` block (`t[i+1, i] ≠ 0`) gets the first value of
`blockVal` of the block and its second row the second value; any other row `i` gets `t[i, i]`.
Proof: not applicable (definition). -/
noncomputable def blockEigs (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℂ :=
  if secondRow T i then
    blockVal (ent T (i - 1) (i - 1)) (ent T (i - 1) i) (ent T i (i - 1)) (ent T i i) false
  else if (i : ℕ) + 1 < n ∧ ent T (i + 1) i ≠ 0 then
    blockVal (ent T i i) (ent T i (i + 1)) (ent T (i + 1) i) (ent T (i + 1) (i + 1)) true
  else ⟨T i i, 0⟩

/-- The two values of `blockVal` add up to the trace `a + d` of the block.
Proof: routine (unfold; `Complex.ext`). -/
theorem blockVal_add (a b c d : ℝ) :
    blockVal a b c d true + blockVal a b c d false = (a : ℂ) + d := by
  unfold blockVal
  dsimp only
  by_cases h : (a - d) / 2 * ((a - d) / 2) + b * c < 0
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    apply Complex.ext <;> simp
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    apply Complex.ext <;> simp

/-- The two values of `blockVal` multiply to the determinant `a d - b c` of the block.
Proof: routine (unfold; `Complex.ext`; `w² = -δ` or `w² = δ` by `Real.mul_self_sqrt`). -/
theorem blockVal_mul (a b c d : ℝ) :
    blockVal a b c d true * blockVal a b c d false = (a : ℂ) * d - b * c := by
  unfold blockVal
  dsimp only
  by_cases h : (a - d) / 2 * ((a - d) / 2) + b * c < 0
  · have hw := Real.mul_self_sqrt (show 0 ≤ -((a - d) / 2 * ((a - d) / 2) + b * c) by linarith)
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    generalize Real.sqrt (-((a - d) / 2 * ((a - d) / 2) + b * c)) = w at hw ⊢
    apply Complex.ext <;> simp <;> nlinarith [hw]
  · have hw := Real.mul_self_sqrt (show 0 ≤ (a - d) / 2 * ((a - d) / 2) + b * c by linarith)
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    generalize Real.sqrt ((a - d) / 2 * ((a - d) / 2) + b * c) = w at hw ⊢
    apply Complex.ext
    · simp
      nlinarith [hw]
    · simp

/-- Orthogonally similar matrices have the same characteristic polynomial: `A = Q T Qᵀ` with `Q`
orthogonal.
Proof: routine (`Q` is a unit with `Q⁻¹ = Qᵀ`; `Matrix.charpoly_units_conj`). -/
theorem charpoly_eq_of_orthogonal_conj {A Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = Q * T * Q.transpose) :
    A.charpoly = T.charpoly := by
  have h1 : Q * Q.transpose = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 : Q.transpose * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨Q, Q.transpose, h1, h2⟩
  have hinv : (u.val)⁻¹ = Q.transpose := Matrix.inv_eq_right_inv h1
  rw [hA, show Q * T * Q.transpose = u.val * T * (u.val)⁻¹ by rw [hinv]]
  exact Matrix.charpoly_units_conj u T

/-! #### The block index of a quasi-upper-triangular matrix -/

/-- A second row `i` has `0 < i < n` and `t[i, i-1] ≠ 0`, and row `i - 1` is not a second row.
Proof: routine (unfold `secondRow`). -/
theorem secondRow_spec {T : Matrix (Fin n) (Fin n) ℝ} {i : ℕ} (h : secondRow T i) :
    ∃ k, i = k + 1 ∧ ¬ secondRow T k ∧ k + 1 < n ∧ ent T (k + 1) k ≠ 0 := by
  cases i with
  | zero => exact absurd h id
  | succ k => exact ⟨k, rfl, h⟩

/-- For a quasi-upper-triangular `T`, a row `j` with `t[j+1, j] ≠ 0` is not a second row (its
block starts at `j`), and row `j + 1` is one.
Proof: routine (a second row `j` has `t[j, j-1] ≠ 0`, and two consecutive nonzero subdiagonal
entries contradict `IsQuasiUpperTriangular`). -/
theorem secondRow_of_ne {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsQuasiUpperTriangular T) {j : ℕ}
    (hj : j + 1 < n) (hne : ent T (j + 1) j ≠ 0) : ¬ secondRow T j ∧ secondRow T (j + 1) := by
  have hnot : ¬ secondRow T j := by
    intro h
    obtain ⟨k, rfl, -, hk, hk0⟩ := secondRow_spec h
    rcases hT.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ ⟨k + 2, hj⟩ rfl rfl with h1 | h1
    · exact hk0 (by rw [ent_eq T hk (by omega)]; exact h1)
    · exact hne (by rw [ent_eq T hj hk]; exact h1)
  exact ⟨hnot, hnot, hj, hne⟩

open Classical in
/-- The block index of row `i`: the first row of its diagonal block (`i - 1` for a second row,
`i` otherwise).
Proof: not applicable (definition). -/
noncomputable def blockIdx (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℕ :=
  if secondRow T i then (i : ℕ) - 1 else i

/-- A quasi-upper-triangular `T` is block triangular for its block index.
Proof: routine (`blockIdx j < blockIdx i` forces `i > j`; for `i > j + 1` it is the Hessenberg
shape, and `i = j + 1` with `t[i, j] ≠ 0` would make `i` a second row with the block index of `j`,
`secondRow_of_ne`). -/
theorem blockTriangular_blockIdx {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsQuasiUpperTriangular T) :
    T.BlockTriangular (blockIdx T) := by
  intro i j hij
  have hbi : blockIdx T i ≤ i ∧ (i : ℕ) ≤ blockIdx T i + 1 := by
    unfold blockIdx; split_ifs <;> omega
  have hbj : blockIdx T j ≤ j ∧ (j : ℕ) ≤ blockIdx T j + 1 := by
    unfold blockIdx; split_ifs <;> omega
  have hji : (j : ℕ) < i := by
    by_contra hc
    rcases Nat.lt_or_ge (i : ℕ) j with h | h
    · omega
    · have e : i = j := Fin.ext (by omega)
      subst e
      exact lt_irrefl _ hij
  by_cases h2 : (j : ℕ) + 1 < i
  · exact hT.1 i j h2
  · by_contra hne
    have hi : (i : ℕ) = j + 1 := by omega
    have hent : ent T (j + 1) j ≠ 0 := by
      rw [ent_eq T (by omega) j.2]
      convert hne using 2
      exact Fin.ext hi.symm
    obtain ⟨h1, h2'⟩ := secondRow_of_ne hT (by omega) hent
    have e1 : blockIdx T j = j := by simp [blockIdx, h1]
    have e2 : blockIdx T i = j := by
      simp [blockIdx, hi, h2']
    omega

/-- A block index `a` is the first row of its block: `a < n` and `a` is not a second row.
Proof: routine (`secondRow_spec`). -/
theorem blockIdx_start {T : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) :
    blockIdx T i < n ∧ ¬ secondRow T (blockIdx T i) := by
  unfold blockIdx
  split_ifs with h
  · obtain ⟨k, hk, hk1, -⟩ := secondRow_spec h
    refine ⟨by omega, ?_⟩
    rw [hk, Nat.add_sub_cancel]
    exact hk1
  · exact ⟨i.2, h⟩

/-- The rows of the block starting at `a` (not a second row): `a`, and `a + 1` when that is a
second row.
Proof: routine (unfold `blockIdx`; `secondRow_spec`). -/
theorem blockIdx_eq_iff {T : Matrix (Fin n) (Fin n) ℝ} {a : ℕ} (ha : ¬ secondRow T a)
    (i : Fin n) : blockIdx T i = a ↔ (i : ℕ) = a ∨ ((i : ℕ) = a + 1 ∧ secondRow T (a + 1)) := by
  unfold blockIdx
  split_ifs with h
  · obtain ⟨k, hk, -⟩ := secondRow_spec h
    constructor
    · intro e
      right
      refine ⟨by omega, ?_⟩
      have : (i : ℕ) = a + 1 := by omega
      rw [← this]; exact h
    · rintro (e | ⟨e, -⟩)
      · exact absurd (e ▸ h) ha
      · omega
  · constructor
    · exact Or.inl
    · rintro (e | ⟨e, he⟩)
      · exact e
      · exact absurd (e ▸ he) h

/-! #### The characteristic polynomial over the blocks -/

open Polynomial in
/-- The characteristic polynomial of the diagonal block that starts at `a` (mapped to `ℂ`) is the
product of `X - λ` over its rows `i`, with `λ = blockEigs T i`: `X - t[a, a]` for a `1 × 1` block,
and `X² - (a + d) X + (a d - b c) = (X - λ₁)(X - λ₂)` for a `2 × 2` block.
Proof: routine (`1 × 1`: the block is upper triangular, `Matrix.charpoly_of_isUpperTriangular`;
`2 × 2`: reindex to `Fin 2`, `Matrix.charpoly_fin_two`, `blockVal_add`, `blockVal_mul`;
`Finset.prod_subtype`). -/
theorem charpoly_block {T : Matrix (Fin n) (Fin n) ℝ} {a : ℕ} (ha : a < n)
    (hs : ¬ secondRow T a) :
    ((T.map (algebraMap ℝ ℂ)).toSquareBlock (blockIdx T) a).charpoly =
      ∏ i ∈ Finset.univ.filter (fun i => blockIdx T i = a), (X - C (blockEigs T i)) := by
  rw [Finset.prod_subtype (p := fun i => blockIdx T i = a) _ (fun i => by simp)]
  by_cases h2 : secondRow T (a + 1)
  · obtain ⟨k, hk, -, hk1, hne⟩ := secondRow_spec h2
    have hka : k = a := by omega
    subst hka
    let xa : {i : Fin n // blockIdx T i = k} :=
      ⟨⟨k, ha⟩, (blockIdx_eq_iff hs _).mpr (Or.inl rfl)⟩
    let xb : {i : Fin n // blockIdx T i = k} :=
      ⟨⟨k + 1, hk1⟩, (blockIdx_eq_iff hs _).mpr (Or.inr ⟨rfl, h2⟩)⟩
    have hinj : Function.Injective ![xa, xb] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [xa, xb, Subtype.ext_iff, Fin.ext_iff]
    have hsurj : Function.Surjective ![xa, xb] := by
      intro x
      rcases (blockIdx_eq_iff hs x.1).mp x.2 with e | ⟨e, -⟩
      · exact ⟨0, Subtype.ext (Fin.ext e.symm)⟩
      · exact ⟨1, Subtype.ext (Fin.ext e.symm)⟩
    let e : Fin 2 ≃ {i : Fin n // blockIdx T i = k} := Equiv.ofBijective _ ⟨hinj, hsurj⟩
    rw [← Matrix.charpoly_reindex e.symm, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, ← e.prod_comp, Fin.prod_univ_two]
    have hl1 : blockEigs T ⟨k, ha⟩ = blockVal (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
        (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩) true := by
      have hc : (k : ℕ) + 1 < n ∧ ent T (k + 1) k ≠ 0 := ⟨hk1, hne⟩
      have hc' : (k + 1 < n ∧ ent T (k + 1) k ≠ 0) = True := eq_true hc
      simp only [blockEigs, hs, hc', ↓reduceIte]
      rw [ent_eq T ha ha, ent_eq T ha hk1, ent_eq T hk1 ha, ent_eq T hk1 hk1]
    have hl2 : blockEigs T ⟨k + 1, hk1⟩ = blockVal (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
        (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩) false := by
      simp only [blockEigs, h2, ↓reduceIte, Nat.add_sub_cancel]
      rw [ent_eq T ha ha, ent_eq T ha hk1, ent_eq T hk1 ha, ent_eq T hk1 hk1]
    have he0 : e 0 = xa := rfl
    have he1 : e 1 = xb := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he0, he1,
      Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.map_apply, xa, xb, hl1, hl2]
    have hsum := blockVal_add (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
      (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩)
    have hprod := blockVal_mul (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
      (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩)
    simp only [Complex.coe_algebraMap]
    rw [← hsum, ← hprod]
    simp only [C_add, C_mul]
    ring
  · have hup : ((T.map (algebraMap ℝ ℂ)).toSquareBlock (blockIdx T) a).IsUpperTriangular := by
      intro x y hxy
      exfalso
      have hx := (blockIdx_eq_iff hs x.1).mp x.2
      have hy := (blockIdx_eq_iff hs y.1).mp y.2
      have hx' : (x.1 : ℕ) = a := hx.resolve_right fun h => h2 h.2
      have hy' : (y.1 : ℕ) = a := hy.resolve_right fun h => h2 h.2
      have : x = y := Subtype.ext (Fin.ext (hx'.trans hy'.symm))
      subst this
      exact lt_irrefl _ hxy
    rw [Matrix.charpoly_of_isUpperTriangular _ hup]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx' : (x.1 : ℕ) = a :=
      ((blockIdx_eq_iff hs x.1).mp x.2).resolve_right fun h => h2 h.2
    have hs' : ¬ secondRow T (x.1 : ℕ) := by rw [hx']; exact hs
    have hc : ¬ ((x.1 : ℕ) + 1 < n ∧ ent T (x.1 + 1) x.1 ≠ 0) := by
      rintro ⟨h1, h3⟩
      have h4 : secondRow T ((x.1 : ℕ) + 1) := ⟨hs', h1, h3⟩
      rw [hx'] at h4
      exact h2 h4
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.map_apply, blockEigs, hs', hc,
      ↓reduceIte]
    rfl

open Polynomial in
/-- The characteristic polynomial of a quasi-upper-triangular `T`, mapped to `ℂ`, is the product of
`X - λᵢ` over the eigenvalues `λᵢ = blockEigs T i` read from its diagonal blocks.
Proof: routine (`T` is block triangular for `blockIdx` (`blockTriangular_blockIdx`), so its
characteristic polynomial is the product over the blocks (`Matrix.BlockTriangular.charpoly`, after
`Matrix.charpoly_map`); each block is `charpoly_block`; `Finset.prod_fiberwise_of_maps_to`
regroups the product). -/
theorem charpoly_map_eq_prod_blockEigs {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsQuasiUpperTriangular T) :
    T.charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (blockEigs T i)) := by
  have hbt : (T.map (algebraMap ℝ ℂ)).BlockTriangular (blockIdx T) := by
    intro i j hij
    simp [blockTriangular_blockIdx hT hij]
  rw [← Matrix.charpoly_map, hbt.charpoly,
    ← Finset.prod_fiberwise_of_maps_to (g := blockIdx T)
      (t := Finset.image (blockIdx T) Finset.univ)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  refine Finset.prod_congr rfl fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨h1, h2⟩ := blockIdx_start (T := T) i
  exact charpoly_block h1 h2

end SciLean.Theory.LinearAlgebra.Schur
