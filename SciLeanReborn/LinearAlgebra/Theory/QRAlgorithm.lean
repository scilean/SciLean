module

public import SciLeanReborn.LinearAlgebra.Theory.Francis
public import SciLeanReborn.LinearAlgebra.Theory.Hessenberg

/-!
# Theory: the shifted QR iteration as a recurrence

Mathlib only: no NumLean, no `Impl`. The control flow of `Impl.LinearAlgebra.Schur` (`scan`,
`finishBlock`, `finishPair`, `inner`, `qrStep`, `outer`, `iterate`) mirrored at `ℝ` on a state
record `QRState n` of matrices and naturals (`T`, `Q`, the window `[lo, hi)`, `its`, `kdefl`, and
`conv : Bool`). The work vector of the Impl is not part of the state, and the proof fields of the
Impl state (`lo ≤ hi ≤ n`) are part of the invariant instead. Entries are read through the total
`ent T i j` (`0` out of range), so the control flow carries no bound proofs; the two kernels that
need them (`lanv2T`, `francisStepT`) are guarded by a `dite` on the bound, whose `else` branch is
never taken under the invariant.

* `scanT`: `deflationIndexT` scans `i = hi - 2` down to `lo` (the loop `deflSearch`, with its found
  flag as an `Option`) for the first `negligibleT` subdiagonal entry
  (`t[i+1, i] = 0 ∨ |t[i+1, i]| ≤ tol (|t[i, i]| + |t[i+1, i+1]|)`); at it `t[i+1, i] := 0`,
  `lo := i + 1`, `kdefl := 0`.
* `finishBlockT` (`hi := lo`, `lo := 0`, `kdefl := 0`) and `finishPairT` (`lanv2T` at row `lo`,
  then `finishBlockT`).
* `innerT` (fuel `n + 1`): `scanT`, then `hi = 0` leaves, `hi - lo = 1` or `2` finishes the block
  and continues, otherwise leaves.
* `qrStepT`: `francisStepT` with `exc = decide (0 < kdefl ∧ kdefl % 10 = 0)`, `its + 1`,
  `kdefl + 1`.
* `outerT` (fuel `maxIt + 1`): `innerT … (n + 1)`, then `hi = 0` stops with `conv := true`,
  `its = maxIt` stops, otherwise `qrStepT` and continue.
* `schurT A tol maxIter` starts from the `(H, Q)` of `hessLoop A 1 (n - 2)` with the limit
  `maxItersT n maxIter` (`30 n` for `0`).

`SchurInv` is the structural invariant: `Qᵀ Q = 1`, `T` upper Hessenberg, `lo ≤ hi ≤ n`,
`T[lo, lo-1] = 0`, `T[hi, hi-1] = 0` (where these entries exist), the finished part `[hi, n)` is
quasi-triangular (no two consecutive nonzero subdiagonal entries from row `hi` on), and
`conv → hi = 0`. It holds at the start (`schurInv_init`, from `hessLoop_inv` and `hessLoop_final`)
and is kept by the scan (`scanT_inv`, which also says that the window left by the scan has no
negligible subdiagonal entry), the finished blocks (`finishBlockT_inv`, `finishPairT_inv` through
`lanv2T_eq_conj` and the rotation lemmas of `Theory/Rotation.lean`), the Francis step
(`qrStepT_inv`, through `francisStep_spec` and `francisStepT_similar`) and both loops.
`schurT_structure`: for every `tol` and `maxIter`, `Q` is orthogonal, `T` is upper Hessenberg, and
on convergence (`hi = 0`) `T` is quasi-upper-triangular.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.Schur

open SciLeanReborn.LinearAlgebra SciLeanReborn.Theory.LinearAlgebra.Hessenberg Matrix

variable {n : ℕ}

/-! ### The control flow -/

/-- The state of the QR iteration at `ℝ`, the mirror of `Impl.LinearAlgebra.Schur.State` without
the work vector and the proof fields: `T`, `Q`, the window `[lo, hi)`, `its` (QR steps taken),
`kdefl` (QR steps since the last deflation or finished block) and `conv`.
Proof: not applicable (definition). -/
structure QRState (n : ℕ) where
  /-- The current `T`. -/
  T : Matrix (Fin n) (Fin n) ℝ
  /-- The accumulated `Q`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- The first row of the active window. -/
  lo : ℕ
  /-- The number of unfinished leading rows. -/
  hi : ℕ
  /-- QR steps taken. -/
  its : ℕ
  /-- QR steps since the last deflation or finished block. -/
  kdefl : ℕ
  /-- The iteration converged. -/
  conv : Bool

/-- The entry `(i, j)` of `T`, `0` out of range.
Proof: not applicable (definition). -/
noncomputable def ent (T : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n then T ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- `T` with the entry `(i, j)` set to `x` (unchanged if out of range).
Proof: not applicable (definition). -/
noncomputable def setEnt (T : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if (r : ℕ) = i ∧ (c : ℕ) = j then x else T r c

/-- The deflation test of `Impl.LinearAlgebra.Schur.negligible`: the subdiagonal entry `c` between
the diagonal entries `a` and `d` is negligible when `c = 0 ∨ |c| ≤ tol (|a| + |d|)`.
Proof: not applicable (definition). -/
def negligibleT (tol a c d : ℝ) : Prop := c = 0 ∨ |c| ≤ tol * (|a| + |d|)

/-- The deflation test of the subdiagonal entry `t[m+1, m]` of `T`, read through `ent`.
Proof: not applicable (definition). -/
def subNegl (tol : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Prop :=
  negligibleT tol (ent T m m) (ent T (m + 1) m) (ent T (m + 1) (m + 1))

open Classical in
/-- The loop of `Impl.LinearAlgebra.Schur.deflationIndex` as a recurrence: the found index after
the loop passes `j < k`, where the pass `j` (if nothing is found yet) tests the subdiagonal entry
at `i = hi - 2 - j` (`a = t[i, i]`, `c = t[i+1, i]`, `d = t[i+1, i+1]`; the Impl writes
`i + 1` as `hi - 1 - j`).
Proof: not applicable (definition). -/
noncomputable def deflSearch (tol : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (hi : ℕ) : ℕ → Option ℕ
  | 0 => none
  | j + 1 =>
    match deflSearch tol T hi j with
    | some i => some i
    | none => if subNegl tol T (hi - 2 - j) then some (hi - 2 - j) else none

/-- The deflation index of the window `[lo, hi)`: the loop `deflSearch` over the passes
`j < hi - lo - 1`, i.e. the largest `i ∈ [lo, hi - 1)` with a negligible `t[i+1, i]`.
Proof: not applicable (definition). -/
noncomputable def deflationIndexT (tol : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℕ) :
    Option ℕ :=
  deflSearch tol T hi (hi - lo - 1)

/-- The mirror of `Impl.LinearAlgebra.Schur.scan`: at the deflation index `i`, `t[i+1, i] := 0`,
`lo := i + 1` and `kdefl := 0`; otherwise nothing changes.
Proof: not applicable (definition). -/
noncomputable def scanT (tol : ℝ) (s : QRState n) : QRState n :=
  match deflationIndexT tol s.T s.lo s.hi with
  | none => s
  | some i => { s with T := setEnt s.T (i + 1) i 0, lo := i + 1, kdefl := 0 }

/-- The mirror of `Impl.LinearAlgebra.Schur.finishBlock`: `hi := lo`, `lo := 0`, `kdefl := 0`.
Proof: not applicable (definition). -/
def finishBlockT (s : QRState n) : QRState n :=
  { s with lo := 0, hi := s.lo, kdefl := 0 }

/-- The mirror of `Impl.LinearAlgebra.Schur.finishPair`: `lanv2T` at row `lo`, then
`finishBlockT`. (The bound `lo + 1 < n` holds under the invariant, as `lo + 2 = hi ≤ n`.)
Proof: not applicable (definition). -/
noncomputable def finishPairT (s : QRState n) : QRState n :=
  if h : s.lo + 1 < n then
    let r := lanv2T s.T s.Q s.lo h
    finishBlockT { s with T := r.1, Q := r.2 }
  else finishBlockT s

/-- The mirror of `Impl.LinearAlgebra.Schur.inner`, with fuel: `scanT`, then `hi = 0` leaves,
`hi - lo = 1` (`finishBlockT`) or `2` (`finishPairT`) continues, otherwise leaves.
Proof: not applicable (definition). -/
noncomputable def innerT (tol : ℝ) : ℕ → QRState n → QRState n
  | 0, s => s
  | fuel + 1, s =>
    let s := scanT tol s
    if s.hi = 0 then s
    else if s.hi - s.lo = 1 then innerT tol fuel (finishBlockT s)
    else if s.hi - s.lo = 2 then innerT tol fuel (finishPairT s)
    else s

/-- The mirror of `Impl.LinearAlgebra.Schur.qrStep`: `francisStepT` on the window with
`exc = decide (0 < kdefl ∧ kdefl % 10 = 0)`, then `its + 1` and `kdefl + 1`.
Proof: not applicable (definition). -/
noncomputable def qrStepT (s : QRState n) (h : s.lo + 3 ≤ s.hi ∧ s.hi ≤ n) : QRState n :=
  let exc : Bool := decide (0 < s.kdefl ∧ s.kdefl % 10 = 0)
  let r := francisStepT s.T s.Q s.lo s.hi h exc
  { s with T := r.1, Q := r.2, its := s.its + 1, kdefl := s.kdefl + 1 }

/-- The mirror of `Impl.LinearAlgebra.Schur.outer`, with fuel: `innerT … (n + 1)`, then `hi = 0`
stops with `conv := true`, `its = maxIt` stops, otherwise `qrStepT` and continue. (The Impl tests
`lo + 3 ≤ hi`; `hi ≤ n` holds under the invariant.)
Proof: not applicable (definition). -/
noncomputable def outerT (tol : ℝ) (maxIt : ℕ) : ℕ → QRState n → QRState n
  | 0, s => s
  | fuel + 1, s =>
    let s := innerT tol (n + 1) s
    if s.hi = 0 then { s with conv := true }
    else if s.its = maxIt then s
    else if h : s.lo + 3 ≤ s.hi ∧ s.hi ≤ n then outerT tol maxIt fuel (qrStepT s h)
    else s

/-- The iteration limit, the mirror of `Impl.LinearAlgebra.Schur.maxIters`: `maxIter`, or `30 n`
for `maxIter = 0`.
Proof: not applicable (definition). -/
def maxItersT (n maxIter : ℕ) : ℕ := if maxIter = 0 then 30 * n else maxIter

/-- The mirror of `Impl.LinearAlgebra.Schur.iterate`: `outerT` with fuel `maxIt + 1` from the
window `[0, n)`, `its = kdefl = 0`, `conv = false`.
Proof: not applicable (definition). -/
noncomputable def iterateT (tol : ℝ) (maxIt : ℕ) (T Q : Matrix (Fin n) (Fin n) ℝ) : QRState n :=
  outerT tol maxIt (maxIt + 1) ⟨T, Q, 0, n, 0, 0, false⟩

/-- The real Schur iteration at `ℝ`, the mirror of `Impl.LinearAlgebra.schur`: the Hessenberg
reduction `hessLoop A 1 (n - 2)`, then `iterateT` with the limit `maxItersT n maxIter`.
Proof: not applicable (definition). -/
noncomputable def schurT (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ) : QRState n :=
  iterateT tol (maxItersT n maxIter) (hessLoop A 1 (n - 2)).1 (hessLoop A 1 (n - 2)).2

/-! ### Entries and the scan -/

/-- `ent` reads the matrix in range.
Proof: routine (unfold). -/
theorem ent_fin (T : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ent T i j = T i j := by
  simp [ent]

/-- `setEnt` leaves every other entry, read through `ent`, unchanged.
Proof: routine (unfold both). -/
theorem ent_setEnt_of_ne (T : Matrix (Fin n) (Fin n) ℝ) {a b r c : ℕ} (x : ℝ)
    (h : r ≠ a ∨ c ≠ b) : ent (setEnt T a b x) r c = ent T r c := by
  unfold ent setEnt
  split_ifs with h1
  · have hne : ¬ (r = a ∧ c = b) := by omega
    simp only [Matrix.of_apply, hne, ↓reduceIte]
  · rfl

/-- A subdiagonal entry that is not negligible is nonzero.
Proof: routine (`negligibleT` contains `c = 0`; `ent_fin`). -/
theorem ne_zero_of_not_subNegl {tol : ℝ} {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} (hm : m + 1 < n)
    (h : ¬ subNegl tol T m) : T ⟨m + 1, hm⟩ ⟨m, by omega⟩ ≠ 0 := by
  intro e
  apply h
  left
  rw [← ent_fin T ⟨m + 1, hm⟩ ⟨m, by omega⟩] at e
  exact e

/-- The deflation search finds the first negligible entry from the bottom: `none` after `k`
passes means no pass `j < k` found one; `some i` means `i = hi - 2 - j` for a pass `j < k` whose
entry is negligible, and no earlier pass found one.
Proof: routine (induction on `k`, following the `match` of `deflSearch`). -/
theorem deflSearch_spec (tol : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (hi : ℕ) : ∀ k,
    (deflSearch tol T hi k = none → ∀ j < k, ¬ subNegl tol T (hi - 2 - j)) ∧
    (∀ i, deflSearch tol T hi k = some i → ∃ j < k, i = hi - 2 - j ∧ subNegl tol T i ∧
      ∀ j' < j, ¬ subNegl tol T (hi - 2 - j'))
  | 0 => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun i h => by simp [deflSearch] at h⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := deflSearch_spec tol T hi k
    rcases hk : deflSearch tol T hi k with _ | i
    · have hnone := ih1 hk
      by_cases hn : subNegl tol T (hi - 2 - k)
      · have e : deflSearch tol T hi (k + 1) = some (hi - 2 - k) := by
          simp [deflSearch, hk, hn]
        rw [e]
        refine ⟨fun h => by simp at h, fun i hi' => ?_⟩
        simp only [Option.some.injEq] at hi'
        subst hi'
        exact ⟨k, by omega, rfl, hn, hnone⟩
      · have e : deflSearch tol T hi (k + 1) = none := by
          simp [deflSearch, hk, hn]
        rw [e]
        refine ⟨fun _ j hj => ?_, fun i h => by simp at h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hnone j hj
        · subst hj; exact hn
    · have e : deflSearch tol T hi (k + 1) = some i := by
        simp [deflSearch, hk]
      rw [e]
      obtain ⟨j, hj, hij, hn, hprev⟩ := ih2 i hk
      refine ⟨fun h => by simp at h, fun i' h => ?_⟩
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨j, by omega, hij, hn, hprev⟩

/-! ### The invariant -/

/-- The structural invariant of the QR iteration: `Q` is orthogonal, `T` is upper Hessenberg,
`lo ≤ hi ≤ n`, `T[lo, lo-1] = 0` and `T[hi, hi-1] = 0` (where these entries exist), the finished
part is quasi-triangular (no two consecutive nonzero subdiagonal entries `T[p+1, p]`,
`T[p+2, p+1]` with `p ≥ hi`), and `conv` only with `hi = 0`.
Proof: not applicable (definition). -/
def SchurInv (s : QRState n) : Prop :=
  s.Qᵀ * s.Q = 1 ∧ IsUpperHessenberg s.T ∧ s.lo ≤ s.hi ∧ s.hi ≤ n ∧
    (∀ i c : Fin n, (i : ℕ) = s.lo → (c : ℕ) + 1 = s.lo → s.T i c = 0) ∧
    (∀ i c : Fin n, (i : ℕ) = s.hi → (c : ℕ) + 1 = s.hi → s.T i c = 0) ∧
    (∀ i j k : Fin n, s.hi ≤ (i : ℕ) → (j : ℕ) = i + 1 → (k : ℕ) = i + 2 →
      s.T j i = 0 ∨ s.T k j = 0) ∧
    (s.conv = true → s.hi = 0)

/-- The invariant at the start: the Hessenberg reduction gives `Qᵀ Q = 1` and `T` upper
Hessenberg, and with the window `[0, n)` the other parts are empty.
Proof: routine (`hessLoop_inv`, `hessLoop_final`). -/
theorem schurInv_init (A : Matrix (Fin n) (Fin n) ℝ) :
    SchurInv (⟨(hessLoop A 1 (n - 2)).1, (hessLoop A 1 (n - 2)).2, 0, n, 0, 0, false⟩ :
      QRState n) := by
  refine ⟨(hessLoop_inv A (n - 2)).1, (hessLoop_final A).1, Nat.zero_le _, le_rfl,
    fun i c _ hc => by simp at hc, fun i c hi _ => by have := i.2; simp at hi; omega,
    fun i j k hi _ _ => by have := i.2; simp at hi; omega, fun h => by simp at h⟩

/-- The scan keeps the invariant, `hi`, `Q`, `its` and `conv`, and leaves a window without a
negligible subdiagonal entry: a deflation writes `0` at `(i+1, i)` with `lo ≤ i`, `i + 2 ≤ hi`
and moves `lo` to `i + 1`, and every entry of the window below it was tested and is not
negligible.
Proof: routine (`deflSearch_spec` at `k = hi - lo - 1`; the write is below the window, so the
other entries are unchanged, `ent_setEnt_of_ne`). -/
theorem scanT_inv (tol : ℝ) (s : QRState n) (h : SchurInv s) :
    SchurInv (scanT tol s) ∧ (scanT tol s).hi = s.hi ∧ (scanT tol s).conv = s.conv ∧
      ∀ i : ℕ, (scanT tol s).lo ≤ i → i + 2 ≤ (scanT tol s).hi →
        ¬ subNegl tol (scanT tol s).T i := by
  obtain ⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, hconv⟩ := h
  obtain ⟨hnone, hsome⟩ := deflSearch_spec tol s.T s.hi (s.hi - s.lo - 1)
  unfold scanT
  rcases hd : deflationIndexT tol s.T s.lo s.hi with _ | i <;> dsimp only
  · refine ⟨⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, hconv⟩, rfl, rfl, fun i hi1 hi2 => ?_⟩
    have := hnone hd (s.hi - 2 - i) (by omega)
    rwa [show s.hi - 2 - (s.hi - 2 - i) = i by omega] at this
  · obtain ⟨j, hj, hij, -, hprev⟩ := hsome i hd
    have hi1 : s.lo ≤ i := by omega
    have hi2 : i + 2 ≤ s.hi := by omega
    refine ⟨⟨hQ, fun r c hrc => ?_, by simp only; omega, hhn, fun r c hr hc => ?_,
      fun r c hr hc => ?_, fun a b k ha hb hk => ?_, hconv⟩, rfl, rfl, fun m hm1 hm2 => ?_⟩
    · have hne : ¬ ((r : ℕ) = i + 1 ∧ (c : ℕ) = i) := by omega
      simp only [setEnt, Matrix.of_apply, hne, ↓reduceIte]
      exact hT r c hrc
    · simp only at hr hc
      have he : (r : ℕ) = i + 1 ∧ (c : ℕ) = i := ⟨hr, by omega⟩
      simp only [setEnt, Matrix.of_apply, he, and_self, ↓reduceIte]
    · simp only at hr hc
      have hne : ¬ ((r : ℕ) = i + 1 ∧ (c : ℕ) = i) := by omega
      simp only [setEnt, Matrix.of_apply, hne, ↓reduceIte]
      exact hhi r c hr hc
    · simp only at ha
      have hne1 : ¬ ((b : ℕ) = i + 1 ∧ (a : ℕ) = i) := by omega
      have hne2 : ¬ ((k : ℕ) = i + 1 ∧ (b : ℕ) = i) := by omega
      simp only [setEnt, Matrix.of_apply, hne1, hne2, ↓reduceIte]
      exact hfin a b k ha hb hk
    · unfold subNegl
      rw [ent_setEnt_of_ne _ _ (by omega), ent_setEnt_of_ne _ _ (by omega),
        ent_setEnt_of_ne _ _ (by omega)]
      have := hprev (s.hi - 2 - m) (by omega)
      rwa [show s.hi - 2 - (s.hi - 2 - m) = m by omega] at this

/-- Finishing a `1 × 1` block (`hi - lo = 1`) keeps the invariant: the new finished row `lo` has
`T[lo+1, lo] = T[hi, hi-1] = 0`.
Proof: routine (unfold; the new boundary `T[lo, lo-1] = 0` is the old one). -/
theorem finishBlockT_inv (s : QRState n) (h : SchurInv s) (h1 : s.hi - s.lo = 1) :
    SchurInv (finishBlockT s) := by
  obtain ⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, hconv⟩ := h
  refine ⟨hQ, hT, Nat.zero_le _, by simp only [finishBlockT]; omega,
    fun i c _ hc => absurd hc (by simp only [finishBlockT]; omega), hlo, fun a b k ha hb hk => ?_,
    fun hc => absurd (hconv hc) (by omega)⟩
  simp only [finishBlockT] at ha ⊢
  by_cases hah : s.hi ≤ (a : ℕ)
  · exact hfin a b k hah hb hk
  · exact Or.inl (hhi b a (by omega) (by omega))

/-- Finishing a `2 × 2` block (`hi - lo = 2`, `T[lo+1, lo]` not negligible) keeps the invariant:
`lanv2T` is `(Gᵀ T G, Q G)` with `G` orthogonal (`lanv2T_eq_conj`), which keeps `T` upper
Hessenberg with `T[lo, lo-1] = 0` and `T[lo+2, lo+1] = 0` (`rotConj_isUpperHessenberg`,
`rotConj_zero_left`, `rotConj_zero_right`) and the subdiagonal entries from row `lo + 2 = hi` on
(`rotConj_subdiag_unchanged`); the new finished rows `lo, lo + 1` have `T[lo+2, lo+1] = 0`.
Proof: routine (as described). -/
theorem finishPairT_inv {tol : ℝ} (s : QRState n) (h : SchurInv s) (h2 : s.hi - s.lo = 2)
    (hnn : ¬ subNegl tol s.T s.lo) : SchurInv (finishPairT s) := by
  obtain ⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, hconv⟩ := h
  have hl1 : s.lo + 1 < n := by omega
  unfold finishPairT
  simp only [hl1, ↓reduceDIte]
  obtain ⟨cs, sn, o1, -, e, -, -⟩ :=
    lanv2T_eq_conj s.T s.Q s.lo hl1 (ne_zero_of_not_subNegl hl1 hnn)
  simp only [e]
  have hL : ∀ r c : Fin n, (r : ℕ) = s.lo → (c : ℕ) + 1 = s.lo → s.T r c = 0 := hlo
  have hR : ∀ r c : Fin n, (r : ℕ) = s.lo + 2 → (c : ℕ) = s.lo + 1 → s.T r c = 0 :=
    fun r c hr hc => hhi r c (by omega) (by omega)
  refine ⟨?_, rotConj_isUpperHessenberg hT hL hR cs sn, Nat.zero_le _,
    by simp only [finishBlockT]; omega, fun i c _ hc => absurd hc (by simp only [finishBlockT]; omega),
    fun r c hr hc => rotConj_zero_left hT hL cs sn r c hr hc, fun a b k ha hb hk => ?_,
    fun hc => absurd (hconv hc) (by omega)⟩
  · simp only [finishBlockT]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s.Qᵀ, hQ, Matrix.one_mul, o1]
  · simp only [finishBlockT] at ha ⊢
    by_cases ha0 : (a : ℕ) = s.lo
    · exact Or.inr (rotConj_zero_right hT hR cs sn k b (by omega) (by omega))
    · by_cases ha1 : (a : ℕ) = s.lo + 1
      · exact Or.inl (rotConj_zero_right hT hR cs sn b a (by omega) (by omega))
      · rw [rotConj_subdiag_unchanged cs sn b a hb (by omega) (by omega) (by omega),
          rotConj_subdiag_unchanged cs sn k b (by omega) (by omega) (by omega) (by omega)]
        exact hfin a b k (by omega) hb hk

/-- One QR step keeps the invariant: `francisStepT` is `(Pᵀ T P, Q P)` with `Pᵀ P = 1`
(`francisStepT_similar`), keeps `T` upper Hessenberg with `T[lo, lo-1] = T[hi, hi-1] = 0`, and
leaves the subdiagonal entries of the finished part unchanged (`francisStep_spec`).
Proof: routine (as described). -/
theorem qrStepT_inv (s : QRState n) (h : SchurInv s) (hw : s.lo + 3 ≤ s.hi ∧ s.hi ≤ n) :
    SchurInv (qrStepT s hw) := by
  obtain ⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, hconv⟩ := h
  set exc : Bool := decide (0 < s.kdefl ∧ s.kdefl % 10 = 0)
  obtain ⟨P, hP, e⟩ := francisStepT_similar s.T s.Q s.lo s.hi hw exc hT hlo hhi
  obtain ⟨h1, h2, h3, h4⟩ := francisStep_spec s.T s.Q s.lo s.hi hw exc hT hlo hhi
  refine ⟨?_, h1, hlh, hhn, h2, h3, fun a b k ha hb hk => ?_, hconv⟩
  · show (francisStepT s.T s.Q s.lo s.hi hw exc).2ᵀ * (francisStepT s.T s.Q s.lo s.hi hw exc).2 = 1
    rw [e]
    simp only
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s.Qᵀ, hQ, Matrix.one_mul, hP]
  · change s.hi ≤ (a : ℕ) at ha
    show (francisStepT s.T s.Q s.lo s.hi hw exc).1 b a = 0 ∨
      (francisStepT s.T s.Q s.lo s.hi hw exc).1 k b = 0
    rw [h4 b a hb (Or.inr ha), h4 k b (by omega) (Or.inr (by omega))]
    exact hfin a b k ha hb hk

/-! ### The loops -/

/-- The inner loop keeps the invariant.
Proof: routine (induction on the fuel; `scanT_inv`, then `finishBlockT_inv` or `finishPairT_inv`,
whose entry `T[lo+1, lo]` the scan left non-negligible). -/
theorem innerT_inv (tol : ℝ) : ∀ fuel (s : QRState n), SchurInv s → SchurInv (innerT tol fuel s)
  | 0, s, h => h
  | fuel + 1, s, h => by
    obtain ⟨hs, -, -, hnn⟩ := scanT_inv tol s h
    unfold innerT
    simp only
    split_ifs with h0 h1 h2
    · exact hs
    · exact innerT_inv tol fuel _ (finishBlockT_inv _ hs h1)
    · exact innerT_inv tol fuel _ (finishPairT_inv _ hs h2 (hnn _ le_rfl (by omega)))
    · exact hs

/-- The outer loop keeps the invariant.
Proof: routine (induction on the fuel; `innerT_inv`, `qrStepT_inv`; `conv := true` only with
`hi = 0`). -/
theorem outerT_inv (tol : ℝ) (maxIt : ℕ) :
    ∀ fuel (s : QRState n), SchurInv s → SchurInv (outerT tol maxIt fuel s)
  | 0, s, h => h
  | fuel + 1, s, h => by
    have hs := innerT_inv tol (n + 1) s h
    unfold outerT
    simp only
    split_ifs with h0 h1 h2
    · obtain ⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, -⟩ := hs
      exact ⟨hQ, hT, hlh, hhn, hlo, hhi, hfin, fun _ => h0⟩
    · exact hs
    · exact outerT_inv tol maxIt fuel _ (qrStepT_inv _ hs h2)
    · exact hs

/-- The structure of the computed real Schur form, for every `tol` and `maxIter`: `Q` is
orthogonal, `T` is upper Hessenberg, and on convergence `T` is quasi-upper-triangular (the
window is empty, `hi = 0`, so the whole matrix is the finished part).
Proof: routine (`schurInv_init`, `outerT_inv`; `Matrix.mem_orthogonalGroup_iff'`). -/
theorem schurT_structure (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ) :
    (schurT A tol maxIter).Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      IsUpperHessenberg (schurT A tol maxIter).T ∧
      ((schurT A tol maxIter).conv = true → IsQuasiUpperTriangular (schurT A tol maxIter).T) := by
  have key := outerT_inv tol (maxItersT n maxIter) (maxItersT n maxIter + 1) _ (schurInv_init A)
  change SchurInv (schurT A tol maxIter) at key
  obtain ⟨hQ, hT, -, -, -, -, hfin, hconv⟩ := key
  refine ⟨?_, hT, fun hc => ⟨hT, fun i j k hj hk => hfin i j k ?_ hj hk⟩⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using hQ
  · have := hconv hc
    omega

end SciLeanReborn.Theory.LinearAlgebra.Schur
