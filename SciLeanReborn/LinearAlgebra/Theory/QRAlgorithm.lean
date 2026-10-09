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
The backward error `E = Qᵀ A Q - T`: `ErrBound A tol T Q` says
`√frobSq E ≤ Z(T) · √2 · max tol 0 · √frobSq A` and `frobSq T ≤ frobSq A`, where `Z(T)`
(`zeroCount`) is the number of zero subdiagonal entries, `Z(T) ≤ n - 1`. At the start `E = 0`
(`errBound_init`). A deflation of `ε` moves `ε` from `T` to `E`, with
`|ε| ≤ tol (|tᵢᵢ| + |tᵢ₊₁ᵢ₊₁|) ≤ √2 max tol 0 √frobSq A`, and raises `Z` by one
(`errBound_defl`). An orthogonal similarity maps `E` to `Pᵀ E P`, of the same norm, and does not
lower `Z` (`errBound_conj`): `lanv2T` and the Francis step only change subdiagonal entries of the
window, which are nonzero because the inner loop leaves right after a scan (`WinOK`,
`innerT_err`: its fuel `n + 1` exceeds `hi`). `schurT_backward`:
`Σ (Qᵀ A Q - T)ᵢⱼ² ≤ 2 n² tol² Σ Aᵢⱼ²` for every `tol` and `maxIter`; `schurT_exact`: for
`tol ≤ 0`, `A = Q T Qᵀ`.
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

/-! ### The backward error -/

/-- `ent` in range is the entry.
Proof: routine (unfold). -/
theorem ent_of_lt (T : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent T i j = T ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [ent, hi, hj]

open Classical in
/-- `Z(T)`: the number of positions `p < n - 1` with a zero subdiagonal entry `T[p+1, p]`.
Proof: not applicable (definition). -/
noncomputable def zeroCount (T : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((Finset.range (n - 1)).filter fun p => ent T (p + 1) p = 0).card

/-- `Z(T) ≤ n - 1`.
Proof: routine (`Finset.card_filter_le`). -/
theorem zeroCount_le (T : Matrix (Fin n) (Fin n) ℝ) : zeroCount T ≤ n - 1 := by
  unfold zeroCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- If every zero subdiagonal entry of `T` stays zero in `T'`, then `Z(T) ≤ Z(T')`.
Proof: routine (the filtered sets are nested, `Finset.card_le_card`). -/
theorem zeroCount_mono {T T' : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i c : Fin n, (i : ℕ) = c + 1 → T i c = 0 → T' i c = 0) :
    zeroCount T ≤ zeroCount T' := by
  unfold zeroCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  have h1 : p + 1 < n := by omega
  rw [ent_of_lt T h1 (by omega)] at hp
  refine ⟨hp.1, ?_⟩
  rw [ent_of_lt T' h1 (by omega)]
  exact h _ _ rfl hp.2

/-- Deflating a nonzero subdiagonal entry raises `Z` by one.
Proof: routine (the filtered set of the new matrix contains the old one and the position `i`,
which was not in it; `Finset.card_insert_of_notMem`). -/
theorem zeroCount_setEnt {T : Matrix (Fin n) (Fin n) ℝ} {i : ℕ} (hi : i + 1 < n)
    (hε : T ⟨i + 1, hi⟩ ⟨i, by omega⟩ ≠ 0) :
    zeroCount T + 1 ≤ zeroCount (setEnt T (i + 1) i 0) := by
  unfold zeroCount
  have hnot : i ∉ (Finset.range (n - 1)).filter fun p => ent T (p + 1) p = 0 := by
    simp only [Finset.mem_filter, not_and]
    intro _
    rw [ent_of_lt T hi (by omega)]
    exact hε
  rw [← Finset.card_insert_of_notMem hnot]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hp ⊢
  rcases hp with rfl | ⟨hp1, hp2⟩
  · refine ⟨by omega, ?_⟩
    rw [ent_of_lt _ hi (by omega)]
    simp [setEnt]
  · refine ⟨hp1, ?_⟩
    have hpi : p ≠ i := by
      rintro rfl
      rw [ent_of_lt T hi (by omega)] at hp2
      exact hε hp2
    rw [ent_setEnt_of_ne _ _ (Or.inl (by omega))]
    exact hp2

/-- Writing a `0` does not raise the Frobenius norm.
Proof: routine (termwise, `0 ≤ x²`). -/
theorem frobSq_setEnt_le (T : Matrix (Fin n) (Fin n) ℝ) (a b : ℕ) :
    frobSq (setEnt T a b 0) ≤ frobSq T := by
  unfold frobSq
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
  simp only [setEnt, Matrix.of_apply]
  split_ifs
  · simpa using sq_nonneg (T r c)
  · exact le_rfl

/-- The deflation of the entry `ε = T[i+1, i]` changes `T` by `ε` at one position:
`frobSq (T - setEnt T (i+1) i 0) = ε²`.
Proof: routine (`Finset.sum_eq_single` twice). -/
theorem frobSq_sub_setEnt (T : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i + 1 < n) :
    frobSq (T - setEnt T (i + 1) i 0) = T ⟨i + 1, hi⟩ ⟨i, by omega⟩ ^ 2 := by
  have key : ∀ r c : Fin n, (T - setEnt T (i + 1) i 0) r c =
      if r = ⟨i + 1, hi⟩ ∧ c = ⟨i, by omega⟩ then T r c else 0 := by
    intro r c
    simp only [Matrix.sub_apply, setEnt, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> ring
  unfold frobSq
  rw [Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
  · rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin n)]
    · simp [key]
    · intro c _ hc
      simp [key, hc]
    · simp
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => by simp [key, hr]
  · simp

/-- The backward-error bound carried by the iteration, for `E = Qᵀ A Q - T`:
`√frobSq E ≤ Z(T) · √2 · max tol 0 · √frobSq A`, and `frobSq T ≤ frobSq A`.
Proof: not applicable (definition). -/
def ErrBound (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) (T Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Real.sqrt (frobSq (Qᵀ * A * Q - T)) ≤
      (zeroCount T : ℝ) * (Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A)) ∧
    frobSq T ≤ frobSq A

/-- The constant of `ErrBound` is nonnegative.
Proof: routine (products of nonnegative factors). -/
theorem errConst_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) :
    0 ≤ Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A) :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (Real.sqrt_nonneg _)

/-- An orthogonal similarity `(T, Q) ↦ (Pᵀ T P, Q P)` that does not lower `Z` keeps the bound: `E`
becomes `Pᵀ E P`, of the same Frobenius norm, and `frobSq T` does not change.
Proof: routine (`frobSq_conj`). -/
theorem errBound_conj {A T Q P : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} (hP : Pᵀ * P = 1)
    (hZ : zeroCount T ≤ zeroCount (Pᵀ * T * P)) (h : ErrBound A tol T Q) :
    ErrBound A tol (Pᵀ * T * P) (Q * P) := by
  obtain ⟨h1, h2⟩ := h
  have hE : (Q * P)ᵀ * A * (Q * P) - Pᵀ * T * P = Pᵀ * (Qᵀ * A * Q - T) * P := by
    simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  refine ⟨?_, by rw [frobSq_conj hP]; exact h2⟩
  rw [hE, frobSq_conj hP]
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) (errConst_nonneg A tol))

/-- A deflation keeps the bound: the negligible entry `ε = T[i+1, i]` is moved from `T` into
`E`, with `|ε| ≤ max tol 0 (|tᵢᵢ| + |tᵢ₊₁ᵢ₊₁|) ≤ √2 max tol 0 √frobSq T ≤ √2 max tol 0 √frobSq A`,
and `Z` grows by one (for `ε ≠ 0`; for `ε = 0` nothing changes).
Proof: routine (`sqrt_frobSq_add_le`, `frobSq_sub_setEnt`, `abs_add_abs_diag_le`,
`zeroCount_setEnt`, `frobSq_setEnt_le`). -/
theorem errBound_defl {A T Q : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} {i : ℕ} (hi : i + 1 < n)
    (hneg : subNegl tol T i) (h : ErrBound A tol T Q) :
    ErrBound A tol (setEnt T (i + 1) i 0) Q := by
  obtain ⟨h1, h2⟩ := h
  by_cases hε : T ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 0
  · have e : setEnt T (i + 1) i 0 = T := by
      ext r c
      simp only [setEnt, Matrix.of_apply]
      split_ifs with hrc
      · rw [show r = ⟨i + 1, hi⟩ from Fin.ext hrc.1,
          show c = ⟨i, Nat.lt_of_succ_lt hi⟩ from Fin.ext hrc.2]
        exact hε.symm
      · rfl
    rw [e]
    exact ⟨h1, h2⟩
  · have hZ := zeroCount_setEnt hi hε
    have hc0 := errConst_nonneg A tol
    have hb : |T ⟨i + 1, hi⟩ ⟨i, by omega⟩| ≤ Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A) := by
      unfold subNegl negligibleT at hneg
      rw [ent_of_lt T (i := i) (j := i) (by omega) (by omega),
        ent_of_lt T (i := i + 1) (j := i) hi (by omega),
        ent_of_lt T (i := i + 1) (j := i + 1) hi hi] at hneg
      rcases hneg with h0 | hle
      · exact absurd h0 hε
      · have hd := abs_add_abs_diag_le T (p := ⟨i, by omega⟩) (q := ⟨i + 1, hi⟩)
          (by simp [Fin.ext_iff])
        have hA : Real.sqrt (frobSq T) ≤ Real.sqrt (frobSq A) := Real.sqrt_le_sqrt h2
        have hm0 : 0 ≤ max tol 0 := le_max_right _ _
        calc |T ⟨i + 1, hi⟩ ⟨i, by omega⟩|
            ≤ tol * (|T ⟨i, by omega⟩ ⟨i, by omega⟩| + |T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩|) := hle
          _ ≤ max tol 0 * (|T ⟨i, by omega⟩ ⟨i, by omega⟩| + |T ⟨i + 1, hi⟩ ⟨i + 1, hi⟩|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ max tol 0 * (Real.sqrt 2 * Real.sqrt (frobSq T)) := mul_le_mul_of_nonneg_left hd hm0
          _ ≤ max tol 0 * (Real.sqrt 2 * Real.sqrt (frobSq A)) := by gcongr
          _ = Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A) := by ring
    refine ⟨?_, (frobSq_setEnt_le T _ _).trans h2⟩
    have hE : Qᵀ * A * Q - setEnt T (i + 1) i 0 =
        (Qᵀ * A * Q - T) + (T - setEnt T (i + 1) i 0) := by abel
    rw [hE]
    calc Real.sqrt (frobSq ((Qᵀ * A * Q - T) + (T - setEnt T (i + 1) i 0)))
        ≤ Real.sqrt (frobSq (Qᵀ * A * Q - T)) + Real.sqrt (frobSq (T - setEnt T (i + 1) i 0)) :=
          sqrt_frobSq_add_le _ _
      _ = Real.sqrt (frobSq (Qᵀ * A * Q - T)) + |T ⟨i + 1, hi⟩ ⟨i, by omega⟩| := by
          rw [frobSq_sub_setEnt T hi, Real.sqrt_sq_eq_abs]
      _ ≤ (zeroCount T : ℝ) * (Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A)) +
          Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A) := add_le_add h1 hb
      _ = ((zeroCount T + 1 : ℕ) : ℝ) * (Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A)) := by
          push_cast; ring
      _ ≤ (zeroCount (setEnt T (i + 1) i 0) : ℝ) *
          (Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hc0

/-- The bound at the start: `E = Qᵀ A Q - H = 0` and `frobSq H = frobSq A`.
Proof: routine (`hessLoop_final`, `hessLoop_inv`, `frobSq_conj`). -/
theorem errBound_init (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) :
    ErrBound A tol (hessLoop A 1 (n - 2)).1 (hessLoop A 1 (n - 2)).2 := by
  obtain ⟨hQ, -, -⟩ := hessLoop_inv A (n - 2)
  obtain ⟨-, -, -, hH⟩ := hessLoop_final A
  refine ⟨?_, ?_⟩
  · rw [hH, sub_self, (frobSq_eq_zero_iff _).mpr rfl, Real.sqrt_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (errConst_nonneg A tol)
  · rw [← hH, frobSq_conj hQ]

/-- The scan keeps the bound (`errBound_defl` at the deflation index, whose entry is negligible).
Proof: routine (`deflSearch_spec`). -/
theorem scanT_err {A : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} (s : QRState n) (hs : SchurInv s)
    (h : ErrBound A tol s.T s.Q) : ErrBound A tol (scanT tol s).T (scanT tol s).Q := by
  obtain ⟨-, -, -, hhn, -⟩ := hs
  obtain ⟨-, hsome⟩ := deflSearch_spec tol s.T s.hi (s.hi - s.lo - 1)
  unfold scanT
  rcases hd : deflationIndexT tol s.T s.lo s.hi with _ | i <;> dsimp only
  · exact h
  · obtain ⟨j, hj, hij, hneg, -⟩ := hsome i hd
    exact errBound_defl (by omega) hneg h

/-- Finishing a `2 × 2` block keeps the bound: `lanv2T` is an orthogonal similarity
(`lanv2T_eq_conj`) that does not lower `Z`: `T[lo, lo-1]` and `T[lo+2, lo+1]` stay `0`
(`rotConj_zero_left`, `rotConj_zero_right`), `T[lo+1, lo]` was nonzero, and the other
subdiagonal entries are unchanged (`rotConj_subdiag_unchanged`).
Proof: routine (`errBound_conj`, `zeroCount_mono`). -/
theorem finishPairT_err {A : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} (s : QRState n)
    (hs : SchurInv s) (h2 : s.hi - s.lo = 2) (hnn : ¬ subNegl tol s.T s.lo)
    (h : ErrBound A tol s.T s.Q) : ErrBound A tol (finishPairT s).T (finishPairT s).Q := by
  obtain ⟨-, hT, hlh, hhn, hlo, hhi, -, -⟩ := hs
  have hl1 : s.lo + 1 < n := by omega
  have hc := ne_zero_of_not_subNegl hl1 hnn
  unfold finishPairT
  simp only [hl1, ↓reduceDIte]
  obtain ⟨cs, sn, o1, -, e, -, -⟩ := lanv2T_eq_conj s.T s.Q s.lo hl1 hc
  simp only [e, finishBlockT]
  have hL : ∀ r c : Fin n, (r : ℕ) = s.lo → (c : ℕ) + 1 = s.lo → s.T r c = 0 := hlo
  have hR : ∀ r c : Fin n, (r : ℕ) = s.lo + 2 → (c : ℕ) = s.lo + 1 → s.T r c = 0 :=
    fun r c hr hc => hhi r c (by omega) (by omega)
  refine errBound_conj o1 (zeroCount_mono fun r c hrc hz => ?_) h
  by_cases h1 : (c : ℕ) + 1 = s.lo
  · exact rotConj_zero_left hT hL cs sn r c (by omega) h1
  · by_cases h2' : (c : ℕ) = s.lo
    · exfalso
      apply hc
      rw [show r = ⟨s.lo + 1, hl1⟩ from Fin.ext (show (r : ℕ) = s.lo + 1 by omega),
        show c = ⟨s.lo, Nat.lt_of_succ_lt hl1⟩ from Fin.ext h2'] at hz
      exact hz
    · by_cases h3 : (c : ℕ) = s.lo + 1
      · exact rotConj_zero_right hT hR cs sn r c (by omega) h3
      · rw [rotConj_subdiag_unchanged cs sn r c hrc h1 h2' h3]
        exact hz

/-- One QR step keeps the bound, when the subdiagonal entries of the window are not negligible
(hence nonzero): `francisStepT` is an orthogonal similarity (`francisStepT_similar`) that does
not lower `Z`, since the entries it may change are the nonzero ones inside the window, while
`T[lo, lo-1]`, `T[hi, hi-1]` stay `0` and the others are unchanged (`francisStep_spec`).
Proof: routine (`errBound_conj`, `zeroCount_mono`). -/
theorem qrStepT_err {A : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} (s : QRState n) (hs : SchurInv s)
    (hw : s.lo + 3 ≤ s.hi ∧ s.hi ≤ n)
    (hwin : ∀ i : ℕ, s.lo ≤ i → i + 2 ≤ s.hi → ¬ subNegl tol s.T i)
    (h : ErrBound A tol s.T s.Q) : ErrBound A tol (qrStepT s hw).T (qrStepT s hw).Q := by
  obtain ⟨-, hT, -, -, hlo, hhi, -, -⟩ := hs
  set exc : Bool := decide (0 < s.kdefl ∧ s.kdefl % 10 = 0)
  obtain ⟨P, hP, e⟩ := francisStepT_similar s.T s.Q s.lo s.hi hw exc hT hlo hhi
  obtain ⟨-, h2, h3, h4⟩ := francisStep_spec s.T s.Q s.lo s.hi hw exc hT hlo hhi
  have hZ : zeroCount s.T ≤ zeroCount (francisStepT s.T s.Q s.lo s.hi hw exc).1 :=
    zeroCount_mono fun r c hrc hz => by
      by_cases ho : (r : ℕ) < s.lo ∨ s.hi ≤ (c : ℕ)
      · rw [h4 r c hrc ho]
        exact hz
      · by_cases hr1 : (r : ℕ) = s.lo
        · exact h2 r c hr1 (by omega)
        · by_cases hr2 : (r : ℕ) = s.hi
          · exact h3 r c hr2 (by omega)
          · exfalso
            have hm : (c : ℕ) + 1 < n := by omega
            apply ne_zero_of_not_subNegl hm (hwin c (by omega) (by omega))
            rw [show r = ⟨c + 1, hm⟩ from Fin.ext hrc] at hz
            exact hz
  show ErrBound A tol (francisStepT s.T s.Q s.lo s.hi hw exc).1
    (francisStepT s.T s.Q s.lo s.hi hw exc).2
  rw [e] at hZ ⊢
  exact errBound_conj hP hZ h

/-- What the inner loop leaves behind: `hi = 0`, or a window whose subdiagonal entries are not
negligible (the inner loop leaves right after a scan).
Proof: not applicable (definition). -/
def WinOK (tol : ℝ) (s : QRState n) : Prop :=
  s.hi = 0 ∨ ∀ i : ℕ, s.lo ≤ i → i + 2 ≤ s.hi → ¬ subNegl tol s.T i

/-- `finishPairT` sets `hi` to the old `lo`.
Proof: routine (unfold, both branches end in `finishBlockT`). -/
theorem finishPairT_hi (s : QRState n) : (finishPairT s).hi = s.lo := by
  unfold finishPairT
  split_ifs <;> rfl

/-- The inner loop keeps the bound, and with more fuel than `hi` it leaves right after a scan
(every round that continues lowers `hi`), so its result is `WinOK`.
Proof: routine (induction on the fuel; `scanT_inv`, `scanT_err`, `finishBlockT_inv`,
`finishPairT_inv`, `finishPairT_err`). -/
theorem innerT_err {A : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} :
    ∀ fuel (s : QRState n), SchurInv s → ErrBound A tol s.T s.Q →
      ErrBound A tol (innerT tol fuel s).T (innerT tol fuel s).Q ∧
        (s.hi < fuel → WinOK tol (innerT tol fuel s))
  | 0, s, _, h => ⟨h, fun h0 => absurd h0 (Nat.not_lt_zero _)⟩
  | fuel + 1, s, hs, h => by
    obtain ⟨hs', hhi', -, hnn⟩ := scanT_inv tol s hs
    have he := scanT_err s hs h
    unfold innerT
    simp only
    split_ifs with h0 h1 h2
    · exact ⟨he, fun _ => Or.inl h0⟩
    · obtain ⟨a, b⟩ := innerT_err fuel _ (finishBlockT_inv _ hs' h1) he
      exact ⟨a, fun hlt => b (by simp only [finishBlockT]; omega)⟩
    · have hn := hnn _ le_rfl (by omega)
      obtain ⟨a, b⟩ := innerT_err fuel _ (finishPairT_inv _ hs' h2 hn)
        (finishPairT_err _ hs' h2 hn he)
      exact ⟨a, fun hlt => b (by rw [finishPairT_hi]; omega)⟩
    · exact ⟨he, fun _ => Or.inr hnn⟩

/-- The outer loop keeps the bound.
Proof: routine (induction on the fuel; `innerT_err` with the fuel `n + 1 > hi` gives `WinOK`,
which `qrStepT_err` needs; `innerT_inv`, `qrStepT_inv`). -/
theorem outerT_err {A : Matrix (Fin n) (Fin n) ℝ} {tol : ℝ} (maxIt : ℕ) :
    ∀ fuel (s : QRState n), SchurInv s → ErrBound A tol s.T s.Q →
      ErrBound A tol (outerT tol maxIt fuel s).T (outerT tol maxIt fuel s).Q
  | 0, s, _, h => h
  | fuel + 1, s, hs, h => by
    have hs1 := innerT_inv tol (n + 1) s hs
    obtain ⟨he1, hw1⟩ := innerT_err (n + 1) s hs h
    have hwin := hw1 (by have := hs.2.2.2.1; omega)
    unfold outerT
    simp only
    split_ifs with h0 h1 h2
    · exact he1
    · exact he1
    · exact outerT_err maxIt fuel _ (qrStepT_inv _ hs1 h2)
        (qrStepT_err _ hs1 h2 (hwin.resolve_left h0) he1)
    · exact he1

/-- The bound for the result of `schurT`: `√frobSq (Qᵀ A Q - T) ≤ Z(T) √2 max tol 0 √frobSq A`
and `frobSq T ≤ frobSq A`.
Proof: routine (`errBound_init`, `schurInv_init`, `outerT_err`). -/
theorem schurT_errBound (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ) :
    ErrBound A tol (schurT A tol maxIter).T (schurT A tol maxIter).Q :=
  outerT_err _ _ _ (schurInv_init A) (errBound_init A tol)

/-- The backward error of the computed real Schur form, for every `tol` and `maxIter`:
`‖Qᵀ A Q - T‖_F² ≤ 2 n² tol² ‖A‖_F²`, so `T` is the computed form of a matrix within that
distance of `Qᵀ A Q`.
Proof: routine (square `schurT_errBound`; `Z(T) ≤ n - 1 ≤ n`, `max tol 0 ² ≤ tol²`). -/
theorem schurT_backward (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ) :
    ∑ i, ∑ j, ((schurT A tol maxIter).Qᵀ * A * (schurT A tol maxIter).Q -
        (schurT A tol maxIter).T) i j ^ 2 ≤ 2 * (n : ℝ) ^ 2 * tol ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨h1, -⟩ := schurT_errBound A tol maxIter
  set s := schurT A tol maxIter
  change frobSq (s.Qᵀ * A * s.Q - s.T) ≤ 2 * (n : ℝ) ^ 2 * tol ^ 2 * frobSq A
  have hc0 := errConst_nonneg A tol
  have hZ0 : (0 : ℝ) ≤ zeroCount s.T := Nat.cast_nonneg _
  have hZ : (zeroCount s.T : ℝ) ≤ n := by exact_mod_cast (zeroCount_le _).trans (Nat.sub_le _ _)
  have hm : max tol 0 ^ 2 ≤ tol ^ 2 := by
    rcases le_total tol 0 with ht | ht
    · rw [max_eq_right ht]
      nlinarith [sq_nonneg tol]
    · rw [max_eq_left ht]
  have hA := frobSq_nonneg A
  have hsq : frobSq (s.Qᵀ * A * s.Q - s.T) ≤
      ((zeroCount s.T : ℝ) * (Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A))) ^ 2 :=
    (Real.sqrt_le_left (mul_nonneg hZ0 hc0)).mp h1
  have hrw : ((zeroCount s.T : ℝ) * (Real.sqrt 2 * max tol 0 * Real.sqrt (frobSq A))) ^ 2 =
      2 * ((zeroCount s.T : ℝ) ^ 2 * max tol 0 ^ 2) * frobSq A := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hA]
    ring
  have hle : (zeroCount s.T : ℝ) ^ 2 * max tol 0 ^ 2 ≤ (n : ℝ) ^ 2 * tol ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hZ0 hZ 2) hm (sq_nonneg _) (sq_nonneg _)
  rw [hrw] at hsq
  calc frobSq (s.Qᵀ * A * s.Q - s.T) ≤ 2 * ((zeroCount s.T : ℝ) ^ 2 * max tol 0 ^ 2) * frobSq A :=
        hsq
    _ ≤ 2 * ((n : ℝ) ^ 2 * tol ^ 2) * frobSq A := by gcongr
    _ = 2 * (n : ℝ) ^ 2 * tol ^ 2 * frobSq A := by ring

/-- Without inexact deflation (`tol ≤ 0`) the computed form is an exact orthogonal similarity:
`A = Q T Qᵀ`, for every `maxIter`.
Proof: routine (`schurT_errBound` with `max tol 0 = 0` gives `Qᵀ A Q = T` by
`frobSq_eq_zero_iff`; `Q Qᵀ = 1`). -/
theorem schurT_exact (A : Matrix (Fin n) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ) (htol : tol ≤ 0) :
    A = (schurT A tol maxIter).Q * (schurT A tol maxIter).T * (schurT A tol maxIter).Qᵀ := by
  obtain ⟨h1, -⟩ := schurT_errBound A tol maxIter
  have key := outerT_inv tol (maxItersT n maxIter) (maxItersT n maxIter + 1) _ (schurInv_init A)
  change SchurInv (schurT A tol maxIter) at key
  set s := schurT A tol maxIter
  have hQQ : s.Q * s.Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp key.1
  rw [max_eq_right htol, mul_zero, zero_mul, mul_zero] at h1
  have hE : frobSq (s.Qᵀ * A * s.Q - s.T) = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm h1 (Real.sqrt_nonneg _))) (frobSq_nonneg _)
  have hQT : s.Qᵀ * A * s.Q = s.T := sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp hE)
  rw [← hQT]
  calc A = (s.Q * s.Qᵀ) * A * (s.Q * s.Qᵀ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    _ = s.Q * (s.Qᵀ * A * s.Q) * s.Qᵀ := by simp only [Matrix.mul_assoc]

end SciLeanReborn.Theory.LinearAlgebra.Schur
