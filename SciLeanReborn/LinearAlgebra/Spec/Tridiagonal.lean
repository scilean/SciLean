module

public import SciLeanReborn.LinearAlgebra.Impl.Tridiagonal
public import SciLeanReborn.LinearAlgebra.Spec.LU
public import Mathlib.Tactic.Module

/-!
# Spec: the Thomas tridiagonal solve at `ℝ`

`triApply l d u x i` is row `i` of the tridiagonal product (sub-diagonal `l`, diagonal `d`,
super-diagonal `u`, with `l 0` and `u (n - 1)` ignored) on plain functions (GAP(N14): the
statements keep `GetElem` out of the arithmetic, see design.md §12). `solve_spec` and
`solve_spec_real` say that a result `some x` of `Tridiagonal.solve` solves the system, for values
in `ℝ^[J]` and in `ℝ`; `solve_isSome_of_dominant` says that the solve succeeds on strictly row
diagonally dominant systems, for any value space.

The two `for_all_fast` loops are handled by `forAllIn'_rco_result` (`forAllIn'_rco_result₃` for
the forward sweep's three mutable variables) with their bodies given
abstractly: `fwd_inv` (the forward sweep: for every row `i < k` the pivot `βᵢ` is nonzero and
`c'ᵢ`, `g'ᵢ` are those of the recurrence, as long as no zero pivot was flagged), `fwd_ok` (under
dominance no pivot is zero: `|c'ᵢ| ≤ 1` and `|βᵢ| > |uᵢ|`) and `bwd_inv` (the back substitution:
`xᵢ = g'ᵢ − c'ᵢ • xᵢ₊₁`, `xₙ₋₁ = g'ₙ₋₁`). These are stated for any `ValueSpace`; the final
algebra (`triApply_eq_of_thomas`) is done in a Mathlib module, and the `ValueSpace` operations of
`ℝ^[J]` and `ℝ` are those of the module by definition.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Tridiagonal

open NumLean SciLeanReborn SciLeanReborn.Impl.LinearAlgebra
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result)

variable {n : ℕ}

/-- Row `i` of the tridiagonal product: `lᵢ • xᵢ₋₁ + dᵢ • xᵢ + uᵢ • xᵢ₊₁`, where the first term is
dropped for `i = 0` and the last for `i = n - 1`. -/
def triApply {Y : Type} [AddCommGroup Y] [Module ℝ Y] (l d u : Fin n → ℝ) (x : Fin n → Y)
    (i : Fin n) : Y :=
  (if h : 0 < (i : ℕ) then l i • x ⟨i - 1, by omega⟩ else 0) + d i • x i +
    (if h : (i : ℕ) + 1 < n then u i • x ⟨i + 1, h⟩ else 0)

/-! ### The forward sweep and back substitution, for any value space -/

section Loops

variable {X : Type} {nX : ℕ} [HasDefaultFlatRepr X (Vector ℝ)] [HasFlatRepr X (Vector ℝ) nX]

/-- Reading a tensor at the index just written.
Proof: routine. -/
theorem get_set_self (y : X^[n]) (k : Fin n) (v : X) : (y.set k v).get k = v := by
  simpa [Tensor.getElem_eq_get, Tensor.setElem_eq_set] using Tensor.getElem_set_eq y k v trivial

/-- Reading a tensor at an index other than the one written.
Proof: routine. -/
theorem get_set_of_ne (y : X^[n]) {k l : Fin n} (v : X) (h : k ≠ l) :
    (y.set k v).get l = y.get l := by
  simpa [Tensor.getElem_eq_get, Tensor.setElem_eq_set] using
    Tensor.getElem_set_ne y k l v trivial trivial h

/-- `forAllIn'_rco_result` for a loop whose state is three mutable variables (an `MProd` of
three; `for_all_fast` then uses its own `ForAllIn'` instance, which is the same fold).
Proof: routine (both instances are `rcoNatEntries` folds). -/
theorem forAllIn'_rco_result₃ {β γ δ : Type} (lo hi : ℕ) (hle : lo ≤ hi)
    (init : MProd β (MProd γ δ))
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → MProd β (MProd γ δ) → MProd β (MProd γ δ))
    (P : ℕ → MProd β (MProd γ δ) → Prop) (Q : MProd β (MProd γ δ) → Prop) (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) := by
  have h := forAllIn'_rco_result lo hi hle init f P Q h0 hstep hQ
  rw [(Meta.ForAll.instLawfulForAllIn'RcoNat (β := MProd β (MProd γ δ))).forAllIn'_eq_foldl]
    at h
  rw [(Meta.ForAll.instLawfulForAllIn'RcoNatMProd3 (β := β) (γ := γ) (δ := δ)).forAllIn'_eq_foldl]
  exact h

variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Vector ℝ)] [HasFlatRepr Y (Vector ℝ) nY]
  [ValueSpace Y ℝ]

/-- The pivot `βᵢ` of the forward sweep, read from the current `c'`: `β₀ = d₀` and
`βᵢ = dᵢ − lᵢ c'ᵢ₋₁`. -/
def pivot (lower diag c : ℝ^[n]) (i : ℕ) (hi : i < n) : ℝ :=
  if h : 0 < i then diag.get ⟨i, hi⟩ - lower.get ⟨i, hi⟩ * c.get ⟨i - 1, by omega⟩
  else diag.get ⟨i, hi⟩

/-- The pivot of row `i` does not change when `c'` is written at a row `k ≥ i`.
Proof: routine (it reads `c'ᵢ₋₁` only). -/
theorem pivot_set (lower diag c : ℝ^[n]) (k : ℕ) (hk : k < n) (v : ℝ) (i : ℕ) (hi : i < n)
    (hik : i ≤ k) : pivot lower diag (c.set ⟨k, hk⟩ v) i hi = pivot lower diag c i hi := by
  unfold pivot
  split_ifs with h
  · rw [get_set_of_ne _ _ (by intro e; simp only [Fin.mk.injEq] at e; omega)]
  · rfl

/-- Reading the previous row `g'ᵢ₋₁` (or `0` for `i = 0`) is not affected by a write at a row
`k ≥ i`.
Proof: routine. -/
theorem prev_set (g : Y^[n]) (k : ℕ) (hk : k < n) (v : Y) (i : ℕ) (hi : i < n) (hik : i ≤ k) :
    (if h : 0 < i then (g.set ⟨k, hk⟩ v).get ⟨i - 1, by omega⟩ else 0) =
      (if h : 0 < i then g.get ⟨i - 1, by omega⟩ else 0) := by
  by_cases h : 0 < i
  · simp only [h, ↓reduceDIte]
    rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
  · simp only [h, ↓reduceDIte]

/-- The state of the forward sweep after rows `0…k-1`: every pivot `βᵢ` is nonzero,
`c'ᵢ = uᵢ (1/βᵢ)` and `g'ᵢ = (1/βᵢ) • (bᵢ − lᵢ • g'ᵢ₋₁)` (with `g'₋₁ = 0`). -/
def FwdInv (lower diag upper : ℝ^[n]) (b : Y^[n]) (k : ℕ) (c : ℝ^[n]) (g : Y^[n]) : Prop :=
  ∀ i (hi : i < n), i < k →
    pivot lower diag c i hi ≠ 0 ∧
    c.get ⟨i, hi⟩ = upper.get ⟨i, hi⟩ * (1 / pivot lower diag c i hi) ∧
    g.get ⟨i, hi⟩ = (1 / pivot lower diag c i hi) •
      (b.get ⟨i, hi⟩ - lower.get ⟨i, hi⟩ • (if h : 0 < i then g.get ⟨i - 1, by omega⟩ else 0))

/-- One pass `k` of the forward sweep: it writes row `k` of `c'` and `g'` and clears the flag on
a zero pivot. -/
noncomputable def FwdStep (lower diag upper : ℝ^[n]) (b : Y^[n]) (k : ℕ) (hk : k < n)
    (s : MProd (ℝ^[n]) (MProd (Y^[n]) Bool)) : MProd (ℝ^[n]) (MProd (Y^[n]) Bool) :=
  ⟨s.fst.set ⟨k, hk⟩ (upper.get ⟨k, hk⟩ * (1 / pivot lower diag s.fst k hk)),
    s.snd.fst.set ⟨k, hk⟩ ((1 / pivot lower diag s.fst k hk) •
      (b.get ⟨k, hk⟩ - lower.get ⟨k, hk⟩ • (if h : 0 < k then s.snd.fst.get ⟨k - 1, by omega⟩
        else 0))),
    if pivot lower diag s.fst k hk = 0 then false else s.snd.snd⟩

/-- The forward sweep keeps `FwdInv` as long as the flag stays set: if the result's flag is set,
`FwdInv` holds for all rows.
Proof: routine (`forAllIn'_rco_result`; a pass writes row `k` only, and the pivots of rows
`i ≤ k` read `c'` below `k`). -/
theorem fwd_inv (lower diag upper : ℝ^[n]) (b : Y^[n])
    (body : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → MProd (ℝ^[n]) (MProd (Y^[n]) Bool) →
      MProd (ℝ^[n]) (MProd (Y^[n]) Bool))
    (hbody : ∀ i (hi : i ∈ (0...n : Std.Rco ℕ)) s,
      body i hi s = FwdStep lower diag upper b i (Std.Rco.mem_iff.mp hi).2 s)
    (hok : (Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) ⟨upper, b, true⟩ body).snd.snd =
      true) :
    FwdInv lower diag upper b n
      (Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) ⟨upper, b, true⟩ body).fst
      (Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) ⟨upper, b, true⟩ body).snd.fst := by
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) ⟨upper, b, true⟩ body
    (fun k s => s.snd.snd = true → FwdInv lower diag upper b k s.fst s.snd.fst)
    (fun s => s.snd.snd = true → FwdInv lower diag upper b n s.fst s.snd.fst)
    (fun _ i _ hi => absurd hi (Nat.not_lt_zero _)) ?_ (fun _ h => h) hok
  intro k hk s hP hok'
  have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
  rw [hbody] at hok' ⊢
  simp only [FwdStep] at hok' ⊢
  have hp : pivot lower diag s.fst k hk' ≠ 0 := by
    intro e
    simp [e] at hok'
  have hs : s.snd.snd = true := by simpa [hp] using hok'
  have hP := hP hs
  intro i hi hik
  rw [pivot_set _ _ _ _ _ _ _ _ (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik | rfl
  · obtain ⟨h1, h2, h3⟩ := hP i hi hik
    have hne : (⟨k, hk'⟩ : Fin n) ≠ ⟨i, hi⟩ := by simp only [ne_eq, Fin.mk.injEq]; omega
    refine ⟨h1, ?_, ?_⟩
    · rw [get_set_of_ne _ _ hne, h2]
    · rw [get_set_of_ne _ _ hne, h3, prev_set _ _ _ _ _ hi hik.le]
  · refine ⟨hp, get_set_self _ _ _, ?_⟩
    rw [get_set_self, prev_set _ _ _ _ _ hi le_rfl]

/-- Under strict row dominance no pivot of the forward sweep is zero, so the flag stays set.
Proof: routine (invariant: the flag is set and `|c'ₖ₋₁| ≤ 1` when row `k` has a sub-diagonal
entry; then `|βₖ| ≥ |dₖ| − |lₖ| > |uₖ| ≥ 0`, so `βₖ ≠ 0` and `|c'ₖ| = |uₖ|/|βₖ| ≤ 1`). -/
theorem fwd_ok (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hdom : ∀ i : Fin n, (if 0 < (i : ℕ) then |lower.get i| else 0) +
      (if (i : ℕ) + 1 < n then |upper.get i| else 0) < |diag.get i|)
    (body : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → MProd (ℝ^[n]) (MProd (Y^[n]) Bool) →
      MProd (ℝ^[n]) (MProd (Y^[n]) Bool))
    (hbody : ∀ i (hi : i ∈ (0...n : Std.Rco ℕ)) s,
      body i hi s = FwdStep lower diag upper b i (Std.Rco.mem_iff.mp hi).2 s) :
    (Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) ⟨upper, b, true⟩ body).snd.snd =
      true := by
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) ⟨upper, b, true⟩ body
    (fun k s => s.snd.snd = true ∧
      ∀ (h0 : 0 < k) (hk : k < n), |s.fst.get ⟨k - 1, by omega⟩| ≤ 1)
    (fun s => s.snd.snd = true) ⟨rfl, fun h0 => absurd h0 (lt_irrefl _)⟩ ?_ (fun _ h => h.1)
  intro k hk s ⟨hs, hc⟩
  have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
  have hd := hdom ⟨k, hk'⟩
  simp only at hd
  -- `|βₖ| ≥ |dₖ| − |lₖ|`, so `|βₖ|` exceeds `|uₖ|` (if row `k` has a super-diagonal entry)
  have hpb : |diag.get ⟨k, hk'⟩| - (if 0 < k then |lower.get ⟨k, hk'⟩| else 0) ≤
      |pivot lower diag s.fst k hk'| := by
    unfold pivot
    by_cases h0 : 0 < k
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
      have h1 : |lower.get ⟨k, hk'⟩ * s.fst.get ⟨k - 1, by omega⟩| ≤ |lower.get ⟨k, hk'⟩| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hc h0 hk')
      have h2 := abs_sub_abs_le_abs_sub (diag.get ⟨k, hk'⟩)
        (lower.get ⟨k, hk'⟩ * s.fst.get ⟨k - 1, by omega⟩)
      linarith
    · simp only [h0, ↓reduceDIte, ↓reduceIte, sub_zero, le_refl]
  have hu0 : 0 ≤ (if k + 1 < n then |upper.get ⟨k, hk'⟩| else 0) := by
    split_ifs <;> simp
  have hβ : (if k + 1 < n then |upper.get ⟨k, hk'⟩| else 0) < |pivot lower diag s.fst k hk'| := by
    linarith
  have hp : pivot lower diag s.fst k hk' ≠ 0 := abs_pos.mp (by linarith)
  rw [hbody]
  refine ⟨by simp [FwdStep, hp, hs], fun _ hk1 => ?_⟩
  simp only [FwdStep, Nat.add_sub_cancel]
  rw [get_set_self, abs_mul, abs_div, abs_one, ← div_eq_mul_one_div]
  simp only [hk1, ↓reduceIte] at hβ
  exact div_le_one_of_le₀ hβ.le (abs_nonneg _)

/-- The result `x` of the back substitution from `c'` and `g'`: `xᵢ = g'ᵢ − c'ᵢ • xᵢ₊₁` for
`i + 1 < n` and `xₙ₋₁ = g'ₙ₋₁`. -/
def BwdInv (c : ℝ^[n]) (g x : Y^[n]) : Prop :=
  (∀ i (h : i + 1 < n),
    x.get ⟨i, by omega⟩ = g.get ⟨i, by omega⟩ - c.get ⟨i, by omega⟩ • x.get ⟨i + 1, h⟩) ∧
  ∀ h : 0 < n, x.get ⟨n - 1, by omega⟩ = g.get ⟨n - 1, by omega⟩

/-- The back substitution loop satisfies `BwdInv`, if pass `r` sets row `i = n - 1 - r` to
`xᵢ − c'ᵢ • xᵢ₊₁`.
Proof: routine (`forAllIn'_rco_result`; invariant after the passes `1…r-1`: rows below
`n - r` still hold `g'`, rows from `n - r` on satisfy the back recurrence, and row `n - 1` is
`g'ₙ₋₁`). -/
theorem bwd_inv (c : ℝ^[n]) (g : Y^[n])
    (body : (r : ℕ) → r ∈ (1...n : Std.Rco ℕ) → Y^[n] → Y^[n])
    (hbody : ∀ r (hr : r ∈ (1...n : Std.Rco ℕ)) s,
      body r hr s = s.set ⟨n - 1 - r, by have : 1 ≤ r ∧ r < n := Std.Rco.mem_iff.mp hr; omega⟩
        (s.get ⟨n - 1 - r, by have : 1 ≤ r ∧ r < n := Std.Rco.mem_iff.mp hr; omega⟩ -
          c.get ⟨n - 1 - r, by have : 1 ≤ r ∧ r < n := Std.Rco.mem_iff.mp hr; omega⟩ •
            s.get ⟨n - r, by have : 1 ≤ r ∧ r < n := Std.Rco.mem_iff.mp hr; omega⟩)) :
    BwdInv c g (Meta.ForAll.ForAllIn'.forAllIn' (1...n : Std.Rco ℕ) g body) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨fun i h => absurd h (by omega), fun h => absurd h (lt_irrefl _)⟩
  refine forAllIn'_rco_result 1 n hn _ body
    (fun r s => (∀ i (hi : i < n), i < n - r → s.get ⟨i, hi⟩ = g.get ⟨i, hi⟩) ∧
      (∀ i (h : i + 1 < n), n - r ≤ i →
        s.get ⟨i, by omega⟩ = g.get ⟨i, by omega⟩ - c.get ⟨i, by omega⟩ • s.get ⟨i + 1, h⟩) ∧
      s.get ⟨n - 1, by omega⟩ = g.get ⟨n - 1, by omega⟩)
    (fun s => BwdInv c g s) ⟨fun _ _ _ => rfl, fun i h hi => absurd h (by omega), rfl⟩ ?_
    (fun s ⟨_, h2, h3⟩ => ⟨fun i h => h2 i h (by omega), fun _ => h3⟩)
  intro r hr s ⟨h1, h2, h3⟩
  have hr' : 1 ≤ r ∧ r < n := Std.Rco.mem_iff.mp hr
  rw [hbody]
  have hj1 : (⟨n - r, by omega⟩ : Fin n) = ⟨n - 1 - r + 1, by omega⟩ := Fin.ext (by simp; omega)
  refine ⟨fun i hi hir => ?_, fun i h hir => ?_, ?_⟩
  · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
    exact h1 i hi (by omega)
  · by_cases hij : i = n - 1 - r
    · subst hij
      rw [get_set_self, get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega),
        h1 _ _ (by omega), hj1]
    · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega),
        get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
      exact h2 i h (by omega)
  · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega)]
    exact h3

/-- The body of the forward loop of `solve` is `FwdStep`.
Proof: routine (by cases on the zero-pivot test). -/
theorem fwd_body (lower diag upper : ℝ^[n]) (b : Y^[n]) :
    ∀ i (hi : i ∈ (0...n : Std.Rco ℕ)) (s : MProd (ℝ^[n]) (MProd (Y^[n]) Bool)),
      (letI : Inhabited ℝ := ⟨0⟩
       letI : Inhabited Y := ⟨0⟩
       have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
       let l : ℝ := lower.get ⟨i, hi'⟩
       let beta : ℝ :=
         if h : 0 < i then diag.get ⟨i, hi'⟩ - l * s.fst.get ⟨i - 1, by omega⟩
         else diag.get ⟨i, hi'⟩
       let inv : ℝ := 1 / beta
       let prev : Y := if h : 0 < i then s.snd.fst.get ⟨i - 1, by omega⟩ else 0
       if req beta 0 = true then
         (pure (⟨s.fst.set ⟨i, hi'⟩ (upper.get ⟨i, hi'⟩ * inv),
           s.snd.fst.set ⟨i, hi'⟩ (inv • (b.get ⟨i, hi'⟩ - l • prev)), false⟩ :
             MProd (ℝ^[n]) (MProd (Y^[n]) Bool)) : Id _)
       else
         (pure ⟨s.fst.set ⟨i, hi'⟩ (upper.get ⟨i, hi'⟩ * inv),
           s.snd.fst.set ⟨i, hi'⟩ (inv • (b.get ⟨i, hi'⟩ - l • prev)), s.snd.snd⟩ : Id _)) =
      FwdStep lower diag upper b i (Std.Rco.mem_iff.mp hi).2 s := by
  intro i hi s
  change (if req (pivot lower diag s.fst i (Std.Rco.mem_iff.mp hi).2) 0 = true then _ else _) = _
  unfold FwdStep
  by_cases hp : pivot lower diag s.fst i (Std.Rco.mem_iff.mp hi).2 = 0
  · have hreq : req (pivot lower diag s.fst i (Std.Rco.mem_iff.mp hi).2) 0 = true := by
      rw [req_real]
      exact decide_eq_true hp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hreq), ite_eq_left_of_eq_true _ _ (eq_true hp)]
    rfl
  · have hreq : ¬req (pivot lower diag s.fst i (Std.Rco.mem_iff.mp hi).2) 0 = true := by
      rw [req_real]
      exact fun h => hp (of_decide_eq_true h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq), ite_eq_right_of_eq_false _ _ (eq_false hp)]
    rfl

/-- A result `some x` of `solve` comes from a forward sweep `c'`, `g'` satisfying `FwdInv` for
all rows and a back substitution satisfying `BwdInv`.
Proof: routine (`fwd_inv`, `bwd_inv`; the loop bodies of `solve` are `FwdStep` and the back
recurrence by definition). -/
theorem solve_loops (lower diag upper : ℝ^[n]) (b x : Y^[n])
    (h : Tridiagonal.solve lower diag upper b = some x) :
    ∃ (c : ℝ^[n]) (g : Y^[n]), FwdInv lower diag upper b n c g ∧ BwdInv c g x := by
  unfold Tridiagonal.solve at h
  simp only [Id.run, bind, pure] at h
  split at h
  · rename_i hok
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨_, _, fwd_inv lower diag upper b _ (fwd_body lower diag upper b) hok,
      bwd_inv _ _ _ fun r hr s => rfl⟩
  · simp at h

end Loops

/-! ### The algebra of one row -/

/-- The Thomas recurrences give row `i` of the system: if `βᵢ ≠ 0`, `c'ᵢ = uᵢ (1/βᵢ)`,
`g'ᵢ = (1/βᵢ) • (bᵢ − lᵢ • g'ᵢ₋₁)` and `x` satisfies the back recurrence at rows `i - 1` and `i`,
then `triApply l d u x i = bᵢ`.
Proof: routine (`βᵢ • g'ᵢ = bᵢ − lᵢ • g'ᵢ₋₁` and `uᵢ = βᵢ c'ᵢ`; substituting `xᵢ₋₁` and `xᵢ`
leaves a linear identity, by `module`). -/
theorem triApply_eq_of_thomas {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (l d u c : Fin n → ℝ) (g x b : Fin n → Y) (i : Fin n)
    (hp : (if h : 0 < (i : ℕ) then d i - l i * c ⟨i - 1, by omega⟩ else d i) ≠ 0)
    (hc : c i = u i * (1 / if h : 0 < (i : ℕ) then d i - l i * c ⟨i - 1, by omega⟩ else d i))
    (hg : g i = (1 / if h : 0 < (i : ℕ) then d i - l i * c ⟨i - 1, by omega⟩ else d i) •
      (b i - l i • (if h : 0 < (i : ℕ) then g ⟨i - 1, by omega⟩ else 0)))
    (hx : ∀ h : (i : ℕ) + 1 < n, x i = g i - c i • x ⟨i + 1, h⟩)
    (hxl : ¬(i : ℕ) + 1 < n → x i = g i)
    (hxp : ∀ h : 0 < (i : ℕ),
      x ⟨i - 1, by omega⟩ = g ⟨i - 1, by omega⟩ - c ⟨i - 1, by omega⟩ • x i) :
    triApply l d u x i = b i := by
  set β := (if h : 0 < (i : ℕ) then d i - l i * c ⟨i - 1, by omega⟩ else d i) with hβ
  set G := (if h : 0 < (i : ℕ) then g ⟨i - 1, by omega⟩ else 0) with hG
  have hb : b i = β • g i + l i • G := by
    rw [hg, smul_smul, mul_one_div_cancel hp, one_smul, sub_add_cancel]
  have hu : u i = β * c i := by
    rw [hc]
    field_simp
  unfold triApply
  rw [hb]
  by_cases h0 : 0 < (i : ℕ)
  · simp only [hβ, hG, h0, dite_true] at hu hb ⊢
    rw [hxp h0]
    by_cases h1 : (i : ℕ) + 1 < n
    · simp only [h1, dite_true]
      rw [hx h1, hu]
      module
    · simp only [h1, dite_false]
      rw [hxl h1]
      module
  · simp only [hβ, hG, h0, dite_false] at hu hb ⊢
    by_cases h1 : (i : ℕ) + 1 < n
    · simp only [h1, dite_true]
      rw [hx h1, hu]
      module
    · simp only [h1, dite_false]
      rw [hxl h1]
      module

/-! ### Correctness and success -/

/-- A result `some x` of the Thomas solve solves the tridiagonal system, for values in `ℝ^[J]`:
every row of `triApply` of `x` equals the right-hand side.
Proof: routine (`solve_loops`, then `triApply_eq_of_thomas` row by row; the `ValueSpace`
operations of `ℝ^[J]` are those of the module). -/
theorem solve_spec {J : Type} {nJ : ℕ} [IndexType J nJ] (lower diag upper : ℝ^[n])
    (b x : (ℝ^[J])^[n]) (h : Tridiagonal.solve lower diag upper b = some x) (i : Fin n) :
    triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] := by
  obtain ⟨c, g, hF, ⟨hB, hBl⟩⟩ := solve_loops lower diag upper b x h
  obtain ⟨hp, hc, hg⟩ := hF i i.2 i.2
  refine triApply_eq_of_thomas (c := (c[·])) (g := (g[·])) _ _ _ _ _ i hp hc hg
    (fun h => hB i h) (fun h => ?_) (fun h => ?_)
  · have e : (i : ℕ) = n - 1 := by omega
    have := hBl (by omega)
    simp only [← e] at this
    exact this
  · have := hB (i - 1) (by omega)
    simp only [show (i : ℕ) - 1 + 1 = i by omega] at this
    exact this

/-- A result `some x` of the Thomas solve solves the tridiagonal system, for values in `ℝ`.
Proof: routine (as `solve_spec`). -/
theorem solve_spec_real (lower diag upper : ℝ^[n]) (b x : ℝ^[n])
    (h : Tridiagonal.solve lower diag upper b = some x) (i : Fin n) :
    triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] := by
  obtain ⟨c, g, hF, ⟨hB, hBl⟩⟩ := solve_loops lower diag upper b x h
  obtain ⟨hp, hc, hg⟩ := hF i i.2 i.2
  refine triApply_eq_of_thomas (c := (c[·])) (g := (g[·])) _ _ _ _ _ i hp hc hg
    (fun h => hB i h) (fun h => ?_) (fun h => ?_)
  · have e : (i : ℕ) = n - 1 := by omega
    have := hBl (by omega)
    simp only [← e] at this
    exact this
  · have := hB (i - 1) (by omega)
    simp only [show (i : ℕ) - 1 + 1 = i by omega] at this
    exact this

/-- The Thomas solve succeeds on strictly row diagonally dominant systems, for any value space:
if `|lᵢ|` (for `0 < i`) plus `|uᵢ|` (for `i + 1 < n`) is less than `|dᵢ|` in every row, no pivot
is zero and the result is `some`.
Proof: routine (`fwd_ok`; the result is `some` iff the forward sweep's flag is set). -/
theorem solve_isSome_of_dominant {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Vector ℝ)]
    [HasFlatRepr Y (Vector ℝ) nY] [ValueSpace Y ℝ] (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hdom : ∀ i : Fin n, (if 0 < (i : ℕ) then |lower[i]| else 0) +
      (if (i : ℕ) + 1 < n then |upper[i]| else 0) < |diag[i]|) :
    (Tridiagonal.solve lower diag upper b).isSome := by
  unfold Tridiagonal.solve
  simp only [Id.run, bind, pure]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (fwd_ok lower diag upper b hdom _ ?_))]
  · rfl
  · exact fwd_body lower diag upper b

end SciLeanReborn.Spec.LinearAlgebra.Tridiagonal
