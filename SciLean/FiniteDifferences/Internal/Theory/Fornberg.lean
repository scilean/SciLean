/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.Stencils

/-!
# Theory: Fornberg's recursion

A Mathlib-only mirror of `Impl.FinDiff.fornberg` (`Internal/Impl/Stencils.lean`) and its
correctness: the recursion computes `fornbergWeights` on distinct nodes.

The mirror follows the Impl loop update for update, one Theory function per Impl helper, so that
the Spec step can match them one by one. The flat table `C : R^[k * (m + 1)]` of the Impl is the
function `C : ℕ → ℕ → ℝ` (row `j`, column `d`), `C.set (tableIdx k m j d _ _) v` is
`setEntry C j d v`, the node `nodes.get ⟨l, _⟩` is `node x l`, and a `for_all_fast` loop over
`0...n` with body `f r` is `loop f init n` (the passes `0, …, n - 1` in order).

* `Fornberg.loop`, `Fornberg.node`, `Fornberg.setEntry`: the loop, the nodes on `ℕ`, the table update.
* `Fornberg.prodDiff`, `Fornberg.newRow`, `Fornberg.oldRow`, `Fornberg.nodeStep`,
  `Fornberg.table`, `fornbergRec`: the mirrors of `prodDiff`, `newRow`, `oldRow`, `nodeStep`,
  `table` and `fornberg`.
* `Fornberg.loop_desc`, `Fornberg.newRow_apply`, `Fornberg.oldRow_apply`,
  `Fornberg.oldRows_apply`, `Fornberg.nodeStep_fst_apply`: what the loops compute (the
  descending order reads the old values).
* `Fornberg.eval_iterate_derivative_X_sub_C_mul`, `Fornberg.basis_succ_of_le`,
  `Fornberg.basis_succ_self`, `Fornberg.lagTable_succ_of_le`, `Fornberg.lagTable_succ_self`,
  `Fornberg.lagTable_of_lt`: Leibniz on a linear factor and the Lagrange basis polynomials of the
  nodes `0, …, i + 1` from those of `0, …, i`.
* `Fornberg.state_inv`: the invariant. After the nodes `0, …, i` (`Fornberg.state`), the entry
  `(j, d)`, `d ≤ m`, is `(derivative^[d] Lⱼ⁽ⁱ⁾).eval x₀` for `j ≤ i`, where `Lⱼ⁽ⁱ⁾` is the
  Lagrange basis polynomial of the nodes `0, …, i` (`Fornberg.lagTable`), and `0` for `j > i`.
* `fornbergRec_eq_fornbergWeights`: for distinct nodes the recursion computes
  `fornbergWeights` (the invariant at `i = k - 1` and `fornbergWeights_eq_lagrange`).
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Finset Polynomial

namespace Fornberg

/-- `n` passes of `f` from `init`, `f (n - 1) (… (f 0 init))`: a `for` loop over `0...n` whose
body is `f r` at the index `r`. -/
def loop {α : Type*} (f : ℕ → α → α) (init : α) : ℕ → α
  | 0 => init
  | n + 1 => f n (loop f init n)

/-- The node `l` (`x ⟨l, _⟩` for `l < k`, `0` beyond). -/
noncomputable def node {k : ℕ} (x : Fin k → ℝ) (l : ℕ) : ℝ :=
  if h : l < k then x ⟨l, h⟩ else 0

/-- The table `C` with the entry `(j, d)` set to `v`. -/
def setEntry (C : ℕ → ℕ → ℝ) (j d : ℕ) (v : ℝ) : ℕ → ℕ → ℝ :=
  fun j' d' => if j' = j ∧ d' = d then v else C j' d'

/-- The product `∏_{l<i} (xᵢ - x_l)` (`c2` of the recursion), one factor per pass. -/
noncomputable def prodDiff {k : ℕ} (x : Fin k → ℝ) (i : ℕ) : ℝ :=
  let xi : ℝ := node x i
  loop (fun l p => p * (xi - node x l)) 1 i

/-- The new row `i ≥ 1` of the table `C` from the old row `i - 1`:
`C[i][d] = c1 (d C[i-1][d-1] - c5 C[i-1][d]) / c2` for `d` from `min i m` down to `0`. -/
noncomputable def newRow (m i : ℕ) (c1 c2 c5 : ℝ) (C : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  let mn : ℕ := min i m
  loop (fun r C =>
    let d : ℕ := mn - r
    let prev : ℝ := C (i - 1) d
    let low : ℝ := if 0 < d then (d : ℝ) * C (i - 1) (d - 1) else 0
    setEntry C i d (c1 * (low - c5 * prev) / c2)) C (mn + 1)

/-- The old row `j` of the table `C` after the node `i` is added:
`C[j][d] = (c4 C[j][d] - d C[j][d-1]) / c3` for `d` from `min i m` down to `0`. -/
noncomputable def oldRow (m i j : ℕ) (c4 c3 : ℝ) (C : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  let mn : ℕ := min i m
  loop (fun r C =>
    let d : ℕ := mn - r
    let cur : ℝ := C j d
    let low : ℝ := if 0 < d then (d : ℝ) * C j (d - 1) else 0
    setEntry C j d ((c4 * cur - low) / c3)) C (mn + 1)

/-- Adding the node `i ≥ 1` to the table `C`: `c1` is the previous product and `c5` the previous
`c4`. Returns the new table, the new `c1` and the new `c4`. -/
noncomputable def nodeStep {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m i : ℕ) (C : ℕ → ℕ → ℝ)
    (c1 c5 : ℝ) : (ℕ → ℕ → ℝ) × ℝ × ℝ :=
  let xi : ℝ := node x i
  let c2 : ℝ := prodDiff x i
  let c4 : ℝ := xi - x₀
  let C : ℕ → ℕ → ℝ := newRow m i c1 c2 c5 C
  let C : ℕ → ℕ → ℝ := loop (fun j C => oldRow m i j c4 (xi - node x j) C) C i
  (C, c2, c4)

/-- The table after all `k` nodes are added: it starts with `C[0][0] = 1` and all other entries
`0`, `c1 = 1` and `c4 = x₀' - x₀` (the node `0`); the nodes `1, …, k - 1` are then added by
`nodeStep` (the pass `r` adds the node `r + 1`). For `k = 0` the table is `0`. -/
noncomputable def table {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m : ℕ) : ℕ → ℕ → ℝ :=
  if 0 < k then
    let C : ℕ → ℕ → ℝ := setEntry 0 0 0 1
    let s : (ℕ → ℕ → ℝ) × ℝ × ℝ :=
      loop (fun r s => nodeStep x x₀ m (r + 1) s.1 s.2.1 s.2.2) (C, 1, node x 0 - x₀) (k - 1)
    s.1
  else 0

end Fornberg

open Fornberg

/-- Fornberg's recursion, the mirror of `Impl.FinDiff.fornberg`: the weights of the `m`-th
derivative at `x₀` on the nodes `x`, the column `m` of `Fornberg.table`; `0` for `m ≥ k`. -/
noncomputable def fornbergRec {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m : ℕ) : Fin k → ℝ :=
  if k ≤ m then 0 else fun j => table x x₀ m j m


namespace Fornberg

/-! ### The loops -/

/-- A loop that multiplies by `g l` at the pass `l` computes `∏_{l<n} g l`.
Proof: routine (induction on `n`). -/
theorem loop_mul_prod (g : ℕ → ℝ) (n : ℕ) :
    loop (fun l p => p * g l) 1 n = ∏ l ∈ range n, g l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, ih, prod_range_succ]

/-- `prodDiff` is `∏_{l<i} (xᵢ - x_l)`.
Proof: routine (`loop_mul_prod`). -/
theorem prodDiff_eq {k : ℕ} (x : Fin k → ℝ) (i : ℕ) :
    prodDiff x i = ∏ l ∈ range i, (node x i - node x l) :=
  loop_mul_prod _ i

/-- The descending loop that writes, at the pass `r`, the entry `(row, mn - r)` with a value
`F C (mn - r)` that reads the row `src` at the columns `mn - r` and `mn - r - 1` only: after `r`
passes the entries `(row, d)`, `mn < d + r`, `d ≤ mn` hold `F C d` of the initial table, the
others are unchanged. The descending order is what makes `F` read the old values.
Proof: medium (induction on `r`; the entries read by the pass `r` are not yet written). -/
theorem loop_desc (row src mn : ℕ) (F : (ℕ → ℕ → ℝ) → ℕ → ℝ)
    (hF : ∀ C C' d, C src d = C' src d → (0 < d → C src (d - 1) = C' src (d - 1)) →
      F C d = F C' d)
    (C : ℕ → ℕ → ℝ) (r : ℕ) (hr : r ≤ mn + 1) (j' d' : ℕ) :
    loop (fun r C => setEntry C row (mn - r) (F C (mn - r))) C r j' d' =
      if j' = row ∧ mn < d' + r ∧ d' ≤ mn then F C d' else C j' d' := by
  induction r generalizing j' d' with
  | zero =>
    simp only [loop]
    rw [ite_eq_right (by omega)]
  | succ r ih =>
    simp only [loop, setEntry]
    by_cases hw : j' = row ∧ d' = mn - r
    · rw [ite_eq_left hw, ite_eq_left (by omega)]
      obtain ⟨rfl, rfl⟩ := hw
      refine hF _ _ _ ?_ fun hd => ?_
      · rw [ih (by omega), ite_eq_right (by omega)]
      · rw [ih (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right hw, ih (by omega)]
      by_cases h1 : j' = row ∧ mn < d' + r ∧ d' ≤ mn
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- What `newRow` computes: the entries `(i, d)`, `d ≤ min i m`, are
`c1 (d C[i-1][d-1] - c5 C[i-1][d]) / c2` of the initial table, the others are unchanged.
Proof: routine (`loop_desc`). -/
theorem newRow_apply (m i : ℕ) (c1 c2 c5 : ℝ) (C : ℕ → ℕ → ℝ) (j' d' : ℕ) :
    newRow m i c1 c2 c5 C j' d' =
      if j' = i ∧ d' ≤ min i m then
        c1 * ((if 0 < d' then (d' : ℝ) * C (i - 1) (d' - 1) else 0) - c5 * C (i - 1) d') / c2
      else C j' d' := by
  have h := loop_desc i (i - 1) (min i m)
    (fun C d => c1 * ((if 0 < d then (d : ℝ) * C (i - 1) (d - 1) else 0) - c5 * C (i - 1) d) / c2)
    (fun C C' d h0 h1 => by
      by_cases hd : 0 < d
      · simp only [ite_eq_left hd, h0, h1 hd]
      · simp only [ite_eq_right hd, h0])
    C (min i m + 1) le_rfl j' d'
  refine h.trans ?_
  by_cases hc : j' = i ∧ d' ≤ min i m
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega, hc.2⟩]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- What `oldRow` computes: the entries `(j, d)`, `d ≤ min i m`, are
`(c4 C[j][d] - d C[j][d-1]) / c3` of the initial table, the others are unchanged.
Proof: routine (`loop_desc`). -/
theorem oldRow_apply (m i j : ℕ) (c4 c3 : ℝ) (C : ℕ → ℕ → ℝ) (j' d' : ℕ) :
    oldRow m i j c4 c3 C j' d' =
      if j' = j ∧ d' ≤ min i m then
        (c4 * C j d' - (if 0 < d' then (d' : ℝ) * C j (d' - 1) else 0)) / c3
      else C j' d' := by
  have h := loop_desc j j (min i m)
    (fun C d => (c4 * C j d - (if 0 < d then (d : ℝ) * C j (d - 1) else 0)) / c3)
    (fun C C' d h0 h1 => by
      by_cases hd : 0 < d
      · simp only [ite_eq_left hd, h0, h1 hd]
      · simp only [ite_eq_right hd, h0])
    C (min i m + 1) le_rfl j' d'
  refine h.trans ?_
  by_cases hc : j' = j ∧ d' ≤ min i m
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega, hc.2⟩]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- The loop of `nodeStep` over the old rows `j < n`: each of them is updated from its own
initial values.
Proof: routine (induction on `n`, `oldRow_apply`). -/
theorem oldRows_apply (m i : ℕ) (c4 : ℝ) (c3 : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (n j' d' : ℕ) :
    loop (fun j C => oldRow m i j c4 (c3 j) C) C n j' d' =
      if j' < n ∧ d' ≤ min i m then
        (c4 * C j' d' - (if 0 < d' then (d' : ℝ) * C j' (d' - 1) else 0)) / c3 j'
      else C j' d' := by
  induction n generalizing j' d' with
  | zero => simp [loop]
  | succ n ih =>
    simp only [loop]
    rw [oldRow_apply]
    by_cases hc : j' = n ∧ d' ≤ min i m
    · obtain ⟨rfl, hd⟩ := hc
      rw [ite_eq_left (show j' = j' ∧ d' ≤ min i m from ⟨rfl, hd⟩),
        ite_eq_left (show j' < j' + 1 ∧ d' ≤ min i m from ⟨by omega, hd⟩), ih, ih,
        ite_eq_right (show ¬(j' < j' ∧ d' ≤ min i m) by omega),
        ite_eq_right (show ¬(j' < j' ∧ d' - 1 ≤ min i m) by omega)]
    · rw [ite_eq_right hc, ih]
      by_cases h1 : j' < n ∧ d' ≤ min i m
      · rw [ite_eq_left h1, ite_eq_left (show j' < n + 1 ∧ d' ≤ min i m from ⟨by omega, h1.2⟩)]
      · rw [ite_eq_right h1, ite_eq_right (show ¬(j' < n + 1 ∧ d' ≤ min i m) by omega)]

/-- What `nodeStep` does to the table: the old rows `j < i` and the new row `i` are updated, at
the columns `d ≤ min i m`, from the initial table; the other entries are unchanged.
Proof: routine (`newRow_apply`, `oldRows_apply`). -/
theorem nodeStep_fst_apply {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m i : ℕ) (C : ℕ → ℕ → ℝ)
    (c1 c5 : ℝ) (j' d' : ℕ) :
    (nodeStep x x₀ m i C c1 c5).1 j' d' =
      if j' < i ∧ d' ≤ min i m then
        ((node x i - x₀) * C j' d' - (if 0 < d' then (d' : ℝ) * C j' (d' - 1) else 0)) /
          (node x i - node x j')
      else if j' = i ∧ d' ≤ min i m then
        c1 * ((if 0 < d' then (d' : ℝ) * C (i - 1) (d' - 1) else 0) - c5 * C (i - 1) d') /
          prodDiff x i
      else C j' d' := by
  simp only [nodeStep]
  rw [oldRows_apply m i (node x i - x₀) (fun j => node x i - node x j)]
  by_cases h1 : j' < i ∧ d' ≤ min i m
  · have hj : j' ≠ i := by omega
    simp only [ite_eq_left h1, newRow_apply, hj, false_and, ite_false]
  · rw [ite_eq_right h1, ite_eq_right h1, newRow_apply]

/-! ### The Lagrange polynomials of the first nodes -/

/-- The `d`-th derivative at `x₀` of the Lagrange basis polynomial `Lⱼ⁽ⁱ⁾` of the nodes
`0, …, i`: the entry `(j, d)` of the table after the node `i` is added. -/
noncomputable def lagTable {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (i j d : ℕ) : ℝ :=
  (derivative^[d] (Lagrange.basis (range (i + 1)) (node x) j)).eval x₀

/-- The nodes are distinct on `0, …, k - 1`.
Proof: routine. -/
theorem node_injOn {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) :
    Set.InjOn (node x) (range k : Finset ℕ) := by
  intro a ha b hb hab
  have ha' : a < k := mem_range.mp ha
  have hb' : b < k := mem_range.mp hb
  simp only [node, dite_eq_left ha', dite_eq_left hb'] at hab
  exact congrArg Fin.val (hx hab)

/-- Leibniz for a linear factor: the `d`-th derivative of `(X - a) P` at `x₀` is
`(x₀ - a) P⁽ᵈ⁾(x₀) + d P⁽ᵈ⁻¹⁾(x₀)`.
Proof: routine (induction on `d`). -/
theorem eval_iterate_derivative_X_sub_C_mul (a x₀ : ℝ) (P : ℝ[X]) (d : ℕ) :
    (derivative^[d] ((X - C a) * P)).eval x₀ =
      (x₀ - a) * (derivative^[d] P).eval x₀ +
        (if 0 < d then (d : ℝ) * (derivative^[d - 1] P).eval x₀ else 0) := by
  have key : ∀ n : ℕ, derivative^[n + 1] ((X - C a) * P) =
      (X - C a) * derivative^[n + 1] P + C ((n : ℝ) + 1) * derivative^[n] P := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_one, Function.iterate_zero, id, derivative_mul,
        derivative_X_sub_C, Nat.cast_zero, zero_add, map_one]
      ring
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (n + 1),
        Function.iterate_succ_apply' _ n, derivative_add, derivative_mul, derivative_X_sub_C,
        derivative_C_mul]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
  rcases d with _ | n
  · simp
  · rw [key, ite_eq_left (Nat.succ_pos n)]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]

/-- Adding the node `i + 1` to the Lagrange basis polynomial of an old node `j ≤ i`:
`Lⱼ⁽ⁱ⁺¹⁾ = (X - x_{i+1}) Lⱼ⁽ⁱ⁾ / (xⱼ - x_{i+1})`.
Proof: routine (`Finset.prod_insert`). -/
theorem basis_succ_of_le (v : ℕ → ℝ) (i j : ℕ) (hj : j ≤ i) :
    Lagrange.basis (range (i + 2)) v j =
      C (v j - v (i + 1))⁻¹ * ((X - C (v (i + 1))) * Lagrange.basis (range (i + 1)) v j) := by
  rw [Lagrange.basis, Lagrange.basis, range_add_one (n := i + 1), erase_insert_of_ne (by omega),
    prod_insert (by simp)]
  simp only [Lagrange.basisDivisor]
  ring

/-- The Lagrange basis polynomial of the last node `n` of `0, …, n`:
`∏_{l<n} (X - x_l) / ∏_{l<n} (xₙ - x_l)`.
Proof: routine. -/
theorem basis_range_self (v : ℕ → ℝ) (n : ℕ) :
    Lagrange.basis (range (n + 1)) v n =
      C (∏ l ∈ range n, (v n - v l))⁻¹ * ∏ l ∈ range n, (X - C (v l)) := by
  rw [Lagrange.basis, range_add_one, erase_insert notMem_range_self]
  simp only [Lagrange.basisDivisor]
  rw [prod_mul_distrib, ← prod_inv_distrib, map_prod]

/-- The Lagrange basis polynomial of the new node `i + 1` from that of the node `i`:
`L_{i+1}⁽ⁱ⁺¹⁾ = (c1 / c2) (X - xᵢ) Lᵢ⁽ⁱ⁾` with `c1 = ∏_{l<i} (xᵢ - x_l)` and
`c2 = ∏_{l<i+1} (x_{i+1} - x_l)`.
Proof: routine (`basis_range_self`). -/
theorem basis_succ_self (v : ℕ → ℝ) (i : ℕ) (h1 : ∏ l ∈ range i, (v i - v l) ≠ 0) :
    Lagrange.basis (range (i + 2)) v (i + 1) =
      C ((∏ l ∈ range i, (v i - v l)) / ∏ l ∈ range (i + 1), (v (i + 1) - v l)) *
        ((X - C (v i)) * Lagrange.basis (range (i + 1)) v i) := by
  rw [basis_range_self v (i + 1), basis_range_self v i, prod_range_succ (fun l => X - C (v l)) i]
  have h : C ((∏ l ∈ range i, (v i - v l)) / ∏ l ∈ range (i + 1), (v (i + 1) - v l)) *
      C (∏ l ∈ range i, (v i - v l))⁻¹ = C (∏ l ∈ range (i + 1), (v (i + 1) - v l))⁻¹ := by
    rw [← C_mul, div_eq_mul_inv, mul_comm (∏ l ∈ range i, (v i - v l)), mul_assoc,
      mul_inv_cancel₀ h1, mul_one]
  linear_combination (-((∏ l ∈ range i, (X - C (v l))) * (X - C (v i)))) * h

/-- The old row update: `Lⱼ⁽ⁱ⁺¹⁾⁽ᵈ⁾(x₀) = ((x₀ - x_{i+1}) Lⱼ⁽ⁱ⁾⁽ᵈ⁾(x₀) + d Lⱼ⁽ⁱ⁾⁽ᵈ⁻¹⁾(x₀)) /
(xⱼ - x_{i+1})`.
Proof: routine (`basis_succ_of_le`, `eval_iterate_derivative_X_sub_C_mul`). -/
theorem lagTable_succ_of_le {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (i j d : ℕ) (hj : j ≤ i) :
    lagTable x x₀ (i + 1) j d =
      (node x j - node x (i + 1))⁻¹ * ((x₀ - node x (i + 1)) * lagTable x x₀ i j d +
        (if 0 < d then (d : ℝ) * lagTable x x₀ i j (d - 1) else 0)) := by
  rw [lagTable, basis_succ_of_le _ i j hj, iterate_derivative_C_mul, eval_mul, eval_C,
    eval_iterate_derivative_X_sub_C_mul]
  rfl

/-- The new row update: `L_{i+1}⁽ⁱ⁺¹⁾⁽ᵈ⁾(x₀) = (c1 / c2) ((x₀ - xᵢ) Lᵢ⁽ⁱ⁾⁽ᵈ⁾(x₀) +
d Lᵢ⁽ⁱ⁾⁽ᵈ⁻¹⁾(x₀))`.
Proof: routine (`basis_succ_self`, `eval_iterate_derivative_X_sub_C_mul`). -/
theorem lagTable_succ_self {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (i d : ℕ)
    (h1 : prodDiff x i ≠ 0) :
    lagTable x x₀ (i + 1) (i + 1) d =
      prodDiff x i / prodDiff x (i + 1) * ((x₀ - node x i) * lagTable x x₀ i i d +
        (if 0 < d then (d : ℝ) * lagTable x x₀ i i (d - 1) else 0)) := by
  rw [prodDiff_eq] at h1
  rw [lagTable, basis_succ_self _ i h1, iterate_derivative_C_mul, eval_mul, eval_C,
    eval_iterate_derivative_X_sub_C_mul, prodDiff_eq, prodDiff_eq]
  rfl

/-- The derivatives of order `d > i` of `Lⱼ⁽ⁱ⁾` vanish (its degree is `i`).
Proof: routine (`Lagrange.natDegree_basis`). -/
theorem lagTable_of_lt {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) (x₀ : ℝ)
    (i j d : ℕ) (hi : i < k) (hj : j ≤ i) (hd : i < d) : lagTable x x₀ i j d = 0 := by
  have hinj : Set.InjOn (node x) (range (i + 1) : Finset ℕ) :=
    (node_injOn x hx).mono (Finset.coe_subset.mpr (range_subset_range.mpr (by omega)))
  rw [lagTable, iterate_derivative_eq_zero, eval_zero]
  rw [Lagrange.natDegree_basis hinj (mem_range.mpr (by omega)), card_range]
  omega

/-- `c1` of the recursion does not vanish on distinct nodes.
Proof: routine. -/
theorem prodDiff_ne_zero {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) (i : ℕ)
    (hi : i < k) : prodDiff x i ≠ 0 := by
  rw [prodDiff_eq, prod_ne_zero_iff]
  intro l hl h
  have hl' : l < i := mem_range.mp hl
  have := node_injOn x hx (mem_range.mpr hi) (mem_range.mpr (by omega)) (sub_eq_zero.mp h)
  omega

/-- The node `l < k` is `x l`.
Proof: routine. -/
theorem node_fin {k : ℕ} (x : Fin k → ℝ) (l : Fin k) : node x l = x l :=
  dite_eq_left l.2

/-- The Lagrange basis polynomial of all `k` nodes on `range k` is that of `Finset.univ`.
Proof: routine (`Finset.mul_prod_erase`, `Fin.prod_univ_eq_prod_range`). -/
theorem basis_range_eq {k : ℕ} (x : Fin k → ℝ) (j : Fin k) :
    Lagrange.basis (range k) (node x) j = Lagrange.basis univ x j := by
  have key : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ[X]) (a : ι), a ∈ s →
      ∏ l ∈ s.erase a, f l = ∏ l ∈ s, if l = a then 1 else f l := by
    intro ι _ s f a ha
    rw [← mul_prod_erase s _ ha, ite_eq_left rfl, one_mul]
    exact prod_congr rfl fun l hl => (ite_eq_right (ne_of_mem_erase hl)).symm
  rw [Lagrange.basis, Lagrange.basis, key _ _ _ (mem_range.mpr j.2), key _ _ _ (mem_univ j),
    ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun l _ => ?_
  simp only [Fin.val_inj, node_fin]

/-! ### The invariant -/

/-- The state `(C, c1, c4)` of the recursion after the nodes `0, …, i`. -/
noncomputable def state {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m i : ℕ) : (ℕ → ℕ → ℝ) × ℝ × ℝ :=
  loop (fun r s => nodeStep x x₀ m (r + 1) s.1 s.2.1 s.2.2) (setEntry 0 0 0 1, 1, node x 0 - x₀) i

/-- The invariant at the first node: `C[0][d] = L₀⁽⁰⁾⁽ᵈ⁾(x₀)` (`1` for `d = 0`, else `0`).
Proof: routine (`Lagrange.basis_singleton`). -/
theorem state_zero_fst {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m j d : ℕ) :
    (state x x₀ m 0).1 j d = if j ≤ 0 then lagTable x x₀ 0 j d else 0 := by
  show setEntry 0 0 0 1 j d = _
  rw [setEntry]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left (le_refl 0), lagTable, zero_add, range_one, Lagrange.basis_singleton]
    rcases d with _ | d
    · simp
    · rw [iterate_derivative_one (Nat.succ_pos d)]
      simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

/-- The invariant of the recursion: after the nodes `0, …, i` (`i < k`), `c1` is
`∏_{l<i} (xᵢ - x_l)`, `c4` is `xᵢ - x₀`, and the entry `(j, d)`, `d ≤ m`, of the table is
`Lⱼ⁽ⁱ⁾⁽ᵈ⁾(x₀)` for `j ≤ i` and `0` for `j > i`.
Proof: hard (induction on `i`; `nodeStep_fst_apply`, the Lagrange updates
`lagTable_succ_of_le`, `lagTable_succ_self`, and `lagTable_of_lt` for the entries not written). -/
theorem state_inv {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) (x₀ : ℝ) (m : ℕ) :
    ∀ i, i < k → (state x x₀ m i).2.1 = prodDiff x i ∧ (state x x₀ m i).2.2 = node x i - x₀ ∧
      ∀ j d, d ≤ m → (state x x₀ m i).1 j d = if j ≤ i then lagTable x x₀ i j d else 0
  | 0, _ => ⟨rfl, rfl, fun j d _ => state_zero_fst x x₀ m j d⟩
  | i + 1, hi => by
    obtain ⟨h1, h2, h3⟩ := state_inv x hx x₀ m i (by omega)
    refine ⟨rfl, rfl, fun j d hd => ?_⟩
    show (nodeStep x x₀ m (i + 1) (state x x₀ m i).1 (state x x₀ m i).2.1
      (state x x₀ m i).2.2).1 j d = _
    rw [nodeStep_fst_apply, h1, h2, Nat.add_sub_cancel]
    by_cases hA : j < i + 1 ∧ d ≤ min (i + 1) m
    · have hj : j ≤ i := by omega
      have hne : node x (i + 1) - node x j ≠ 0 := by
        intro h
        have := node_injOn x hx (mem_range.mpr hi) (mem_range.mpr (by omega)) (sub_eq_zero.mp h)
        omega
      rw [ite_eq_left hA, ite_eq_left (show j ≤ i + 1 by omega), lagTable_succ_of_le x x₀ i j d hj,
        h3 j d hd, ite_eq_left hj, ← neg_sub (node x (i + 1)), inv_neg]
      by_cases hd0 : 0 < d
      · rw [ite_eq_left hd0, ite_eq_left hd0, h3 j (d - 1) (by omega), ite_eq_left hj]
        field_simp
        ring
      · rw [ite_eq_right hd0, ite_eq_right hd0]
        field_simp
        ring
    · rw [ite_eq_right hA]
      by_cases hB : j = i + 1 ∧ d ≤ min (i + 1) m
      · obtain ⟨rfl, hdB⟩ := hB
        rw [ite_eq_left (show i + 1 = i + 1 ∧ d ≤ min (i + 1) m from ⟨rfl, hdB⟩),
          ite_eq_left (le_refl (i + 1)),
          lagTable_succ_self x x₀ i d (prodDiff_ne_zero x hx i (by omega)),
          h3 i d hd, ite_eq_left (le_refl i)]
        by_cases hd0 : 0 < d
        · rw [ite_eq_left hd0, ite_eq_left hd0, h3 i (d - 1) (by omega), ite_eq_left (le_refl i)]
          ring
        · rw [ite_eq_right hd0, ite_eq_right hd0]
          ring
      · rw [ite_eq_right hB, h3 j d hd]
        by_cases hj : j ≤ i + 1
        · have hdi : i + 1 < d := by omega
          rw [ite_eq_left hj, lagTable_of_lt x hx x₀ (i + 1) j d hi hj hdi]
          by_cases hj' : j ≤ i
          · rw [ite_eq_left hj', lagTable_of_lt x hx x₀ i j d (by omega) hj' (by omega)]
          · rw [ite_eq_right hj']
        · rw [ite_eq_right hj, ite_eq_right (by omega)]

end Fornberg

open Fornberg

/-- Fornberg's recursion computes the Fornberg weights on distinct nodes:
`fornbergRec x x₀ m = fornbergWeights x x₀ m`.
Proof: hard (`state_inv` at `i = k - 1`, `fornbergWeights_eq_lagrange`; `fornbergWeights_of_le`
for `m ≥ k`). -/
theorem fornbergRec_eq_fornbergWeights {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x)
    (x₀ : ℝ) (m : ℕ) : fornbergRec x x₀ m = fornbergWeights x x₀ m := by
  by_cases hkm : k ≤ m
  · rw [fornbergRec, ite_eq_left hkm, fornbergWeights_of_le x x₀ m hkm]
  · funext j
    have hk : 0 < k := by omega
    rw [fornbergRec, ite_eq_right hkm, fornbergWeights_eq_lagrange x hx]
    show (if 0 < k then (state x x₀ m (k - 1)).1 else 0) j m = _
    rw [ite_eq_left hk, ((state_inv x hx x₀ m (k - 1) (by omega)).2.2 j m le_rfl),
      ite_eq_left (show (j : ℕ) ≤ k - 1 by omega), lagTable, Nat.sub_add_cancel hk,
      basis_range_eq]

end SciLean.Theory.FinDiff
