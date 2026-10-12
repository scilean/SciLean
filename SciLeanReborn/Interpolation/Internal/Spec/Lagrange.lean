module

public import SciLeanReborn.Interpolation.Internal.Impl.Interp1D
public import SciLeanReborn.Interpolation.Internal.Spec.Defs
public import SciLeanReborn.Interpolation.Internal.Spec.Piecewise
public import SciLeanReborn.Interpolation.Internal.Theory.Lagrange
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Spec: barycentric Lagrange interpolation at `ℝ`

`Impl.Interp.Bary.weights` are Mathlib's `Lagrange.nodalWeight` of the nodes
(`baryWeights_eq_nodalWeight`). `Bary.evalWith` returns the data at a node, and elsewhere is the
second barycentric form (`evalWith_node`, `evalWith_not_node`; loop invariants through
`forAllIn'_rco_result`, `forAllIn'_rco_result₂` for the two-variable loop). Hence `lagrange`
evaluates `Lagrange.interpolate` componentwise (`Interp1D.eval_lagrange`): the cases `n < 2` by
hand, a node by `Lagrange.eval_interpolate_at_node`, elsewhere by
`Lagrange.eval_interpolate_not_at_node'`. `eval_node_lagrange` is the `lagrange` case of
`eval_node`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Interp

open NumLean SciLeanReborn.Interp SciLeanReborn.Impl.Interp SciLeanReborn.Impl.LinearAlgebra
open SciLeanReborn.Spec.LinearAlgebra
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result)

variable {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ}

/-- `forAllIn'_rco_result` for a loop whose state is two mutable variables (an `MProd`;
`for_all_fast`
then uses its own `ForAllIn'` instance, which is the same fold).
Proof: routine (both instances are `rcoNatEntries` folds). -/
theorem forAllIn'_rco_result₂ {β γ : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : MProd β γ)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → MProd β γ → MProd β γ)
    (P : ℕ → MProd β γ → Prop) (Q : MProd β γ → Prop) (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) := by
  have h := forAllIn'_rco_result lo hi hle init f P Q h0 hstep hQ
  rw [(Meta.ForAll.instLawfulForAllIn'RcoNat (β := MProd β γ)).forAllIn'_eq_foldl] at h
  rw [(Meta.ForAll.instLawfulForAllIn'RcoNatMProd2 (β := β) (γ := γ)).forAllIn'_eq_foldl]
  exact h

/-- The barycentric weights are Mathlib's nodal weights `∏_{k≠i} (xᵢ − xₖ)⁻¹` (no common factor).
Proof: routine (loop invariant: the product over the first `k` nodes other than `i`). -/
theorem baryWeights_eq_nodalWeight (xs : ℝ^[n]) (i : Fin n) :
    (Bary.weights xs).get i = Lagrange.nodalWeight Finset.univ (Nodes xs) i := by
  unfold Bary.weights
  rw [← Tensor.getElem_eq_get, Tensor.getElem_ofFn]
  simp only [Id.run, ite_not, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  rw [one_div]
  congr 1
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) 1 _
    (fun k s => s = ∏ j ∈ Finset.range k, if h : j < n then
      (if j ≠ i.1 then xs.get i - xs.get ⟨j, h⟩ else 1) else 1)
    (fun s => s = ∏ j ∈ Finset.univ.erase i, (Nodes xs i - Nodes xs j)) (by simp) ?_ ?_
  · intro k hk s hs
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    rw [Finset.prod_range_succ, ← hs]
    simp only [hk', dite_true]
    by_cases h : k = i.1
    · simp only [h, ne_eq, not_true_eq_false, ite_false, mul_one]
      rfl
    · simp only [h, ne_eq, not_false_eq_true, ite_true]
      rfl
  · intro s hs
    rw [hs, ← Finset.filter_ne' Finset.univ i, Finset.prod_filter,
      ← Fin.prod_univ_eq_prod_range (fun j => if h : j < n then
        (if j ≠ i.1 then xs.get i - xs.get ⟨j, h⟩ else 1) else 1) n]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [Nodes, Tensor.getElem_eq_get, Fin.ext_iff]

/-- `findNode` returns a node equal to `x`, and `none` only if there is none.
Proof: routine (loop invariant on the first `k` nodes). -/
theorem findNode_spec (xs : ℝ^[n]) (x : ℝ) :
    (∀ i, Bary.findNode xs x = some i → xs.get i = x) ∧
      (Bary.findNode xs x = none → ∀ i : Fin n, xs.get i ≠ x) := by
  unfold Bary.findNode
  simp only [Id.run]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) none _
    (fun k r => (∀ i, r = some i → xs.get i = x ∧ i.1 < k) ∧
      (r = none → ∀ (j : ℕ) (hj : j < n), j < k → xs.get ⟨j, hj⟩ ≠ x))
    (fun r => (∀ i, r = some i → xs.get i = x) ∧ (r = none → ∀ i : Fin n, xs.get i ≠ x))
    (by simp) ?_ ?_
  · intro k hk r hr
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    simp only [req_real]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨fun i hi => ?_, fun h => absurd h (by simp)⟩
      have : (⟨k, hk'⟩ : Fin n) = i := Option.some.inj hi
      subst this
      exact ⟨hc.2.symm, Nat.lt_succ_self _⟩
    · change (∀ i, r = some i → _) ∧ (r = none → _)
      refine ⟨fun i hi => ?_, fun h j hj hjk => ?_⟩
      · exact ⟨(hr.1 i hi).1, Nat.lt_succ_of_lt (hr.1 i hi).2⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h' | h'
        · exact hr.2 h j hj h'
        · subst h'
          simp only [Bool.and_eq_true, decide_eq_true_eq, h, Option.isNone_none, true_and ] at hc
          exact fun e => hc e.symm
  · rintro r ⟨h1, h2⟩
    exact ⟨fun i hi => (h1 i hi).1, fun hr i => h2 hr i.1 i.2 i.2⟩

/-- Away from the nodes, `evalWith` is the second barycentric form, componentwise.
Proof: routine (loop invariant: the partial sums over the first `k` nodes). -/
theorem evalWith_not_node (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (w : ℝ^[n]) (x : ℝ)
    (hx : ∀ i : Fin n, xs.get i ≠ x) (j : J) :
    (Bary.evalWith xs ys w x)[j] =
      (∑ i : Fin n, w.get i / (x - xs.get i) * (ys.get i)[j]) /
        ∑ i : Fin n, w.get i / (x - xs.get i) := by
  have hnone : Bary.findNode xs x = none := by
    rcases h : Bary.findNode xs x with _ | i
    · rfl
    · exact absurd ((findNode_spec xs x).1 i h) (hx i)
  unfold Bary.evalWith
  rw [hnone]
  simp only [Id.run]
  have key : ∀ S : MProd (ℝ^[J]) ℝ, ((∀ k : J, S.fst[k] = ∑ i : Fin n, w.get i / (x - xs.get i) *
      (ys.get i)[k])
      ∧ S.snd = ∑ i : Fin n, w.get i / (x - xs.get i)) →
      ((1 / S.snd) • S.fst)[j] =
      (∑ i : Fin n, w.get i / (x - xs.get i) * (ys.get i)[j]) /
        ∑ i : Fin n, w.get i / (x - xs.get i) := by
    rintro S ⟨h1, h2⟩
    rw [Tensor.getElem_smul, h1, h2, smul_eq_mul, one_div, inv_mul_eq_div]
  refine key _ ?_
  let c : ℕ → ℝ := fun i => if h : i < n then w.get ⟨i, h⟩ / (x - xs.get ⟨i, h⟩) else 0
  let g : J → ℕ → ℝ := fun k i =>
    if h : i < n then w.get ⟨i, h⟩ / (x - xs.get ⟨i, h⟩) * (ys.get ⟨i, h⟩)[k] else 0
  refine forAllIn'_rco_result₂ 0 n (Nat.zero_le _) (⟨0, 0⟩ : MProd (ℝ^[J]) ℝ) _
    (fun (k : ℕ) (S : MProd (ℝ^[J]) ℝ) => (∀ l : J, S.fst[l] = ∑ i ∈ Finset.range k, g l i) ∧
      S.snd = ∑ i ∈ Finset.range k, c i)
    (fun (S : MProd (ℝ^[J]) ℝ) => (∀ l : J, S.fst[l] = ∑ i : Fin n, w.get i / (x - xs.get i) *
        (ys.get i)[l]) ∧
      S.snd = ∑ i : Fin n, w.get i / (x - xs.get i)) ?_ ?_ ?_
  · refine ⟨fun l => ?_, by simp⟩
    simp [Tensor.getElem_zero]
  · intro k hk S ⟨h1, h2⟩
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    change (∀ l : J, (S.fst + _)[l] = _) ∧ S.snd + _ = _
    refine ⟨fun l => ?_, ?_⟩
    · rw [Tensor.getElem_add, Tensor.getElem_smul, h1, Finset.sum_range_succ]
      simp [g, hk', smul_eq_mul]
    · rw [h2, Finset.sum_range_succ]
      simp [c, hk']
  · rintro S ⟨h1, h2⟩
    refine ⟨fun l => ?_, ?_⟩
    · rw [h1, ← Fin.sum_univ_eq_sum_range (g l) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g]
    · rw [h2, ← Fin.sum_univ_eq_sum_range c n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c]

/-- At a node, `evalWith` returns the node's value (nodes are distinct).
Proof: routine. -/
theorem evalWith_node (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (w : ℝ^[n]) (hx : StrictMono (Nodes xs))
    (i : Fin n) : Bary.evalWith xs ys w (xs.get i) = ys.get i := by
  unfold Bary.evalWith
  rcases h : Bary.findNode xs (xs.get i) with _ | i'
  · exact absurd rfl ((findNode_spec xs _).2 h i)
  · have := (findNode_spec xs _).1 i' h
    have e : i' = i := hx.injective (by simpa [Nodes, Tensor.getElem_eq_get] using this)
    subst e
    rfl

/-- `lagrange` evaluates Mathlib's Lagrange interpolation polynomial, componentwise.
Proof: routine (`n < 2` directly; at a node `Lagrange.eval_interpolate_at_node`; elsewhere the
second barycentric form `Lagrange.eval_interpolate_not_at_node'` with the weights `nodalWeight`). -/
theorem Interp1D.eval_lagrange (xs : ℝ^[n]) (ys : (ℝ^[J])^[n])
    (hx : StrictMono (Nodes xs)) (x : ℝ) (j : J) :
    (Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .lagrange xs ys) x)[j] =
      (Lagrange.interpolate Finset.univ (Nodes xs) (fun i => ys[i][j])).eval x := by
  have hinj : Set.InjOn (Nodes xs) (Finset.univ : Finset (Fin n)) := fun a _ b _ h => hx.injective h
  by_cases hn : n < 2
  · rw [eval_of_lt_two _ hn]
    rcases (by omega : n = 0 ∨ n = 1) with h0 | h1
    · subst h0
      simp [Impl.Interp.firstValue, Tensor.getElem_zero]
    · subst h1
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
      rw [hu, Lagrange.interpolate_singleton]
      simp [Impl.Interp.firstValue, Impl.Interp.interp1D, Tensor.getElem_eq_get]
  · have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have he : Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .lagrange xs ys) x =
        Bary.evalWith xs ys (Bary.weights xs) x := by
      unfold Impl.Interp.Interp1D.eval
      simp only [hn, ↓reduceIte]
      rfl
    rw [he]
    by_cases hnode : ∃ i : Fin n, xs.get i = x
    · obtain ⟨i, rfl⟩ := hnode
      rw [evalWith_node xs ys _ hx i]
      have := Lagrange.eval_interpolate_at_node (fun k => ys[k][j]) hinj (Finset.mem_univ i)
      simpa [Nodes, Tensor.getElem_eq_get] using this.symm
    · replace hnode : ∀ i : Fin n, xs.get i ≠ x := fun i hi => hnode ⟨i, hi⟩
      rw [evalWith_not_node xs ys _ x hnode j,
        Lagrange.eval_interpolate_not_at_node' _ hinj hn']
      · simp only [baryWeights_eq_nodalWeight, div_eq_mul_inv, Nodes, Tensor.getElem_eq_get]
      · intro i _ h
        exact hnode i (by simpa [Nodes, Tensor.getElem_eq_get] using h.symm)

/-- The `lagrange` case of `eval_node`: the interpolant reproduces the data at the nodes.
Proof: routine (`n < 2` is `y₀`; otherwise `evalWith_node`). -/
theorem eval_node_lagrange (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (hm : p.method = .lagrange) (i : Fin n) :
    Impl.Interp.Interp1D.eval p p.nodes[i] = p.values[i] := by
  obtain ⟨m, xs, ys⟩ := p
  simp only at hm hx ⊢
  subst hm
  simp only [Tensor.getElem_eq_get]
  change Impl.Interp.Interp1D.eval (Impl.Interp.interp1D _ xs ys) _ = _
  have hn0 : 0 < n := i.pos
  by_cases hn : n < 2
  · rw [eval_of_lt_two _ hn]
    have : i = ⟨0, hn0⟩ := Fin.ext (by have := i.2; omega)
    subst this
    simp [Impl.Interp.firstValue, Impl.Interp.interp1D, hn0]
  · have he : Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .lagrange xs ys) (xs.get i) =
        Bary.evalWith xs ys (Bary.weights xs) (xs.get i) := by
      unfold Impl.Interp.Interp1D.eval
      simp only [hn, ↓reduceIte]
      rfl
    rw [he, evalWith_node xs ys _ hx i]

/-- A component of a finite sum of tensors is the sum of the components.
Proof: routine (induction on the finset). -/
theorem getElem_finset_sum {ι : Type} (s : Finset ι) (g : ι → ℝ^[J]) (j : J) :
    (∑ i ∈ s, g i)[j] = ∑ i ∈ s, (g i)[j] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tensor.getElem_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Tensor.getElem_add, ih]

/-- `lagrange` evaluates the vector-valued Lagrange interpolant of `Theory.Interp.lagrangeVec`.
Proof: routine (extensionality over `J`; `eval_lagrange` and `Lagrange.interpolate_apply`). -/
theorem eval_lagrange_vec (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs)) (x : ℝ) :
    Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .lagrange xs ys) x =
      Theory.Interp.lagrangeVec (Nodes xs) (fun i => ys[i]) x := by
  refine Tensor.ext fun j => ?_
  rw [Interp1D.eval_lagrange xs ys hx x j]
  simp only [Theory.Interp.lagrangeVec, getElem_finset_sum, Tensor.getElem_smul, smul_eq_mul,
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end SciLeanReborn.Spec.Interp
