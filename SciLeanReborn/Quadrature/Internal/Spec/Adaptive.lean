module

public import SciLeanReborn.Quadrature.Types
public import SciLeanReborn.Quadrature.Internal.Impl.Rule
public import SciLeanReborn.Quadrature.Internal.Impl.Gauss
public import SciLeanReborn.Quadrature.Internal.Impl.Adaptive
public import SciLeanReborn.Quadrature.Internal.Theory.ChangeOfVariables
public import SciLeanReborn.Quadrature.Internal.Theory.Partition
public import SciLeanReborn.Quadrature.Internal.Spec.Rule
public import SciLeanReborn.Quadrature.Internal.Spec.Gauss
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm

/-!
# Spec: adaptive and improper integration

`Impl.Quad.integrate` and `Impl.Quad.integrateOn` satisfy the theorems of
`SciLeanReborn.Quadrature`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### `for_all_fast` loops with two additive accumulators -/

/-- The two-accumulator loop `forAllInRcoNatMProd2Loop (0...m)` from `i`, whose body adds `c j`
to the first accumulator and `d j` to the second, adds `∑ j ∈ [i, m), c j` and
`∑ j ∈ [i, m), d j`. Proof: routine (induction on `m - i`). -/
theorem rcoNatMProd2Loop_add_sum {β γ : Type} [AddCommMonoid β] [AddCommMonoid γ] (m : ℕ)
    (c : ℕ → β) (d : ℕ → γ) (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → MProd β γ → MProd β γ)
    (hg : ∀ j hj acc, g j hj acc = ⟨acc.1 + c j, acc.2 + d j⟩) :
    ∀ (k i : ℕ) (hlo : 0 ≤ i), m - i = k → ∀ (u : β) (v : γ),
      Meta.ForAll.forAllInRcoNatMProd2Loop (0...m : Std.Rco ℕ) i hlo u v g =
        ⟨u + ∑ j ∈ Finset.Ico i m, c j, v + ∑ j ∈ Finset.Ico i m, d j⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hlo hk u v
    unfold Meta.ForAll.forAllInRcoNatMProd2Loop
    split
    · rename_i h
      change i < m at h
      omega
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, Finset.sum_empty, add_zero,
        add_zero]
  | succ k ih =>
    intro i hlo hk u v
    unfold Meta.ForAll.forAllInRcoNatMProd2Loop
    split
    · simp only [hg]
      rw [ih (i + 1) _ (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m), add_assoc, add_assoc]
    · rename_i h
      change ¬ i < m at h
      omega

/-- A `for_all_fast` loop over `0...m` with two accumulators whose body adds `c j` to the first
and `d j` to the second returns the initial values plus `∑ j < m, c j` and `∑ j < m, d j`.
Proof: routine (`rcoNatMProd2Loop_add_sum`). -/
theorem forAllIn'_add_sum₂ {β γ : Type} [AddCommMonoid β] [AddCommMonoid γ] (m : ℕ)
    (init : MProd β γ) (c : ℕ → β) (d : ℕ → γ)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → MProd β γ → MProd β γ)
    (hg : ∀ j hj acc, g j hj acc = ⟨acc.1 + c j, acc.2 + d j⟩) :
    Meta.ForAll.ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) init g =
      ⟨init.1 + ∑ j ∈ Finset.range m, c j, init.2 + ∑ j ∈ Finset.range m, d j⟩ := by
  rw [Finset.range_eq_Ico]
  exact rcoNatMProd2Loop_add_sum m c d g hg m 0 (Nat.zero_le _) (by omega) init.1 init.2

/-- A sum over `j < 2n + 1` whose even terms vanish is the sum of the odd terms `e (2i + 1)`,
`i < n`. Proof: routine (induction on `n`). -/
theorem sum_range_odd {M : Type} [AddCommMonoid M] (e : ℕ → M) (he : ∀ j, j % 2 = 0 → e j = 0)
    (n : ℕ) : ∑ j ∈ Finset.range (2 * n + 1), e j = ∑ i ∈ Finset.range n, e (2 * i + 1) := by
  induction n with
  | zero => simp [he 0 rfl]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, he (2 * n + 1 + 1) (by omega), add_zero]

/-- A sum over the indices of an array is the sum of its list. Proof: routine. -/
theorem sum_range_array {α M : Type} [AddCommMonoid M] (a : Array α) (c : α → M) :
    ∑ j ∈ Finset.range a.size, (if h : j < a.size then c a[j] else 0) =
      (a.toList.map c).sum := by
  rw [Finset.sum_range]
  simp only [Fin.is_lt, dite_true]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-! ### The segment heap permutes its entries -/

section Heap

open Impl.Quad

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs] {Y : Type}

/-- `siftUp` permutes the array. Proof: routine (induction on the index, `Array.swap_perm`). -/
theorem siftUp_perm (a : Array (Segment R Y)) (i : ℕ) (hi : i < a.size) :
    (SegmentHeap.siftUp a i hi).toList.Perm a.toList := by
  fun_induction SegmentHeap.siftUp a i hi with
  | case1 => exact List.Perm.refl _
  | case2 a i hi h0 hp hlt ih => exact ih.trans (Array.swap_perm _ _).toList
  | case3 => exact List.Perm.refl _

/-- `siftDown` permutes the array. Proof: routine (induction on `size - i`, `Array.swap_perm`). -/
theorem siftDown_perm (a : Array (Segment R Y)) (i : ℕ) :
    (SegmentHeap.siftDown a i).toList.Perm a.toList := by
  fun_induction SegmentHeap.siftDown a i with
  | case1 a i hl hi c c' hic hc hx hlt ih =>
    simp only [hx, hlt, ite_true]
    exact ih.trans (Array.swap_perm _ _).toList
  | case2 a i hl hi c c' hic hc hx hlt =>
    simp only [hx, hlt]
    exact List.Perm.refl _
  | case3 => exact List.Perm.refl _

/-- `push` adds the segment. Proof: routine (`siftUp_perm`). -/
theorem push_perm (a : Array (Segment R Y)) (s : Segment R Y) :
    (SegmentHeap.push a s).toList.Perm (s :: a.toList) :=
  (siftUp_perm _ _ _).trans (by simp)

/-- A nonempty array is its last element followed by its `pop`, up to permutation.
Proof: routine. -/
theorem toList_perm_back_pop {α : Type} (c : Array α) (h : 0 < c.size) :
    c.toList.Perm (c[c.size - 1] :: c.pop.toList) := by
  have hne : c.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h)
  rw [Array.toList_pop]
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.getLast_eq_getElem]
  simp

/-- `popMax` splits the array into the returned segment and the rest. Proof: routine. -/
theorem popMax_perm (a : Array (Segment R Y)) (h : 0 < a.size) :
    ((SegmentHeap.popMax a h).1 :: (SegmentHeap.popMax a h).2.toList).Perm a.toList := by
  unfold SegmentHeap.popMax
  dsimp only
  have hb := toList_perm_back_pop (a.swap 0 (a.size - 1) h (by omega)) (by simpa using h)
  simp only [Array.size_swap, Array.getElem_swap_right] at hb
  exact ((siftDown_perm _ 0).cons _).trans (hb.symm.trans (Array.swap_perm _ _).toList)

end Heap

/-! ### Segments at `ℝ` -/

/-- `sumSegments` returns the sums of `K` and of `err` over the array. Proof: routine. -/
theorem sumSegments_eq (a : Array (Impl.Quad.Segment ℝ (ℝ^[J]))) :
    Impl.Quad.sumSegments a =
      ((a.toList.map Impl.Quad.Segment.K).sum, (a.toList.map Impl.Quad.Segment.err).sum) := by
  unfold Impl.Quad.sumSegments
  simp only [Id.run, pure, bind]
  rw [forAllIn'_add_sum₂ a.size _ (fun j => if h : j < a.size then a[j].K else 0)
    (fun j => if h : j < a.size then a[j].err else 0) _ ?_]
  · simp only [zero_add, sum_range_array]
  · intro j hj acc
    have hj' : j < a.size := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]

/-- What `evalSegment` computes: the segment `[l, r]` with the Kronrod value and the norm of the
Kronrod–Gauss difference, provided the Gauss nodes are the odd-indexed Kronrod nodes whenever
`shared`. Proof: routine (`Rule.apply_eq`; the Gauss sum is the sum over the odd indices). -/
theorem evalSegment_spec {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1)) (shared : Bool)
    (f : ℝ → ℝ^[J]) (l r : ℝ)
    (hsh : shared = true → ∀ j (hj : j < n),
      g.nodes.get ⟨j, hj⟩ = k.nodes.get ⟨2 * j + 1, by omega⟩) :
    (Impl.Quad.evalSegment g k shared f l r).l = l ∧
      (Impl.Quad.evalSegment g k shared f l r).r = r ∧
      (Impl.Quad.evalSegment g k shared f l r).K = Impl.Quad.Rule.apply k f l r ∧
      (Impl.Quad.evalSegment g k shared f l r).err =
        ‖(Impl.Quad.evalSegment g k shared f l r).K - Impl.Quad.Rule.apply g f l r‖ := by
  cases shared with
  | false =>
    simp only [Impl.Quad.evalSegment, Bool.false_eq_true, ite_false, true_and]
    exact LinearAlgebra.rnorm_eq_norm_tensor _
  | true =>
    have hn := hsh rfl
    simp only [Impl.Quad.evalSegment, ite_true, Id.run, pure, bind, true_and]
    let c : ℕ → ℝ^[J] := fun j => if h : j < 2 * n + 1 then
      k.weights.get ⟨j, h⟩ • f ((l + r) / 2 + (r - l) / 2 * k.nodes.get ⟨j, h⟩) else 0
    let d : ℕ → ℝ^[J] := fun j => if h : j < 2 * n + 1 then
      (if h2 : j % 2 = 1 then
        g.weights.get ⟨j / 2, by omega⟩ • f ((l + r) / 2 + (r - l) / 2 * k.nodes.get ⟨j, h⟩)
      else 0) else 0
    rw [forAllIn'_add_sum₂ (2 * n + 1) _ c d _ ?hg]
    case hg =>
      intro j hj acc
      have hj' : j < 2 * n + 1 := (Std.Rco.mem_iff.mp hj).2
      by_cases h2 : j % 2 = 1 <;> simp only [c, d, hj', h2, dite_true, dite_false, add_zero]
    have hK : ((r - l) / 2) • ((0 : ℝ^[J]) + ∑ j ∈ Finset.range (2 * n + 1), c j) =
        Impl.Quad.Rule.apply k f l r := by
      rw [Rule.apply_eq, zero_add, Finset.sum_range]
      simp only [c, Fin.is_lt, dite_true, Tensor.getElem_eq_get]
    have hG : ((r - l) / 2) • ((0 : ℝ^[J]) + ∑ j ∈ Finset.range (2 * n + 1), d j) =
        Impl.Quad.Rule.apply g f l r := by
      rw [Rule.apply_eq, zero_add, sum_range_odd d ?_ n, Finset.sum_range]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi1 : 2 * (i : ℕ) + 1 < 2 * n + 1 := by omega
        have hi2 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
        simp only [d, hi1, hi2, dite_true, Tensor.getElem_eq_get]
        have hi3 : (⟨(2 * (i : ℕ) + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
        rw [hi3, ← hn i i.2]
      · intro j hj
        simp only [d]
        split_ifs with h1 h2 <;> first | rfl | omega
    rw [hK, hG]
    exact ⟨rfl, LinearAlgebra.rnorm_eq_norm_tensor _⟩

/-! ### The loop invariant -/

section Invariant

open Impl.Quad (Segment)
open Theory.Quad (IsPartition)

/-- The intervals `(l, r)` of the heap entries. -/
def heapPairs (heap : Array (Segment ℝ (ℝ^[J]))) : Multiset (ℝ × ℝ) :=
  (heap.toList.map fun s => (s.l, s.r) : List (ℝ × ℝ))

/-- The entry `s` stores the Kronrod value `K` of the rule `k` on `[s.l, s.r]` and the norm of its
difference to the Gauss value of `g`. -/
def SegOK {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1)) (f : ℝ → ℝ^[J])
    (s : Segment ℝ (ℝ^[J])) : Prop :=
  s.K = Impl.Quad.Rule.apply k f s.l s.r ∧
    s.err = ‖s.K - Impl.Quad.Rule.apply g f s.l s.r‖

/-- The invariant of the bisection loop: the heap's intervals partition `[a, b]` and every entry
is `SegOK`. -/
def HeapInv {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1)) (f : ℝ → ℝ^[J]) (a b : ℝ)
    (heap : Array (Segment ℝ (ℝ^[J]))) : Prop :=
  IsPartition (heapPairs heap) a b ∧ ∀ s ∈ heap.toList, SegOK g k f s

/-- The intervals of a partition are nondegenerate. Proof: routine. -/
theorem isPartition_lt_of_mem {S : Multiset (ℝ × ℝ)} {a b l r : ℝ} (h : IsPartition S a b)
    (hm : (l, r) ∈ S) : l < r := by
  obtain ⟨k, t, hmono, -, -, rfl⟩ := h
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hm
  simp only [Prod.mk.injEq] at hi
  rw [← hi.1, ← hi.2]
  exact hmono Fin.castSucc_lt_succ

/-- The sums of `K` and of `err` over a list of `SegOK` entries are the sums of the Kronrod value
and of the Kronrod–Gauss difference over their intervals. Proof: routine (induction). -/
theorem sums_of_segOK {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1)) (f : ℝ → ℝ^[J])
    (L : List (Segment ℝ (ℝ^[J]))) (hok : ∀ s ∈ L, SegOK g k f s) :
    ((L.map fun s => (s.l, s.r)).map fun p : ℝ × ℝ =>
        (Impl.Quad.Rule.apply k f p.1 p.2,
          ‖Impl.Quad.Rule.apply k f p.1 p.2 - Impl.Quad.Rule.apply g f p.1 p.2‖)).sum =
      ((L.map Segment.K).sum, (L.map Segment.err).sum) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    have hs := hok s (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.sum_cons,
      ih fun t ht => hok t (List.mem_cons_of_mem _ ht),
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hs.2, hs.1]
    rfl

/-- The invariant depends only on the multiset of entries. Proof: routine. -/
theorem HeapInv.of_perm {n : ℕ} {g : Rule ℝ n} {k : Rule ℝ (2 * n + 1)} {f : ℝ → ℝ^[J]}
    {a b : ℝ} {heap heap' : Array (Segment ℝ (ℝ^[J]))} (hp : heap'.toList.Perm heap.toList)
    (h : HeapInv g k f a b heap) : HeapInv g k f a b heap' := by
  refine ⟨?_, fun s hs => h.2 s (hp.mem_iff.mp hs)⟩
  have : heapPairs heap' = heapPairs heap := Multiset.coe_eq_coe.mpr (hp.map _)
  rw [this]
  exact h.1

/-- An entry built by `evalSegment` is `SegOK`. Proof: routine (`evalSegment_spec`). -/
theorem segOK_evalSegment {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1)) (shared : Bool)
    (f : ℝ → ℝ^[J]) (l r : ℝ)
    (hsh : shared = true → ∀ j (hj : j < n),
      g.nodes.get ⟨j, hj⟩ = k.nodes.get ⟨2 * j + 1, by omega⟩) :
    SegOK g k f (Impl.Quad.evalSegment g k shared f l r) := by
  obtain ⟨hl, hr, hK, he⟩ := evalSegment_spec g k shared f l r hsh
  exact ⟨by rw [hK, hl, hr], by rw [he, hl, hr]⟩

/-- One bisection keeps the invariant: pop the root segment `[l, r]`, push the evaluated halves
`[l, m]` and `[m, r]`, `m = (l + r)/2`. Proof: routine (`popMax_perm`, `push_perm`,
`IsPartition.split`). -/
theorem HeapInv.bisect {n : ℕ} {g : Rule ℝ n} {k : Rule ℝ (2 * n + 1)} {f : ℝ → ℝ^[J]}
    {a b : ℝ} (shared : Bool)
    (hsh : shared = true → ∀ j (hj : j < n),
      g.nodes.get ⟨j, hj⟩ = k.nodes.get ⟨2 * j + 1, by omega⟩)
    {heap : Array (Segment ℝ (ℝ^[J]))} (h : HeapInv g k f a b heap) (hpos : 0 < heap.size) :
    HeapInv g k f a b
      (Impl.Quad.SegmentHeap.push
        (Impl.Quad.SegmentHeap.push (Impl.Quad.SegmentHeap.popMax heap hpos).2
          (Impl.Quad.evalSegment g k shared f (Impl.Quad.SegmentHeap.popMax heap hpos).1.l
            (((Impl.Quad.SegmentHeap.popMax heap hpos).1.l +
              (Impl.Quad.SegmentHeap.popMax heap hpos).1.r) / 2)))
        (Impl.Quad.evalSegment g k shared f
          (((Impl.Quad.SegmentHeap.popMax heap hpos).1.l +
            (Impl.Quad.SegmentHeap.popMax heap hpos).1.r) / 2)
          (Impl.Quad.SegmentHeap.popMax heap hpos).1.r)) := by
  have hpop := popMax_perm heap hpos
  generalize Impl.Quad.SegmentHeap.popMax heap hpos = p at hpop ⊢
  obtain ⟨s, rest⟩ := p
  dsimp only at hpop ⊢
  set m := (s.l + s.r) / 2 with hm
  set s1 := Impl.Quad.evalSegment g k shared f s.l m
  set s2 := Impl.Quad.evalSegment g k shared f m s.r
  obtain ⟨hl1, hr1, -, -⟩ := evalSegment_spec g k shared f s.l m hsh
  obtain ⟨hl2, hr2, -, -⟩ := evalSegment_spec g k shared f m s.r hsh
  have hperm : (Impl.Quad.SegmentHeap.push (Impl.Quad.SegmentHeap.push rest s1) s2).toList.Perm
      (s2 :: s1 :: rest.toList) :=
    (push_perm _ _).trans ((push_perm _ _).cons _)
  refine ⟨?_, fun t ht => ?_⟩
  · have hS : heapPairs heap = (s.l, s.r) ::ₘ heapPairs rest :=
      (Multiset.coe_eq_coe.mpr (hpop.map _)).symm
    have hmem : (s.l, s.r) ∈ heapPairs heap := by rw [hS]; exact Multiset.mem_cons_self _ _
    have hlt := isPartition_lt_of_mem h.1 hmem
    have hsplit := Theory.Quad.IsPartition.split h.1 hmem (c := m)
      ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    rw [hS, Multiset.erase_cons_head] at hsplit
    have hS2 : heapPairs (Impl.Quad.SegmentHeap.push (Impl.Quad.SegmentHeap.push rest s1) s2) =
        heapPairs rest + {(s.l, m), (m, s.r)} := by
      rw [heapPairs, Multiset.coe_eq_coe.mpr (hperm.map _)]
      simp only [List.map_cons]
      rw [show s1.l = s.l from hl1, show s1.r = m from hr1, show s2.l = m from hl2,
        show s2.r = s.r from hr2, ← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.insert_eq_cons,
        add_comm, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_swap]
      rfl
    rw [hS2]
    exact hsplit
  · rcases List.mem_cons.mp (hperm.subset ht) with rfl | ht'
    · exact segOK_evalSegment g k shared f _ _ hsh
    rcases List.mem_cons.mp ht' with rfl | ht''
    · exact segOK_evalSegment g k shared f _ _ hsh
    exact h.2 t (hpop.subset (List.mem_cons_of_mem _ ht''))

/-- The bisection loop keeps the invariant, and its result is the sums over the final heap and
its size. Proof: routine (induction on `fuel`, `HeapInv.bisect`). -/
theorem integrateLoop_spec {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1)) (shared : Bool)
    (f : ℝ → ℝ^[J]) (a b : ℝ)
    (hsh : shared = true → ∀ j (hj : j < n),
      g.nodes.get ⟨j, hj⟩ = k.nodes.get ⟨2 * j + 1, by omega⟩)
    (atol rtol : ℝ) (maxSub perSeg : ℕ) :
    ∀ (fuel : ℕ) (heap : Array (Segment ℝ (ℝ^[J]))) (evals : ℕ), HeapInv g k f a b heap →
      ∃ heap', HeapInv g k f a b heap' ∧
        (Impl.Quad.integrateLoop g k shared f atol rtol maxSub perSeg fuel heap evals).value =
          (heap'.toList.map Segment.K).sum ∧
        (Impl.Quad.integrateLoop g k shared f atol rtol maxSub perSeg fuel heap
          evals).errorEstimate = (heap'.toList.map Segment.err).sum ∧
        (Impl.Quad.integrateLoop g k shared f atol rtol maxSub perSeg fuel heap
          evals).subintervals = heap'.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro heap evals hinv
    unfold Impl.Quad.integrateLoop
    simp only [sumSegments_eq]
    split_ifs <;> exact ⟨heap, hinv, rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro heap evals hinv
    unfold Impl.Quad.integrateLoop
    simp only [sumSegments_eq]
    split_ifs with h1 h2 h3
    · exact ⟨heap, hinv, rfl, rfl, rfl⟩
    · exact ⟨heap, hinv, rfl, rfl, rfl⟩
    · exact ih _ _ (HeapInv.bisect shared hsh hinv h3)
    · exact ⟨heap, hinv, rfl, rfl, rfl⟩

/-- A `.converged` loop result met the stopping test. Proof: routine (induction on `fuel`). -/
theorem integrateLoop_converged {n : ℕ} (g : Rule ℝ n) (k : Rule ℝ (2 * n + 1))
    (shared : Bool) (f : ℝ → ℝ^[J]) (atol rtol : ℝ) (maxSub perSeg : ℕ) :
    ∀ (fuel : ℕ) (heap : Array (Segment ℝ (ℝ^[J]))) (evals : ℕ),
      (Impl.Quad.integrateLoop g k shared f atol rtol maxSub perSeg fuel heap evals).status =
        .converged →
      (Impl.Quad.integrateLoop g k shared f atol rtol maxSub perSeg fuel heap
          evals).errorEstimate ≤
        atol + rtol * ‖(Impl.Quad.integrateLoop g k shared f atol rtol maxSub perSeg fuel heap
          evals).value‖ := by
  intro fuel
  induction fuel with
  | zero =>
    intro heap evals hst
    unfold Impl.Quad.integrateLoop at hst ⊢
    dsimp only at hst ⊢
    by_cases h1 : Impl.LinearAlgebra.rle (Impl.Quad.sumSegments heap).2
        (atol + rtol * RNorm.rnorm (Impl.Quad.sumSegments heap).1) = true
    · simp only [h1, ite_true]
      simpa [LinearAlgebra.rle_real, LinearAlgebra.rnorm_eq_norm_tensor] using h1
    · simp only [h1, Bool.false_eq_true, ite_false] at hst
      split_ifs at hst
  | succ fuel ih =>
    intro heap evals hst
    unfold Impl.Quad.integrateLoop at hst ⊢
    dsimp only at hst ⊢
    by_cases h1 : Impl.LinearAlgebra.rle (Impl.Quad.sumSegments heap).2
        (atol + rtol * RNorm.rnorm (Impl.Quad.sumSegments heap).1) = true
    · simp only [h1, ite_true]
      simpa [LinearAlgebra.rle_real, LinearAlgebra.rnorm_eq_norm_tensor] using h1
    · simp only [h1, Bool.false_eq_true, ite_false] at hst ⊢
      split_ifs at hst ⊢ with h2 h3
      exact ih _ _ hst

/-- The `req` check of `integrateOriented` gives that the Gauss nodes of `gaussKronrod n` are its
odd-indexed Kronrod nodes. Proof: routine (`nat_all_imp`, `req_real`). -/
theorem gaussKronrod_shared (n : ℕ) :
    (Nat.all n fun j hj =>
        Impl.LinearAlgebra.req ((Impl.Quad.Rule.gaussKronrod (R := ℝ) n).1.nodes.get ⟨j, hj⟩)
          ((Impl.Quad.Rule.gaussKronrod (R := ℝ) n).2.nodes.get ⟨2 * j + 1, by omega⟩)) = true →
      ∀ j (hj : j < n), (Impl.Quad.Rule.gaussKronrod (R := ℝ) n).1.nodes.get ⟨j, hj⟩ =
        (Impl.Quad.Rule.gaussKronrod (R := ℝ) n).2.nodes.get ⟨2 * j + 1, by omega⟩ := by
  intro h j hj
  simpa [LinearAlgebra.req_real] using nat_all_imp n _ h j hj

/-- `integrateOriented` on `a < b`: its result is the sums over a heap satisfying the invariant,
and its size. Proof: routine (`integrateLoop_spec` from the one-segment heap). -/
theorem integrateOriented_spec (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ) (hab : a < b) :
    ∃ heap, HeapInv (Impl.Quad.Rule.gaussKronrod cfg.order).1
        (Impl.Quad.Rule.gaussKronrod cfg.order).2 f a b heap ∧
      (Impl.Quad.integrateOriented f a b cfg).value = (heap.toList.map Segment.K).sum ∧
      (Impl.Quad.integrateOriented f a b cfg).errorEstimate =
        (heap.toList.map Segment.err).sum ∧
      (Impl.Quad.integrateOriented f a b cfg).subintervals = heap.size := by
  unfold Impl.Quad.integrateOriented
  dsimp only
  have hsh := gaussKronrod_shared cfg.order
  refine integrateLoop_spec _ _ _ f a b hsh _ _ _ _ _ _ _ ⟨?_, ?_⟩
  · obtain ⟨hl, hr, -, -⟩ := evalSegment_spec (J := J) _ _ _ f a b hsh
    have hp : ∀ s : Segment ℝ (ℝ^[J]), s.l = a → s.r = b → heapPairs #[s] = {(a, b)} := by
      intro s h1 h2
      simp [heapPairs, h1, h2]
    rw [hp _ hl hr]
    exact Theory.Quad.isPartition_singleton hab
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact segOK_evalSegment _ _ _ f a b hsh

/-- A `.converged` result of `integrateOriented` met the stopping test. Proof: routine
(`integrateLoop_converged`). -/
theorem integrateOriented_converged (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (Impl.Quad.integrateOriented f a b cfg).status = .converged) :
    (Impl.Quad.integrateOriented f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * ‖(Impl.Quad.integrateOriented f a b cfg).value‖ := by
  unfold Impl.Quad.integrateOriented at h ⊢
  exact integrateLoop_converged _ _ _ f _ _ _ _ _ _ _ h

end Invariant

/-- A converged `integrate` has met its tolerance. Proof: routine (the stopping test; at `a = b`
the same test on `0`, and `b < a` negates the value of `[b, a]`). -/
theorem integrate_converged (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ)
    (h : (Impl.Quad.integrate f a b cfg).status = .converged) :
    (Impl.Quad.integrate f a b cfg).errorEstimate ≤
      cfg.atol + cfg.rtol * ‖(Impl.Quad.integrate f a b cfg).value‖ := by
  unfold Impl.Quad.integrate at h ⊢
  by_cases heq : a = b
  · simp only [LinearAlgebra.req_real, heq, decide_true, ite_true] at h ⊢
    split_ifs at h with h1
    · simpa [LinearAlgebra.rle_real, LinearAlgebra.rnorm_eq_norm_tensor] using h1
  · by_cases hba : b < a
    · simp only [LinearAlgebra.req_real, heq, decide_false, LinearAlgebra.rlt_real, hba,
        decide_true, Bool.false_eq_true, ite_false, ite_true, norm_neg] at h ⊢
      exact integrateOriented_converged f b a cfg h
    · simp only [LinearAlgebra.req_real, heq, decide_false, LinearAlgebra.rlt_real, hba,
        Bool.false_eq_true, ite_false] at h ⊢
      exact integrateOriented_converged f a b cfg h

/-- What `integrate` computes: the Kronrod rule summed over a partition of `[a, b]` into
`subintervals` pieces, and the error estimate is the sum of `‖Kronrod - Gauss‖` over them.
Proof: routine (the final heap partitions `[a, b]`: `integrateOriented_spec`,
`IsPartition.exists_sum`; `a = b` gives no pieces). -/
theorem integrate_value_eq (f : ℝ → ℝ^[J]) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b) :
    ∃ t : Fin ((Impl.Quad.integrate f a b cfg).subintervals + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (Impl.Quad.integrate f a b cfg).value =
        ∑ k : Fin (Impl.Quad.integrate f a b cfg).subintervals,
          Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).2 f (t k.castSucc) (t k.succ) ∧
      (Impl.Quad.integrate f a b cfg).errorEstimate =
        ∑ k : Fin (Impl.Quad.integrate f a b cfg).subintervals,
          ‖Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).2 f (t k.castSucc) (t k.succ) -
            Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).1 f (t k.castSucc) (t k.succ)‖ := by
  by_cases heq : a = b
  · subst heq
    have h0 : (Impl.Quad.integrate f a a cfg).subintervals = 0 ∧
        (Impl.Quad.integrate f a a cfg).value = 0 ∧
        (Impl.Quad.integrate f a a cfg).errorEstimate = 0 := by
      simp [Impl.Quad.integrate, LinearAlgebra.req_real]
    rw [h0.1, h0.2.1, h0.2.2]
    refine ⟨fun _ => a, fun i j hij => absurd hij ?_, rfl, rfl, by simp, by simp⟩
    have := i.2
    have := j.2
    rw [Fin.lt_def]
    omega
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hI : Impl.Quad.integrate f a b cfg = Impl.Quad.integrateOriented f a b cfg := by
      simp [Impl.Quad.integrate, LinearAlgebra.req_real, LinearAlgebra.rlt_real, heq,
        not_lt.mpr hab]
    rw [hI]
    obtain ⟨heap, hinv, hv, he, hs⟩ := integrateOriented_spec f a b cfg hlt
    rw [hs, hv, he]
    have hcard : Multiset.card (heapPairs heap) = heap.size := by simp [heapPairs]
    have hex := Theory.Quad.IsPartition.exists_sum hinv.1 fun p : ℝ × ℝ =>
      (Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).2 f p.1 p.2,
        ‖Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).2 f p.1 p.2 -
          Impl.Quad.Rule.apply (Impl.Quad.Rule.gaussKronrod cfg.order).1 f p.1 p.2‖)
    rw [hcard] at hex
    obtain ⟨t, ht, h0, hlast, hsum⟩ := hex
    rw [heapPairs, Multiset.map_coe, Multiset.sum_coe, sums_of_segOK _ _ f _ hinv.2] at hsum
    refine ⟨t, ht, h0, hlast, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hsum
      rw [Prod.fst_sum] at h1
      exact h1
    · have h2 := congrArg Prod.snd hsum
      rw [Prod.snd_sum] at h2
      exact h2

/-- The whole-line integral is computed through `x = t / (1 - t²)`. Proof: routine. -/
theorem integrateOn_univ (f : ℝ → ℝ^[J]) (cfg : Config ℝ) :
    Impl.Quad.integrateOn f .univ cfg =
      Impl.Quad.integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)))
        (-1) 1 cfg := by
  unfold Impl.Quad.integrateOn
  simp only [sq]

end SciLeanReborn.Spec.Quad

