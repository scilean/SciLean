module

public import SciLean.Basic
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Internal.Impl.Rule
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Spec.RoundingNatCast

/-!
# Spec: rounding of composite rules

The loop structure of `Impl.Quad.Rule.apply` and `Impl.Quad.Rule.composite` at a generic scalar:
the left folds they compute, the grid and the evaluation points, and the real image of a rule.
No arithmetic law of the scalar is used, so everything holds at `Float`.
-/

@[expose] public section

namespace SciLean.Spec.Quad

open NumLean SciLean.Quad

/-- The loop of `forAllInRcoNatLoop (0...m)` from `i`, with a body that adds `c j` to the
accumulator, is the left fold of `c` over `[i, m)`.
Proof: routine (induction on `m - i`). -/
theorem rcoNatLoop_add_foldl {β : Type} [Add β] (m : ℕ) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    ∀ (k i : ℕ) (hlo : 0 ≤ i), m - i = k → ∀ acc,
      Meta.ForAll.forAllInRcoNatLoop (0...m : Std.Rco ℕ) i hlo acc g =
        (List.range' i (m - i)).foldl (fun acc j => acc + c j) acc := by
  intro k
  induction k with
  | zero =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rename_i h
      change i < m at h
      omega
    · rw [hk]; rfl
  | succ k ih =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rename_i h
      change i < m at h
      rw [ih (i + 1) _ (by omega), hg, show m - i = (m - (i + 1)) + 1 by omega,
        List.range'_succ]
      rfl
    · rename_i h
      change ¬ i < m at h
      omega

/-- A `for_all_fast` loop over `0...m` whose body adds `c j` to the accumulator is the left fold
of `c` over `List.range m`; it uses no arithmetic law.
Proof: routine (`rcoNatLoop_add_foldl`). -/
theorem forAllIn'_add_foldl {β : Type} [Add β] (m : ℕ) (init : β) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    Meta.ForAll.ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) init g =
      (List.range m).foldl (fun acc j => acc + c j) init := by
  have := rcoNatLoop_add_foldl m c g hg m 0 (Nat.zero_le _) (by omega) init
  rw [List.range_eq_range']
  exact this

/-- A left fold over `l` whose step agrees with `F` below `n` is the left fold of `F` over
`l.pmap Fin.mk`, whenever all entries of `l` are below `n`; it uses no arithmetic law.
Proof: routine (induction on `l`). -/
theorem foldl_eq_foldl_pmap {β : Type} {n : ℕ} (G : β → ℕ → β) (F : β → Fin n → β)
    (hG : ∀ acc j (hj : j < n), G acc j = F acc ⟨j, hj⟩) (l : List ℕ)
    (h : ∀ j ∈ l, j < n) (init : β) :
    l.foldl G init = (l.pmap Fin.mk h).foldl F init := by
  induction l generalizing init with
  | nil => rfl
  | cons j l ih =>
    have hj : j < n := h j List.mem_cons_self
    simp only [List.foldl_cons, List.pmap_cons, hG _ j hj]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

section Generic

variable {R Rs : Type} [RealModelOps R Rs] {n : ℕ}

/-- The width of a panel of the grid of `m` panels on `[a, b]`.
Proof: by definition. -/
def panelStep (m : ℕ) (a b : R) : R := (b - a) / (m : R)

/-- The left end of panel `k` of the grid of `m` panels on `[a, b]`, as computed.
Proof: by definition. -/
def panelLeft (m : ℕ) (a b : R) (k : ℕ) : R := a + (k : R) * panelStep m a b

/-- The right end of panel `k` of the grid of `m` panels on `[a, b]`, as computed.
Proof: by definition. -/
def panelRight (m : ℕ) (a b : R) (k : ℕ) : R := a + ((k : R) + 1) * panelStep m a b

/-- The midpoint of `[a', b']`, as computed.
Proof: by definition. -/
def panelMid (a' b' : R) : R := (a' + b') / 2

/-- The half-width of `[a', b']`, as computed.
Proof: by definition. -/
def panelHalf (a' b' : R) : R := (b' - a') / 2

/-- The evaluation point of node `i` of the rule on `[a', b']`, as computed.
Proof: by definition. -/
def Rule.evalPoint (r : Rule R n) (a' b' : R) (i : Fin n) : R :=
  panelMid a' b' + panelHalf a' b' * r.nodes[i]

section Apply

variable {Y : Type} [AddGroupOps Y] [SMul R Y]

/-- `Rule.apply` is `half` times the left fold of `wᵢ • f xᵢ` over `List.finRange n`, with the
computed evaluation points; it uses no arithmetic law.
Proof: routine (`forAllIn'_add_foldl`). -/
theorem Rule.apply_eq_foldl (r : Rule R n) (f : R → Y) (a' b' : R) :
    Impl.Quad.Rule.apply r f a' b' =
      panelHalf a' b' • (List.finRange n).foldl
        (fun acc i => acc + r.weights[i] • f (Rule.evalPoint r a' b' i)) 0 := by
  unfold Impl.Quad.Rule.apply
  simp only [Id.run, pure, bind]
  congr 1
  refine (forAllIn'_add_foldl n _ (fun j => if h : j < n then
      r.weights.get ⟨j, h⟩ • f (panelMid a' b' + panelHalf a' b' * r.nodes.get ⟨j, h⟩) else 0)
      _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
    rfl
  · have h : ∀ j ∈ List.range n, j < n := fun j hj => List.mem_range.mp hj
    rw [List.finRange_eq_pmap_range]
    refine foldl_eq_foldl_pmap _ _ ?_ _ h _
    intro acc j hj
    simp only [hj, dite_true, Tensor.getElem_eq_get]
    rfl

/-- `Rule.composite` is the left fold of `Rule.apply` over the computed panels of
`List.range m`; it uses no arithmetic law.
Proof: routine (`forAllIn'_add_foldl`). -/
theorem Rule.composite_eq_foldl (r : Rule R n) (m : ℕ) (f : R → Y) (a b : R) :
    Impl.Quad.Rule.composite r m f a b =
      (List.range m).foldl
        (fun acc k => acc + Impl.Quad.Rule.apply r f (panelLeft m a b k) (panelRight m a b k))
        0 := by
  unfold Impl.Quad.Rule.composite
  simp only [Id.run, pure, bind]
  exact forAllIn'_add_foldl m _ (fun k => Impl.Quad.Rule.apply r f (panelLeft m a b k)
    (panelRight m a b k)) _ (fun _ _ _ => rfl)

end Apply

section ToReal

variable [ToReal R]

/-- The real image of a rule: the real nodes and weights, `toReal` of each.
Proof: by definition. -/
noncomputable def Rule.toReal (r : Rule R n) : Rule ℝ n where
  nodes := Tensor.ofFn fun i => ToReal.toReal r.nodes[i]
  weights := Tensor.ofFn fun i => ToReal.toReal r.weights[i]

/-- The real nodes of `Rule.toReal`. Proof: routine (`Tensor.getElem_ofFn`). -/
@[simp] theorem Rule.toReal_nodes_getElem (r : Rule R n) (i : Fin n) :
    (Rule.toReal r).nodes[i] = ToReal.toReal r.nodes[i] := by
  simp [Rule.toReal, Tensor.getElem_ofFn]

/-- The real weights of `Rule.toReal`. Proof: routine (`Tensor.getElem_ofFn`). -/
@[simp] theorem Rule.toReal_weights_getElem (r : Rule R n) (i : Fin n) :
    (Rule.toReal r).weights[i] = ToReal.toReal r.weights[i] := by
  simp [Rule.toReal, Tensor.getElem_ofFn]

end ToReal

end Generic

end SciLean.Spec.Quad
