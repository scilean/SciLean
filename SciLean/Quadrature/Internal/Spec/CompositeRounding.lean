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

/-- `u (4 + u) / (1 - 2u) ≤ γ₄` for `20 u < 1`.
Proof: routine (clear denominators). -/
theorem four_add_le_gamma_four {u : ℝ} (hu : 0 ≤ u) (h : Rounding.GammaValid u 20) :
    u * (4 + u) / (1 - 2 * u) ≤ Rounding.gamma u 4 := by
  unfold Rounding.GammaValid at h
  unfold Rounding.gamma
  push_cast at h ⊢
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu]

/-- The real core of `panelStep_error_le`: a computed quotient `s ≈ d / M` of an approximate difference
`d ≈ m q` by an approximate cast `M ≈ m` is within `γ₄ q + η` of `q`, for `η ≤ u` and `20 u < 1`.
Proof: routine (`M ≥ m (1 - 2u)`, then the two relative errors). -/
theorem panelStep_real_error_le {u η q M d s : ℝ} {m : ℕ} (hu : 0 ≤ u) (hηu : η ≤ u)
    (h20 : Rounding.GammaValid u 20) (hm : 1 ≤ m) (hq : 0 ≤ q)
    (hd : |d - m * q| ≤ u * (m * q)) (hM : |M - m| ≤ u * m + η)
    (hs : |s - d / M| ≤ u * |d / M| + η) :
    |s - q| ≤ Rounding.gamma u 4 * q + η := by
  have h20' : 20 * u < 1 := by simpa [Rounding.GammaValid] using h20
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hum : u ≤ u * m := by nlinarith
  have hM1 : (m : ℝ) * (1 - 2 * u) ≤ M := by
    have := (abs_le.mp hM).1
    nlinarith
  have hmpos : 0 < (m : ℝ) * (1 - 2 * u) := by
    apply mul_pos <;> linarith
  have hMpos : 0 < M := lt_of_lt_of_le hmpos hM1
  have hM2 : |M - m| ≤ 2 * (u * m) := by linarith
  -- |d / M - q|
  have hdq : |d - q * M| ≤ 3 * (u * (m * q)) := by
    have : d - q * M = (d - m * q) - q * (M - m) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hq]
    nlinarith [mul_le_mul_of_nonneg_left hM2 hq]
  have hw : |d / M - q| ≤ 3 * u * q / (1 - 2 * u) := by
    have : d / M - q = (d - q * M) / M := by field_simp
    rw [this, abs_div, abs_of_pos hMpos, div_le_div_iff₀ hMpos (by linarith)]
    have h1 := mul_le_mul hdq hM1 hmpos.le (by positivity)
    nlinarith
  have hw2 : |d / M| ≤ (1 + u) * q / (1 - 2 * u) := by
    rw [abs_div, abs_of_pos hMpos, div_le_div_iff₀ hMpos (by linarith)]
    have hd' : |d| ≤ (1 + u) * (m * q) := by
      have := abs_sub_abs_le_abs_sub d (m * q)
      rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * q)] at this
      linarith
    have h1 := mul_le_mul hd' hM1 hmpos.le (by positivity)
    nlinarith
  have hg := four_add_le_gamma_four hu h20
  have key : |s - q| ≤ u * ((1 + u) * q / (1 - 2 * u)) + η + 3 * u * q / (1 - 2 * u) := by
    have h1 : |s - q| ≤ |s - d / M| + |d / M - q| := abs_sub_le _ _ _
    nlinarith [mul_le_mul_of_nonneg_left hw2 hu]
  have e : u * ((1 + u) * q / (1 - 2 * u)) + 3 * u * q / (1 - 2 * u)
      = u * (4 + u) / (1 - 2 * u) * q := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right hg hq]

/-- `γ₄ ≤ 5 u` for `20 u < 1`.
Proof: routine (clear denominators). -/
theorem gamma_four_le_five_mul {u : ℝ} (hu : 0 ≤ u) (h : Rounding.GammaValid u 20) :
    Rounding.gamma u 4 ≤ 5 * u := by
  unfold Rounding.GammaValid at h
  unfold Rounding.gamma
  push_cast at h ⊢
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hu hu]

/-- The numeric estimate of `endpoint_real_error_le`.
Proof: routine (`η ≤ u ≤ 1/20`, `j ≤ m`, `1 ≤ m`, linear in the monomials). -/
theorem endpoint_numeric_le {u η q j m : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u)
    (hu20 : u ≤ 1 / 20)
    (hq : 0 ≤ q) (hj : 0 ≤ j) (hjm : j ≤ m) (hm : 1 ≤ m) :
    ((83 / 20) * u * j + (21 / 10) * η) * ((5 / 4) * q + η) + η + j * (5 * u * q + η)
      ≤ 13 * (u * (m * q)) + (47 / 20) * (m * η) := by
  have hηq : η * q ≤ u * (m * q) := by nlinarith [mul_nonneg hq hη, mul_nonneg hq hu]
  have hjq : j * q ≤ m * q := mul_le_mul_of_nonneg_right hjm hq
  have hjη : j * η ≤ m * η := mul_le_mul_of_nonneg_right hjm hη
  have hηm : η ≤ m * η := by nlinarith
  have ha : u * (j * q) ≤ u * (m * q) := mul_le_mul_of_nonneg_left hjq hu
  have he : u * (j * η) ≤ (1 / 20) * (m * η) := by
    have := mul_le_mul hu20 hjη (by positivity) (by norm_num)
    linarith
  have hη2' : η * η ≤ (1 / 20) * (m * η) := by
    have h1 := mul_le_mul hηu (le_refl η) hη hu
    have h2 : u * η ≤ (1 / 20) * η := mul_le_mul_of_nonneg_right hu20 hη
    have h3 : (1 / 20) * η ≤ (1 / 20) * (m * η) := by linarith
    linarith
  have e2 : ((83 / 20) * u * j + (21 / 10) * η) * ((5 / 4) * q + η) + η
        + j * (5 * u * q + η) = (83 / 16 + 5) * (u * (j * q)) + (83 / 20) * (u * (j * η))
          + (21 / 8) * (η * q) + (21 / 10) * (η * η) + η + j * η := by ring
  have hm0 : 0 ≤ (m : ℝ) := by linarith
  have p1 : 0 ≤ u * (m * q) := by positivity
  have p2 : 0 ≤ m * η := by positivity
  rw [e2]
  linarith

/-- The real core of `panelLeft_error_le` and `panelRight_error_le`: for a step `T ≈ q` (within
`γ₄ q + η`), a computed multiplier `K ≈ j` (within `3 u j + 2 η`, `0 ≤ j ≤ m`) and a rounded product
`p ≈ K T`, `(1 + u) |p - j q| ≤ 16 u (m q) + 3 m η`, for `η ≤ u` and `20 u < 1`.
Proof: routine (`|K T - j q| ≤ ε |T| + j |T - q|`, then `endpoint_numeric_le`). -/
theorem endpoint_real_error_le {u η q T K p j : ℝ} {m : ℕ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u)
    (h20 : Rounding.GammaValid u 20) (hm : 1 ≤ m) (hq : 0 ≤ q) (hj : 0 ≤ j) (hjm : j ≤ m)
    (hT : |T - q| ≤ Rounding.gamma u 4 * q + η) (hK : |K - j| ≤ 3 * u * j + 2 * η)
    (hp : |p - K * T| ≤ u * |K * T| + η) :
    (1 + u) * |p - j * q| ≤ 16 * u * (m * q) + 3 * (m * η) := by
  have h20' : 20 * u < 1 := by simpa [Rounding.GammaValid] using h20
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg := gamma_four_le_five_mul hu h20
  set S := Rounding.gamma u 4 * q + η with hS
  have hS' : S ≤ 5 * u * q + η := by
    have := mul_le_mul_of_nonneg_right hg hq
    linarith
  have hS0 : 0 ≤ S := by
    have := le_trans (abs_nonneg _) hT
    exact this
  set ε := 3 * u * j + 2 * η with hε
  have hε0 : 0 ≤ ε := by positivity
  set Q := q + S with hQ
  have hQ' : Q ≤ (5 / 4) * q + η := by nlinarith
  have hQ0 : 0 ≤ Q := by positivity
  have hT' : |T| ≤ Q := by
    have := abs_sub_abs_le_abs_sub T q
    rw [abs_of_nonneg hq] at this
    linarith
  have hK' : |K| ≤ j + ε := by
    have := abs_sub_abs_le_abs_sub K j
    rw [abs_of_nonneg hj] at this
    linarith
  have hKT : |K * T| ≤ (j + ε) * Q := by
    rw [abs_mul]; exact mul_le_mul hK' hT' (abs_nonneg _) (by positivity)
  have hKTq : |K * T - j * q| ≤ ε * Q + j * S := by
    have : K * T - j * q = (K - j) * T + j * (T - q) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hj]
    exact add_le_add (mul_le_mul hK hT' (abs_nonneg _) hε0)
      (mul_le_mul_of_nonneg_left hT hj)
  have hE : |p - j * q| ≤ u * ((j + ε) * Q) + η + (ε * Q + j * S) := by
    have h1 : |p - j * q| ≤ |p - K * T| + |K * T - j * q| := abs_sub_le _ _ _
    nlinarith [mul_le_mul_of_nonneg_left hKT hu]
  have hc : u * (j + ε) + ε ≤ (83 / 20) * u * j + (21 / 10) * η := by
    rw [hε]
    nlinarith [mul_nonneg hu (mul_nonneg hu hj), mul_nonneg hu hη]
  have hc0 : 0 ≤ (83 / 20) * u * j + (21 / 10) * η := by positivity
  have hE1 : |p - j * q| ≤ ((83 / 20) * u * j + (21 / 10) * η) * ((5 / 4) * q + η) + η
      + j * (5 * u * q + η) := by
    have e1 : u * ((j + ε) * Q) + η + (ε * Q + j * S) = (u * (j + ε) + ε) * Q + η + j * S := by
      ring
    rw [e1] at hE
    refine hE.trans ?_
    have h1 : (u * (j + ε) + ε) * Q ≤ ((83 / 20) * u * j + (21 / 10) * η) * ((5 / 4) * q + η) :=
      mul_le_mul hc hQ' hQ0 hc0
    have h2 : j * S ≤ j * (5 * u * q + η) := mul_le_mul_of_nonneg_left hS' hj
    linarith
  have hu20 : u ≤ 1 / 20 := by linarith
  have hE3 := endpoint_numeric_le hu hη hηu hu20 hq hj hjm hm'
  have hE0 : 0 ≤ |p - j * q| := abs_nonneg _
  have h1 : (1 + u) * |p - j * q| ≤ (21 / 20) * |p - j * q| :=
    mul_le_mul_of_nonneg_right (by linarith) hE0
  have h2 : 0 ≤ u * (m * q) := by positivity
  have h3 : 0 ≤ m * η := by positivity
  linarith

/-- `n u ≤ γₙ`.
Proof: routine (`1 - n u ≤ 1`). -/
theorem mul_le_gamma {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (h : Rounding.GammaValid u n) :
    n * u ≤ Rounding.gamma u n := by
  unfold Rounding.GammaValid at h
  unfold Rounding.gamma
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hu (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_nonneg (mul_nonneg hu hu)
    (mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg n : (0 : ℝ) ≤ n))]

/-- The error constant of `panelStep`: `γ₄ (H / m) + η`, for the width `H` of `[a, b]`.
Proof: by definition. -/
noncomputable def stepErr (u η : ℝ) (m : ℕ) (H : ℝ) : ℝ := Rounding.gamma u 4 * (H / m) + η

/-- The error constant of `panelLeft` and `panelRight`: `γ₂₀ (A + H) + 3 m η`, for `A = |â| + |b̂|`
and the width `H` of `[a, b]`.
Proof: by definition. -/
noncomputable def endpointErr (u η : ℝ) (m : ℕ) (A H : ℝ) : ℝ :=
  Rounding.gamma u 20 * (A + H) + 3 * (m * η)

/-- `stepErr` is nonnegative. Proof: routine. -/
theorem stepErr_nonneg {u η : ℝ} (m : ℕ) {H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u 4) (hH : 0 ≤ H) : 0 ≤ stepErr u η m H := by
  unfold stepErr
  have := Rounding.gamma_nonneg hu hγ
  positivity

/-- `stepErr` vanishes at `u = η = 0`. Proof: routine. -/
theorem stepErr_zero (m : ℕ) (H : ℝ) : stepErr 0 0 m H = 0 := by
  simp [stepErr]

/-- `endpointErr` is nonnegative. Proof: routine. -/
theorem endpointErr_nonneg {u η : ℝ} (m : ℕ) {A H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u 20) (hA : 0 ≤ A) (hH : 0 ≤ H) : 0 ≤ endpointErr u η m A H := by
  unfold endpointErr
  have := Rounding.gamma_nonneg hu hγ
  positivity

/-- `endpointErr` vanishes at `u = η = 0`. Proof: routine. -/
theorem endpointErr_zero (m : ℕ) (A H : ℝ) : endpointErr 0 0 m A H = 0 := by
  simp [endpointErr]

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

section Rounding

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingNatCast R]

/-- **Rounding error of the step `h`.** For `0 < m`, `â ≤ b̂`, `20 u < 1`, `η ≤ u` and finite
`b - a`, `(m : R)` and `(b - a) / m`, the computed step is within `stepErr u η m (b̂ - â) =
γ₄ ((b̂ - â) / m) + η` of `(b̂ - â) / m`. The subtraction, the inexact cast `(m : R)` and the division
are three roundings.
Proof: routine (`panelStep_real_error_le`). -/
theorem panelStep_error_le (m : ℕ) (a b : R) (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hd : ROps.IsFinite (b - a)) (hM : ROps.IsFinite (m : R))
    (hs : ROps.IsFinite (panelStep m a b)) :
    |toReal (panelStep m a b) - (toReal b - toReal a) / m| ≤
      stepErr (unitRoundoff R) (underflowBound R) m (toReal b - toReal a) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hH : 0 ≤ toReal b - toReal a := by linarith
  have hd' : |toReal (b - a) - (toReal b - toReal a)| ≤ unitRoundoff R * (toReal b - toReal a) := by
    have := LawfulRoundingROps.sub_error_le hd
    rwa [abs_of_nonneg hH] at this
  have hM' := LawfulRoundingNatCast.natCast_error_le (R := R) hM
  have hs' := LawfulRoundingROps.div_error_le hd hM hs
  have := panelStep_real_error_le (u := unitRoundoff R) (η := underflowBound R)
    (q := (toReal b - toReal a) / m) (m := m) hu hηu hγ hm (by positivity)
    (by rwa [mul_div_cancel₀ _ hm']) hM' hs'
  exact this

omit [LawfulRoundingNatCast R] in
/-- The error of `a + K * s` against `â + j (H / m)` for a computed multiplier `K ≈ j` (within
`3 u j + 2 η`, `0 ≤ j ≤ m`) and a computed step `s`: at most `endpointErr u η m A H`, `A = |â| + |b̂|`.
Proof: routine (`endpoint_real_error_le`, `Rounding.add_error_le_of_approx_right`). -/
theorem endpoint_error_le (m : ℕ) (a b K s : R) (j : ℝ) (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hj0 : 0 ≤ j) (hjm : j ≤ m)
    (hK : |toReal K - j| ≤ 3 * unitRoundoff R * j + 2 * underflowBound R)
    (hs : |toReal s - (toReal b - toReal a) / m| ≤
      stepErr (unitRoundoff R) (underflowBound R) m (toReal b - toReal a))
    (hfin : ROps.IsFinite (a + K * s)) :
    |toReal (a + K * s) - (toReal a + j * ((toReal b - toReal a) / m))| ≤
      endpointErr (unitRoundoff R) (underflowBound R) m (|toReal a| + |toReal b|)
        (toReal b - toReal a) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have h20 : 20 * unitRoundoff R < 1 := by simpa [Rounding.GammaValid] using hγ
  have hm1 : 1 ≤ m := hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hH : 0 ≤ toReal b - toReal a := by linarith
  have hq : 0 ≤ (toReal b - toReal a) / m := by positivity
  have hmq : (m : ℝ) * ((toReal b - toReal a) / m) = toReal b - toReal a := by field_simp
  obtain ⟨_, hp⟩ := LawfulRoundingROps.isFinite_add hfin
  have hp' := LawfulRoundingROps.mul_error_le hp
  have hcore := endpoint_real_error_le (u := unitRoundoff R) (η := underflowBound R)
    (q := (toReal b - toReal a) / m) (m := m) hu hη hηu hγ hm1 hq hj0 hjm hs hK hp'
  rw [hmq] at hcore
  have hadd := Rounding.add_error_le_of_approx_right
    (LawfulRoundingROps.isRoundingModel (R := R)) (a := K * s) (b := a)
    (x := j * ((toReal b - toReal a) / m)) (E := |toReal (K * s) - j * ((toReal b - toReal a) / m)|)
    le_rfl hfin
  have hjq : j * ((toReal b - toReal a) / m) ≤ toReal b - toReal a := by
    calc _ ≤ (m : ℝ) * ((toReal b - toReal a) / m) := mul_le_mul_of_nonneg_right hjm hq
      _ = _ := hmq
  have hjq0 : 0 ≤ j * ((toReal b - toReal a) / m) := by positivity
  have hx : |toReal a + j * ((toReal b - toReal a) / m)| ≤ |toReal a| + |toReal b| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (toReal a), le_abs_self (toReal b), neg_abs_le (toReal b),
      le_abs_self (toReal a), abs_nonneg (toReal a), abs_nonneg (toReal b)]
  have hA : 0 ≤ |toReal a| + |toReal b| := by positivity
  have h16 : 16 * unitRoundoff R ≤ Rounding.gamma (unitRoundoff R) 20 := by
    have := mul_le_gamma hu hγ
    push_cast at this
    linarith
  have h1 : unitRoundoff R ≤ Rounding.gamma (unitRoundoff R) 20 := by linarith
  unfold endpointErr
  have e1 := mul_le_mul_of_nonneg_left hx hu
  have e2 := mul_le_mul_of_nonneg_right h16 hH
  have e3 := mul_le_mul_of_nonneg_right h1 hA
  nlinarith

/-- **Rounding error of the left endpoint of panel `k`** (`k < m`): `panelLeft m a b k` is within
`endpointErr u η m (|â| + |b̂|) (b̂ - â) = γ₂₀ (|â| + |b̂| + (b̂ - â)) + 3 m η` of
`â + k ((b̂ - â) / m)`. Same hypotheses as `panelStep_error_le`, with the finite endpoint.
Proof: routine (`endpoint_error_le`, `panelStep_error_le`, `LawfulRoundingNatCast`). -/
theorem panelLeft_error_le (m : ℕ) (a b : R) (k : ℕ) (hk : k < m)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hd : ROps.IsFinite (b - a)) (hM : ROps.IsFinite (m : R))
    (hfin : ROps.IsFinite (panelLeft m a b k)) :
    |toReal (panelLeft m a b k) - (toReal a + k * ((toReal b - toReal a) / m))| ≤
      endpointErr (unitRoundoff R) (underflowBound R) m (|toReal a| + |toReal b|)
        (toReal b - toReal a) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  obtain ⟨_, hp⟩ := LawfulRoundingROps.isFinite_add hfin
  obtain ⟨hK, hs⟩ := LawfulRoundingROps.isFinite_mul hp
  have hK' := LawfulRoundingNatCast.natCast_error_le (R := R) (n := k) hK
  refine endpoint_error_le m a b (k : R) _ (k : ℝ) hγ hηu hm hab (Nat.cast_nonneg k)
    (by exact_mod_cast hk.le) ?_ (panelStep_error_le m a b hγ hηu hm hab hd hM hs) hfin
  have : (k : ℝ) * unitRoundoff R ≤ 3 * unitRoundoff R * k := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

/-- **Rounding error of the right endpoint of panel `k`** (`k < m`): `panelRight m a b k` is within
`endpointErr u η m (|â| + |b̂|) (b̂ - â)` of `â + (k + 1) ((b̂ - â) / m)`. The sum `(k : R) + 1` is a
rounded addition, with `toReal 1 = 1`.
Proof: routine (`endpoint_error_le`, `panelStep_error_le`, `LawfulRoundingNatCast`,
`Rounding.add_error_le_of_approx`). -/
theorem panelRight_error_le (m : ℕ) (a b : R) (k : ℕ) (hk : k < m)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hd : ROps.IsFinite (b - a)) (hM : ROps.IsFinite (m : R))
    (hfin : ROps.IsFinite (panelRight m a b k)) :
    |toReal (panelRight m a b k) - (toReal a + ((k : ℝ) + 1) * ((toReal b - toReal a) / m))| ≤
      endpointErr (unitRoundoff R) (underflowBound R) m (|toReal a| + |toReal b|)
        (toReal b - toReal a) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have h20 : 20 * unitRoundoff R < 1 := by simpa [Rounding.GammaValid] using hγ
  obtain ⟨_, hp⟩ := LawfulRoundingROps.isFinite_add hfin
  obtain ⟨hK1, hs⟩ := LawfulRoundingROps.isFinite_mul hp
  obtain ⟨hK, _⟩ := LawfulRoundingROps.isFinite_add hK1
  have hK' := LawfulRoundingNatCast.natCast_error_le (R := R) (n := k) hK
  have hadd := Rounding.add_error_le_of_approx (LawfulRoundingROps.isRoundingModel (R := R))
    (a := (k : R)) (b := (1 : R)) (x := (k : ℝ)) (E := unitRoundoff R * k + underflowBound R)
    hK' hK1
  rw [LawfulRoundingROps.toReal_one] at hadd
  refine endpoint_error_le m a b ((k : R) + 1) _ ((k : ℝ) + 1) hγ hηu hm hab (by positivity)
    (by have : k + 1 ≤ m := hk
        exact_mod_cast this) ?_ (panelStep_error_le m a b hγ hηu hm hab hd hM hs) hfin
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have h1 : |(k : ℝ) + 1| = (k : ℝ) + 1 := abs_of_nonneg (by positivity)
  rw [h1] at hadd
  refine hadd.trans ?_
  nlinarith [mul_nonneg hu hk0, mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hk0,
    mul_nonneg hu hη]

end Rounding

end Generic

end SciLean.Spec.Quad
