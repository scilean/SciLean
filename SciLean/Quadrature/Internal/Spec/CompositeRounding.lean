module

public import SciLean.Basic
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Internal.Impl.Rule
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Spec.Composite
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

/-- The error constant of `panelMid`: `6/5 E + 2 u M + η`, for computed endpoints within `E` of reals
`α, β` and `M = |α| + |β|`.
Proof: by definition. -/
noncomputable def midErr (u η E M : ℝ) : ℝ := 6 / 5 * E + 2 * u * M + η

/-- The error constant of `panelHalf`: `6/5 E + 2 u H + η`, for computed endpoints within `E` of reals
`α ≤ β` and `H = β - α`.
Proof: by definition. -/
noncomputable def halfErr (u η E H : ℝ) : ℝ := midErr u η E H

/-- The error constant of `Rule.evalPoint`: `3 E + 4 u (A + H) + 4 η`, for computed endpoints within
`E` of reals `α ≤ β`, `A = |α| + |β|` and `H = β - α`.
Proof: by definition. -/
noncomputable def evalPtErr (u η E A H : ℝ) : ℝ := 3 * E + 4 * u * (A + H) + 4 * η

/-- `midErr` is nonnegative. Proof: routine. -/
theorem midErr_nonneg {u η E M : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hE : 0 ≤ E) (hM : 0 ≤ M) :
    0 ≤ midErr u η E M := by
  unfold midErr; positivity

/-- `midErr` vanishes at `u = η = E = 0`. Proof: routine. -/
theorem midErr_zero (M : ℝ) : midErr 0 0 0 M = 0 := by simp [midErr]

/-- `halfErr` is nonnegative. Proof: routine. -/
theorem halfErr_nonneg {u η E H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hE : 0 ≤ E) (hH : 0 ≤ H) :
    0 ≤ halfErr u η E H := midErr_nonneg hu hη hE hH

/-- `halfErr` vanishes at `u = η = E = 0`. Proof: routine. -/
theorem halfErr_zero (H : ℝ) : halfErr 0 0 0 H = 0 := midErr_zero H

/-- `halfErr` is monotone in `H`. Proof: routine. -/
theorem halfErr_mono {u η E H H' : ℝ} (hu : 0 ≤ u) (h : H ≤ H') :
    halfErr u η E H ≤ halfErr u η E H' := by
  unfold halfErr midErr; nlinarith [mul_le_mul_of_nonneg_left h hu]

/-- `evalPtErr` is nonnegative. Proof: routine. -/
theorem evalPtErr_nonneg {u η E A H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hH : 0 ≤ H) : 0 ≤ evalPtErr u η E A H := by
  unfold evalPtErr; positivity

/-- `evalPtErr` vanishes at `u = η = E = 0`. Proof: routine. -/
theorem evalPtErr_zero (A H : ℝ) : evalPtErr 0 0 0 A H = 0 := by simp [evalPtErr]

/-- `evalPtErr` is monotone in `A` and `H`. Proof: routine. -/
theorem evalPtErr_mono {u η E A A' H H' : ℝ} (hu : 0 ≤ u) (hA : A ≤ A') (hH : H ≤ H') :
    evalPtErr u η E A H ≤ evalPtErr u η E A' H' := by
  unfold evalPtErr; nlinarith [mul_le_mul_of_nonneg_left (add_le_add hA hH) hu]

/-- The real core of `panelMid_error_le` and `panelHalf_error_le`: a computed quotient `c ≈ S / t` of a
computed sum `S ≈ σ` (within `2 (1 + u) E + u M`, `|σ| ≤ M`) by an approximate cast `t ≈ 2` is within
`midErr u η E M` of `σ / 2`, for `η ≤ u ≤ 1/20`.
Proof: routine (`t ≥ 37/20`, then the three errors). -/
theorem half_real_error_le {u η E σ M S t c : ℝ} (hu : 0 ≤ u) (hηu : η ≤ u)
    (hu20 : u ≤ 1 / 20) (hE : 0 ≤ E) (hσ : |σ| ≤ M)
    (hS : |S - σ| ≤ 2 * (1 + u) * E + u * M) (ht : |t - 2| ≤ u * 2 + η)
    (hc : |c - S / t| ≤ u * |S / t| + η) :
    |c - σ / 2| ≤ midErr u η E M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hσ
  have ht1 : 37 / 20 ≤ t := by
    have := (abs_le.mp ht).1
    linarith
  have htpos : 0 < t := by linarith
  set X := S / t with hX
  set D := 2 * (1 + u) * E + u * M with hD
  have hD0 : 0 ≤ D := by positivity
  have hXt : |X| * t = |S| := by
    rw [hX, abs_div, abs_of_pos htpos]; field_simp
  have hS' : |S| ≤ M + D := by
    have := abs_sub_abs_le_abs_sub S σ
    linarith
  have hXσ : |X - σ / 2| * (2 * t) = |2 * S - σ * t| := by
    have : (X - σ / 2) * (2 * t) = 2 * S - σ * t := by rw [hX]; field_simp
    rw [← abs_of_pos (by linarith : 0 < 2 * t), ← abs_mul, this]
  have hb : |2 * S - σ * t| ≤ 2 * D + M * (u * 2 + η) := by
    have : 2 * S - σ * t = 2 * (S - σ) - σ * (t - 2) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : 2 * |S - σ| ≤ 2 * D := by linarith
    have h2 : |σ| * |t - 2| ≤ M * (u * 2 + η) := mul_le_mul hσ ht (abs_nonneg _) hM0
    norm_num at h1 ⊢
    linarith
  have hW : t * (u * |X| + |X - σ / 2|) ≤ u * (M + D) + (2 * D + M * (u * 2 + η)) / 2 := by
    have e : t * (u * |X| + |X - σ / 2|) = u * (|X| * t) + (|X - σ / 2| * (2 * t)) / 2 := by ring
    rw [e, hXt, hXσ]
    have := mul_le_mul_of_nonneg_left hS' hu
    linarith
  have hR : u * (M + D) + (2 * D + M * (u * 2 + η)) / 2 ≤ 37 / 20 * (6 / 5 * E + 2 * u * M) := by
    rw [hD]
    nlinarith [mul_nonneg hu hE, mul_nonneg (mul_nonneg hu hu) hE, mul_nonneg hu hM0,
      mul_nonneg (mul_nonneg hu hu) hM0, mul_nonneg hM0 (sub_nonneg.mpr hηu)]
  have hW' : u * |X| + |X - σ / 2| ≤ 6 / 5 * E + 2 * u * M := by
    have h0 : 0 ≤ 6 / 5 * E + 2 * u * M := by positivity
    refine le_of_mul_le_mul_left ?_ htpos
    calc t * (u * |X| + |X - σ / 2|) ≤ _ := hW.trans hR
      _ ≤ t * (6 / 5 * E + 2 * u * M) := mul_le_mul_of_nonneg_right ht1 h0
  have := abs_sub_le c X (σ / 2)
  unfold midErr
  linarith

/-- The numeric estimate of `Rule.evalPoint_error_le`. Proof: routine (`u ≤ 1/20`, nlinarith). -/
theorem eval_numeric_le {u η E A H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hu20 : u ≤ 1 / 20)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    (1 + u) * (midErr u η E A + ((1 + u) * midErr u η E H + u * (H / 2) + η)) + u * A ≤
      evalPtErr u η E A H := by
  unfold midErr evalPtErr
  have h := sub_nonneg.mpr hu20
  nlinarith [mul_nonneg h hE, mul_nonneg h hη, mul_nonneg h (mul_nonneg hu hA),
    mul_nonneg h (mul_nonneg hu hH), mul_nonneg hu hE, mul_nonneg hu hη, mul_nonneg hu hA,
    mul_nonneg hu hH, mul_nonneg (mul_nonneg hu hu) hA, mul_nonneg (mul_nonneg hu hu) hH,
    mul_nonneg (mul_nonneg hu hu) hE, mul_nonneg (mul_nonneg hu hu) hη]

/-- The error constant of the evaluation points of `composite`:
`evalPtErr u η (endpointErr u η m A H) (2 A) H`, for `A = |â| + |b̂|` and the width `H` of `[a, b]`.
Proof: by definition. -/
noncomputable def evalErr (u η : ℝ) (m : ℕ) (A H : ℝ) : ℝ :=
  evalPtErr u η (endpointErr u η m A H) (2 * A) H

/-- The error constant of the half-width of a panel of `composite`:
`halfErr u η (endpointErr u η m A H) H`.
Proof: by definition. -/
noncomputable def halfWidthErr (u η : ℝ) (m : ℕ) (A H : ℝ) : ℝ :=
  halfErr u η (endpointErr u η m A H) H

/-- `evalErr` is nonnegative. Proof: routine. -/
theorem evalErr_nonneg {u η : ℝ} (m : ℕ) {A H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u 20) (hA : 0 ≤ A) (hH : 0 ≤ H) : 0 ≤ evalErr u η m A H :=
  evalPtErr_nonneg hu hη (endpointErr_nonneg m hu hη hγ hA hH) (by positivity) hH

/-- `evalErr` vanishes at `u = η = 0`. Proof: routine. -/
theorem evalErr_zero (m : ℕ) (A H : ℝ) : evalErr 0 0 m A H = 0 := by
  unfold evalErr; rw [endpointErr_zero]; exact evalPtErr_zero _ _

/-- `halfWidthErr` is nonnegative. Proof: routine. -/
theorem halfWidthErr_nonneg {u η : ℝ} (m : ℕ) {A H : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u 20) (hA : 0 ≤ A) (hH : 0 ≤ H) : 0 ≤ halfWidthErr u η m A H :=
  halfErr_nonneg hu hη (endpointErr_nonneg m hu hη hγ hA hH) hH

/-- `halfWidthErr` vanishes at `u = η = 0`. Proof: routine. -/
theorem halfWidthErr_zero (m : ℕ) (A H : ℝ) : halfWidthErr 0 0 m A H = 0 := by
  unfold halfWidthErr; rw [endpointErr_zero]; exact halfErr_zero _

/-- The summed leaf errors of the inner loop of `Rule.apply`: `n` products `wᵢ * f x̃ᵢ`, each within
`(1 + u) |ŵᵢ| (εf + L Ex) + u |ŵᵢ| G + η` of `ŵᵢ g xᵢ`, `W = Σ |ŵᵢ|`.
Proof: by definition. -/
noncomputable def leafSumErr (u η : ℝ) (n : ℕ) (W εf L Ex G : ℝ) : ℝ :=
  (1 + u) * W * (εf + L * Ex) + u * (W * G) + n * η

/-- The error of the inner loop of `Rule.apply` against `Σ ŵᵢ g xᵢ`: `γ_{n-1}` times the summed
magnitudes and leaf errors, plus the leaf errors. `γ_{n-1}` is valid for every summation order of
`n` terms.
Proof: by definition. -/
noncomputable def panelSumErr (u η : ℝ) (n : ℕ) (W εf L Ex G : ℝ) : ℝ :=
  Rounding.gamma u (n - 1) * (W * G + leafSumErr u η n W εf L Ex G) + leafSumErr u η n W εf L Ex G

/-- The rounding error of one panel `Impl.Quad.Rule.apply r f a' b'` against
`ρ Σ ŵᵢ g (μ + ρ x̂ᵢ)`: the inner loop (`panelSumErr`), the half-width error `Eh` and the final
product.
Proof: by definition. -/
noncomputable def panelErr (u η : ℝ) (n : ℕ) (W εf L Ex Eh ρ G : ℝ) : ℝ :=
  (1 + u) * (Eh * (W * G + panelSumErr u η n W εf L Ex G) + ρ * panelSumErr u η n W εf L Ex G) +
    u * (ρ * (W * G)) + η

/-- `leafSumErr` is nonnegative. Proof: routine. -/
theorem leafSumErr_nonneg {u η W εf L Ex G : ℝ} (n : ℕ) (hu : 0 ≤ u) (hη : 0 ≤ η) (hW : 0 ≤ W)
    (hεf : 0 ≤ εf) (hL : 0 ≤ L) (hEx : 0 ≤ Ex) (hG : 0 ≤ G) : 0 ≤ leafSumErr u η n W εf L Ex G := by
  unfold leafSumErr; positivity

/-- `leafSumErr` vanishes at `u = η = εf = Ex = 0`. Proof: routine. -/
theorem leafSumErr_zero (n : ℕ) (W L G : ℝ) : leafSumErr 0 0 n W 0 L 0 G = 0 := by
  simp [leafSumErr]

/-- `panelSumErr` is nonnegative. Proof: routine. -/
theorem panelSumErr_nonneg {u η W εf L Ex G : ℝ} (n : ℕ) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u (n - 1)) (hW : 0 ≤ W) (hεf : 0 ≤ εf) (hL : 0 ≤ L) (hEx : 0 ≤ Ex)
    (hG : 0 ≤ G) : 0 ≤ panelSumErr u η n W εf L Ex G := by
  have := leafSumErr_nonneg n hu hη hW hεf hL hEx hG (u := u)
  have := Rounding.gamma_nonneg hu hγ
  unfold panelSumErr; positivity

/-- `panelSumErr` vanishes at `u = η = εf = Ex = 0`. Proof: routine. -/
theorem panelSumErr_zero (n : ℕ) (W L G : ℝ) : panelSumErr 0 0 n W 0 L 0 G = 0 := by
  simp [panelSumErr, leafSumErr_zero, Rounding.gamma]

/-- `panelErr` is nonnegative. Proof: routine. -/
theorem panelErr_nonneg {u η W εf L Ex Eh ρ G : ℝ} (n : ℕ) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u (n - 1)) (hW : 0 ≤ W) (hεf : 0 ≤ εf) (hL : 0 ≤ L) (hEx : 0 ≤ Ex)
    (hEh : 0 ≤ Eh) (hρ : 0 ≤ ρ) (hG : 0 ≤ G) : 0 ≤ panelErr u η n W εf L Ex Eh ρ G := by
  have := panelSumErr_nonneg n hu hη hγ hW hεf hL hEx hG (u := u)
  unfold panelErr; positivity

/-- `panelErr` vanishes at `u = η = εf = Ex = Eh = 0`. Proof: routine. -/
theorem panelErr_zero (n : ℕ) (W L ρ G : ℝ) : panelErr 0 0 n W 0 L 0 0 ρ G = 0 := by
  simp [panelErr, panelSumErr_zero]

/-- The rounding error of one panel of `composite`: `panelErr` at the half-width `ρ = H / (2m)`,
with the evaluation point error `evalErr` and the half-width error `halfWidthErr` of the grid.
Proof: by definition. -/
noncomputable def compositePanelErr (u η : ℝ) (n m : ℕ) (W εf L A H G : ℝ) : ℝ :=
  panelErr u η n W εf L (evalErr u η m A H) (halfWidthErr u η m A H) (H / (2 * m)) G

/-- The rounding error of `composite` against the composite rule with the real rule data: the outer
loop of `m` panels, each within `Ep = compositePanelErr …` and of magnitude at most
`H / (2m) * W * G`, is within `γ_{m-1} (H W G / 2 + m Ep) + m Ep`.
Proof: by definition. -/
noncomputable def compositeRoundingErr (u η : ℝ) (n m : ℕ) (W εf L A H G : ℝ) : ℝ :=
  Rounding.gamma u (m - 1) * (H * W * G / 2 + m * compositePanelErr u η n m W εf L A H G) +
    m * compositePanelErr u η n m W εf L A H G

/-- `compositePanelErr` is nonnegative. Proof: routine. -/
theorem compositePanelErr_nonneg {u η W εf L A H G : ℝ} (n m : ℕ) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u 20) (hγn : Rounding.GammaValid u (n - 1)) (hW : 0 ≤ W)
    (hεf : 0 ≤ εf) (hL : 0 ≤ L) (hA : 0 ≤ A) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    0 ≤ compositePanelErr u η n m W εf L A H G :=
  panelErr_nonneg n hu hη hγn hW hεf hL (evalErr_nonneg m hu hη hγ hA hH)
    (halfWidthErr_nonneg m hu hη hγ hA hH) (by positivity) hG

/-- `compositePanelErr` vanishes at `u = η = εf = 0`. Proof: routine. -/
theorem compositePanelErr_zero (n m : ℕ) (W L A H G : ℝ) :
    compositePanelErr 0 0 n m W 0 L A H G = 0 := by
  unfold compositePanelErr; rw [evalErr_zero, halfWidthErr_zero]; exact panelErr_zero _ _ _ _ _

/-- `compositeRoundingErr` is nonnegative. Proof: routine. -/
theorem compositeRoundingErr_nonneg {u η W εf L A H G : ℝ} (n m : ℕ) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hγ : Rounding.GammaValid u 20) (hγn : Rounding.GammaValid u (n - 1))
    (hγm : Rounding.GammaValid u (m - 1)) (hW : 0 ≤ W) (hεf : 0 ≤ εf) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hG : 0 ≤ G) : 0 ≤ compositeRoundingErr u η n m W εf L A H G := by
  have := compositePanelErr_nonneg n m hu hη hγ hγn hW hεf hL hA hH hG
  have := Rounding.gamma_nonneg hu hγm
  unfold compositeRoundingErr; positivity

/-- `compositeRoundingErr` vanishes at `u = η = εf = 0`. Proof: routine. -/
theorem compositeRoundingErr_eq_zero (n m : ℕ) (W L A H G : ℝ) :
    compositeRoundingErr 0 0 n m W 0 L A H G = 0 := by
  simp [compositeRoundingErr, compositePanelErr_zero, Rounding.gamma]

/-- The exact evaluation points `â + k (H / m) + ρ + ρ θ`, `ρ = H / (2m)`, of panel `k < m` with a
node `θ ∈ [-1, 1]` lie in `[â, â + H]`.
Proof: routine. -/
theorem compositePoint_mem {a H θ : ℝ} {m k : ℕ} (hm : 0 < m) (hk : k < m) (hH : 0 ≤ H)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    a + k * (H / m) + H / (2 * m) + H / (2 * m) * θ ∈ Set.Icc a (a + H) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hq : 0 ≤ H / m := by positivity
  have hρ : H / (2 * m) = H / m / 2 := by rw [div_div, mul_comm]
  have hmq : (m : ℝ) * (H / m) = H := by field_simp
  rw [hρ]
  obtain ⟨h1, h2⟩ := hθ
  constructor
  · nlinarith [mul_nonneg hk0 hq, mul_nonneg hq (by linarith : 0 ≤ 1 + θ)]
  · nlinarith [mul_le_mul_of_nonneg_right hk1 hq, mul_nonneg hq (by linarith : 0 ≤ 1 - θ)]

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
protected noncomputable def Rule.toReal (r : Rule R n) : Rule ℝ n where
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

omit [LawfulRoundingROps R] in
/-- The rounding error of the literal `2 : R`: `|toReal 2 - 2| ≤ 2 u + η`.
Proof: routine (`LawfulRoundingNatCast.natCast_error_le` at `2`). -/
theorem toReal_two_error_le (h2 : ROps.IsFinite (2 : R)) :
    |toReal (2 : R) - 2| ≤ unitRoundoff R * 2 + underflowBound R := by
  have := LawfulRoundingNatCast.natCast_error_le (R := R) (n := 2) (by simpa using h2)
  simpa using this

/-- **Rounding error of the midpoint.** If the computed `a', b'` are within `E` of reals `α, β`,
`20 u < 1`, `η ≤ u`, and `a' + b'`, `2` and `panelMid a' b'` are finite, then `panelMid a' b'` is
within `midErr u η E (|α| + |β|) = 6/5 E + 2 u (|α| + |β|) + η` of `(α + β) / 2`. The sum, the
literal `2` (not exact) and the division are three roundings.
Proof: routine (`Rounding.add_error_le_of_approx_both`, `half_real_error_le`). -/
theorem panelMid_error_le (a' b' : R) {α β E : ℝ} (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (ha : |toReal a' - α| ≤ E) (hb : |toReal b' - β| ≤ E)
    (hsum : ROps.IsFinite (a' + b')) (h2 : ROps.IsFinite (2 : R))
    (hmid : ROps.IsFinite (panelMid a' b')) :
    |toReal (panelMid a' b') - (α + β) / 2| ≤
      midErr (unitRoundoff R) (underflowBound R) E (|α| + |β|) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have h20 : 20 * unitRoundoff R < 1 := by simpa [Rounding.GammaValid] using hγ
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  have hS := Rounding.add_error_le_of_approx_both
    (LawfulRoundingROps.isRoundingModel (R := R)) ha hb hsum
  have hS' : |toReal (a' + b') - (α + β)| ≤
      2 * (1 + unitRoundoff R) * E + unitRoundoff R * (|α| + |β|) := by
    have := mul_le_mul_of_nonneg_left (abs_add_le α β) hu
    linarith
  unfold panelMid at hmid ⊢
  exact half_real_error_le hu hηu (by linarith) hE (abs_add_le α β) hS'
    (toReal_two_error_le h2) (LawfulRoundingROps.div_error_le hsum h2 hmid)

/-- **Rounding error of the half-width.** If the computed `a', b'` are within `E` of reals `α ≤ β`,
`20 u < 1`, `η ≤ u`, and `b' - a'`, `2` and `panelHalf a' b'` are finite, then `panelHalf a' b'` is
within `halfErr u η E (β - α) = 6/5 E + 2 u (β - α) + η` of `(β - α) / 2`.
Proof: routine (`Rounding.abs_sub_le_of_rounded`, `half_real_error_le`). -/
theorem panelHalf_error_le (a' b' : R) {α β E : ℝ} (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (hαβ : α ≤ β) (ha : |toReal a' - α| ≤ E)
    (hb : |toReal b' - β| ≤ E) (hdiff : ROps.IsFinite (b' - a')) (h2 : ROps.IsFinite (2 : R))
    (hhalf : ROps.IsFinite (panelHalf a' b')) :
    |toReal (panelHalf a' b') - (β - α) / 2| ≤
      halfErr (unitRoundoff R) (underflowBound R) E (β - α) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have h20 : 20 * unitRoundoff R < 1 := by simpa [Rounding.GammaValid] using hγ
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  have hw : |toReal b' - toReal a' - (β - α)| ≤ 2 * E := by
    have : toReal b' - toReal a' - (β - α) = (toReal b' - β) - (toReal a' - α) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have hS := Rounding.abs_sub_le_of_rounded (η := 0) hu
    (by simpa using LawfulRoundingROps.sub_error_le hdiff) hw
  have hS' : |toReal (b' - a') - (β - α)| ≤
      2 * (1 + unitRoundoff R) * E + unitRoundoff R * (β - α) := by
    rw [abs_of_nonneg (by linarith : 0 ≤ β - α)] at hS
    linarith
  unfold panelHalf at hhalf ⊢
  exact half_real_error_le hu hηu (by linarith) hE (le_of_eq (abs_of_nonneg (by linarith))) hS'
    (toReal_two_error_le h2) (LawfulRoundingROps.div_error_le hdiff h2 hhalf)

/-- **Rounding error of an evaluation point.** If the computed `a', b'` are within `E` of reals
`α ≤ β`, `20 u < 1`, `η ≤ u`, the node satisfies `|toReal r.nodes[i]| ≤ 1`, and `a' + b'`, `b' - a'`,
`2` and the evaluation point are finite, then `Rule.evalPoint r a' b' i` is within
`evalPtErr u η E (|α| + |β|) (β - α) = 3 E + 4 u (|α| + |β| + (β - α)) + 4 η` of
`(α + β) / 2 + (β - α) / 2 * toReal r.nodes[i]`.
Proof: routine (`panelMid_error_le`, `panelHalf_error_le`, `Rounding.add_error_le_of_approx_both`). -/
theorem Rule.evalPoint_error_le {n : ℕ} (r : Rule R n) (a' b' : R) (i : Fin n) {α β E : ℝ}
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hαβ : α ≤ β) (ha : |ToReal.toReal a' - α| ≤ E) (hb : |ToReal.toReal b' - β| ≤ E)
    (hnode : |ToReal.toReal r.nodes[i]| ≤ 1) (hsum : ROps.IsFinite (a' + b'))
    (hdiff : ROps.IsFinite (b' - a')) (h2 : ROps.IsFinite (2 : R))
    (hev : ROps.IsFinite (Rule.evalPoint r a' b' i)) :
    |ToReal.toReal (Rule.evalPoint r a' b' i) - ((α + β) / 2 + (β - α) / 2 * ToReal.toReal r.nodes[i])| ≤
      evalPtErr (unitRoundoff R) (underflowBound R) E (|α| + |β|) (β - α) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have h20 : 20 * unitRoundoff R < 1 := by simpa [Rounding.GammaValid] using hγ
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  unfold Rule.evalPoint at hev ⊢
  obtain ⟨hmid, hp⟩ := LawfulRoundingROps.isFinite_add hev
  obtain ⟨hhalf, _⟩ := LawfulRoundingROps.isFinite_mul hp
  have Em := panelMid_error_le a' b' hγ hηu ha hb hsum h2 hmid
  have Eh := panelHalf_error_le a' b' hγ hηu hαβ ha hb hdiff h2 hhalf
  have hp' := LawfulRoundingROps.mul_error_le hp
  set θ := ToReal.toReal r.nodes[i] with hθ
  set ĥ := ToReal.toReal (panelHalf a' b') with hĥ
  set h := (β - α) / 2 with hh
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hEh : |ĥ - h| ≤ halfErr (unitRoundoff R) (underflowBound R) E (β - α) := by
    have e : h = (β - α) / 2 := hh
    rw [e]; exact Eh
  set Eh' := halfErr (unitRoundoff R) (underflowBound R) E (β - α) with hEh'
  have hEh0 : 0 ≤ Eh' := halfErr_nonneg hu hη hE (by linarith)
  have hĥθ : |ĥ * θ - h * θ| ≤ Eh' := by
    rw [← sub_mul, abs_mul]
    calc |ĥ - h| * |θ| ≤ Eh' * 1 := mul_le_mul hEh hnode (abs_nonneg _) hEh0
      _ = Eh' := mul_one _
  have hĥ' : |ĥ * θ| ≤ h + Eh' := by
    rw [abs_mul]
    have : |ĥ| ≤ h + Eh' := by
      have := abs_sub_abs_le_abs_sub ĥ h
      rw [abs_of_nonneg hh0] at this
      linarith
    calc |ĥ| * |θ| ≤ (h + Eh') * 1 := mul_le_mul this hnode (abs_nonneg _) (by positivity)
      _ = h + Eh' := mul_one _
  have hF : |ToReal.toReal (panelHalf a' b' * r.nodes[i]) - h * θ| ≤
      (1 + unitRoundoff R) * Eh' + unitRoundoff R * h + underflowBound R := by
    have h1 : |ToReal.toReal (panelHalf a' b' * r.nodes[i]) - h * θ| ≤
        |ToReal.toReal (panelHalf a' b' * r.nodes[i]) - ĥ * θ| + |ĥ * θ - h * θ| := abs_sub_le _ _ _
    have := mul_le_mul_of_nonneg_left hĥ' hu
    nlinarith
  have hadd := Rounding.add_error_le_of_approx_both
    (LawfulRoundingROps.isRoundingModel (R := R)) Em hF hev
  have hμ : |(α + β) / 2 + h * θ| ≤ |α| + |β| := by
    have h1 : |h * θ| ≤ h := by
      rw [abs_mul, abs_of_nonneg hh0]
      calc h * |θ| ≤ h * 1 := mul_le_mul_of_nonneg_left hnode hh0
        _ = h := mul_one _
    have h2' : |(α + β) / 2| ≤ (|α| + |β|) / 2 := by
      rw [abs_div, abs_two]
      linarith [abs_add_le α β]
    have h3 : h ≤ (|α| + |β|) / 2 := by
      rw [hh]; linarith [neg_abs_le α, le_abs_self β]
    linarith [abs_add_le ((α + β) / 2) (h * θ)]
  rw [hEh'] at hadd
  have hnum := eval_numeric_le (u := unitRoundoff R) (η := underflowBound R) (E := E)
    (A := |α| + |β|) (H := β - α) hu hη (by linarith) hE (by positivity) (by linarith)
  have e := mul_le_mul_of_nonneg_left hμ hu
  rw [hh] at e hadd
  unfold evalPtErr at hnum ⊢
  exact hadd.trans ((add_le_add_right e _).trans hnum)

/-- The grid points `â + j (H / m)`, `0 ≤ j ≤ m`, lie in `[â, b̂]`, so `|·| ≤ |â| + |b̂|`.
Proof: routine. -/
theorem abs_le_abs_add_abs_of_mem {x a b : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : |x| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self a,
    abs_nonneg a, abs_nonneg b]

/-- **Rounding error of an evaluation point of `composite`** (`k < m`): the evaluation point `i` of
panel `k` is within `evalErr u η m A H` of `â + k (H / m) + (H / m) / 2 * (1 + toReal r.nodes[i])`
(the point `(α + β) / 2 + (β - α) / 2 * toReal r.nodes[i]` of the real panel `[α, β] =
[â + k h, â + (k + 1) h]`, `h = H / m`, as in `Spec.Quad.Rule.composite_eq`). Hypotheses as for
`panelLeft_error_le`, with the literal `2`, the node bound `|toReal r.nodes[i]| ≤ 1` and the finiteness
of `panelLeft + panelRight`, `panelRight - panelLeft` and the evaluation point.
Proof: routine (`panelLeft_error_le`, `panelRight_error_le`, `Rule.evalPoint_error_le`,
`evalPtErr_mono`). -/
theorem Rule.compositeEvalPoint_error_le {n : ℕ} (r : Rule R n) (m : ℕ) (a b : R) (k : ℕ)
    (i : Fin n) (hk : k < m) (hγ : Rounding.GammaValid (unitRoundoff R) 20)
    (hηu : underflowBound R ≤ unitRoundoff R) (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hd : ROps.IsFinite (b - a)) (hM : ROps.IsFinite (m : R)) (h2 : ROps.IsFinite (2 : R))
    (hnode : |ToReal.toReal r.nodes[i]| ≤ 1)
    (hsum : ROps.IsFinite (panelLeft m a b k + panelRight m a b k))
    (hdiff : ROps.IsFinite (panelRight m a b k - panelLeft m a b k))
    (hev : ROps.IsFinite (Rule.evalPoint r (panelLeft m a b k) (panelRight m a b k) i)) :
    |ToReal.toReal (Rule.evalPoint r (panelLeft m a b k) (panelRight m a b k) i) -
        (ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m) +
          ((ToReal.toReal b - ToReal.toReal a) / m) / 2 * (1 + ToReal.toReal r.nodes[i]))| ≤
      evalErr (unitRoundoff R) (underflowBound R) m (|ToReal.toReal a| + |ToReal.toReal b|)
        (ToReal.toReal b - ToReal.toReal a) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  obtain ⟨hL, hR⟩ := LawfulRoundingROps.isFinite_add hsum
  have hH : 0 ≤ ToReal.toReal b - ToReal.toReal a := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ (ToReal.toReal b - ToReal.toReal a) / m := by positivity
  have hmq : (m : ℝ) * ((ToReal.toReal b - ToReal.toReal a) / m) = ToReal.toReal b - ToReal.toReal a := by
    field_simp
  have hqH : (ToReal.toReal b - ToReal.toReal a) / m ≤ ToReal.toReal b - ToReal.toReal a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hjq : ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m) ≤
      ToReal.toReal b - ToReal.toReal a := by
    calc _ ≤ (m : ℝ) * ((ToReal.toReal b - ToReal.toReal a) / m) :=
          mul_le_mul_of_nonneg_right hk1 hq
      _ = _ := hmq
  have hkq : (k : ℝ) * ((ToReal.toReal b - ToReal.toReal a) / m) ≤
      ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m) := by nlinarith
  have hkq0 : 0 ≤ (k : ℝ) * ((ToReal.toReal b - ToReal.toReal a) / m) := by positivity
  have ha := panelLeft_error_le m a b k hk hγ hηu hm hab hd hM hL
  have hb := panelRight_error_le m a b k hk hγ hηu hm hab hd hM hR
  have h := Rule.evalPoint_error_le r (panelLeft m a b k) (panelRight m a b k) i hγ hηu
    (α := ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m))
    (β := ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m))
    (by linarith) ha hb hnode hsum hdiff h2 hev
  have hα := abs_le_abs_add_abs_of_mem (x := ToReal.toReal a +
    k * ((ToReal.toReal b - ToReal.toReal a) / m)) (a := ToReal.toReal a) (b := ToReal.toReal b)
    (by linarith) (by linarith)
  have hβ := abs_le_abs_add_abs_of_mem (x := ToReal.toReal a +
    ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m)) (a := ToReal.toReal a)
    (b := ToReal.toReal b) (by linarith) (by linarith)
  have hmono := evalPtErr_mono (u := unitRoundoff R) (η := underflowBound R)
    (E := endpointErr (unitRoundoff R) (underflowBound R) m
      (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a))
    (A := |ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m)| +
      |ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m)|)
    (A' := 2 * (|ToReal.toReal a| + |ToReal.toReal b|))
    (H := (ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m)) -
      (ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m)))
    (H' := ToReal.toReal b - ToReal.toReal a) hu (by linarith)
    (by linarith)
  have e : (ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m) +
        (ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m))) / 2 +
      ((ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m)) -
        (ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m))) / 2 *
        ToReal.toReal r.nodes[i] =
      ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m) +
        ((ToReal.toReal b - ToReal.toReal a) / m) / 2 * (1 + ToReal.toReal r.nodes[i]) := by
    ring
  rw [e] at h
  exact h.trans hmono

/-- **Rounding error of the half-width of a panel of `composite`** (`k < m`):
`panelHalf (panelLeft m a b k) (panelRight m a b k)` is within `halfWidthErr u η m A H` of
`H / (2 m)`. Hypotheses as for `panelLeft_error_le`, with the literal `2` and the finiteness of
`panelRight - panelLeft` and of the half-width.
Proof: routine (`panelLeft_error_le`, `panelRight_error_le`, `panelHalf_error_le`, `halfErr_mono`). -/
theorem compositeHalf_error_le (m : ℕ) (a b : R) (k : ℕ) (hk : k < m)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b) (hd : ROps.IsFinite (b - a))
    (hM : ROps.IsFinite (m : R)) (h2 : ROps.IsFinite (2 : R))
    (hdiff : ROps.IsFinite (panelRight m a b k - panelLeft m a b k))
    (hhalf : ROps.IsFinite (panelHalf (panelLeft m a b k) (panelRight m a b k)))
    (hL : ROps.IsFinite (panelLeft m a b k)) (hR : ROps.IsFinite (panelRight m a b k)) :
    |ToReal.toReal (panelHalf (panelLeft m a b k) (panelRight m a b k)) -
        (ToReal.toReal b - ToReal.toReal a) / (2 * m)| ≤
      halfWidthErr (unitRoundoff R) (underflowBound R) m (|ToReal.toReal a| + |ToReal.toReal b|)
        (ToReal.toReal b - ToReal.toReal a) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hH : 0 ≤ ToReal.toReal b - ToReal.toReal a := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ (ToReal.toReal b - ToReal.toReal a) / m := by positivity
  have hqH : (ToReal.toReal b - ToReal.toReal a) / m ≤ ToReal.toReal b - ToReal.toReal a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have ha := panelLeft_error_le m a b k hk hγ hηu hm hab hd hM hL
  have hb := panelRight_error_le m a b k hk hγ hηu hm hab hd hM hR
  have h := panelHalf_error_le (panelLeft m a b k) (panelRight m a b k) hγ hηu
    (α := ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m))
    (β := ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m))
    (by nlinarith) ha hb hdiff h2 hhalf
  have e1 : (ToReal.toReal a + ((k : ℝ) + 1) * ((ToReal.toReal b - ToReal.toReal a) / m)) -
      (ToReal.toReal a + k * ((ToReal.toReal b - ToReal.toReal a) / m)) =
      (ToReal.toReal b - ToReal.toReal a) / m := by ring
  have e2 : (ToReal.toReal b - ToReal.toReal a) / m / 2 =
      (ToReal.toReal b - ToReal.toReal a) / (2 * m) := by rw [div_div, mul_comm]
  rw [e1, e2] at h
  exact h.trans (halfErr_mono hu hqH)

omit [LawfulRoundingNatCast R] in
/-- The rounding error of one product `wᵢ * f x̃ᵢ` of the inner loop of `Rule.apply`: if `x̃ᵢ` is
finite and within `Ex` of `xᵢ`, `f` is within `εf` of `g` at finite points with finite values, `g` is
`L`-Lipschitz near `xᵢ` and `|g xᵢ| ≤ G`, then the finite product is within
`(1 + u) |ŵᵢ| (εf + L Ex) + u |ŵᵢ| G + η` of `ŵᵢ g xᵢ`.
Proof: routine (`Rounding.mul_error_le_of_approx_right`). -/
theorem leaf_error_le (f : R → R) (g : ℝ → ℝ) (w x' : R) {x εf L Ex G : ℝ} (hL0 : 0 ≤ L)
    (hx : |toReal x' - x| ≤ Ex)
    (hf : ∀ y : R, ROps.IsFinite y → ROps.IsFinite (f y) → |toReal (f y) - g (toReal y)| ≤ εf)
    (hLip : ∀ y, |y - x| ≤ Ex → |g y - g x| ≤ L * |y - x|) (hG : |g x| ≤ G)
    (hx' : ROps.IsFinite x') (hp : ROps.IsFinite (w * f x')) :
    |toReal (w * f x') - toReal w * g x| ≤
      (1 + unitRoundoff R) * |toReal w| * (εf + L * Ex) + unitRoundoff R * |toReal w| * G +
        underflowBound R := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  obtain ⟨_, hfx⟩ := LawfulRoundingROps.isFinite_mul hp
  have ha : |toReal (f x') - g x| ≤ εf + L * Ex := by
    have h1 := hf x' hx' hfx
    have h2 : |g (toReal x') - g x| ≤ L * Ex :=
      (hLip _ hx).trans (mul_le_mul_of_nonneg_left hx hL0)
    calc |toReal (f x') - g x| ≤ |toReal (f x') - g (toReal x')| + |g (toReal x') - g x| :=
          abs_sub_le _ _ _
      _ ≤ εf + L * Ex := add_le_add h1 h2
  have h := Rounding.mul_error_le_of_approx_right (LawfulRoundingROps.isRoundingModel (R := R))
    (a := f x') (b := w) ha hp
  have hwg : |toReal w * g x| ≤ |toReal w| * G := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hG (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left hwg hu
  nlinarith

omit [LawfulRoundingNatCast R] in
/-- **Rounding error of one panel.** Let `x̂ᵢ = toReal r.nodes[i]`, `ŵᵢ = toReal r.weights[i]`,
`W = Σ |ŵᵢ|` and `xᵢ = μ + ρ x̂ᵢ` (the exact points of a panel with midpoint `μ` and half-width
`ρ ≥ 0`). If the computed half-width is within `Eh` of `ρ`, each computed evaluation point is finite
and within `Ex` of `xᵢ`, `f` is within `εf` of `g` at finite points with finite values, `g` is
`L`-Lipschitz (`L ≥ 0`) on the `Ex`-neighbourhood of each `xᵢ`, `|g xᵢ| ≤ G`, `γ_{n-1}` is valid and
the result is finite, then `Impl.Quad.Rule.apply r f a' b'` is within
`panelErr u η n W εf L Ex Eh ρ G` of `ρ Σ ŵᵢ g xᵢ`. The inner loop is bounded with `γ_{n-1}`, which
holds for every summation order of `n` terms.
Proof: routine (`Rule.apply_eq_foldl`, `leaf_error_le`,
`Rounding.foldl_zero_add_error_le_of_approx`, `Rounding.abs_sub_le_of_rounded`). -/
theorem Rule.apply_rounding_le {n : ℕ} (r : Rule R n) (f : R → R) (g : ℝ → ℝ) (a' b' : R)
    {μ ρ εf L Ex Eh G : ℝ} (hρ : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hγ : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hhalf : |ToReal.toReal (panelHalf a' b') - ρ| ≤ Eh)
    (hx : ∀ i : Fin n, |ToReal.toReal (Rule.evalPoint r a' b' i) - (μ + ρ * ToReal.toReal r.nodes[i])| ≤ Ex)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |ToReal.toReal (f x) - g (ToReal.toReal x)| ≤ εf)
    (hLip : ∀ (i : Fin n) y, |y - (μ + ρ * ToReal.toReal r.nodes[i])| ≤ Ex →
      |g y - g (μ + ρ * ToReal.toReal r.nodes[i])| ≤ L * |y - (μ + ρ * ToReal.toReal r.nodes[i])|)
    (hG : ∀ i : Fin n, |g (μ + ρ * ToReal.toReal r.nodes[i])| ≤ G)
    (hev : ∀ i : Fin n, ROps.IsFinite (Rule.evalPoint r a' b' i))
    (hfin : ROps.IsFinite (Impl.Quad.Rule.apply r f a' b')) :
    |ToReal.toReal (Impl.Quad.Rule.apply r f a' b') -
        ρ * ∑ i : Fin n, ToReal.toReal r.weights[i] * g (μ + ρ * ToReal.toReal r.nodes[i])| ≤
      panelErr (unitRoundoff R) (underflowBound R) n (∑ i : Fin n, |ToReal.toReal r.weights[i]|) εf L Ex
        Eh ρ G := by
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  set u := unitRoundoff R with hu_def
  set η := underflowBound R with hη_def
  set W := ∑ i : Fin n, |ToReal.toReal r.weights[i]| with hW
  set S := ∑ i : Fin n, ToReal.toReal r.weights[i] * g (μ + ρ * ToReal.toReal r.nodes[i]) with hS
  set acc := (List.finRange n).foldl
    (fun acc i => acc + r.weights[i] * f (Rule.evalPoint r a' b' i)) 0 with hacc
  have happly : Impl.Quad.Rule.apply r f a' b' = panelHalf a' b' * acc :=
    Rule.apply_eq_foldl r f a' b'
  rw [happly] at hfin ⊢
  obtain ⟨hhfin, haccfin⟩ := LawfulRoundingROps.isFinite_mul hfin
  -- the inner loop
  have hloop := Rounding.foldl_zero_add_error_le_of_approx hR (List.finRange n)
    (fun i => r.weights[i] * f (Rule.evalPoint r a' b' i))
    (fun i => ToReal.toReal r.weights[i] * g (μ + ρ * ToReal.toReal r.nodes[i]))
    (fun i => (1 + u) * |ToReal.toReal r.weights[i]| * (εf + L * Ex) +
      u * |ToReal.toReal r.weights[i]| * G + η)
    (fun i _ hp => leaf_error_le f g _ _ hL0 (hx i) hf (hLip i) (hG i) (hev i) hp)
    haccfin (by simpa using hγ)
  simp only [List.length_finRange, ← Fin.sum_univ_def] at hloop
  have hSW : |S| ≤ W * G := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hW, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG i) (abs_nonneg _)
  have hmag : ∑ i : Fin n, |ToReal.toReal r.weights[i] * g (μ + ρ * ToReal.toReal r.nodes[i])| ≤ W * G := by
    rw [hW, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG i) (abs_nonneg _)
  have hε : ∑ i : Fin n, ((1 + u) * |ToReal.toReal r.weights[i]| * (εf + L * Ex) +
      u * |ToReal.toReal r.weights[i]| * G + η) = leafSumErr u η n W εf L Ex G := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, leafSumErr, hW]
    ring
  rw [Finset.sum_add_distrib, hε] at hloop
  have hg := Rounding.gamma_nonneg hu hγ
  have hEs : |ToReal.toReal acc - S| ≤ panelSumErr u η n W εf L Ex G := by
    refine hloop.trans ?_
    unfold panelSumErr
    gcongr
  -- the final product
  set Es := panelSumErr u η n W εf L Ex G with hEs_def
  have hEh0 : 0 ≤ Eh := le_trans (abs_nonneg _) hhalf
  have hEs0 : 0 ≤ Es := le_trans (abs_nonneg _) hEs
  have hacc' : |ToReal.toReal acc| ≤ W * G + Es := by
    have := abs_sub_abs_le_abs_sub (ToReal.toReal acc) S
    linarith
  have hD : |ToReal.toReal (panelHalf a' b') * ToReal.toReal acc - ρ * S| ≤
      Eh * (W * G + Es) + ρ * Es := by
    have e : ToReal.toReal (panelHalf a' b') * ToReal.toReal acc - ρ * S =
        (ToReal.toReal (panelHalf a' b') - ρ) * ToReal.toReal acc + ρ * (ToReal.toReal acc - S) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    gcongr
  have hρS : |ρ * S| ≤ ρ * (W * G) := by
    rw [abs_mul, abs_of_nonneg hρ]; exact mul_le_mul_of_nonneg_left hSW hρ
  have h := Rounding.abs_sub_le_of_rounded hu (LawfulRoundingROps.mul_error_le hfin) hD
  unfold panelErr
  have := mul_le_mul_of_nonneg_left hρS hu
  linarith

omit [LawfulRoundingROps R] [LawfulRoundingNatCast R] in
/-- The composite rule at `ℝ` with the real rule data is the sum over `List.range m` of the exact
panels `ρ Σ ŵᵢ g (â + k (H / m) + ρ + ρ x̂ᵢ)`, `ρ = H / (2m)`.
Proof: routine (`Rule.composite_eq`, `Rule.apply_eq`, `List.map_coe_finRange_eq_range`). -/
theorem Rule.composite_toReal_eq {n : ℕ} (r : Rule R n) (m : ℕ) (g : ℝ → ℝ) (a b : ℝ) :
    Impl.Quad.Rule.composite (Rule.toReal r) m g a b =
      ((List.range m).map fun k : ℕ => (b - a) / (2 * m) * ∑ i : Fin n,
        ToReal.toReal r.weights[i] * g (a + k * ((b - a) / m) + (b - a) / (2 * m) +
          (b - a) / (2 * m) * ToReal.toReal r.nodes[i])).sum := by
  rw [Rule.composite_eq, Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Rule.apply_eq, smul_eq_mul, Rule.toReal_weights_getElem,
    Rule.toReal_nodes_getElem]
  have e1 : (a + ((k : ℝ) + 1) * ((b - a) / m) - (a + k * ((b - a) / m))) / 2 = (b - a) / (2 * m) := by
    rw [show a + ((k : ℝ) + 1) * ((b - a) / m) - (a + k * ((b - a) / m)) = (b - a) / m by ring,
      div_div, mul_comm]
  have e2 : (a + k * ((b - a) / m) + (a + ((k : ℝ) + 1) * ((b - a) / m))) / 2 =
      a + k * ((b - a) / m) + (b - a) / (2 * m) := by
    rw [← e1]; ring
  rw [e1, e2]

/-- **Rounding error of `composite`** against the composite rule with the real rule data
`Rule.toReal r`. Let `â = toReal a ≤ b̂ = toReal b`, `H = b̂ - â`, `A = |â| + |b̂|`,
`W = Σ |toReal r.weights[i]|` and `Ex = evalErr u η m A H`. If `0 < m`, the real nodes lie in
`[-1, 1]`, `20 u < 1`, `η ≤ u`, `γ_{n-1}` and `γ_{m-1}` are valid, `f` is within `εf` of `g` at
finite points with finite values, `|g| ≤ G` on `[â, b̂]`, `|g y - g x| ≤ L |y - x|` (`L ≥ 0`)
whenever `x ∈ [â, b̂]` and `|y - x| ≤ Ex`, and `b - a`, `(m : R)`, `2`, for every panel `k < m` the
sum and difference of its computed endpoints and its evaluation points, and the result are
finite, then the computed
value is within `compositeRoundingErr u η n m W εf L A H G` of
`Impl.Quad.Rule.composite (Rule.toReal r) m g â b̂`. The outer loop is the sequential loop of
`composite` (`γ_{m-1}`).
Proof: routine (`Rule.composite_eq_foldl`, `Rule.apply_rounding_le`,
`Rule.compositeEvalPoint_error_le`, `compositeHalf_error_le`,
`Rounding.foldl_zero_add_error_le_of_approx`, `Rule.composite_toReal_eq`). -/
theorem Rule.composite_rounding_le {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R) (g : ℝ → ℝ)
    (a b : R) {εf L G : ℝ} (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hnode : ∀ i : Fin n, ToReal.toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hγn : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hγm : Rounding.GammaValid (unitRoundoff R) (m - 1)) (hL0 : 0 ≤ L)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |ToReal.toReal (f x) - g (ToReal.toReal x)| ≤ εf)
    (hG : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |g x| ≤ G)
    (hLip : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), ∀ y : ℝ,
      |y - x| ≤ evalErr (unitRoundoff R) (underflowBound R) m
        (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a) →
      |g y - g x| ≤ L * |y - x|)
    (hd : ROps.IsFinite (b - a)) (hM : ROps.IsFinite (m : R)) (h2 : ROps.IsFinite (2 : R))
    (hsum : ∀ k < m, ROps.IsFinite (panelLeft m a b k + panelRight m a b k))
    (hdiff : ∀ k < m, ROps.IsFinite (panelRight m a b k - panelLeft m a b k))
    (hev : ∀ k < m, ∀ i : Fin n,
      ROps.IsFinite (Rule.evalPoint r (panelLeft m a b k) (panelRight m a b k) i))
    (hfin : ROps.IsFinite (Impl.Quad.Rule.composite r m f a b)) :
    |ToReal.toReal (Impl.Quad.Rule.composite r m f a b) -
        Impl.Quad.Rule.composite (Rule.toReal r) m g (ToReal.toReal a) (ToReal.toReal b)| ≤
      compositeRoundingErr (unitRoundoff R) (underflowBound R) n m
        (∑ i : Fin n, |ToReal.toReal r.weights[i]|) εf L (|ToReal.toReal a| + |ToReal.toReal b|)
        (ToReal.toReal b - ToReal.toReal a) G := by
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  set u := unitRoundoff R with hu_def
  set η := underflowBound R with hη_def
  set ah := ToReal.toReal a with hah
  set bh := ToReal.toReal b with hbh
  set H := bh - ah with hH_def
  set A := |ah| + |bh| with hA_def
  set W := ∑ i : Fin n, |ToReal.toReal r.weights[i]| with hW
  set Ex := evalErr u η m A H with hEx
  set Eh := halfWidthErr u η m A H with hEh
  set ρ := H / (2 * m) with hρ_def
  set Ep := compositePanelErr u η n m W εf L A H G with hEp
  have hH : 0 ≤ H := by rw [hH_def]; linarith
  have hρ : 0 ≤ ρ := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the exact points
  have hpt : ∀ k < m, ∀ i : Fin n,
      ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i] ∈ Set.Icc ah bh := by
    intro k hk i
    have := compositePoint_mem (a := ah) hm hk hH (hnode i)
    rwa [show ah + H = bh by rw [hH_def]; ring] at this
  -- each panel
  have hpanel : ∀ k ∈ List.range m,
      ROps.IsFinite (Impl.Quad.Rule.apply r f (panelLeft m a b k) (panelRight m a b k)) →
      |ToReal.toReal (Impl.Quad.Rule.apply r f (panelLeft m a b k) (panelRight m a b k)) -
        ρ * ∑ i : Fin n, ToReal.toReal r.weights[i] *
          g (ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i])| ≤ Ep := by
    intro k hk hfk
    have hk : k < m := List.mem_range.mp hk
    obtain ⟨hL, hRf⟩ := LawfulRoundingROps.isFinite_add (hsum k hk)
    have hfk' := hfk
    rw [Rule.apply_eq_foldl] at hfk'
    obtain ⟨hhalf, _⟩ := LawfulRoundingROps.isFinite_mul hfk'
    have hEh' := compositeHalf_error_le m a b k hk hγ hηu hm hab hd hM h2 (hdiff k hk) hhalf hL hRf
    have hEx' : ∀ i : Fin n, |ToReal.toReal (Rule.evalPoint r (panelLeft m a b k)
        (panelRight m a b k) i) - ((ah + k * (H / m) + ρ) + ρ * ToReal.toReal r.nodes[i])| ≤ Ex := by
      intro i
      have := Rule.compositeEvalPoint_error_le r m a b k i hk hγ hηu hm hab hd hM h2
        (abs_le.mpr (hnode i)) (hsum k hk) (hdiff k hk) (hev k hk i)
      have e : ah + k * (H / m) + H / m / 2 * (1 + ToReal.toReal r.nodes[i]) =
          ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i] := by
        rw [hρ_def]; ring
      rw [e] at this
      exact this
    have hLip' : ∀ (i : Fin n) (y : ℝ), |y - (ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i])| ≤ Ex →
        |g y - g (ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i])| ≤
          L * |y - (ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i])| := by
      intro i y hy
      exact hLip _ (hpt k hk i) y hy
    have := Rule.apply_rounding_le r f g (panelLeft m a b k) (panelRight m a b k)
      (μ := ah + k * (H / m) + ρ) (ρ := ρ) hρ hL0 hγn hEh' hEx' hf hLip'
      (fun i => hG _ (hpt k hk i)) (hev k hk) hfk
    exact this
  -- the outer loop
  have hfin' := hfin
  rw [Rule.composite_eq_foldl] at hfin'
  have hloop := Rounding.foldl_zero_add_error_le_of_approx hR (List.range m)
    (fun k => Impl.Quad.Rule.apply r f (panelLeft m a b k) (panelRight m a b k))
    (fun k : ℕ => ρ * ∑ i : Fin n, ToReal.toReal r.weights[i] *
      g (ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i]))
    (fun _ => Ep) hpanel hfin' (by simpa using hγm)
  rw [List.length_range] at hloop
  rw [Rule.composite_eq_foldl, Rule.composite_toReal_eq]
  refine hloop.trans ?_
  -- the constant
  have hP : ∀ k ∈ List.range m, |ρ * ∑ i : Fin n, ToReal.toReal r.weights[i] *
      g (ah + k * (H / m) + ρ + ρ * ToReal.toReal r.nodes[i])| + Ep ≤ ρ * (W * G) + Ep := by
    intro k hk
    have hk : k < m := List.mem_range.mp hk
    rw [abs_mul, abs_of_nonneg hρ]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hW, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _ (hpt k hk i)) (abs_nonneg _)
  have hS := List.sum_le_length_nsmul _ _ (by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hP k hk)
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at hS
  have hε : ((List.range m).map fun _ => Ep).sum = m * Ep := by simp
  rw [hε]
  have hmρ : (m : ℝ) * (ρ * (W * G) + Ep) = H * W * G / 2 + m * Ep := by
    rw [hρ_def]; field_simp
  have hg := Rounding.gamma_nonneg hu hγm
  unfold compositeRoundingErr
  rw [← hEp]
  have := mul_le_mul_of_nonneg_left hS hg
  rw [hmρ] at this
  linarith

/-- `Rule.composite_rounding_le` with the grid finiteness hypotheses collected in one conjunction
(the predicate `Rule.CompositeFinite` of the public layer, unfolded).
Proof: routine (`Rule.composite_rounding_le`). -/
theorem Rule.composite_rounding_le_of_grid {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R)
    (g : ℝ → ℝ) (a b : R) {εf L G : ℝ} (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hnode : ∀ i : Fin n, ToReal.toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hγn : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hγm : Rounding.GammaValid (unitRoundoff R) (m - 1)) (hL0 : 0 ≤ L)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |ToReal.toReal (f x) - g (ToReal.toReal x)| ≤ εf)
    (hG : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |g x| ≤ G)
    (hLip : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), ∀ y : ℝ,
      |y - x| ≤ evalErr (unitRoundoff R) (underflowBound R) m
        (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a) →
      |g y - g x| ≤ L * |y - x|)
    (hgrid : ROps.IsFinite (b - a) ∧ ROps.IsFinite (m : R) ∧ ROps.IsFinite (2 : R) ∧
      ∀ k < m, ROps.IsFinite (panelLeft m a b k + panelRight m a b k) ∧
        ROps.IsFinite (panelRight m a b k - panelLeft m a b k) ∧
        ∀ i : Fin n, ROps.IsFinite (Rule.evalPoint r (panelLeft m a b k) (panelRight m a b k) i))
    (hfin : ROps.IsFinite (Impl.Quad.Rule.composite r m f a b)) :
    |ToReal.toReal (Impl.Quad.Rule.composite r m f a b) -
        Impl.Quad.Rule.composite (Rule.toReal r) m g (ToReal.toReal a) (ToReal.toReal b)| ≤
      compositeRoundingErr (unitRoundoff R) (underflowBound R) n m
        (∑ i : Fin n, |ToReal.toReal r.weights[i]|) εf L (|ToReal.toReal a| + |ToReal.toReal b|)
        (ToReal.toReal b - ToReal.toReal a) G :=
  Rule.composite_rounding_le r m f g a b hm hab hnode hγ hηu hγn hγm hL0 hf hG hLip hgrid.1
    hgrid.2.1 hgrid.2.2.1 (fun k hk => (hgrid.2.2.2 k hk).1) (fun k hk => (hgrid.2.2.2 k hk).2.1)
    (fun k hk => (hgrid.2.2.2 k hk).2.2) hfin

/-- **Exact arithmetic.** If `u = η = 0`, `f` computes `g` exactly at finite points with finite
values, `g` is bounded on `[â, b̂]`, and the grid and the result are finite, then the computed
composite value is exactly the composite rule with the real rule data applied to `g`:
`CompositeSpec` at `u = η = εf = 0`. The Lipschitz constant is not needed (the evaluation points are
exact, so `Ex = 0`); the bound `G` on `g` cannot be dropped, since the hypotheses of the rounding
bound ask for it, but it does not enter the result.
Proof: routine (`Rule.composite_rounding_le_of_grid`, `compositeRoundingErr_eq_zero`). -/
theorem Rule.composite_rounding_eq_of_exact {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R)
    (g : ℝ → ℝ) (a b : R) (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hnode : ∀ i : Fin n, ToReal.toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hu : unitRoundoff R = 0) (hη : underflowBound R = 0)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      ToReal.toReal (f x) = g (ToReal.toReal x))
    (hG : ∃ G, ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |g x| ≤ G)
    (hgrid : ROps.IsFinite (b - a) ∧ ROps.IsFinite (m : R) ∧ ROps.IsFinite (2 : R) ∧
      ∀ k < m, ROps.IsFinite (panelLeft m a b k + panelRight m a b k) ∧
        ROps.IsFinite (panelRight m a b k - panelLeft m a b k) ∧
        ∀ i : Fin n, ROps.IsFinite (Rule.evalPoint r (panelLeft m a b k) (panelRight m a b k) i))
    (hfin : ROps.IsFinite (Impl.Quad.Rule.composite r m f a b)) :
    ToReal.toReal (Impl.Quad.Rule.composite r m f a b) =
      Impl.Quad.Rule.composite (Rule.toReal r) m g (ToReal.toReal a) (ToReal.toReal b) := by
  obtain ⟨G, hG⟩ := hG
  have hγ : ∀ k : ℕ, Rounding.GammaValid (unitRoundoff R) k := fun k => by
    simp [Rounding.GammaValid, hu]
  have h := Rule.composite_rounding_le_of_grid r m f g a b (εf := 0) (L := 0) (G := G) hm hab
    hnode (hγ 20) (by rw [hu, hη]) (hγ _) (hγ _) le_rfl
    (fun x hx hfx => by rw [hf x hx hfx]; simp) hG
    (fun x _ y hy => by
      rw [hu, hη, evalErr_zero] at hy
      have : y = x := by
        have := abs_nonpos_iff.mp hy
        linarith
      subst this; simp) hgrid hfin
  rw [hu, hη, compositeRoundingErr_eq_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **Headline**: the computed composite value against `∫ x in â..b̂, g x`. Let `r₀` be an exact rule
(exact to degree `d`, nodes in `[-1, 1]`) with `|toReal r.nodes[i] - r₀.nodes[i]| ≤ δ` and the same
for the weights, `g ∈ C^{d+1}[â, b̂]` with `|g^{(d+1)}| ≤ M` there, and the hypotheses of
`Rule.composite_rounding_le`, with the Lipschitz bound on the interval `[â - Ex, b̂ + Ex]`. The error
is at most the convergence term of `r₀` (`Rule.composite_error_le`), plus the rule-data term
(`Rule.composite_perturb_le` for `Rule.toReal r` against `r₀`), plus the rounding term
(`Rule.composite_rounding_le`). It does not use the unproved `Proof: hard` Theory theorem of `Theory/Gauss.lean`.
Proof: routine (the triangle inequality through `composite (Rule.toReal r) m g â b̂` and
`composite r₀ m g â b̂`). -/
theorem Rule.composite_rounding_integral_le {n d : ℕ} (r : Rule R n) (r₀ : Rule ℝ n) (m : ℕ)
    (f : R → R) (g : ℝ → ℝ) (a b : R) {εf L G M δ : ℝ}
    (hr : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      Impl.Quad.Rule.apply r₀ p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x)
    (hnode₀ : ∀ i : Fin n, r₀.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hδx : ∀ i : Fin n, |ToReal.toReal r.nodes[i] - r₀.nodes[i]| ≤ δ)
    (hδw : ∀ i : Fin n, |ToReal.toReal r.weights[i] - r₀.weights[i]| ≤ δ)
    (hgd : ContDiffOn ℝ (d + 1) g (Set.Icc (ToReal.toReal a) (ToReal.toReal b)))
    (hM : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |iteratedDeriv (d + 1) g x| ≤ M)
    (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hnode : ∀ i : Fin n, ToReal.toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hγn : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hγm : Rounding.GammaValid (unitRoundoff R) (m - 1)) (hL0 : 0 ≤ L)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |ToReal.toReal (f x) - g (ToReal.toReal x)| ≤ εf)
    (hG : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |g x| ≤ G)
    (hLip : ∀ x ∈ Set.Icc
        (ToReal.toReal a - evalErr (unitRoundoff R) (underflowBound R) m
          (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a))
        (ToReal.toReal b + evalErr (unitRoundoff R) (underflowBound R) m
          (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a)),
      ∀ y ∈ Set.Icc
        (ToReal.toReal a - evalErr (unitRoundoff R) (underflowBound R) m
          (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a))
        (ToReal.toReal b + evalErr (unitRoundoff R) (underflowBound R) m
          (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a)),
      |g x - g y| ≤ L * |x - y|)
    (hgrid : ROps.IsFinite (b - a) ∧ ROps.IsFinite (m : R) ∧ ROps.IsFinite (2 : R) ∧
      ∀ k < m, ROps.IsFinite (panelLeft m a b k + panelRight m a b k) ∧
        ROps.IsFinite (panelRight m a b k - panelLeft m a b k) ∧
        ∀ i : Fin n, ROps.IsFinite (Rule.evalPoint r (panelLeft m a b k) (panelRight m a b k) i))
    (hfin : ROps.IsFinite (Impl.Quad.Rule.composite r m f a b)) :
    |ToReal.toReal (Impl.Quad.Rule.composite r m f a b) - ∫ x in ToReal.toReal a..ToReal.toReal b, g x| ≤
      ((∑ i : Fin n, |r₀.weights[i]|) / 2 + 1) / d.factorial * (ToReal.toReal b - ToReal.toReal a) *
          ((ToReal.toReal b - ToReal.toReal a) / m) ^ (d + 1) * M +
        (ToReal.toReal b - ToReal.toReal a) / 2 *
          (n * G + (∑ i : Fin n, |ToReal.toReal r.weights[i]|) * L *
            (((ToReal.toReal b - ToReal.toReal a) / m) / 2)) * δ +
        compositeRoundingErr (unitRoundoff R) (underflowBound R) n m
          (∑ i : Fin n, |ToReal.toReal r.weights[i]|) εf L (|ToReal.toReal a| + |ToReal.toReal b|)
          (ToReal.toReal b - ToReal.toReal a) G := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hH : 0 ≤ ToReal.toReal b - ToReal.toReal a := by linarith
  have hEx0 := evalErr_nonneg (u := unitRoundoff R) (η := underflowBound R) m hu hη hγ
    (A := |ToReal.toReal a| + |ToReal.toReal b|) (by positivity) hH
  set Ex := evalErr (unitRoundoff R) (underflowBound R) m
    (|ToReal.toReal a| + |ToReal.toReal b|) (ToReal.toReal b - ToReal.toReal a) with hEx
  have hsub : Set.Icc (ToReal.toReal a) (ToReal.toReal b) ⊆
      Set.Icc (ToReal.toReal a - Ex) (ToReal.toReal b + Ex) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hround := Rule.composite_rounding_le_of_grid r m f g a b hm hab hnode hγ hηu hγn hγm hL0 hf
    hG (fun x hx y hy => by
      obtain ⟨hy1, hy2⟩ := abs_le.mp hy
      exact hLip y ⟨by linarith [hx.1], by linarith [hx.2]⟩ x (hsub hx)) hgrid hfin
  have hperturb := SciLean.Spec.Quad.Rule.composite_perturb_le (Y := ℝ) (Rule.toReal r) r₀
    (fun i => by rw [Rule.toReal_nodes_getElem]; exact hnode i) hnode₀ δ
    (fun i => by rw [Rule.toReal_nodes_getElem]; exact hδx i)
    (fun i => by rw [Rule.toReal_weights_getElem]; exact hδw i) m g (ToReal.toReal a)
    (ToReal.toReal b) hab G L (fun y hy => by rw [Real.norm_eq_abs]; exact hG y hy)
    (fun y hy y' hy' => by rw [Real.norm_eq_abs]; exact hLip y (hsub hy) y' (hsub hy'))
  have hconv := SciLean.Spec.Quad.Rule.composite_error_le (Y := ℝ) r₀ hr hnode₀ m hm g (ToReal.toReal a)
    (ToReal.toReal b) hab hgd M (fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx)
  rw [Real.norm_eq_abs] at hperturb hconv
  simp only [Rule.toReal_weights_getElem] at hperturb
  have h1 := abs_sub_le (ToReal.toReal (Impl.Quad.Rule.composite r m f a b))
    (Impl.Quad.Rule.composite (Rule.toReal r) m g (ToReal.toReal a) (ToReal.toReal b))
    (∫ x in ToReal.toReal a..ToReal.toReal b, g x)
  have h2 := abs_sub_le (Impl.Quad.Rule.composite (Rule.toReal r) m g (ToReal.toReal a)
    (ToReal.toReal b)) (Impl.Quad.Rule.composite r₀ m g (ToReal.toReal a) (ToReal.toReal b))
    (∫ x in ToReal.toReal a..ToReal.toReal b, g x)
  linarith

end Rounding

end Generic

end SciLean.Spec.Quad
