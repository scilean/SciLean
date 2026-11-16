module

public import SciLeanExamples.Schrodinger.Internal.Spec.DiscreteGroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.InverseIteration
public import SciLeanExamples.Schrodinger.Internal.Theory.Bounds

/-!
# Schrödinger example: the iteration bound

The energy of the computed iterate after `k` steps exceeds the lowest discrete energy `E₀` by at
most a constant times `q ^ (2 * k - 1)`, with `q < 1` set by the gap above `E₀`.

* `energy_iterate_sub_le`: the bound on a fixed grid, for a discrete ground state whose entries
  are at least `m > 0`.
* `exists_energy_iterate_le`: a bound with a constant and a rate that do not depend on the grid,
  for all fine enough grids.

Helpers: `exists_minEntry_eq` (the least entry is attained) and `minEntry_le_of_eigen` (the
eigenvalue of a normalized eigenvector of `H` is at least the least node value of `V`).
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy)
open SciLean.Theory.Examples.Schrodinger (IsPosGroundState discreteH sum_mul_discreteH_comm
  mul_sum_sq_le_sum_mul_discreteH add_mul_sum_sq_le_of_orthogonal inverseIteration_excess_mul_le
  exists_forall_le_of_periodic)

section

variable {n : ℕ}

/-- The least entry of a nonempty vector is one of its entries. -/
theorem exists_minEntry_eq (x : ℝ^[n]) (hn : 0 < n) : ∃ i : Fin n, minEntry x = x[i] := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    obtain ⟨i, hi⟩ := Tensor.exists_toReal_maxEntry_eq
      (Tensor.ofFn fun j : Fin (m + 1) => - x[j] : ℝ^[m + 1])
      (fun _ => SciLean.Spec.LinearAlgebra.isFinite_real _)
    have hi' : maxEntry (Tensor.ofFn fun j : Fin (m + 1) => - x[j] : ℝ^[m + 1]) = -x[i] := by
      have : Tensor.maxEntry (Tensor.ofFn fun j : Fin (m + 1) => - x[j] : ℝ^[m + 1]) =
          (Tensor.ofFn fun j : Fin (m + 1) => - x[j] : ℝ^[m + 1])[i] := hi
      rw [Tensor.getElem_ofFn] at this
      exact this
    refine ⟨i, ?_⟩
    unfold minEntry
    rw [hi', neg_neg]

/-- The eigenvalue `E₀` of a normalized eigenvector of `H` is at least the least node value of
the potential, `minEntry (nodeValues V L n)`: the kinetic term is nonnegative. -/
theorem minEntry_le_of_eigen (V : ℝ → ℝ) {L : ℝ} (hn : 0 < n) {E₀ : ℝ} (φ : ℝ^[n])
    (hnorm : L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 = 1)
    (heig : ∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i] = E₀ * φ[i]) :
    minEntry (nodeValues V L n) ≤ E₀ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hE := energy_eq_of_eigen V φ hnorm heig
  rw [energy_eq_sum] at hE
  simp only [applyH_getElem_eq_discreteH] at hE
  have hlow := mul_sum_sq_le_sum_mul_discreteH (L / (n : ℝ))
    (fun j : Fin n => (nodeValues V L n)[j]) (fun j : Fin n => φ[j])
    (c := minEntry (nodeValues V L n)) (fun i => minEntry_le _ i)
  have hS : 0 ≤ L / (n : ℝ) := by
    by_contra hneg
    push Not at hneg
    have : L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  have := mul_le_mul_of_nonneg_left hlow hS
  calc minEntry (nodeValues V L n)
      = minEntry (nodeValues V L n) * (L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2) := by
        rw [hnorm, mul_one]
    _ = L / (n : ℝ) * (minEntry (nodeValues V L n) * ∑ i : Fin n, φ[i] ^ 2) := by ring
    _ ≤ E₀ := by rw [← hE]; exact this

/-- The iteration bound on a fixed grid. Let `φ` be a normalized eigenvector of `H` with eigenvalue
`E₀` whose entries are at least `m > 0` (a discrete ground state, as produced by
`exists_discreteGroundState`). With `a = E₀ - σ`, `σ = minEntry (nodeValues V L n) - 1` the shift
of `iterate`, and the gap `g = m ^ 2 / (2 * L)`, the iterate after `k ≥ 1` steps satisfies
$$R - E_0 ≤ \frac{a}{L m^2} \left(\frac{a}{a + g}\right)^{2k-1},$$
where `R` is its energy. -/
-- Proof: the iterate is a positive multiple of the exact inverse iteration `exactStep` applied to
-- the constant vector; apply `inverseIteration_excess_mul_le` with the gap of
-- `add_mul_sum_sq_le_of_orthogonal`. For the constant start, `∑ v₀² = n`, `∑ φ² = n / L` and
-- `∑ v₀ φ ≥ n m`.
theorem energy_iterate_sub_le (V : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (hn : 0 < n) {E₀ m : ℝ}
    (φ : ℝ^[n]) (hnorm : L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 = 1)
    (heig : ∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i] = E₀ * φ[i])
    (hm : 0 < m) (hmφ : ∀ i : Fin n, m ≤ φ[i]) {k : ℕ} (hk : 1 ≤ k) :
    energy V L (iterate V L n k) - E₀ ≤
      (E₀ - (minEntry (nodeValues V L n) - 1)) / (L * m ^ 2) *
        ((E₀ - (minEntry (nodeValues V L n) - 1)) /
          (E₀ - (minEntry (nodeValues V L n) - 1) + m ^ 2 / (2 * L))) ^ (2 * k - 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := L / (n : ℝ) with hh_def
  have hh : 0 < h := div_pos hL hn'
  set Vx : ℝ^[n] := nodeValues V L n with hVx
  set σ : ℝ := minEntry Vx - 1 with hσ_def
  set a : ℝ := E₀ - σ with ha_def
  set g : ℝ := m ^ 2 / (2 * L) with hg_def
  set A := discreteH h (fun j : Fin n => Vx[j]) with hA_def
  set φ' : Fin n → ℝ := fun j => φ[j] with hφ'_def
  have hσE : σ < E₀ := by
    have := minEntry_le_of_eigen V hn φ hnorm heig
    rw [hσ_def]
    linarith
  have ha : 0 < a := by rw [ha_def]; linarith
  have hg : 0 < g := by positivity
  -- the eigenvector and its norm
  have hφE : A φ' = E₀ • φ' := by
    funext i
    rw [hA_def, hφ'_def, ← applyH_getElem_eq_discreteH, heig]
    rfl
  have hS : ∑ i, φ' i ^ 2 = n / L := by
    have : h * ∑ i, φ' i ^ 2 = 1 := hnorm
    rw [hh_def] at this
    field_simp at this ⊢
    linarith
  have hS0 : 0 < ∑ i, φ' i ^ 2 := by rw [hS]; positivity
  -- the gap
  have hgap : ∀ r : Fin n → ℝ, ∑ i, r i * φ' i = 0 →
      (E₀ + g) * ∑ i, r i ^ 2 ≤ ∑ i, r i * A r i := by
    intro r hr
    have := add_mul_sum_sq_le_of_orthogonal h hh.ne' (fun j : Fin n => Vx[j]) φ' E₀ m hφE hm
      hmφ r hr
    have e : 2 * h ^ 2 * n * ∑ i, φ' i ^ 2 = 2 * L := by
      rw [hS, hh_def]
      field_simp
    rw [e] at this
    exact this
  -- the exact inverse iteration
  set one : ℝ^[n] := Tensor.ofFn fun _ : Fin n => (1 : ℝ) with hone
  set v : ℕ → Fin n → ℝ := fun j i => (Nat.iterate (exactStep V L) j one)[i] with hv_def
  have hv : ∀ j, A (v (j + 1)) - σ • v (j + 1) = v j := fun j => by
    funext i
    have := exactStep_spec_discreteH V L (Nat.iterate (exactStep V L) j one) i
    simp only [hv_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.iterate_succ_apply']
    exact this
  have hmain := inverseIteration_excess_mul_le A (sum_mul_discreteH_comm h _) φ' E₀ hφE hS0
    σ g hσE hg hgap v hv k hk
  -- the energy of the iterate
  have hR : energy V L (iterate V L n k) * ∑ i, v k i ^ 2 = ∑ i, v k i * A (v k) i := by
    have := energy_iterate_mul_eq V L k hL hn
    simp only [applyH_getElem_eq_discreteH] at this
    exact this
  have hSk : 0 < ∑ i, v k i ^ 2 := by
    obtain ⟨c, -, hc⟩ := iterate_eq_smul V L k hL hn
    have hg1 := (iterate_good V L hL hn k).2
    rw [hc] at hg1
    simp only [smul_getElem, mul_pow, ← Finset.mul_sum] at hg1
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h0 => ?_
    have : ∑ i : Fin n, (Nat.iterate (exactStep V L) k one)[i] ^ 2 = 0 := h0.symm
    rw [this] at hg1
    simp at hg1
  -- the constant start
  have hv0 : ∀ i, v 0 i = 1 := fun i => by
    simp only [hv_def, Function.iterate_zero, id_eq, hone, Tensor.getElem_ofFn]
  have hsum0 : ∑ i, v 0 i ^ 2 = n := by simp [hv0]
  have hover : (n : ℝ) * m ≤ ∑ i, v 0 i * φ' i := by
    simp only [hv0, one_mul]
    calc (n : ℝ) * m = ∑ _i : Fin n, m := by simp
      _ ≤ ∑ i, φ' i := Finset.sum_le_sum fun i _ => hmφ i
  rw [← hR, hsum0, hS] at hmain
  set R := energy V L (iterate V L n k)
  set q := (a / (a + g)) ^ (2 * k - 1) with hq
  set Sk := ∑ i, v k i ^ 2
  set B := ∑ i, v 0 i * φ' i
  have hq0 : 0 ≤ q := by positivity
  -- divide by `Sk`
  have h1 : (R - E₀) * B ^ 2 ≤ a * q * n * (n / L) := by
    have e : (R * Sk - E₀ * Sk) * B ^ 2 = ((R - E₀) * B ^ 2) * Sk := by ring
    rw [e] at hmain
    exact le_of_mul_le_mul_right hmain hSk
  have htarget0 : 0 ≤ a / (L * m ^ 2) * q := by positivity
  show R - E₀ ≤ a / (L * m ^ 2) * q
  rcases le_or_gt (R - E₀) 0 with hneg | hpos
  · linarith
  · have hnm : 0 < (n : ℝ) * m := by positivity
    have hB : ((n : ℝ) * m) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hnm.le hover 2
    have h2 : (R - E₀) * ((n : ℝ) * m) ^ 2 ≤ a * q * n * (n / L) :=
      (mul_le_mul_of_nonneg_left hB hpos.le).trans h1
    have e : a * q * n * (n / L) = (a / (L * m ^ 2) * q) * ((n : ℝ) * m) ^ 2 := by
      field_simp
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)

end

section

variable {V ρ : ℝ → ℝ} {L c₀ M : ℝ}

/-- The uniform iteration bound: for a continuous `L`-periodic potential `V` with a positive
ground state `ρ ≥ c₀ > 0` whose fourth derivative is bounded by `M`, there are a constant `C'`,
a rate `0 < q < 1` and a grid size `n₀` such that on every grid with `n ≥ n₀` nodes the iterate
after `k ≥ 1` steps has energy at most
$$E + \frac{(L/n)^2 M}{24 c_0} + C' q^{2k-1},$$
where `E` is the ground-state energy `groundEnergy V L`. -/
-- Proof: for `n ≥ n₀` the discrete ground state has entries at least `c₀ / 2`, so
-- `energy_iterate_sub_le` applies with `m = c₀ / 2`; `a = E₀ - σ` lies in `[1, A]` uniformly in
-- `n`, and the bound of `energy_iterate_sub_le` is monotone in `a`.
theorem exists_energy_iterate_le (hV : Continuous V) (hVL : Function.Periodic V L)
    (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x)
    (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M) :
    ∃ (C' q : ℝ) (n₀ : ℕ), 0 < q ∧ q < 1 ∧ ∀ n k : ℕ, n₀ ≤ n → 1 ≤ k →
      energy V L (iterate V L n k) ≤
        groundEnergy V L + (L / n) ^ 2 * M / (24 * c₀) + C' * q ^ (2 * k - 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_half_le_discreteGroundState hρ hL hc₀ hρc₀ hM
  obtain ⟨x₀, hx₀⟩ := exists_forall_le_of_periodic hV hVL hL
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set m : ℝ := c₀ / 2 with hm_def
  have hm : 0 < m := half_pos hc₀
  set g : ℝ := m ^ 2 / (2 * L) with hg_def
  have hg : 0 < g := by positivity
  set A : ℝ := max 1 (groundEnergy V L + L ^ 2 * M / (24 * c₀) - V x₀ + 1) with hA_def
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨A / (L * m ^ 2), A / (A + g), n₀, by positivity, ?_, fun n k hn hk => ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨hn0, hhalf⟩ := hn₀ n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  obtain ⟨E₀, φ, hpos, hnorm, heig, hlow⟩ := exists_discreteGroundState V hL hn0
  have hmφ := hhalf E₀ φ hpos hnorm heig hlow
  have hbound := energy_iterate_sub_le V hL hn0 φ hnorm heig hm hmφ hk
  set a : ℝ := E₀ - (minEntry (nodeValues V L n) - 1) with ha_def
  -- `1 ≤ a ≤ A`
  have ha1 : 1 ≤ a := by
    have := minEntry_le_of_eigen V hn0 φ hnorm heig
    linarith
  have hup := le_groundEnergy_add hρ hL hn0 hc₀ hρc₀ hM E₀ hlow
  have hτ : (L / (n : ℝ)) ^ 2 * M / (24 * c₀) ≤ L ^ 2 * M / (24 * c₀) := by
    have h1 : L / (n : ℝ) ≤ L := div_le_self hL.le hn'
    have h2 : (L / (n : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have : (L / (n : ℝ)) ^ 2 * M ≤ L ^ 2 * M := mul_le_mul_of_nonneg_right h2 hM0
    exact div_le_div_of_nonneg_right this (by positivity)
  have hmin : V x₀ ≤ minEntry (nodeValues V L n) := by
    obtain ⟨i, hi⟩ := exists_minEntry_eq (nodeValues V L n) hn0
    rw [hi, nodeValues_getElem]
    exact hx₀ _
  have haA : a ≤ A := by
    refine le_trans ?_ (le_max_right _ _)
    rw [ha_def]
    linarith
  -- monotonicity in `a`
  have hqa : a / (a + g) ≤ A / (A + g) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpow : (a / (a + g)) ^ (2 * k - 1) ≤ (A / (A + g)) ^ (2 * k - 1) :=
    pow_le_pow_left₀ (by positivity) hqa _
  have hC : a / (L * m ^ 2) ≤ A / (L * m ^ 2) :=
    div_le_div_of_nonneg_right haA (by positivity)
  have hfin : a / (L * m ^ 2) * (a / (a + g)) ^ (2 * k - 1) ≤
      A / (L * m ^ 2) * (A / (A + g)) ^ (2 * k - 1) :=
    mul_le_mul hC hpow (by positivity) (by positivity)
  have : energy V L (iterate V L n k) - E₀ ≤ A / (L * m ^ 2) * (A / (A + g)) ^ (2 * k - 1) :=
    hbound.trans hfin
  linarith

end

end SciLean.Spec.Examples.Schrodinger
