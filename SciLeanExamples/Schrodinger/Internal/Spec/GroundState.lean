module

public import SciLeanExamples.Schrodinger

/-!
# Schrödinger example: what `groundState` returns at `ℝ`

For `0 < L` and every `n ≥ 3`, number of iterations and tolerance, with no hypothesis on `V`:
the entries of the state are positive (`groundState_state_pos`), the state is normalized to
`h * ∑ i, u[i] ^ 2 = 1` (`groundState_normalized`), and `energy` and `energyError` are the
expressions of the discrete problem evaluated on the returned state
(`groundState_energy_eq`, `groundState_energyError_eq`). `GroundState.expect_eq` is the formula of
the expectation value.

Positivity is a loop invariant. The constant vector is positive. A solution of
`(H - σ) y = u` with `u > 0` is positive: at the node where `y` is least, the off-diagonal terms
only help, and the row sum of `H - σ` is `V xᵢ - σ ≥ 1`. The normalization keeps the sign.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger

/-! ### Entries of the building blocks -/

section Entries

variable {n : ℕ}

theorem nodeValues_getElem (f : ℝ → ℝ) (L : ℝ) (i : Fin n) :
    (nodeValues f L n)[i] = f ((i.1 : ℝ) * L / (n : ℝ)) := by
  unfold nodeValues
  rw [Tensor.getElem_ofFn]

theorem inner_eq_sum (u v : ℝ^[n]) : Inner.inner ℝ u v = ∑ i : Fin n, u[i] * v[i] := by
  rw [Tensor.inner_eq_sum_star]
  simp

theorem smul_getElem (a : ℝ) (u : ℝ^[n]) (i : Fin n) : (a • u)[i] = a * u[i] := by
  rw [Tensor.getElem_smul]
  rfl

theorem hadamard_getElem (a b : ℝ^[n]) (i : Fin n) : (hadamard a b)[i] = a[i] * b[i] := by
  unfold hadamard
  rw [Tensor.getElem_ofFn]

theorem applyH_getElem (Vx : ℝ^[n]) (h : ℝ) (u : ℝ^[n]) (i : Fin n) :
    (applyH Vx h u)[i] = -(FinDiff.laplacian1D .periodic h u)[i] / 2 + Vx[i] * u[i] := by
  unfold applyH
  rw [Tensor.getElem_add, smul_getElem, hadamard_getElem]
  ring

end Entries

/-! ### Maximum and minimum entries -/

section MaxMin

variable {n : ℕ}

theorem le_maxEntry (x : ℝ^[n]) (i : Fin n) : x[i] ≤ maxEntry x := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact Tensor.toReal_le_toReal_maxEntry x (fun _ => SciLean.Spec.LinearAlgebra.isFinite_real _) i

theorem exists_maxEntry_eq (x : ℝ^[n]) (hn : 0 < n) : ∃ i : Fin n, maxEntry x = x[i] := by
  cases n with
  | zero => omega
  | succ m => exact Tensor.exists_toReal_maxEntry_eq x (fun _ => SciLean.Spec.LinearAlgebra.isFinite_real _)

theorem minEntry_le (x : ℝ^[n]) (i : Fin n) : minEntry x ≤ x[i] := by
  have := le_maxEntry (Tensor.ofFn fun j : Fin n => - x[j] : ℝ^[n]) i
  rw [Tensor.getElem_ofFn] at this
  unfold minEntry
  linarith

theorem exists_minEntry_eq (x : ℝ^[n]) (hn : 0 < n) : ∃ i : Fin n, minEntry x = x[i] := by
  obtain ⟨i, hi⟩ := exists_maxEntry_eq (Tensor.ofFn fun j : Fin n => - x[j] : ℝ^[n]) hn
  refine ⟨i, ?_⟩
  rw [Tensor.getElem_ofFn] at hi
  unfold minEntry
  rw [hi]
  ring

theorem maxAbsEntry_eq_iSup (x : ℝ^[n]) (hn : 0 < n) : maxAbsEntry x = ⨆ i : Fin n, |x[i]| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hge : ∀ i : Fin n, |x[i]| ≤ maxAbsEntry x := fun i => by
    have := le_maxEntry (Tensor.ofFn fun j : Fin n => ROps.abs x[j] : ℝ^[n]) i
    rw [Tensor.getElem_ofFn] at this
    exact this
  obtain ⟨i, hi⟩ := exists_maxEntry_eq (Tensor.ofFn fun j : Fin n => ROps.abs x[j] : ℝ^[n]) hn
  rw [Tensor.getElem_ofFn] at hi
  refine le_antisymm ?_ (ciSup_le hge)
  have : maxAbsEntry x = |x[i]| := hi
  rw [this]
  exact le_ciSup (f := fun i : Fin n => |x[i]|) (Set.finite_range _).bddAbove i

theorem minEntry_eq_iInf (x : ℝ^[n]) (hn : 0 < n) : minEntry x = ⨅ i : Fin n, x[i] := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_minEntry_eq x hn
  refine le_antisymm (le_ciInf fun j => minEntry_le x j) ?_
  rw [hi]
  exact ciInf_le (f := fun i : Fin n => x[i]) (Set.finite_range _).bddBelow i

end MaxMin

/-! ### The bands of `H - σ` -/

section Bands

variable {n : ℕ}

theorem tridiagonal_entries (h : ℝ) (i : Fin n) :
    let t := FinDiff.Stencil.tridiagonal (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3)
      .periodic h n
    t.1[i] = 1 / h ^ 2 ∧ t.2.1[i] = -2 / h ^ 2 ∧ t.2.2[i] = 1 / h ^ 2 := by
  intro t
  have hw : ∀ o : ℤ, Impl.FinDiff.Stencil.offsetWeight
      (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3) o =
      ∑ l : Fin 3, if (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3).offsets[l] = o
        then ![(1 : ℝ), -2, 1] l else 0 := by
    intro o
    rw [SciLean.Spec.FinDiff.offsetWeight_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := SciLean.Spec.FinDiff.secondCentral2_weights l
    simp only [Tensor.getElem_eq_get] at *
    rw [this]
  show (Impl.FinDiff.Stencil.tridiagonal _ _ h n).1[i] = _ ∧
    (Impl.FinDiff.Stencil.tridiagonal _ _ h n).2.1[i] = _ ∧
    (Impl.FinDiff.Stencil.tridiagonal _ _ h n).2.2[i] = _
  unfold Impl.FinDiff.Stencil.tridiagonal
  simp only [Tensor.getElem_ofFn]
  have o0 : (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3).offsets[(0 : Fin 3)] = -1 := rfl
  have o1 : (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3).offsets[(1 : Fin 3)] = 0 := rfl
  have o2 : (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3).offsets[(2 : Fin 3)] = 1 := rfl
  have hd : (FinDiff.Stencil.secondCentral2 : FinDiff.Stencil ℝ 3).derivative = 2 := rfl
  rw [hw, hw, hw]
  simp only [Fin.sum_univ_three, o0, o1, o2, hd]
  norm_num

/-- The entries of the bands of `H - σ`. -/
theorem bands_entries (Vx : ℝ^[n]) (h σ : ℝ) (i : Fin n) :
    (bands Vx h σ).1[i] = -(1 / (2 * h ^ 2)) ∧
      (bands Vx h σ).2.1[i] = 1 / h ^ 2 + (Vx[i] - σ) ∧
      (bands Vx h σ).2.2[i] = -(1 / (2 * h ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := tridiagonal_entries h i
  change (Impl.FinDiff.Stencil.tridiagonal _ _ h n).1[i] = _ at h1
  change (Impl.FinDiff.Stencil.tridiagonal _ _ h n).2.1[i] = _ at h2
  change (Impl.FinDiff.Stencil.tridiagonal _ _ h n).2.2[i] = _ at h3
  unfold bands
  simp only [Tensor.getElem_add, smul_getElem, Tensor.getElem_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; ring
  · rw [h2]; ring
  · rw [h3]; ring

end Bands

/-! ### Positivity and normalization as a loop invariant -/

section Invariant

variable {n : ℕ}

/-- The state is positive and normalized to `h * ∑ i, u[i] ^ 2 = 1`. -/
def Good (h : ℝ) (u : ℝ^[n]) : Prop := (∀ i : Fin n, 0 < u[i]) ∧ h * ∑ i : Fin n, u[i] ^ 2 = 1

/-- A solution of the cyclic system with `u > 0` is positive, when the off-diagonal bands are
nonpositive and the row sums are positive. -/
theorem solve_pos (lower diag upper u y : ℝ^[n]) (hn : 0 < n) (hl : ∀ i : Fin n, lower[i] ≤ 0)
    (hu : ∀ i : Fin n, upper[i] ≤ 0) (hd : ∀ i : Fin n, 0 < diag[i] + lower[i] + upper[i])
    (hpos : ∀ i : Fin n, 0 < u[i])
    (hs : LinearAlgebra.solveCyclicTridiagonal lower diag upper u = some y) (j : Fin n) :
    0 < y[j] := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k : Fin n => y[k])
    Finset.univ_nonempty
  have key := LinearAlgebra.solveCyclicTridiagonal_spec_real lower diag upper u y i hs
  unfold SciLean.Spec.LinearAlgebra.Tridiagonal.cycApply at key
  simp only [smul_eq_mul] at key
  have hp := hi ⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ i.pos⟩ (Finset.mem_univ _)
  have hq := hi ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ i.pos⟩ (Finset.mem_univ _)
  have h1 := mul_nonneg (neg_nonneg.2 (hl i))
    (sub_nonneg.2 hp)
  have h2 := mul_nonneg (neg_nonneg.2 (hu i))
    (sub_nonneg.2 hq)
  have hui := hpos i
  have hdi := hd i
  have hyi : 0 < y[i] := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg hdi.le (neg_nonneg.2 hneg)]
  exact lt_of_lt_of_le hyi (hi j (Finset.mem_univ _))

/-- Normalizing a positive vector gives a good state. -/
theorem normalize_good (h : ℝ) (hh : 0 < h) (hn : 0 < n) (y : ℝ^[n]) (hy : ∀ i : Fin n, 0 < y[i]) :
    Good h (Impl.Examples.Schrodinger.normalize h y) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < h * ∑ i : Fin n, y[i] * y[i] :=
    mul_pos hh (Finset.sum_pos (fun i _ => mul_pos (hy i) (hy i)) Finset.univ_nonempty)
  have hs : 0 < √(h * ∑ i : Fin n, y[i] * y[i]) := Real.sqrt_pos.2 hS
  have hent : ∀ i : Fin n, (Impl.Examples.Schrodinger.normalize h y)[i] = (1 / √(h * ∑ i : Fin n, y[i] * y[i])) * y[i] :=
    fun i => by
      unfold Impl.Examples.Schrodinger.normalize
      rw [smul_getElem, inner_eq_sum]
      rfl
  refine ⟨fun i => by rw [hent]; exact mul_pos (by positivity) (hy i), ?_⟩
  simp only [hent, mul_pow, ← Finset.mul_sum, one_div, inv_pow]
  have hsq : (√(h * ∑ i : Fin n, y[i] * y[i])) ^ 2 = h * ∑ i : Fin n, y[i] * y[i] :=
    Real.sq_sqrt hS.le
  have e : ∑ i : Fin n, y[i] * y[i] = ∑ i : Fin n, y[i] ^ 2 := by simp [sq]
  rw [e] at hsq
  simp only [e]
  rw [hsq]
  have hsum0 : ∑ i : Fin n, y[i] ^ 2 ≠ 0 := by
    rw [← e]
    exact (Finset.sum_pos (fun i _ => mul_pos (hy i) (hy i)) Finset.univ_nonempty).ne'
  field_simp

/-- The loop keeps good states, given the sign conditions on the bands. -/
theorem loop_good (Vx : ℝ^[n]) (h tol : ℝ) (b : ℝ^[n] × ℝ^[n] × ℝ^[n]) (hh : 0 < h) (hn : 0 < n)
    (hl : ∀ i : Fin n, b.1[i] ≤ 0) (hu : ∀ i : Fin n, b.2.2[i] ≤ 0) (hd : ∀ i : Fin n, 0 < b.2.1[i] + b.1[i] + b.2.2[i])
    (fuel : ℕ) (u : ℝ^[n]) (hg : Good h u) : Good h (loop Vx h tol b fuel u) := by
  induction fuel generalizing u with
  | zero => exact hg
  | succ fuel ih =>
    unfold loop
    split_ifs with he
    · exact hg
    · cases hs : LinearAlgebra.solveCyclicTridiagonal b.1 b.2.1 b.2.2 u with
      | none => exact hg
      | some y =>
        exact ih _ (normalize_good h hh hn y
          (solve_pos b.1 b.2.1 b.2.2 u y hn hl hu hd hg.1 hs))

/-- The state of `iterate` is good. -/
theorem iterate_good (V : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hn : 0 < n) (iterations : ℕ) (tol : ℝ) :
    Good (L / (n : ℝ)) (iterate V L n iterations tol) := by
  have hh : 0 < L / (n : ℝ) := div_pos hL (by exact_mod_cast hn)
  unfold iterate
  refine loop_good _ _ _ _ hh hn ?_ ?_ ?_ _ _ ?_
  · intro i
    rw [(bands_entries _ _ _ i).1]
    exact neg_nonpos.2 (by positivity)
  · intro i
    rw [(bands_entries _ _ _ i).2.2]
    exact neg_nonpos.2 (by positivity)
  · intro i
    obtain ⟨h1, h2, h3⟩ := bands_entries (nodeValues V L n) (L / (n : ℝ))
      (minEntry (nodeValues V L n) - 1) i
    rw [h1, h2, h3]
    have := minEntry_le (nodeValues V L n) i
    have e : 1 / (L / (n : ℝ)) ^ 2 + ((nodeValues V L n)[i] - (minEntry (nodeValues V L n) - 1)) +
        -(1 / (2 * (L / (n : ℝ)) ^ 2)) + -(1 / (2 * (L / (n : ℝ)) ^ 2)) =
        (nodeValues V L n)[i] - minEntry (nodeValues V L n) + 1 := by ring
    rw [e]
    linarith
  · exact normalize_good _ hh hn _ (fun i => by rw [Tensor.getElem_ofFn]; exact one_pos)

end Invariant

/-! ### The guarantees -/

section Guarantees

variable (V : ℝ → ℝ) (L : ℝ) (n : ℕ) (iterations : ℕ) (tol : ℝ)

/-- The energy of `u` is `h * ∑ i, u[i] * (H u)[i]`. -/
theorem energy_eq (u : ℝ^[n]) :
    energy V L u = L / (n : ℝ) * ∑ i : Fin n, u[i] *
      (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) u)[i] / 2 +
        V ((i.1 : ℝ) * L / (n : ℝ)) * u[i]) := by
  unfold energy energyAt
  rw [inner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [applyH_getElem, nodeValues_getElem]

/-- The error bound of `u` is `(max i, |r[i]|) / (min i, u[i])`, `r = H u - energy • u`. -/
theorem energyError_eq (hn : 0 < n) (u : ℝ^[n]) :
    energyError V L u =
      (⨆ i : Fin n, |(-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) u)[i] / 2 +
            V ((i.1 : ℝ) * L / (n : ℝ)) * u[i]) - energy V L u * u[i]|) /
        ⨅ i : Fin n, u[i] := by
  unfold energyError energyErrorAt
  simp only []
  rw [maxAbsEntry_eq_iSup _ hn, minEntry_eq_iInf _ hn]
  congr 2
  funext i
  congr 1
  rw [Tensor.getElem_sub, smul_getElem, applyH_getElem, nodeValues_getElem]
  rfl

/-- The entries of the computed state are positive. -/
theorem groundState_state_pos (hL : 0 < L) (hn : 3 ≤ n) (i : Fin n) :
    0 < (Examples.Schrodinger.groundState V L n iterations tol).state[i] :=
  (iterate_good V L hL (by omega) iterations tol).1 i

/-- The computed state is normalized: `h * ∑ i, u[i] ^ 2 = 1` with `h = L / n`. -/
theorem groundState_normalized (hL : 0 < L) (hn : 3 ≤ n) :
    L / (n : ℝ) * ∑ i : Fin n, (Examples.Schrodinger.groundState V L n iterations tol).state[i] ^ 2
      = 1 :=
  (iterate_good V L hL (by omega) iterations tol).2

/-- The reported energy is `h * ∑ i, u[i] * (H u)[i]` for the returned state `u`, where
`H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`. -/
theorem groundState_energy_eq :
    (Examples.Schrodinger.groundState V L n iterations tol).energy =
      L / (n : ℝ) * ∑ i : Fin n,
        (Examples.Schrodinger.groundState V L n iterations tol).state[i] *
          (-(FinDiff.laplacian1D .periodic (L / (n : ℝ))
              (Examples.Schrodinger.groundState V L n iterations tol).state)[i] / 2 +
            V ((i.1 : ℝ) * L / (n : ℝ)) *
              (Examples.Schrodinger.groundState V L n iterations tol).state[i]) :=
  energy_eq V L n _

/-- The reported error bound is `(max i, |r[i]|) / (min i, u[i])`, with
`r = H u - energy • u`, for the returned state `u`. -/
theorem groundState_energyError_eq (hn : 0 < n) :
    (Examples.Schrodinger.groundState V L n iterations tol).energyError =
      (⨆ i : Fin n,
        |(-(FinDiff.laplacian1D .periodic (L / (n : ℝ))
              (Examples.Schrodinger.groundState V L n iterations tol).state)[i] / 2 +
            V ((i.1 : ℝ) * L / (n : ℝ)) *
              (Examples.Schrodinger.groundState V L n iterations tol).state[i]) -
          (Examples.Schrodinger.groundState V L n iterations tol).energy *
            (Examples.Schrodinger.groundState V L n iterations tol).state[i]|) /
        ⨅ i : Fin n, (Examples.Schrodinger.groundState V L n iterations tol).state[i] :=
  energyError_eq V L n hn _

/-- The expectation value is `h * ∑ i, f xᵢ * u[i] ^ 2`. -/
theorem GroundState.expect_eq (s : Examples.Schrodinger.GroundState ℝ n) (f : ℝ → ℝ) :
    s.expect f L = L / (n : ℝ) * ∑ i : Fin n, f ((i.1 : ℝ) * L / (n : ℝ)) * s.state[i] ^ 2 := by
  show Impl.Examples.Schrodinger.expect s.state f L = _
  unfold Impl.Examples.Schrodinger.expect
  rw [inner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hadamard_getElem, nodeValues_getElem]
  ring

end Guarantees

end SciLean.Spec.Examples.Schrodinger
