module

public import SciLean.FiniteDifferences.Internal.Theory.Periodic
public import SciLean.FiniteDifferences.Internal.Spec.Laplacian
public import SciLean.FiniteDifferences.Internal.Spec.Stencils

/-!
# Spec: the periodic 1D Laplacian, entry by entry

* `laplacian1D_periodic_ground_state_transform`: the ground-state transform, from the Theory
  `periodicSecondDiff_ground_state_transform`.
* `laplacian1D_periodic_get`: entry `i` of `SciLean.FinDiff.laplacian1D .periodic h u` is the Theory
  `periodicSecondDiff`, with the wrap-around indices of `Fin n`.
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff

/-- Entry `i` of the periodic Laplacian is the second difference with `Fin n` wrap-around indices.
Proof: routine (`Stencil.apply_periodic` with the periodic extension of `u`, the weights
`1, -2, 1`, offsets `-1, 0, 1`, and the residues of `i ± 1` modulo `n`). -/
theorem laplacian1D_periodic_get {n : ℕ} [NeZero n] (h : ℝ) (u : ℝ^[n]) (i : Fin n) :
    (SciLean.FinDiff.laplacian1D .periodic h u)[i] =
      Theory.FinDiff.periodicSecondDiff h (fun j => u[j]) i := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨v, hv, hres⟩ : ∃ v : ℤ → ℝ, (∀ j : ℤ, v (j + n) = v j) ∧
      ∀ (m : ℤ) (j : Fin n), m % n = (j : ℤ) → v m = u[j] := by
    have hpos : ∀ j : ℤ, (j % n).toNat < n := fun j => by
      have h0 := Int.emod_nonneg j hn.ne'
      have h1 := Int.emod_lt_of_pos j hn
      omega
    refine ⟨fun idx => u.get ⟨(idx % n).toNat, hpos idx⟩, fun j => by
      simp only [Int.add_emod_right], fun m j hm => ?_⟩
    have : (m % n).toNat = (j : ℕ) := by rw [hm]; simp
    simp only [this, Tensor.getElem_eq_get]
  have hfin : ∀ j : Fin n, u[j] = v (j : ℤ) := fun j =>
    (hres _ j (Int.emod_eq_of_lt (by omega) (by omega))).symm
  have hl : (SciLean.FinDiff.laplacian1D .periodic h u)[i] =
      ((Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).apply .periodic h u)[i] := rfl
  have ho0 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(0 : Fin 3)] =
    -1 := rfl
  have ho1 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(1 : Fin 3)] =
    0 := rfl
  have ho2 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(2 : Fin 3)] =
    1 := rfl
  have hd : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).derivative = 2 := rfl
  have hw : ∀ j : Fin 3, (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).weights[j] =
      ![1, -2, 1] j := secondCentral2_weights
  have hadd : ∀ j : Fin n, (((j + 1 : Fin n)) : ℤ) = ((j : ℤ) + 1) % n := by
    intro j
    rw [← finRotate_val_int, ← finRotate_apply]
  have hsub : ((i : ℤ) + -1) % n = (((i - 1 : Fin n)) : ℤ) := by
    have e := hadd (i - 1)
    rw [sub_add_cancel] at e
    rw [e, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    simp only [Int.add_neg_cancel_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have e0 : v ((i : ℤ) + -1) = u[i - 1] := hres _ _ hsub
  have e1 : v ((i : ℤ) + 0) = u[i] := hres _ _ (by simp; exact Int.emod_eq_of_lt (by omega) (by omega))
  have e2 : v ((i : ℤ) + 1) = u[i + 1] := hres _ _ (hadd i).symm
  rw [hl, Stencil.apply_periodic _ h u v hv hfin, hd]
  simp only [Theory.FinDiff.periodicSecondDiff, Fin.sum_univ_three, ho0, ho1, ho2, hw, e0, e1, e2]
  simp
  ring

/-- The periodic Laplacian is symmetric: it moves from one grid function to the other in a sum over
the nodes.
Proof: routine (`n = 0` has empty sums; otherwise `laplacian1D_periodic_get` and the Theory
lemma). -/
theorem laplacian1D_periodic_symm {n : ℕ} (h : ℝ) (u v : ℝ^[n]) :
    ∑ i : Fin n, v[i] * (SciLean.FinDiff.laplacian1D .periodic h u)[i] =
      ∑ i : Fin n, (SciLean.FinDiff.laplacian1D .periodic h v)[i] * u[i] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    simp only [laplacian1D_periodic_get]
    exact Theory.FinDiff.sum_mul_periodicSecondDiff_comm h (fun j => u[j]) (fun j => v[j])

/-- The periodic Laplacian of samples of a `C⁴` function whose period is the grid length
approximates the second derivative at every node within `h ^ 2 * M / 12`.
Proof: routine (`Stencil.apply_periodic` with `v m = f (x₀ + m h)`, then
`Theory.FinDiff.secondDifference_error_le`). -/
theorem laplacian1D_consistent_periodic {n : ℕ} (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (x₀ h M : ℝ) (hh : 0 < h) (hfp : Function.Periodic f (n * h))
    (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = f (x₀ + (i : ℕ) * h)) (i : Fin n) :
    |(SciLean.FinDiff.laplacian1D .periodic h u)[i] - iteratedDeriv 2 f (x₀ + (i : ℕ) * h)| ≤
      h ^ 2 * M / 12 := by
  have ho0 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(0 : Fin 3)] =
    -1 := rfl
  have ho1 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(1 : Fin 3)] =
    0 := rfl
  have ho2 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(2 : Fin 3)] =
    1 := rfl
  have hd : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).derivative = 2 := rfl
  have hw : ∀ j : Fin 3, (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).weights[j] =
      ![1, -2, 1] j := secondCentral2_weights
  have hv : ∀ m : ℤ, (fun m : ℤ => f (x₀ + (m : ℝ) * h)) (m + n) =
      (fun m : ℤ => f (x₀ + (m : ℝ) * h)) m := fun m => by
    have := hfp (x₀ + (m : ℝ) * h)
    simp only [Int.cast_add, Int.cast_natCast]
    rw [← this]
    congr 1
    ring
  have key := Stencil.apply_periodic (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3) h u
    (fun m : ℤ => f (x₀ + (m : ℝ) * h)) hv (fun j => by simpa using hu j) i
  have hx := Theory.FinDiff.secondDifference_error_le f hf (x₀ + (i : ℕ) * h) h M hh
    (fun y _ => hM y)
  have hl : (SciLean.FinDiff.laplacian1D .periodic h u)[i] =
      ((Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).apply .periodic h u)[i] := rfl
  rw [hl, key]
  simp only [Fin.sum_univ_three, ho0, ho1, ho2, hw, hd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  convert hx using 4
  push_cast
  ring_nf

/-- The ground-state transform of the periodic Laplacian on grid tensors.
Proof: routine (`laplacian1D_periodic_get`, then the Theory ground-state transform). -/
theorem laplacian1D_periodic_ground_state_transform {n : ℕ} [NeZero n] (h : ℝ) (φ u : ℝ^[n])
    (hφ : ∀ i : Fin n, 0 < φ[i]) :
    let w : Fin n → ℝ := fun i => u[i] / φ[i]
    ∑ i : Fin n, u[i] * -(laplacian1D .periodic h u)[i] =
      ∑ i : Fin n, -(laplacian1D .periodic h φ)[i] / φ[i] * u[i] ^ 2 +
        1 / h ^ 2 * ∑ i : Fin n, φ[i] * φ[i + 1] * (w (i + 1) - w i) ^ 2 := by
  intro w
  simp only [laplacian1D_periodic_get]
  exact Theory.FinDiff.periodicSecondDiff_ground_state_transform h (fun i => φ[i]) (fun i => u[i])
    (fun i => (hφ i).ne')

end SciLean.Spec.FinDiff
