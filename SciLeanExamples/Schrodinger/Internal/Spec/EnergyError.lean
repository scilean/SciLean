module

public import SciLeanExamples.Schrodinger.Internal.Spec.Discretization
public import SciLeanExamples.Schrodinger.Internal.Theory.Bounds
public import SciLeanExamples.Schrodinger.Internal.Theory.PositiveGroundState

/-!
# Schrödinger example: the residual bound and the error of the energy

For a positive grid function `u`, the residual bound `energyError` bounds the local energies of `u`
from below: `(H u)[i] / u[i] ≥ energy u - energyError u`. Together with the bounds of
`Spec.Discretization` this gives `|energy u - E| ≤ C * (L / n) ^ 2 + energyError u` for a
normalized positive `u`, and in particular for `iterate`.

* `abs_le_maxAbsEntry`, `minEntry_pos`, `energyError_nonneg`: entries of the residual bound.
* `energy_sub_energyError_le_localEnergy`, `energy_sub_energyError_mul_le_energy`: the residual
  bound gives a lower bound of the local energies, hence of every discrete energy.
* `abs_energy_sub_groundEnergy_le`: the error of the energy of a normalized positive `u`.
* `exists_abs_energy_iterate_sub_groundEnergy_le`: the same for `iterate`, with a constant that
  does not depend on `n` or the number of iterations.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy IsGroundState)
open SciLean.Theory.Examples.Schrodinger (IsPosGroundState)

section Entries

variable {n : ℕ}

/-- Every entry of `x` is at most `maxAbsEntry x` in modulus. -/
theorem abs_le_maxAbsEntry (x : ℝ^[n]) (i : Fin n) : |x[i]| ≤ maxAbsEntry x := by
  have := le_maxEntry (Tensor.ofFn fun j : Fin n => ROps.abs x[j] : ℝ^[n]) i
  rw [Tensor.getElem_ofFn] at this
  exact this

/-- The smallest entry of a vector with positive entries is positive. -/
theorem minEntry_pos (x : ℝ^[n]) (hx : ∀ i : Fin n, 0 < x[i]) (hn : 0 < n) : 0 < minEntry x := by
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
    unfold minEntry
    rw [hi']
    simpa using hx i

end Entries

section

variable {n : ℕ} (V : ℝ → ℝ) (L : ℝ)

/-- The residual bound of a vector with positive entries is nonnegative. -/
theorem energyError_nonneg (u : ℝ^[n]) (hu : ∀ i : Fin n, 0 < u[i]) (hn : 0 < n) :
    0 ≤ energyError V L u := by
  have hmin := minEntry_pos u hu hn
  unfold energyError energyErrorAt
  refine div_nonneg ?_ hmin.le
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (abs_nonneg _).trans (abs_le_maxAbsEntry _ i)

/-- The local energy `(H u)[i] / u[i]` of a vector `u` with positive entries is at least
`energy u - energyError u`. -/
theorem energy_sub_energyError_le_localEnergy (u : ℝ^[n]) (hu : ∀ i : Fin n, 0 < u[i]) (i : Fin n) :
    energy V L u - energyError V L u ≤
      (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) u)[i] / 2 +
        (nodeValues V L n)[i] * u[i]) / u[i] := by
  have hn : 0 < n := i.pos
  have hmin := minEntry_pos u hu hn
  have hui := hu i
  have hmu := minEntry_le u i
  set E := energy V L u with hE
  have hr : energyAt (nodeValues V L n) (L / (n : ℝ)) u = E := rfl
  set r : ℝ^[n] := applyH (nodeValues V L n) (L / (n : ℝ)) u -
    energyAt (nodeValues V L n) (L / (n : ℝ)) u • u with hrdef
  have hri : r[i] = (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) u)[i] / 2 +
        (nodeValues V L n)[i] * u[i]) - E * u[i] := by
    rw [hrdef, Tensor.getElem_sub, applyH_getElem, smul_getElem, hr]
  have h1 : -|r[i]| ≥ -maxAbsEntry r := by linarith [abs_le_maxAbsEntry r i]
  have herr : energyError V L u = maxAbsEntry r / minEntry u := rfl
  have h2 : maxAbsEntry r / minEntry u * u[i] ≥ |r[i]| := by
    have h0 : 0 ≤ maxAbsEntry r / minEntry u := div_nonneg ((abs_nonneg _).trans
      (abs_le_maxAbsEntry r i)) hmin.le
    calc |r[i]| ≤ maxAbsEntry r := abs_le_maxAbsEntry r i
      _ = maxAbsEntry r / minEntry u * minEntry u := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmu h0
  rw [herr, le_div_iff₀ hui]
  have := neg_abs_le r[i]
  rw [hri] at this h2
  nlinarith

/-- A vector `u` with positive entries gives a lower bound of the form of every grid function:
`(energy u - energyError u) * ⟨v, v⟩ ≤ energy v`. -/
theorem energy_sub_energyError_mul_le_energy (hL : 0 < L) (u : ℝ^[n]) (hu : ∀ i : Fin n, 0 < u[i])
    (v : ℝ^[n]) :
    (energy V L u - energyError V L u) * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2) ≤
      energy V L v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [energy_eq]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have := SciLean.Spec.FinDiff.laplacian1D_periodic_form_ge (L / (n : ℝ)) (nodeValues V L n)
    u v _ hu (energy_sub_energyError_le_localEnergy V L u hu)
  rw [energy_eq V L n v]
  have e : ∀ i : Fin n, (nodeValues V L n)[i] = V ((i.1 : ℝ) * L / (n : ℝ)) :=
    fun i => nodeValues_getElem V L i
  simp only [e] at this
  calc _ = L / (n : ℝ) * ((energy V L u - energyError V L u) * ∑ i : Fin n, v[i] ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hh.le

end

section

variable {V ρ : ℝ → ℝ} {L c₀ M : ℝ} {n : ℕ}

/-- For a positive grid function `u` normalized to `(L / n) * ∑ i, u[i] ^ 2 = 1`, the energy is
within `M / (24 * c₀) * (L / n) ^ 2 + energyError u` of the ground-state energy, where `c₀` is a
positive lower bound of the ground state `ρ` and `M` a bound of its fourth derivative. -/
theorem abs_energy_sub_groundEnergy_le (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M)
    (u : ℝ^[n]) (hu : ∀ i : Fin n, 0 < u[i]) (hnorm : L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1) :
    |energy V L u - groundEnergy V L| ≤
      M / (24 * c₀) * (L / (n : ℝ)) ^ 2 + energyError V L u := by
  have herr := energyError_nonneg V L u hu hn
  have hlow := groundEnergy_sub_le_energy hρ hL hn hc₀ hρc₀ hM u hnorm
  have hup := le_groundEnergy_add hρ hL hn hc₀ hρc₀ hM
    (energy V L u - energyError V L u) (fun v => energy_sub_energyError_mul_le_energy V L hL u hu v)
  have e : (L / (n : ℝ)) ^ 2 * M / (24 * c₀) = M / (24 * c₀) * (L / (n : ℝ)) ^ 2 := by ring
  rw [e] at hlow hup
  rw [abs_le]
  constructor <;> linarith

/-- For `iterate`, the error of the energy is at most `C * (L / n) ^ 2 + energyError`, with `C`
independent of `n` and of the number of iterations. It needs a ground state to exist. -/
theorem exists_abs_energy_iterate_sub_groundEnergy_le (hV : ContDiff ℝ 2 V)
    (hVL : Function.Periodic V L) (hL : 0 < L) (hgs : ∃ ψ, IsGroundState V L ψ) :
    ∃ C : ℝ, ∀ n k : ℕ, 3 ≤ n →
      |energy V L (iterate V L n k) - groundEnergy V L| ≤
        C * (L / (n : ℝ)) ^ 2 + energyError V L (iterate V L n k) := by
  obtain ⟨ψ, hψ⟩ := hgs
  obtain ⟨-, ρ, -, hρ, -, -⟩ := SciLean.Theory.Examples.Schrodinger.IsGroundState.exists_pos hV hVL hL hψ
  obtain ⟨c₀, hc₀, hρc₀⟩ := hρ.exists_lower_bound hL
  obtain ⟨M, hM⟩ := hρ.exists_iteratedDeriv_four_le hL
  refine ⟨M / (24 * c₀), fun n k hn => ?_⟩
  exact abs_energy_sub_groundEnergy_le hρ hL (by omega) hc₀ hρc₀ hM _
    (fun i => iterate_pos V L n k hL hn i) (iterate_normalized V L n k hL hn)

end

end SciLean.Spec.Examples.Schrodinger
