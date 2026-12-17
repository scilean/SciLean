/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.ConservationLaws
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Theory: conservation, periodicity and constant states of the semidiscrete scheme

Mathlib-only facts about `fluxDifference`, `wenoFlux`, `musclFlux` of
`Theory/ConservationLaws.lean`.

* `fluxDifference_sum_periodic`: the sum of the right-hand side over a period is `0` (the fluxes
  telescope).
* `wenoFlux_periodic`, `musclFlux_periodic`: periodic data gives a periodic flux.
* `wenoFlux_const`, `musclFlux_const`, `musclSlope_self`, `musclSlope_zero_phi`,
  `fluxDifference_const`: constant states.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

/-- The sum of `fluxDifference` over one period of an `n`-periodic flux is `0`.
Proof: telescoping (`Finset.sum_range_sub`), with `F (-1) = F (n - 1)`. -/
theorem fluxDifference_sum_periodic {n : ℕ} (F : ℤ → ℝ) (hF : ∀ i, F (i + n) = F i) (h : ℝ) :
    ∑ i : Fin n, fluxDifference F h (i : ℤ) = 0 := by
  have key : ∑ i ∈ Finset.range n, (F (((i + 1 : ℕ) : ℤ) - 1) - F ((i : ℤ) - 1)) = 0 := by
    rw [Finset.sum_range_sub (fun k : ℕ => F ((k : ℤ) - 1))]
    have := hF (-1)
    simp only [Nat.cast_zero, zero_sub]
    rw [sub_eq_zero, ← this, show (n : ℤ) - 1 = -1 + n by ring]
  have hterm : ∀ i : Fin n, fluxDifference F h (i : ℤ) =
      (-1 / h) * (F ((i : ℕ) : ℤ) - F (((i : ℕ) : ℤ) - 1)) := fun i => by
    unfold fluxDifference; ring
  simp only [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => F (i : ℤ) - F ((i : ℤ) - 1)) n]
  have : ∀ i : ℕ, F (((i + 1 : ℕ) : ℤ) - 1) = F (i : ℤ) := fun i => by
    congr 1; push_cast; ring
  simp only [this] at key
  rw [key]; simp

/-- The WENO flux of an `n`-periodic grid function is `n`-periodic.
Proof: unfold (the windows shift with `i`). -/
theorem wenoFlux_periodic {n : ℕ} (rec : (Fin 5 → ℝ) → ℝ) (f : ℝ → ℝ) (α : ℝ) (v : ℤ → ℝ)
    (hv : ∀ i, v (i + n) = v i) (i : ℤ) : wenoFlux rec f α v (i + n) = wenoFlux rec f α v i := by
  unfold wenoFlux
  congr 2
  · funext j; simp only [show i + n + ((j : ℕ) : ℤ) - 2 = (i + ((j : ℕ) : ℤ) - 2) + n by ring, hv]
  · funext j; simp only [show i + n + 3 - ((j : ℕ) : ℤ) = (i + 3 - ((j : ℕ) : ℤ)) + n by ring, hv]

/-- The MUSCL states of an `n`-periodic grid function are `n`-periodic.
Proof: unfold. -/
theorem musclStates_periodic {n : ℕ} (φ : ℝ → ℝ) (v : ℤ → ℝ) (hv : ∀ i, v (i + n) = v i)
    (i : ℤ) : musclStates φ v (i + n) = musclStates φ v i := by
  unfold musclStates
  simp only [show i + n - 1 = (i - 1) + n by ring, show i + n + 1 = (i + 1) + n by ring,
    show i + n + 2 = (i + 2) + n by ring, hv]

/-- The MUSCL flux of an `n`-periodic grid function is `n`-periodic.
Proof: `musclStates_periodic`. -/
theorem musclFlux_periodic {n : ℕ} (φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (v : ℤ → ℝ)
    (hv : ∀ i, v (i + n) = v i) (i : ℤ) : musclFlux φ F v (i + n) = musclFlux φ F v i := by
  unfold musclFlux
  rw [musclStates_periodic φ v hv]

/-- The WENO flux of constant data `c` is `f c`, for a reconstruction that reproduces constants:
`f⁺ c + f⁻ c = f c`.
Proof: unfold, `splitPlus f α c + splitMinus f α c = f c`. -/
theorem wenoFlux_const (rec : (Fin 5 → ℝ) → ℝ) (hrec : ∀ (c : ℝ) (w : Fin 5 → ℝ), (∀ j, w j = c) → rec w = c)
    (f : ℝ → ℝ) (α : ℝ) (v : ℤ → ℝ) (c : ℝ) (hv : ∀ i, v i = c) (i : ℤ) :
    wenoFlux rec f α v i = f c := by
  unfold wenoFlux
  rw [hrec (splitPlus f α c) _ (fun j => by simp only [hv]),
    hrec (splitMinus f α c) _ (fun j => by simp only [hv])]
  unfold splitPlus splitMinus
  ring

/-- A zero limiter gives the zero slope.
Proof: unfold. -/
theorem musclSlope_zero_phi (a b c : ℝ) : musclSlope (fun _ => 0) a b c = 0 := by
  unfold musclSlope
  split_ifs <;> simp

/-- The slope in a cell whose right neighbour equals it is `0`.
Proof: unfold, the guard. -/
theorem musclSlope_self (φ : ℝ → ℝ) (a b : ℝ) : musclSlope φ a b b = 0 := by
  unfold musclSlope
  simp

/-- The MUSCL flux of constant data `c` is `F c c`.
Proof: `musclSlope_self`. -/
theorem musclFlux_const (φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (v : ℤ → ℝ) (c : ℝ) (hv : ∀ i, v i = c)
    (i : ℤ) : musclFlux φ F v i = F c c := by
  unfold musclFlux musclStates
  simp only [hv, musclSlope_self]
  simp

/-- A constant flux has zero difference.
Proof: unfold. -/
theorem fluxDifference_const (F : ℤ → ℝ) (d : ℝ) (hF : ∀ i, F i = d) (h : ℝ) (i : ℤ) :
    fluxDifference F h i = 0 := by
  unfold fluxDifference
  simp [hF]

end SciLean.Theory.FinDiff
