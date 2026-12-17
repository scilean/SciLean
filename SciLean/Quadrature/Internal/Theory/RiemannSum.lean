/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity

/-!
# Theory: Riemann sums of continuous functions

Mathlib-only proof that the left-endpoint sums on a uniform grid converge to the integral.

* `leftRiemannSum_sub_integral_le`: for a function whose values at points of `[0, L]` at distance
  `< δ` differ by at most `ε`, and `n` with `|L| / n < δ`, the left sum differs from the integral by
  at most `ε |L|`.
* `tendsto_leftRiemannSum`: the left sums `L / n ∑ᵢ f (i L / n)` converge to `∫ x in 0..L, f x` for
  every continuous `f` and every real `L`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Finset Filter Topology

/-- The grid points `k L / n`, `k ≤ n`, lie between `0` and `L`.
Proof: routine (cases on the sign of `L`). -/
theorem gridPoint_mem_uIcc {n : ℕ} (hn : 0 < n) (L : ℝ) {k : ℕ} (hk : k ≤ n) :
    (k : ℝ) * L / n ∈ Set.uIcc 0 L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Set.mem_uIcc]
  rcases le_total 0 L with hL | hL
  · left
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn']
    nlinarith
  · right
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hn']
      nlinarith
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk0 hL) hn'.le

/-- One cell of the left Riemann sum: if `f` varies by at most `ε` between points of `[0, L]` at
distance `< δ`, and `|L| / n < δ`, the cell `[k L / n, (k + 1) L / n]` contributes an error of at most
`ε |L| / n`.
Proof: routine (`intervalIntegral.norm_integral_le_of_norm_le_const`). -/
theorem cell_error_le (f : ℝ → ℝ) (hf : Continuous f) {n : ℕ} (hn : 0 < n) (L ε δ : ℝ)
    (hfε : ∀ x ∈ Set.uIcc 0 L, ∀ y ∈ Set.uIcc 0 L, |x - y| < δ → |f x - f y| < ε)
    (hδ : |L| / n < δ) {k : ℕ} (hk : k < n) :
    |L / n * f (k * L / n) - ∫ x in ((k : ℝ) * L / n)..(((k + 1 : ℕ) : ℝ) * L / n), f x| ≤
      ε * (|L| / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := (k : ℝ) * L / n with ha
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * L / n with hb
  have hba : b - a = L / n := by
    rw [ha, hb]; push_cast; field_simp; ring
  have hamem : a ∈ Set.uIcc 0 L := gridPoint_mem_uIcc hn L hk.le
  have hbmem : b ∈ Set.uIcc 0 L := gridPoint_mem_uIcc hn L hk
  have hint : ∫ x in a..b, f a = L / n * f a := by
    rw [intervalIntegral.integral_const, hba, smul_eq_mul]
  have hI : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b
  have hdiff : L / n * f a - ∫ x in a..b, f x = -∫ x in a..b, (f x - f a) := by
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const, hint]; ring
  rw [hdiff, abs_neg]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => f x - f a) (C := ε) (fun x hx => by
      have hx' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
      have hxmem : x ∈ Set.uIcc 0 L :=
        (Set.OrdConnected.uIcc_subset (Set.ordConnected_uIcc) hamem hbmem) hx'
      have hd : |x - a| ≤ |b - a| := Set.abs_sub_left_of_mem_uIcc hx'
      rw [hba, abs_div, abs_of_pos hn'] at hd
      exact (hfε x hxmem a hamem (lt_of_le_of_lt hd hδ)).le)
  rw [hba, abs_div, abs_of_pos hn'] at hbound
  simpa [Real.norm_eq_abs, mul_comm] using hbound

/-- The left Riemann sum differs from the integral by at most `ε |L|` when the grid is fine
enough (`|L| / n < δ`) for the modulus of continuity `ε`, `δ` of `f` on `[0, L]`.
Proof: routine (split the integral over the `n` cells, `cell_error_le` on each). -/
theorem leftRiemannSum_sub_integral_le (f : ℝ → ℝ) (hf : Continuous f) {n : ℕ} (hn : 0 < n)
    (L ε δ : ℝ)
    (hfε : ∀ x ∈ Set.uIcc 0 L, ∀ y ∈ Set.uIcc 0 L, |x - y| < δ → |f x - f y| < ε)
    (hδ : |L| / n < δ) :
    |L / n * ∑ i : Fin n, f (i * L / n) - ∫ x in (0 : ℝ)..L, f x| ≤ ε * |L| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∑ k ∈ range n, ∫ x in ((k : ℝ) * L / n)..(((k + 1 : ℕ) : ℝ) * L / n), f x =
      ∫ x in (0 : ℝ)..L, f x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := f) (a := fun k : ℕ => (k : ℝ) * L / n) (n := n)
      (fun k _ => hf.intervalIntegrable _ _)
    rw [this]
    congr 1
    · simp
    · field_simp
  have hsum : ∑ i : Fin n, f (i * L / n) = ∑ k ∈ range n, f (k * L / n) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k * L / n))]
  rw [← hsplit, hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ range n, (L / n * f (k * L / n) -
          ∫ x in ((k : ℝ) * L / n)..(((k + 1 : ℕ) : ℝ) * L / n), f x)|
      ≤ ∑ k ∈ range n, |L / n * f (k * L / n) -
          ∫ x in ((k : ℝ) * L / n)..(((k + 1 : ℕ) : ℝ) * L / n), f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n, ε * (|L| / n) :=
        Finset.sum_le_sum fun k hk => cell_error_le f hf hn L ε δ hfε hδ (Finset.mem_range.1 hk)
    _ = ε * |L| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- The left-endpoint sums on the uniform grid $x_i = i L / n$ converge to the integral over
$[0, L]$ for every continuous function and every real `L`.
Proof: routine (uniform continuity on the compact `uIcc 0 L` and `leftRiemannSum_sub_integral_le`). -/
theorem tendsto_leftRiemannSum (f : ℝ → ℝ) (hf : Continuous f) (L : ℝ) :
    Tendsto (fun n : ℕ => L / n * ∑ i : Fin n, f (i * L / n)) atTop
      (𝓝 (∫ x in (0 : ℝ)..L, f x)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hunif := Metric.uniformContinuousOn_iff.1
    (isCompact_uIcc (a := 0) (b := L) |>.uniformContinuousOn_of_continuous hf.continuousOn)
  obtain ⟨δ, hδ, hfδ⟩ := hunif (η / (2 * (|L| + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (|L| / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have hlt : |L| / n < δ := by
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hb := leftRiemannSum_sub_integral_le f hf hn0 L _ δ
    (fun x hx y hy hxy => by simpa [Real.dist_eq] using hfδ x hx y hy (by simpa [Real.dist_eq] using hxy)) hlt
  rw [Real.dist_eq]
  refine lt_of_le_of_lt hb ?_
  have h1 : (0 : ℝ) < |L| + 1 := by positivity
  calc η / (2 * (|L| + 1)) * |L| ≤ η / (2 * (|L| + 1)) * (|L| + 1) := by
        gcongr; linarith
    _ = η / 2 := by field_simp
    _ < η := by linarith

end SciLean.Theory.Quad
