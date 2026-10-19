module

public import SciLeanReborn.FiniteDifferences.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Derivatives
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Weno

/-!
# Spec: ENO and WENO reconstruction at `ℝ`

What `Impl.FinDiff.reconstructInPlace` computes at `ℝ`, against the Theory formulas of
`Internal/Theory/Reconstruction.lean`.

* `powNat_real`, `sq_real`: the Impl powers are `x ^ p` and `x ^ 2`.
* `eno2Window_real`, `eno3Window_real`, `weno3Window_real`, `weno5Window_real`,
  `wenoZ5Window_real`: each window formula on `v 0, …, v 4` is the Theory value (`enoValue 2`,
  `enoValue 3`, `weno3Value`, `weno5Value`, `wenoZ5Value`); the ENO ones through the `if` forms
  `enoValue_two` and `enoValue_three`, the WENO ones by `ring` (`(∑ αₖ qₖ) / ∑ α = ∑ (αₖ / ∑ α) qₖ`
  holds also when `∑ α = 0`).
* `windowValueThy`, `windowValue_real`, `interfaceValues_real`: the Theory dispatch (a copy of
  `FinDiff.windowValue` of `ReconstructionSpec.lean`, which imports this file) and the Impl
  dispatch and interface values in its terms.
* `reconstructInPlace_get_impl`, `reconstructInPlace_get`: entry `i` of both buffers, for every
  boundary, is `interfaceValues` on `read bc 1 ū` at `i`, i.e. the Theory value on the window
  `read bc 1 ū (i + j - 2)` and on the mirrored `read bc 1 ū (i + 3 - j)`; the direct reads of the
  interior agree with `read` (`read_eq_get`), the buffers are never read.
* `reconstruct_periodic`, `reconstructInPlace_eq`: the statements of `ReconstructionSpec.lean`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff SciLeanReborn.Theory.FinDiff
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result forAllIn'_rco_mprod)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (get_set_self get_set_of_ne)

/-- At `ℝ`, `powNat x p = x ^ p`.
Proof: routine. -/
theorem powNat_real (x : ℝ) (p : ℕ) : powNat x p = x ^ p := by
  unfold powNat
  split <;> simp [pow_two]

/-- At `ℝ`, `sq x = x ^ 2`.
Proof: routine. -/
theorem sq_real (x : ℝ) : Impl.FinDiff.sq x = x ^ 2 := (pow_two x).symm

/-- The Impl window formula at `ℝ` is `enoValue 2` (through `enoValue_two`; `rle` is `≤`,
`ROps.abs` is `|·|`).
Proof: routine. -/
theorem eno2Window_real (v : Fin 5 → ℝ) : eno2Window (v 1) (v 2) (v 3) = enoValue 2 v := by
  rw [enoValue_two]
  simp only [eno2Window, SciLeanReborn.Spec.LinearAlgebra.rle_real, Derivatives.abs_real,
    decide_eq_true_eq]

/-- The Impl window formula at `ℝ` is `enoValue 3` (through `enoValue_three`).
Proof: routine. -/
theorem eno3Window_real (v : Fin 5 → ℝ) :
    eno3Window (v 0) (v 1) (v 2) (v 3) (v 4) = enoValue 3 v := by
  rw [enoValue_three]
  simp only [eno3Window, SciLeanReborn.Spec.LinearAlgebra.rle_real, Derivatives.abs_real,
    decide_eq_true_eq]

/-- The Impl window formula at `ℝ` is `weno3Value`.
Proof: routine. -/
theorem weno3Window_real (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) :
    weno3Window ε p (v 1) (v 2) (v 3) = weno3Value ε p v := by
  simp only [weno3Window, weno3Value, weno3Weights, powNat_real, sq_real, Fin.sum_univ_two,
    linearWeights3, smoothnessIndicator3, substencilValue3]
  norm_num
  ring

/-- The Impl window formula at `ℝ` is `weno5Value`.
Proof: routine. -/
theorem weno5Window_real (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) :
    weno5Window ε p (v 0) (v 1) (v 2) (v 3) (v 4) = weno5Value ε p v := by
  simp only [weno5Window, combine3, smoothness5, weno5Value, wenoWeights, powNat_real, sq_real,
    Fin.sum_univ_three, linearWeights, smoothnessIndicator, substencilValue]
  norm_num
  ring

/-- The Impl window formula at `ℝ` is `wenoZ5Value`.
Proof: routine. -/
theorem wenoZ5Window_real (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) :
    wenoZ5Window ε p (v 0) (v 1) (v 2) (v 3) (v 4) = wenoZ5Value ε p v := by
  simp only [wenoZ5Window, combine3, smoothness5, wenoZ5Value, wenoZWeights, powNat_real, sq_real,
    Derivatives.abs_real, Fin.sum_univ_three, linearWeights, smoothnessIndicator, substencilValue]
  norm_num
  ring

/-- In range, `read` at an integer `z = m` is the grid value `ū[m]`.
Proof: routine (`read_fin`). -/
theorem read_eq_get {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (ū : ℝ^[n]) (m : ℕ) (hm : m < n) (z : ℤ)
    (hz : z = m) : Stencil.read bc h ū z = ū.get ⟨m, hm⟩ := by
  subst hz
  exact read_fin bc h ū ⟨m, hm⟩

/-- Entry `i` of both buffers of `reconstructInPlace` is `interfaceValues` on `read bc 1 ū` at
`i`, whatever the buffers were.
Proof: routine (`forAllIn'_rco_result` on the `MProd` state: after `k` passes the entries `< k`
of both buffers are written; in the interior the direct reads are `read_eq_get`). -/
theorem reconstructInPlace_get_impl {n : ℕ} (method : Reconstruction ℝ) (bc : Boundary ℝ)
    (ū dm dp : ℝ^[n]) (i : Fin n) :
    (Impl.FinDiff.reconstructInPlace method bc ū dm dp).1.get i =
        (interfaceValues method (Stencil.read bc 1 ū) (i : ℤ)).1 ∧
      (Impl.FinDiff.reconstructInPlace method bc ū dm dp).2.get i =
        (interfaceValues method (Stencil.read bc 1 ū) (i : ℤ)).2 := by
  unfold Impl.FinDiff.reconstructInPlace
  simp only [Id.run, pure, bind]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result
    (Q := fun s : MProd (ℝ^[n]) (ℝ^[n]) =>
      s.fst.get i = (interfaceValues method (Stencil.read bc 1 ū) (i : ℤ)).1 ∧
        s.snd.get i = (interfaceValues method (Stencil.read bc 1 ū) (i : ℤ)).2)
    0 n (Nat.zero_le _) _ _
    (fun k s => ∀ j : Fin n, (j : ℕ) < k →
      s.fst.get j = (interfaceValues method (Stencil.read bc 1 ū) (j : ℤ)).1 ∧
        s.snd.get j = (interfaceValues method (Stencil.read bc 1 ū) (j : ℤ)).2) ?_ ?_ ?_
  · intro j hj
    omega
  · intro k hk s hs j hj
    have hkn : k < n := (Std.Rco.mem_iff.mp hk).2
    by_cases hjk : (j : ℕ) = k
    · have : j = ⟨k, hkn⟩ := Fin.ext hjk
      subst this
      simp only [get_set_self]
      split
      · rename_i h
        simp only [interfaceValues]
        rw [read_eq_get bc 1 ū (k - 2) (by omega) _ (by omega),
          read_eq_get bc 1 ū (k - 1) (by omega) _ (by omega),
          read_eq_get bc 1 ū k (by omega) _ rfl,
          read_eq_get bc 1 ū (k + 1) (by omega) _ (by omega),
          read_eq_get bc 1 ū (k + 2) (by omega) _ (by omega),
          read_eq_get bc 1 ū (k + 3) (by omega) _ (by omega)]
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · have hne : (⟨k, hkn⟩ : Fin n) ≠ j := fun e => hjk (by rw [← e])
      simp only [get_set_of_ne _ _ hne]
      exact hs j (by omega)
  · intro s hs
    exact hs i i.2

/-- The Theory formula of `method` on a window (the dispatch of `FinDiff.windowValue` of
`ReconstructionSpec.lean`, which imports this file). -/
noncomputable def windowValueThy : Reconstruction ℝ → (Fin 5 → ℝ) → ℝ
  | .eno2, v => enoValue 2 v
  | .eno3, v => enoValue 3 v
  | .weno3 ε p, v => weno3Value ε p v
  | .weno5 ε p, v => weno5Value ε p v
  | .wenoZ5 ε p, v => wenoZ5Value ε p v

/-- The Impl dispatch at `ℝ` is the Theory dispatch.
Proof: routine (the five window lemmas). -/
theorem windowValue_real (method : Reconstruction ℝ) (v : Fin 5 → ℝ) :
    Impl.FinDiff.windowValue method (v 0) (v 1) (v 2) (v 3) (v 4) = windowValueThy method v := by
  cases method <;>
    simp only [Impl.FinDiff.windowValue, windowValueThy, eno2Window_real, eno3Window_real,
      weno3Window_real, weno5Window_real, wenoZ5Window_real]

/-- The two interface values of `interfaceValues` on a reader `g` are the Theory values on the
windows `g (i + j - 2)` and `g (i + 3 - j)`.
Proof: routine (`windowValue_real`). -/
theorem interfaceValues_real (method : Reconstruction ℝ) (g : ℤ → ℝ) (i : ℤ) :
    (interfaceValues method g i).1 =
        windowValueThy method (fun j : Fin 5 => g (i + ((j : ℕ) : ℤ) - 2)) ∧
      (interfaceValues method g i).2 =
        windowValueThy method (fun j : Fin 5 => g (i + 3 - ((j : ℕ) : ℤ))) := by
  refine ⟨?_, ?_⟩ <;> rw [← windowValue_real] <;> simp only [interfaceValues] <;>
    congr 2 <;> simp <;> ring

/-- Entry `i` of the two buffers of `reconstructInPlace`, for every boundary: the Theory formula
on the window `read bc 1 ū (i + j - 2)`, `j < 5`, and on the mirrored window
`read bc 1 ū (i + 3 - j)`, whatever the buffers were.
Proof: routine (`reconstructInPlace_get_impl`, `interfaceValues_real`). -/
theorem reconstructInPlace_get {n : ℕ} (method : Reconstruction ℝ) (bc : Boundary ℝ)
    (ū dm dp : ℝ^[n]) (i : Fin n) :
    (Impl.FinDiff.reconstructInPlace method bc ū dm dp).1.get i =
        windowValueThy method (fun j : Fin 5 => Stencil.read bc 1 ū ((i : ℤ) + ((j : ℕ) : ℤ) - 2)) ∧
      (Impl.FinDiff.reconstructInPlace method bc ū dm dp).2.get i =
        windowValueThy method
          (fun j : Fin 5 => Stencil.read bc 1 ū ((i : ℤ) + 3 - ((j : ℕ) : ℤ))) := by
  obtain ⟨h1, h2⟩ := reconstructInPlace_get_impl method bc ū dm dp i
  obtain ⟨e1, e2⟩ := interfaceValues_real method (Stencil.read bc 1 ū) (i : ℤ)
  exact ⟨h1.trans e1, h2.trans e2⟩

/-- The periodic reconstruction is the Theory formula on the windows of the periodic extension
`v` of the data.
Proof: routine (`reconstructInPlace_get`, `read_periodic`). -/
theorem reconstruct_periodic {n : ℕ} (method : Reconstruction ℝ) (ū : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, ū[i] = v i) (i : Fin n) :
    (reconstruct method .periodic ū).1[i] =
        windowValueThy method (fun j : Fin 5 => v ((i : ℤ) + ((j : ℕ) : ℤ) - 2)) ∧
      (reconstruct method .periodic ū).2[i] =
        windowValueThy method (fun j : Fin 5 => v ((i : ℤ) + 3 - ((j : ℕ) : ℤ))) := by
  have hr : ∀ z, Stencil.read .periodic 1 ū z = v z :=
    read_periodic i.pos 1 ū v hv (fun j => by simpa [Tensor.getElem_eq_get] using hu j)
  simp only [Tensor.getElem_eq_get]
  obtain ⟨h1, h2⟩ := reconstructInPlace_get method .periodic ū 0 0 i
  simp only [hr] at h1 h2
  exact ⟨h1, h2⟩

/-- The in-place variant does not depend on the buffers.
Proof: routine (`reconstructInPlace_get_impl` for both pairs of buffers). -/
theorem reconstructInPlace_eq {n : ℕ} (method : Reconstruction ℝ) (bc : Boundary ℝ) (ū : ℝ^[n])
    (dstMinus dstPlus : ℝ^[n]) :
    SciLeanReborn.FinDiff.reconstructInPlace method bc ū dstMinus dstPlus =
      reconstruct method bc ū := by
  have h := reconstructInPlace_get_impl method bc ū dstMinus dstPlus
  have h0 := reconstructInPlace_get_impl method bc ū 0 0
  refine Prod.ext (Tensor.ext fun i => ?_) (Tensor.ext fun i => ?_)
  · simp only [Tensor.getElem_eq_get]
    exact (h i).1.trans (h0 i).1.symm
  · simp only [Tensor.getElem_eq_get]
    exact (h i).2.trans (h0 i).2.symm

end SciLeanReborn.Spec.FinDiff
