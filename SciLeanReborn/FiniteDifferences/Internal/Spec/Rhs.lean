module

public import SciLeanReborn.FiniteDifferences.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Spec.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Semidiscrete

/-!
# Spec: the semidiscrete right-hand side at `ℝ`

The entries of `Impl.FinDiff.rhsInPlace` against the Theory flux-difference formula
`Theory.FinDiff.fluxDifference` of `Internal/Theory/ConservationLaws.lean`.

* `schemeFlux`: the Theory flux of a `Scheme` on a grid function `v : ℤ → ℝ` at the interface
  `i + 1/2` (`wenoFlux` of the Theory dispatch `windowValueThy`, or `musclFlux`).
* `musclSlope_real`, `interfaceFlux_real`: the Impl slope and interface flux are the Theory ones.
* `rhsInPlace_get_impl`: entry `i` is `-(F i - F (i - 1)) / h` with `F` the interface flux of the
  reader `Stencil.read bc h u` and the speed `Impl.FinDiff.globalSpeed law u` (invariant of the
  loop: the entries `< k` are written and the carried flux is `F (k - 1)`).
* `rhsInPlace_get`: the same in the Theory terms; `rhsInPlace_eq`: the base statement.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result forAllIn'_rco_mprod)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (get_set_self get_set_of_ne)

/-- The Theory flux of a scheme on the grid function `v` at the interface `i + 1/2`, with the
splitting speed or flux speed `α`: `.weno rec` is `wenoFlux` of the Theory dispatch of `rec`,
`.muscl lim flux` is `musclFlux` of the Theory limiter and flux. -/
noncomputable def schemeFlux (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (α : ℝ)
    (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  match scheme with
  | .weno rec => Theory.FinDiff.wenoFlux (windowValueThy rec) law.flux α v i
  | .muscl lim flux =>
    Theory.FinDiff.musclFlux (Theory.FinDiff.limiterPhi (limiterKind lim))
      (fluxThy flux law α) v i

/-- At `ℝ`, the Impl slope is the Theory slope of the Theory limiter.
Proof: routine (`limiterPhi_real`, `req_real`). -/
theorem musclSlope_real (lim : Limiter) (a b c : ℝ) :
    Impl.FinDiff.musclSlope lim a b c =
      Theory.FinDiff.musclSlope (Theory.FinDiff.limiterPhi (limiterKind lim)) a b c := by
  simp only [Impl.FinDiff.musclSlope, Theory.FinDiff.musclSlope,
    SciLeanReborn.Spec.LinearAlgebra.req_real, limiterPhi_real, decide_eq_true_eq]

/-- At `ℝ`, the Impl interface flux on the cells `v (i - 2) … v (i + 3)` is `schemeFlux`.
Proof: routine (`windowValue_real`, `fluxEval_real`, `musclSlope_real`, `ring`). -/
theorem interfaceFlux_real (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (α : ℝ) (v : ℤ → ℝ)
    (i : ℤ) :
    Impl.FinDiff.interfaceFlux law scheme α (v (i - 2)) (v (i - 1)) (v i) (v (i + 1))
        (v (i + 2)) (v (i + 3)) = schemeFlux law scheme α v i := by
  cases scheme with
  | weno rec =>
    simp only [Impl.FinDiff.interfaceFlux, schemeFlux, Theory.FinDiff.wenoFlux]
    rw [← windowValue_real rec (fun j : Fin 5 => Theory.FinDiff.splitPlus law.flux α
        (v (i + ((j : ℕ) : ℤ) - 2))),
      ← windowValue_real rec (fun j : Fin 5 => Theory.FinDiff.splitMinus law.flux α
        (v (i + 3 - ((j : ℕ) : ℤ))))]
    simp only [Theory.FinDiff.splitPlus, Theory.FinDiff.splitMinus]
    norm_num
    ring_nf
  | muscl lim flux =>
    simp only [Impl.FinDiff.interfaceFlux, schemeFlux, Theory.FinDiff.musclFlux,
      Theory.FinDiff.musclStates, fluxEval_real, musclSlope_real]

/-- The flux at the interface `j + 1/2` that `rhsInPlace` uses: `interfaceFluxAt` of the reader
`Stencil.read bc h u` with the speed `globalSpeed law u`. -/
noncomputable def fluxAt {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (bc : Boundary ℝ)
    (h : ℝ) (u : ℝ^[n]) (j : ℤ) : ℝ :=
  Impl.FinDiff.interfaceFluxAt law scheme (Impl.FinDiff.globalSpeed law u) (Stencil.read bc h u) j

/-- Entry `i` of `rhsInPlace` is `-(F i - F (i - 1)) / h`, `F = fluxAt`, whatever `dst` was.
Proof: routine (`forAllIn'_rco_result` on the `MProd` state: after `k` passes the entries `< k`
are written and the carried flux is `F (k - 1)`; the direct reads of the interior are
`read_eq_get`). -/
theorem rhsInPlace_get_impl {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ)
    (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n]) (i : Fin n) :
    (Impl.FinDiff.rhsInPlace law scheme bc h u dst).get i =
      -(fluxAt law scheme bc h u (i : ℤ) - fluxAt law scheme bc h u ((i : ℤ) - 1)) / h := by
  unfold Impl.FinDiff.rhsInPlace
  simp only [Id.run, pure, bind]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result
    (Q := fun s : MProd (ℝ^[n]) ℝ =>
      s.fst.get i =
        -(fluxAt law scheme bc h u (i : ℤ) - fluxAt law scheme bc h u ((i : ℤ) - 1)) / h)
    0 n (Nat.zero_le _) _ _
    (fun k s => (∀ j : Fin n, (j : ℕ) < k →
      s.fst.get j =
        -(fluxAt law scheme bc h u (j : ℤ) - fluxAt law scheme bc h u ((j : ℤ) - 1)) / h) ∧
      s.snd = fluxAt law scheme bc h u ((k : ℤ) - 1)) ?_ ?_ ?_
  · refine ⟨fun j hj => by omega, ?_⟩
    simp [fluxAt]
  · intro k hk s hs
    have hkn : k < n := (Std.Rco.mem_iff.mp hk).2
    have hF : (if hh : 2 ≤ k ∧ k + 3 < n then
        Impl.FinDiff.interfaceFlux law scheme (Impl.FinDiff.globalSpeed law u)
          (u.get ⟨k - 2, by omega⟩) (u.get ⟨k - 1, by omega⟩) (u.get ⟨k, by omega⟩)
          (u.get ⟨k + 1, by omega⟩) (u.get ⟨k + 2, by omega⟩) (u.get ⟨k + 3, by omega⟩)
      else Impl.FinDiff.interfaceFluxAt law scheme (Impl.FinDiff.globalSpeed law u)
        (Stencil.read bc h u) (k : ℤ)) = fluxAt law scheme bc h u (k : ℤ) := by
      split
      · rename_i hh
        simp only [fluxAt, Impl.FinDiff.interfaceFluxAt]
        rw [read_eq_get bc h u (k - 2) (by omega) _ (by omega),
          read_eq_get bc h u (k - 1) (by omega) _ (by omega),
          read_eq_get bc h u k (by omega) _ rfl,
          read_eq_get bc h u (k + 1) (by omega) _ (by omega),
          read_eq_get bc h u (k + 2) (by omega) _ (by omega),
          read_eq_get bc h u (k + 3) (by omega) _ (by omega)]
      · rfl
    obtain ⟨hs1, hs2⟩ := hs
    simp only [hF]
    refine ⟨fun j hj => ?_, by simp⟩
    by_cases hjk : (j : ℕ) = k
    · have : j = ⟨k, hkn⟩ := Fin.ext hjk
      subst this
      simp only [get_set_self, hs2]
    · have hne : (⟨k, hkn⟩ : Fin n) ≠ j := fun e => hjk (by rw [← e])
      simp only [get_set_of_ne _ _ hne]
      exact hs1 j (by omega)
  · intro s hs
    exact hs.1 i i.2

/-- Entry `i` of `rhsInPlace` is the Theory flux difference of the scheme flux of the reader
`Stencil.read bc h u`, with the speed `maxⱼ |f' uⱼ|`.
Proof: routine (`rhsInPlace_get_impl`, `interfaceFlux_real`, `globalSpeed_real`). -/
theorem rhsInPlace_get {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (bc : Boundary ℝ)
    (h : ℝ) (u dst : ℝ^[n]) (i : Fin n) :
    (Impl.FinDiff.rhsInPlace law scheme bc h u dst).get i =
      Theory.FinDiff.fluxDifference
        (schemeFlux law scheme
          (Theory.FinDiff.globalSpeed law.speed (fun j : Fin n => u.get j))
          (Stencil.read bc h u)) h i := by
  rw [rhsInPlace_get_impl]
  have hF : ∀ j : ℤ, fluxAt law scheme bc h u j =
      schemeFlux law scheme (Theory.FinDiff.globalSpeed law.speed (fun j : Fin n => u.get j))
        (Stencil.read bc h u) j := fun j => by
    rw [← globalSpeed_real]
    exact interfaceFlux_real law scheme _ (Stencil.read bc h u) j
  simp only [Theory.FinDiff.fluxDifference, hF]

/-- The in-place variant ignores the contents of the buffer.
Proof: routine (`rhsInPlace_get_impl` for the buffer and for `0`). -/
theorem rhsInPlace_eq {n : ℕ} (law : ConservationLaw ℝ) (scheme : Scheme ℝ) (bc : Boundary ℝ)
    (h : ℝ) (u dst : ℝ^[n]) :
    SciLeanReborn.FinDiff.rhsInPlace law scheme bc h u dst =
      SciLeanReborn.FinDiff.rhs law scheme bc h u := by
  refine Tensor.ext fun i => ?_
  simp only [Tensor.getElem_eq_get]
  exact (rhsInPlace_get_impl law scheme bc h u dst i).trans
    (rhsInPlace_get_impl law scheme bc h u 0 i).symm

end SciLeanReborn.Spec.FinDiff
