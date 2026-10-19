module

public import SciLeanReborn.FiniteDifferences.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Impl.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Theory.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Fluxes
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: limiters, fluxes, global speed and CFL step at `ℝ`

The Impl functions of `Internal/Impl/ConservationLaws.lean` against the Theory definitions of
`Internal/Theory/ConservationLaws.lean`.

* `limiterKind`, `fluxThy`: the Theory counterparts of a `Limiter` and of a `Flux`.
* `limiterPhi_real`, `fluxEval_real`: the Impl formulas are the Theory ones.
* `globalSpeed_real`: the loop returns `⨆ i, |f' uᵢ|` (invariant: after `k` passes `acc ≤ c`
  iff `0 ≤ c` and `|f' uⱼ| ≤ c` for `j < k`), `cflStep_real`.
* `Flux.eval_self`, …, `cflStep_speed_le`: the statements of `ConservationLawsSpec.lean` about
  the fluxes, the limiters, the global speed and the CFL step.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result)

/-- The Theory limiter of a `Limiter`. -/
def limiterKind : Limiter → Theory.FinDiff.LimiterKind
  | .minmod => .minmod
  | .vanLeer => .vanLeer
  | .superbee => .superbee
  | .mc => .mc
  | .none => .none

/-- The Theory flux of a `Flux` through the interface with the states `a`, `b`: Lax–Friedrichs
with the speed `α'`, with `α`, or the Rusanov flux. -/
noncomputable def fluxThy (flux : Flux ℝ) (law : ConservationLaw ℝ) (α a b : ℝ) : ℝ :=
  match flux with
  | .laxFriedrichs α' => Theory.FinDiff.laxFriedrichs law.flux α' a b
  | .globalLaxFriedrichs => Theory.FinDiff.laxFriedrichs law.flux α a b
  | .rusanov => Theory.FinDiff.rusanov law.flux law.speed a b

/-- At `ℝ`, `limiterPhi` is the Theory limiter.
Proof: routine (case analysis on the limiter). -/
theorem limiterPhi_real (lim : Limiter) (r : ℝ) :
    Impl.FinDiff.limiterPhi lim r = Theory.FinDiff.limiterPhi (limiterKind lim) r := by
  cases lim <;>
    simp [Impl.FinDiff.limiterPhi, Theory.FinDiff.limiterPhi, limiterKind]

/-- At `ℝ`, `fluxEval` is the Theory flux `fluxThy`.
Proof: routine (case analysis on the flux). -/
theorem fluxEval_real (flux : Flux ℝ) (law : ConservationLaw ℝ) (α a b : ℝ) :
    Impl.FinDiff.fluxEval flux law α a b = fluxThy flux law α a b := by
  cases flux <;>
    simp [Impl.FinDiff.fluxEval, fluxThy, Impl.FinDiff.laxFriedrichsFlux,
      Theory.FinDiff.laxFriedrichs, Theory.FinDiff.rusanov]

/-- The loop of `globalSpeed` returns the supremum `⨆ i, |f' uᵢ|`.
Proof: routine (`forAllIn'_rco_result` with the invariant "`acc ≤ c` iff `0 ≤ c` and `|f' uⱼ| ≤ c`
for `j < k`", for all `c`; the supremum has the same characterization). -/
theorem globalSpeed_real {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) :
    Impl.FinDiff.globalSpeed law u =
      Theory.FinDiff.globalSpeed law.speed (fun i : Fin n => u.get i) := by
  unfold Impl.FinDiff.globalSpeed
  simp only [Id.run, pure, bind]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) 0 _
    (fun k s => ∀ c : ℝ, s ≤ c ↔ 0 ≤ c ∧ ∀ j : Fin n, (j : ℕ) < k → |law.speed (u.get j)| ≤ c)
    (fun s => s = Theory.FinDiff.globalSpeed law.speed (fun i : Fin n => u.get i)) ?_ ?_ ?_
  · intro c
    simp
  · intro k hk s hs c
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    simp only [SciLeanReborn.Spec.LinearAlgebra.rmax_real, SciLeanReborn.Spec.LinearAlgebra.rabs_real,
      max_le_iff, hs c]
    constructor
    · rintro ⟨⟨h0, hj⟩, hk⟩
      refine ⟨h0, fun j hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
      · exact hj j h
      · have : j = ⟨k, hk'⟩ := Fin.ext h
        subst this; exact hk
    · rintro ⟨h0, hj⟩
      exact ⟨⟨h0, fun j hj' => hj j (by omega)⟩, hj ⟨k, hk'⟩ (by simp)⟩
  · intro s hs
    refine le_antisymm ((hs _).mpr ⟨Theory.FinDiff.globalSpeed_nonneg _ _, fun j _ =>
      Theory.FinDiff.abs_le_globalSpeed law.speed (fun i : Fin n => u.get i) j⟩) ?_
    have h := (hs s).mp le_rfl
    exact Real.iSup_le (fun j => h.2 j j.2) h.1

/-- At `ℝ`, `cflStep` is the Theory step (the test `α ≤ 0` is `α = 0` since `α ≥ 0`).
Proof: routine (`globalSpeed_real`, `globalSpeed_nonneg`). -/
theorem cflStep_real {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) (h cfl : ℝ) :
    Impl.FinDiff.cflStep law u h cfl =
      Theory.FinDiff.cflStep law.speed (fun i : Fin n => u.get i) h cfl := by
  have hnn := Theory.FinDiff.globalSpeed_nonneg law.speed (fun i : Fin n => u.get i)
  unfold Impl.FinDiff.cflStep Theory.FinDiff.cflStep
  simp only [globalSpeed_real, SciLeanReborn.Spec.LinearAlgebra.rle_real, decide_eq_true_eq]
  exact if_congr ⟨fun h => le_antisymm h hnn, fun h => h.le⟩ rfl rfl

/-! ### The statements of `ConservationLawsSpec.lean` -/

namespace Flux

/-- The fluxes are consistent: `F(u, u) = f(u)`.
Proof: routine (`fluxEval_real`, `laxFriedrichs_self`, `rusanov_self`). -/
theorem eval_self (flux : Flux ℝ) (law : ConservationLaw ℝ) (α u : ℝ) :
    flux.eval law α u u = law.flux u := by
  change Impl.FinDiff.fluxEval flux law α u u = _
  rw [fluxEval_real]
  cases flux
  · exact Theory.FinDiff.laxFriedrichs_self _ _ _
  · exact Theory.FinDiff.laxFriedrichs_self _ _ _
  · exact Theory.FinDiff.rusanov_self _ _ _

/-- `laxFriedrichs α'` is the Theory flux.
Proof: routine (`fluxEval_real`). -/
theorem eval_laxFriedrichs (law : ConservationLaw ℝ) (α' α a b : ℝ) :
    (Flux.laxFriedrichs α' : Flux ℝ).eval law α a b =
      Theory.FinDiff.laxFriedrichs law.flux α' a b :=
  fluxEval_real (.laxFriedrichs α') law α a b

/-- `globalLaxFriedrichs` is Lax–Friedrichs with the speed argument `α`.
Proof: routine (`fluxEval_real`). -/
theorem eval_globalLaxFriedrichs (law : ConservationLaw ℝ) (α a b : ℝ) :
    (Flux.globalLaxFriedrichs : Flux ℝ).eval law α a b =
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a b :=
  fluxEval_real .globalLaxFriedrichs law α a b

/-- Rusanov is Lax–Friedrichs with the local speed.
Proof: routine (`fluxEval_real`). -/
theorem eval_rusanov (law : ConservationLaw ℝ) (α a b : ℝ) :
    (Flux.rusanov : Flux ℝ).eval law α a b =
      Theory.FinDiff.rusanov law.flux law.speed a b :=
  fluxEval_real .rusanov law α a b

/-- Lax–Friedrichs is nondecreasing in the left state when `α ≥ sup |f'|` on the range.
Proof: routine (`eval_laxFriedrichs`, `laxFriedrichs_mono_left`). -/
theorem eval_laxFriedrichs_mono_left (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |law.speed x| ≤ α) (a a' b : ℝ) (ha : a ∈ Set.Icc lo hi)
    (ha' : a' ∈ Set.Icc lo hi) (hle : a ≤ a') :
    (Flux.laxFriedrichs α : Flux ℝ).eval law α a b ≤
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a' b := by
  rw [eval_laxFriedrichs, eval_laxFriedrichs]
  exact Theory.FinDiff.laxFriedrichs_mono_left _ _ hf α lo hi hα a a' b ha ha' hle

/-- Lax–Friedrichs is nonincreasing in the right state when `α ≥ sup |f'|` on the range.
Proof: routine (`eval_laxFriedrichs`, `laxFriedrichs_anti_right`). -/
theorem eval_laxFriedrichs_anti_right (law : ConservationLaw ℝ)
    (hf : ∀ x, HasDerivAt law.flux (law.speed x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |law.speed x| ≤ α) (a b b' : ℝ) (hb : b ∈ Set.Icc lo hi)
    (hb' : b' ∈ Set.Icc lo hi) (hle : b ≤ b') :
    (Flux.laxFriedrichs α : Flux ℝ).eval law α a b' ≤
      (Flux.laxFriedrichs α : Flux ℝ).eval law α a b := by
  rw [eval_laxFriedrichs, eval_laxFriedrichs]
  exact Theory.FinDiff.laxFriedrichs_anti_right _ _ hf α lo hi hα a b b' hb hb' hle

end Flux

/-- The global speed is the Theory maximum `maxᵢ |f' uᵢ|`.
Proof: routine (`globalSpeed_real`). -/
theorem ConservationLaw.globalSpeed_eq {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) :
    law.globalSpeed u = Theory.FinDiff.globalSpeed law.speed (fun i : Fin n => u[i]) :=
  globalSpeed_real law u

namespace Limiter

/-- The limiters vanish for `r ≤ 0`.
Proof: routine (`limiterPhi_real`, `limiterPhi_nonpos`). -/
theorem phi_nonpos (lim : Limiter) (r : ℝ) (hr : r ≤ 0) : lim.phi r = 0 :=
  (limiterPhi_real lim r).trans (Theory.FinDiff.limiterPhi_nonpos _ r hr)

/-- Every limiter is nonnegative.
Proof: routine (`limiterPhi_real`, `limiterPhi_nonneg`). -/
theorem phi_nonneg (lim : Limiter) (r : ℝ) : 0 ≤ lim.phi r :=
  (Theory.FinDiff.limiterPhi_nonneg _ r).trans_eq (limiterPhi_real lim r).symm

/-- The upper edge of Sweby's region.
Proof: routine (`limiterPhi_real`, `limiterPhi_le`). -/
theorem phi_le (lim : Limiter) (r : ℝ) (hr : 0 ≤ r) : lim.phi r ≤ min (2 * r) 2 :=
  (limiterPhi_real lim r).trans_le (Theory.FinDiff.limiterPhi_le _ r hr)

/-- A limiter other than `none` has `φ(1) = 1`.
Proof: routine (`limiterPhi_real`, `limiterPhi_one`). -/
theorem phi_one (lim : Limiter) (hlim : lim ≠ .none) : lim.phi (1 : ℝ) = 1 :=
  (limiterPhi_real lim 1).trans
    (Theory.FinDiff.limiterPhi_one _ (by cases lim <;> simp_all [limiterKind]))

/-- `none` is the piecewise-constant reconstruction: `φ ≡ 0`.
Proof: routine (`limiterPhi_real`). -/
theorem phi_none (r : ℝ) : Limiter.none.phi r = 0 :=
  limiterPhi_real .none r

end Limiter

/-- `cflStep` keeps `τ |f' uᵢ| ≤ cfl · h` for every node.
Proof: routine (`cflStep_real`, `cflStep_mul_le`). -/
theorem cflStep_speed_le {n : ℕ} (law : ConservationLaw ℝ) (u : ℝ^[n]) (h cfl : ℝ)
    (hh : 0 < h) (hc : 0 ≤ cfl) (i : Fin n) :
    SciLeanReborn.FinDiff.cflStep law u h cfl * |law.speed u[i]| ≤ cfl * h :=
  (congrArg (· * _) (cflStep_real law u h cfl)).trans_le
    (Theory.FinDiff.cflStep_mul_le law.speed (fun i : Fin n => u.get i) h cfl hh hc i)

end SciLeanReborn.Spec.FinDiff
