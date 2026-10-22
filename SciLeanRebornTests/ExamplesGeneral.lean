import SciLeanReborn
import SciLeanReborn.ExamplesGeneral
import SciLeanRebornTests.Check

/-!
# Run-time tests of `SciLeanReborn/ExamplesGeneral.lean`: linear acoustics on a product state

The model (`Examples.acousticOp`): `L (u, p) = (ν Δₕ u - G p, -c² D u)` on the staggered grid of
`(0, 1)` with walls, `u : Float^[31]` at the faces `xᵢ = (i + 1) h`, `p : Float^[32]` at the cell
centres `xⱼ = (j + 1/2) h`, `h = 1/32`. Here `c = 2`.

**(i) `Examples.acoustic` against the exact semi-discrete mode.** For `ν = 0` the mode
`p = a(t) cos (π xⱼ)`, `u = b(t) sin (π xᵢ)` is invariant. With `θ = π h / 2`:
* `(G p)ᵢ = a (cos (π (xᵢ + h/2)) - cos (π (xᵢ - h/2))) / h = -a sin (π xᵢ) · 2 sin θ / h`;
* `(D u)ⱼ = b (sin (π (xⱼ + h/2)) - sin (π (xⱼ - h/2))) / h = b cos (π xⱼ) · 2 sin θ / h`, also at
  the first and last cell, where `sin (π x₋₁) = sin 0 = 0 = sin π = sin (π xₙ)` is the wall value.

With `s = 2 sin θ / h` the system is `b' = s a`, `a' = -c² s b`, so `a'' = -c² s² a`: with
`a(0) = 1`, `b(0) = 0` it is `a = cos (ω t)`, `b = sin (ω t) / c` for `ω = c s = (2 c / h) sin (π h / 2)`.
The test compares every stored state of `acoustic` with `p = cos (ω t) cos (π xⱼ)`,
`u = sin (ω t) / c · sin (π xᵢ)` within the global error of the step size control: every accepted
step has a weighted RMS error `≤ 1` over the `63` flat components, i.e. `‖e‖₂ ≤ √63 (atol + rtol)`
(all components are `≤ 1`), and the errors of the steps add up (the system is skew, so they are not
amplified): `‖x - x_exact‖₂ ≤ δ := steps · √63 · (atol + rtol)` (twice that as the safety factor).
The energy `E = ½ ‖u‖² + ½ ‖p‖² / c²` of the exact mode is constant (`(n + 1) / (4 c²)`, as
`∑ sin² (π xᵢ) = ∑ cos² (π xⱼ) = (n + 1) / 2`), so `|E - E₀| ≤ √(2 E₀) δ + δ²/2` for the stored
states (`c = 2`, so `‖(u, p)‖_W ≤ ‖(u, p)‖₂`). With `ν > 0` the energy decreases by `∫ ν ‖G u‖²`:
the test checks that the energy at the stored states does not increase beyond that error from one
state to the next and that it has decayed by the end.

**(ii) The flat twin.** `ODE.solve` on `Float^[63]`, components `u` then `p` (the flat order of the
product), with the same arithmetic: the operator of the twin evaluates the same scalar functions
(`acousticFaceRate`, `acousticCellRate`) on the same values. The default error norm is the
weighted RMS norm over the flat storage in both, so `steps`, `evals`, `ts` and all states are
bitwise equal.

**(iii) `Examples.acousticStep`**: the status is `converged`; the residual `b - (I - τ L) x`
recomputed here is below `rtol ‖b‖`; the solution agrees within `1e-10` with `LU.factor` /
`LU.solve` of the dense `63 × 63` matrix of `I - τ L` at the flat twin (assembled from the images
of the unit vectors); GMRES on the flat twin takes the same number of iterations with the same
values within `1e-12`. The inner product of the product sums the two blocks separately, so the
values are not bitwise equal.
-/

namespace SciLeanRebornTests.ExamplesGeneral

open NumLean SciLeanReborn SciLeanReborn.Examples

/-- The product state of the test, `n = 31`. -/
abbrev PS := Float^[31] × Float^[31 + 1]

/-- The flat twin, components `u₀ … u₃₀ p₀ … p₃₁`. -/
abbrev FS := Float^[2 * 31 + 1]

/-- The flat form of a product state: velocities, then pressures. -/
def flatten (x : PS) : FS :=
  Tensor.ofFn fun i : Fin 63 =>
    if h : i.val < 31 then x.1[(⟨i.val, h⟩ : Fin 31)] else x.2[(⟨i.val - 31, by omega⟩ : Fin 32)]

/-- The operator `L` on the flat twin, from the same scalar functions as `acousticOp`. -/
def flatOp (ν c : Float) (x : FS) : FS :=
  let h := acousticSpacing 31
  let u : Fin 31 → Float := fun k => x[(⟨k.val, by omega⟩ : Fin 63)]
  let p : Fin (31 + 1) → Float := fun k => x[(⟨31 + k.val, by omega⟩ : Fin 63)]
  Tensor.ofFn fun i : Fin 63 =>
    if hi : i.val < 31 then acousticFaceRate 31 ν h u p ⟨i.val, hi⟩
    else acousticCellRate 31 c h u ⟨i.val - 31, by omega⟩

/-- The tolerances of `Examples.acoustic`. -/
def cfg : ODE.Config Float := { rtol := 1e-8, atol := 1e-10 }

/-- The sound speed of the tests. -/
def cs : Float := 2

/-- A number in scientific notation with three digits (`0` for `0`). -/
def sci (x : Float) : String :=
  if x == 0 then "0" else
    let e := Float.floor (Float.log10 x.abs)
    let m := Float.round (x / Float.pow 10 e * 100) / 100
    s!"{m}e{e.toInt64.toInt}"

/-- The largest componentwise distance of two flat states. -/
def dist (a b : FS) : Float :=
  (List.finRange 63).foldl (fun m i => max m (a[i] - b[i]).abs) 0

/-- The largest componentwise distance of two product states. -/
def distP (a b : PS) : Float := dist (flatten a) (flatten b)

/-- The exact semi-discrete standing wave of `ν = 0`. -/
def exact (t : Float) : PS :=
  let h := acousticSpacing 31
  let pi := 3.141592653589793
  let ω := 2 * cs / h * Float.sin (pi * h / 2)
  (Tensor.ofFn fun i : Fin 31 =>
      Float.sin (ω * t) / cs * Float.sin (pi * ((i.val.toFloat + 1) * h)),
   Tensor.ofFn fun j : Fin (31 + 1) =>
      Float.cos (ω * t) * Float.cos (pi * ((j.val.toFloat + 0.5) * h)))

/-- The energy `½ ‖u‖² + ½ ‖p‖² / c²`. -/
def energy (x : PS) : Float :=
  let f := flatten x
  0.5 * (List.finRange 63).foldl (fun s i =>
    s + (if i.val < 31 then 1 else 1 / (cs * cs)) * (f[i] * f[i])) 0

/-- Bitwise (`==`) equality of two flat states. -/
def same (a b : FS) : Bool := (List.finRange 63).all fun i => a[i] == b[i]

/-- Bitwise equality of an array of product states and one of flat states. -/
def sameArr (a : Array PS) (b : Array FS) : Bool :=
  a.size == b.size && (List.range a.size).all fun i => same (flatten a[i]!) b[i]!

/-- The bound for the global error of a run with `steps` accepted steps (see the module docstring),
in the Euclidean norm. -/
def globalBound (steps : ℕ) : Float :=
  2 * steps.toFloat * Float.sqrt 63 * (cfg.atol + cfg.rtol)

/-- (i) and (ii): `acoustic` against the exact mode and the flat twin. -/
def testAcoustic : IO Unit := do
  let flatInit := flatten (acousticInit 31)
  -- the standing wave at `t = 0` is the initial state
  expectNear "acousticInit = exact 0" (distP (acousticInit 31) (exact 0)) 0 1e-15
  -- `ν = 0`, `t1 = 1` (one period of the mode: `ω ≈ 2 π`)
  let r := acoustic 31 0 cs 1
  let steps := r.steps
  let δ := globalBound steps
  let e0 := energy (acousticInit 31)
  let tolE := Float.sqrt (2 * e0) * δ + δ * δ / 2
  let err := (List.range r.ts.size).foldl (fun m i => max m (distP r.xs[i]! (exact r.ts[i]!))) 0
  let drift := (List.range r.ts.size).foldl (fun m i => max m (energy r.xs[i]! - e0).abs) 0
  IO.println s!"acoustic ν=0: steps {steps}, evals {r.evals}, max |x - exact| {sci err} \
    (bound {sci δ}), max |E - E₀| {sci drift} (bound {sci tolE}), E₀ {e0}"
  expect "acoustic ν=0 success" (r.status == .success && r.t == 1)
  expect "acoustic ν=0 vs exact mode" (err ≤ δ) s!"{err}"
  expect "acoustic ν=0 energy conserved" (drift ≤ tolE) s!"{drift}"
  -- the energy of the exact mode is `(n + 1) / (4 c²)`
  expectNear "acoustic E₀ = (n+1)/(4c²)" e0 (32 / (4 * cs * cs)) 1e-12
  -- (ii) the flat twin: the same steps, evals and states, bit for bit
  let rf := ODE.solve (fun _ u => flatOp 0 cs u) 0 1 flatInit .dopri5 cfg
  expect "acoustic ν=0 = flat: steps, evals, status"
    (r.steps == rf.steps && r.evals == rf.evals && r.status == rf.status)
    s!"{r.steps}, {r.evals} vs {rf.steps}, {rf.evals}"
  expect "acoustic ν=0 = flat: ts, t" (r.ts == rf.ts && r.t == rf.t)
  expect "acoustic ν=0 = flat: states bitwise" (sameArr r.xs rf.xs && sameArr r.dxs rf.dxs)
  IO.println s!"acoustic ν=0 = flat twin: steps {rf.steps}, evals {rf.evals}, states bitwise equal"
  -- `ν > 0`: the energy does not increase (beyond the error) and decays
  let ν := 0.02
  let rv := acoustic 31 ν cs 1
  let δv := globalBound rv.steps
  let tolv := Float.sqrt (2 * e0) * δv + δv * δv / 2
  let es := rv.xs.map energy
  let rise := (List.range (es.size - 1)).foldl (fun m i => max m (es[i + 1]! - es[i]!)) (-1)
  let eEnd := es.back!
  IO.println s!"acoustic ν={ν}: steps {rv.steps}, evals {rv.evals}, E(1)/E₀ {eEnd / e0}, \
    max rise between stored states {sci rise} (bound {sci (2 * tolv)})"
  expect "acoustic ν>0 success" (rv.status == .success && rv.t == 1)
  expect "acoustic ν>0 energy does not increase"
    ((List.range es.size).all fun i => es[i]! ≤ e0 + tolv) s!"{rise}"
  expect "acoustic ν>0 energy steps" (rise ≤ 2 * tolv) s!"{rise}"
  expect "acoustic ν>0 energy decays" (eEnd ≤ 0.95 * e0) s!"{eEnd / e0}"
  let rvf := ODE.solve (fun _ u => flatOp ν cs u) 0 1 flatInit .dopri5 cfg
  expect "acoustic ν>0 = flat: steps, evals, status"
    (rv.steps == rvf.steps && rv.evals == rvf.evals && rv.status == rvf.status)
    s!"{rv.steps}, {rv.evals} vs {rvf.steps}, {rvf.evals}"
  expect "acoustic ν>0 = flat: states bitwise"
    (rv.ts == rvf.ts && sameArr rv.xs rvf.xs && sameArr rv.dxs rvf.dxs)
  IO.println s!"acoustic ν={ν} = flat twin: steps {rvf.steps}, evals {rvf.evals}, \
    states bitwise equal"

/-- (iii): `acousticStep` against the recomputed residual, LU and the flat twin. -/
def testStep : IO Unit := do
  let ν := 0.02
  let τ := 0.005
  let rtol := 1e-12
  let b := acousticPulse 31
  let r := acousticStep 31 ν cs τ
  let rm := b - (r.x - τ • acousticOp 31 ν cs r.x)
  let res := RNorm.rnorm rm
  IO.println s!"acousticStep: status {repr r.status}, iterations {r.iterations}, matvecs \
    {r.matvecs}, residual {sci res} (reported {sci r.residualNorm}, threshold \
    {sci (rtol * RNorm.rnorm b)})"
  expect "acousticStep converged" (r.status == .converged) s!"{repr r.status}"
  expect "acousticStep residual ≤ rtol ‖b‖" (res ≤ rtol * RNorm.rnorm b) s!"{res}"
  -- far below the iteration limit
  expect "acousticStep iterations" (r.iterations ≤ 60) s!"{r.iterations}"
  -- the dense matrix of `I - τ L` at the flat twin, assembled from the images of the unit vectors
  let cols : Array FS := (Array.range 63).map fun k =>
    flatOp ν cs (Tensor.ofFn fun i : Fin 63 => if i.val == k then 1 else 0)
  let A : Float^[63, 63] := Tensor.ofFn fun ij : Fin 63 × Fin 63 =>
    (if ij.1 == ij.2 then 1 else 0) - τ * (cols[ij.2.val]!)[ij.1]
  let bf := flatten b
  match LinearAlgebra.LU.factor A with
  | none => throw (IO.userError "acousticStep: LU.factor failed")
  | some f =>
    let xLU := LinearAlgebra.LU.solve f bf
    let d := dist (flatten r.x) xLU
    IO.println s!"acousticStep vs LU: |x - x_LU| {sci d}"
    expect "acousticStep = LU within 1e-10" (d ≤ 1e-10) s!"{d}"
  -- GMRES on the flat twin
  let rf := LinearAlgebra.gmres (K := Float) (fun u => u - τ • flatOp ν cs u) bf 0
    { rtol, maxIter := 10 * 63 } (restart := 30)
  let d := dist (flatten r.x) rf.x
  IO.println s!"acousticStep vs flat GMRES: iterations {r.iterations} (flat {rf.iterations}), \
    matvecs {r.matvecs} ({rf.matvecs}), |x - x_flat| {sci d}"
  expect "acousticStep = flat: status, iterations, matvecs"
    (r.status == rf.status && r.iterations == rf.iterations && r.matvecs == rf.matvecs)
    s!"{r.iterations}, {r.matvecs} vs {rf.iterations}, {rf.matvecs}"
  expect "acousticStep = flat within 1e-12" (d ≤ 1e-12) s!"{d}"

/-- All the tests of this module. -/
def run : IO Unit := do
  testAcoustic
  testStep

end SciLeanRebornTests.ExamplesGeneral
