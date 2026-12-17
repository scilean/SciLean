/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLeanExamples.Schrodinger
import SciLeanTests.Check

/-!
# Run-time tests of `SciLeanExamples/Schrodinger.lean`

The ground state of $-ψ''/2 + V ψ$ with period `L = 1`, computed by `groundState` on `n` nodes by
inverse iteration, at `Float`. The discretization error of the second difference is of order `h²`
with `h = 1/n`, so every check refines `n = 16, 32, 64, 128` and compares errors.

**(i) Mathieu.** For `V x = lam cos (2 π x)` the energy is `π² a₀(lam / π²) / 2`, with `a₀` the
Mathieu characteristic value `scipy.special.mathieu_a(0, q)` (`reference/plan_values.py`: `lam = 1`
gives `-0.025301920999204322`, `lam = 4` gives `-0.3982664528096747`). The test checks that the
error is at most `K h²` and that the observed order `log₂ (e_n / e_{2n})` is `2` within `0.15`.

**(ii) The demo potential** `V lam x = lam cos (2 π x) + cos (4 π x)` of the module doc of
`SciLeanExamples/Schrodinger.lean`, `lam = 1`: the energy is `-0.030692439159253963` and its
derivative in `lam` is `-0.04866985945818994` (a Fourier–Galerkin computation in the same script,
agreeing with the Mathieu values to `1e-14`). The test checks, for both the computed energy and
`expect (dV lam)`, the order `2` as in (i); that `expect (dV lam)` agrees with the centred
difference `(E (lam + δ) - E (lam - δ)) / (2 δ)` of the computed energies at the same grid (the
discrete Hellmann–Feynman theorem; the difference is `O(δ²)` and `δ = 1e-3`); that the
energy after the `100` default iterations agrees with the energy after `150` iterations to
`1e-12` (the iteration has converged), that every state entry is positive and that `h ∑ uᵢ² = 1`.

**(iii) The compiled maps.** The grids above are below the sizes from which NumLean runs `Tensor.map`,
`zipWith` and `mapMax` as compiled kernels (400 entries, for `mapMax` about 128). At `n = 400` and `1001`
the test compares the entrywise operations of the example with plain loops, bit for bit, and the energy
with the exact one. Three kernels are compiled at run time (`hadamard`, the diagonal of `bands`,
`maxAbsEntry`); those of `maxEntry` and `minEntry` are compiled with NumLean. With `NUMLEAN_JIT=off` or
without a C compiler the three run as loops and the test still passes; `NUMLEAN_JIT=warn` prints the
kernels that are compiled or loaded.
-/

open NumLean SciLean SciLean.Examples.Schrodinger

namespace SciLeanTests.Schrodinger

def pi : Float := 3.141592653589793

def mathieuV (lam x : Float) : Float := lam * Float.cos (2 * pi * x)

def demoV (lam x : Float) : Float := lam * Float.cos (2 * pi * x) + Float.cos (4 * pi * x)

def demoDV (_lam x : Float) : Float := Float.cos (2 * pi * x)

/-- The grids of the refinement. -/
def grids : List Nat := [16, 32, 64, 128]

/-- `log₂ (e / e')`: the observed order. -/
def order (e e' : Float) : Float := Float.log (e / e') / Float.log 2

/-- Checks that the errors `es` of the refinement `grids` are at most `K h²` and that consecutive
observed orders are within `0.15` of `2`. -/
def checkOrder (name : String) (K : Float) (es : List Float) : IO Unit := do
  for (n, e) in grids.zip es do
    let h := 1 / n.toFloat
    expect s!"{name}: error at n = {n} is at most K h²" (e ≤ K * h ^ 2) s!"{e} vs {K * h ^ 2}"
  for ((e, e'), n) in (es.zip es.tail).zip grids do
    let p := order e e'
    expect s!"{name}: observed order at n = {n} is 2" ((p - 2).abs ≤ 0.15) s!"{p}"
  IO.println s!"schrodinger {name}: errors {es}, orders {(es.zip es.tail).map fun (e, e') => order e e'}"

/-- (i) The Mathieu check. -/
def testMathieu : IO Unit := do
  for (lam, want, K) in [(1.0, -0.025301920999204322, 0.1), (4.0, -0.3982664528096747, 1.5)] do
    let es := grids.map fun n => ((groundState (mathieuV lam) 1 n).energy - want).abs
    checkOrder s!"Mathieu lam = {lam}" K es

/-- The computed energy of the demo potential. -/
def demoEnergy (lam : Float) (n : Nat) : Float := (groundState (demoV lam) 1 n).energy

/-- (ii) The demo potential. -/
def testDemo : IO Unit := do
  let wantE := -0.030692439159253963
  let wantD := -0.04866985945818994
  checkOrder "demo energy" 0.5 (grids.map fun n => (demoEnergy 1 n - wantE).abs)
  checkOrder "demo expect" 0.5
    (grids.map fun n => ((groundState (demoV 1) 1 n).expect (demoDV 1) 1 - wantD).abs)
  let δ := 1e-3
  for n in grids do
    let g := groundState (demoV 1) 1 n
    let fd := (demoEnergy (1 + δ) n - demoEnergy (1 - δ) n) / (2 * δ)
    let ex := g.expect (demoDV 1) 1
    expect s!"demo n = {n}: expect against the centred difference" ((ex - fd).abs ≤ 1e-6)
      s!"{ex} vs {fd}"
    let g150 := groundState (demoV 1) 1 n 150
    expect s!"demo n = {n}: energy after 100 and 150 iterations" ((g.energy - g150.energy).abs ≤ 1e-12)
      s!"{g.energy} vs {g150.energy}"
    let mut s2 := 0.0
    for i in List.finRange n do
      let x := g.state[i]
      expect s!"demo n = {n}: entry {i.val} is positive" (x > 0) s!"{x}"
      s2 := s2 + x ^ 2
    expect s!"demo n = {n}: normalized" ((s2 / n.toFloat - 1).abs ≤ 1e-12)
      s!"{s2 / n.toFloat}"

/-- Checks that `x[i]` and `want i` have the same bits for every `i`. -/
def checkBits (name : String) {n : Nat} (x : Float^[n]) (want : Fin n → Float) : IO Unit := do
  for i in List.finRange n do
    expect s!"{name} n = {n}: entry {i.val}" (x[i].toBits == (want i).toBits) s!"{x[i]} vs {want i}"

/-- (iii) The compiled maps. -/
def testCompiledMaps : IO Unit := do
  for n in [400, 1001] do
    let a : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin (i.1.toFloat * 0.37)
    let b : Float^[n] := Tensor.ofFn fun i : Fin n => Float.cos (i.1.toFloat * 1.7) - 0.2
    checkBits "hadamard" (Impl.Examples.Schrodinger.hadamard a b) fun i => a[i] * b[i]
    let h := 1 / n.toFloat
    let σ := -1.3
    let t := FinDiff.Stencil.tridiagonal FinDiff.Stencil.secondCentral2 .periodic h n
    checkBits "diagonal of the bands" (Impl.Examples.Schrodinger.bands a h σ).2.1 fun i =>
      -(1 / 2) * t.2.1[i] + (a[i] - σ)
    -- The extreme entry at the start, inside and at the end, with either sign.
    for k in [0, 1, n / 2, n - 2, n - 1] do
      for v in [2.5, -2.5] do
        let x : Float^[n] := Tensor.ofFn fun i : Fin n => if i.1 == k then v else a[i]
        let mut hi := Float.neg (1 / 0)
        let mut lo := 1 / 0
        let mut abs := 0.0
        for i in List.finRange n do
          hi := if x[i] > hi then x[i] else hi
          lo := if x[i] < lo then x[i] else lo
          abs := if x[i].abs > abs then x[i].abs else abs
        for (name, got, want) in [("maxEntry", Impl.Examples.Schrodinger.maxEntry x, hi),
            ("minEntry", Impl.Examples.Schrodinger.minEntry x, lo),
            ("maxAbsEntry", Impl.Examples.Schrodinger.maxAbsEntry x, abs)] do
          expect s!"{name} n = {n}, {v} at {k}" (got.toBits == want.toBits) s!"{got} vs {want}"
    let e := (demoEnergy 1 n - -0.030692439159253963).abs
    expect s!"demo energy: error at n = {n} is at most K h²" (e ≤ 0.5 * h ^ 2) s!"{e}"
    IO.println s!"schrodinger maps n = {n}: equal to loops, demo energy error {e}"

/-- All the tests of this module. -/
def run : IO Unit := do
  testMathieu
  testDemo
  testCompiledMaps

end SciLeanTests.Schrodinger
