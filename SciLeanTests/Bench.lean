/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import SciLean
import SciLeanExamples.Usage
import SciLeanExamples.Schrodinger

/-!
# Benchmarks

`lake exe scileanbench [DIR]` reads every `*.json` problem file in `DIR` (default
`SciLeanTests/bench/problems`), sorted by file name, runs it and prints one JSON line per
problem. The problem-file schema and the output line are documented in
`docs/benchmarks.md`.

The catalogue holds the five root-finding rows (`Roots.bisection`, `Roots.brent`, `Roots.secant`,
`Roots.newton`, `Roots.newtonSystem`) on the closed-form functions `cos_minus_x` and `circle_line`,
and the five quadrature rows (`Quad.integrate` on `exp_neg_sq` and `moments`, `Quad.integrateOn`
on the whole line, `Quad.Rule.gaussLegendre`, `Quad.Rule.composite`) and the four interpolation rows
(`Interp.interp1D` with `linear`, `cubicSpline` and `lagrange`, `Interp.Interp2D.eval`), and the seven
optimization rows (`Optim.minimize1D` on `quad_plus_sin`, `Optim.nelderMead`, `Optim.minimizeBFGS`, `Optim.minimize`
with `.lbfgs` (also on the 200-dimensional extended Rosenbrock function) and
`Optim.minimizeNewton` on Rosenbrock, `Optim.minimize` with
`.gradientDescent` on a convex quadratic), the ODE rows (`ODE.solve` with `.dopri5` on
`lotka_volterra`, `van_der_pol` and `decay`, `ODE.solveFinalInPlace` with `.dopri5` and an in-place
right-hand side on the method-of-lines `heat1d`), and the dense solve `LinearAlgebra.LU.factor` with
`LU.solve` on a 100×100 diagonally dominant matrix and the least squares solve `LinearAlgebra.lstsq`
(Householder QR) on a 200×50 matrix, `LinearAlgebra.schur` with `Schur.eigenvalues` on a 100×100
dense nonsymmetric matrix, `LinearAlgebra.svd` (one-sided Jacobi, `U`, `σ` and `V` formed) on a
100×50 dense matrix, `LinearAlgebra.lanczosCoeffs` with `LanczosCoeffs.ritzValues` (60 steps on
the matrix-free 1D Laplacian of size 2000) and `LinearAlgebra.cg` (conjugate gradients on the
matrix-free 1D Laplacian of size 1000 with `b = 1`), and the finite-difference rows
(`FinDiff.Derivatives.gradient` of the 100-dimensional extended Rosenbrock function and
`FinDiff.Derivatives.jacobian` of the 50-dimensional Broyden tridiagonal map, both with `forward1`
and the step `1.4901161193847656e-8`, the formula of `optimize.approx_fprime`), and the grid
operator rows (`FinDiff.laplacian2D` at `512 × 512`, `Examples.poisson2D` at `128 × 128` and
`cgInPlace` on the 2D Laplacian with `b = 1` at `128 × 128`) and the WENO5 reconstruction
(`FinDiff.reconstruct .weno5 .periodic` at `n = 10⁵`) and Burgers' equation by `.weno` and
SSP-RK3 (`ODE.solveFixedFinalInPlace` with `FinDiff.rhsInPlace` at `n = 10⁴` to `t = 1`), the
ground state of the Schrödinger example (`Examples.Schrodinger.groundState`, demo potential, `n = 10⁵`,
100 iterations), all at `Float`. A topic may have several problem
files, `<topic>.json` and `<topic>.<problem>.json`; the `id` of a line is the file stem. A problem
whose `entry`/`function` is not in the catalogue is reported as `unsupported`. Each problem is measured by a warm-up call, the minimum and the median of `repetitions` calls,
results forced.
-/

open Lean NumLean SciLean

namespace SciLeanTests.Bench

/-- A problem file (see `docs/benchmarks.md`). -/
structure Problem where
  /-- The problem id (the file stem), e.g. `roots.brent`. -/
  id : String
  /-- The SciLean entry point, e.g. `Roots.brent`. -/
  entry : String
  /-- The name of the closed-form function, from the catalogue shared by all runners. -/
  function : String
  /-- Bracket, start point, interval, … -/
  args : Json
  /-- Tolerances. -/
  config : Json
  /-- The result field compared with `reference`. -/
  output : String
  /-- The accepted reference value: a number or an array. -/
  reference : Json
  /-- The tolerance of the comparison with `reference`. -/
  tol : Json
  /-- Number of timed calls. -/
  repetitions : Nat

/-- Parse a problem file; every field of the schema is required. -/
def Problem.ofJson (j : Json) : Except String Problem := do
  return {
    id := ← j.getObjValAs? String "id"
    entry := ← j.getObjValAs? String "entry"
    function := ← j.getObjValAs? String "function"
    args := ← j.getObjVal? "args"
    config := ← j.getObjVal? "config"
    output := ← j.getObjValAs? String "output"
    reference := ← j.getObjVal? "reference"
    tol := ← j.getObjVal? "tol"
    repetitions := ← j.getObjValAs? Nat "repetitions" }

/-- What a catalogue entry reports: times in seconds, evaluations of the function, achieved
error against `reference`. -/
structure Measurement where
  /-- Median wall time of one call. -/
  medianS : Float
  /-- Minimum wall time of one call. -/
  minS : Float
  /-- Number of function evaluations in one call. -/
  evals : Nat
  /-- Achieved error against the reference. -/
  error : Float

/-- Time `run`: one warm-up call, then `repetitions` timed calls. Every result is passed through
`force` (a cheap summary of the result, e.g. the root as a `Float`) before the clock is read, so
that the computation cannot be dropped or deferred. Returns the median and the minimum in
seconds, and the last result. -/
def timeRuns {α : Type} (repetitions : Nat) (run : IO α) (force : α → Float) :
    IO (Float × Float × α) := do
  let warm ← run
  if (force warm).isNaN then IO.eprintln "scileanbench: warm-up result is NaN"
  let mut times : Array Float := #[]
  let mut last := warm
  for _ in [0:repetitions] do
    let t0 ← IO.monoNanosNow
    let r ← run
    if (force r).isNaN then IO.eprintln "scileanbench: result is NaN"
    let t1 ← IO.monoNanosNow
    times := times.push ((t1 - t0).toFloat / 1.0e9)
    last := r
  let sorted := times.qsort (· < ·)
  let median := if sorted.isEmpty then 0.0 else sorted[sorted.size / 2]!
  let least := if sorted.isEmpty then 0.0 else sorted[0]!
  return (median, least, last)

/-- Read a required `Float` field of a JSON object. -/
def getFloat (j : Json) (key : String) : IO Float := do
  match j.getObjVal? key >>= Json.getNum? with
  | .ok n => return n.toFloat
  | .error e => throw (IO.userError s!"{key}: {e}")

/-- Read a required array of `Float`s. -/
def getFloats (j : Json) (key : String) : IO (Array Float) := do
  match j.getObjVal? key >>= Json.getArr? with
  | .ok a => a.mapM fun v => match v.getNum? with
    | .ok n => pure n.toFloat
    | .error e => throw (IO.userError s!"{key}: {e}")
  | .error e => throw (IO.userError s!"{key}: {e}")

/-- The tolerances of a problem as a root-finding `Config`; absent fields keep the defaults. -/
def getConfig (p : Problem) : Roots.Config Float :=
  let get (key : String) (d : Float) : Float :=
    match p.config.getObjVal? key >>= Json.getNum? with
    | .ok n => n.toFloat
    | .error _ => d
  { xtol := get "xtol" 0, rtol := get "rtol" 1e-12, ftol := get "ftol" 0 }

/-- The reference value of a scalar problem. -/
def scalarReference (p : Problem) : IO Float :=
  match p.reference.getNum? with
  | .ok n => return n.toFloat
  | .error e => throw (IO.userError s!"reference: {e}")

/-- The closed-form function `cos x - x` and its derivative. -/
def cosMinusX (x : Float) : Float := Float.cos x - x
/-- `d/dx (cos x - x)`. -/
def cosMinusXDeriv (x : Float) : Float := -Float.sin x - 1

/-- Opaque to the optimizer: reads back `x` from a reference, so that a benchmarked call that takes
it as an argument cannot be hoisted out of the timed loop. -/
def hide {α : Type} (x : α) : IO (IO α) := do
  let r ← IO.mkRef x
  return r.get

/-- Time a scalar root finder `solve : Float → Float → Roots.Result Float`; `a`, `b` are the two
arguments from `args` (`a`/`b` or `x0`/`x1`; `b` is ignored by `newton`). `evals` and the error
against the reference are those of the last call. -/
def timeScalar (p : Problem) (a b : Float) (solve : Float → Float → Roots.Result Float) :
    IO Measurement := do
  let ref ← scalarReference p
  let ga ← hide a
  let gb ← hide b
  let run : IO (Roots.Result Float) := do
    let a ← ga
    let b ← gb
    pure (solve a b)
  let (median, least, r) ← timeRuns p.repetitions run (·.x)
  return { medianS := median, minS := least, evals := r.evals, error := (r.x - ref).abs }

/-- The tolerances of a quadrature problem; absent fields keep the defaults of `Quad.Config`. -/
def getQuadConfig (p : Problem) : Quad.Config Float :=
  let get (key : String) (d : Float) : Float :=
    match p.config.getObjVal? key >>= Json.getNum? with
    | .ok n => n.toFloat
    | .error _ => d
  { atol := get "atol" 0, rtol := get "rtol" 1e-8 }

/-- The reference value of a problem whose reference is an array. -/
def arrayReference (p : Problem) : IO (Array Float) :=
  match p.reference.getArr? with
  | .ok a => a.mapM fun v => match v.getNum? with
    | .ok n => pure n.toFloat
    | .error e => throw (IO.userError s!"reference: {e}")
  | .error e => throw (IO.userError s!"reference: {e}")

/-- Read a required natural-number field of a JSON object. -/
def getNat (j : Json) (key : String) : IO Nat :=
  match j.getObjValAs? Nat key with
  | .ok n => return n
  | .error e => throw (IO.userError s!"{key}: {e}")

/-- The closed-form diagonally dominant matrix `A i i = diag`, `A i j = 1 / (1 + |i - j|)`
(`i ≠ j`) and right-hand side `b i = i + 1`; returns the sum of `x` from `LU.factor` and
`LU.solve` (NaN if the factorization fails). -/
def luSolveSum (n : Nat) (diag : Float) : Float :=
  let A : Float^[n, n] := Tensor.ofFn fun ij : Fin n × Fin n =>
    if ij.1 = ij.2 then diag else 1 / (1 + ((ij.1.val : Int) - ij.2.val).natAbs.toFloat)
  let b : Float^[n] := Tensor.ofFn fun i : Fin n => (i.val + 1).toFloat
  match LinearAlgebra.LU.factor A with
  | none => Float.ofScientific 0 true 0 / 0
  | some f =>
    let x := LinearAlgebra.LU.solve f b
    (List.finRange n).foldl (fun s i => s + x[i]) 0

/-- The closed-form tall matrix `A i i = diag`, `A i j = 1 / (1 + |i - j|)` (`i ≠ j`) of size
`m × n` and right-hand side `b i = i + 1`; returns the sum of the least squares solution `x` from
`LinearAlgebra.lstsq` (NaN if it returns `none`). -/
def lstsqSum (m n : Nat) (diag : Float) : Float :=
  let A : Float^[m, n] := Tensor.ofFn fun ij : Fin m × Fin n =>
    if ij.1.val = ij.2.val then diag
    else 1 / (1 + ((ij.1.val : Int) - ij.2.val).natAbs.toFloat)
  let b : Float^[m] := Tensor.ofFn fun i : Fin m => (i.val + 1).toFloat
  match LinearAlgebra.lstsq A b with
  | none => Float.ofScientific 0 true 0 / 0
  | some x => (List.finRange n).foldl (fun s i => s + x[i]) 0

/-- The closed-form dense nonsymmetric matrix `A i j = (((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103)
- 51) / 51` (`n × n`); returns the checksum of `Schur.eigenvalues (schur A cfg)` with `cfg.tol := tol`:
the sum of the real parts (the trace) plus the sum of the absolute imaginary parts (NaN if the
iteration does not converge). -/
def eigenChecksum (n : Nat) (tol : Float) : Float :=
  let A : Float^[n, n] := Tensor.ofFn fun ij : Fin n × Fin n =>
    let i := ij.1.val
    let j := ij.2.val
    (((13 * i + 29 * j + 7 * i * j + 3 * i * i + 11 * j * j) % 103 : Nat).toFloat - 51.0) / 51.0
  let s := LinearAlgebra.schur A { tol := tol }
  if s.status == .converged then
    let e := s.eigenvalues
    (List.finRange n).foldl (fun acc i => acc + e.1[i] + e.2[i].abs) 0
  else Float.ofScientific 0 true 0 / 0

/-- The closed-form dense rectangular matrix `A i j = (((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103)
- 51) / 51` (`m × n`); returns the checksum of `LinearAlgebra.svd A cfg` with `cfg.tol := tol`: the
sum of the singular values (NaN if the sweeps do not converge). -/
def svdChecksum (m n : Nat) (tol : Float) : Float :=
  let A : Float^[m, n] := Tensor.ofFn fun ij : Fin m × Fin n =>
    let i := ij.1.val
    let j := ij.2.val
    (((13 * i + 29 * j + 7 * i * j + 3 * i * i + 11 * j * j) % 103 : Nat).toFloat - 51.0) / 51.0
  let s := LinearAlgebra.svd A { tol := tol }
  if s.status == .converged then (List.finRange n).foldl (fun acc j => acc + s.sigma[j]) 0
  else Float.ofScientific 0 true 0 / 0

/-- The matrix-free 1D Laplacian `tridiag(-1, 2, -1)` of size `n` (Dirichlet ends). -/
def laplacian1d (n : Nat) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    2 * x[i] - (if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0)
      - (if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0)

/-- `k` steps of `LinearAlgebra.lanczosCoeffs` on the matrix-free 1D Laplacian `laplacian1d n` with
`b = 1`, then `LanczosCoeffs.ritzValues` with `cfg.tol := tol`; returns the largest Ritz value (the
last of the ascending values; NaN if the recurrence broke down before `k` steps). -/
def lanczosRitzMax (n k : Nat) (tol : Float) : Float :=
  let b : Float^[n] := Tensor.ofFn fun _ : Fin n => 1
  let c := LinearAlgebra.lanczosCoeffs (laplacian1d n) b k
  if c.steps == k then
    let r := c.ritzValues { tol := tol }
    (List.finRange k).foldl (fun m i => if m < r[i] then r[i] else m)
      (-1.0e300)
  else Float.ofScientific 0 true 0 / 0

/-- `LinearAlgebra.cg` on the matrix-free 1D Laplacian `laplacian1d n` with `b = 1`, `x₀ = 0` and
`cfg.rtol := rtol` (`atol = 0`, the iteration limit `10 n`, no preconditioner); returns the
largest entry of the solution (NaN unless the status is `converged`) and `matvecs`, the applications
of `A` including those of the initial and the final residual. -/
def cgLaplacianMax (n : Nat) (rtol : Float) : Float × Nat :=
  let b : Float^[n] := Tensor.ofFn fun _ : Fin n => 1
  let r := LinearAlgebra.cg (K := Float) (laplacian1d n) b 0
    { LinearAlgebra.KrylovConfig.ofDim n with rtol := rtol }
  if r.status == .converged then
    ((List.finRange n).foldl (fun m i => if m < r.x[i] then r.x[i] else m) (-1.0e300), r.matvecs)
  else (Float.ofScientific 0 true 0 / 0, r.matvecs)

/-- `LinearAlgebra.gmres` on the matrix-free 1D convection–diffusion operator
`tridiag(-1.5, 2, -0.5)` of size `n` (the stencil of `Examples.gmresConvection`) with `b = 1`,
`x₀ = 0`, `{ KrylovConfig.ofDim n with rtol := rtol }` (the former default `maxIter = 10 n`), no
preconditioner and the given `restart`; returns the largest entry of the solution (NaN unless the
status is `converged`) and `matvecs`. -/
def gmresConvectionMax (n : Nat) (restart : Nat) (rtol : Float) : Float × Nat :=
  let op : Float^[n] → Float^[n] := fun x =>
    Tensor.ofFn fun i : Fin n =>
      2 * x[i] - 1.5 * (if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0)
        - 0.5 * (if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0)
  let b : Float^[n] := Tensor.ofFn fun _ : Fin n => 1
  let r := LinearAlgebra.gmres (K := Float) op b 0
    { LinearAlgebra.KrylovConfig.ofDim n with rtol := rtol } (fun r => r) restart
  if r.status == .converged then
    ((List.finRange n).foldl (fun m i => if m < r.x[i] then r.x[i] else m) (-1.0e300), r.matvecs)
  else (Float.ofScientific 0 true 0 / 0, r.matvecs)

/-- The fixed point of the finite-difference rows: `xᵢ = ((7 i + 3) mod 11) / 5 - 1`. -/
def diffPoint (n : Nat) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => (((7 * i.val + 3) % 11 : Nat).toFloat) / 5 - 1

/-- The extended Rosenbrock function `∑ᵢ 100 (xᵢ₊₁ - xᵢ²)² + (1 - xᵢ)²`, `i = 0, …, n - 2`. -/
def rosenbrockChain {n : Nat} (x : Float^[n]) : Float := Id.run do
  let mut acc : Float := 0
  for_all_fast hi : i in 0...(n - 1) do
    have hi' : i < n - 1 := (Std.Rco.mem_iff.mp hi).2
    let xi : Float := x.get ⟨i, by omega⟩
    let xj : Float := x.get ⟨i + 1, by omega⟩
    let a : Float := 1 - xi
    let b : Float := xj - xi ^ 2
    acc := acc + (a ^ 2 + 100 * b * b)
  return acc

/-- The Broyden tridiagonal map `Fᵢ = (3 - 2 xᵢ) xᵢ - xᵢ₋₁ - 2 xᵢ₊₁ + 1` with `x₋₁ = xₙ = 0`
(a `for_all_fast` loop writing a zero tensor: `Tensor.ofFn` costs about `80 ns` per entry). -/
def broydenTridiagonal {n : Nat} (x : Float^[n]) : Float^[n] := Id.run do
  let mut F : Float^[n] := 0
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let xi : Float := x.get ⟨i, hi'⟩
    let xm : Float := if h : 0 < i then x.get ⟨i - 1, by omega⟩ else 0
    let xp : Float := if h : i + 1 < n then x.get ⟨i + 1, h⟩ else 0
    F := F.set ⟨i, hi'⟩ ((3 - 2 * xi) * xi - xm - 2 * xp + 1)
  return F

/-- The sum of the entries of the `forward1` gradient of `rosenbrockChain` at `diffPoint n` with
the step `h` (`n + 1` evaluations of the function). -/
def gradientChainSum (n : Nat) (h : Float) : Float :=
  let g := FinDiff.Derivatives.gradient rosenbrockChain (diffPoint n) FinDiff.Stencil.forward1
    (some h)
  Id.run do
    let mut acc : Float := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      acc := acc + g.get ⟨i, hi'⟩
    return acc

/-- The sum of the entries of the `forward1` Jacobian of `broydenTridiagonal` at `diffPoint n` with
the step `h` (`n + 1` evaluations of the map). -/
def jacobianBroydenSum (n : Nat) (h : Float) : Float :=
  let J := FinDiff.Derivatives.jacobian broydenTridiagonal (diffPoint n)
    FinDiff.Stencil.forward1 (some h)
  let flat : Float^[n * n] := J.reindex (J := Fin (n * n))
  Id.run do
    let mut acc : Float := 0
    for_all_fast hk : k in 0...(n * n) do
      have hk' : k < n * n := (Std.Rco.mem_iff.mp hk).2
      acc := acc + flat.get ⟨k, hk'⟩
    return acc

/-- Read the `stencil` argument of a finite-difference problem; only `forward1` is in the
catalogue. -/
def getForward1 (j : Json) : IO Unit := do
  match j.getObjValAs? String "stencil" with
  | .ok "forward1" => pure ()
  | .ok s => throw (IO.userError s!"stencil: {s} is not in the catalogue (forward1)")
  | .error e => throw (IO.userError s!"stencil: {e}")

/-- The sum of the entries of a grid, through a flat reindex (no per-entry product index). -/
def gridSum {n : Nat} (g : Float^[n, n]) : Float :=
  let flat : Float^[n * n] := g.reindex (J := Fin (n * n))
  Id.run do
    let mut acc : Float := 0
    for_all_fast hk : k in 0...(n * n) do
      have hk' : k < n * n := (Std.Rco.mem_iff.mp hk).2
      acc := acc + flat.get ⟨k, hk'⟩
    return acc

/-- The largest entry of a grid, through a flat reindex. -/
def gridMax {n : Nat} (g : Float^[n, n]) : Float :=
  let flat : Float^[n * n] := g.reindex (J := Fin (n * n))
  Id.run do
    let mut acc : Float := -1.0e300
    for_all_fast hk : k in 0...(n * n) do
      have hk' : k < n * n := (Std.Rco.mem_iff.mp hk).2
      let v := flat.get ⟨k, hk'⟩
      if acc < v then acc := v
    return acc

/-- The grid data `sin (π x) sin (π y)` at the `n × n` interior nodes `((i + 1) h, (j + 1) h)`,
`h = 1 / (n + 1)` (built outside the timed call of `pde.operators`). -/
def sinSinGrid (n : Nat) : Float^[n, n] :=
  let h : Float := 1 / (n + 1).toFloat
  let pi : Float := 3.141592653589793
  Tensor.ofFn fun ij : Fin n × Fin n =>
    Float.sin (pi * ((ij.1.val + 1).toFloat * h)) * Float.sin (pi * ((ij.2.val + 1).toFloat * h))

/-- The sum of the entries of `FinDiff.laplacian2D (.dirichlet 0 0) h h u` (pure, as a user calls
it). -/
def laplacian2DSum {n : Nat} (h : Float) (u : Float^[n, n]) : Float :=
  gridSum (FinDiff.laplacian2D (.dirichlet 0 0) h h u)

/-- `Examples.poisson2D n` (`−Δu = 2 π² sin π x sin π y` by `cgInPlace`, `rtol = 1e-10`): the
largest entry of the solution (NaN unless the status is `converged`) and the iterations. -/
def poisson2DMax (n : Nat) : Float × Nat :=
  let r := Examples.poisson2D n
  if r.status == .converged then (gridMax r.x, r.iterations)
  else (Float.ofScientific 0 true 0 / 0, r.iterations)

/-- `cgInPlace` on the matrix-free negative 2D Dirichlet Laplacian of `n × n` nodes with
`h = 1 / (n + 1)`, `b = 1`, `x₀ = 0` and `cfg.rtol := rtol` (`atol = 0`, the iteration limit
`10 n²`, no preconditioner): the largest entry of the solution (NaN unless `converged`) and the
iterations. -/
def cgLaplacian2DMax (n : Nat) (rtol : Float) : Float × Nat :=
  let h : Float := 1 / (n + 1).toFloat
  let r := LinearAlgebra.cgInPlace (K := Float)
    (fun u dst => (-1 : Float) • FinDiff.laplacian2DInPlace (.dirichlet 0 0) h h u dst)
    (Tensor.ofFn fun _ : Fin n × Fin n => (1 : Float)) 0
    { LinearAlgebra.KrylovConfig.ofDim (n * n) with rtol := rtol }
  if r.status == .converged then (gridMax r.x, r.iterations)
  else (Float.ofScientific 0 true 0 / 0, r.iterations)

/-- The periodic cell averages of `sin (2 π x)` on the `n` cells `[i h, (i + 1) h]`, `h = 1 / n`:
`sin (w (i + 1/2)) · sin (w/2) / (w/2)` with `w = 2 π h` (the average `(cos a - cos (a + w)) / w`
without the cancellation, whose rounding noise `≈ 1e-16 / w` would dominate the checksum). Built
outside the timed call of `pde.weno`. -/
def sinCellsPeriodic (n : Nat) : Float^[n] :=
  let w : Float := 6.283185307179586 / n.toFloat
  let s : Float := Float.sin (w / 2) / (w / 2)
  Tensor.ofFn fun i : Fin n => Float.sin (w * (i.val.toFloat + 0.5)) * s

/-- The demo potential of `SciLeanExamples/Schrodinger.lean` with `lam = 1`:
`cos (2 π x) + cos (4 π x)`. -/
def schrodingerV (x : Float) : Float :=
  Float.cos (2 * 3.141592653589793 * x) + Float.cos (4 * 3.141592653589793 * x)

/-- The energy of `Examples.Schrodinger.groundState` for the demo potential on `n` nodes of the
cell `[0, 1]`, after `iterations` steps. -/
def schrodingerEnergy (n iterations : Nat) : Float :=
  (Examples.Schrodinger.groundState schrodingerV 1 n iterations).energy

/-- The sum of `u⁻ᵢ + u⁺ᵢ` over the interfaces of `FinDiff.reconstruct .weno5 .periodic ū` (pure,
as a user calls it; the Jiang–Shu defaults `ε = 1e-6`, `p = 2`). -/
def wenoSum {n : Nat} (u : Float^[n]) : Float :=
  let r := FinDiff.reconstruct (.weno5 : FinDiff.Reconstruction Float) .periodic u
  Id.run do
    let mut acc : Float := 0
    for_all_fast hk : k in 0...n do
      have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
      acc := acc + (r.1.get ⟨k, hk'⟩ + r.2.get ⟨k, hk'⟩)
    return acc

/-- The data `sin (2 π xᵢ)` and the weights `cos (2 π xᵢ)`, `xᵢ = i h`, `h = 1 / n`, of
`pde.compact` on the periodic `[0, 1)`. Built outside the timed call. -/
def sinPeriodicPair (n : Nat) : Float^[n] × Float^[n] :=
  let h : Float := 1 / n.toFloat
  (Tensor.ofFn fun i : Fin n => Float.sin (6.283185307179586 * (i.val.toFloat * h)),
   Tensor.ofFn fun i : Fin n => Float.cos (6.283185307179586 * (i.val.toFloat * h)))

/-- The checksum `h ∑ vᵢ cos (2 π xᵢ)` (the quadrature of `2 π cos²`, exactly `π`) of the periodic
sixth-order compact derivative `FinDiff.Compact.applyPeriodic Compact.first6 h u`, pure, as a user
calls it; NaN if the solver answers `none`. -/
def compactCosDot {n : Nat} (u c : Float^[n]) : Float :=
  let h : Float := 1 / n.toFloat
  match FinDiff.Compact.applyPeriodic (FinDiff.Compact.first6 : FinDiff.Compact Float 4) h u with
  | none => Float.ofScientific 0 true 0 / 0
  | some v => Id.run do
    let mut acc : Float := 0
    for_all_fast hk : k in 0...n do
      have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
      acc := acc + v.get ⟨k, hk'⟩ * c.get ⟨k, hk'⟩
    return h * acc

/-- Burgers' law `⟨fun u => u ^ 2 / 2, id⟩` of `pde.conservation`. `@[inline]`, so that the call
of `rhsInPlace` (`@[specialize law]`) sees the constructor and `f` becomes a direct call (as for a
law written at the call site); as a plain constant the copy would still call the closure. -/
@[inline] def burgersLaw : FinDiff.ConservationLaw Float := ⟨fun u => u ^ 2 / 2, id⟩

/-- The initial data `uᵢ = sin (i h)`, `h = 2 π / n`, of `pde.conservation` on the periodic
`[0, 2 π)`. Built outside the timed call. -/
def burgersSinInit (n : Nat) : Float^[n] :=
  let h : Float := 6.283185307179586 / n.toFloat
  Tensor.ofFn fun i : Fin n => Float.sin (h * i.val.toFloat)

/-- Burgers' equation from `u0` to `t1` on the periodic grid of spacing `h` by `.weno` (WENO5-JS
with the global Lax–Friedrichs splitting) through `ODE.solveFixedFinalInPlace` with
`FinDiff.rhsInPlace` and SSP-RK3 (`steps` fixed steps), and the checksum `h ∑ |uᵢ|` of the final
state with the number of right-hand sides. -/
def burgersWENOAbsSum {n : Nat} (u0 : Float^[n]) (h t1 : Float) (steps : Nat) : Float × Nat :=
  let r := ODE.solveFixedFinalInPlace
    (fun _ x dx => FinDiff.rhsInPlace burgersLaw .weno .periodic h x dx)
    0 t1 u0 steps (.custom FinDiff.sspRK3 3)
  let s := Id.run do
    let mut acc : Float := 0
    for_all_fast hk : k in 0...n do
      have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
      acc := acc + (r.x.get ⟨k, hk'⟩).abs
    return acc
  (h * s, r.evals)

/-- The closed-form integrand `e^{-x²}`. -/
def expNegSq (x : Float) : Float := Float.exp (-x ^ 2)

/-- The closed-form vector-valued integrand `(x, x²)`. -/
def momentsFn (x : Float) : Float^[2] := ⊞[x, x ^ 2]

/-- Time an adaptive integration `solve : Float → Float → Quad.Result Float Float` of a scalar
integrand; `a`, `b` are read back through references. `evals` is `Result.evals` of the last call. -/
def timeQuadScalar (p : Problem) (a b : Float)
    (solve : Float → Float → Quad.Result Float Float) : IO Measurement := do
  let ref ← scalarReference p
  let ga ← hide a
  let gb ← hide b
  let run : IO (Quad.Result Float Float) := do
    let a ← ga
    let b ← gb
    pure (solve a b)
  let (median, least, r) ← timeRuns p.repetitions run (·.value)
  return { medianS := median, minS := least, evals := r.evals, error := (r.value - ref).abs }

/-- The circle–line system `x² + y² = 1, x = y` with its Jacobian. -/
def circleLine (x : Float^[2]) : Float^[2] × Float^[2, 2] :=
  (⊞[x[0] ^ 2 + x[1] ^ 2 - 1, x[0] - x[1]],
   Tensor.ofFn fun ij : Fin 2 × Fin 2 =>
     match ij with
     | (0, 0) => 2 * x[0] | (0, 1) => 2 * x[1]
     | (1, 0) => 1        | (1, 1) => -1)

/-- Build the data `sin` at `n` nodes of `[a, b]` (uniform, or Chebyshev if `cheb`) and evaluate the
`method` interpolant at `x`: the work of one call, since `Interp1D` stores data only. -/
def sinInterp (method : Interp.Method Float) (n : Nat) (a b x : Float) (cheb : Bool) : Float :=
  let xs : Float^[n] :=
    if cheb then Interp.chebyshevNodes n a b
    else Tensor.ofFn fun i : Fin n => a + i.val.toFloat * (b - a) / (n - 1).toFloat
  let ys : Float^[n] := Tensor.ofFn fun i : Fin n => Float.sin xs[i]
  (Interp.interp1D method xs ys).eval x

/-- The same for the `n × m` grid `sin x * sin y` on `[a, b]²`, evaluated at `(x, y)`. -/
def sinGrid (method : Interp.Method Float) (n m : Nat) (a b x y : Float) : Float :=
  let xs : Float^[n] := Tensor.ofFn fun i : Fin n => a + i.val.toFloat * (b - a) / (n - 1).toFloat
  let ys : Float^[m] := Tensor.ofFn fun j : Fin m => a + j.val.toFloat * (b - a) / (m - 1).toFloat
  let values : Float^[n, m] := Tensor.ofFn fun ij : Fin n × Fin m =>
    Float.sin xs[ij.1] * Float.sin ys[ij.2]
  (Interp.Interp2D.mk method xs ys values).eval x y

/-- Time an interpolation row: `solve a b x` builds and evaluates; `evals` is the number of data
values computed per call; the error is against the scalar `reference`. -/
def timeInterp (p : Problem) (evals : Nat) (solve : Float → Float → Float → Float) :
    IO Measurement := do
  let ref ← scalarReference p
  let a ← getFloat p.args "a"
  let b ← getFloat p.args "b"
  let x ← getFloat p.args "x"
  let ga ← hide a
  let gb ← hide b
  let gx ← hide x
  let run : IO Float := do
    let a ← ga
    let b ← gb
    let x ← gx
    pure (solve a b x)
  let (median, least, r) ← timeRuns p.repetitions run id
  return { medianS := median, minS := least, evals := evals, error := (r - ref).abs }

/-- The tolerances of an optimization problem as an `Optim.Config`; absent fields keep the defaults
`gtol = 1e-8`, `ftol = xtol = 0`, `maxIter = 1000`. -/
def getOptimConfig (p : Problem) : Optim.Config Float :=
  let get (key : String) (d : Float) : Float :=
    match p.config.getObjVal? key >>= Json.getNum? with
    | .ok n => n.toFloat
    | .error _ => d
  { gtol := get "gtol" 1e-8, ftol := get "ftol" 0, xtol := get "xtol" 0,
    maxIter := match p.config.getObjValAs? Nat "maxIter" with | .ok n => n | .error _ => 1000 }

/-- The 1-D objective `(x - 1)² + sin x`. -/
def quadPlusSin (x : Float) : Float := (x - 1) ^ 2 + Float.sin x

/-- The Rosenbrock function with its gradient. -/
def rosenbrockFg (x : Float^[2]) : Float × Float^[2] :=
  let a := 1 - x[0]
  let b := x[1] - x[0] ^ 2
  (a ^ 2 + 100 * b * b, ⊞[-2 * a - 400 * x[0] * b, 200 * b])

/-- The Rosenbrock function with its gradient and exact Hessian. -/
def rosenbrockFgh (x : Float^[2]) : Float × Float^[2] × Float^[2, 2] :=
  let a := 1 - x[0]
  let b := x[1] - x[0] ^ 2
  (a ^ 2 + 100 * b * b, ⊞[-2 * a - 400 * x[0] * b, 200 * b],
    ⊞[[2 - 400 * b + 800 * x[0] ^ 2, -400 * x[0]], [-400 * x[0], 200]])

/-- The convex quadratic `½ (x₀² + 4 x₁²) - x₀ - 2 x₁` with its gradient; the minimizer is
`(1, 1/2)`. -/
def quadratic2Fg (x : Float^[2]) : Float × Float^[2] :=
  (0.5 * (x[0] ^ 2 + 4 * x[1] ^ 2) - x[0] - 2 * x[1], ⊞[x[0] - 1, 4 * x[1] - 2])

/-- Time a minimizer `solve : Float^[2] → Optim.Result Float (Float^[2])` started at `x0` from
`args`; the start point goes through `hide`. `evals` is `Result.evals` of the last call, the error
the max-norm distance of the result to the array `reference`. -/
def timeMinimize2 (p : Problem) (solve : Float^[2] → Optim.Result Float (Float^[2])) :
    IO Measurement := do
  let x0 ← getFloats p.args "x0"
  let ref ← arrayReference p
  unless x0.size == 2 && ref.size == 2 do throw (IO.userError "needs 2 components")
  let g0 ← hide x0[0]!
  let g1 ← hide x0[1]!
  let run : IO (Optim.Result Float (Float^[2])) := do
    let u ← g0
    let v ← g1
    pure (solve ⊞[u, v])
  let force (r : Optim.Result Float (Float^[2])) : Float := r.x[(0 : Fin 2)] + r.x[(1 : Fin 2)]
  let (median, least, r) ← timeRuns p.repetitions run force
  let err := max (r.x[(0 : Fin 2)] - ref[0]!).abs (r.x[(1 : Fin 2)] - ref[1]!).abs
  return { medianS := median, minS := least, evals := r.evals, error := err }

/-- The extended Rosenbrock function `rosenbrockChain` with its gradient in one pass over the
entries: `∂ᵢ = -2 (1 - xᵢ) - 400 xᵢ (xᵢ₊₁ - xᵢ²) + 200 (xᵢ - xᵢ₋₁²)`, the first term only for
`i < n - 1`, the last only for `i > 0`. -/
def rosenbrockChainFg {n : Nat} (x : Float^[n]) : Float × Float^[n] := Id.run do
  let mut acc : Float := 0
  let mut g : Float^[n] := 0
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let xi : Float := x.get ⟨i, hi'⟩
    let mut gi : Float := 0
    if h : i + 1 < n then
      let xj : Float := x.get ⟨i + 1, h⟩
      let a : Float := 1 - xi
      let b : Float := xj - xi ^ 2
      acc := acc + (a ^ 2 + 100 * b * b)
      gi := gi - 2 * a - 400 * xi * b
    if h : 0 < i then
      let xm : Float := x.get ⟨i - 1, by omega⟩
      gi := gi + 200 * (xi - xm ^ 2)
    g := g.set ⟨i, hi'⟩ gi
  return (acc, g)

/-- Time `Optim.minimize … (.lbfgs memory .strongWolfe)` on `rosenbrockChainFg` at runtime
dimension `n` from `xᵢ = -1.2` (`i` even), `1` (`i` odd). The start values go through `hide`;
`evals` is `Result.evals` of the last call, the error the max-norm distance of the result to the
all-ones vector (the reference is `0`). -/
def timeLbfgsChain (p : Problem) : IO Measurement := do
  let n ← getNat p.args "n"
  let memory ← getNat p.args "memory"
  let ref ← scalarReference p
  let cfg := getOptimConfig p
  let g0 ← hide (-1.2 : Float)
  let g1 ← hide (1 : Float)
  let run : IO (Optim.Result Float (Float^[n])) := do
    let u ← g0
    let v ← g1
    let x0 : Float^[n] := Tensor.ofFn fun i : Fin n => if i.val % 2 == 0 then u else v
    pure (Optim.minimize rosenbrockChainFg x0 (.lbfgs memory .strongWolfe) cfg)
  let dist (r : Optim.Result Float (Float^[n])) : Float := Id.run do
    let mut m : Float := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      m := max m (r.x.get ⟨i, hi'⟩ - 1).abs
    return m
  let (median, least, r) ← timeRuns p.repetitions run dist
  return { medianS := median, minS := least, evals := r.evals, error := (dist r - ref).abs }

/-- The Lotka–Volterra system `u' = (1.5 u₀ - u₀ u₁, u₀ u₁ - 3 u₁)` (`lotka_volterra`). -/
def lotkaVolterraFn (_t : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]]

/-- The Van der Pol oscillator `u'' = (1 - u²) u' - u` (`μ = 1`) as a system (`van_der_pol`). -/
def vanDerPolFn (_t : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[u[1], (1 - u[0] ^ 2) * u[1] - u[0]]

/-- The scalar equation `x' = -2 t x²` (`decay`), `x t = 1 / (1 + t²)` from `x 0 = 1`. -/
def decayFn (t : Float) (u : Float^[1]) : Float^[1] := ⊞[-2 * t * u[0] ^ 2]

/-- The right-hand side of the 1D heat equation `u_t = u_xx` on `(0, 1)` with zero Dirichlet values on
`n` interior nodes (`heat1d`), in place: written into `du` element by element, with the formula of
`Examples.heatRhs` (`Bench` does not import `Examples`). -/
def heat1dRhs (n : Nat) (_t : Float) (u du : Float^[n]) : Float^[n] := Id.run do
  let c := ((n + 1).toFloat) ^ 2
  let mut du := du
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let left := if h : 0 < i then u.get ⟨i - 1, by omega⟩ else 0
    let right := if h : i + 1 < n then u.get ⟨i + 1, h⟩ else 0
    du := du.set ⟨i, hi'⟩ ((left - 2 * u.get ⟨i, hi'⟩ + right) * c)
  return du

/-- The initial value of `heat1d`: `uᵢ = sin(π xᵢ) + ½ sin(3π xᵢ)`, `xᵢ = (i+1)/(n+1)`. -/
def heat1dInit (n : Nat) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    let x := (i.val + 1).toFloat / (n + 1).toFloat
    Float.sin (3.141592653589793 * x) + 0.5 * Float.sin (3 * 3.141592653589793 * x)

/-- The tolerances of an ODE problem as an `ODE.Config`; absent fields keep the defaults. -/
def getODEConfig (p : Problem) : ODE.Config Float :=
  let get (key : String) (d : Float) : Float :=
    match p.config.getObjVal? key >>= Json.getNum? with
    | .ok n => n.toFloat
    | .error _ => d
  { rtol := get "rtol" 1e-3, atol := get "atol" 1e-6 }

/-- The method of an ODE problem: only `dopri5` is in the catalogue. -/
def checkDopri5 (p : Problem) : IO Unit :=
  match p.args.getObjValAs? String "method" with
  | .ok "dopri5" => pure ()
  | .ok m => throw (IO.userError s!"method {m}: only \"dopri5\" is in the catalogue")
  | .error e => throw (IO.userError s!"method: {e}")

/-- Time an ODE run `run`, which returns the final state, `evals` and whether the solver reached
`t1`; every component is forced. The error is `error` of the final state of the last call. -/
def timeODE {k : Nat} (p : Problem) (run : IO (Float^[k] × Nat × Bool))
    (error : Float^[k] → Float) : IO Measurement := do
  let force (r : Float^[k] × Nat × Bool) : Float :=
    (List.finRange k).foldl (fun s i => s + r.1[i]) 0
  let (median, least, r) ← timeRuns p.repetitions run force
  unless r.2.2 do throw (IO.userError "the solver did not reach t1")
  return { medianS := median, minS := least, evals := r.2.1, error := error r.1 }

/-- Time `ODE.solve f t0 t1 x0 .dopri5 cfg` (the storing solver) on the system `f` of dimension
`k`; `t0`, `t1` and `x0` are read back through references, the state tensor is built inside the
timed call. The error is the max-norm distance of the final state to the array `reference`. -/
def timeODESolve {k : Nat} (p : Problem) (f : Float → Float^[k] → Float^[k]) :
    IO Measurement := do
  checkDopri5 p
  let t0 ← getFloat p.args "t0"
  let t1 ← getFloat p.args "t1"
  let x0 ← getFloats p.args "x0"
  let ref ← arrayReference p
  unless x0.size == k && ref.size == k do throw (IO.userError s!"needs {k} components")
  let cfg := getODEConfig p
  let g0 ← hide t0
  let g1 ← hide t1
  let gx ← hide x0
  let run : IO (Float^[k] × Nat × Bool) := do
    let t0 ← g0
    let t1 ← g1
    let x0 ← gx
    let r := ODE.solve f t0 t1 (Tensor.ofFn fun i : Fin k => x0[i.val]!) .dopri5 cfg
    pure (r.x, r.evals, r.status == .success)
  timeODE p run fun x =>
    (List.finRange k).foldl (fun m i => max m (x[i] - ref[i.val]!).abs) 0

/-- Time `ODE.solveFinalInPlace (heat1dRhs n) t0 t1 (heat1dInit n) .dopri5 cfg` (`n` nodes). The
solver consumes its initial state, so `heat1dInit n` is built inside the timed call (`n` is read
from the problem file, not a literal, so it is not shared between calls); `t0`, `t1` are read back
through references. The error is that of the middle node (`x = 1/2`, `n` odd) against the scalar
`reference`. -/
def timeHeat (p : Problem) : IO Measurement := do
  checkDopri5 p
  let n ← getNat p.args "n"
  unless n % 2 == 1 do throw (IO.userError "n must be odd (the middle node is x = 1/2)")
  let t0 ← getFloat p.args "t0"
  let t1 ← getFloat p.args "t1"
  let ref ← scalarReference p
  let cfg := getODEConfig p
  let g0 ← hide t0
  let g1 ← hide t1
  let run : IO (Float^[n] × Nat × Bool) := do
    let t0 ← g0
    let t1 ← g1
    let r := ODE.solveFinalInPlace (heat1dRhs n) t0 t1 (heat1dInit n) .dopri5 cfg
    pure (r.x, r.evals, r.status == .success)
  timeODE p run fun x =>
    if h : n / 2 < n then (x[(⟨n / 2, h⟩ : Fin n)] - ref).abs else Float.nan

/-- The runnable problems, by `(entry, function)`. Each entry builds the closed-form function named
by `function`, runs the entry point at `Float` with `args` and `config`, and returns the timings,
the evaluation count and the error against `reference` (the last call's, in the max norm for
systems). -/
def catalogue : List ((String × String) × (Problem → IO Measurement)) :=
  [ (("Roots.bisection", "cos_minus_x"), fun p => do
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      timeScalar p a b fun a b => Roots.bisection cosMinusX a b (getConfig p))
  , (("Roots.brent", "cos_minus_x"), fun p => do
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      timeScalar p a b fun a b => Roots.brent cosMinusX a b (getConfig p))
  , (("Roots.secant", "cos_minus_x"), fun p => do
      let a ← getFloat p.args "x0"
      let b ← getFloat p.args "x1"
      timeScalar p a b fun a b => Roots.secant cosMinusX a b (getConfig p))
  , (("Roots.newton", "cos_minus_x"), fun p => do
      let a ← getFloat p.args "x0"
      timeScalar p a 0 fun a _ =>
        Roots.newton (fun x => (cosMinusX x, cosMinusXDeriv x)) a (getConfig p))
  , (("Roots.newtonSystem", "circle_line"), fun p => do
      let x0 ← getFloats p.args "x0"
      let ref ← match p.reference.getArr? with
        | .ok a => a.mapM fun v => match v.getNum? with
          | .ok n => pure n.toFloat
          | .error e => throw (IO.userError s!"reference: {e}")
        | .error e => throw (IO.userError s!"reference: {e}")
      unless x0.size == 2 && ref.size == 2 do
        throw (IO.userError "circle_line needs 2 components")
      let g0 ← hide x0[0]!
      let g1 ← hide x0[1]!
      let run : IO (Roots.Result (Float^[2])) := do
        let u ← g0
        let v ← g1
        pure (Roots.newtonSystem circleLine ⊞[u, v] (getConfig p))
      let force (r : Roots.Result (Float^[2])) : Float := r.x[(0 : Fin 2)] + r.x[(1 : Fin 2)]
      let (median, least, r) ← timeRuns p.repetitions run force
      let err := max (r.x[(0 : Fin 2)] - ref[0]!).abs (r.x[(1 : Fin 2)] - ref[1]!).abs
      return { medianS := median, minS := least, evals := r.evals, error := err })
  , (("Quad.integrate", "exp_neg_sq"), fun p => do
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      timeQuadScalar p a b fun a b => Quad.integrate expNegSq a b (getQuadConfig p))
  , (("Quad.integrateOn", "exp_neg_sq"), fun p => do
      let dom ← match p.args.getObjValAs? String "domain" with
        | .ok d => pure d
        | .error e => throw (IO.userError s!"domain: {e}")
      unless dom == "univ" do throw (IO.userError "only domain \"univ\" is in the catalogue")
      let cfg := getQuadConfig p
      timeQuadScalar p 0 0 fun _ _ => Quad.integrateOn expNegSq Quad.Interval.univ cfg)
  , (("Quad.integrate", "moments"), fun p => do
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      let ref ← arrayReference p
      unless ref.size == 2 do throw (IO.userError "moments needs 2 components")
      let ga ← hide a
      let gb ← hide b
      let run : IO (Quad.Result Float (Float^[2])) := do
        let a ← ga
        let b ← gb
        pure (Quad.integrate momentsFn a b (getQuadConfig p))
      let force (r : Quad.Result Float (Float^[2])) : Float :=
        r.value[(0 : Fin 2)] + r.value[(1 : Fin 2)]
      let (median, least, r) ← timeRuns p.repetitions run force
      let err := max (r.value[(0 : Fin 2)] - ref[0]!).abs (r.value[(1 : Fin 2)] - ref[1]!).abs
      return { medianS := median, minS := least, evals := r.evals, error := err })
  , (("Quad.Rule.gaussLegendre", "exp"), fun p => do
      let n ← getNat p.args "n"
      unless n == 20 do throw (IO.userError "only n = 20 is in the catalogue")
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      let δ ← getFloat p.args "delta"
      let ref ← scalarReference p
      let ga ← hide a
      let gb ← hide b
      let gd ← hide δ
      -- the rule is built inside the timed call, then applied
      let run : IO (Float × Bool) := do
        let a ← ga
        let b ← gb
        let δ ← gd
        let r := Quad.Rule.gaussLegendre (R := Float) 20 δ
        pure (r.rule.apply Float.exp a b, r.status == .success)
      let (median, least, r) ← timeRuns p.repetitions run (·.1)
      unless r.2 do throw (IO.userError "gaussLegendre 20 is not certified")
      return { medianS := median, minS := least, evals := 20, error := (r.1 - ref).abs })
  , (("Quad.Rule.composite", "exp"), fun p => do
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      let m ← getNat p.args "m"
      let ref ← scalarReference p
      let ga ← hide a
      let gb ← hide b
      let gm ← hide m
      -- trapezoid and Simpson composite rules, both timed in one call
      let run : IO (Float × Float) := do
        let a ← ga
        let b ← gb
        let m ← gm
        pure ((Quad.Rule.trapezoid (R := Float)).composite m Float.exp a b,
          (Quad.Rule.simpson (R := Float)).composite m Float.exp a b)
      let (median, least, r) ← timeRuns p.repetitions run fun r => r.1 + r.2
      return { medianS := median, minS := least, evals := 2 * m + 3 * m,
               error := max (r.1 - ref).abs (r.2 - ref).abs })
  , (("LinearAlgebra.LU.factor", "diag_dominant"), fun p => do
      let n ← getNat p.args "n"
      let diag ← getFloat p.args "diag"
      let ref ← scalarReference p
      let gd ← hide diag
      let run : IO Float := do
        let d ← gd
        pure (luSolveSum n d)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := 1, error := (r - ref).abs })
  , (("LinearAlgebra.lstsq", "diag_dominant_tall"), fun p => do
      let m ← getNat p.args "m"
      let n ← getNat p.args "n"
      let diag ← getFloat p.args "diag"
      let ref ← scalarReference p
      let gd ← hide diag
      let run : IO Float := do
        let d ← gd
        pure (lstsqSum m n d)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := 1, error := (r - ref).abs })
  , (("LinearAlgebra.schur", "dense_nonsymmetric"), fun p => do
      let n ← getNat p.args "n"
      let tol ← getFloat p.config "tol"
      let ref ← scalarReference p
      let gt ← hide tol
      let run : IO Float := do
        let t ← gt
        pure (eigenChecksum n t)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := 1, error := (r - ref).abs })
  , (("LinearAlgebra.svd", "dense_rect"), fun p => do
      let m ← getNat p.args "m"
      let n ← getNat p.args "n"
      let tol ← getFloat p.config "tol"
      let ref ← scalarReference p
      let gt ← hide tol
      let run : IO Float := do
        let t ← gt
        pure (svdChecksum m n t)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := 1, error := (r - ref).abs })
  , (("LinearAlgebra.lanczosCoeffs", "laplacian1d"), fun p => do
      let n ← getNat p.args "n"
      let k ← getNat p.args "k"
      let tol ← getFloat p.config "tol"
      let ref ← scalarReference p
      let gt ← hide tol
      let run : IO Float := do
        let t ← gt
        pure (lanczosRitzMax n k t)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := k, error := (r - ref).abs })
  , (("LinearAlgebra.cg", "laplacian1d"), fun p => do
      let n ← getNat p.args "n"
      let rtol ← getFloat p.config "rtol"
      let ref ← scalarReference p
      let gr ← hide rtol
      let run : IO (Float × Nat) := do
        let t ← gr
        pure (cgLaplacianMax n t)
      let (median, least, r) ← timeRuns p.repetitions run (·.1)
      return { medianS := median, minS := least, evals := r.2, error := (r.1 - ref).abs })
  , (("LinearAlgebra.gmres", "convection1d"), fun p => do
      let n ← getNat p.args "n"
      let restart ← getNat p.args "restart"
      let rtol ← getFloat p.config "rtol"
      let ref ← scalarReference p
      let gr ← hide rtol
      let run : IO (Float × Nat) := do
        let t ← gr
        pure (gmresConvectionMax n restart t)
      let (median, least, r) ← timeRuns p.repetitions run (·.1)
      return { medianS := median, minS := least, evals := r.2, error := (r.1 - ref).abs })
  , (("FinDiff.Derivatives.gradient", "rosenbrock_chain"), fun p => do
      let n ← getNat p.args "n"
      let step ← getFloat p.args "step"
      getForward1 p.args
      let ref ← scalarReference p
      let gs ← hide step
      let run : IO Float := do
        let h ← gs
        pure (gradientChainSum n h)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := n + 1, error := (r - ref).abs })
  , (("FinDiff.Derivatives.jacobian", "broyden_tridiagonal"), fun p => do
      let n ← getNat p.args "n"
      let step ← getFloat p.args "step"
      getForward1 p.args
      let ref ← scalarReference p
      let gs ← hide step
      let run : IO Float := do
        let h ← gs
        pure (jacobianBroydenSum n h)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := n + 1, error := (r - ref).abs })
  , (("FinDiff.laplacian2D", "sin_sin_grid"), fun p => do
      let n ← getNat p.args "n"
      let ref ← scalarReference p
      let u := sinSinGrid n
      let gu ← hide u
      let gh ← hide (1 / (n + 1).toFloat)
      let run : IO Float := do
        let u ← gu
        let h ← gh
        pure (laplacian2DSum h u)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := n * n, error := (r - ref).abs })
  , (("Examples.poisson2D", "sin_sin"), fun p => do
      let n ← getNat p.args "n"
      let ref ← scalarReference p
      let gn ← hide n
      let run : IO (Float × Nat) := do
        let n ← gn
        pure (poisson2DMax n)
      let (median, least, r) ← timeRuns p.repetitions run (·.1)
      return { medianS := median, minS := least, evals := r.2, error := (r.1 - ref).abs })
  , (("LinearAlgebra.cgInPlace", "laplacian2d"), fun p => do
      let n ← getNat p.args "n"
      let rtol ← getFloat p.config "rtol"
      let ref ← scalarReference p
      let gn ← hide n
      let gr ← hide rtol
      let run : IO (Float × Nat) := do
        let n ← gn
        let t ← gr
        pure (cgLaplacian2DMax n t)
      let (median, least, r) ← timeRuns p.repetitions run (·.1)
      return { medianS := median, minS := least, evals := r.2, error := (r.1 - ref).abs })
  , (("FinDiff.reconstruct", "sin_cells_periodic"), fun p => do
      let n ← getNat p.args "n"
      let ref ← scalarReference p
      let u := sinCellsPeriodic n
      let gu ← hide u
      let run : IO Float := do
        let u ← gu
        pure (wenoSum u)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := n, error := (r - ref).abs })
  , (("Examples.Schrodinger.groundState", "demo_potential"), fun p => do
      let n ← getNat p.args "n"
      let iterations ← getNat p.args "iterations"
      let ref ← scalarReference p
      let gn ← hide n
      let run : IO Float := do
        let n ← gn
        pure (schrodingerEnergy n iterations)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := iterations, error := (r - ref).abs })
  , (("FinDiff.Compact.applyPeriodic", "sin_periodic"), fun p => do
      let n ← getNat p.args "n"
      let ref ← scalarReference p
      let uc := sinPeriodicPair n
      let guc ← hide uc
      let run : IO Float := do
        let uc ← guc
        pure (compactCosDot uc.1 uc.2)
      let (median, least, r) ← timeRuns p.repetitions run id
      return { medianS := median, minS := least, evals := n, error := (r - ref).abs })
  , (("FinDiff.rhsInPlace", "burgers_sin_periodic"), fun p => do
      let n ← getNat p.args "n"
      let t1 ← getFloat p.args "t1"
      let cfl ← getFloat p.args "cfl"
      let ref ← scalarReference p
      let h : Float := 6.283185307179586 / n.toFloat
      let u0 := burgersSinInit n
      let steps : Nat := (t1 / FinDiff.cflStep burgersLaw u0 h cfl).ceil.toUInt64.toNat
      let gu ← hide u0
      let gt ← hide t1
      let run : IO (Float × Nat) := do
        let u0 ← gu
        let t1 ← gt
        pure (burgersWENOAbsSum u0 h t1 steps)
      let (median, least, r) ← timeRuns p.repetitions run (·.1)
      return { medianS := median, minS := least, evals := r.2, error := (r.1 - ref).abs })
  , (("Interp.interp1D.linear", "sin_uniform"), fun p => do
      let n ← getNat p.args "n"
      timeInterp p n fun a b x => sinInterp .linear n a b x false)
  , (("Interp.interp1D.cubicSpline", "sin_uniform"), fun p => do
      let n ← getNat p.args "n"
      timeInterp p n fun a b x => sinInterp (.cubicSpline .notAKnot) n a b x false)
  , (("Interp.interp1D.lagrange", "sin_chebyshev"), fun p => do
      let n ← getNat p.args "n"
      timeInterp p n fun a b x => sinInterp .lagrange n a b x true)
  , (("Interp.Interp2D.eval", "sin_sin_grid"), fun p => do
      let n ← getNat p.args "n"
      let m ← getNat p.args "m"
      let y ← getFloat p.args "y"
      let gy ← hide y
      let y ← gy
      timeInterp p (n * m) fun a b x => sinGrid .linear n m a b x y)
  , (("Optim.minimize1D", "quad_plus_sin"), fun p => do
      let a ← getFloat p.args "a"
      let b ← getFloat p.args "b"
      let ref ← scalarReference p
      let cfg := getConfig p
      let ga ← hide a
      let gb ← hide b
      let run : IO (Optim.Result Float Float) := do
        let a ← ga
        let b ← gb
        pure (Optim.minimize1D quadPlusSin a b cfg.xtol cfg.rtol)
      let (median, least, r) ← timeRuns p.repetitions run (·.x)
      return { medianS := median, minS := least, evals := r.evals, error := (r.x - ref).abs })
  , (("Optim.nelderMead", "rosenbrock"), fun p => do
      let step ← getFloat p.args "step"
      let cfg := getOptimConfig p
      timeMinimize2 p fun x0 =>
        Optim.nelderMead (fun x => (rosenbrockFg x).1) x0 step cfg)
  , (("Optim.minimize.gradientDescent", "quadratic"), fun p => do
      let cfg := getOptimConfig p
      timeMinimize2 p fun x0 =>
        Optim.minimize quadratic2Fg x0 (.gradientDescent .backtracking) cfg)
  , (("Optim.minimizeBFGS", "rosenbrock"), fun p => do
      let cfg := getOptimConfig p
      timeMinimize2 p fun x0 => Optim.minimizeBFGS rosenbrockFg x0 .strongWolfe cfg)
  , (("Optim.minimize.lbfgs", "rosenbrock"), fun p => do
      let memory ← getNat p.args "memory"
      let cfg := getOptimConfig p
      timeMinimize2 p fun x0 =>
        Optim.minimize rosenbrockFg x0 (.lbfgs memory .strongWolfe) cfg)
  , (("Optim.minimize.lbfgs", "rosenbrock_chain"), timeLbfgsChain)
  , (("Optim.minimizeNewton", "rosenbrock"), fun p => do
      let cfg := getOptimConfig p
      timeMinimize2 p fun x0 => Optim.minimizeNewton rosenbrockFgh x0 .backtracking cfg)
  , (("ODE.solve", "lotka_volterra"), fun p => timeODESolve (k := 2) p lotkaVolterraFn)
  , (("ODE.solve", "van_der_pol"), fun p => timeODESolve (k := 2) p vanDerPolFn)
  , (("ODE.solve", "decay"), fun p => timeODESolve (k := 1) p decayFn)
  , (("ODE.solveFinalInPlace", "heat1d"), timeHeat)
  ]

/-- A `Float` as a JSON number with 12 significant digits (`toJson` keeps only 6 decimals, which
would print the errors `~1e-16` as `0`). Non-finite values become `null`. -/
def floatJson (x : Float) : Json :=
  if x == 0 then Json.num 0
  else if x.isNaN || x.isInf then Json.null
  else
    let e : Int := (Float.log10 x.abs).floor.toInt64.toInt
    let m : Int := (x / Float.pow 10 (e - 11).toFloat).round.toInt64.toInt
    if e ≤ 11 then Json.num ⟨m, (11 - e).toNat⟩ else Json.num ⟨m * 10 ^ (e - 11).toNat, 0⟩

/-- One output line (see `docs/benchmarks.md`). `message` is added for `error` lines only. -/
def outputLine (id : String) (status : String) (repetitions : Option Nat)
    (m : Option Measurement) (message : Option String := none) : Json :=
  let num (f : Measurement → Json) : Json := match m with | some m => f m | none => Json.null
  Json.mkObj <|
    [ ("id", toJson id), ("runner", "scilean"), ("status", toJson status),
      ("median_s", num (floatJson ·.medianS)), ("min_s", num (floatJson ·.minS)),
      ("evals", num (toJson ·.evals)), ("error", num (floatJson ·.error)),
      ("repetitions", toJson repetitions) ] ++
    (match message with | some s => [("message", toJson s)] | none => [])

/-- Run one problem file and return its output line. -/
def runFile (file : System.FilePath) : IO Json := do
  let stem := file.fileStem.getD file.toString
  let text ← IO.FS.readFile file
  match Json.parse text >>= Problem.ofJson with
  | .error e => return outputLine stem "error" none none (some e)
  | .ok p =>
    match catalogue.lookup (p.entry, p.function) with
    | none => return outputLine p.id "unsupported" (some p.repetitions) none
    | some run =>
      try
        let m ← run p
        return outputLine p.id "ok" (some p.repetitions) (some m)
      catch e =>
        return outputLine p.id "error" (some p.repetitions) none (some (toString e))

end SciLeanTests.Bench

open SciLeanTests.Bench in
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.head?.getD "SciLeanTests/bench/problems"
  unless ← dir.isDir do
    IO.eprintln s!"scileanbench: {dir} is not a directory"
    return 1
  let files := (← dir.readDir).filter (·.path.extension == some "json")
  let files := files.qsort (·.fileName < ·.fileName)
  for f in files do
    IO.println (← runFile f.path).compress
  return 0
