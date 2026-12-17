/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Open root finders

Implementations of `Roots.secant` and `Roots.newton`; see their docstrings for the contract.

Both stop on `|f x| ≤ ftol` or on the *step test* `0 < thr ∧ |x' - x| ≤ thr` with
`thr := xtol + rtol * |x'|`. Zero tolerances switch the step test off (with `xtol = rtol = 0` the
threshold is `0`), so that a result reported as `converged` always has `|f x| ≤ ftol` in that case;
whenever the threshold is positive this is the test `|x' - x| ≤ xtol + rtol * |x'|` of the base
docstrings.
-/

@[expose] public section

namespace SciLean.Impl.Roots

open NumLean SciLean.Roots SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The secant loop after `k` steps, with `fuel = maxIter - k` steps left (structural recursion on
`fuel`, so that `Spec` can unfold it). It carries the previous point `(xp, fp)` and the current
point `(x, fx)` with `fp = f xp` and `fx = f x`. Each pass: if `|fx| ≤ ftol`, stop with
`.converged`; else if `fuel = 0`, stop with `.maxIter`; else if `fx = fp` (written
`!(decide (fx < fp) || decide (fp < fx))`), stop with `.singular`; else take
`x' := x - fx * (x - xp) / (fx - fp)` and `fx' := f x'`, stop with `.converged` and `(x', fx')` if
the step test passes, and continue with `(x, fx), (x', fx')` otherwise. The result is the current
point with `iterations = k` and `evals = k + 2` (`k + 3` after a step that converges), and `fx`
is `f x` at the returned `x`. -/
def secantLoop (f : R → R) (cfg : Config R) (fuel k : ℕ) (xp fp x fx : R) : Result R :=
  if ROps.abs fx ≤ cfg.ftol then
    { x, fx, status := .converged, iterations := k, evals := k + 2 }
  else
    match fuel with
    | 0 => { x, fx, status := .maxIter, iterations := k, evals := k + 2 }
    | fuel + 1 =>
      if isTiny (fx - fp) (ROps.abs fx + ROps.abs fp) then
        { x, fx, status := .singular, iterations := k, evals := k + 2 }
      else
        let x' := x - fx * (x - xp) / (fx - fp)
        let fx' := f x'
        let thr := cfg.xtol + cfg.rtol * ROps.abs x'
        if decide (0 < thr) && decide (ROps.abs (x' - x) ≤ thr) then
          { x := x', fx := fx', status := .converged, iterations := k + 1, evals := k + 3 }
        else secantLoop f cfg fuel (k + 1) x fx x' fx'

/-- Secant method from two starting points. Implements `Roots.secant`; its docstring is the
contract.

With `f0 := f x0` and `f1 := f x1` (two evaluations), `secantLoop` runs from the points
`(x0, f0)`, `(x1, f1)` with `maxIter` as the fuel. The stopping tests are `|fx| ≤ ftol` and the
step test `0 < thr ∧ |x' - x| ≤ thr` with `thr := xtol + rtol * |x'|`: zero tolerances switch the
step test off. The result's `fx` is `f x`, and `evals = iterations + 2`. -/
def secant (f : R → R) (x0 x1 : R) (cfg : Config R := {}) : Result R :=
  secantLoop f cfg cfg.maxIter 0 x0 (f x0) x1 (f x1)

/-- The Newton loop after `k` steps, with `fuel = maxIter - k` steps left (structural recursion on
`fuel`, so that `Spec` can unfold it), at the point `x` with `fx` and `dfx` the value and the
derivative there (`(fx, dfx) = fdf x`). Each pass: if `|fx| ≤ ftol`, stop with `.converged`; else
if `fuel = 0`, stop with `.maxIter`; else if `dfx = 0` (written `!(decide (dfx < 0) || decide (0 < dfx))`),
stop with `.singular`; else take `x' := x - fx / dfx` and `(fx', dfx') := fdf x'`, stop with
`.converged` and `(x', fx')` if the step test passes, and continue at `x'` otherwise. The result
is the current point with `iterations = k` and `evals = k + 1` (`k + 2` after a step that
converges), and `fx` is `(fdf x).1` at the returned `x`. -/
def newtonLoop (fdf : R → R × R) (cfg : Config R) (fuel k : ℕ) (x fx dfx : R) : Result R :=
  if ROps.abs fx ≤ cfg.ftol then
    { x, fx, status := .converged, iterations := k, evals := k + 1 }
  else
    match fuel with
    | 0 => { x, fx, status := .maxIter, iterations := k, evals := k + 1 }
    | fuel + 1 =>
      -- the step `|fx / dfx|` would dwarf `|x|`: `|dfx| (1 + |x|) ≤ machinePrec · |fx|`
      if isTiny dfx (ROps.abs fx / (1 + ROps.abs x)) then
        { x, fx, status := .singular, iterations := k, evals := k + 1 }
      else
        let x' := x - fx / dfx
        let p := fdf x'
        let thr := cfg.xtol + cfg.rtol * ROps.abs x'
        if decide (0 < thr) && decide (ROps.abs (x' - x) ≤ thr) then
          { x := x', fx := p.1, status := .converged, iterations := k + 1, evals := k + 2 }
        else newtonLoop fdf cfg fuel (k + 1) x' p.1 p.2

/-- Newton's method from a starting point, with the derivative supplied together with the value.
Implements `Roots.newton`; its docstring is the contract.

With `(fx, dfx) := fdf x0` (one evaluation of `fdf`), `newtonLoop` runs from `x0` with `maxIter` as
the fuel. The stopping tests are `|fx| ≤ ftol` and the step test `0 < thr ∧ |x' - x| ≤ thr` with
`thr := xtol + rtol * |x'|`: zero tolerances switch the step test off. The step is exactly
`x' := x - fx / dfx`. The result's `fx` is `(fdf x).1` at the returned `x`, and
`evals = iterations + 1` (each evaluation of `fdf` gives the value and the derivative). -/
def newton (fdf : R → R × R) (x0 : R) (cfg : Config R := {}) : Result R :=
  let p := fdf x0
  newtonLoop fdf cfg cfg.maxIter 0 x0 p.1 p.2

end SciLean.Impl.Roots
