module

public import SciLean.RootFinding.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# One-point iterations

Implementations of `Roots.fixedPoint`, `Roots.whittaker` and `Roots.chord`; see their docstrings
for the contract.

Each step is $x' := g(x)$ for a map `g` fixed for the whole run. The stopping tests are those of
`Impl/Open.lean`: a residual test `|r| ≤ ftol` at the current point, and the step test
`0 < thr ∧ |x' - x| ≤ thr` with `thr := xtol + rtol * |x'|`, which zero tolerances switch off. For
`fixedPoint` the residual is $g(x) - x$, for the other two it is $f(x)$.
-/

@[expose] public section

namespace SciLean.Impl.Roots

open NumLean SciLean.Roots SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The loop of a one-point iteration after `k` steps, with `fuel = maxIter - k` steps left
(structural recursion on `fuel`, so that `Spec` can unfold it). `step x = (r, x')` returns the
residual `r` at `x` and the next point `x'`, and the loop carries `p = step x`. Each pass: if `r`
is `NaN`, stop with `.nonFinite`; else if `|r| ≤ ftol`, stop with `.converged`; else if `fuel = 0`,
stop with `.maxIter`; else take `x' := p.2` and `p' := step x'`, stop with `.converged` and
`(x', p'.1)` if the step test passes, and continue at `x'` otherwise. The result is the current
point with `iterations = k`, `evals = k + 1` (`k + 2` after a step that converges), and `fx` the
residual there. -/
def iterLoop (step : R → R × R) (cfg : Config R) (fuel k : ℕ) (x : R) (p : R × R) : Result R :=
  if ROps.isNaN p.1 then
    { x, fx := p.1, status := .nonFinite, iterations := k, evals := k + 1 }
  else if ROps.abs p.1 ≤ cfg.ftol then
    { x, fx := p.1, status := .converged, iterations := k, evals := k + 1 }
  else
    match fuel with
    | 0 => { x, fx := p.1, status := .maxIter, iterations := k, evals := k + 1 }
    | fuel + 1 =>
      let x' := p.2
      let p' := step x'
      let thr := cfg.xtol + cfg.rtol * ROps.abs x'
      if decide (0 < thr) && decide (ROps.abs (x' - x) ≤ thr) then
        { x := x', fx := p'.1, status := .converged, iterations := k + 1, evals := k + 2 }
      else iterLoop step cfg fuel (k + 1) x' p'

/-- Fixed-point iteration $x_{k+1} = g(x_k)$. Implements `Roots.fixedPoint`; its docstring is the
contract.

`iterLoop` with `step x := (g x - x, g x)` (one evaluation of `g`), from `x0` with `maxIter` as the
fuel. The result's `fx` is $g(x) - x$ at the returned `x`, and `evals = iterations + 1`. -/
def fixedPoint (g : R → R) (x0 : R) (cfg : Config R := {}) : Result R :=
  let step := fun x => let y := g x; (y - x, y)
  iterLoop step cfg cfg.maxIter 0 x0 (step x0)

/-- Whittaker's method $x_{k+1} = x_k - f(x_k) / λ$. Implements `Roots.whittaker`; its docstring is
the contract.

With `fx0 := f x0`: if `lam` is zero or `NaN` (written `!(decide (lam < 0) || decide (0 < lam))`),
the result is `x0` with `.singular`, `0` iterations and `1` evaluation. Otherwise `iterLoop` with
`step x := (f x, x - f x / lam)` runs from `x0` with `maxIter` as the fuel. The result's `fx` is
`f x` at the returned `x`, and `evals = iterations + 1`. -/
def whittaker (f : R → R) (lam x0 : R) (cfg : Config R := {}) : Result R :=
  let fx0 := f x0
  if !(decide (lam < 0) || decide (0 < lam)) then
    { x := x0, fx := fx0, status := .singular, iterations := 0, evals := 1 }
  else
    let step := fun x => let fx := f x; (fx, x - fx / lam)
    iterLoop step cfg cfg.maxIter 0 x0 (fx0, x0 - fx0 / lam)

/-- The chord loop after `k` steps, with `fuel = maxIter - k` steps left. It is `secantLoop` with
the previous point frozen at `(c, fc)`, `fc = f c`, and the current point `(x, fx)`, `fx = f x`.
Each pass: if `|fx| ≤ ftol`, stop with `.converged`; else if `fuel = 0`, stop with `.maxIter`;
else if `fx = fc` up to rounding, stop with `.singular`; else take
`x' := x - fx * (x - c) / (fx - fc)` and `fx' := f x'`, stop with `.converged` and `(x', fx')` if
the step test passes, and continue at `(x', fx')` otherwise. The result is the current point with
`iterations = k` and `evals = k + 2` (`k + 3` after a step that converges). -/
def chordLoop (f : R → R) (cfg : Config R) (c fc : R) (fuel k : ℕ) (x fx : R) : Result R :=
  if ROps.abs fx ≤ cfg.ftol then
    { x, fx, status := .converged, iterations := k, evals := k + 2 }
  else
    match fuel with
    | 0 => { x, fx, status := .maxIter, iterations := k, evals := k + 2 }
    | fuel + 1 =>
      if isTiny (fx - fc) (ROps.abs fx + ROps.abs fc) then
        { x, fx, status := .singular, iterations := k, evals := k + 2 }
      else
        let x' := x - fx * (x - c) / (fx - fc)
        let fx' := f x'
        let thr := cfg.xtol + cfg.rtol * ROps.abs x'
        if decide (0 < thr) && decide (ROps.abs (x' - x) ≤ thr) then
          { x := x', fx := fx', status := .converged, iterations := k + 1, evals := k + 3 }
        else chordLoop f cfg c fc fuel (k + 1) x' fx'

/-- The chord method with the fixed point `c`. Implements `Roots.chord`; its docstring is the
contract.

`chordLoop` from `(c, f c)` and `(x0, f x0)` (two evaluations) with `maxIter` as the fuel. The
result's `fx` is `f x` at the returned `x`, and `evals = iterations + 2`. -/
def chord (f : R → R) (c x0 : R) (cfg : Config R := {}) : Result R :=
  chordLoop f cfg c (f c) cfg.maxIter 0 x0 (f x0)

end SciLean.Impl.Roots
