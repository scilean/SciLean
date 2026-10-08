module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Scalar

/-!
# One-dimensional minimization

Implementations of `minimize1D` and `goldenSection`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Minimize `f : R → R` on `[a, b]` by Brent's method. Implements `Optim.minimize1D`; its docstring is the contract. -/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R := by
  sorry

/-- The golden-section loop on the bracket `[a, b]` with interior points `c = b - (b - a) * ip` and
`d = a + (b - a) * ip` and cached values `fc = f c`, `fd = f d`, after `k` steps and with
`fuel = maxIter - k` steps left (structural recursion on `fuel`, so that `Spec` can unfold it).
Each pass takes the better interior point `x` (`c` if `fc < fd`, else `d`). It stops with
`.converged` if `b - a ≤ xtol + rtol * |x|`, else with `.maxIter` if `fuel = 0`, else takes a step
with one new evaluation of `f`: if `fc < fd` the bracket becomes `[a, d]`, the old `c` becomes the
right interior point and the new left one is computed by the formula; otherwise the bracket becomes
`[c, b]`, the old `d` becomes the left interior point and the new right one is computed. The result
is `x` and `fc` or `fd` with `iterations = k`. -/
def goldenSectionLoop (f : R → R) (ip xtol rtol : R) (fuel k : ℕ) (a b c fc d fd : R) :
    Result R R :=
  let useC := rlt fc fd
  let x := if useC then c else d
  let fx := if useC then fc else fd
  if rle (b - a) (xtol + rtol * rabs x) then
    { x := x, f := fx, status := .converged, iterations := k, evals := k + 2 }
  else
    match fuel with
    | 0 => { x := x, f := fx, status := .maxIter, iterations := k, evals := k + 2 }
    | fuel + 1 =>
      if useC then
        let c' := d - (d - a) * ip
        goldenSectionLoop f ip xtol rtol fuel (k + 1) a d c' (f c') c fc
      else
        let d' := c + (b - c) * ip
        goldenSectionLoop f ip xtol rtol fuel (k + 1) c b d fd d' (f d')

/-- Golden-section search on `[a, b]`. Implements `Optim.goldenSection`; its docstring is the
contract.

The endpoints are ordered first (`a ≤ b` is not required). With `ip := (√5 - 1) / 2 = 1/φ`, the
interior points are `c = b - (b - a) * ip` and `d = a + (b - a) * ip`, and each step reuses one of
them (see `goldenSectionLoop`), so `f` is evaluated twice at the start and once per step: `evals =
iterations + 2`. Each pass first takes `x`, the better interior point (`c` if `f c < f d`, else
`d`), and then: if `b - a ≤ xtol + rtol * |x|` it stops with `.converged`; else if no iteration is
left (`iterations = maxIter`) it stops with `.maxIter`; else it takes a step, which shrinks the
bracket by `ip`. The result is `x` and `f x`. -/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R :=
  let lo := rmin a b
  let hi := rmax a b
  let ip : R := (ROps.sqrt (5 : R) - 1) / 2
  let c := hi - (hi - lo) * ip
  let d := lo + (hi - lo) * ip
  goldenSectionLoop f ip xtol rtol maxIter 0 lo hi c (f c) d (f d)

end SciLeanReborn.Impl.Optim
