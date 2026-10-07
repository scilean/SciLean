module

public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Scalar

/-!
# Bracketing root finders

Implementations of `Roots.bisection` and `Roots.brent`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Roots

open NumLean SciLeanReborn.Roots SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The bisection loop on the bracket `(a, b)` with cached `fa = f a`, after `k` halvings and with
`fuel = maxIter - k` halvings left (structural recursion on `fuel`, so that `Spec` can unfold it).
Each pass takes the midpoint `m := (a + b) / 2` and `fm := f m`. It stops with `.converged` if
`|b - a| ≤ xtol + rtol * |m|`, else with `.maxIter` if `fuel = 0`, else continues with `(a, m)` if
`fa * fm ≤ 0` and with `(m, b)` (and `fa := fm`) otherwise. The result is always `m` and `fm`,
with `iterations = k` and `evals = k + 3`. -/
def bisectionLoop (f : R → R) (xtol rtol : R) (fuel k : ℕ) (a b fa : R) : Result R :=
  let m := (a + b) / 2
  let fm := f m
  if rle (rabs (b - a)) (xtol + rtol * rabs m) then
    { x := m, fx := fm, status := .converged, iterations := k, evals := k + 3 }
  else
    match fuel with
    | 0 => { x := m, fx := fm, status := .maxIter, iterations := k, evals := k + 3 }
    | fuel + 1 =>
      if rle (fa * fm) 0 then bisectionLoop f xtol rtol fuel (k + 1) a m fa
      else bisectionLoop f xtol rtol fuel (k + 1) m b fm

/-- Bisection on a sign-changing bracket. Implements `Roots.bisection`; its docstring is the
contract.

With `fa := f a` and `fb := f b`: if `0 < fa * fb` the result is `a` with `noBracket`, `0`
iterations and `2` evaluations. Otherwise `bisectionLoop` runs on `(a, b)`, keeping the endpoints
in the given order (`a ≤ b` is not required). Every other result is the midpoint of the bracket
after `iterations` halvings, so `evals = iterations + 3` unless the status is `noBracket`. -/
def bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  let fa := f a
  let fb := f b
  if rlt 0 (fa * fb) then
    { x := a, fx := fa, status := .noBracket, iterations := 0, evals := 2 }
  else
    bisectionLoop f cfg.xtol cfg.rtol cfg.maxIter 0 a b fa

/-- Brent–Dekker on a sign-changing bracket. Implements `Roots.brent`; its docstring is the
contract. -/
def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R := by
  sorry

end SciLeanReborn.Impl.Roots
