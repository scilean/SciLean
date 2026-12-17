/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Bracketing root finders

Implementations of `Roots.bisection` and `Roots.brent`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Roots

open NumLean SciLean.Roots SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The bisection loop on the bracket `(a, b)` with cached `fa = f a`, after `k` halvings and with
`fuel = maxIter - k` halvings left (structural recursion on `fuel`, so that `Spec` can unfold it).
Each pass takes the midpoint `m := (a + b) / 2` and `fm := f m`. It stops with `.nonFinite` if `fm`
is `NaN`, else with `.converged` if
`|b - a| ≤ xtol + rtol * |m|`, else with `.maxIter` if `fuel = 0`, else continues with `(a, m)` if
`fa * fm ≤ 0` and with `(m, b)` (and `fa := fm`) otherwise. The result is always `m` and `fm`,
with `iterations = k` and `evals = k + 3`. -/
def bisectionLoop (f : R → R) (xtol rtol : R) (fuel k : ℕ) (a b fa : R) : Result R :=
  let m := (a + b) / 2
  let fm := f m
  if ROps.isNaN fm then
    { x := m, fx := fm, status := .nonFinite, iterations := k, evals := k + 3 }
  else if ROps.abs (b - a) ≤ xtol + rtol * ROps.abs m then
    { x := m, fx := fm, status := .converged, iterations := k, evals := k + 3 }
  else
    match fuel with
    | 0 => { x := m, fx := fm, status := .maxIter, iterations := k, evals := k + 3 }
    | fuel + 1 =>
      if fa * fm ≤ 0 then bisectionLoop f xtol rtol fuel (k + 1) a m fa
      else bisectionLoop f xtol rtol fuel (k + 1) m b fm

/-- Bisection on a sign-changing bracket. Implements `Roots.bisection`; its docstring is the
contract.

With `fa := f a` and `fb := f b`: if one is `NaN` the result is that end with `nonFinite`, `0`
iterations and `2` evaluations. If `0 < fa * fb` the result is `a` with `noBracket`, `0`
iterations and `2` evaluations. Otherwise `bisectionLoop` runs on `(a, b)`, keeping the endpoints
in the given order (`a ≤ b` is not required). Every other result is the midpoint of the bracket
after `iterations` halvings, so `evals = iterations + 3` unless no iteration ran on a bad end. -/
def bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  let fa := f a
  let fb := f b
  if ROps.isNaN fa then
    { x := a, fx := fa, status := .nonFinite, iterations := 0, evals := 2 }
  else if ROps.isNaN fb then
    { x := b, fx := fb, status := .nonFinite, iterations := 0, evals := 2 }
  else if 0 < fa * fb then
    { x := a, fx := fa, status := .noBracket, iterations := 0, evals := 2 }
  else
    bisectionLoop f cfg.xtol cfg.rtol cfg.maxIter 0 a b fa

/-- The state of Brent–Dekker. `b` is the best point (`|fb| ≤ |fa|` after every step) and `a` the
contrapoint, so that `f a * f b ≤ 0`; `c` is the previous `b` and `d` the `b` before it;
`fa`, `fb`, `fc` are the cached values of `f` there; `mflag` records that the last step was a
bisection. -/
structure BrentState (R : Type) where
  /-- The contrapoint. -/
  a : R
  /-- The best point. -/
  b : R
  /-- The previous best point. -/
  c : R
  /-- The best point before `c`. -/
  d : R
  /-- `f a`. -/
  fa : R
  /-- `f b`. -/
  fb : R
  /-- `f c`. -/
  fc : R
  /-- Whether the last step was a bisection. -/
  mflag : Bool

/-- The state oriented so that `|fb| ≤ |fa|`: swap `(a, fa)` and `(b, fb)` if `|fa| < |fb|`, else
keep it. -/
def BrentState.orient (st : BrentState R) : BrentState R :=
  if ROps.abs st.fa < ROps.abs st.fb then
    { st with a := st.b, b := st.a, fa := st.fb, fb := st.fa }
  else st

/-- The initial state of Brent–Dekker on `(a, b)` with `fa = f a` and `fb = f b`: orient so that
`|fb| ≤ |fa|` (the swapped points are the new `a`, `b`), then `c := a`, `fc := fa`, `d := a`
and `mflag := true`. -/
def brentInit (a b fa fb : R) : BrentState R :=
  let st := BrentState.orient { a, b, c := a, d := a, fa, fb, fc := fa, mflag := true }
  { st with c := st.a, d := st.a, fc := st.fa }

/-- One Brent–Dekker step, as in Roots.jl's `Brent()`. With `δ := xtol + rtol * |b|`, the
candidate `s₀` is inverse quadratic interpolation through `(a, fa)`, `(b, fb)`, `(c, fc)`
if `fa ≠ fc` and `fb ≠ fc`, else the secant step `b - fb * (b - a) / (fb - fa)`. With
`u := (3 * a + b) / 4`, `s₀` is rejected, and the bisection `s := (a + b) / 2` taken with
`mflag := true`, if any of these holds: `s₀` is not strictly between `u` and `b`;
`mflag ∧ |s₀ - b| ≥ |b - c| / 2`; `¬mflag ∧ |s₀ - b| ≥ |c - d| / 2`; `mflag ∧ |b - c| ≤ δ`;
`¬mflag ∧ |c - d| ≤ δ`. Otherwise `s := s₀` and `mflag := false`. Then `fs := f s`,
`d := c`, `(c, fc) := (b, fb)`, and `(b, fb) := (s, fs)` if `fa * fs < 0`, else
`(a, fa) := (s, fs)`; finally `orient`. An exact zero `fs = 0` therefore always ends up in `b`.
Exact equalities are tested as `¬(x < y ∨ y < x)`. -/
def brentStep (f : R → R) (cfg : Config R) (st : BrentState R) : BrentState R :=
  let s₀ :=
    if !req st.fa st.fc && !req st.fb st.fc then
      st.a * st.fb * st.fc / ((st.fa - st.fb) * (st.fa - st.fc)) +
        st.b * st.fa * st.fc / ((st.fb - st.fa) * (st.fb - st.fc)) +
        st.c * st.fa * st.fb / ((st.fc - st.fa) * (st.fc - st.fb))
    else st.b - st.fb * (st.b - st.a) / (st.fb - st.fa)
  let u := (3 * st.a + st.b) / 4
  let lo := ROps.min u st.b
  let hi := ROps.max u st.b
  let δ := cfg.xtol + cfg.rtol * ROps.abs st.b
  let bisect :=
    !(decide (lo < s₀) && decide (s₀ < hi)) ||
    (st.mflag && decide (ROps.abs (st.b - st.c) / 2 ≤ ROps.abs (s₀ - st.b))) ||
    (!st.mflag && decide (ROps.abs (st.c - st.d) / 2 ≤ ROps.abs (s₀ - st.b))) ||
    (st.mflag && decide (ROps.abs (st.b - st.c) ≤ δ)) ||
    (!st.mflag && decide (ROps.abs (st.c - st.d) ≤ δ))
  let s := if bisect then (st.a + st.b) / 2 else s₀
  let fs := f s
  BrentState.orient <|
    if st.fa * fs < 0 then
      { a := st.a, b := s, c := st.b, d := st.c, fa := st.fa, fb := fs, fc := st.fb,
        mflag := bisect }
    else
      { a := s, b := st.b, c := st.b, d := st.c, fa := fs, fb := st.fb, fc := st.fb,
        mflag := bisect }

/-- The Brent–Dekker loop after `k` steps, with `fuel = maxIter - k` steps left (structural
recursion on `fuel`, so that `Spec` can unfold it). Each pass, on the state `st`, with
`δ := xtol + rtol * |b|`: if `fb` or `fa` is `NaN`, stop with `.nonFinite` at that point; (i) if
`fb = 0` exactly, stop with `x := b`, status `.converged` if
`0 ≤ δ` and `.maxIter` otherwise (the stopping test cannot pass with negative tolerances);
(ii) else if `|b - a| ≤ δ` stop with `.converged`; (iii) else if `fuel = 0` stop with `.maxIter`;
(iv) else continue with `brentStep f cfg st` and `k + 1`. The result is `x := b`, `fx := fb`,
`iterations := k` and `evals := k + 2`. -/
def brentLoop (f : R → R) (cfg : Config R) (fuel k : ℕ) (st : BrentState R) : Result R :=
  let δ := cfg.xtol + cfg.rtol * ROps.abs st.b
  if ROps.isNaN st.fb then
    { x := st.b, fx := st.fb, status := .nonFinite, iterations := k, evals := k + 2 }
  else if ROps.isNaN st.fa then
    { x := st.a, fx := st.fa, status := .nonFinite, iterations := k, evals := k + 2 }
  else if reqStrict st.fb 0 then
    { x := st.b, fx := st.fb, status := if 0 ≤ δ then .converged else .maxIter,
      iterations := k, evals := k + 2 }
  else if ROps.abs (st.b - st.a) ≤ δ then
    { x := st.b, fx := st.fb, status := .converged, iterations := k, evals := k + 2 }
  else
    match fuel with
    | 0 => { x := st.b, fx := st.fb, status := .maxIter, iterations := k, evals := k + 2 }
    | fuel + 1 => brentLoop f cfg fuel (k + 1) (brentStep f cfg st)

/-- Brent–Dekker on a sign-changing bracket. Implements `Roots.brent`; its docstring is the
contract.

With `fa := f a` and `fb := f b`: if one is `NaN` the result is that end with `nonFinite`, `0`
iterations and `2` evaluations. If `0 < fa * fb` the result is `a` with `noBracket`, `0`
iterations and `2` evaluations. Otherwise `brentLoop` runs from `brentInit a b fa fb`, with
`maxIter` as the fuel; the endpoints may be in either order. The result is the best point `b` of
the final state, so `evals = iterations + 2`. A root at an endpoint
is found with `0` iterations. -/
def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  let fa := f a
  let fb := f b
  if ROps.isNaN fa then
    { x := a, fx := fa, status := .nonFinite, iterations := 0, evals := 2 }
  else if ROps.isNaN fb then
    { x := b, fx := fb, status := .nonFinite, iterations := 0, evals := 2 }
  else if 0 < fa * fb then
    { x := a, fx := fa, status := .noBracket, iterations := 0, evals := 2 }
  else
    brentLoop f cfg cfg.maxIter 0 (brentInit a b fa fb)

end SciLean.Impl.Roots
