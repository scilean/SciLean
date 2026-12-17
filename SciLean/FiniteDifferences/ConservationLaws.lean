/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Reconstruction
public import SciLean.FiniteDifferences.Internal.Impl.ConservationLaws
public import SciLean.FiniteDifferences.Internal.Impl.SSP
public import SciLean.ODE.Types

/-!
# Finite differences: scalar conservation laws

Discretizes $u_t + f(u)_x = 0$ in space, leaving an ODE to integrate in time (the method of lines).
This area has no time integrator of its own.

1. Describe the equation with a `SciLean.FinDiff.ConservationLaw`.
2. Choose a `SciLean.FinDiff.Scheme` and a `SciLean.FinDiff.Boundary`, and compute the right-hand
   side with `rhs`, or `rhsInPlace` to reuse a buffer.
3. Choose a step with `cflStep`, and integrate with `SciLean.ODE.solveFixed` and `sspRK3` or
   `sspRK2`.

```lean
-- Advection of a sine around a periodic unit interval.
let law : FinDiff.ConservationLaw Float := ⟨fun u => u, fun _ => 1⟩
let t1 : Float := 1
let h : Float := 1 / 50
let u0 : Float^[50] := Tensor.ofFn fun i : Fin 50 =>
  Float.sin (6.283185307179586 * i.val.toFloat * h)
let steps := (t1 / FinDiff.cflStep law u0 h 0.5).ceil.toUInt64.toNat
let r := ODE.solveFixedFinal
  (fun _ u => FinDiff.rhs law .weno .periodic h u)
  0 t1 u0 steps (.custom FinDiff.sspRK3 3)
-- r.x is back at u0, within about 1e-4: one full period.
```

For what these functions guarantee, see `SciLean.FiniteDifferences.ConservationLawsSpec`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Limiter

/-- Evaluates the limiter $φ(r)$ at the ratio `r` of consecutive differences; the formulas are on
the cases of `SciLean.FinDiff.Limiter`. `rhs` handles a zero difference itself: the slope is then
`0`, and this function is not called. -/
def phi (lim : Limiter) (r : R) : R :=
  Impl.FinDiff.limiterPhi lim r

end Limiter

namespace ConservationLaw

/-- The fastest wave speed in the data, $\max_i |f'(u_i)|$, and `0` for `n = 0`. It is the speed
used by `cflStep`, `SciLean.FinDiff.Flux.globalLaxFriedrichs` and `SciLean.FinDiff.Scheme.weno`. -/
def globalSpeed {n : ℕ} (law : ConservationLaw R) (u : R^[n]) : R :=
  Impl.FinDiff.globalSpeed law u

end ConservationLaw

namespace Flux

/-- Evaluates the numerical flux through an interface:
$(f(a) + f(b)) / 2 - s (b - a) / 2$, with the speed $s$ set by the kind of flux.

* `flux`: the kind of flux. `laxFriedrichs` uses its own speed, `rusanov` uses
  $\max(|f'(a)|, |f'(b)|)$, and `globalLaxFriedrichs` uses `α`.
* `law`: the conservation law.
* `α`: the global speed. It is ignored unless `flux` is `globalLaxFriedrichs`. `rhs` passes
  `law.globalSpeed u`.
* `a`, `b`: the left and right states.

```lean
let burgers : FinDiff.ConservationLaw Float :=
  ⟨fun u => u ^ 2 / 2, fun u => u⟩
let F := FinDiff.Flux.rusanov.eval burgers 0 1 0
-- F is 0.75.
```
-/
def eval (flux : Flux R) (law : ConservationLaw R) (α a b : R) : R :=
  Impl.FinDiff.fluxEval flux law α a b

end Flux

/-- Same as `rhs`, writing into the buffer `dst`. The old contents of `dst` are never read, and
`dst` is reused when it is unique. To use it with an in-place ODE solver such as
`SciLean.ODE.solveFixedFinalInPlace`, pass `fun _ x dx => rhsInPlace law scheme bc h x dx`. -/
def rhsInPlace {n : ℕ} (law : ConservationLaw R) (scheme : Scheme R) (bc : Boundary R) (h : R)
    (u : R^[n]) (dst : R^[n]) : R^[n] :=
  Impl.FinDiff.rhsInPlace law scheme bc h u dst

/-- Computes the right-hand side $-(F_{i+1/2} - F_{i-1/2}) / h$ of the discretized conservation law:
the $u_t$ to pass to an ODE solver. The cost is `O(n)`, with one global speed per call.

* `law`: the conservation law.
* `scheme`: `.weno` or `.muscl`; see `SciLean.FinDiff.Scheme`.
* `bc`: what to read beyond the ends of the grid, with the spacing `h`. `.oneSided` repeats the
  nearest node, which suits an outflow boundary.
* `h`: the spacing.
* `u`: the data.

With `periodic`, the entries sum to `0`, so $∑_i u_i$ is conserved.

```lean
let burgers : FinDiff.ConservationLaw Float :=
  ⟨fun u => u ^ 2 / 2, fun u => u⟩
let du := FinDiff.rhs burgers .muscl .oneSided 1.0
  (⊞[1.0, 1, 0, 0] : Float^[4])
-- du is (0, -0.25, 0.75, 0): the step moves to the right.
```
-/
def rhs {n : ℕ} (law : ConservationLaw R) (scheme : Scheme R) (bc : Boundary R) (h : R)
    (u : R^[n]) : R^[n] :=
  rhsInPlace law scheme bc h u 0

/-- Computes the time step `cfl · h / law.globalSpeed u`, or `cfl · h` when the speed is `0`.

* `law`: the conservation law.
* `u`: the current data.
* `h`: the spacing.
* `cfl`: the Courant number, usually at most `1` for forward Euler and the SSP methods.

Stability is proved only for forward Euler with the first-order scheme and a Lax–Friedrichs flux
whose speed bounds $|f'|$ everywhere (`SciLean.FinDiff.euler_tvd_laxFriedrichs`), and so for
`sspRK3` on that scheme. Other schemes are not covered, and the speed here comes only from the
data, so a smaller `cfl` such as `0.5` is safer. The speed changes as the data evolves, so a step
from the initial data can become too large.

```lean
let burgers : FinDiff.ConservationLaw Float :=
  ⟨fun u => u ^ 2 / 2, fun u => u⟩
let τ := FinDiff.cflStep burgers (⊞[1.0, -2, 0.5] : Float^[3]) 0.1 0.5
-- τ is 0.025.
```
-/
def cflStep {n : ℕ} (law : ConservationLaw R) (u : R^[n]) (h cfl : R) : R :=
  Impl.FinDiff.cflStep law u h cfl

/-- The two-stage, second-order strong stability preserving Runge–Kutta method (Shu and Osher 1988),
as a `SciLean.ODE.Tableau` for `.custom sspRK2 2`. It is the same method as Heun's. The citation is
not yet checked against the paper. -/
def sspRK2 : ODE.Tableau R 2 :=
  Impl.FinDiff.sspRK2

/-- The three-stage, third-order strong stability preserving Runge–Kutta method (Shu and Osher
1988), as a `SciLean.ODE.Tableau` for `.custom sspRK3 3`. Each step is a convex combination of
forward Euler steps (`SciLean.FinDiff.sspRK3_step`), so it preserves the bounds that forward Euler
has. It has no
embedded error estimate, so use it with fixed steps. The citation is not yet checked against the
paper. -/
def sspRK3 : ODE.Tableau R 3 :=
  Impl.FinDiff.sspRK3

end SciLean.FinDiff
