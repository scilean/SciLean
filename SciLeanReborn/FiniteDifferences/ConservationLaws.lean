module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Impl.ConservationLaws
public import SciLeanReborn.FiniteDifferences.Internal.Impl.SSP
public import SciLeanReborn.ODE.Types

/-!
# Finite differences: scalar conservation laws

The method of lines for `uₜ + f(u)ₓ = 0` on a uniform grid of spacing `h`: the semidiscrete
right-hand side `u ↦ -(F_{i+1/2} - F_{i-1/2}) / h`, to be integrated by the ODE area.

The equation is one `ConservationLaw` value (the flux `f` and its derivative `f'`), passed to
every entry point.

* `Flux.eval`: the numerical fluxes. `ConservationLaw.globalSpeed`: `maxᵢ |f' uᵢ|` of the data.
* `Limiter.phi`: the slope limiters.
* `rhs`, `rhsInPlace`: the semidiscrete right-hand side of a `Scheme` for a law.
* `cflStep`: the largest stable explicit step.
* `sspRK2`, `sspRK3`: the strong stability preserving Runge–Kutta tableaus, for
  `ODE.Method.custom`.

Time stepping is `ODE.solveFixed` / `ODE.solveFinalInPlace` with `.custom sspRK3 3`; this area
has no time integrator of its own. The statements about these functions are in
`SciLeanReborn.FiniteDifferences.ConservationLawsSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Limiter

/-- The limiter function `φ(r)` of the ratio `r` of consecutive differences: `minmod`
`max 0 (min r 1)`, `vanLeer` `(r + |r|) / (1 + |r|)`, `superbee`
`max 0 (max (min (2 r) 1) (min r 2))`, `mc` `max 0 (min (min (2 r) ((1 + r) / 2)) 2)`, and `0`
for `none`. The slope of a cell is `φ(r) · (u_{i+1} - uᵢ)` with `r = (uᵢ - u_{i-1}) /
(u_{i+1} - uᵢ)`, and `φ(r) = 0` where the denominator is `0`. -/
def phi (lim : Limiter) (r : R) : R :=
  Impl.FinDiff.limiterPhi lim r

end Limiter

namespace ConservationLaw

/-- The global speed `maxᵢ |f' uᵢ|` of the grid data `u : R^[n]`, `0` for `n = 0`: the speed of
`Flux.globalLaxFriedrichs`, of the flux splitting `f^± = (f u ± α u) / 2` of `Scheme.weno` and
the speed bound of `cflStep`. -/
def globalSpeed {n : ℕ} (law : ConservationLaw R) (u : R^[n]) : R :=
  Impl.FinDiff.globalSpeed law u

end ConservationLaw

namespace Flux

/-- The numerical flux `F(a, b)` of the law through an interface with the left state `a` and the
right state `b`: `(f a + f b) / 2 - α' (b - a) / 2`, with `α'` the given speed (`laxFriedrichs α'`),
the argument `α` (`globalLaxFriedrichs`, the global speed `law.globalSpeed u` of the data, which
`rhs` supplies) or the local speed `max |f' a| |f' b|` (`rusanov`). -/
def eval (flux : Flux R) (law : ConservationLaw R) (α a b : R) : R :=
  Impl.FinDiff.fluxEval flux law α a b

end Flux

/-- The semidiscrete right-hand side `u ↦ -(F_{i+1/2} - F_{i-1/2}) / h` of the scheme for the
law `uₜ + f(u)ₓ = 0` with the grid data `u : R^[n]`, written into `dst`. `Scheme.weno rec`: the
flux splitting with `law.globalSpeed u`, the reconstruction `rec` of `f^+` from the left and
`f^-` from the right, `F_{i+1/2} = f^+_{i+1/2} + f^-_{i+1/2}`. `Scheme.muscl lim flux`: the
left and right states at `i + 1/2` from the `lim`-limited slopes, `F_{i+1/2} = flux.eval law α
u⁻ u⁺` with `α = law.globalSpeed u`. Ghost values come from `bc` (`Boundary`). `u` is only
read; the old contents of `dst` are never read, and `dst` is reused when it is unique. Use as
the right-hand side of the ODE solvers: `fun _ x dx => rhsInPlace law scheme bc h x dx`. -/
def rhsInPlace {n : ℕ} (law : ConservationLaw R) (scheme : Scheme R) (bc : Boundary R) (h : R)
    (u : R^[n]) (dst : R^[n]) : R^[n] :=
  Impl.FinDiff.rhsInPlace law scheme bc h u dst

/-- The semidiscrete right-hand side of the scheme, see `rhsInPlace` (the pure variant, defined
from it). -/
def rhs {n : ℕ} (law : ConservationLaw R) (scheme : Scheme R) (bc : Boundary R) (h : R)
    (u : R^[n]) : R^[n] :=
  rhsInPlace law scheme bc h u 0

/-- The largest stable explicit step: `cfl · h / law.globalSpeed u`, and `cfl · h` when the
maximal speed is `0` (any step is stable). `cfl` is the Courant number the time integrator
allows (`≤ 1` for forward Euler and the SSP methods). -/
def cflStep {n : ℕ} (law : ConservationLaw R) (u : R^[n]) (h cfl : R) : R :=
  Impl.FinDiff.cflStep law u h cfl

/-- The two-stage, second-order SSP Runge–Kutta method (Shu and Osher 1988): the Shu–Osher
form `u¹ = u + h L(u)`, `u⁺ = u/2 + (u¹ + h L(u¹)) / 2`, as a Butcher tableau (it is Heun's
method). -/
def sspRK2 : ODE.Tableau R 2 :=
  Impl.FinDiff.sspRK2

/-- The three-stage, third-order SSP Runge–Kutta method (Shu and Osher 1988): the Shu–Osher
form `u¹ = u + h L(u)`, `u² = 3/4 u + 1/4 (u¹ + h L(u¹))`, `u⁺ = 1/3 u + 2/3 (u² + h L(u²))`,
as a Butcher tableau with `a = [[0, 0, 0], [1, 0, 0], [1/4, 1/4, 0]]`, `b = (1/6, 1/6, 2/3)`,
`c = (0, 1, 1/2)`. No embedded solution (`bHat = none`). -/
def sspRK3 : ODE.Tableau R 3 :=
  Impl.FinDiff.sspRK3

end SciLeanReborn.FinDiff
