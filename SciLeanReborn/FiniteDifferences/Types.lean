module

public import SciLeanReborn.Basic

/-!
# Finite differences: shared types

The data types of `SciLeanReborn.FiniteDifferences`, imported by the `Impl` and `Spec` modules
and re-exported by the umbrella:

* stencils and boundaries: `Stencil`, `Boundary`;
* numerical differentiation of functions: `Derivatives.Config`, `Status`, `Result` (the
  difference quotient itself is a `Stencil`);
* reconstruction and conservation laws: `Reconstruction`, `ConservationLaw`, `Limiter`, `Flux`,
  `Scheme`;
* compact schemes: `Compact` (a coupling and a right-hand `Stencil`), `Compact.Closure`.

Grid conventions. They hold for every entry point of the area.

* **Nodes.** Node-centred data is `u : R^[n]` with `uᵢ = u(x₀ + i h)`, `i = 0, …, n - 1`.
* **Cells.** Cell averages are `ūᵢ = (1/h) ∫ u` over the cell `[x₀ + i h, x₀ + (i + 1) h]`; data
  for reconstruction is `ū : R^[n]`.
* **Interfaces.** The interface `i + 1/2`, the point `x₀ + (i + 1) h` between cells `i` and
  `i + 1`, is indexed by `i`: `u⁻ᵢ₊₁/₂` is the value reconstructed from the left (from cell `i`)
  and `u⁺ᵢ₊₁/₂` the one reconstructed from the right (from cell `i + 1`).
* **Periodic indices.** With `Boundary.periodic` every index is taken modulo `n`.
* **Spacing.** The spacing `h` is an explicit argument of every entry point, never a field of
  the data. A difference operator never needs the position `x₀` of the first node, so there is
  no grid type; the initial data of an example is built from `x₀ + i h` directly.
* **Argument shape.** Every operator on grid data has the same shape: the implicit sizes first,
  then the method (`Stencil`, `Reconstruction`, `Compact`, or the `ConservationLaw` with its
  `Scheme`), the boundary treatment `bc : Boundary R`, the spacing `h`, and the data `u`:
  `Stencil.apply s bc h u`, `Stencil.applyAxis s axis bc h u` (the axis belongs to the
  method), `laplacian1D bc h u`, `laplacian2D bc hx hy u`,
  `Compact.applyPeriodic c h u` (periodic only), `reconstruct method bc ū` (no spacing needed),
  `rhs law scheme bc h u`. The one exception is `poisson1D h f`, whose boundary is always
  Dirichlet and given by the named arguments `left` and `right` (default `0`), not by a
  `Boundary`.
* **Weights at unit spacing.** Stencil weights are for `h = 1`; entry points divide by
  `h ^ derivative`.

Every entry point is total: failure is reported by the `Status` of a result, never by an
exception.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-- A finite difference stencil with `k` points, as data (like `Quad.Rule` and `ODE.Tableau`):
the approximation of the `derivative`-th derivative of a function `u` at the node `i` of a grid
with spacing `h` is `(∑ⱼ wⱼ u_{i + oⱼ}) / h ^ derivative` with the offsets `oⱼ = offsets[j]` and
the weights `wⱼ = weights[j]`. The weights are for unit spacing; `apply`-style entry points
divide by `h ^ derivative`. The offsets are pairwise distinct. `order` is the formal order
`p`: the approximation is exact on polynomials of degree `< k` and the error is `O(h ^ p)` on
smooth functions (the Taylor bound is a Theory statement). -/
structure Stencil (R : Type) (k : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Offsets `oⱼ` of the points from the node, in grid units (`u_{i + oⱼ}`); may be negative,
  one-sided or asymmetric. -/
  offsets : Vector ℤ k
  /-- Weights `wⱼ` for unit spacing, aligned with `offsets`. -/
  weights : R^[k]
  /-- The order `m` of the derivative approximated (`m = 1` first derivative, `m = 2` second). -/
  derivative : ℕ
  /-- Formal order `p` of accuracy: the error is `O(h ^ p)`; for a centred stencil of `k` points
  it is `k - m` rounded up to even. -/
  order : ℕ

/-- Whether the offsets of a stencil are symmetric about the node (`-o` is an offset whenever
`o` is). The error of a symmetric stencil has an expansion in `h ^ p, h ^ (p + 2), …`, that of
any other stencil in `h ^ p, h ^ (p + 1), …`, `p = order`; Richardson extrapolation
(`Derivatives.derivative`) eliminates the terms one by one. -/
def Stencil.isSymmetric {R : Type} {k : ℕ} {Rs : ℕ → Type} [RealModelOps R Rs]
    (s : Stencil R k) : Bool :=
  s.offsets.toArray.all fun o => s.offsets.toArray.contains (-o)

/-- Treatment of the ends of a grid `R^[n]` when a stencil reaches outside `0, …, n - 1`.
`Boundary` is data: operators are applied to the boundary treatment `bc`, and the padded (ghost
node) form is internal. -/
inductive Boundary (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Periodic: node `i` is node `i mod n`; the grid has `n` distinct nodes and the stencil
  wraps around. -/
  | periodic
  /-- Dirichlet: `left` and `right` are the values `u₋₁` and `uₙ` at the ghost nodes beyond the
  two ends; the grid nodes `0, …, n - 1` are the unknowns. A stencil reaching further gets the
  ghost values `u₋ⱼ = u₋₁ + (j - 1) (u₋₁ - u₀)` and `uₙ₋₁₊ⱼ = uₙ + (j - 1) (uₙ - uₙ₋₁)`,
  `j ≥ 2`, by linear extrapolation of the two nodes nearest to the end. -/
  | dirichlet (left right : R)
  /-- Neumann: `left` and `right` are the derivatives `u'(x₀)` and `u'(x₀ + (n - 1) h)` at the
  end nodes. The ghost values come from the second-order one-sided formula for the end
  derivative: `u₋ⱼ = u_j - 2 j h left` and `uₙ₋₁₊ⱼ = u_{n-1-j} + 2 j h right`, `j ≥ 1` (the
  ghost nodes are not independent unknowns). -/
  | neumann (left right : R)
  /-- One-sided: no ghost values; near the ends the stencil is replaced by the Fornberg stencil
  on the nearest `max k (order + derivative)` nodes inside the grid (shifted inside), so that the
  formal order `order` is kept (exact on polynomials of degree `< max k (order + derivative)`) and
  the boundary nodes are the unknowns. For the centred named stencils this is one node more than
  `k`: row `0` of `central2` is `(-3 u₀ + 4 u₁ - u₂) / (2 h)`. -/
  | oneSided

namespace Derivatives

/-- Options of `Derivatives.derivative`; the difference quotient is the `Stencil` argument, not
part of the options. The estimate is Richardson extrapolation on the quotients with the steps
`step`, `step / factor`, …, `step / factor ^ levels`; `levels = 0` is the single difference
quotient with the step `step`, no extrapolation. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- The first (largest) step `h₀`. `none` means automatic: with `p = s.order` and
  `m = s.derivative` of the stencil `s`, `machinePrec ^ (1 / (p + m)) · max 1 |x|` at the point
  `x` (the truncation error `h ^ p` balances the rounding error `machinePrec / h ^ m`); this is
  `machinePrec ^ (1/3)` for `central2` and `machinePrec ^ (1/2)` for `forward1`. -/
  step : Option R := none
  /-- The number of Richardson levels after the first quotient: the table has `levels + 1`
  rows and `levels + 1` quotients are computed. -/
  levels : ℕ := 4
  /-- The ratio of successive steps, `h_{j+1} = h_j / factor`; `factor > 1`. -/
  factor : R := 2
  /-- Relative tolerance: the result is `converged` when `error ≤ atol + rtol · |value|`. -/
  rtol : R := 1e-8
  /-- Absolute tolerance, see `rtol`. -/
  atol : R := 1e-12

/-- Why `Derivatives.derivative` stopped. -/
inductive Status where
  /-- The error estimate is within the tolerance of `Config`. -/
  | converged
  /-- All `levels` Richardson levels were used and the error estimate is still above the
  tolerance; `value` is the best extrapolated value. -/
  | maxLevels
  /-- The step fell below the resolution at the point (`|x ± h| = |x|` in the scalar type, or
  a non-finite quotient), so further levels would only add rounding error. -/
  | stepTooSmall
  deriving Repr, DecidableEq, Inhabited

/-- The result of `Derivatives.derivative`. -/
structure Result (R : Type) where
  /-- The estimate of the derivative: the last Richardson level used. -/
  value : R
  /-- The error estimate: the absolute difference of the last two Richardson levels, `|value -
  value'|` with `value'` the value of the previous level. With `levels = 0` there is no
  previous level: the quotient with the step `step / factor` is also evaluated and the error is
  the absolute difference of the two quotients (two more evaluations). It is only an estimate,
  not a bound. -/
  error : R
  /-- The number of evaluations of the function. -/
  evals : ℕ
  /-- The number of Richardson levels used (`≤ levels` of the `Config`). -/
  levels : ℕ
  /-- Why the computation stopped. -/
  status : Status

/-- Whether the computation converged (`status = .converged`). -/
def Result.succeeded {R : Type} (r : Result R) : Bool :=
  r.status == .converged

end Derivatives

/-- A reconstruction of the two interface values from cell averages (or from point values of
a flux) by a `r`-cell substencil family. The suffix is the formal order on smooth data;
`ε` and `p` are the parameters of the nonlinear weights `ωₖ ∝ dₖ / (ε + βₖ) ^ p` (WENO-JS) and
of `ωₖ ∝ dₖ (1 + (τ / (ε + βₖ)) ^ p)` (WENO-Z), with the smoothness indicators `βₖ` and the
linear weights `dₖ`. The parameters have defaults, so `.weno5` is the standard Jiang–Shu scheme
and `.wenoZ5` the standard WENO-Z scheme; `.weno5 1e-12 1` etc. override them. -/
inductive Reconstruction (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- ENO of order 2: of the two stencils of two cells containing the cell, the one with the
  smaller undivided difference. -/
  | eno2
  /-- ENO of order 3: the stencil of three cells grown from the cell by always adding the
  neighbour with the smaller undivided difference (Harten et al. 1987). -/
  | eno3
  /-- WENO of order 3 on the two substencils of two cells (linear weights `(1/3, 2/3)`),
  Jiang–Shu weights with `ε` and exponent `p`. Defaults: the Jiang–Shu values `ε = 1e-6`,
  `p = 2`. -/
  | weno3 (ε : R := 1e-6) (p : ℕ := 2)
  /-- WENO of order 5 on the three substencils of three cells (linear weights
  `(1/10, 3/5, 3/10)`), Jiang–Shu weights with `ε` and exponent `p`. Defaults: the Jiang–Shu
  values `ε = 1e-6`, `p = 2` (Jiang and Shu 1996, Eq. 2.59; unchecked, from memory). -/
  | weno5 (ε : R := 1e-6) (p : ℕ := 2)
  /-- WENO-Z of order 5: same substencils and linear weights, with the weights of Borges et
  al. (2008) using `τ₅ = |β₀ - β₂|`. Defaults: `ε = 1e-40`, `p = 1` (Borges et al. 2008,
  unchecked, from memory; their `p = 2` is also used). -/
  | wenoZ5 (ε : R := 1e-40) (p : ℕ := 1)

section Reconstruction

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The formal order of accuracy on smooth data: `2`, `3`, `3`, `5`, `5`. -/
def Reconstruction.order : Reconstruction R → ℕ
  | .eno2 => 2
  | .eno3 => 3
  | .weno3 _ _ => 3
  | .weno5 _ _ => 5
  | .wenoZ5 _ _ => 5

/-- The number of ghost cells provided on each side of the `n` cells so that both one-sided
values `u⁻ᵢ₊₁/₂`, `u⁺ᵢ₊₁/₂` are defined at the `n` interfaces `i + 1/2`, `i = 0, …, n - 1`
returned by `reconstruct`: the width `r` of the substencils (`2`, `3`, `2`, `3`, `3`). The
right side needs `r` cells (`u⁺` of the last interface) and the left side `r - 1`; the
right-hand side of a non-periodic scheme also needs the interface `-1/2`, hence `r` on both
sides. -/
def Reconstruction.ghostCells : Reconstruction R → ℕ
  | .eno2 => 2
  | .eno3 => 3
  | .weno3 _ _ => 2
  | .weno5 _ _ => 3
  | .wenoZ5 _ _ => 3

end Reconstruction

/-- A slope limiter `φ` of a MUSCL scheme: the limited slope in a cell is `φ(r) · (u_{i+1} -
u_i)` with the ratio `r` of consecutive differences (Sweby 1984). -/
inductive Limiter where
  /-- `φ(r) = max 0 (min r 1)`. -/
  | minmod
  /-- `φ(r) = (r + |r|) / (1 + |r|)`. -/
  | vanLeer
  /-- `φ(r) = max 0 (max (min (2 r) 1) (min r 2))`. -/
  | superbee
  /-- Monotonized central: `φ(r) = max 0 (min (2 r) ((1 + r) / 2) 2)`. -/
  | mc
  /-- No slope: the reconstruction is piecewise constant (`φ ≡ 0`), so `Scheme.muscl .none flux`
  is the first-order scheme with the numerical flux `flux` (monotone, hence TVD by Harten's
  lemma). It is not the unlimited slope `φ ≡ 1` (Lax–Wendroff / Fromm type), which is not
  TVD. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- The conservation law `uₜ + f(u)ₓ = 0` as one value: the physical flux `f` and its derivative
`f'`, the wave speed. Every entry point for conservation laws (`rhs`, `cflStep`,
`Flux.eval`) takes it, so the flux function is given once and the numerical flux, the
splitting speed and the stable step all read the same `f` and `f'`. For linear advection with
speed `c`, `⟨fun u => c * u, fun _ => c⟩`; for Burgers, `⟨fun u => u * u / 2, fun u => u⟩`. -/
structure ConservationLaw (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- The physical flux `f(u)`. -/
  flux : R → R
  /-- The wave speed `f'(u)`; it must be the derivative of `flux` (the numerical fluxes and the
  step bound use only its absolute value). -/
  speed : R → R

/-- The numerical flux `F(a, b)` of a `ConservationLaw` through an interface from the left state
`a` and the right state `b`, a choice that carries no functions; all are consistent,
`F(u, u) = f(u)`. -/
inductive Flux (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Lax–Friedrichs with the given speed `α`: `F(a, b) = (f a + f b) / 2 - α (b - a) / 2`.
  Monotone when `α ≥ sup |f'|` over the range of the data. -/
  | laxFriedrichs (α : R)
  /-- Lax–Friedrichs with the global speed `α = maxᵢ |f' uᵢ|` of the current data (the
  `ConservationLaw.globalSpeed`), monotone on the range of the data. -/
  | globalLaxFriedrichs
  /-- Rusanov (local Lax–Friedrichs): as Lax–Friedrichs with `α = max |f' a| |f' b|`, the local
  speed; monotone for convex `f` and states on one side of the sonic point, and for every `f`
  when the speed bounds `|f'|` between `a` and `b`. -/
  | rusanov

/-- A scheme for the semidiscrete conservation law `uₜ = -(F_{i+1/2} - F_{i-1/2}) / h`.
Both read the `ConservationLaw` and the grid data `u` from the entry point. -/
inductive Scheme (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Finite-difference WENO of Shu and Osher (1988, 1998) with the global Lax–Friedrichs
  splitting: the flux is split into `f^± = (f u ± α u) / 2` with `α = maxᵢ |f' uᵢ|` of the
  current data (global splitting, so that `f^±` are monotone and the reconstruction of each is
  smooth), `f^+` is reconstructed from the left and `f^-` from the right to the interface
  with `rec` (pointwise values are used as the data of the reconstruction), and
  `F_{i+1/2} = f^+_{i+1/2} + f^-_{i+1/2}`. `.weno` alone is WENO5 (Jiang–Shu). -/
  | weno (rec : Reconstruction R := .weno5)
  /-- MUSCL: limited slopes (`lim`) give the left and right interface states from the cell
  data, and `flux` is applied to them. `.muscl` alone is minmod with the Rusanov flux. -/
  | muscl (lim : Limiter := .minmod) (flux : Flux R := .rusanov)

/-- The boundary closure of a `Compact` scheme in the first row: at the left end the equation
`v₀ + α₀ v₁ = rhs.apply u₀ / h ^ m`, the one-sided stencil `rhs` (offsets `0, 1, 2, 3`, unused
nodes have weight `0`) on the first nodes; at the right end the mirror image (the offsets
reflected, with the sign `(-1) ^ m` of the reflection, `m = rhs.derivative`). Lele's one-sided
third-order closure for the first derivative is `α₀ = 2` with the weights `(-5/2, 2, 1/2, 0)`
(Eq. 4.1.1, unchecked, from memory), and for the second derivative `α₀ = 11` with
`(13, -27, 15, -1)` (unchecked, from memory). `rhs.order` is the order of the row. -/
structure Compact.Closure (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- The coupling `α₀` of the second unknown `v₁` in the first row. -/
  α₀ : R
  /-- The one-sided right-hand side of the first row, on the nodes `0, …, 3`. -/
  rhs : Stencil R 4

/-- A compact (implicit) difference scheme of Lele (1992) for the `m`-th derivative `v` of grid
data `u` on a grid of spacing `h`: the derivative values couple through a symmetric tridiagonal
left side, `α v_{i-1} + v_i + α v_{i+1} = rhs.apply u_i / h ^ m`, where `rhs` is an ordinary
`Stencil` (unit-spacing weights, `m = rhs.derivative`) on the data. So the weights of the right
side are a stencil in the sense of `Stencil`, applied by `Stencil.applyAt` / `Stencil.apply`. For
the first derivative (Lele Eq. 2.1.1, unchecked, from memory) the right side is
`a (u_{i+1} - u_{i-1}) / 2 + b (u_{i+2} - u_{i-2}) / 4`: `α = 1/4, a = 3/2, b = 0` is the
fourth-order scheme `Compact.first4`, `α = 1/3, a = 14/9, b = 1/9` the sixth-order
`Compact.first6`; for the second derivative `a (u_{i+1} - 2 u_i + u_{i-1}) + b (u_{i+2} - 2 u_i +
u_{i-2}) / 4` (Eq. 2.2.1), `α = 1/10, a = 6/5, b = 0` is the fourth-order `Compact.second4`.
`rhs.order` is the order of the scheme: the equation holds up to `O(h ^ order)` on smooth
functions. The system is tridiagonal, so it is solved by `LinearAlgebra.solveTridiagonal` or,
with periodic boundaries, `solveCyclicTridiagonal`; the cost is `O(n)`. -/
structure Compact (R : Type) (k : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- The coupling `α` of the neighbours `v_{i±1}` on the left side. -/
  α : R
  /-- The right-hand side stencil on the data `u` (symmetric offsets for the schemes of Lele). -/
  rhs : Stencil R k
  /-- The closure at non-periodic ends (see `Compact.applyClosed`); `none` is a periodic-only
  scheme. -/
  closure : Option (Compact.Closure R) := none

end SciLeanReborn.FinDiff
