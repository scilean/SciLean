module

public import SciLean.Basic

/-!
# Finite differences: shared types

The data types of `SciLean.FiniteDifferences`:

* `Stencil` and `Boundary`: a difference formula, and what it reads beyond the ends of a grid.
* `Derivatives.Config`, `Derivatives.Status`, `Derivatives.Result`: the options and the result of
  `SciLean.FinDiff.Derivatives.derivative`.
* `Reconstruction`: the ENO and WENO methods of `SciLean.FinDiff.reconstruct`.
* `ConservationLaw`, `Limiter`, `Flux`, `Scheme`: the equation and the method of
  `SciLean.FinDiff.rhs`.
* `Compact`, `Compact.Closure`: the implicit schemes of `SciLean.FinDiff.Compact.applyPeriodic` and
  `SciLean.FinDiff.Compact.applyClosed`.

## Grid conventions

* **Nodes.** Nodal data is `u : R^[n]` with $u_i = u(x_0 + i h)$ for $i = 0, …, n - 1$.
* **Cells.** Cell averages are `ū : R^[n]`, where $ū_i$ is the average of $u$ over the cell
  $[x_0 + i h, x_0 + (i + 1) h]$.
* **Interfaces.** The interface $i + 1/2$ is the point $x_0 + (i + 1) h$ between the cells $i$ and
  $i + 1$, and is stored at index $i$. Its value $u^-$ is reconstructed from the left, its value
  $u^+$ from the right.
* **Spacing.** The spacing `h` is an argument of each function. There is no grid type, because a
  difference never needs the position $x_0$.
* **Weights.** Stencil weights are for unit spacing. The functions divide by $h^m$, where $m$ is
  the order of the derivative.
* **Argument order.** The method, then the boundary treatment `bc`, the spacing `h` and the data
  `u`: `Stencil.apply s bc h u`, `laplacian1D bc h u`, `SciLean.FinDiff.rhs law scheme bc h u`. The
  exceptions are
  `reconstruct method bc ū`, which needs no spacing, `Compact.applyPeriodic c h u`, which is
  periodic by definition, `Compact.applyClosed c h u`, which uses the closure of the scheme,
  `poisson1D h f`, which takes its Dirichlet values as named arguments, and
  `cflStep law u h cfl`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

/-- A finite difference formula with `k` points, as data. It approximates the $m$-th derivative of
$u$ at the node $i$ of a grid with spacing $h$ by $(∑_j w_j u_{i + o_j}) / h^m$, with the offsets
$o_j$, the weights $w_j$ and $m$ taken from the fields below.

Usually you take a named stencil such as `SciLean.FinDiff.Stencil.central2`, or build one with
`SciLean.FinDiff.Stencil.uniform`. If you fill in the structure by hand, the offsets must be
pairwise distinct and `order` must be correct: nothing checks them, and
`SciLean.FinDiff.Derivatives.derivative` relies on `order` for its extrapolation. -/
structure Stencil (R : Type) (k : ℕ) {Rs : Type} [RealModelOps R Rs] where
  /-- The positions of the points relative to the node, in grid units. They may be negative,
  one-sided or asymmetric. -/
  offsets : Vector ℤ k
  /-- The weights for unit spacing, in the order of `offsets`. -/
  weights : R^[k]
  /-- The order $m$ of the derivative: `1` for the first derivative, `2` for the second. -/
  derivative : ℕ
  /-- The order of accuracy $p$: the error is $O(h^p)$ on smooth functions. For a centred stencil
  of `k` points it is `k - m`, rounded up to an even number. -/
  order : ℕ

section Stencil

variable {R Rs : Type} [RealModelOps R Rs]

/-- Whether the offsets are symmetric about the node: `-o` is an offset whenever `o` is. Only the
offsets are checked, not the weights. The error of a symmetric stencil has only every other power
of $h$, so each Richardson level of `SciLean.FinDiff.Derivatives.derivative` removes two powers
instead of one. -/
def Stencil.isSymmetric {k : ℕ} (s : Stencil R k) : Bool :=
  s.offsets.toArray.all fun o => s.offsets.toArray.contains (-o)

end Stencil

/-- What a stencil reads beyond the ends of a grid `R^[n]`. An interior node, whose stencil stays
on the grid, gives the same result for every choice.

The meaning depends slightly on the function. `SciLean.FinDiff.reconstruct` has no spacing, so it
reads the ghost values with `h = 1`. `oneSided` differs the most, as described on the case. -/
inductive Boundary (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Node `i` is node `i mod n`, and the stencil wraps around. The grid has `n` distinct nodes, so
  the end point of a period must not be repeated: the spacing of a unit period is `1 / n`. -/
  | periodic
  /-- `left` and `right` are the values at the ghost nodes `-1` and `n`, just outside the grid, and
  not at the nodes `0` and `n - 1`. So for $u = 0$ at both ends of $(0, 1)$, the grid holds the `n`
  interior nodes and `h = 1 / (n + 1)`. A stencil reaching further reads linear extrapolations:
  `u₋ⱼ = left + (j - 1) (left - u₀)` and `uₙ₋₁₊ⱼ = right + (j - 1) (right - uₙ₋₁)`, for `j ≥ 2`. -/
  | dirichlet (left right : R)
  /-- `left` and `right` are the derivatives at the end nodes `0` and `n - 1`. The ghost values come
  from the central difference about the end node: `u₋ⱼ = u_j - 2 j h left` and
  `uₙ₋₁₊ⱼ = u_{n-1-j} + 2 j h right`, for `j ≥ 1`. If the mirrored index is off the grid, it is
  moved to the nearest node. -/
  | neumann (left right : R)
  /-- No ghost values. In `SciLean.FinDiff.Stencil.apply` and the grid operators, a node whose
  stencil leaves the grid uses the Fornberg stencil on the nearest `max k (order + derivative)`
  nodes instead, which keeps the order: node `0` of `SciLean.FinDiff.Stencil.central2` is
  $(-3 u_0 + 4 u_1 - u_2) / (2 h)$.
  On a shorter grid it uses all `n` nodes, and the result is the derivative of their interpolating
  polynomial, `0` if `n ≤ derivative`.

  In `SciLean.FinDiff.reconstruct` and `SciLean.FinDiff.rhs` it instead repeats the nearest node
  (constant extrapolation), which suits outflow boundaries but lowers the order there. -/
  | oneSided

namespace Derivatives

/-- Options of `SciLean.FinDiff.Derivatives.derivative`, which extrapolates the difference quotients
with the steps `step`, `step / factor`, …, `step / factor ^ levels`. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The first and largest step. `none` is automatic: `machinePrec ^ (1 / (p + m)) · max 1 |x|` at
  the point `x`, with `p` and `m` the `order` and `derivative` of the stencil. This balances the
  truncation error with the rounding error of one quotient: at `Float` and $|x| ≤ 1$ it is about
  `6e-6` for `SciLean.FinDiff.Stencil.central2` and `1.5e-8` for `SciLean.FinDiff.Stencil.forward1`.
  -/
  step : Option R := none
  /-- The most Richardson levels after the first quotient. `0` turns extrapolation off: the value
  is the first quotient, and a second quotient is computed only for the error estimate. -/
  levels : ℕ := 4
  /-- The ratio of successive steps. It must be greater than `1`: nothing checks this, and `1` gives
  `NaN` when `levels` is at least `1`. -/
  factor : R := 2
  /-- Stop with `Status.converged` when `Result.error ≤ atol + rtol · |value|`. -/
  rtol : R := 1e-8
  /-- The absolute tolerance of the same test. It decides alone when the derivative is near zero,
  and the default `1e-12` can be below the rounding noise of the automatic step (see
  `Status.maxLevels`). -/
  atol : R := 1e-12

/-- Why `SciLean.FinDiff.Derivatives.derivative` stopped. -/
inductive Status where
  /-- The error estimate passed the test of `Config.rtol` and `Config.atol`. This does not prove the
  value is right: at a kink the estimate can pass, as `|x|` at `0` gives the value `0`, and an
  infinite first quotient passes with an infinite value and error. -/
  | converged
  /-- All levels were used and the error estimate is still above the tolerance. `Result.value` is
  the last level, which is not necessarily the best, since a growing estimate does not stop the
  run. This is common for a first-order stencil or a derivative near zero: the value may still be
  good, so compare `Result.error` with what you need. A first quotient of `NaN` also ends here, with
  a `NaN` value and error, if the later quotients are finite. -/
  | maxLevels
  /-- The run stopped early, because the next step is at most `machinePrec · max 1 |x|` or a
  quotient after the first is not finite. `Result.value` is the last level reached. If that is the
  first quotient, the value may be useless: `0` with error `0` for a step too small to move the
  point, `NaN` if the function is not finite there. -/
  | stepTooSmall
  deriving Repr, DecidableEq, Inhabited

/-- What `SciLean.FinDiff.Derivatives.derivative` returns. Check `status` before using `value`. -/
structure Result (R : Type) where
  /-- The estimate of the derivative: the last Richardson level reached. -/
  value : R
  /-- The error estimate: the distance from the value of the previous level. With `Config.levels`
  `0` it is the distance between the first two quotients. If the run stopped before a usable second
  quotient it is `|value|`. It is only an estimate, not a bound, and can be `0` while rounding error
  remains. -/
  error : R
  /-- The number of calls to the function. -/
  evals : ℕ
  /-- The number of Richardson levels used, at most `Config.levels`. -/
  levels : ℕ
  /-- Why the computation stopped. -/
  status : Status

/-- Whether `status` is `Status.converged`. -/
def Result.succeeded {R : Type} (r : Result R) : Bool :=
  r.status == .converged

end Derivatives

/-- A method of `SciLean.FinDiff.reconstruct` for the interface values from cell averages. The
number in the name is the formal order on smooth data.

The WENO methods combine several substencils with nonlinear weights, using the smoothness
indicators $β_k$ and the linear weights $d_k$: $ω_k ∝ d_k / (ε + β_k)^p$ for Jiang–Shu, and
$ω_k ∝ d_k (1 + (τ / (ε + β_k))^p)$ for WENO-Z. The arguments have defaults, so `.weno5` is the
standard Jiang–Shu scheme, and `.weno5 1e-12 1` overrides them. -/
inductive Reconstruction (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- ENO of order 2: of the two 2-cell stencils containing the cell, the one with the smaller
  difference. -/
  | eno2
  /-- ENO of order 3: the 3-cell stencil grown from the cell, always adding the neighbour with the
  smaller undivided difference (Harten et al. 1987). -/
  | eno3
  /-- WENO of order 3, on two 2-cell substencils with the linear weights $(1/3, 2/3)$.

  * `ε`: keeps the weights finite on flat data; default `1e-6`.
  * `p`: the exponent; default `2`. -/
  | weno3 (ε : R := 1e-6) (p : ℕ := 2)
  /-- WENO of order 5, on three 3-cell substencils with the linear weights $(1/10, 3/5, 3/10)$. The
  defaults are the values of Jiang and Shu (1996); that reference is not yet checked against the
  paper.

  * `ε`: keeps the weights finite on flat data; default `1e-6`.
  * `p`: the exponent; default `2`. -/
  | weno5 (ε : R := 1e-6) (p : ℕ := 2)
  /-- WENO-Z of order 5 (Borges et al. 2008): the substencils and linear weights of `weno5`, with
  $τ = |β_0 - β_2|$. Its weights stay closer to the linear ones on smooth data. The defaults are not
  yet checked against the paper.

  * `ε`: keeps the weights finite on flat data; default `1e-40`.
  * `p`: the exponent; default `1`, though `2` is also used. -/
  | wenoZ5 (ε : R := 1e-40) (p : ℕ := 1)

section Reconstruction

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The formal order on smooth data: `2` for `eno2`, `3` for `eno3` and `weno3`, `5` for `weno5` and
`wenoZ5`. -/
def Reconstruction.order : Reconstruction R → ℕ
  | .eno2 => 2
  | .eno3 => 3
  | .weno3 _ _ => 3
  | .weno5 _ _ => 5
  | .wenoZ5 _ _ => 5

/-- The width of the substencils, and the number of ghost cells the method may read on each side of
the grid: `2` for `eno2` and `weno3`, `3` for the others. You do not supply them: they come from the
`Boundary`. Each method reproduces polynomials of degree below this number. -/
def Reconstruction.ghostCells : Reconstruction R → ℕ
  | .eno2 => 2
  | .eno3 => 3
  | .weno3 _ _ => 2
  | .weno5 _ _ => 3
  | .wenoZ5 _ _ => 3

end Reconstruction

/-- A slope limiter of `Scheme.muscl`: the limited slope in a cell is $φ(r) (u_{i+1} - u_i)$, where
$r$ is the ratio of consecutive differences (Sweby 1984). Evaluate one with
`SciLean.FinDiff.Limiter.phi`. -/
inductive Limiter where
  /-- $φ(r) = \max(0, \min(r, 1))$. The most diffusive of the four limiters. -/
  | minmod
  /-- $φ(r) = (r + |r|) / (1 + |r|)$. -/
  | vanLeer
  /-- $φ(r) = \max(0, \min(2 r, 1), \min(r, 2))$. The least diffusive of the four limiters. -/
  | superbee
  /-- Monotonized central: $φ(r) = \max(0, \min(2 r, (1 + r) / 2, 2))$. -/
  | mc
  /-- No slope: $φ = 0$, so the reconstruction is piecewise constant and the scheme is first order.
  It does not mean "no limiting", which would be $φ = 1$. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- The conservation law $u_t + f(u)_x = 0$: the flux and its derivative. For linear advection with
speed `c`, `⟨fun u => c * u, fun _ => c⟩`. For Burgers, `⟨fun u => u * u / 2, fun u => u⟩`. -/
structure ConservationLaw (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The physical flux $f(u)$. -/
  flux : R → R
  /-- The wave speed $f'(u)$. It must be the derivative of `flux`, which nothing checks. Only its
  absolute value is used. -/
  speed : R → R

/-- The numerical flux $F(a, b)$ of a `ConservationLaw` through an interface, from the left state
$a$ and the right state $b$. All of them satisfy $F(u, u) = f(u)$. Evaluate one with
`SciLean.FinDiff.Flux.eval`. -/
inductive Flux (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Lax–Friedrichs with the speed you give: $F(a, b) = (f(a) + f(b)) / 2 - α (b - a) / 2$. It is
  monotone when $α ≥ \sup |f'|$ over the range of the data. -/
  | laxFriedrichs (α : R)
  /-- Lax–Friedrichs with the speed `SciLean.FinDiff.ConservationLaw.globalSpeed` of the current
  data. It is monotone when that speed bounds $|f'|$ over the range of the data, as it does for a
  convex flux. -/
  | globalLaxFriedrichs
  /-- Rusanov, or local Lax–Friedrichs: the speed is $\max(|f'(a)|, |f'(b)|)$. It is monotone when
  that bounds $|f'|$ between $a$ and $b$, as it does for a convex flux. Monotonicity of this flux is
  not proved in this library. -/
  | rusanov

/-- A method of `SciLean.FinDiff.rhs` for the conservation law on a grid: the right-hand side is
$-(F_{i+1/2} - F_{i-1/2}) / h$. -/
inductive Scheme (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Finite-difference WENO (Shu and Osher) with global Lax–Friedrichs splitting. The data is point
  values, not cell averages. The flux is split into $f^± = (f(u) ± α u) / 2$, with
  $α = \max_i |f'(u_i)|$ of the current data; `rec` reconstructs $f^+$ from the left and $f^-$ from
  the right, and their sum is the interface flux. `.weno` alone is WENO5 (Jiang–Shu). -/
  | weno (rec : Reconstruction R := .weno5)
  /-- MUSCL: slopes limited by `lim` give the left and right states at each interface, and `flux` is
  applied to them. The result is second order on smooth data away from extrema, and first order with
  `Limiter.none`.
  `.muscl` alone is minmod with the Rusanov flux. -/
  | muscl (lim : Limiter := .minmod) (flux : Flux R := .rusanov)

/-- The one-sided equation that closes a `Compact` scheme on a grid with two ends. The first row is
$v_0 + α_0 v_1 = (∑_j w_j u_{o_j}) / h^m$, with the weights, offsets and $m$ of `Closure.rhs`, and
the last row is its mirror image, with the sign $(-1)^m$. See
`SciLean.FinDiff.Compact.Closure.first3` and `SciLean.FinDiff.Compact.Closure.second3`. -/
structure Compact.Closure (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The coupling $α_0$ of the second unknown in the first row. -/
  α₀ : R
  /-- The right side of the first row. Its offsets must lie in `0, …, 3`, and unused nodes have the
  weight `0`. Its `order` is the order of the row. -/
  rhs : Stencil R 4

/-- A compact (implicit) scheme of Lele (1992) for the $m$-th derivative $v$ of grid data $u$. The
unknowns couple through a tridiagonal left side:
$α v_{i-1} + v_i + α v_{i+1} = (∑_j w_j u_{i + o_j}) / h^m$, with the right side taken from the
stencil `Compact.rhs`. It reaches higher order than an explicit stencil of the same width, at the
cost `O(n)` of one tridiagonal solve per derivative.

Take a named scheme: `SciLean.FinDiff.Compact.first4`, `SciLean.FinDiff.Compact.first6` or
`SciLean.FinDiff.Compact.second4`. Apply it with `SciLean.FinDiff.Compact.applyPeriodic` or
`SciLean.FinDiff.Compact.applyClosed`. The coefficients of the named schemes are not yet checked
against the paper, though `SciLean.FiniteDifferences.CompactSpec` proves their order. -/
structure Compact (R : Type) (k : ℕ) {Rs : Type} [RealModelOps R Rs] where
  /-- The coupling $α$ of the neighbours on the left side. The periodic solve cannot fail for
  $|α| < 1/2$. -/
  α : R
  /-- The right side, a stencil on the data. Its `order` is the order of the scheme, and its
  `derivative` is $m$. -/
  rhs : Stencil R k
  /-- The equation for the ends of a non-periodic grid. With `none` the scheme works only with
  `SciLean.FinDiff.Compact.applyPeriodic`. -/
  closure : Option (Compact.Closure R) := none

end SciLean.FinDiff
