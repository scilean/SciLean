/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Types
public import SciLean.RootFinding.Internal.Impl.Open
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Gauss rules

Implementations of `Rule.gaussLegendre` and `Rule.gaussKronrod`; see their docstrings for the
contract.
-/

@[expose] public section

namespace SciLean.Impl.Quad

open NumLean SciLean SciLean.Quad SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The Legendre recurrence after `k` steps, with `fuel` steps left (structural recursion on `fuel`,
so that `Spec` can unfold it). It carries `(pm, dm) = (Pₖ₋₁(x), P'ₖ₋₁(x))` and
`(p, d) = (Pₖ(x), P'ₖ(x))` and takes the step
`Pₖ₊₁ = ((2k + 1) x Pₖ - k Pₖ₋₁) / (k + 1)`,
`P'ₖ₊₁ = ((2k + 1) (Pₖ + x P'ₖ) - k P'ₖ₋₁) / (k + 1)`. Scalar state only, no allocation. -/
def legendreLoop (x : R) : (fuel k : ℕ) → R → R → R → R → R × R
  | 0, _, _, _, p, d => (p, d)
  | fuel + 1, k, pm, dm, p, d =>
    let kR : R := (k : R)
    let p' := ((2 * kR + 1) * x * p - kR * pm) / (kR + 1)
    let d' := ((2 * kR + 1) * (p + x * d) - kR * dm) / (kR + 1)
    legendreLoop x fuel (k + 1) p d p' d'

/-- `(Pₙ(x), P'ₙ(x))` for the Legendre polynomial `Pₙ`, by the three-term recurrence
`(k + 1) Pₖ₊₁ = (2k + 1) x Pₖ - k Pₖ₋₁` and its derivative
`(k + 1) P'ₖ₊₁ = (2k + 1) (Pₖ + x P'ₖ) - k P'ₖ₋₁`, from `P₀ = 1, P₁ = x` and `P'₀ = 0, P'₁ = 1`.
It does not divide by `x² - 1`, so it is valid at `x = ±1`. Cost `O(n)`, no allocation. -/
def legendreEval (n : ℕ) (x : R) : R × R :=
  match n with
  | 0 => (1, 0)
  | n + 1 => legendreLoop x n 1 1 0 x 1

namespace Rule

/-- The a posteriori check of `gaussLegendre` for the node `j` of `nodes`: `-1 < xⱼ - δ`,
`xⱼ + δ < 1`, `Pₙ(xⱼ - δ) Pₙ(xⱼ + δ) < 0` and `0 < (1 - xⱼ²) P'ₙ(xⱼ)²`, and for `j + 1 < n` also
`xⱼ + δ < xⱼ₊₁ - δ`. All comparisons are strict. -/
def gaussLegendreCheckNode (n : ℕ) (δ : R) (nodes : R^[n]) (j : ℕ) (hj : j < n) : Bool :=
  let x : R := nodes.get ⟨j, hj⟩
  let d : R := (legendreEval n x).2
  decide (-1 < x - δ) && decide (x + δ < 1) &&
    decide ((legendreEval n (x - δ)).1 * (legendreEval n (x + δ)).1 < 0) &&
    decide (0 < (1 - x ^ 2) * d ^ 2) &&
    (if h : j + 1 < n then decide (x + δ < nodes.get ⟨j + 1, h⟩ - δ) else true)

/-- The a posteriori check of `gaussLegendre`: `0 < δ` and `gaussLegendreCheckNode` for every
node `j < n`. -/
def gaussLegendreCheck (n : ℕ) (δ : R) (nodes : R^[n]) : Bool :=
  decide (0 < δ) && Nat.all n (gaussLegendreCheckNode n δ nodes)

/-- `n`-point Gauss–Legendre rule with an a posteriori check of tolerance `δ`. Implements
`Quad.Rule.gaussLegendre`; its docstring is the contract.

Node `j` (increasing order) is the result `x` of `Roots.newton (legendreEval n) x0 cfg` from the
asymptotic guess `x0 = cos((i - 1/4) π / (n + 1/2))` with `i = n - j`, with `cfg.xtol = 1e-15`,
`cfg.rtol = 1e-14`, `cfg.ftol = 0` and `cfg.maxIter = 100`. The absolute `xtol` makes the step test
pass also for a node at `0` (the middle node of odd `n`), where the relative threshold is `0`. The
status of the Newton solves is not used: the check below decides. Weight `j` is
`2 / ((1 - x²) P'ₙ(x)²)` at the computed node `x`. Nothing is clamped, rescaled or tabulated.
The status is `.success` iff `gaussLegendreCheck` holds (`0 < δ` and, for every `j`, the bracket
conditions of `gaussLegendreCheckNode`), and `.uncertified` otherwise. Cost: `n` Newton solves of
`O(n)` per evaluation of `Pₙ`, so `O(n²)` for the nodes and the check. -/
def gaussLegendre (n : ℕ) (δ : R) : Quad.CertifiedRule R n :=
  letI : Inhabited R := ⟨0⟩
  let pi : R := 3.141592653589793
  let scale : R := pi / ((n : R) + 1 / 2)
  let cfg : SciLean.Roots.Config R := { xtol := 1e-15, rtol := 1e-14 }
  let nodes : R^[n] := Tensor.ofFn fun j : Fin n =>
    let x0 : R := ROps.cos ((((n - j.1 : ℕ) : R) - 1 / 4) * scale)
    (Roots.newton (legendreEval n) x0 cfg).x
  let weights : R^[n] := Tensor.ofFn fun j : Fin n =>
    let x : R := nodes.get j
    let d : R := (legendreEval n x).2
    2 / ((1 - x ^ 2) * d ^ 2)
  { rule := { nodes, weights }
    status := if gaussLegendreCheck n δ nodes then .success else .uncertified }

/-- The classical G7K15 pair (QUADPACK `qk15`), tabulated. The Kronrod nodes `±xgk₀, …, ±xgk₆, 0`
and weights are in increasing order of node (15 entries); the Gauss nodes are the odd-indexed
Kronrod nodes (so the two coincide exactly), with the 7 Gauss weights. The constants have at most
17 significant digits, so that they are the nearest `Float` to the exact values. -/
def gaussKronrod7 : Quad.Rule R 7 × Quad.Rule R 15 :=
  letI : Inhabited R := ⟨0⟩
  let xk : R^[15] := ⊞[-0.9914553711208126, -0.9491079123427585, -0.8648644233597691,
    -0.7415311855993945, -0.5860872354676911, -0.4058451513773972, -0.20778495500789848, 0,
    0.20778495500789848, 0.4058451513773972, 0.5860872354676911, 0.7415311855993945,
    0.8648644233597691, 0.9491079123427585, 0.9914553711208126]
  let wk : R^[15] := ⊞[0.022935322010529224, 0.06309209262997856, 0.10479001032225019,
    0.14065325971552592, 0.1690047266392679, 0.19035057806478542, 0.20443294007529889,
    0.20948214108472782, 0.20443294007529889, 0.19035057806478542, 0.1690047266392679,
    0.14065325971552592, 0.10479001032225019, 0.06309209262997856, 0.022935322010529224]
  let wg : R^[7] := ⊞[0.1294849661688697, 0.27970539148927664, 0.3818300505051189,
    0.4179591836734694, 0.3818300505051189, 0.27970539148927664, 0.1294849661688697]
  let xg : R^[7] := Tensor.ofFn fun j : Fin 7 => xk.get ⟨2 * j.1 + 1, by omega⟩
  ({ nodes := xg, weights := wg }, { nodes := xk, weights := wk })

/-- Gauss–Kronrod pair. Implements `Quad.Rule.gaussKronrod`; its docstring is the contract.

For `n = 7` (the default `Config.order`) it is the classical G7K15 pair `gaussKronrod7`, tabulated.
For every other `n` it is `((gaussLegendre n δ₀).rule, (gaussLegendre (2n + 1) δ₀).rule)` with the
fixed internal tolerance `δ₀ = 1e-12`; the status of the check is not used, and the second rule is
not a Kronrod extension of the first (it does not reuse the Gauss nodes). Laurie's algorithm would
give the Kronrod extension for every `n`; it needs a symmetric tridiagonal eigensolver, which is
not in NumLean (roadmap). -/
def gaussKronrod (n : ℕ) : Quad.Rule R n × Quad.Rule R (2 * n + 1) :=
  if h : n = 7 then by subst h; exact gaussKronrod7
  else ((gaussLegendre n 1e-12).rule, (gaussLegendre (2 * n + 1) 1e-12).rule)

end Rule

end SciLean.Impl.Quad
