/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Types

/-!
# Clenshaw–Curtis rule

Implementation of `Rule.clenshawCurtis`; see its docstring for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Quad

open NumLean SciLean.Quad

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Rule

/-- The sum `Σ_{k=1}^{⌊N/2⌋} bₖ cos(2 k j π / N) / (4k² - 1)` of the Clenshaw–Curtis weight `j`,
with `bₖ = 1` if `2k = N` and `2` otherwise (`pi` is π, `N ≥ 1`). -/
def clenshawCurtisSum (N j : ℕ) (pi : R) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hk : k in 1...(N / 2 + 1) do
    let kR : R := (k : R)
    let b : R := if 2 * k = N then 1 else 2
    acc := acc + b * ROps.cos (2 * kR * (j : R) * pi / (N : R)) / (4 * kR ^ 2 - 1)
  return acc

/-- `n`-point Clenshaw–Curtis rule. Implements `Quad.Rule.clenshawCurtis`; its docstring is the
contract.

With `N = n - 1` the nodes are the Chebyshev extreme points in increasing order,
`xⱼ = -cos(j π / N)`, `j = 0, …, N`, and the weights are given by the direct `O(n²)` discrete
cosine sum
`wⱼ = (cⱼ / N) (1 - Σ_{k=1}^{⌊N/2⌋} bₖ cos(2 k j π / N) / (4k² - 1))`
with `c₀ = c_N = 1`, `cⱼ = 2` otherwise, `bₖ = 1` if `2k = N` and `bₖ = 2` otherwise. The rule is
exact for polynomials of degree `≤ n - 1` (degree `≤ n` for odd `n`). `n = 1` gives the node `0`
with weight `2` (the midpoint rule) and `n = 0` the empty rule. π is a hoisted literal. -/
def clenshawCurtis (n : ℕ) : Quad.Rule R n :=
  letI : Inhabited R := ⟨0⟩
  let pi : R := 3.141592653589793
  let N : ℕ := n - 1
  let nodes : R^[n] := Tensor.ofFn fun j : Fin n =>
    if N = 0 then (0 : R) else -ROps.cos ((j.1 : R) * pi / (N : R))
  let weights : R^[n] := Tensor.ofFn fun j : Fin n =>
    if N = 0 then (2 : R)
    else
      let c : R := if j.1 = 0 || j.1 = N then 1 else 2
      c / (N : R) * (1 - clenshawCurtisSum N j.1 pi)
  { nodes, weights }
end Rule

end SciLean.Impl.Quad
