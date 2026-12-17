/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Types

/-!
# Quadrature rules: application and composite

Implementations of `Rule.apply`, `Rule.composite`, `Rule.trapezoid` and `Rule.simpson`; see their
docstrings for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Quad

open NumLean SciLean.Quad

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Rule

variable {n : ℕ}

section Apply

variable {Y : Type} [AddGroupOps Y] [SMul R Y]

/-- Apply the rule on `[a, b]`. Implements `Quad.Rule.apply`; its docstring is the contract. -/
def apply (r : Quad.Rule R n) (f : R → Y) (a b : R) : Y :=
  let mid : R := (a + b) / 2
  let half : R := (b - a) / 2
  let acc : Y := Id.run do
    let mut acc : Y := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      acc := acc + r.weights.get ⟨i, hi'⟩ • f (mid + half * r.nodes.get ⟨i, hi'⟩)
    return acc
  half • acc

/-- Composite rule: `[a, b]` split into `m` equal subintervals. Implements `Quad.Rule.composite`;
its docstring is the contract. -/
def composite (r : Quad.Rule R n) (m : ℕ) (f : R → Y) (a b : R) : Y := Id.run do
  let h : R := (b - a) / (m : R)
  let mut acc : Y := 0
  for_all_fast hk : k in 0...m do
    acc := acc + apply r f (a + (k : R) * h) (a + ((k : R) + 1) * h)
  return acc

end Apply

/-- The trapezoid rule. Implements `Quad.Rule.trapezoid`; its docstring is the contract. -/
def trapezoid : Quad.Rule R 2 :=
  letI : Inhabited R := ⟨0⟩
  { nodes := ⊞[-1, 1], weights := ⊞[1, 1] }

/-- Simpson's rule. Implements `Quad.Rule.simpson`; its docstring is the contract. -/
def simpson : Quad.Rule R 3 :=
  letI : Inhabited R := ⟨0⟩
  { nodes := ⊞[-1, 0, 1], weights := ⊞[1 / 3, 4 / 3, 1 / 3] }

end Rule

end SciLean.Impl.Quad
