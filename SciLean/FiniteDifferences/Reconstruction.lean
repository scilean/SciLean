/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Internal.Impl.Reconstruction

/-!
# Finite differences: ENO and WENO reconstruction

Computes the values at the cell interfaces from cell averages, keeping the oscillations at a
discontinuity small, though no bound on them is proved (Shu, ICASE 97-65, 1998). Use
`reconstruct`, with a method from `SciLean.FinDiff.Reconstruction`: `.weno5` is the usual choice.
`reconstructInPlace` reuses buffers.

```lean
-- A jump, with the values next to it as ghost cells.
let r := FinDiff.reconstruct .weno5 (.dirichlet 0 1)
  (⊞[0.0, 0, 0, 0, 1, 1, 1, 1] : Float^[8])
-- r.1[3] is close to 0, the jump seen from the left.
-- r.2[3] is close to 1, the jump seen from the right.
```

For the conservation laws built on this, see `SciLean.FinDiff.rhs`. For what these functions
guarantee, see `SciLean.FiniteDifferences.ReconstructionSpec`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- Same as `reconstruct`, writing into the buffers `dstMinus` and `dstPlus`. Their old contents are
never read. -/
def reconstructInPlace {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n])
    (dstMinus dstPlus : R^[n]) : R^[n] × R^[n] :=
  Impl.FinDiff.reconstructInPlace method bc ū dstMinus dstPlus

/-- Computes the two values at the right interface of every cell. The cost is `O(n)`.

* `method`: the ENO or WENO method.
* `bc`: what to read beyond the ends of the grid. There is no spacing, so `neumann` values are
  differences per cell, and `dirichlet` values are the averages of the ghost cells `-1` and `n`.
  `oneSided` repeats the nearest cell, which lowers the order near the ends.
* `ū`: the cell averages.

Returns `(uMinus, uPlus)`. `uMinus[i]` is the value at the interface $i + 1/2$ reconstructed from
the left, using mainly cell `i`. `uPlus[i]` is reconstructed from the right, using mainly cell
`i + 1`.

There are `n` interfaces, the last being the right end of the grid. The left end $-1/2$ is not
returned. With `periodic` it is the same as the last interface.

```lean
let r := FinDiff.reconstruct .weno5 (.dirichlet (-1) 6)
  (⊞[0.0, 1, 2, 3, 4, 5] : Float^[6])
-- r.1 and r.2 are both (0.5, 1.5, 2.5, 3.5, 4.5, 5.5):
-- a line is reproduced, given ghost cells on the same line.
```
-/
def reconstruct {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n]) :
    R^[n] × R^[n] :=
  reconstructInPlace method bc ū 0 0

end SciLean.FinDiff
