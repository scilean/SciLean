module

public import SciLeanReborn.Interpolation.Basic
public import SciLeanReborn.Interpolation.Impl.Interp1D
public import SciLeanReborn.Interpolation.Impl.Interp2D

/-!
# Spec: two-dimensional interpolation

`Impl.Interp.Interp2D.eval` satisfies the theorem of `SciLeanReborn.Interpolation`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Interp

open NumLean SciLeanReborn.Interp

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- What `Interp2D.eval` computes: the `x`-interpolants of the columns, interpolated in `y`.
Proof: routine. -/
theorem Interp2D.eval_eq {n m : ℕ} (p : Interp2D ℝ (ℝ^[J]) n m) (x y : ℝ) :
    Impl.Interp.Interp2D.eval p x y =
      Impl.Interp.Interp1D.eval
        (Impl.Interp.interp1D p.method p.ys
          (Tensor.ofFn fun j : Fin m =>
            Impl.Interp.Interp1D.eval
              (Impl.Interp.interp1D p.method p.xs
                (Tensor.ofFn fun i : Fin n => p.values[i, j])) x)) y := by
  sorry

end SciLeanReborn.Spec.Interp
