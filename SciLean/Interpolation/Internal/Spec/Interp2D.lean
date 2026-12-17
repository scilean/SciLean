/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.Interpolation.Internal.Impl.Interp1D
public import SciLean.Interpolation.Internal.Impl.Interp2D
public import SciLean.Interpolation.Internal.Spec.Interp1D

/-!
# Spec: two-dimensional interpolation

`Impl.Interp.Interp2D.eval` satisfies the theorem of `SciLean.Interpolation`, at `ℝ`.
-/

@[expose] public section

namespace SciLean.Spec.Interp

open NumLean SciLean.Interp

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
                (Tensor.ofFn fun i : Fin n => p.values[i, j])) x)) y :=
  rfl

/-- The `x`-interpolant of a column reproduces the grid value at a node. Proof: `eval_node`. -/
theorem Interp2D.eval_grid_col {n m : ℕ} (p : Interp2D ℝ (ℝ^[J]) n m)
    (hx : StrictMono (Nodes p.xs)) (i : Fin n) (j' : Fin m) :
    Impl.Interp.Interp1D.eval
      (Impl.Interp.interp1D p.method p.xs (Tensor.ofFn fun i' : Fin n => p.values[i', j']))
        p.xs[i] = p.values[i, j'] := by
  have := Interp1D.eval_node (Impl.Interp.interp1D p.method p.xs
    (Tensor.ofFn fun i' : Fin n => p.values[i', j'])) hx i
  exact this.trans (Tensor.Lemmas.getElem_ofFn _ _)

/-- The tensor-product interpolant reproduces the grid values. Proof: `eval_node` twice. -/
theorem Interp2D.eval_grid {n m : ℕ} (p : Interp2D ℝ (ℝ^[J]) n m)
    (hx : StrictMono (Nodes p.xs)) (hy : StrictMono (Nodes p.ys)) (i : Fin n) (j : Fin m) :
    Impl.Interp.Interp2D.eval p p.xs[i] p.ys[j] = p.values[i, j] := by
  have hc := eval_grid_col p hx i
  rw [eval_eq]
  simp only [hc]
  have := Interp1D.eval_node (Impl.Interp.interp1D p.method p.ys
    (Tensor.ofFn fun j' : Fin m => p.values[i, j'])) hy j
  exact this.trans (Tensor.Lemmas.getElem_ofFn _ _)

end SciLean.Spec.Interp
