/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean

/-!
# Schrödinger example: the ground state by inverse iteration

The grid is `xᵢ = i L / n`, `h = L / n`, and the matrix is
`H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`. `iterate` runs inverse iteration with the fixed
shift `σ = (min i, V xᵢ) - 1`: each step solves `(H - σ) y = u` with
`SciLean.LinearAlgebra.solveCyclicTridiagonal` and normalizes `y` to `h * ∑ i, y[i] ^ 2 = 1`.
`energy` and `expect` are recomputed from the returned state; `energyError` is the residual bound of
that state (it is not stored in the result).

The entrywise operations are NumLean's kernel maps (`Tensor.map`, `Tensor.zipWith`) and
reductions (`Tensor.maxEntry`, `Tensor.minEntry`, `Tensor.mapMax`).
-/

@[expose] public section

namespace SciLean.Impl.Examples.Schrodinger

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The values `f (i L / n)` of `f` at the nodes `xᵢ = i L / n`. -/
def nodeValues (f : R → R) (L : R) (n : ℕ) : R^[n] :=
  Tensor.ofFn fun i : Fin n => f ((i.1 : R) * L / (n : R))

/-- The largest entry of `x`, `0` for an empty vector. -/
def maxEntry {n : ℕ} (x : R^[n]) : R :=
  match n, x with
  | 0, _ => 0
  | _ + 1, x => Tensor.maxEntry x

/-- The smallest entry of `x`, `0` for an empty vector. -/
def minEntry {n : ℕ} (x : R^[n]) : R :=
  match n, x with
  | 0, _ => 0
  | _ + 1, x => Tensor.minEntry x

/-- The largest modulus of an entry of `x`, `0` for an empty vector. -/
def maxAbsEntry {n : ℕ} (x : R^[n]) : R :=
  match n, x with
  | 0, _ => 0
  | _ + 1, x => x.mapMax fun v => ROps.abs v

/-- The entrywise product `a ⊙ b`. -/
def hadamard {n : ℕ} (a b : R^[n]) : R^[n] :=
  a.zipWith (fun u v => u * v) b

/-- The matrix `H = -laplacian1D .periodic h / 2 + diag Vx` applied to `u`. -/
def applyH {n : ℕ} (Vx : R^[n]) (h : R) (u : R^[n]) : R^[n] :=
  (-(1 / 2 : R)) • FinDiff.laplacian1D .periodic h u + hadamard Vx u

/-- The energy `h * ∑ i, u[i] * (H u)[i]` of `u`. -/
def energyAt {n : ℕ} (Vx : R^[n]) (h : R) (u : R^[n]) : R :=
  h * Inner.inner R u (applyH Vx h u)

/-- The residual bound `(max i, |r[i]|) / (min i, u[i])` with `r = H u - energy • u`. -/
def energyErrorAt {n : ℕ} (Vx : R^[n]) (h : R) (u : R^[n]) : R :=
  let r : R^[n] := applyH Vx h u - energyAt Vx h u • u
  maxAbsEntry r / minEntry u

/-- The energy of `u` for the potential `V` on `n` nodes of a cell of length `L`. -/
def energy (V : R → R) (L : R) {n : ℕ} (u : R^[n]) : R :=
  energyAt (nodeValues V L n) (L / (n : R)) u

/-- The residual bound of `u` for the potential `V` on `n` nodes of a cell of length `L`. -/
def energyError (V : R → R) (L : R) {n : ℕ} (u : R^[n]) : R :=
  energyErrorAt (nodeValues V L n) (L / (n : R)) u

/-- The scaling of `y` to `h * ∑ i, y[i] ^ 2 = 1`. -/
def normalize {n : ℕ} (h : R) (y : R^[n]) : R^[n] :=
  (1 / ROps.sqrt (h * ‖y‖₂²)) • y

/-- The bands `(lower, diag, upper)` of `H - σ`, in the cyclic format of
`SciLean.LinearAlgebra.solveCyclicTridiagonal`. -/
def bands {n : ℕ} (Vx : R^[n]) (h σ : R) : R^[n] × R^[n] × R^[n] :=
  let t := FinDiff.Stencil.tridiagonal FinDiff.Stencil.secondCentral2 .periodic h n
  ((-(1 / 2 : R)) • t.1,
    (-(1 / 2 : R)) • t.2.1 + Vx.map (fun v => v - σ),
    (-(1 / 2 : R)) • t.2.2)

/-- Exactly `fuel` steps of inverse iteration from `u`, with the bands `b` of `H - σ`: each step
solves `(H - σ) y = u` and continues with `normalize h y`; when the solve returns `none` it keeps
the previous iterate. -/
def loop {n : ℕ} (h : R) (b : R^[n] × R^[n] × R^[n]) (fuel : ℕ) (u : R^[n]) : R^[n] :=
  match fuel with
  | 0 => u
  | fuel + 1 =>
    match LinearAlgebra.solveCyclicTridiagonal b.1 b.2.1 b.2.2 u with
    | none => u
    | some y => loop h b fuel (normalize h y)

/-- Inverse iteration for `H` with the potential `V`, `n` nodes on a cell of length `L`, from the
normalized constant vector. -/
def iterate (V : R → R) (L : R) (n iterations : ℕ) : R^[n] :=
  let h : R := L / (n : R)
  let Vx : R^[n] := nodeValues V L n
  let σ : R := minEntry Vx - 1
  loop h (bands Vx h σ) iterations (normalize h (Tensor.ofFn fun _ : Fin n => (1 : R)))

/-- The expectation value `h * ∑ i, f xᵢ * u[i] ^ 2`. -/
def expect {n : ℕ} (u : R^[n]) (f : R → R) (L : R) : R :=
  L / (n : R) * Inner.inner R (hadamard (nodeValues f L n) u) u

end SciLean.Impl.Examples.Schrodinger
