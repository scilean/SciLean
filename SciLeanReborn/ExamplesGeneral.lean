module

public import SciLeanReborn.ODE
public import SciLeanReborn.LinearAlgebra

/-!
# Examples on general state types

What calling the API looks like when the state is not a single `Float^[n]`. `Examples.lean` has the
examples at `Float^[n]`; this module has a Navier–Stokes-like **product state** `(u, p)` of a
velocity and a pressure of different sizes, through the explicit ODE solver and through GMRES. Like
`Examples.lean`, it is built separately (`lake build SciLeanReborn.ExamplesGeneral`) and nothing in
the library imports it; `scileantests` runs these examples and checks the results
(`SciLeanRebornTests/ExamplesGeneral.lean`). A second example is a **complex** state, a
Schrödinger toy model with real time (`Complex64^[16]` over `Float`).

## The model: linear acoustics with viscosity

The linearized compressible velocity/pressure pair on `(0, 1)` with walls, on a staggered grid of
spacing `h = 1 / (n + 1)`:
* the velocity `u : Float^[n]` at the interior faces `xᵢ = (i + 1) h`, with `u = 0` at the walls
  `x = 0` and `x = 1`;
* the pressure `p : Float^[n + 1]` at the cell centres `xⱼ = (j + 1/2) h`;
* the discrete gradient `(G p)ᵢ = (pᵢ₊₁ - pᵢ) / h` at the faces and the discrete divergence
  `D u = -Gᵀ u`, `(D u)ⱼ = (uⱼ - uⱼ₋₁) / h` at the cells (with the wall values `0`);
* `L (u, p) = (ν Δₕ u - G p, -c² D u)`, with `Δₕ` the Dirichlet face Laplacian
  `(Δₕ u)ᵢ = (uᵢ₋₁ - 2 uᵢ + uᵢ₊₁) / h²`.

The state `(u, p)` lives in `Float^[n] × Float^[n + 1]`: the two sizes differ on purpose, so the
state is not a tensor `Float^[2 n + 1]` as far as the types are concerned (it has the same flat
storage). The energy `½ ‖u‖² + ½ ‖p‖² / c²` is conserved for `ν = 0` (`G` and `D` are adjoint) and
decreases for `ν > 0`.
-/

@[expose] public section

namespace SciLeanReborn.Examples

open NumLean SciLeanReborn

/-! ## The model -/

/-- The grid spacing `h = 1 / (n + 1)` of the acoustic model. -/
def acousticSpacing (n : ℕ) : Float := 1 / (n + 1).toFloat

/-- The velocity `u` at the face `i`, extended by the wall value `0` at `i = -1` and `i = n`. -/
def acousticWall (n : ℕ) (u : Fin n → Float) (i : Int) : Float :=
  if h : 0 ≤ i ∧ i < n then u ⟨i.toNat, by omega⟩ else 0

/-- The velocity rate `ν (Δₕ u)ᵢ - (G p)ᵢ` at the face `i`, from the values `u` and `p`. -/
def acousticFaceRate (n : ℕ) (ν h : Float) (u : Fin n → Float) (p : Fin (n + 1) → Float)
    (i : Fin n) : Float :=
  ν * (acousticWall n u ((i : ℕ) - 1) - 2 * u i + acousticWall n u ((i : ℕ) + 1)) / (h * h)
    - (p ⟨i + 1, by omega⟩ - p ⟨i, by omega⟩) / h

/-- The pressure rate `-c² (D u)ⱼ` at the cell `j`, from the velocity `u`. -/
def acousticCellRate (n : ℕ) (c h : Float) (u : Fin n → Float) (j : Fin (n + 1)) : Float :=
  -(c * c) * (acousticWall n u (j : ℕ) - acousticWall n u ((j : ℕ) - 1)) / h

/-- The operator `L (u, p) = (ν Δₕ u - G p, -c² D u)` of the linear acoustics with viscosity `ν`
and sound speed `c`, on the product state `(u, p)` of `n` velocities and `n + 1` pressures. -/
def acousticOp (n : ℕ) (ν c : Float) (x : Float^[n] × Float^[n + 1]) :
    Float^[n] × Float^[n + 1] :=
  let h := acousticSpacing n
  (Tensor.ofFn fun i : Fin n => acousticFaceRate n ν h (fun k => x.1[k]) (fun k => x.2[k]) i,
   Tensor.ofFn fun j : Fin (n + 1) => acousticCellRate n c h (fun k => x.1[k]) j)

/-- One cosine pressure mode at rest: `pⱼ = cos (π xⱼ)`, `u = 0`. For `ν = 0` the exact solution of
the semi-discrete system is the standing wave `p = cos (ω t) cos (π xⱼ)`,
`u = sin (ω t) / c · sin (π xᵢ)` with `ω = (2 c / h) sin (π h / 2)`. -/
def acousticInit (n : ℕ) : Float^[n] × Float^[n + 1] :=
  (0, Tensor.ofFn fun j : Fin (n + 1) =>
    Float.cos (3.141592653589793 * ((j.val.toFloat + 0.5) * acousticSpacing n)))

/-- A Gaussian pressure pulse at rest, `pⱼ = exp (-((xⱼ - 0.3) / 0.1)²)`, `u = 0`: it excites many
modes. -/
def acousticPulse (n : ℕ) : Float^[n] × Float^[n + 1] :=
  (0, Tensor.ofFn fun j : Fin (n + 1) =>
    let s := ((j.val.toFloat + 0.5) * acousticSpacing n - 0.3) / 0.1
    Float.exp (-(s * s)))

/-! ## Explicit ODE solver on the product state -/

/-- `x' = L x` from `acousticInit` on `[0, t1]` by adaptive Dormand–Prince, relative tolerance
`1e-8` and absolute tolerance `1e-10`. The error norm is the default of the product state, the
weighted RMS norm over its flat storage (`n + (n + 1)` components, velocities then pressures).
For `ν = 0` the result follows the standing wave of `acousticInit` up to the global error of the
step size control, and the energy is conserved up to it; for `ν > 0` the energy decreases. Expected:
`acoustic 31 0 2 1` (one period of the mode) takes 77 steps and 482 evaluations, its states are
within `1e-8` of the standing wave and its energy within `4e-8` of `(n + 1) / (4 c²) = 2`;
`acoustic 31 0.02 2 1` ends with 82% of the initial energy. -/
def acoustic (n : ℕ) (ν c t1 : Float) : ODE.Result Float (Float^[n] × Float^[n + 1]) :=
  ODE.solve (fun _ x => acousticOp n ν c x) 0 t1 (acousticInit n) .dopri5
    { rtol := 1e-8, atol := 1e-10 }

/-! ## GMRES on the product state -/

/-- One backward-Euler step of size `τ` from `acousticPulse`: the solution of `(I - τ L) x = x₀` by
restarted GMRES (restart 30, relative residual `1e-12`, at most `10 (2 n + 1)` iterations) on the
product state. The operator is nonsymmetric (the transport part is skew, the viscosity symmetric
negative semidefinite). Its spectrum is `1 ± i τ ωₖ + τ ν λₖ` with the frequencies `|ωₖ| ≤ 2 c / h`
of the staggered grid and `λₖ ≥ 0` the eigenvalues of `-Δₕ`, so for `τ ωₖ` of order 1 GMRES
converges in a few dozen iterations; the status is `converged` and the residual below the
tolerance. Expected: `acousticStep 31 0.02 2 0.005` converges in 18 iterations (20 operator
applications) to a residual of `1e-12`, and equals the dense LU solve to `4e-13`. The scalar of the inner product is named: `gmres (K := Float)`. -/
def acousticStep (n : ℕ) (ν c τ : Float) :
    LinearAlgebra.Result Float (Float^[n] × Float^[n + 1]) :=
  LinearAlgebra.gmres (K := Float) (fun x => x - τ • acousticOp n ν c x) (acousticPulse n) 0
    { rtol := 1e-12, maxIter := 10 * (2 * n + 1) } (restart := 30)

/-! ## The second model: a Schrödinger toy model with real time

The state is the wave function `ψ : Complex64^[16]` on a periodic lattice of 16 sites, with the
real time `t : Float` (the scalars of the state are complex, the time and the tolerances real).
`i ψ' = H ψ` for `H` the lattice Laplacian `(H ψ)ⱼ = 2 ψⱼ - ψⱼ₋₁ - ψⱼ₊₁` (periodic), a Hermitian
positive semidefinite operator. The plane waves `e^{i kₘ j}`, `kₘ = 2 π m / 16`, are its
eigenvectors with the energies `Eₘ = 2 - 2 cos kₘ`, so for `ψ(0) = ∑ₘ cₘ e^{i kₘ j}`
(`m = 1, 3`, `c = (1, 1/2)`) the solution is `ψ(t) = ∑ₘ cₘ e^{i (kₘ j - Eₘ t)}` and `‖ψ(t)‖` is
constant. A tensor of complex numbers has no flat real storage, so the ODE solver has no default
error norm and the example passes `ErrorNorm.normwise` (the L2 `rnorm` of the state) explicitly. -/

/-- The lattice Laplacian `(H ψ)ⱼ = 2 ψⱼ - ψⱼ₋₁ - ψⱼ₊₁` with periodic neighbours, applied to the real
and the imaginary parts. -/
def schrodingerH (ψ : Complex64^[16]) : Complex64^[16] :=
  let lap (a : Fin 16 → Float) (j : Fin 16) : Float :=
    2 * a j - a ⟨(j.val + 15) % 16, by omega⟩ - a ⟨(j.val + 1) % 16, by omega⟩
  Tensor.ofFn fun j : Fin 16 =>
    (⟨lap (fun k => ψ[k].re) j, lap (fun k => ψ[k].im) j⟩ : Complex64)

/-- The right-hand side `ψ' = -i H ψ` of the Schrödinger equation: the scalar `-i` acts on the
complex tensor `H ψ`. -/
def schrodingerRhs (_ : Float) (ψ : Complex64^[16]) : Complex64^[16] :=
  (⟨0, -1⟩ : Complex64) • schrodingerH ψ

/-- The initial state `ψ(0) = ∑ₘ cₘ e^{i kₘ j}` of two plane waves, `m = 1, 3`, `c = (1, 1/2)`,
`kₘ = 2 π m / 16`. Its norm is `√20`. -/
def schrodingerInit : Complex64^[16] :=
  Tensor.ofFn fun j : Fin 16 =>
    let θ1 := 2 * 3.141592653589793 * 1 / 16 * j.val.toFloat
    let θ3 := 2 * 3.141592653589793 * 3 / 16 * j.val.toFloat
    (⟨Float.cos θ1 + 0.5 * Float.cos θ3, Float.sin θ1 + 0.5 * Float.sin θ3⟩ : Complex64)

/-- `ψ' = -i H ψ` from `schrodingerInit` on `[0, t1]` by adaptive Dormand–Prince, relative
tolerance `1e-8` and absolute tolerance `1e-10`, with the error norm passed explicitly (a complex
tensor has no default), `ErrorNorm.normwise`. Expected: the closed form
`ψ(t) = ∑ₘ cₘ e^{i (kₘ j - Eₘ t)}` up to the global error of the step size control (at `t1 = 10`: 113 steps, 680 evaluations, error `1e-7`), and the
norm `√20` conserved up to it (to `5e-8`). -/
def schrodinger (t1 : Float) : ODE.Result Float (Complex64^[16]) :=
  ODE.solve schrodingerRhs 0 t1 schrodingerInit .dopri5 { rtol := 1e-8, atol := 1e-10 }
    ODE.ErrorNorm.normwise

/-- One Crank–Nicolson step of size `τ` from `schrodingerInit`:
`(I + i τ H / 2) ψ¹ = (I - i τ H / 2) ψ⁰`, solved by GMRES (no restart needed below 16 iterations;
relative residual `1e-12`, at most 160 iterations) with the **complex** scalar named at the call,
`gmres (K := Complex64)`. The operator is normal, with the eigenvalues `1 + i τ Eₘ / 2` of modulus
`≥ 1`, so the step is unitary. Expected: `converged`, in at most one iteration per distinct
eigenvalue present in the right-hand side (two plane waves: 2 iterations), and
`ψ¹ = ∑ₘ cₘ (1 - i τ Eₘ / 2) / (1 + i τ Eₘ / 2) e^{i kₘ j}` with `‖ψ¹‖ = ‖ψ⁰‖`. -/
def schrodingerCN (τ : Float) : LinearAlgebra.Result Float (Complex64^[16]) :=
  let half : Complex64 := ⟨0, τ / 2⟩
  LinearAlgebra.gmres (K := Complex64)
    (fun ψ => ψ + half • schrodingerH ψ) (schrodingerInit - half • schrodingerH schrodingerInit) 0
    { rtol := 1e-12, maxIter := 160 } (restart := 16)

end SciLeanReborn.Examples
