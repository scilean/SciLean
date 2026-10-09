module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Scalar

/-!
# Householder QR factorization

Design §5.1 and §8. `QR.factor A` computes `A = Q R` by Householder reflectors in the compact form
of LAPACK `geqrf`: Golub–Van Loan, *Matrix Computations* (4th ed.), §5.2 (Algorithm 5.2.1, with
the reflector vector normalized to `v[j] = 1`); LAPACK `dgeqr2` with `dlarfg`.

For column `j` (with `α = a[j, j]` and `s = Σ_{i>j} a[i, j]²`) the reflector `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ`
zeroes the entries below the diagonal. If `s = 0`, nothing changes and `τⱼ = 0` (`Hⱼ = 1`, the
diagonal keeps `α` with its sign). Otherwise `β = -sign(α) √(α² + s)` (`sign 0 = 1`),
`τⱼ = (β - α) / β`, `vⱼ = (1, a[j+1.., j] / (α - β))` (the leading `1` implicit), and the diagonal
becomes `β`. The later columns `c > j` are updated by `a[:, c] -= τⱼ (vⱼᵀ a[:, c]) vⱼ`. Then
`τⱼ = 2 / vⱼᵀ vⱼ`, so `Hⱼ` is a Householder matrix. For `j ≥ min nI nJ` there is no reflector and
`τⱼ = 0` (a wide matrix, or the last column of a square one).

The kernels work on a flat row-major copy of the matrix (the entry `(i, j)` at `i * nJ + j`) with
`for_all_fast` loops that allocate nothing in the inner loops, comparing scalars only through
`rlt`/`req`. Each column is its own `step`, with the dot product and the update as separate simple
loops.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage, fine
for matrices up to `≈ 100 × 100`.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The public type `SciLeanReborn.LinearAlgebra.QR`, declared in
`SciLeanReborn/LinearAlgebra/Basic.lean`. -/
abbrev QR (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] := SciLeanReborn.LinearAlgebra.QR R I J

namespace QR

/-- The flat row-major index `i * n + j` of the entry `(i, j)` of an `m × n` matrix: the layout of
`A.reindex (J := Fin (nI * nJ))` for `A : R^[I, J]`. -/
@[inline] def flatIdx (m n i j : ℕ) (hi : i < m) (hj : j < n) : Fin (m * n) :=
  ⟨i * n + j, calc
    i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by rw [Nat.succ_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hi⟩

/-- The squared norm `Σ_{i>j} a[i, j]²` of column `j` below the diagonal of the flat `m × n`
matrix `a`. -/
def subColumnSq (m n j : ℕ) (hjn : j < n) (a : R^[m * n]) : R := Id.run do
  let mut s : R := 0
  for_all_fast hi : i in (j + 1)...m do
    have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
    let x : R := a.get (flatIdx m n i j hi' hjn)
    s := s + x * x
  return s

/-- Scales the entries of column `j` below the diagonal of the flat matrix `a` by `1 / d`: they
become the entries `vⱼ[i]`, `i > j`, of the Householder vector. -/
def scaleColumn (m n j : ℕ) (hjn : j < n) (d : R) (a : R^[m * n]) : R^[m * n] := Id.run do
  let mut a := a
  for_all_fast hi : i in (j + 1)...m do
    have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
    let x : R := a.get (flatIdx m n i j hi' hjn)
    a := a.set (flatIdx m n i j hi' hjn) (x / d)
  return a

/-- The dot product `a[j, c] + Σ_{i>j} a[i, j] a[i, c]` of `vⱼ` (the leading `1` implicit, the rest
read from column `j` of the flat matrix `a`) with column `c`. -/
def reflectorDot (m n j c : ℕ) (hjm : j < m) (hjn : j < n) (hcn : c < n) (a : R^[m * n]) : R :=
  Id.run do
    let mut w : R := a.get (flatIdx m n j c hjm hcn)
    for_all_fast hi : i in (j + 1)...m do
      have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
      let vi : R := a.get (flatIdx m n i j hi' hjn)
      let aic : R := a.get (flatIdx m n i c hi' hcn)
      w := w + vi * aic
    return w

/-- Column `c` of the flat matrix `a` after the reflector `1 - τ vⱼ vⱼᵀ`: `a[j, c] -= τ w` and
`a[i, c] -= τ w vⱼ[i]` for `i > j`, where `w` is the dot product `reflectorDot`. -/
def reflectorUpdate (m n j c : ℕ) (hjm : j < m) (hjn : j < n) (hcn : c < n) (tw : R)
    (a : R^[m * n]) : R^[m * n] := Id.run do
  let mut a := a
  let ajc : R := a.get (flatIdx m n j c hjm hcn)
  a := a.set (flatIdx m n j c hjm hcn) (ajc - tw)
  for_all_fast hi : i in (j + 1)...m do
    have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
    let vi : R := a.get (flatIdx m n i j hi' hjn)
    let aic : R := a.get (flatIdx m n i c hi' hcn)
    a := a.set (flatIdx m n i c hi' hcn) (aic - tw * vi)
  return a

/-- The reflector step of column `j` on the flat `m × n` matrix `a` and `tau`. With
`α = a[j, j]` and `s = Σ_{i>j} a[i, j]²`: if `s = 0`, nothing changes (`τⱼ` stays `0`).
Otherwise `β = -sign(α) √(α² + s)` (`β = -√…` for `α ≥ 0`), `τⱼ = (β - α) / β`,
`a[i, j] := a[i, j] / (α - β)` for `i > j` (so `vⱼ = (1, a[j+1.., j])`), `a[j, j] := β`, and
every later column `c > j` gets `a[:, c] -= τⱼ (vⱼᵀ a[:, c]) vⱼ`. -/
def step (m n j : ℕ) (hjm : j < m) (hjn : j < n) (a : R^[m * n]) (tau : R^[n]) :
    R^[m * n] × R^[n] :=
  let alpha : R := a.get (flatIdx m n j j hjm hjn)
  let s : R := subColumnSq m n j hjn a
  -- GAP(N18): ‖A[j+1.., j]‖ ≤ machinePrec · ‖A‖
  if req s 0 then (a, tau)
  else
    let nrm : R := ROps.sqrt (alpha * alpha + s)
    let beta : R := if rlt alpha 0 then nrm else -nrm
    let tj : R := (beta - alpha) / beta
    let a := scaleColumn m n j hjn (alpha - beta) a
    let a := a.set (flatIdx m n j j hjm hjn) beta
    let a : R^[m * n] := Id.run do
      let mut a := a
      for_all_fast hc : c in (j + 1)...n do
        have hc' : c < n := (Std.Rco.mem_iff.mp hc).2
        let w : R := reflectorDot m n j c hjm hjn hc' a
        a := reflectorUpdate m n j c hjm hjn hc' (tj * w) a
      return a
    (a, tau.set ⟨j, hjn⟩ tj)

/-- The column loop of `factor`: `step` for `j < min m n` on the flat matrix `a`, starting with
`tau`. -/
def stepLoop (m n : ℕ) (a : R^[m * n]) (tau : R^[n]) : R^[m * n] × R^[n] := Id.run do
  let mut a := a
  let mut tau := tau
  for_all_fast hj : j in 0...(min m n) do
    have hj' : j < min m n := (Std.Rco.mem_iff.mp hj).2
    let (a', tau') := step m n j (lt_of_lt_of_le hj' (min_le_left _ _))
      (lt_of_lt_of_le hj' (min_le_right _ _)) a tau
    a := a'
    tau := tau'
  return (a, tau)

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- Householder QR of `A` in the compact form of `geqrf`: `f.qr` holds `R` on and above the
diagonal and `vⱼ` below it (leading `1` implicit), `f.tau` holds `τⱼ` for `j < min nI nJ` and `0`
for the other `j` (a column that is zero below the diagonal also gives `τⱼ = 0`). `A = Q R` with
`Q = H₀ ⋯ Hₙ₋₁`, `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ`. -/
def factor (A : R^[I, J]) : QR R I J :=
  let a : R^[nI * nJ] := A.reindex (J := Fin (nI * nJ))
  let (a, tau) := stepLoop nI nJ a 0
  { qr := a.reindex (J := I × J), tau := tau.reindex (J := J) }

/-- The upper triangular factor `R` of `f`, `R^[J, J]`: the entries `(i, j)` of `f.qr` with
`i ≤ j` and `i < nI`, and `0` elsewhere. Built on the flat row-major copy of `f.qr`, entry `k`
being the entry `(k / nJ, k % nJ)`. -/
def r (f : QR R I J) : R^[J, J] :=
  letI : Inhabited R := ⟨0⟩
  let a : R^[nI * nJ] := f.qr.reindex (J := Fin (nI * nJ))
  let u : R^[nJ * nJ] := Tensor.ofFn fun k : Fin (nJ * nJ) =>
    have hn : 0 < nJ := Nat.pos_of_ne_zero fun h => by have := k.2; simp [h] at this
    have hj : k.1 % nJ < nJ := Nat.mod_lt _ hn
    if h : k.1 / nJ ≤ k.1 % nJ ∧ k.1 / nJ < nI then
      a.get (flatIdx nI nJ (k.1 / nJ) (k.1 % nJ) h.2 hj)
    else 0
  u.reindex (J := J × J)

end QR

end SciLeanReborn.Impl.LinearAlgebra
