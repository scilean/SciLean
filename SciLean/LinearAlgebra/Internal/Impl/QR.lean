module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.LU
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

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
`<` and `req`. Each column is its own `step`, with the dot product and the update as separate simple
loops.

`applyQT`, `applyQ` and `q` apply the reflectors `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` of the compact form to a
vector (`Q` is never formed by `applyQT`/`applyQ`): `w = x[j] + Σ_{i>j} vⱼ[i] x[i]`, then
`x[j] -= τⱼ w` and `x[i] -= τⱼ w vⱼ[i]`, with `vⱼ` read from column `j` of `f.qr`. The scalar `τⱼ`
is never tested for zero (`τⱼ = 0` is exactly the identity). `q` applies `applyQ` to the unit
vectors, column by column.

`lstsq` is least squares by QR: `none` for a wide matrix and for a diagonal entry of `R` tiny against
`‖A‖`; otherwise back substitution (`LU.solveUpperTriangular`) with `R` on the first `nJ` entries of
`Qᵀ b`.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage, fine
for matrices up to `≈ 100 × 100`.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The public type `SciLean.LinearAlgebra.QR`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev QR (R : Type) {Rs : Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] := SciLean.LinearAlgebra.QR R I J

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
def step (m n j : ℕ) (scale : R) (hjm : j < m) (hjn : j < n) (a : R^[m * n]) (tau : R^[n]) :
    R^[m * n] × R^[n] :=
  let alpha : R := a.get (flatIdx m n j j hjm hjn)
  let s : R := subColumnSq m n j hjn a
  -- `‖A[j+1.., j]‖ ≤ machinePrec · ‖A‖`, on the squares
  if isTiny s (machineEps * scale * scale) then (a, tau)
  else
    let nrm : R := ROps.sqrt (alpha * alpha + s)
    let beta : R := if alpha < 0 then nrm else -nrm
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
def stepLoop (m n : ℕ) (scale : R) (a : R^[m * n]) (tau : R^[n]) : R^[m * n] × R^[n] := Id.run do
  let mut a := a
  let mut tau := tau
  for_all_fast hj : j in 0...(min m n) do
    have hj' : j < min m n := (Std.Rco.mem_iff.mp hj).2
    let (a', tau') := step m n j scale (lt_of_lt_of_le hj' (min_le_left _ _))
      (lt_of_lt_of_le hj' (min_le_right _ _)) a tau
    a := a'
    tau := tau'
  return (a, tau)

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- Householder QR of `A` in the compact form of `geqrf`: `f.qr` holds `R` on and above the
diagonal and `vⱼ` below it (leading `1` implicit), `f.tau` holds `τⱼ` for `j < min nI nJ` and `0`
for the other `j` (a column that is zero below the diagonal also gives `τⱼ = 0`). `A = Q R` with
`Q = H₀ ⋯ Hₙ₋₁`, `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ`.

For each column `j` the reflector zeroes the entries of column `j` below the diagonal and is applied
to the later columns, with `τⱼ = 2 / vⱼᵀ vⱼ`, so that `Hⱼ = householderMatrix vⱼ`. The zero-column
test is `‖A[j+1.., j]‖ ≤ machinePrec · ‖A‖`. -/
def factor (A : R^[I, J]) : QR R I J :=
  let a : R^[nI * nJ] := A.reindex (J := Fin (nI * nJ))
  let (a, tau) := stepLoop nI nJ (LU.maxAbs a) a 0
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

/-- The dot product `x[j] + Σ_{i>j} vⱼ[i] x[i]` of the Householder vector `vⱼ` (the leading `1`
implicit, the rest in column `j` of the flat `m × n` matrix `qr`) with `x`. -/
def vecDot (m n j : ℕ) (hjm : j < m) (hjn : j < n) (qr : R^[m * n]) (x : R^[m]) : R := Id.run do
  let mut w : R := x.get ⟨j, hjm⟩
  for_all_fast hi : i in (j + 1)...m do
    have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
    let vi : R := qr.get (flatIdx m n i j hi' hjn)
    let xi : R := x.get ⟨i, hi'⟩
    w := w + vi * xi
  return w

/-- `x - tw · vⱼ`: `x[j] -= tw` and `x[i] -= tw vⱼ[i]` for `i > j`, with `vⱼ` read from column `j`
of the flat `m × n` matrix `qr`. -/
def vecUpdate (m n j : ℕ) (hjm : j < m) (hjn : j < n) (tw : R) (qr : R^[m * n]) (x : R^[m]) :
    R^[m] := Id.run do
  let mut x := x
  let xj : R := x.get ⟨j, hjm⟩
  x := x.set ⟨j, hjm⟩ (xj - tw)
  for_all_fast hi : i in (j + 1)...m do
    have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
    let vi : R := qr.get (flatIdx m n i j hi' hjn)
    let xi : R := x.get ⟨i, hi'⟩
    x := x.set ⟨i, hi'⟩ (xi - tw * vi)
  return x

/-- The reflector `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` applied to `x`: `x - τⱼ (vⱼᵀ x) vⱼ`. -/
def applyReflector (m n j : ℕ) (hjm : j < m) (hjn : j < n) (qr : R^[m * n]) (tau : R^[n])
    (x : R^[m]) : R^[m] :=
  vecUpdate m n j hjm hjn (tau.get ⟨j, hjn⟩ * vecDot m n j hjm hjn qr x) qr x

/-- `Qᵀ x = Hₖ₋₁ ⋯ H₀ x` for the flat `m × n` matrix `qr` and `tau`: the reflectors `H₀, H₁, …`
applied in this order, for `j < min m n` (`k = min m n`). -/
def applyQTLoop (m n : ℕ) (qr : R^[m * n]) (tau : R^[n]) (x : R^[m]) : R^[m] := Id.run do
  let mut x := x
  for_all_fast hj : j in 0...(min m n) do
    have hj' : j < min m n := (Std.Rco.mem_iff.mp hj).2
    x := applyReflector m n j (lt_of_lt_of_le hj' (min_le_left _ _))
      (lt_of_lt_of_le hj' (min_le_right _ _)) qr tau x
  return x

/-- `Q x = H₀ ⋯ Hₖ₋₁ x`: the reflectors in the order `Hₖ₋₁, …, H₀`, for `k = min m n`. -/
def applyQLoop (m n : ℕ) (qr : R^[m * n]) (tau : R^[n]) (x : R^[m]) : R^[m] := Id.run do
  let mut x := x
  for_all_fast hr : r in 0...(min m n) do
    have hr' : r < min m n := (Std.Rco.mem_iff.mp hr).2
    -- `j = min m n - 1 - r` runs from `min m n - 1` down to `0`
    let j : ℕ := min m n - 1 - r
    have hj : j < min m n := by omega
    x := applyReflector m n j (lt_of_lt_of_le hj (min_le_left _ _))
      (lt_of_lt_of_le hj (min_le_right _ _)) qr tau x
  return x

/-- The unit vector `e_c` of `R^[m]`: `1` at `c`, `0` elsewhere. -/
def unitVec (m c : ℕ) : R^[m] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin m => if i.1 = c then 1 else 0

/-- Writes the vector `x` into column `c` of the flat row-major `m × n` matrix `out`. -/
def setColumn (m n c : ℕ) (hcn : c < n) (x : R^[m]) (out : R^[m * n]) : R^[m * n] := Id.run do
  let mut out := out
  for_all_fast hi : i in 0...m do
    have hi' : i < m := (Std.Rco.mem_iff.mp hi).2
    out := out.set (flatIdx m n i c hi' hcn) (x.get ⟨i, hi'⟩)
  return out

/-- The thin `Q` on flat storage: the flat row-major `m × n` matrix whose column `c < m` is
`Q e_c` (`applyQLoop` of the unit vector) and whose columns `c ≥ m` are zero. -/
def thinQ (m n : ℕ) (qr : R^[m * n]) (tau : R^[n]) : R^[m * n] := Id.run do
  let mut out : R^[m * n] := 0
  for_all_fast hc : c in 0...n do
    have hc' : c < n := (Std.Rco.mem_iff.mp hc).2
    if c < m then
      out := setColumn m n c hc' (applyQLoop m n qr tau (unitVec m c)) out
  return out

/-- `Qᵀ b` for the implicit full `Q = H₀ ⋯ Hₖ₋₁` of `f` (`k = min nI nJ`): the reflectors
`H₀, H₁, …` applied in this order to `b`. `τⱼ` is not tested for zero. Cost `O(m n)`. -/
def applyQT (f : QR R I J) (b : R^[I]) : R^[I] :=
  let a : R^[nI * nJ] := f.qr.reindex (J := Fin (nI * nJ))
  let tau : R^[nJ] := f.tau.reindex (J := Fin nJ)
  (applyQTLoop nI nJ a tau (b.reindex (J := Fin nI))).reindex (J := I)

/-- `Q b` for the implicit full `Q` of `f`: the reflectors `Hₖ₋₁, …, H₀` applied in this order to
`b`. Cost `O(m n)`. -/
def applyQ (f : QR R I J) (b : R^[I]) : R^[I] :=
  let a : R^[nI * nJ] := f.qr.reindex (J := Fin (nI * nJ))
  let tau : R^[nJ] := f.tau.reindex (J := Fin nJ)
  (applyQLoop nI nJ a tau (b.reindex (J := Fin nI))).reindex (J := I)

/-- The thin `Q` of `f`, `R^[I, J]`: column `c` is `Q e_c`, i.e. `applyQ f e_c`, for `c < nI`. For
`c ≥ nI` (only possible for a wide `f`, outside the intended use `nJ ≤ nI`) the column is zero.
Formed column by column with the same reflector kernel as `applyQ`, `O(m n min(m, n))`. -/
def q (f : QR R I J) : R^[I, J] :=
  let a : R^[nI * nJ] := f.qr.reindex (J := Fin (nI * nJ))
  let tau : R^[nJ] := f.tau.reindex (J := Fin nJ)
  (thinQ nI nJ a tau).reindex (J := I × J)

/-- Whether some diagonal entry `a[j, j]`, `j < n`, of the flat `m × n` matrix `a` (with
`n ≤ m`) is tiny against `scale = ‖A‖`: a numerical rank test, exact at `ℝ`. -/
def hasZeroDiag (m n : ℕ) (hle : n ≤ m) (scale : R) (a : R^[m * n]) : Bool := Id.run do
  let mut z : Bool := false
  for_all_fast hj : j in 0...n do
    have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
    if isTiny (a.get (flatIdx m n j j (lt_of_lt_of_le hj' hle) hj')) scale then z := true
  return z

/-- Least squares `min_x ‖A x - b‖` by QR. `none` if `nI < nJ` (a wide matrix) or if some diagonal
entry `f.qr[j, j]`, `j < nJ`, of `f := factor A` is tiny against `‖A‖` (`R` is singular). Otherwise
`some x`, where `x` solves `R x = c` by back substitution (`LU.solveUpperTriangular`) and `c` holds
the first `nJ` entries of `Qᵀ b` (`applyQT`). Cost `O(m n²)`. -/
def lstsq (A : R^[I, J]) (b : R^[I]) : Option (R^[J]) :=
  if h : nI < nJ then none
  else
    have hle : nJ ≤ nI := Nat.le_of_not_lt h
    let f : QR R I J := factor A
    let a : R^[nI * nJ] := f.qr.reindex (J := Fin (nI * nJ))
    if hasZeroDiag nI nJ hle (LU.maxAbs (A.reindex (J := Fin (nI * nJ)))) a then none
    else
      letI : Inhabited R := ⟨0⟩
      let qtb : R^[nI] := (applyQT f b).reindex (J := Fin nI)
      let c : R^[nJ] := Tensor.ofFn fun j : Fin nJ => qtb.get (Fin.castLE hle j)
      some (LU.solveUpperTriangular (r f) (c.reindex (J := J)))

end QR

end SciLean.Impl.LinearAlgebra
