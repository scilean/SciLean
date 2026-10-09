module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Givens
public import SciLeanReborn.LinearAlgebra.Impl.Hessenberg
public import SciLeanReborn.LinearAlgebra.Impl.Scalar

/-!
# Real Schur form: eigenvalues of the diagonal blocks

Design §5.1 and §8. `Schur.eigenvalues s` reads the eigenvalues of a quasi-upper-triangular `s.t`
as real and imaginary parts `(re, im)` (LAPACK `wr` and `wi`), on the flat row-major copy of `s.t`
(`QR.flatIdx n n`).

The blocks are read from the top, with a skip flag in a `for_all_fast` loop (no allocation in the
loop). At row `i`, a `2 × 2` block on the rows `i, i + 1` when `i + 1 < n` and `t[i+1, i] ≠ 0`
(`req`: an exact test by design, because `schur` writes exact zeros on the deflated subdiagonal
entries; it is not a `GAP(N18)` site), otherwise a `1 × 1` block giving `(t[i, i], 0)`. For a block
`[[a, b], [c, d]]` let `p = (a - d) / 2`, `δ = p² + b c` and `mid = (a + d) / 2`: if `δ < 0` the
eigenvalues are `(mid, √(-δ))` then `(mid, -√(-δ))` (the conjugate pair adjacent, the positive
imaginary part first), and if `δ ≥ 0` they are `(mid + √δ, 0)` then `(mid - √δ, 0)`.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loop indexes the flat
copy directly.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The public type `SciLeanReborn.LinearAlgebra.Schur`, declared in
`SciLeanReborn/LinearAlgebra/Basic.lean`. -/
abbrev Schur (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] := SciLeanReborn.LinearAlgebra.Schur R I

namespace Schur

/-- The eigenvalues of the diagonal blocks of the flat row-major `n × n` matrix `t`, as `(re, im)`:
the blocks are read from the top, a `2 × 2` block at row `i` when `i + 1 < n` and `t[i+1, i] ≠ 0`
(then the row `i + 1` is skipped), otherwise a `1 × 1` block `(t[i, i], 0)`. A block
`[[a, b], [c, d]]` with `δ = ((a - d) / 2)² + b c` and `mid = (a + d) / 2` gives
`(mid, ±√(-δ))` for `δ < 0` and `(mid ± √δ, 0)` otherwise, the `+` first. -/
def eigenvaluesFlat (n : ℕ) (t : R^[n * n]) : R^[n] × R^[n] := Id.run do
  let mut re : R^[n] := 0
  let mut im : R^[n] := 0
  let mut skip : Bool := false
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    if skip then
      skip := false
    else if h : i + 1 < n then
      let a : R := t.get (QR.flatIdx n n i i hi' hi')
      let c : R := t.get (QR.flatIdx n n (i + 1) i h hi')
      -- exact test: `schur` writes exact zeros on deflated subdiagonal entries
      if req c 0 then
        re := re.set ⟨i, hi'⟩ a
      else
        let b : R := t.get (QR.flatIdx n n i (i + 1) hi' h)
        let d : R := t.get (QR.flatIdx n n (i + 1) (i + 1) h h)
        let p : R := (a - d) / 2
        let delta : R := p * p + b * c
        let mid : R := (a + d) / 2
        if rlt delta 0 then
          let w : R := ROps.sqrt (-delta)
          re := (re.set ⟨i, hi'⟩ mid).set ⟨i + 1, h⟩ mid
          im := (im.set ⟨i, hi'⟩ w).set ⟨i + 1, h⟩ (-w)
        else
          let w : R := ROps.sqrt delta
          re := (re.set ⟨i, hi'⟩ (mid + w)).set ⟨i + 1, h⟩ (mid - w)
        skip := true
    else
      re := re.set ⟨i, hi'⟩ (t.get (QR.flatIdx n n i i hi' hi'))
  return (re, im)

end Schur

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The eigenvalues of `s.t` as `(re, im)`, read from its diagonal blocks (LAPACK `wr`, `wi`): a
`2 × 2` block with `t[i+1, i] ≠ 0` gives the conjugate pair adjacent, positive imaginary part
first; a `1 × 1` block `(t[i, i], 0)`. See `Schur.eigenvaluesFlat`. -/
def Schur.eigenvalues (s : Schur R I) : R^[I] × R^[I] :=
  let t : R^[nI * nI] := s.t.reindex (J := Fin (nI * nI))
  let r := Schur.eigenvaluesFlat nI t
  (r.1.reindex (J := I), r.2.reindex (J := I))

end SciLeanReborn.Impl.LinearAlgebra
