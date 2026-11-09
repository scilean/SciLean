module

public import SciLean.Basic
public import SciLean.RootFinding.Types
public import SciLean.LinearAlgebra.Iterative
public import SciLean.FiniteDifferences.Derivatives

/-!
# Root finding: Newton–Krylov

Solves $F(x) = 0$ with `F : X → X` on a general vector space, without forming the Jacobian, so it
suits large systems. **Not implemented yet:** the functions can be named in code and in theorems,
but not run. For a system you can afford a dense Jacobian for, use `SciLean.Roots.newtonSystem`.

* `newtonKrylov`: for a pure function.
* `newtonKrylovInPlace`: the same, writing into buffers.

The options and the result are in `SciLean.Roots.NewtonKrylov.Config` and
`SciLean.Roots.NewtonKrylov.Result`, and the planned guarantees in
`SciLean.RootFinding.NewtonKrylovSpec`.

**The norm of `X`.** The inner solves measure with `√⟪v, v⟫`, the line search and the stopping
tests with `rnorm`. The two must agree, as they do at `R^[I]`, products and `Complex64^[I]` over
`Float`. With another `RNorm` the tests mix two norms.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

section NumLeanOps

-- A `def` includes a section instance variable only if its body uses it, and the body here is a
-- `sorry` skeleton: the instance binders stay inline so that the signature is the contract.
variable {X : Type}

/-- Will look for a root of $F(x) = 0$ from `x0` by Newton–Krylov, writing into buffers. Not
implemented yet.

It is an inexact Newton method with restarted GMRES inner solves, Eisenstat–Walker forcing terms and
a backtracking line search. These formulas are written from memory and not yet checked against
Eisenstat and Walker, *Choosing the forcing terms in an inexact Newton method*, SIAM J. Sci. Comput.
17 (1996).

* `F`: `F x dst` returns $F(x)$ written into the buffer `dst`.
* `x0`: the starting point.
* `jvp`: `jvp x v dst` returns the Jacobian-vector product $J(x) v$ written into `dst`. With `none`
  (default) it is approximated by forward differences with `SciLean.FinDiff.Derivatives.jvpInPlace`,
  at one evaluation of `F` per product.
* `cfg`: the tolerances and the limits; see `SciLean.Roots.NewtonKrylov.Config`.
* `M`: the right preconditioner of the inner solves, as for `SciLean.LinearAlgebra.gmresInPlace`:
  `M r z` returns the preconditioned `r` written into `z`. The default does nothing.

It will return a `SciLean.Roots.NewtonKrylov.Result`, whose `x` is the last accepted point, and
report every failure in `status`, never by a panic. A start that already passes the residual test
is returned with `iterations = 0`.

The solver will own all its buffers and allocate them once, so memory is $O(m n)$, where $m$ is
`cfg.restart`, or `cfg.innerMaxIter` if `cfg.restart` is `0`. Each Newton iteration costs at most
`cfg.maxBacktracks + 1` evaluations of `F` and one inner solve of at most `cfg.innerMaxIter` GMRES
iterations, each with one Jacobian-vector product and $O(m n)$ work. Every started GMRES cycle adds
one more product, and every solve one more at its end.

`rnorm` of `X` must agree with `√⟪v, v⟫`; see `SciLean.RootFinding.NewtonKrylov`. -/
def newtonKrylovInPlace [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]
    (F : X → X → X) (x0 : X)
    (jvp : Option (X → X → X → X) := none) (cfg : NewtonKrylov.Config R := {})
    (M : X → X → X := fun r _ => r) : NewtonKrylov.Result R X :=
  sorry

/-- Will look for a root of $F(x) = 0$ from `x0` by Newton–Krylov. It is `newtonKrylovInPlace` for a
pure function, with the same algorithm, result and counts. Not implemented yet.

* `F`: the function.
* `x0`: the starting point.
* `jvp`: `jvp x v` returns the Jacobian-vector product $J(x) v$. With `none` (default) it is
  approximated by forward differences, at one evaluation of `F` per product.
* `cfg`: the tolerances and the limits; see `SciLean.Roots.NewtonKrylov.Config`.
* `M`: the right preconditioner of the inner solves. The default does nothing.

`rnorm` of `X` must agree with `√⟪v, v⟫`; see `SciLean.RootFinding.NewtonKrylov`. -/
def newtonKrylov [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]
    (F : X → X) (x0 : X)
    (jvp : Option (X → X → X) := none) (cfg : NewtonKrylov.Config R := {})
    (M : X → X := fun r => r) : NewtonKrylov.Result R X :=
  newtonKrylovInPlace (fun x _ => F x) x0 (jvp.map fun J x v _ => J x v) cfg (fun r _ => M r)

end NumLeanOps

end SciLean.Roots
