module

public import SciLean.Basic
public import SciLean.Optimization.Types
public import SciLean.Optimization.Basic
public import SciLean.Optimization.Spec

/-!
# Optimization

Unconstrained minimization of `f : X → R` on a general vector space `X` (`R^[I]`, products,
`R^[I, J]`, `Complex64^[I]` over `Float`), and of `f : R → R` on an interval.

* `minimize fg x0 method` for first-order methods (`gradientDescent`, `lbfgs`), where
  `fg x = (f x, ∇f x)` returns the value and the gradient together (what reverse-mode AD
  produces). The line search is a parameter of the method.
* `minimizeBFGS fg x0 ls` is BFGS with a dense inverse-Hessian approximation, at `R^[I]`.
* `minimizeNewton fgh x0` additionally takes the Hessian, at `R^[I]`.
* `nelderMead f x0` is derivative-free, at `R^[I]`.
* `minimize1D f a b` (Brent's `fminbnd`) and `goldenSection f a b` for one variable.

Constraints, least squares and stochastic methods are not part of this proposal.
-/
