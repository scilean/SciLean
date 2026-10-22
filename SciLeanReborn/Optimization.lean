module

public import SciLeanReborn.Basic
public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Spec

/-!
# Optimization

Unconstrained minimization of `f : R^[I] → R`, and of `f : R → R` on an interval.

* `minimize fg x0 method` for first-order methods (`gradientDescent`, `lbfgs`), where
  `fg x = (f x, ∇f x)` returns the value and the gradient together (what reverse-mode AD
  produces). The line search is a parameter of the method.
* `minimizeBFGS fg x0 ls` is BFGS with a dense inverse-Hessian approximation.
* `minimizeNewton fgh x0` additionally takes the Hessian.
* `nelderMead f x0` is derivative-free.
* `minimize1D f a b` (Brent's `fminbnd`) and `goldenSection f a b` for one variable.

Constraints, least squares and stochastic methods are not part of this proposal.
-/
