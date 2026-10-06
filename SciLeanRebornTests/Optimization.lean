import SciLeanReborn

/-!
# Optimization tests

Scaffold (empty until the area's phase fills it). Entry points to test: `Optim.minimize`, `Optim.minimizeNewton`, `Optim.nelderMead`, `Optim.minimize1D`, `Optim.goldenSection`.
References: SciPy `minimize` (`BFGS`, `L-BFGS-B`, `Nelder-Mead`, `Newton-CG`), `minimize_scalar`.
-/

/-- Runs the Optimization tests; throws on failure. -/
def SciLeanRebornTests.Optim.run : IO Unit := pure ()
