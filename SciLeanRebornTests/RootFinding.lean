import SciLeanReborn

/-!
# RootFinding tests

Scaffold (empty until the area's phase fills it). Entry points to test: `Roots.findZero`, `Roots.brent`, `Roots.bisection`, `Roots.secant`, `Roots.newton`, `Roots.newtonSystem`.
References: SciPy `brentq`, `newton`, `fsolve`.
-/

/-- Runs the RootFinding tests; throws on failure. -/
def SciLeanRebornTests.Roots.run : IO Unit := pure ()
