import SciLeanReborn

/-!
# Interpolation tests

Scaffold (empty until the area's phase fills it). Entry points to test: `Interp.interp1D`, `Interp1D.eval`/`deriv`/`integral`, `Interp.chebyshevNodes`, `Interp2D.eval`.
References: SciPy `interp1d`, `CubicSpline`, `BarycentricInterpolator`, `RegularGridInterpolator`.
-/

/-- Runs the Interpolation tests; throws on failure. -/
def SciLeanRebornTests.Interp.run : IO Unit := pure ()
