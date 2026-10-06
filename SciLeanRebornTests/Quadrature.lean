import SciLeanReborn

/-!
# Quadrature tests

Scaffold (empty until the area's phase fills it). Entry points to test: `Quad.integrate`, `Quad.integrateOn`, `Quad.Rule.apply`, `Quad.Rule.composite`.
References: SciPy `quad`, `fixed_quad`.
-/

/-- Runs the Quadrature tests; throws on failure. -/
def SciLeanRebornTests.Quad.run : IO Unit := pure ()
