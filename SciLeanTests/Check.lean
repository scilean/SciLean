/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Test helpers

`expect` and `expectNear` for the run-time tests of `lake exe scileantests`; both throw an
`IO.userError` that names the failing test.
-/

namespace SciLeanTests

/-- Throws `IO.userError` naming the test `name` (with `detail`) unless `ok` holds. -/
def expect (name : String) (ok : Bool) (detail : String := "") : IO Unit :=
  unless ok do
    throw <| IO.userError s!"test failed: {name}{if detail.isEmpty then "" else ": " ++ detail}"

/-- Checks `|got - want| ≤ tol` (absolute error); throws naming the test and the values. -/
def expectNear (name : String) (got want tol : Float) : IO Unit :=
  expect name ((got - want).abs ≤ tol) s!"got {got}, want {want} (± {tol})"

end SciLeanTests
