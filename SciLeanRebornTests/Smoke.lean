import SciLeanReborn

/-! Compile-time smoke test of the skeleton. -/

open NumLean SciLeanReborn

example : (2 : ℕ) + 2 = 4 := rfl

/-- info: 14.000000 -/
#guard_msgs in
#eval sumSq (⊞[1.0, 2, 3] : Float^[3])
