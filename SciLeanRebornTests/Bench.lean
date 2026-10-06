import Lean.Data.Json
import SciLeanReborn

/-!
# Benchmarks

`lake exe scileanbench [DIR]` reads every `*.json` problem file in `DIR` (default
`SciLeanRebornTests/bench/problems`), sorted by file name, runs it and prints one JSON line per
problem. The problem-file schema and the output line are documented in
`SciLeanRebornTests/bench/README.md`.

The catalogue of runnable problems is empty for now: the entry points are still `sorry` and would
panic. A problem whose `entry`/`function` is not in the catalogue is reported as `unsupported`.
Measure as in `ai/notes/design.md` §8: a warm-up call, the minimum and the median of `repetitions`
calls, results forced.
-/

open Lean

namespace SciLeanRebornTests.Bench

/-- A problem file (see `bench/README.md`). -/
structure Problem where
  /-- The `comparison.json` benchmark row id, e.g. `roots.brent`. -/
  id : String
  /-- The SciLeanReborn entry point, e.g. `Roots.brent`. -/
  entry : String
  /-- The name of the closed-form function, from the catalogue shared by all runners. -/
  function : String
  /-- Bracket, start point, interval, … -/
  args : Json
  /-- Tolerances. -/
  config : Json
  /-- The result field compared with `reference`. -/
  output : String
  /-- The accepted reference value: a number or an array. -/
  reference : Json
  /-- The tolerance of the comparison with `reference`. -/
  tol : Json
  /-- Number of timed calls. -/
  repetitions : Nat

/-- Parse a problem file; every field of the schema is required. -/
def Problem.ofJson (j : Json) : Except String Problem := do
  return {
    id := ← j.getObjValAs? String "id"
    entry := ← j.getObjValAs? String "entry"
    function := ← j.getObjValAs? String "function"
    args := ← j.getObjVal? "args"
    config := ← j.getObjVal? "config"
    output := ← j.getObjValAs? String "output"
    reference := ← j.getObjVal? "reference"
    tol := ← j.getObjVal? "tol"
    repetitions := ← j.getObjValAs? Nat "repetitions" }

/-- What a catalogue entry reports: times in seconds, evaluations of the function, achieved
error against `reference`. -/
structure Measurement where
  /-- Median wall time of one call. -/
  medianS : Float
  /-- Minimum wall time of one call. -/
  minS : Float
  /-- Number of function evaluations in one call. -/
  evals : Nat
  /-- Achieved error against the reference. -/
  error : Float

/-- Time `run`: one warm-up call, then `repetitions` timed calls. Every result is passed through
`force` (a cheap summary of the result, e.g. the root as a `Float`) before the clock is read, so
that the computation cannot be dropped or deferred. Returns the median and the minimum in
seconds, and the last result. -/
def timeRuns {α : Type} (repetitions : Nat) (run : IO α) (force : α → Float) :
    IO (Float × Float × α) := do
  let warm ← run
  if (force warm).isNaN then IO.eprintln "scileanbench: warm-up result is NaN"
  let mut times : Array Float := #[]
  let mut last := warm
  for _ in [0:repetitions] do
    let t0 ← IO.monoNanosNow
    let r ← run
    if (force r).isNaN then IO.eprintln "scileanbench: result is NaN"
    let t1 ← IO.monoNanosNow
    times := times.push ((t1 - t0).toFloat / 1.0e9)
    last := r
  let sorted := times.qsort (· < ·)
  let median := if sorted.isEmpty then 0.0 else sorted[sorted.size / 2]!
  let least := if sorted.isEmpty then 0.0 else sorted[0]!
  return (median, least, last)

/-- The runnable problems, by `(entry, function)`. Empty until the entry points are implemented
(Phases 1–4); each entry builds the closed-form function named by `function`, runs the entry point
with `args` and `config`, and returns the timings and the error against `reference`. -/
def catalogue : List ((String × String) × (Problem → IO Measurement)) := []

/-- One output line (see `bench/README.md`). `message` is added for `error` lines only. -/
def outputLine (id : String) (status : String) (repetitions : Option Nat)
    (m : Option Measurement) (message : Option String := none) : Json :=
  let num (f : Measurement → Json) : Json := match m with | some m => f m | none => Json.null
  Json.mkObj <|
    [ ("id", toJson id), ("runner", "scilean"), ("status", toJson status),
      ("median_s", num (toJson ·.medianS)), ("min_s", num (toJson ·.minS)),
      ("evals", num (toJson ·.evals)), ("error", num (toJson ·.error)),
      ("repetitions", toJson repetitions) ] ++
    (match message with | some s => [("message", toJson s)] | none => [])

/-- Run one problem file and return its output line. -/
def runFile (file : System.FilePath) : IO Json := do
  let stem := file.fileStem.getD file.toString
  let text ← IO.FS.readFile file
  match Json.parse text >>= Problem.ofJson with
  | .error e => return outputLine stem "error" none none (some e)
  | .ok p =>
    match catalogue.lookup (p.entry, p.function) with
    | none => return outputLine p.id "unsupported" (some p.repetitions) none
    | some run =>
      try
        let m ← run p
        return outputLine p.id "ok" (some p.repetitions) (some m)
      catch e =>
        return outputLine p.id "error" (some p.repetitions) none (some (toString e))

end SciLeanRebornTests.Bench

open SciLeanRebornTests.Bench in
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.head?.getD "SciLeanRebornTests/bench/problems"
  unless ← dir.isDir do
    IO.eprintln s!"scileanbench: {dir} is not a directory"
    return 1
  let files := (← dir.readDir).filter (·.path.extension == some "json")
  let files := files.qsort (·.fileName < ·.fileName)
  for f in files do
    IO.println (← runFile f.path).compress
  return 0
