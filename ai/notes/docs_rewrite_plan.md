# Docs rewrite for users

Workflow-archived: 2026-11-16, finished (all phases done under the older workflow).

Workflow-allowed-paths: SciLean/, SciLean.lean, scripts/check_layout.py, CLAUDE.md, ai/notes/

## Status

All phases are done, on the branch `docs/user-facing-rewrite`. A Claude Code session did the work
directly, with one agent per area, so this plan was never run by the workflow.

The goal is public docs for people calling the library: what a function does, its parameters, what
it returns and how it can fail, with examples that were run. The style is in `CLAUDE.md`, and
`SciLean/Optimization/` is the reference.

Every phase has the same exit criterion:

- Every docstring and module doc in the area's public files follows `CLAUDE.md`, including its
  doc-gen4 rules.
- No code changes: the files are identical to their previous version with comments stripped.
- Every docstring example was run, and every behaviour claim was checked against the implementation.
- Algorithm detail moved, rather than deleted, to the `Internal/Impl` docstring. For functions
  that are not implemented yet, it moved to `ai/notes/scilean_reborn_stiff_plan.md`.
- `python3 scripts/check_layout.py` reports nothing for the area.

## Phase 1: Optimization [done]

The pilot, which set the style: `SciLean/Optimization.lean` and `SciLean/Optimization/`.

## Phase 2: Root finding [done]

`SciLean/RootFinding.lean` and `SciLean/RootFinding/`. Newton–Krylov is not implemented yet.

## Phase 3: Interpolation [done]

`SciLean/Interpolation.lean` and `SciLean/Interpolation/`.

## Phase 4: Quadrature [done]

`SciLean/Quadrature.lean` and `SciLean/Quadrature/`.

## Phase 5: Linear algebra [done]

`SciLean/LinearAlgebra.lean` and `SciLean/LinearAlgebra/`.

## Phase 6: Finite differences [done]

`SciLean/FiniteDifferences.lean` and `SciLean/FiniteDifferences/`.

## Phase 7: ODE [done]

`SciLean/ODE.lean` and `SciLean/ODE/`. The implicit solvers are not implemented yet.

## Phase 8: Conventions, examples and final check [done]

`SciLean.lean`, `SciLean/Basic.lean`, `SciLean/Examples.lean` and `SciLean/ExamplesGeneral.lean`.
Then a full `lake build`, `lake exe scileantests`, and a doc-gen4 render of the whole public layer,
checked for missing and false links.

## Phase 9: Independent accuracy review [done]

A fresh agent per area checks every public docstring against the code, without seeing the previous
agent's reasoning, and corrects what is wrong. It also checks whether the rewrite lost anything a
caller needs from the previous docs.
