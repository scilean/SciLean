# SciLean

A Lean 4 library of basic numerical algorithms (quadrature, interpolation, ODE solvers, root finding, optimization,
linear algebra, finite differences) built on NumLean. Each algorithm has a specification on Mathlib types and a fast
implementation generic in the scalar `R` (run at `Float`), connected by proved theorems.

## Where to read

- `docs/README.md`: the projects around SciLean, the layout in short, the status, building.
- `docs/design/overview.md`: principles, the layout and its reasons, scalars and states, how the areas use each
  other, performance, what is proved and what is tested.
- `docs/design/<area>.md`: one per area (`linear-algebra`, `root-finding`, `interpolation`, `quadrature`,
  `optimization`, `ode`, `finite-differences`) and `examples`: decisions, rejected alternatives, what is open.
- `docs/benchmarks.md`: the benchmark problems and runners.
- `docs/skills/writing-docs/SKILL.md`: how to write docstrings and module docs.
- The umbrella `SciLean/<Area>.lean` of each area has a map of its files.

## Conventions

- Layout: the public API is outside `<Area>/Internal/` and stays short (entry points are `def`s that call
  `Internal/Impl/`, theorems are one-line applications of `Internal/Spec/` or `Internal/Theory/`); `Internal/` is
  `Theory/` (Mathlib types only), `Impl/` (NumLean, generic in `[RealModelOps R Rs]`) and `Spec/` (proofs at `ℝ`).
  `python3 scripts/check_layout.py` checks the rules, including banned wording in public docs.
- Public docs are for callers: no phases, plans or project history, no references to `Internal/`, `Impl` or
  `Theory` (`docs/skills/writing-docs/SKILL.md`). What is still open goes in the "Open" section of the area's design
  document.
- Examples go in `SciLeanExamples/<Name>.lean` (with `<Name>Spec.lean` for its guarantee and its code under
  `<Name>/Internal/`), tests in `SciLeanTests/`.
- Builds: `lake build SciLean SciLeanTests scileantests SciLeanExamples`; `lake exe scileantests` runs the run-time
  tests. Never build Mathlib from source (`lake exe cache get`).
