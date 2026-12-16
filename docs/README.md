# SciLean: building and design notes

The short introduction is the root `README.md`; this file is for working on SciLean or using it from another
project.

SciLean is a library of basic numerical algorithms in Lean 4: quadrature, interpolation, ODE solvers, root finding,
optimization, linear algebra and finite differences (stencils, grid operators, ENO/WENO conservation laws and compact
schemes). Each algorithm has a **mathematical specification** and a **fast implementation**, connected by proved
theorems: state the mathematical meaning first, implement it efficiently, and prove one theorem connecting the
practical implementation (tolerances, early stopping, buffers) to the clean specification.

## Relation to other projects

- **[NumLean](https://github.com/scilean/NumLean)** (a git dependency pinned to its toolchain tag, locked in
  `lake-manifest.json`): multidimensional arrays (`Tensor X I`, `R^[n]`), scalar operation classes
  (`RealModelOps`, `ROps`, …), BLAS-level kernels, folds and fast loops. SciLean's implementations are written on
  NumLean, generic in the scalar `{R : Type} [RealModelOps R Rs]` and in the state type `X` (through NumLean's
  mixins), and run at `Float`.
- **[SciLean](https://github.com/lecopivo/SciLean)** (legacy, dormant): the original library. SciLean restarts its
  numerics on NumLean, keeping the ideas (the Optim.jl-style optimization interface, ODE steppers, integer-coordinate
  interpolation) and dropping the `sorry`-based proofs and the container-polymorphic vector types.
- **NumLeanAD** (not a dependency yet): automatic differentiation. Derivatives enter SciLean as plain
  value-and-derivative functions (`fdf`, `fg`, `fgh`), so NumLeanAD can supply them later and differentiate through
  the (generic, pure) solvers.

## Layout

`SciLean.lean` lists the areas; each `SciLean/<Area>.lean` is the umbrella with a map of its files. Everything
outside `<Area>/Internal/` is the public API and is written to be read: `<Area>/Types.lean` holds the shared
structures, `<Area>/Basic.lean` (or one file per topic) the entry points, and `…Spec.lean` the statements about
them. `<Area>/Internal/` is machine-written: `Theory/` (mathematics on Mathlib types), `Impl/` (the NumLean
implementation) and `Spec/` (the proofs that `Impl` satisfies `Theory`). `python3 scripts/check_layout.py` checks
the rules. The details and their reasons are in `docs/design/overview.md`.

Examples live in the separate Lake library `SciLeanExamples` (not imported by `SciLean`), tests in `SciLeanTests/`
(`docs/design/examples.md`).

## Status

Every area is implemented and proved, with no `sorry` left; tests compare against SciPy, and benchmarks run against
it (`docs/benchmarks.md`). The ODE solvers are explicit Runge–Kutta methods only: stiff and implicit solvers are
open (`docs/design/ode.md`).

**Complex scope.** Complex `K` is implemented and tested (CG, GMRES, Arnoldi, the Schrödinger example), but every
specification is at `K := ℝ`, so complex Krylov is tested, not proved. Ritz values and Lanczos are real only. This
is a scope decision.

What is open in each area is the "Open" section of its design document.

## Build

Requires the Mathlib cache. NumLean is fetched by Lake into `.lake/packages/NumLean`, at the toolchain tag named in
`lakefile.toml`. `lake update NumLean` follows that tag; for a commit past it, set `rev = "main"` there first.

```bash
lake exe cache get        # Mathlib oleans; never build Mathlib from source
lake build SciLean SciLeanTests scileantests SciLeanExamples
lake exe scileantests     # run-time tests
lake exe scileanbench     # benchmarks
```

A program that maps a function over an array of a few hundred entries or more (`Tensor.map` and its relatives, as in
the Schrödinger example) compiles that kernel at its first call, in 0.1 to 0.3 s per kernel, and keeps it in
`$XDG_CACHE_HOME/numlean/jit` or `~/.cache/numlean/jit`. The compiler is the one named in `NUMLEAN_CC`, else the
`clang` of the Lean toolchain, else `cc`. Without a C compiler, or with `NUMLEAN_JIT=off`, it runs a Lean loop with
the same result. The cache is used only in a directory that no one else can write to, the directories above it
included; otherwise every process compiles its kernels again.

To run a file with `#eval` outside the build, use `lake lean File.lean`: it loads NumLean's compiled code.

## CI

`.github/workflows/ci.yml` builds the library and runs the tests. While `scilean/NumLean` is private, it fetches
through the read-only App `scilean-ci`, whose key is the repository secret `SCILEAN_CI_APP_KEY`.

## Documentation

- [`AGENTS.md`](../AGENTS.md): a brief description, the conventions, and where to read.
- [`docs/design/overview.md`](design/overview.md): principles, the layout, scalars and states, how the areas use
  each other, performance, what is proved and what is tested.
- Per area: [`linear-algebra.md`](design/linear-algebra.md), [`root-finding.md`](design/root-finding.md),
  [`interpolation.md`](design/interpolation.md), [`quadrature.md`](design/quadrature.md),
  [`optimization.md`](design/optimization.md), [`ode.md`](design/ode.md),
  [`finite-differences.md`](design/finite-differences.md), [`examples.md`](design/examples.md).
- [`docs/benchmarks.md`](benchmarks.md): the benchmark problems, the runners and what is measured.
- [`docs/skills/`](skills/): how-tos for agents (`writing-docs`: the documentation style).
