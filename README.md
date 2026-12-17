# SciLean

SciLean is a Lean 4 library of basic numerical algorithms, each with a mathematical specification and a reasonably fast implementation. Some algorithms also have error bounds for rounding errors.

## Features
- Finite differences
- Interpolation
- Linear algebra
- Ordinary differential equations
- Optimization
- Quadrature
- Root finding

## References

- [User manual](https://scilean.github.io/manual/), part III covers SciLean
- [Reference documentation](https://scilean.github.io/reference/SciLean.html)
- [Announcement blog post](https://scilean.github.io/blog/)
- Related projects: [NumLean](https://github.com/scilean/NumLean) (arrays and kernels),
  [NumLeanAD](https://github.com/scilean/NumLeanAD) (automatic differentiation),
  [NumLeanOpenCL](https://github.com/scilean/NumLeanOpenCL) (GPU backend)

## Usage

The easiest way to start is to fork the [example project](https://github.com/scilean/SciLeanExample). To build the library on its own:

```sh
git clone https://github.com/scilean/SciLean
cd SciLean
lake exe cache get
lake build
```

SciLean runs on NumLean, whose kernels can be tuned to your hardware. In this directory (or in your own project
that requires SciLean):

```sh
taskset -c 3 lake exe numleanTune host         # writes ~/.cache/numlean/host/<cpu>/tuning-v2.txt
NUMLEAN_TUNING_HOST=native lake build          # rebuilds NumLean and everything above it with that table
```

Every build reads the variable: a build without it goes back to the default tables, so keep it set (for example in
your shell profile). Details are in NumLean's [README](https://github.com/scilean/NumLean#usage).

## More information

This README is short on purpose: nobody reads them anyway. The rest is in `docs/`, starting with `docs/README.md`;
your AI already knows, because `AGENTS.md` points there.
