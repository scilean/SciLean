# SciLean

SciLean is a Lean 4 library of basic numerical algorithms, each with a mathematical specification and a reasonably fast implementation. Some algorithms also have error bounds for rounding errors.

## Features
- Finite differences
- Interpolation
- Linear algebra
- Ordinary differential equations
- Optimizations
- Quadrature
- Root Finding

## References

- User manual
- Reference documentation
- Announcement blog post
- Related projects: NumLean, NumLeanAD, NumLeanOpenCL

## Usage

The easiest way to start is to fork the [example project](https://github.com/scilean/SciLeanExample). To build the library on its own:

```sh
git clone https://github.com/scilean/SciLean
cd SciLean
lake exe cache get
lake build
```

This library depends on NumLean which can be fine tuned to your hardware. To fine tune NumLean please run TODO: instructions on how to fine tune NumLean in dependent projects.

## More information

This README is short on purpose: nobody reads them anyway. The rest is in `docs/`, starting with `docs/README.md`;
your AI already knows, because `AGENTS.md` points there.
