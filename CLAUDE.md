# SciLean

## Documentation style

Public docstrings are for people calling the library, not for whoever implements it. This applies
to every file outside `Internal/`. `SciLean/Optimization/` is the reference example.

**Functions.** In this order:
1. One sentence on what it does.
2. A bullet per parameter, with what it means and any default worth knowing.
3. What it returns and how it can fail (each status, when it returns `none`).
4. Anything a caller can get wrong (limits of a guarantee, config traps).
5. A short example for entry points.

**Theorems.** State the guarantee in plain words, with the conditions that matter. Don't restate
the formula symbol by symbol.

**Module docs.** What the area is for, which function to start with, and a short example if the
file is an entry point.

**Structures and enums.** Say what each field or case means and when it applies. "Relative
tolerance." is too thin; give the test it controls.

### What goes where

- **Keep in the public docstring:** what callers rely on, even if it sounds like implementation:
  which entries are read, cost, stability, stopping conditions, the meaning of `evals`.
- **Name the algorithm in a line** ("Francis double-shift QR"). Pseudo-code and step-by-step
  detail go in the docstring of the `Internal/Impl` definition.
- **Not implemented yet (`sorry`):** say so in one plain line. The algorithm for the implementer
  goes in the matching plan in `ai/notes/`, not the docstring.
- **Never in public docs:** phases, plans, reviews, what changed or used to be, why an import
  exists, or references to `Internal/`, `Impl` and `Theory`.
- **Proof notes:** real proof sketches go in a `--` comment under the docstring, and `Proof: hard`
  stays there as a marker of open work. Drop `Proof: routine` and trivial notes.
- **Unverified sources:** keep the warning, in words a user understands ("coefficients not yet
  checked against the paper").

### Examples in docstrings

Lean does not check code in docstrings, so run every example before committing it. `#eval` needs
NumLean's native libraries:

```
L=.lake/packages/NumLean/.lake/build/lib
lake env lean --load-dynlib=$L/libNumLeanNative.so \
  --load-dynlib=$L/libNumLean_NumLean_Data_Scalars_FastLiterals.so \
  --load-dynlib=$L/libNumLean_NumLean_Data_ByteRepr_Native.so \
  --load-dynlib=$L/libNumLean_NumLean_Data_Scalars_FmaNative.so \
  --load-dynlib=$L/libNumLean_NumLean_Data_Scalars_Complex64_NativeKernels.so File.lean
```

### doc-gen4

Docs must read well on the doc-gen4 site as well as in editor hovers. Docstrings are GitHub-flavored
Markdown, with tables and `$…$` math (MathJax).

- **Link to names.** Backticks link only in two cases: an exact full name or module name, or a
  name in the same module, matched by its ending. So write names from other modules in full, once
  per docstring: `SciLean.Optim.Config`, not `Config`.
- **Avoid ambiguous endings.** `.maxIter` can match `Config.maxIter` or `Status.maxIter`; within the
  module write `Status.maxIter`.
- **Formulas go in `$…$`, code goes in backticks.** Every word of a code span can become a link, so
  in a module with a field `x`, the `x` in a code-span formula links to that field. Keep unicode
  in math so it stays readable in hovers: `$x - α ∇f(x)$`. Formulas with Lean names such as
  `norm₂` or `cfg.gtol` stay in backticks.
- **Subscripts and superscripts in math use `_` and `^`:** `$a_{ij} k_j^2$`. Unicode ones such as
  `aᵢⱼ` render small and cramped. They are fine in backticks.
- **A bare `f` or `x` in prose** has the same problem. In such a module, say "the function value".
- **Code blocks:** keep lines to about 70 characters, or they wrap on the site, and don't use
  backticks in their comments, because they show literally.
- **No `|` inside table cells**, even in code spans.
- **`--` comments do not render**, so nothing a reader needs can live there.

### Checks

`python3 scripts/check_layout.py` rejects banned wording in the areas listed in
`DOC_CHECKED_AREAS`. Add an area there once its docs are rewritten.
