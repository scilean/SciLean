#!/usr/bin/env python3
"""Check the layout rules of SciLean (run from the repository root).

1. Every module outside `<Area>/Internal/` is imported by its umbrella `SciLean/<Area>.lean`.
2. Every umbrella is imported by `SciLean.lean`.
3. Files outside `Internal/` have at most MAX_LINES lines and no proof body longer than
   MAX_PROOF_LINES lines (statements delegate to `Internal/`).
4. Docs in the areas of DOC_CHECKED_AREAS have no project history or internals (see `docs/skills/writing-docs/SKILL.md`).
5. The examples follow the same rules as public files: `SciLeanExamples.lean` and every
   `SciLeanExamples/<Name>.lean` (the program) and `SciLeanExamples/<Name>Spec.lean` (its guarantee)
   have at most MAX_LINES lines, no long proof and docs that pass
   rule 4, and every `SciLeanExamples/<Name>.lean` and `<Name>Spec.lean` is imported by `SciLeanExamples.lean` as
   `public import SciLeanExamples.<Name>`.
6. `SciLeanExamples/<Name>/Internal/**` is exempt. Any other `.lean` file below
   `SciLeanExamples/<Name>/` is reported: only the human files and their `Internal/` code exist.
"""
import pathlib, re, sys

MAX_LINES = 400
MAX_PROOF_LINES = 8
# Areas whose docs follow `docs/skills/writing-docs/SKILL.md`. Add an area once its docs are rewritten.
DOC_CHECKED_AREAS = {
    "FiniteDifferences", "Interpolation", "LinearAlgebra", "ODE", "Optimization", "Quadrature",
    "RootFinding",
}
DOC_BANNED = re.compile(
    r"\b[Pp]hase \d|\b\w+ plan\b|\bProof:|Internal/|\bImpl\b|\bTheory\.|[Ss]keleton|awaiting"
    r"|\bformer\b|\bproposal\b|\bdelegate"
)
root = pathlib.Path("SciLean")
bad = []

def check_docs(path):
    text = path.read_text()
    for block in re.finditer(r"/-[-!].*?-/", text, re.S):
        for hit in DOC_BANNED.finditer(block.group()):
            line = text.count("\n", 0, block.start() + hit.start()) + 1
            bad.append(f"{path}:{line}: `{hit.group()}` in public docs (see docs/skills/writing-docs/SKILL.md)")

def imports(path):
    return set(re.findall(r"^public import (SciLean\.\S+)", path.read_text(), re.M))

def check_size(f):
    text = f.read_text().split("\n")
    if len(text) > MAX_LINES:
        bad.append(f"{f}: {len(text)} lines (max {MAX_LINES})")
    # a proof body: lines after `:=` or `by` until the next blank line at column 0
    i = 0
    while i < len(text):
        if re.match(r"^(theorem|lemma)\b", text[i]):
            j = i + 1
            while j < len(text) and text[j].strip() != "":
                j += 1
            if j - i > MAX_PROOF_LINES + 6 and any("by" in l for l in text[i:j]):
                bad.append(f"{f}:{i+1}: long proof ({j-i} lines); move it to Internal/")
            i = j
        else:
            i += 1

top = imports(pathlib.Path("SciLean.lean"))
for umbrella in sorted(root.glob("*.lean")):
    area = umbrella.stem
    if not (root / area).is_dir():
        continue
    if f"SciLean.{area}" not in top:
        bad.append(f"SciLean.lean does not import SciLean.{area}")
    listed = imports(umbrella)
    for f in sorted((root / area).glob("*.lean")):
        mod = f"SciLean.{area}.{f.stem}"
        if mod not in listed:
            bad.append(f"{umbrella} does not import {mod}")
    for f in [umbrella] + sorted((root / area).glob("*.lean")):
        if area in DOC_CHECKED_AREAS:
            check_docs(f)
        check_size(f)

ex_root = pathlib.Path("SciLeanExamples")
ex_top = pathlib.Path("SciLeanExamples.lean")
ex_listed = set(re.findall(r"^public import (SciLeanExamples\.\S+)", ex_top.read_text(), re.M))
for f in [ex_top] + sorted(ex_root.glob("*.lean")):
    if f != ex_top and f"SciLeanExamples.{f.stem}" not in ex_listed:
        bad.append(f"{ex_top} does not import SciLeanExamples.{f.stem}")
    check_docs(f)
    check_size(f)
for f in sorted(ex_root.glob("*/**/*.lean")):
    if "Internal" not in f.relative_to(ex_root).parts[1:-1]:
        bad.append(f"{f}: only human files and `<Name>/Internal/` code are allowed here")

for b in bad:
    print(b)
sys.exit(1 if bad else 0)
