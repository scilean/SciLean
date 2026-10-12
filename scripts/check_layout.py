#!/usr/bin/env python3
"""Check the layout rules of SciLeanReborn (run from the repository root).

1. Every module outside `<Area>/Internal/` is imported by its umbrella `SciLeanReborn/<Area>.lean`.
2. Every umbrella is imported by `SciLeanReborn.lean`.
3. Files outside `Internal/` have at most MAX_LINES lines and no proof body longer than
   MAX_PROOF_LINES lines (statements delegate to `Internal/`).
"""
import pathlib, re, sys

MAX_LINES = 400
MAX_PROOF_LINES = 8
root = pathlib.Path("SciLeanReborn")
bad = []

def imports(path):
    return set(re.findall(r"^public import (SciLeanReborn\.\S+)", path.read_text(), re.M))

top = imports(pathlib.Path("SciLeanReborn.lean"))
for umbrella in sorted(root.glob("*.lean")):
    area = umbrella.stem
    if not (root / area).is_dir():
        continue
    if f"SciLeanReborn.{area}" not in top:
        bad.append(f"SciLeanReborn.lean does not import SciLeanReborn.{area}")
    listed = imports(umbrella)
    for f in sorted((root / area).glob("*.lean")):
        mod = f"SciLeanReborn.{area}.{f.stem}"
        if mod not in listed:
            bad.append(f"{umbrella} does not import {mod}")
    for f in [umbrella] + sorted((root / area).glob("*.lean")):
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

for b in bad:
    print(b)
sys.exit(1 if bad else 0)
