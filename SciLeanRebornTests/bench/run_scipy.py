#!/usr/bin/env python3
"""SciPy runner of the benchmark problems: `python3 run_scipy.py [DIR]`.

Reads every `*.json` in DIR (default `SciLeanRebornTests/bench/problems`), sorted by file name, and
prints one JSON line per problem; the schema and the output line are documented in `README.md`.
Only the standard library is imported at top level; scipy is imported inside the catalogue
entries. The catalogue is empty for now, so every problem is reported as `unsupported`.
"""
import json
import statistics
import sys
import time
from pathlib import Path

RUNNER = "scipy"
DEFAULT_DIR = "SciLeanRebornTests/bench/problems"
FIELDS = ("id", "entry", "function", "args", "config", "output", "reference", "tol", "repetitions")


def time_runs(repetitions, run, force):
    """One warm-up call, then `repetitions` timed calls of `run()`.

    `force(result)` is applied to every result before the clock is read (a cheap summary of the
    result, e.g. the root as a float). Returns `(median_s, min_s, last_result)`.
    """
    warm = run()
    force(warm)
    times = []
    last = warm
    for _ in range(repetitions):
        t0 = time.perf_counter()
        last = run()
        force(last)
        times.append(time.perf_counter() - t0)
    return statistics.median(times), min(times), last


# The runnable problems by (entry, function). Each entry takes the parsed problem and returns
# {"median_s", "min_s", "evals", "error"}; it imports scipy itself, e.g.
#   def roots_brent(p):
#       from scipy.optimize import brentq
#       ...
# Empty until the entry points are implemented (plan phases 1-4).
CATALOGUE = {}


def output_line(pid, status, repetitions=None, measurement=None, message=None):
    m = measurement or {}
    line = {
        "id": pid,
        "runner": RUNNER,
        "status": status,
        "median_s": m.get("median_s"),
        "min_s": m.get("min_s"),
        "evals": m.get("evals"),
        "error": m.get("error"),
        "repetitions": repetitions,
    }
    if message is not None:
        line["message"] = message
    return line


def run_file(path):
    """Run one problem file and return its output line."""
    try:
        problem = json.loads(path.read_text())
        missing = [k for k in FIELDS if k not in problem]
        if missing:
            raise ValueError("missing fields: " + ", ".join(missing))
    except (OSError, ValueError) as e:
        return output_line(path.stem, "error", message=str(e))
    key = (problem["entry"], problem["function"])
    if key not in CATALOGUE:
        return output_line(problem["id"], "unsupported", problem["repetitions"])
    try:
        m = CATALOGUE[key](problem)
        return output_line(problem["id"], "ok", problem["repetitions"], m)
    except Exception as e:  # report and go on with the next problem
        return output_line(problem["id"], "error", problem["repetitions"], message=str(e))


def main(argv):
    directory = Path(argv[1] if len(argv) > 1 else DEFAULT_DIR)
    if not directory.is_dir():
        print(f"run_scipy: {directory} is not a directory", file=sys.stderr)
        return 1
    for path in sorted(directory.glob("*.json"), key=lambda p: p.name):
        print(json.dumps(run_file(path)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
