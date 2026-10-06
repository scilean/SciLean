# Benchmarks

One problem per `comparison.json` row with `"bench": true` (see the Benchmarks section of
`COMPARISON.md`), defined once and run by every runner on the same machine with the same
tolerances. Accuracy is reported next to time.

* `problems/<id>.json`: the problem. Empty for now (`.gitkeep`); a phase that implements a row adds
  its file.
* `../Bench.lean`: the Lean runner, `lake exe scileanbench [DIR]`.
* `run_scipy.py`: the SciPy runner, `python3 run_scipy.py [DIR]`.

`DIR` defaults to `SciLeanRebornTests/bench/problems`. Each runner reads every `*.json` in `DIR`,
sorted by file name, and prints one JSON line per problem. With no problem files it prints nothing
and exits 0.

## Problem file

One file `<id>.json` per benchmark row id, e.g. `roots.brent.json`:

| field | meaning |
| --- | --- |
| `id` | the row id in `comparison.json`, e.g. `"roots.brent"` |
| `entry` | the SciLeanReborn entry point, e.g. `"Roots.brent"` |
| `function` | a name from the fixed closed-form catalogue shared by all runners, e.g. `"cos_minus_x"` |
| `args` | object: bracket, starting point, interval, … (`{"a": 0, "b": 1}`) |
| `config` | object of tolerances (`{"xtol": 1e-12, "rtol": 1e-12}`) |
| `output` | the result field compared with `reference`, e.g. `"x"` or `"value"` |
| `reference` | the accepted value: a number or an array of numbers |
| `tol` | the tolerance of the comparison with `reference` |
| `repetitions` | number of timed calls (after one warm-up call) |

All fields are required. The catalogue of functions is defined in each runner (the same function
in every language); a problem whose `entry`/`function` pair is not in a runner's catalogue is
`unsupported` there.

## Output line

```
{"id": "roots.brent", "runner": "scilean", "status": "ok", "median_s": 1.2e-6, "min_s": 1.1e-6,
 "evals": 9, "error": 3.1e-13, "repetitions": 20}
```

(one line per problem). `runner` is `scilean` or `scipy`. `status`:

* `ok`: ran; `median_s` and `min_s` are wall times in seconds of one call over `repetitions` timed
  calls after a warm-up call, `evals` the number of function evaluations, `error` the achieved
  error of `output` against `reference`.
* `unsupported`: the `entry`/`function` pair is not in this runner's catalogue; the measurements
  are `null`.
* `error`: the problem file is malformed or the run failed; the measurements are `null` and an
  extra `message` field says why (`repetitions` is `null` if the file could not be read).
