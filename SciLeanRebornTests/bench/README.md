# Benchmarks

One problem per `comparison.json` row with `"bench": true` (see the Benchmarks section of
`COMPARISON.md`), defined once and run by every runner on the same machine with the same
tolerances. Accuracy is reported next to time.

* `problems/<id>.json`: the problem; a phase that implements a row adds its file.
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

## Catalogue

The functions are closed-form and the same in every runner. A problem is run by the runner whose
catalogue has its `(entry, function)` pair.

| id | entry | function | args | Lean | SciPy |
| --- | --- | --- | --- | --- | --- |
| `roots.bisection` | `Roots.bisection` | `cos_minus_x` | `a`, `b` | `Roots.bisection` | `optimize.bisect` |
| `roots.brent` | `Roots.brent` | `cos_minus_x` | `a`, `b` | `Roots.brent` | `optimize.brentq` |
| `roots.secant` | `Roots.secant` | `cos_minus_x` | `x0`, `x1` | `Roots.secant` | `optimize.newton` (no `fprime`, with `x1`) |
| `roots.newton` | `Roots.newton` | `cos_minus_x` | `x0` | `Roots.newton` with `fdf` | `optimize.newton` with `fprime` |
| `roots.system` | `Roots.newtonSystem` | `circle_line` | `x0` (array) | `Roots.newtonSystem` with `fjac` | `optimize.fsolve` with `fprime` |

* `cos_minus_x`: `f x = cos x - x`, `f' x = -sin x - 1`, root `0.7390851332151607`.
* `circle_line`: `F (x, y) = (x² + y² - 1, x - y)`, `DF = [[2x, 2y], [1, -1]]`, root
  `(1/√2, 1/√2)`; the error of a system is the max-norm of `x - reference`.
* Tolerances: `xtol`, `rtol` (and `ftol` if present) of `config` go to `Roots.Config`; SciPy gets
  `xtol`/`rtol` (`newton`: `tol := xtol`; `fsolve` has only a relative `xtol`, taken from `rtol`).
* `evals` is what each library counts: the Lean runner reports `Result.evals` (calls of `f`, of the
  combined `fdf` or of `fjac`); SciPy reports `function_calls` (`newton` with `fprime` counts `f`
  and `fprime` separately) or `nfev + njev` (`fsolve`), so the counts are not directly comparable
  for Newton and the system.
