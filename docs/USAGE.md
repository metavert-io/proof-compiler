# Using proof-compiler

Everything runs from a checkout: `bin/proof-compiler COMMAND ...`, or `python3 -m proofcompiler COMMAND ...` with the
checkout on `PYTHONPATH` (from the checkout: `PYTHONPATH=. python3 -m proofcompiler problems`). Run
`bin/proof-compiler --help` for the list of commands. [EXAMPLES.md](EXAMPLES.md) walks through them with real output;
[API.md](API.md) describes the Python modules behind them.

- [Setup](#setup)
- [Commands](#commands)
- [What gets measured](#what-gets-measured)
- [Files under the runs folder](#files-under-the-runs-folder)
- [Lean replay](#lean-replay)
- [Troubleshooting](#troubleshooting)

## Setup

| need | for | how |
|---|---|---|
| Python 3.9 or later | everything | standard library only for the core |
| git, make, a C and a C++ compiler | building the tools | x86-64 or ARMv8 (cake_lpr ships as assembly for those two) |
| CaDiCaL, lrat-trim, cake_lpr | solving and checking | `scripts/install-tools.sh` builds the pinned versions into `tools/bin` |
| python-sat | lazy families (CEGAR lowering), the automatic count passes | `pip install python-sat` |
| networkx, scipy, numpy | `count:amo-min*` (minimum clique cover by ILP) | `pip install networkx scipy numpy` |
| Lean 4 (elan) | `replay` only | [elan](https://github.com/leanprover/elan); `lean-toolchain` pins v4.33.1, which elan downloads on first use; no Mathlib |

Many systems refuse `pip install` into the system Python; a virtual environment in the checkout works everywhere:

```
python3 -m venv .venv && . .venv/bin/activate
pip install python-sat networkx scipy numpy
```

`bin/proof-compiler` runs `$PYTHON` (default `python3`, which is the environment's Python while it is activated). To
use that Python without activating it: `PYTHON=.venv/bin/python bin/proof-compiler bench php --seeds 3`.

`scripts/install-tools.sh` clones the three tools into `tools/src`, checks out the pinned commits (and checks
cake_lpr's sources against their SHA-256 list), builds them, builds the C readers in `csrc/`, and runs `selftest`.
Re-running it skips tools that are already built; delete `tools/bin/<tool>` to rebuild one. It reads `JOBS` (parallel
make jobs, default 2) and `CADICAL_REPO`, `LRAT_TRIM_REPO`, `CAKE_LPR_REPO` (other clone URLs, such as local mirrors;
the pinned commits are checked either way).

Environment variables of the compiler (all optional; set them before the command):

| variable | default | meaning |
|---|---|---|
| `PROOF_COMPILER_BIN` | `tools/bin` | folder with `cadical`, `lrat-trim`, `cake_lpr`, `lratstat`, `lratcore`; tools not found there are looked up on `PATH` |
| `PROOF_COMPILER_RUNS` | `runs/` | where CNFs, proofs, the result cache, run records and the measured history go |
| `PROOF_COMPILER_LEAN` | `lean` | the command `replay` uses to compile a Lean file (run in the checkout, so elan reads `lean-toolchain`) |
| `PYTHON` | `python3` | the interpreter `bin/proof-compiler` uses |

`bin/proof-compiler tools` prints where each tool was found. `bin/proof-compiler selftest` must print five `ok`
lines before any result is worth anything: the archived PHP(5,4) proof is VERIFIED, its corrupted copy is
REJECTED, a fresh CaDiCaL -> lrat-trim -> cake_lpr run is VERIFIED, and the fresh proof with one hint changed, or
checked against the satisfiable PHP(4,4), is REJECTED.

## Commands

| command | what it does |
|---|---|
| `selftest` | the checker controls above |
| `tools` | where the external tools and the runs folder are |
| `problems` | the problems this checkout knows, with their named pipelines |
| `passes` | the pass library: kind, trust level, classes, failure signatures, description |
| `run PROBLEM STEP[,STEP...]` | one pipeline; `--label` names it in the records (default: the steps) |
| `bench PROBLEM [--only a,b]` | the problem's named pipelines (`PIPELINES` in its module), then the Pareto table |
| `search PROBLEM [--depth 3] [--beam 2]` | beam search over the pass menu (below); records every state it measures as `auto:<steps>` |
| `pareto PROBLEM` | the Pareto table from the recorded runs (latest run of each pipeline) |
| `report PROBLEM` | baseline vs best pipeline, seed spread, a corrupted-proof control on both, Lean cost (JSON) |
| `replay PROBLEM PIPELINE` | Lean kernel replay of that pipeline's recorded proof |
| `history [--local]` | per pass and problem class: runs measured, kept, median and best ratio (after / before) |
| `lower PROBLEM OUT.cnf [STEP,...]` | write the CNF a pipeline produces, with `.fam` and `.names` sidecars |

Options: `--seeds N` (solve with CaDiCaL seeds 1..N and keep the smallest verified proof; default 3), `--jobs N`
(solver processes at once; default 2), `--build k=v,...` (problem parameters, e.g. `--build holes=9` for `php`; the
parameters of each problem are listed in [API.md](API.md#problem-modules)), `--label NAME` (`run` only).

Records are kept per problem name and pipeline label, not per `--build` parameters, and `pareto`, `report` and
`replay` use the latest record of each label. When you change the parameters, give the runs a label of their own or
a runs folder of their own:

```
bin/proof-compiler run php core --build holes=6 --label holes6-core
PROOF_COMPILER_RUNS=runs/holes6 bin/proof-compiler bench php --build holes=6
```

The same holds for `dimacs`: give each CNF file its own runs folder.

### Step syntax

A pipeline is a comma-separated list of steps `name[:arg[:arg]]`:

| step | pass | example |
|---|---|---|
| `core` | re-solve on the proof's own core | `core` |
| `seeds:N` | seed sweep | `seeds:12` |
| `solver:OPT` | CaDiCaL option for the solve | `solver:unsat` |
| `symmetry:GROUP[:nf]` | lex-leader for a declared group, or the class's normal form (`nf`) | `symmetry:points`, `symmetry:reflection:nf` |
| `count:MODEL` | count re-encoding or count constraints from the class | `count:projection+cap+mono`, `count:layercap` |
| `count:amo-groups[-replace]`, `count:amo-min[-replace]` | automatic grouped counter (greedy, or minimum clique cover) | `count:amo-min-replace` |
| `lemma:NAME` / `lemma:mined[:k[:maxlen]]` | certified lemma from the class, or mined from the proof | `lemma:H1`, `lemma:mined:8:2` |
| `relax:FAMILY[+FAMILY]` | drop whole clause families | `relax:sup` |
| `lazy:N`, `lazysym:adjacent\|all` | lowering of lazy families: instances per round, images under the group | `lazy:200` |

`run`, `bench` and `search` print what each step did; a step that does not apply, or whose pass name is not known, is
reported and skipped (the pipeline goes on with its input). A pass that rejects its own change (a lemma that does not
pay) keeps its input.

### The pass menu of `search`

From the specification, `search` tries on each of the `beam` best states (by total hints): `core`, every declared
symmetry, every count model of the class (once per pipeline), the lazy granularities (`lazy:50|200|1000`,
`lazysym:adjacent|all`) when there is a lazy family, `lemma:mined` and the class's named lemmas; it never repeats a
step within a pipeline, skips duplicate CNFs, and stops after `depth` steps.

## What gets measured

Every step is lowered to DIMACS, solved with every seed, trimmed by lrat-trim and checked by cake_lpr. A result
counts only on cake_lpr's exact line `s VERIFIED UNSAT` (cake_lpr exits 0 when it rejects too). The measures:

* **hints**: the LRAT hint count of the trimmed proof, the main measure (kernel replay cost grows with it);
* **total**: hints of the main proof plus the hints of every lemma certificate the pipeline relies on;
* **MB raw**: the trimmed binary LRAT as written; **MB additions**: without deletion lines (deletions only free
  memory, and they dominate when the CNF is large and the proof small);
* **trusted base**: the trust items a reader must accept beyond cake_lpr's verdicts, each with a level:

| level | meaning |
|---|---|
| L0 | no new trust: a subset of the clauses, a search choice |
| L1 | verified once in Lean for the problem class |
| L2 | validated per instance, by an independent check run on this instance |
| L3 | certified by the solver: the lemma's certificate is cake_lpr-checked and its size counted in the total |
| L4 | trusted, with a written one-line proof recorded in the output |

The Pareto table marks a pipeline as dominated when another one is no larger and trusts a subset of what it trusts
(one of the two strictly).

## Files under the runs folder

| path | contents |
|---|---|
| `<problem>/cnf/<sha16>.cnf` (+ `.fam`, `.names`) | every lowered CNF, named by the first 16 hex digits of its SHA-256 |
| `<problem>/proofs/` | trimmed proofs (`<sha16>.s<seed>.trim.lrat`, binary LRAT) |
| `<problem>/lemma-<name>-<sha12>/` | the certificate CNFs of a lemma and their trimmed proofs |
| `<problem>/pipelines.jsonl` | one record per finished pipeline: steps, totals, bytes, times, trusted base, notes, per-step log |
| `cache.jsonl` | the solver cache, keyed by (CNF SHA-256, seed, options) |
| `history.jsonl` | one record per measured pass application (before, after, ratio, kept, trust added, signature warnings) |
| `report-<problem>.json` | the output of `report` |
| `lean/Replay*.lean`, `lean/replays.jsonl` | generated replay files and their measurements |

The fields of each record are listed in [API.md](API.md#records). The repository ships the measurements behind
BENCHMARKS.md as `library/reference-history.jsonl`; `history` reads it together with your own `history.jsonl`
(`--local` for yours only). Delete the runs folder to start afresh.

## Lean replay

`replay PROBLEM PIPELINE` writes `lean/KernelLrat.lean` (an LRAT checker with a soundness proof, no imports)
followed by the core clauses and proof steps of the recorded proof, packed into hexadecimal chunks, and the theorems

```lean
theorem replay : check core steps = true := by decide +kernel
theorem unsat (τ : Nat → Bool) : ¬ ∀ c ∈ coreClauses core, ClauseSat τ c := check_sound core steps replay τ
```

then compiles it and records the time and peak memory. It proves that the core clauses are unsatisfiable; tying
them to the claim is the job of the pipeline's trust items, which the replay does not touch. RAT steps are not
supported (CaDiCaL's LRAT output has none). Expect roughly 0.5-1 ms and 0.1-0.16 MB of memory per hint; one Lean
process handles about 10^5 hints on a desktop.

## Troubleshooting

| what you see | what to do |
|---|---|
| `error: cadical not found in .../tools/bin or on PATH: run scripts/install-tools.sh (or set PROOF_COMPILER_BIN)` | build the tools with `scripts/install-tools.sh`, or point `PROOF_COMPILER_BIN` at a folder that has them |
| `error: externally-managed-environment` from `pip install` | install the optional packages in a virtual environment ([Setup](#setup)) |
| `ModuleNotFoundError: No module named 'pysat'` (the Schur toy, any lazy family, `examples/python_api.py`) | install python-sat in the Python that `bin/proof-compiler` runs (`$PYTHON`, default `python3`) |
| a `count:amo-*` step is reported `not applied (... need python-sat ...)` | the same; `count:amo-min*` also needs networkx, scipy and numpy |
| `no verified run of pipeline 'NAME' recorded for PROBLEM` from `replay` | run that pipeline first (`bench PROBLEM --only NAME`, or `run` with `--label NAME`) |
| `replay` prints `"ok": false` (with an empty `errors` list when the Lean command could not be started) | check that `lean --version`, run in the checkout, prints v4.33.1: install elan, or set `PROOF_COMPILER_LEAN` to a Lean v4.33.1 command |
| other hint counts than in the documentation | expected on x86-64 (CaDiCaL finds other proofs there) and with other seeds or tool versions; every proof is still checked by cake_lpr |
