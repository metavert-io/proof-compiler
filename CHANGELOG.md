# Changelog

All notable changes to proof-compiler are listed here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [semantic versioning](https://semver.org/).

## [1.0.0] - 2026-12-10

First public release.

### Added

* **Intermediate form** (`proofcompiler/ir.py`): a finite claim as a structured CNF, with named variables, clause
  families with their meaning and the trust item that justifies them, declared symmetries, lazily written families,
  and the certificates of the lemmas a pipeline relies on.
* **Passes** (`proofcompiler/passes.py`, `autocount.py`): core re-solve, seed sweep, solver options, relaxation,
  lex-leader symmetry breaking and class normal forms, the problem classes' count re-encodings, automatic grouped
  counters (greedy or minimum clique cover, checked on every instance), certified lemmas (named or mined from the
  proof), and the granularity and images of lazy families. Every pass declares the trust level (L0-L4) of what it
  adds.
* **Lazy families** (`proofcompiler/lazy.py`): written by a counterexample-guided loop, with every written clause
  checked against the family's definition.
* **Scheduler** (`proofcompiler/scheduler.py`): named pipelines (`bench`), beam search over the pass menu (`search`),
  the Pareto table of total certificate size against trusted base, and `report` with corrupted-proof controls.
* **Checked backend** (`proofcompiler/backend.py`, `lrat.py`): CaDiCaL, lrat-trim and cake_lpr, with a result
  accepted only on cake_lpr's line `s VERIFIED UNSAT`, a solver cache, and the `selftest` controls.
* **Pass library** (`library/`): the measured history of every pass (`history`), ten failure signatures, and the
  measurements behind `BENCHMARKS.md`.
* **Lean kernel replay** of small certificates (`replay`, `lean/KernelLrat.lean`, Lean v4.33.1).
* **Problems**: the odd-level Steinhaus problem at L = 39 (MathOverflow 152722), the (5,3,3) cover of the Lean proof
  of Erdős Problem #609 for four colours, a pigeonhole toy, a Schur toy, and any DIMACS CNF file.
* Fast C readers for large binary LRAT proofs (`csrc/`), `scripts/install-tools.sh` (the pinned tool versions),
  tests with pinned encodings, a CI workflow, three runnable examples (a problem module, the Python API, a pass with
  a failure signature), and the documentation (`README.md`, `BENCHMARKS.md`, `docs/`).

[1.0.0]: https://github.com/metavert-io/proof-compiler/releases/tag/v1.0.0
