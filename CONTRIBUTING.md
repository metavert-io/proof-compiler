# Contributing to proof-compiler

Issues and pull requests are welcome: bug reports, problem modules, passes, failure signatures backed by
measurements, benchmark results on other machines, and corrections to the documentation. For a large change, please
open an issue first so we can agree on the approach.

## Build and test

```
scripts/install-tools.sh                         # CaDiCaL, lrat-trim, cake_lpr and the C readers, into tools/bin
python3 -m venv .venv && . .venv/bin/activate    # optional: for the passes that need python-sat and SciPy
pip install python-sat networkx scipy numpy
bin/proof-compiler selftest                      # five 'ok' lines
python3 -m unittest discover -s tests            # about a minute; tests that need a missing package are skipped
PROOF_COMPILER_TEST_LEAN=1 python3 -m unittest discover -s tests   # also the Lean replay test (needs elan)
```

The CI workflow (`.github/workflows/test.yml`) does the same on Ubuntu, with the Lean test and the examples.

## What a change must keep true

* The tests pass and `bin/proof-compiler selftest` prints five `ok` lines.
* A result counts only on cake_lpr's exact line `s VERIFIED UNSAT`; never gate on its exit code (it exits 0 when it
  rejects, too).
* The encoders are pinned: `tests/test_encodings.py` checks the SHA-256 of seven lowered CNFs (the Steinhaus
  specification, baseline and routes B, D2 and D3, the Erdős #609 cover and the pigeonhole toy). If you change an
  encoder on purpose, update its pin and every number in `BENCHMARKS.md` that rests on it, and say so in the pull
  request.
* A new pass returns a new `Problem` (start from `P.copy()`), tags every clause it adds with a family whose `trust`
  names a `TrustItem`, and declares the trust level of what it adds ([docs/EXTENDING.md](docs/EXTENDING.md)). Add a
  test that checks it on small cases by brute force, as `tests/test_passes.py` does.
* A new failure signature cites its source and its evidence (a measurement). When the evidence is mixed, prefer
  `warn` to `skip`.
* New benchmark numbers name the machine and the tool versions: CaDiCaL finds different proofs on different CPU
  architectures.

## Style

* Python 3.9 or later; the standard library only in the core (optional packages are imported where they are used);
  lines up to 120 characters; a docstring for every module and for every function other modules call.
* Records keep UTC times.
* Documentation in plain words. Say what every result trusts, and claim nothing that was not measured or proved.

`scripts/check-public.sh` is the check the maintainers run before they push (personal data, private terms, author
emails, secrets); contributors do not need to run it.

## Licence

Everything in this repository, code and documentation alike, is under the MIT License ([LICENSE](LICENSE)). By
contributing, you agree that your contributions are licensed under it too.
