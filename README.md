# proof-compiler

An optimizing compiler for computer proofs of finite combinatorial claims.

<!-- TODO(release-day): add the Zenodo DOI badge once the DOI exists:
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.NNNNNNNN.svg)](https://doi.org/10.5281/zenodo.NNNNNNNN) -->
[![test](https://github.com/metavert-io/proof-compiler/actions/workflows/test.yml/badge.svg)](https://github.com/metavert-io/proof-compiler/actions/workflows/test.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

proof-compiler takes a finite claim stated as a SAT problem (unsatisfiable means the claim holds) and makes its
machine-checkable proof smaller. You state the claim once, as a structured specification: named variables, clause
families with their meanings, declared symmetries. Optimization passes rewrite it (symmetry breaking, count
re-encodings, core re-solves, certified lemmas, grouped counters, lazily written clause families), and every
intermediate form is compiled to an LRAT certificate that the verified checker
[cake_lpr](https://github.com/tanyongkiam/cake_lpr) must accept. Each pass declares what a reader must trust in
addition, so the compiler reports a front of certificate size against trusted base rather than a single number. A
pass library keeps the measured effect of every pass on every problem class, with failure signatures that skip
passes known to fail. Small certificates can be replayed in the Lean 4 kernel.

**Why it matters.** A SAT solver can refute a finite claim, and a verified checker can confirm the refutation, but
the certificate is often too large to publish, to re-check, or to replay in a proof assistant's kernel. How large it
is can depend far more on how the claim is encoded than on the solver's search (on the two real problems here,
re-encodings shrank it by up to 953x, while the solver's random seed changed it by less than 2x), and shrinking it by
hand means trying one encoding after another while keeping track of which shortcuts each one took. proof-compiler
makes that work repeatable: every candidate is checked by the same verified toolchain, every number comes with the
list of assumptions it rests on, and the measurements are kept for the next problem. On the problems here it took one
certificate from 426,222 hints to 447 (trusting a count encoding and four one-line counting families, each with a
written proof) and another from 96,262 to 67,642 (with nothing new to trust).

```
 specification (IR) --pass--> IR' --pass--> ... --lower--> DIMACS CNF --CaDiCaL--> LRAT --lrat-trim--> trimmed LRAT
   claim, clause families,     each pass adds trust items                                                 |
   symmetries, trust items     and lemma certificates                  cake_lpr: exact line `s VERIFIED UNSAT`
                                                                       (optional) Lean kernel replay of the proof
```

## Contents

- [Results](#results)
- [Install](#install)
- [Quick start](#quick-start)
- [Documentation](#documentation)
- [How it works](#how-it-works)
- [Repository map](#repository-map)
- [Where the passes came from](#where-the-passes-came-from)
- [Prior art and credit](#prior-art-and-credit)
- [Limitations](#limitations)
- [How to cite](#how-to-cite)
- [Licence](#licence)
- [Contributing](#contributing)
- [How this was made](#how-this-was-made)

## Results

Measured with the pinned tools, best of 12 solver seeds, every certificate accepted by cake_lpr and every baseline
and best certificate's corrupted copy rejected. Details, all intermediate pipelines and the controls:
[BENCHMARKS.md](BENCHMARKS.md).

| problem | baseline (LRAT hints) | best | what the best one trusts beyond cake_lpr | smaller by |
|---|---|---|---|---|
| odd-level Steinhaus problem at L = 39 ([MathOverflow 152722](https://mathoverflow.net/questions/152722)) | 426,222 | **447** | the count encoding and four one-line counting families (E1-E5: written proofs, L4) | **953x** |
| the same, with the fewest trusted items among the routes above 20x | 426,222 | 11,114 | the count encoding (L4) | 38x |
| Erdős Problem #609 for four colours: the finite claim of [its Lean proof](https://github.com/metavert-io/erdos-609-f4) that needs the largest certificate | 96,262 | **67,642** | nothing new: a subset of the clauses of a Lean-verified encoding (L1) | 1.42x |
| pigeonhole toy (9 pigeons, 8 holes, explicit counter) | 177,341 | **2** | a grouped counter, checked against the CNF's own exclusion clauses (L2) | - |
| Schur toy, S(3) = 13 (lazily written clauses) | 3,442 | **597** | lex-leader symmetry breaking for the colours (L4) | 5.8x |

The 447-hint Steinhaus certificate replays in the Lean kernel in about a second with 0.6 GB of memory; the 67,642-hint
Erdős #609 certificate in 35 s with 8.7 GB (the baseline: 78.5 s, 14.4 GB). On a larger case, our published
independent proof that 33 points in the plane force an angle of at least 9π/11 (Erdős Problem #504, a result first
proved by others), the automatic grouped counter re-certified the 17 pieces that hold almost all of its certificates
with 2.55 GB of proofs instead of 21.2 GB
([note, §5.2](https://github.com/metavert-io/erdos-504/blob/main/n33/note/erdos504-33points.md)); that encoder is not
part of this repository.

What the numbers do not say:

* **No new answers.** The answer 37 to the Steinhaus question was first established, with a Lean proof, by ethduke on
  Left to Solve ([pull request 131331](https://github.com/lefttosolve2/open-math-agents/pull/131331), merged
  2 December 2026); f(4) = 7 in Erdős #609 was first claimed and proved by ipezygj (13 November 2026). This
  repository compresses certificates of known results.
* **Trust moves.** The 953x rests on the count encoding and four counting families (E1-E5 in
  `proofcompiler/problems/steinhaus.py`), each a one-line argument that is written down but not machine-checked; the
  Lean replay proves only that the compiled CNF is unsatisfiable. The Pareto table exists so that this trade is
  visible.
* **It varies by problem.** The same passes gave 953x on one problem and 1.42x on the other; core re-solves always
  helped on one and mostly hurt on the other. Measure every time.
* **Certified lemmas mostly lose.** Of 14 lemmas certified and measured here, 2 were kept, each by a few per cent at
  most; in the study the passes came from, 12 of 13 lost. Re-encodings won.

## Install

Requirements: Python 3.9 or later (tested with 3.9, 3.12 and 3.15), git, make, a C and a C++ compiler, and an x86-64
or ARMv8 machine running Linux or macOS (cake_lpr ships as assembly for those two architectures). Optional:
python-sat (lazy families, the automatic count passes), networkx, scipy and numpy (the minimum clique cover), and
Lean 4 through [elan](https://github.com/leanprover/elan) (only for `replay`; `lean-toolchain` pins v4.33.1, which
elan downloads on first use; no Mathlib needed).

```
git clone https://github.com/metavert-io/proof-compiler
cd proof-compiler
scripts/install-tools.sh                     # builds CaDiCaL 3.1.0, lrat-trim and cake_lpr into tools/bin, then runs the selftest
bin/proof-compiler selftest                  # five 'ok' lines: good proofs VERIFIED, corrupted ones REJECTED
python3 -m unittest discover -s tests        # the test suite (about a minute; tests that need a missing package are skipped)
```

`scripts/install-tools.sh` clones the three tools at the commits the benchmarks used and builds them (about a minute);
`tools/` is not tracked by git. For the optional Python packages, a virtual environment in the checkout avoids
installing into the system Python (which many systems refuse):

```
python3 -m venv .venv && . .venv/bin/activate
pip install python-sat networkx scipy numpy
```

`bin/proof-compiler` runs `$PYTHON` (default `python3`, the environment's Python while it is activated); without
activating it, `PYTHON=.venv/bin/python bin/proof-compiler ...` does the same.

## Quick start

After installing, compile the Steinhaus problem along route D3 (a count re-encoding with four families of one-line
consequences):

```
$ bin/proof-compiler run steinhaus count:projection+cap+mono --seeds 3
  [count:projection+cap+mono] count:projection+cap+mono: 497197 -> 447 hints (x1112.30) {'model': 'projection+cap+mono', 'dropped': ['T1']}
[steinhaus] count:projection+cap+mono: total 447 hints (main 447 + certs 0), 332358 B raw / 1502 B additions, VERIFIED, trust L4x6
```

The first number is the specification solved as written (best of 3 seeds); the step replaced the bin encoding by a
count encoding, dropped the trust item it no longer needs (T1, the bin encoding) and added five (E1-E5), which with
T0 (only the odd levels 11-39 are imposed) makes the six L4 items of the last line. Then:

```
bin/proof-compiler bench steinhaus --only baseline,count-D3 --seeds 12   # under a minute: 426,222 -> 447, Pareto table
bin/proof-compiler replay steinhaus count-D3                             # Lean kernel replay of the 447-hint proof (needs elan; about 2 s)
bin/proof-compiler bench php --seeds 3                                   # pigeonhole toy (python-sat): greedy vs minimum grouping
bin/proof-compiler search erdos609-cover --depth 3 --beam 2 --seeds 12   # beam search over the pass menu (under a minute)
python3 examples/custom_problem.py                                       # a problem module of your own (van der Waerden)
bin/proof-compiler bench dimacs --build path=tests/fixtures/php54.cnf    # any CNF file: core re-solves, seed sweep, mined lemmas
```

The hint counts are exact for the ARMv8 build of the pinned tools (measured on Apple silicon); on x86-64, CaDiCaL
finds other proofs, checked the same way, so expect nearby but different numbers. Results go to `runs/` (ignored by
git).

## Documentation

| file | what it covers |
|---|---|
| [docs/USAGE.md](docs/USAGE.md) | every command, option and environment variable; step syntax; what is measured; the files a run writes; troubleshooting |
| [docs/EXAMPLES.md](docs/EXAMPLES.md) | worked examples with real output: reading a result and its trusted base, the Pareto table, the beam search, Lean replay, your own CNF, problem module, Python script, pass and failure signature |
| [docs/API.md](docs/API.md) | the Python modules, class by class and function by function, the records, the Lean checker and the C readers |
| [docs/EXTENDING.md](docs/EXTENDING.md) | how to add a problem, a pass or a failure signature, and the rules that keep results honest |
| [BENCHMARKS.md](BENCHMARKS.md) | every measured pipeline, the generalisation table, the controls, how to reproduce them |
| [CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md) | what changed in each version; how to build, test and contribute |

## How it works

**The intermediate form** (`proofcompiler/ir.py`). A `Problem` states a claim so that UNSAT means the claim holds:
variables with structured names, clauses tagged with the family they belong to, families with their meaning and the
trust item that justifies them, declared symmetries with the argument why they preserve the meaning, the trusted
base, the certificates of lemmas the passes used, and the parameters the problem class needs to rebuild encodings.
A family too large to write out can be *lazy*: lowering writes only the instances that models violate (CEGAR) and
checks every written clause against the family's definition.

**Passes** (`proofcompiler/passes.py`, `autocount.py`):

| step | kind | adds trust | what it does |
|---|---|---|---|
| `core` | relaxation | L0 | re-solves on the clauses the best proof used (a subset: nothing new to trust) |
| `seeds:N` | search | L0 | keeps the smallest verified proof over solver seeds 1..N |
| `symmetry:GROUP` / `symmetry:GROUP:nf` | symmetry | L4 (L1 where the class proved it in Lean) | lex-leader chains for a declared group, or the class's normal form; every generator is first checked to map the current clauses onto themselves |
| `count:MODEL` | re-encoding | L4 per lemma | the class's count model: replaces one-hot placements by counts, or adds count constraints, recording each soundness lemma |
| `count:amo-groups[-replace]`, `count:amo-min[-replace]` | re-encoding | L2 | groups a counter's inputs into cliques of the CNF's own exclusion clauses and counts groups (greedy, or a minimum clique cover by ILP); every in-group pair is checked against a clause of the CNF |
| `lemma:NAME`, `lemma:mined` | lemma | L3 | certifies lemma clauses separately (cake_lpr-checked, size counted) and keeps them only if main proof + certificate got smaller |
| `relax:FAMILY` | relaxation | L0 (removes trust) | drops whole families; rejected if the result is satisfiable |
| `lazy:N`, `lazysym:...` | search | L0 | how lazy families are written: instances per round, images under the group |

**Trust levels.** L0 nothing new; L1 verified once in Lean for the problem class; L2 validated per instance by an
independent check; L3 certified by the solver, with the certificate's size counted; L4 trusted, with a written
one-line proof in the output. A pipeline's trusted base is the union of its items; when a family disappears, its item
leaves the base unless something still rests on it (another family, or the certificate of a kept lemma).

**Scheduler** (`proofcompiler/scheduler.py`). Runs named pipelines (`bench`) or a beam search over the pass menu
(`search`); measures every step (all seeds, lrat-trim, cake_lpr, exact line); rejects a step whose result is not a
verified refutation; ranks pipelines in a Pareto table (A dominates B if A is no larger and trusts a subset of what
B trusts).

**Pass library** (`library/`). `signatures.json` holds failure signatures: "known to fail when ...", with a cheap
test, an action (skip or warn), the source and the evidence. The scheduler consults them before each pass. Every
measured pass application is appended to the history, and `history` summarizes it per pass and problem class;
`reference-history.jsonl` ships the measurements behind BENCHMARKS.md.

**Lean replay** (`proofcompiler/leanreplay.py`, `lean/KernelLrat.lean`). Packs the core clauses and the trimmed proof
into one Lean file after an LRAT checker with a soundness proof (no imports) and proves
`check core steps = true` by `decide +kernel`, then `unsat` from `check_sound`.

**Controls.** `selftest` checks that cake_lpr accepts a good proof and rejects a corrupted proof, a proof with one
hint changed and a proof checked against a satisfiable formula; cake_lpr exits 0 either way, so only the exact line
counts. `report` runs the corrupted-proof control on each problem's baseline and best proof. The SHA-256 of the main
encodings' CNFs (the Steinhaus specification, baseline and routes B, D2 and D3, the Erdős #609 cover, the pigeonhole
toy) is pinned by the tests.

## Repository map

| path | what |
|---|---|
| `bin/proof-compiler` | the command line |
| `proofcompiler/` | the compiler: `ir.py` (intermediate form), `passes.py`, `autocount.py`, `lazy.py`, `scheduler.py`, `backend.py`, `lrat.py`, `library.py`, `report.py`, `leanreplay.py`, `util.py`, `__main__.py` (command line) |
| `proofcompiler/problems/` | `steinhaus.py`, `erdos609_cover.py`, the toys `php.py` and `schur.py`, and `dimacs.py` (any CNF file) |
| `library/` | `signatures.json` (failure signatures) and `reference-history.jsonl` (the measurements behind BENCHMARKS.md) |
| `lean/KernelLrat.lean` | the kernel LRAT checker with its soundness proof; `lean-toolchain` pins its Lean version |
| `csrc/` | fast C readers for multi-gigabyte binary LRAT (statistics, core) |
| `data/` | the 32 graphs of the Erdős #609 cover |
| `examples/` | `custom_problem.py` (a problem module), `python_api.py` (the API without the command line), `custom_pass.py` (a pass and a failure signature) |
| `scripts/` | `install-tools.sh`; `check-public.sh` (the pre-publication check this repository runs before each push) |
| `tests/` | unit tests (no solver needed), pinned encodings, end-to-end tests with the tools, fixtures |
| `docs/` | usage guide, worked examples, API reference, extension guide |
| `.github/workflows/test.yml` | CI: builds the tools, runs the tests (with the Lean replay) and the examples |
| `BENCHMARKS.md`, `CHANGELOG.md`, `CONTRIBUTING.md` | measurements, versions, how to contribute |
| `LICENSE`, `NOTICE`, `THIRD-PARTY.md` | the MIT License, which covers everything in the repository; the copyright and licence summary; the external tools with their authors and licences |
| `CITATION.cff`, `.zenodo.json` | citation metadata |

## Where the passes came from

The moves the passes implement were first found in a study run by hand, before the compiler existed. On 30 November
2026 Claude, Codex (OpenAI) and Gemini (Google) were each given the structure of a 426,222-hint certificate for the
Steinhaus problem (which clause families its UNSAT core used, and where) and asked, blind, what to change; nearly
every proposal was turned into a CNF, solved, and checked by cake_lpr, and every total counted the certificates of
the lemmas it used. Within about an hour the certificate was 447 hints. The wins were not lemmas: all three proposed
breaking the same unbroken symmetry (18x), and the large factors came from re-encodings that make the counting
explicit: Gemini's prefix counts, Codex's projection and capacity clauses, Claude's lower capacities and the
completion of Gemini's monotone-difference family. Of thirteen experiments that certified a lemma as a separate
consequence, twelve lost on the total, because a counting statement over one-hot variables is a pigeonhole argument
and resolution pays exponentially for it (one two-line fact cost 24.7 million hints). Each counting family was also
tested against 81 real solutions at L = 37 during the study.

proof-compiler turns those moves into passes, records the failures as signatures, and measures them on other
problems: on the Erdős #609 cover they transferred only partly (core re-solves, and Codex's layer-pair counts, which
measured within its own forecast). The larger story of that proof, where the certificates went from 39.6 GB to about
1.5 MB, came from new lemmas, found by reading UNSAT cores with help from the same models and later proved in Lean,
which made it a different proof rather than a compressed one
([erdos-609-f4 note, §6](https://github.com/metavert-io/erdos-609-f4/blob/main/note/erdos609-f4.md)).

## Prior art and credit

Every ingredient of proof-compiler has prior art; the combination, as far as our searches (30 November 2026) show,
does not. We found no system that (a) minimizes the size of an independently checked UNSAT certificate, (b) takes
its passes from language models reading proof cores, and (c) makes every pass declare the trust it adds, so that
pipelines form a front of size against trusted base. The nearest neighbours optimize solve time and validate on
instances [7, 8, 24], or certify reformulations without searching for them [9, 10, 13]. What this repository offers
is a measured method and an honest negative result, not a new proof technique.

| system or paper | what it does | relation to proof-compiler |
|---|---|---|
| Savile Row, Conjure, MiniZinc; exploratory reformulation [1-3, 6] | compile constraint models through reformulation passes | the same architecture; they optimize solving, not certificate size, and keep no trust ledger |
| Proteus; learned encoding selection [4, 5] | pick solvers and SAT encodings | encoding choice, here by checked size |
| LLM reformulation loops [7, 8] | language models rewrite constraint models, the fastest is kept | the closest search loop; here every candidate is certified and judged by size |
| LeanCSP, RPX [9, 10] | certify reformulations (in Lean; with a MILP checker) | L1/L2 for rewrites; they do not search |
| VeriPB / CakePB proof logging [11-13] | certify symmetry and dominance breaking, PB-to-CNF translations, presolve | certified versions of passes this compiler trusts at L4 |
| DRAT and SR symmetry breaking [14, 19] | symmetry clauses checked inside clausal proofs | the same pass, certified |
| verified encodings and end-to-end chains [15-17, 19] | encodings proved in Lean; SAT results tied to theorems | L1 encodings; here only one class has one |
| bv_decide, lrat-catcher [18, 20] | LRAT into Lean through compiled code | replay; here kernel-only, at smaller scale |
| DRAT-trim, lrat-trim, shortest proofs [21-23] | trim proofs, extract cores, minimize proofs | backend passes; the 100-1,000x factors here came from re-encoding |
| FunSearch, AlphaEvolve [25, 26] | evolve programs against evaluators | propose-and-measure, here for refutations |
| LLM streamliners [24] | language models propose constraints that speed up solving | here soundness is required, not just speed |
| ProofOptimizer [27] | a trained model shortens Lean proofs | proof shortening, here of SAT certificates |
| DreamCoder, LEGO-Prover [28, 29] | libraries of abstractions or lemmas | the pass library; here failures are stored too |

Not claimed: the answers to the problems (see above); that 1.5 MB "compresses" 39.6 GB for Erdős #609; any first for
language-model reformulation, certified symmetry breaking, verified encodings or Lean import of LRAT; scale or
generality (four problem classes, count models written per class, pass effects that change sign); a new trust
taxonomy (the levels mirror verified compilers, per-instance checking, verified checking of solver certificates and
plain trust).

References (all opened on 30 November 2026):
1. P. Nightingale et al., Automatically improving constraint models in Savile Row, *Artificial Intelligence* (2017). https://eprints.whiterose.ac.uk/141511/
2. Ö. Akgün et al., Conjure (IJCAI 2023 journal track). https://www.ijcai.org/proceedings/2023/765
3. G. Leo, G. Tack, Multi-pass high-level presolving, IJCAI 2015. https://ijcai.org/proceedings/2015/55
4. B. Hurley et al., Proteus, CPAIOR 2014. https://arxiv.org/abs/1306.5606
5. F. Ulrich-Oltean, P. Nightingale, J. Walker, Learning to select SAT encodings for pseudo-Boolean and linear integer constraints, *Constraints* (2023). https://arxiv.org/abs/2307.09342
6. I. Miguel, A. Salamon, C. Stone, Towards exploratory reformulation of constraint models (2023). https://arxiv.org/abs/2311.11868
7. K. Michailidis, D. Tsouros, T. Dang, T. Guns, LLM-guided evolutionary search for constraint model reformulation (2026). https://arxiv.org/abs/2607.28268
8. F. Voboril, S. Szeider, Improving constraint models with LLM agents (2026). https://arxiv.org/abs/2608.08127
9. J. Manrique, S. Szeider, LeanCSP (2026). https://arxiv.org/abs/2607.28459
10. Bai et al., RPX: certifying agent-generated MILP reformulations at scale (2026). https://arxiv.org/abs/2611.15035
11. B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, Certified symmetry and dominance breaking for combinatorial optimisation, *JAIR* 77. https://arxiv.org/abs/2203.12275
12. S. Gocht, R. Martins, J. Nordström, A. Oertel, Certified CNF translations for pseudo-Boolean solving, SAT 2022. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2022.16
13. A. Hoen, A. Oertel, A. Gleixner, J. Nordström, Certifying MIP-based presolve reductions for 0-1 integer linear programs (2024). https://arxiv.org/abs/2401.09277
14. M. Heule, W. Hunt, N. Wetzler, Expressing symmetry breaking in DRAT proofs, CADE-25 (2015). https://cs.utexas.edu/~marijn/publications/sbp.pdf
15. C. Codel, J. Avigad, M. Heule, Verified encodings for SAT solvers, FMCAD 2023. https://par.nsf.gov/biblio/10470828
16. Trestle (verified CNF encodings in Lean). https://github.com/FormalSAT/trestle
17. B. Subercaseaux et al., Formal verification of the empty hexagon number, ITP 2024. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.35
18. Böving et al., Interactive bitvector reasoning using verified bit-blasting (bv_decide), OOPSLA 2025. https://theory.stanford.edu/~barrett/pubs/BBC+25-abstract.html
19. J. Gallicchio, C. Codel, J. Avigad, M. Heule, An end-to-end verification of Keller's conjecture, ITP 2026. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2026.26
20. S. Szeider, Streaming LRAT certificates into Lean theorems (lrat-catcher) (2026). https://arxiv.org/abs/2607.00815
21. N. Wetzler, M. Heule, W. Hunt, DRAT-trim, SAT 2014. https://www.cs.utexas.edu/~marijn/drat-trim/
22. F. Pollitt, M. Fleury, A. Biere, Faster LRAT checking than solving with CaDiCaL (lrat-trim), SAT 2023. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2023.21
23. Sidorov et al., How to discover short, shorter, and the shortest proofs of unsatisfiability (2024). https://arxiv.org/abs/2411.07955
24. F. Voboril, V. Peruvemba Ramaswamy, S. Szeider, Generating streamlining constraints with large language models, *JAIR* 84. https://arxiv.org/abs/2408.10268
25. B. Romera-Paredes et al., Mathematical discoveries from program search with large language models (FunSearch), *Nature* (2023). https://pmc.ncbi.nlm.nih.gov/articles/PMC10794145/
26. A. Novikov et al., AlphaEvolve (2025). https://arxiv.org/abs/2506.13131
27. Gu et al., ProofOptimizer (2025). https://arxiv.org/abs/2510.15700
28. K. Ellis et al., DreamCoder (2020). https://arxiv.org/abs/2006.08381
29. H. Wang et al., LEGO-Prover (2023). https://arxiv.org/abs/2310.00656
30. Y. K. Tan, M. Heule, M. Myreen, cake_lpr: verified propagation redundancy checking in CakeML, TACAS 2021. https://pmc.ncbi.nlm.nih.gov/articles/PMC7984575/

The tools this runs, with their authors and licences, are listed in [THIRD-PARTY.md](THIRD-PARTY.md): CaDiCaL (Armin
Biere and co-authors), lrat-trim (Armin Biere, Florian Pollitt), cake_lpr (Yong Kiam Tan, Marijn Heule, Magnus
Myreen and the CakeML developers [30]), PySAT, NetworkX, SciPy, NumPy and Lean 4. The problems: the odd-level
Steinhaus question was asked on MathOverflow (question 152722); Erdős Problem #609 is due to Erdős and Graham (1975);
the toys use Schur's theorem (1916), van der Waerden's theorem (1927) and the pigeonhole principle, whose resolution
proofs Haken (1985) showed to be exponentially long.

## Limitations

* Count models, normal forms and lemma candidates are written per problem class; the passes are generic. Count
  re-encodings exist for the Steinhaus and Erdős #609 classes; the automatic grouped counter works for any class
  that declares its cardinality constraints.
* The symmetry pass checks invariance syntactically, handles variable permutations that are involutions, and uses
  one variable order. A symmetry the encoding does not show syntactically (the totalizers of the #609 cover) is
  refused even when it is valid, and symmetries that negate variables (swapping two colours of a Boolean colouring)
  are not supported.
* L4 items are written arguments, not proofs. The Lean replay proves only that the compiled CNF is unsatisfiable;
  tying it to the claim needs Lean proofs of the trust items, which only the #609 class has (L1). Lex-leader
  soundness is cited, not proved in Lean.
* Certified lemmas are certified by resolution. Counting lemmas would need cutting-planes proof logging
  (VeriPB/CakePB [11-13]) to be cheap; that is not implemented.
* One Lean declaration replays about 10^5 hints on a desktop (the #609 cover: 67,642 hints, 8.7 GB); larger proofs
  need a segmented replay, which is not included.
* The beam search tries each step at most once per pipeline and the pass menu is small; it found the best Steinhaus
  route by itself, but the best #609 route here (two core re-solves) only through a named pipeline.
* The exact hint counts depend on the solver binary: CaDiCaL's search is deterministic for one build but not
  across CPU architectures, so the numbers here are exact for ARMv8, and an x86-64 build finds other proofs
  (checked the same way).
* It runs on Linux and macOS: the scripts need a Unix shell and `nice`, and cake_lpr builds for x86-64 and ARMv8
  only. It was developed and measured on macOS (Apple silicon); the CI workflow targets Ubuntu.

## How to cite

If you use proof-compiler or its measurements, please cite it (also in [CITATION.cff](CITATION.cff)):

<!-- TODO(release-day): add publisher = {Zenodo} and doi = {10.5281/zenodo.NNNNNNNN} once the DOI exists. -->
```bibtex
@software{radoff_proof_compiler_2026,
  author  = {Radoff, Jon},
  title   = {proof-compiler: an optimizing compiler for checkable proofs of finite combinatorial claims},
  year    = {2026},
  version = {1.0.0},
  url     = {https://github.com/metavert-io/proof-compiler}
}
```

In text: Jon Radoff, *proof-compiler: an optimizing compiler for checkable proofs of finite combinatorial claims*,
version 1.0.0 (2026), https://github.com/metavert-io/proof-compiler.

## Licence

Everything in this repository is licensed under the [MIT License](LICENSE), © 2026 Metavert LLC: the Python package
and the command line, the Lean file, the C readers, the scripts, the examples, the tests and their fixtures, the data,
the library files, the CI configuration and the documentation (this README, [BENCHMARKS.md](BENCHMARKS.md),
[CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md), [THIRD-PARTY.md](THIRD-PARTY.md) and everything in
[docs/](docs/)) alike. `lean/KernelLrat.lean` and `data/erdos609-cover-graphs.txt` come from the Lean proof of Erdős
Problem #609 for four colours, under the same licence and copyright ([NOTICE](NOTICE)).

There are no exceptions: the repository contains no third-party code or text, so no file in it is under another
licence. The programs it builds or uses (CaDiCaL, lrat-trim, cake_lpr, PySAT, NetworkX, SciPy, NumPy, Lean 4) are
separate projects under their own licences: `scripts/install-tools.sh` builds the first three into `tools/`, which is
not part of the repository, and you install the others yourself ([THIRD-PARTY.md](THIRD-PARTY.md)).

## Contributing

Issues and pull requests are welcome. [CONTRIBUTING.md](CONTRIBUTING.md) says how to build, test and run the checks
and what a change must keep true; [CHANGELOG.md](CHANGELOG.md) lists what changed in each version. Contributions are
accepted under the MIT License, like everything else here.

## How this was made

Jon Radoff directed an AI agent pipeline that built and measured this compiler. Claude Code (Anthropic) wrote the
compiler, the encoders, the tests and the documentation and ran the measurements. In the study the passes came
from, Claude, OpenAI's Codex and Google's Gemini proposed the moves, each blind to the others' answers. Jon Radoff
is responsible for the result. Please report errors as issues on this repository.
