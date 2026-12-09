# API reference

proof-compiler is a small Python package, `proofcompiler/`, plus a Lean file and two C programs. This page lists, module
by module, what each part provides, its main classes and functions with a line each, and how they fit together. The
command line ([USAGE.md](USAGE.md)) is a thin layer over these modules; [EXTENDING.md](EXTENDING.md) explains how to add
a problem or a pass, and [EXAMPLES.md](EXAMPLES.md) has worked examples, including
[`examples/python_api.py`](../examples/python_api.py), which uses the API without the command line.

* The core uses the Python standard library only (Python 3.9 or later). `proofcompiler.lazy` and the automatic count
  passes import python-sat; `count:amo-min*` also imports networkx, scipy and numpy. They are imported only when used.
* Import from a checkout: put the checkout on `sys.path` (as the examples do) or on `PYTHONPATH`; there is no
  installable package. Paths (`runs/`, `tools/bin`, `library/`) are resolved when `proofcompiler.util` is first
  imported, so set the `PROOF_COMPILER_*` environment variables before importing anything from the package.
* Names that start with an underscore are internal. Version: `proofcompiler.__version__` (`'1.0.0'`).

## Contents

- [How the pieces fit](#how-the-pieces-fit)
- [proofcompiler.ir: the intermediate form](#proofcompilerir-the-intermediate-form)
- [proofcompiler.passes: the passes](#proofcompilerpasses-the-passes)
- [proofcompiler.autocount: automatic grouped counters](#proofcompilerautocount-automatic-grouped-counters)
- [proofcompiler.lazy: lowering lazy families](#proofcompilerlazy-lowering-lazy-families)
- [proofcompiler.scheduler: pipelines, search, Pareto table](#proofcompilerscheduler-pipelines-search-pareto-table)
- [proofcompiler.backend: the checked SAT toolchain](#proofcompilerbackend-the-checked-sat-toolchain)
- [proofcompiler.lrat: reading LRAT proofs](#proofcompilerlrat-reading-lrat-proofs)
- [proofcompiler.library: measured history and failure signatures](#proofcompilerlibrary-measured-history-and-failure-signatures)
- [proofcompiler.report: the benchmark report](#proofcompilerreport-the-benchmark-report)
- [proofcompiler.leanreplay: Lean kernel replay](#proofcompilerleanreplay-lean-kernel-replay)
- [proofcompiler.util: paths, tools, hashing](#proofcompilerutil-paths-tools-hashing)
- [proofcompiler.\_\_main\_\_: the command line](#proofcompiler__main__-the-command-line)
- [Problem modules](#problem-modules)
- [Records](#records)
- [lean/KernelLrat.lean](#leankernellratlean)
- [csrc/: fast LRAT readers](#csrc-fast-lrat-readers)

## How the pieces fit

```
problem module .build(**params) ──> ir.Problem (the specification: variables, clause families, symmetries, trust)
        │
        ▼  scheduler.run_pipeline(problem, steps)  or  scheduler.search(problem, ctx)
   for each step 'name:arg':
        library.predict  ── a failure signature fires? skip (or warn)
        Pass.applies     ── precondition (problem class, lazy family, ...)
        Pass.run(P, args, ctx) ──> (Problem', info)          passes.py, autocount.py, the problem's adapters
        Context.solve(Problem'):
            lazy.materialise (lazy families, CEGAR) ──> Problem.lower ──> DIMACS CNF + .fam + .names
            backend.best_of_seeds ──> backend.solve per seed: CaDiCaL ──> lrat-trim ──> lrat / fast_stats ──> cake_lpr
        library.append(pass record)                          <runs>/history.jsonl
   scheduler.finish ──> pipeline record                     <runs>/<problem>/pipelines.jsonl
        │
        ▼
scheduler.pareto_table, report.report, leanreplay.replay (lean/KernelLrat.lean) read the records afterwards
```

A **step** is a string `name[:arg[:arg]]` (`passes.parse_step`). A **pipeline** is a list of steps applied in order to
the specification. Every step's result is solved with every seed and accepted only if cake_lpr prints the exact line
`s VERIFIED UNSAT`; a step whose result is not a verified refutation is rejected and the pipeline keeps its input.

## proofcompiler.ir: the intermediate form

A `Problem` states a finite claim so that **UNSAT means the claim holds**. It is plain Python data: lists of clauses
(DIMACS literals: non-zero ints) and records that say what each clause family means and what justifies it.

| name | what it is |
|---|---|
| `TRUST_LEVELS` | `{'L0': ..., 'L4': ...}`: the meaning of each trust level (L0 nothing new, L1 verified once in Lean for the class, L2 validated per instance, L3 certified by the solver and counted, L4 trusted with a written one-line proof) |
| `LEVEL_RANK` | `{'L0': 0, ..., 'L4': 4}`: higher is weaker |
| `TrustItem(id, level, statement, proof, origin, evidence='')` | something a reader must accept: an id such as `E1`, its level, the statement, a one-line proof (or the Lean theorem, or the check run), the pass or spec it came from, and evidence; `as_dict()` |
| `Family(name, meaning, kind='spec', origin='spec', trust=None, lazy=None, order_id=None)` | a clause family. `kind`: `spec` (the specification's encoding), `implied` (a consequence added by a pass), `lexleader` (symmetry-breaking chains), `normalform` (class-supplied WLOG clauses), `lemma` (certified consequence), `lazy` (instances written on demand). `trust` names the `TrustItem` that justifies the family; `lazy` holds a `LazyFamily` |
| `LazyFamily` | interface for a family too large to write out (subclass it): `separate(true_vars, limit)` returns up to `limit` instances violated by a model (the set of true variables); `is_instance(clause)` checks one written clause against the definition; `invariant_under(perm)` says whether a variable permutation maps the whole family onto itself; optional `size()` (number of instances or `None`), `image_maps(kind)` and `image(clause, g)` (for `lazysym`) |
| `Symmetry(name, generators, argument, order=None, prefix=None, normal_form=None, gen_names=None)` | a declared symmetry group: `generators` are dicts var -> var (unsigned permutations that map the claim to itself), `argument` says why; `order` is the variable order of lex-leader (default: index order), `prefix` (a set of variables) cuts each chain at the first moved variable outside it, `normal_form` names class-supplied WLOG clauses for `symmetry:NAME:nf` |
| `Problem(name, klass, claim)` | the IR itself (below) |

`Problem` attributes: `nv` (number of variables), `names` (var -> structured name, any tuple), `clauses` (list of
lists of ints, in a fixed order), `fam` (family index of each clause), `families`, `symmetries`, `trust` (the trusted
base: `TrustItem`s), `certs` (lemma certificates the problem relies on: dicts with `name`, `family`, `cnf`, `hints`,
`raw_bytes`, `add_bytes`, `verdict`, `trust_deps`, ...), `meta` (parameters; keys the compiler reads are listed in
[EXTENDING.md](EXTENDING.md#a-problem-module)), `lineage` (steps applied) and `notes` (what each step did, in words).

| method | what it does |
|---|---|
| `var(name=None)` | a new variable (returns its number); `name` is recorded in `names` |
| `family(name, meaning, **kw)` | the index of the family `name`, created with `Family(name, meaning, **kw)` if it does not exist yet |
| `add(clause, fam)` | append a clause tagged with family index `fam` |
| `add_trust(item)` / `drop_trust(ids)` | add (or replace, by id) a trust item / remove items by id |
| `copy()` | a copy whose lists and `meta` can be changed without touching the original (passes start from it) |
| `family_counts()` | `{family name: number of clauses}` |
| `kinds()` | the family kinds that have clauses |
| `has_lazy()` | whether a lazy family is still to be written |
| `trust_summary()` | the levels of the trusted base, weakest first, e.g. `'L4x3 L1x2'` |
| `weakest_level()` | the weakest level in the trusted base (`'L0'` if it is empty) |
| `lower(path, sidecars=True)` | write DIMACS (`p cnf NV NC`, one clause per line) and the sidecars `path.fam` (the family name of each clause, one per line) and `path.names` (`var name...` per line); lazy families must be written first |
| `summary()` | a dict: name, class, sizes, family counts, trust, lineage, certificates |

## proofcompiler.passes: the passes

| name | what it is |
|---|---|
| `Pass` | base class. Class attributes: `name` (the step name), `kind` (`relaxation`, `search`, `symmetry`, `reencode`, `lemma`), `trust_level` (the strongest level it may add), `classes` (problem classes, or `('*',)`), `needs_proof` (it solves its input first), `doc`. Methods: `applies(P, args)` returns `None` or the reason it does not apply; `run(P, args, ctx)` returns `(new Problem, info dict)` or raises `Skip` |
| `register(cls)` | class decorator: instantiates the pass and adds it to `REGISTRY` under `cls.name` |
| `REGISTRY` | `{step name: pass instance}` |
| `Skip` | exception: the pass does not apply here (the scheduler logs the reason and keeps the input) |
| `parse_step(step)` | `'symmetry:reflection:nf'` -> `('symmetry', ['reflection', 'nf'])` |
| `unused_trust(P, Q)` | trust items that justified only families `Q` no longer has, and that no certificate `Q` keeps was derived under |
| `keep_used_certs(Q)` | drop certificates whose lemma family no clause of `Q` uses any more |
| `is_involution(perm)` | whether a permutation (dict) is its own inverse |
| `lex_chain(P, perm, order, prefix, fam)` | add the lex-leader chain `x <=lex perm(x)` for an involution, with one auxiliary variable per step; returns the number of compared pairs |

The built-in passes (class name, then what `run` returns in `info`):

| step | class | kind | trust | what it does | `info` keys |
|---|---|---|---|---|---|
| `core` | `CoreResolve` | relaxation | L0 | solves the input and keeps only the input clauses the best proof used; declared symmetries are dropped (a subset is no longer invariant) and lazy families stop growing | `core_of`, `kept`, `of`, `trust_dropped` |
| `solver:OPT[:OPT]` | `SolverOptions` | search | L0 | passes `--OPT` to CaDiCaL for later solves | `opts` |
| `relax:FAM[+FAM]` | `Relax` | relaxation | L0 | drops whole families; their trust items leave the base when nothing else needs them | `dropped`, `clauses`, `trust_dropped` |
| `seeds[:N]` | `SeedSweep` | search | L0 | solve with seeds 1..N (default 12) from now on | `seeds` |
| `lazy[:N]` | `LazyGranularity` | search | L0 | lazy lowering writes up to N instances per family and round (default 12) | `cegar_limit` |
| `lazysym[:adjacent\|all]` | `LazyImages` | search | L0 | lazy lowering also writes the images of each instance | `cegar_images` |
| `symmetry:GROUP[:nf]` | `SymmetryBreak` | symmetry | L4 (the class's `LEX_LEVEL`) | lex-leader chains for a declared group, or the class's normal form; every generator (and every earlier one) is checked to map the clause set onto itself first | `mode`, `generators`, `pairs`, `clauses` |
| `count:MODEL` | `CountReencode` | reencode | L4 | the class's count model `MODEL` (`COUNT_MODELS`), or an automatic grouped counter (`amo-groups`, `amo-groups-replace`, `amo-min`, `amo-min-replace`, L2) | `model`, `dropped`; automatic: `groups`, `largest`, `singletons`, `replaced`, `fixed_false`, `fixed_true` |
| `lemma[:NAME\|mined[:K[:MAXLEN]]]` | `CertifiedLemma` | lemma | L3 | certifies lemma clauses separately and keeps them only if main proof + certificate is smaller; `mined` takes the K (8) most reused learned clauses of length at most MAXLEN (2) | `lemma`, `clauses`, `cert_hints`, `main_hints`, `before`, `kept`, `certs`, `rejected` |

## proofcompiler.autocount: automatic grouped counters

Used by `count:amo-groups[-replace]` and `count:amo-min[-replace]` for any class whose module declares
`cardinality_constraints(P)`. Needs python-sat (the totalizer); the `amo-min` variants also need networkx, scipy and
numpy.

| function | what it does |
|---|---|
| `conflict_graph(P, X)` | the exclusion graph of the counter inputs `X`: adjacency from binary clauses `(-a or -b)` of `P`, the set of such pairs, and the inputs fixed true or false by unit clauses |
| `clique_partition(X, adj, drop=())` | greedy partition of `X` into cliques of the exclusion graph, highest degree first |
| `ilp_partition(X, adj, pairs, drop=())` | a minimum clique cover (maximal cliques, then a set-cover ILP solved by SciPy's HiGHS), made a partition |
| `propose(P, X, k, replace_family=None, name='amo-groups', method='greedy')` | groups `X`, checks that the groups partition `X` and that every in-group pair has an exclusion clause in `P` (else `ValueError`), adds one indicator per group and "at least k of the indicators"; with `replace_family` the original counter family is removed. Returns `(Q, info)` with the trust item `C-<name>` (L2) in `Q` |

## proofcompiler.lazy: lowering lazy families

| function | what it does |
|---|---|
| `materialise(P, ctx=None, limit=None, max_rounds=200000)` | writes instances of every lazy family of `P`, in place: solve what is written (python-sat, not trusted), add instances a model violates (`LazyFamily.separate`), repeat until UNSAT; then check every written clause with `LazyFamily.is_instance`. Raises `RuntimeError` when the time budget runs out, when a model violates no instance (the claim would be false), or when a written clause is not an instance. Records rounds and instances in `P.meta['cegar']` |

Problem `meta` keys it reads: `cegar_limit` (instances per family and round, default 12), `cegar_images` (`adjacent` or
`all`), `cegar_budget_s` (default 300), `cegar_solver` (a python-sat solver name, default `cadical195`). A problem
module can supply its own `materialise(P, ctx)`.

## proofcompiler.scheduler: pipelines, search, Pareto table

| name | what it is |
|---|---|
| `PROBLEMS` / `KLASS_MODULES` | `{problem name: module path}` and `{problem class: module path}` for the problems the command line knows |
| `problem_module(name)` | import the module of a known problem (`SystemExit` with the known names otherwise) |
| `register_problem(name, module, klass=None)` | add a problem (an importable module path) and, with `klass`, its class adapters |
| `Context(problem, seeds=(1, 2, 3), jobs=6, workdir=None)` | where a problem's CNFs and proofs go (`<runs>/<problem>/` by default), the seeds to solve with and the number of solver processes at once (the command line passes `--jobs`, default 2) |
| `Context.klass_module(P)` | the module that holds the adapters of `P`'s class |
| `Context.lower(P)` | write `P`'s CNF (lazy families on a copy) as `cnf/<sha16>.cnf`; returns `(path, sha16, lowered problem)` |
| `Context.solve(P, label='')` | lower and solve with every seed (`P.meta['seeds']` if a `seeds:N` step set it); returns the best result (below) |
| `total_of(P, res)` | `(main hints + certificate hints, certificate hints)` of a verified result; `(None, ...)` otherwise |
| `apply_step(problem, P, prev, step, ctx, label, quiet=False, last=True)` | one step: signatures, precondition, pass, measurement, history record; returns `(P', result', log entry)` |
| `run_pipeline(problem, steps, label=None, ctx=None, build_args=None, quiet=False)` | build the specification with `build_args`, apply the steps, record and return the pipeline record |
| `candidate_steps(P, ctx)` | the pass menu `search` tries on a state |
| `search(problem, ctx, depth=3, beam=2, quiet=False, build_args=None)` | beam search over the menu; every state reached is measured and recorded as `auto:<steps>`; returns the records |
| `finish(...)` | build, append and print the pipeline record (used by the two functions above) |
| `pareto(records)` | mark each record with `dominated_by` (a record no larger that trusts a subset, one of the two strictly) |
| `latest_records(problem)` | the latest record of each pipeline label in `<runs>/<problem>/pipelines.jsonl` |
| `pareto_table(problem)` | the Markdown table `bench`, `search` and `pareto` print |

`Context.solve` returns the record of the best seed from `backend.solve` (fewest hints among VERIFIED results), plus
`cnf`, `seeds_tried`, `hints_median`, `solve_s_median`, `all_verdicts`, `cegar` and `_problem` (the lowered problem,
whose clause numbers the proof refers to).

## proofcompiler.backend: the checked SAT toolchain

Every solver process runs under `nice -n 10`. A certificate counts only on cake_lpr's exact line `s VERIFIED UNSAT`
(cake_lpr exits 0 when it rejects, too).

| name | what it is |
|---|---|
| `VERIFIED` | `'s VERIFIED UNSAT'` |
| `CACHE` | `<runs>/cache.jsonl`, one record per solve, keyed by (CNF SHA-256, seed, options) |
| `solve(cnf, out_prefix, seed=None, opts=(), timeout=None, check=True, use_cache=True, nclauses=None)` | CaDiCaL with `--lrat`, then lrat-trim, statistics and cake_lpr; returns a dict: `result` (`UNSAT`, `SAT`, `UNKNOWN`) and, for a refutation, `verdict` (`VERIFIED`, `REJECTED`, `TRIM-FAILED`, `UNCHECKED`), `hints`, `adds`, `lits`, `core`, `raw_bytes`, `add_bytes`, `proof` (the trimmed binary LRAT), `sha256`, `solve_s`, `trim_s`, `cake_s`, `cake_last`, ...; a SAT result carries `model` |
| `best_of_seeds(cnf, out_prefix, seeds, opts=(), jobs=6, check=True)` | `solve` with several seeds in parallel; returns `(best, all results)` |
| `cake_check(cnf, proof, timeout=3600)` | run cake_lpr; returns `(verdict, seconds, last output line)`, verdict `VERIFIED` only on the exact line |
| `cake_heap_mb(proof_bytes)` | the heap cake_lpr is given for a proof of that size |
| `fast_stats(nclauses, proof)` / `core_ids(nclauses, proof)` | proof statistics / the input clauses used as hints, with the C readers for proofs above 20 MB when they are built |
| `selftest(workdir=None)` | the five checker controls of `bin/proof-compiler selftest`; returns `[(control, outcome, ok)]` |
| `corrupted_control(cnf, proof, workdir)` | change one hint of a proof and check that cake_lpr rejects it; returns `(verdict, last line)` |

## proofcompiler.lrat: reading LRAT proofs

Reads binary LRAT (as CaDiCaL and lrat-trim write it: `a`/`d` bytes and varints, literal `l` -> `2|l| + (l<0)`) and
ASCII LRAT.

| function | what it does |
|---|---|
| `steps(path)` | yields `('a', id, lits, hints)` and `('d', ids)` for every step |
| `stats(cnf_clauses, path, want_core=False, want_learned=False)` | `adds`, `hints`, `lits`, `core` (input clauses used as hints), `raw_bytes`, `add_bytes`; with `want_core` the sorted `core_ids`, with `want_learned` `{id: (lits, uses)}` of the learned clauses |
| `additions_bytes(path)` | bytes of the addition steps only (deletions just free memory) |
| `corrupt_copy(src, dst)` | a copy of a binary proof with one hint changed to point at another clause (the control cake_lpr must reject) |

## proofcompiler.library: measured history and failure signatures

| name | what it is |
|---|---|
| `HISTORY` | `<runs>/history.jsonl`: one record per measured pass application and per finished pipeline, appended, never rewritten |
| `REFERENCE` | `library/reference-history.jsonl`: the measurements behind BENCHMARKS.md, shipped with the repository |
| `SIGFILE` / `SIGNATURES` | `library/signatures.json` / the loaded signatures (a list of dicts; loaded on import) |
| `TESTS` / `register_test(name, fn)` | signature tests by name; `fn(problem, args, params)` returns a reason string when the signature fires, else `None`. `args` is a dict: the step's arguments under `args`, plus `lemma_kind` (the candidate's `kind`) for `lemma:NAME` and `model` for `count:MODEL`; `params` is the signature's `params` |
| `load_signatures(path=SIGFILE)` | merge signatures from a JSON list file (records with ids already loaded are replaced); returns the number read |
| `predict(pass_name, P, args)` | the signatures that fire for this pass on this problem: `[(signature, reason)]` (a test that raises becomes a warning) |
| `append(rec)` | append a record to the history (adds `utc`) |
| `history(reference=True)` | all records, the shipped ones first |
| `summary(reference=True)` | per pass and problem class: `n`, `kept`, `median` and `best` ratio (after / before), problems (`bin/proof-compiler history`) |

A signature record: `id`, `pass`, `when` (in words), `test` (a registered test name), `params`, `action` (`skip`: the
step is not run and the skip is logged with the id; `warn`: it runs and the warning is recorded), optional `classes`,
`source` and `evidence`. The built-in tests:

| test | params | fires when |
|---|---|---|
| `lemma-kind` | `kinds` | the named lemma (`lemma:NAME`) is of one of these kinds (its `kind` in `lemma_candidates`) |
| `lineage-has` | `pass`, `min` | the problem's lineage already has `min` steps of that pass |
| `clauses-over` | `max` | the problem has more than `max` clauses |
| `has-families` | `families`, `models` | one of these families has clauses and the requested count model is one of `models` |
| `lazy-unbroken` | `min_size` | a lazy family of at least `min_size` instances (or of unknown size) is not written yet and no symmetry breaking has been added |

The shipped signatures (`bin/proof-compiler passes` lists them per pass):

| id | pass | action | when |
|---|---|---|---|
| `SIG-pigeonhole-lemma` | lemma | skip | the lemma is a counting statement over one-hot placement variables |
| `SIG-core-of-core` | core | warn | the problem is already the core of an earlier proof |
| `SIG-explicit-counters` | count | skip | a degree-sum or edge-count re-encoding (models `degsum`, `freeonly`, which this repository does not ship) on a `graph-frame` CNF whose counters are already totalizers |
| `SIG-mined-lemma-big-cnf` | lemma | warn | mined lemmas on a CNF above 300,000 clauses |
| `SIG-lazy-unbroken-{count,lazy,seeds,core,lemma,lazysym}` | each of those | skip | a large lazy family and no symmetry breaking yet |

## proofcompiler.report: the benchmark report

| function | what it does |
|---|---|
| `report(problem, controls=True)` | baseline (the module's `BASELINE`) against the best recorded pipeline: totals, bytes, trust, seed spread, Lean cost (measured if a replay was accepted, else estimated) and, with `controls`, a corrupted-proof control on both; writes `<runs>/report-<problem>.json` and returns the dict |
| `seed_spread(sha)` | min, median, max and seed-1 hints over the cached verified solves of one CNF |
| `replays()` | the latest accepted Lean replay of each proof, by proof path (failed replays are left out) |
| `lean_estimate(hints)` | an estimate of a kernel replay's time and memory from the measured cost per hint |

## proofcompiler.leanreplay: Lean kernel replay

| name | what it does |
|---|---|
| `KERNEL` | the path of `lean/KernelLrat.lean` |
| `build(cnf, proof, out)` | write a Lean file: `KernelLrat.lean`, then the core clauses and proof steps packed into hex chunks, then `theorem replay : check core steps = true := by decide +kernel` and `theorem unsat`. Raises `ValueError` on RAT steps. Returns `lean`, `core_clauses`, `steps`, `hints`, `width`, `bytes` |
| `replay(cnf, proof, workdir, tag)` | `build` into `workdir/Replay<tag>.lean`, compile it with `$PROOF_COMPILER_LEAN` (default `lean`, run in the checkout so elan reads `lean-toolchain`), and add `seconds`, `peak_rss_mb` (from `/usr/bin/time` where available), `ok` and `errors` |

The replay proves that the core clauses (a subset of the CNF) are unsatisfiable. It does not prove the pipeline's
trust items.

## proofcompiler.util: paths, tools, hashing

| name | what it is |
|---|---|
| `ROOT`, `PKG`, `LIBRARY`, `DATA`, `LEAN_DIR`, `FIXTURES` | the checkout and its folders |
| `RUNS` | `$PROOF_COMPILER_RUNS`, default `<checkout>/runs` |
| `TOOLS_BIN` | `$PROOF_COMPILER_BIN`, default `<checkout>/tools/bin` |
| `tool(name, required=True)` | the path of an external program: `TOOLS_BIN` first, then `PATH`; raises `ToolMissing` (a `RuntimeError`) when required and not found |
| `utc()` | the current UTC time, e.g. `2026-11-30T21:58:17Z` |
| `sha256(path, n=None)` | the SHA-256 of a file in hex (its first `n` digits with `n`) |
| `mkdir(p)` | `os.makedirs(p, exist_ok=True)`, returning `p` |
| `rel(path)` | a path relative to the checkout when it lies inside it |

## proofcompiler.\_\_main\_\_: the command line

`main(argv=None)` parses the arguments of `bin/proof-compiler` (or `python3 -m proofcompiler`) and returns the exit
code: 0 on success, 1 when `selftest` fails or a replay is not accepted, 2 when an external tool is missing (usage
errors also exit with 2; an unknown problem or a missing record stops with a message and exit code 1). The commands
are described in [USAGE.md](USAGE.md).

## Problem modules

A problem module (`proofcompiler/problems/*.py`, or any importable module registered with
`scheduler.register_problem`) defines `KLASS`, `build(**params) -> Problem` and `PIPELINES`, and optionally the class
adapters `BASELINE`, `COUNT_MODELS`, `normal_form`, `lemma_candidates`, `cardinality_constraints`, `LEX_LEVEL` and
`materialise`; [EXTENDING.md](EXTENDING.md#a-problem-module) describes each. `--build k=v,...` on the command line
becomes the keyword arguments of `build`.

| module (problem name) | class | `build` parameters | adapters | named pipelines |
|---|---|---|---|---|
| `steinhaus` (`steinhaus`) | `interval-placement` | `L=39`, `levels=None` (default: the odd levels 11..L) | symmetries `points`, `reflection` (normal form `reflection-top`, trust item T2); `COUNT_MODELS` `prefix` (route B), `projection`, `projection+cap` (route D2), `projection+cap+mono` (route D3), built by `count_prefix` and `count_projection`; lemma candidates `H1` (on the prefix encoding, certified by `h1_certificates`) and `C3-bins` (no certificate builder: the example the `SIG-pigeonhole-lemma` signature screens out); trust items `T0`, `T1`, `E1`-`E5` | 13 (`baseline` = `symmetry:reflection:nf`, `count-D3`, ...) |
| `erdos609_cover` (`erdos609-cover`) | `graph-frame` | `s3=3`, `emin=34`, `cover=data/erdos609-cover-graphs.txt`, `w3=False` | `LEX_LEVEL = 'L1'`; trust items `G-enc`, `G-nf` (Lean theorems of the Erdős #609 proof); symmetry `layers`; `COUNT_MODELS` `layercap` (`layercap(P0, D=5)`, trust item `C-layercap`) | 9 (`baseline` = no steps, `core+core`, ...) |
| `php` (`php`) | `pigeonhole` | `holes=8`, `pigeons=None` (holes + 1) | `atleast(P, lits, k, fam)` (a totalizer), `cardinality_constraints`; symmetries `holes`, `pigeons`; trust item `PHP-enc` | 8 (`spec`, `amo-min-replace`, ...) |
| `schur` (`schur`) | `sum-free-colouring` | `n=14`, `k=3` | the lazy family `SumFree` (a `LazyFamily`); symmetry `colours`; trust item `S-enc` | 6 (`spec`, `lex-colours`, ...) |
| `dimacs` (`dimacs`) | `dimacs` | `path` (required) | `read_dimacs(path)`; the whole file is one family with trust item `IN` (L4) | 5 (`spec`, `core`, ...) |

`bin/proof-compiler problems` prints the pipelines of each module; the encodings and their trust items are described
in [BENCHMARKS.md](../BENCHMARKS.md) and in each module's docstring.

## Records

**Pipeline record** (`<runs>/<problem>/pipelines.jsonl` and the history; returned by `run_pipeline`): `kind`
(`'pipeline'`), `problem`, `klass`, `pipeline` (the label), `steps`, `lineage` (steps that were applied), `hints`,
`cert_hints`, `total`, `raw_bytes`, `add_bytes`, `cert_raw_bytes`, `cert_add_bytes`, `solve_s`, `cake_s`, `verdict`,
`seed`, `seeds`, `hints_median`, `cnf`, `cnf_sha256`, `proof`, `clauses`, `vars`, `cegar`, `trust` (the trusted base
as dicts), `trust_summary`, `weakest`, `certs`, `notes`, `log` (one entry per step: `before`, `after`, `info`,
`trust_added`, or `skipped` with the reason), `wall_s`, `utc`.

**Pass record** (the history): `kind` (`'pass'`), `problem`, `klass`, `pipeline`, `step`, `pass`, `args`, `before`,
`after`, `cert_hints`, `ratio` (after / before), `kept`, `info`, `trust_added`, `warnings` (signature ids), `clauses`,
`vars`, `verdict`, `seeds`, `utc`. A step that did not run has `skipped_by` (a signature id, `precondition`,
`lowering` or `unverified`), `reason` and `ratio: null`.

**Solver cache record** (`<runs>/cache.jsonl`): `key`, `cnf`, `sha256`, `seed`, `opts`, `result`, `solve_s`,
`clauses`, `utc` and, for a refutation, `trim_s`, `adds`, `hints`, `lits`, `core`, `raw_bytes`, `add_bytes`, `proof`,
`verdict`, `cake_s`, `cake_last`.

**Report** (`<runs>/report-<problem>.json`) and **replays** (`<runs>/lean/replays.jsonl`): see `report.report` and
`leanreplay.replay` above.

## lean/KernelLrat.lean

An LRAT (RUP) checker that the Lean kernel evaluates, with its soundness proof, in the namespace `KernelLrat`. It has
no imports: `lean lean/KernelLrat.lean`, run in the checkout, checks it with Lean v4.33.1 (`lean-toolchain`) and the
core library only. Literals are natural numbers (`2v` is the variable `v`, `2v + 1` its negation).

| declaration | what it is |
|---|---|
| `litVal`, `ClauseSat` | the value of a literal under an assignment `τ : Nat → Bool`; a clause is satisfied when one literal is true |
| `Tr`, `Tr.get`, `Tr.ins` | the clause database: a binary trie keyed by clause identifiers |
| `rup` | unit propagation along a step's hints, with the false literals as a bitmask |
| `check core steps` | the checker: loads the core clauses (`i, k, l1 .. lk`), runs the proof steps (`i, k, l1 .. lk, m, h1 .. hm`), `true` once the empty clause is derived |
| `coreClauses core` | the clauses the core data describe |
| `check_sound` | if `check core steps = true`, no assignment satisfies all of `coreClauses core` |
| `checkG` / `checkG_sound` | core clauses produced by a generator `g` from codes |
| `checkI` / `checkI_sound` | the same with implicit clause identifiers and one-number codes |
| `checkR` / `checkR_sound` | the same, translating the generator's variable numbers to the solver's through a list of names |
| `checkRS` / `checkRS_sound` | `checkR` with strict tries (no deep pending insertions in the kernel) |
| `unpackC w per n cs` | unpack `n` fields of `w` bits from chunks of `per` fields (how `replay` stores its data) |

`replay` uses `check`, `check_sound` and `unpackC`. The soundness theorems depend only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## csrc/: fast LRAT readers

Two C programs for multi-gigabyte binary LRAT proofs, built into `tools/bin` by `scripts/install-tools.sh` (or
`make -C csrc`). The Python reader is used when they are missing or the proof is below 20 MB.

| program | usage | output |
|---|---|---|
| `lratstat` | `lratstat NCLAUSES PROOF.lrat` | one JSON line: `adds`, `hints`, `lits`, `deleted_ids`, `add_bytes`, `raw_bytes`, `core` |
| `lratcore` | `lratcore NCLAUSES PROOF.lrat` | one line per input clause used as a hint: `clause_id <TAB> uses` |
