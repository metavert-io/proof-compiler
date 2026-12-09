# Worked examples

Each example is a few commands to paste into a shell at the root of a checkout, after the install steps of the
[README](../README.md#install). Examples 6 and 9 need the optional Python packages (python-sat, networkx, scipy,
numpy) and example 5 needs Lean through elan; everything else needs only the tools that `scripts/install-tools.sh`
builds.

The output shown is from an Apple-silicon Mac with the pinned tools, run in this order from a fresh checkout; long
paths are shortened to `/path/to/proof-compiler`. On x86-64 the hint counts differ (CaDiCaL finds other proofs there,
checked the same way). Tables list every pipeline recorded for a problem so far, so yours may have more rows if you
ran other commands first; delete `runs/` to start afresh.

1. [Check the toolchain](#1-check-the-toolchain)
2. [Compile a claim and read what it trusts](#2-compile-a-claim-and-read-what-it-trusts)
3. [Compare routes: the Pareto table](#3-compare-routes-the-pareto-table)
4. [Let the beam search find a route](#4-let-the-beam-search-find-a-route)
5. [Replay a certificate in the Lean kernel](#5-replay-a-certificate-in-the-lean-kernel)
6. [Why the grouping matters: the pigeonhole toy](#6-why-the-grouping-matters-the-pigeonhole-toy)
7. [A CNF file of your own](#7-a-cnf-file-of-your-own)
8. [A problem module of your own](#8-a-problem-module-of-your-own)
9. [The Python API](#9-the-python-api)
10. [A pass and a failure signature of your own](#10-a-pass-and-a-failure-signature-of-your-own)
11. [What the library has measured](#11-what-the-library-has-measured)

## 1. Check the toolchain

```
bin/proof-compiler tools
bin/proof-compiler selftest
```

```
cadical    /path/to/proof-compiler/tools/bin/cadical
lrat-trim  /path/to/proof-compiler/tools/bin/lrat-trim
cake_lpr   /path/to/proof-compiler/tools/bin/cake_lpr
lratstat   /path/to/proof-compiler/tools/bin/lratstat
lratcore   /path/to/proof-compiler/tools/bin/lratcore
runs       /path/to/proof-compiler/runs
ok   PHP(5,4) archived trimmed proof: VERIFIED
ok   PHP(5,4) archived corrupted proof: REJECTED (c Checking failed at line: 0. Reason: clause index has no reduction sequence: 1)
ok   PHP(5,4) fresh CaDiCaL -> lrat-trim -> cake_lpr: VERIFIED
ok   fresh proof with one hint changed: REJECTED (c Checking failed at line: 0. Reason: clause not empty or singleton after reduction)
ok   fresh PHP(5,4) proof against satisfiable PHP(4,4): REJECTED (c Checking failed at line: 0. Reason: clause not empty or singleton after reduction)
```

Every VERIFIED in the other examples rests on these five lines. cake_lpr exits with status 0 whether it accepts a
proof or not, so proof-compiler reads its output and accepts only the exact line `s VERIFIED UNSAT`; the selftest
shows, on your machine, two good proofs (an archived one and a fresh one) accepted and three bad ones (a corrupted
file, a proof with one hint changed, a proof checked against a satisfiable formula) rejected.

## 2. Compile a claim and read what it trusts

The Steinhaus problem asks for points x_1..x_39 in [0, 1) such that, for every odd n from 11 to 39, the first n points
lie in distinct bins [k/n, (k+1)/n); the CNF is unsatisfiable, so no such points exist. Compile it along route D3:

```
bin/proof-compiler run steinhaus count:projection+cap+mono --seeds 3
```

```
  [count:projection+cap+mono] count:projection+cap+mono: 497197 -> 447 hints (x1112.30) {'model': 'projection+cap+mono', 'dropped': ['T1']}
[steinhaus] count:projection+cap+mono: total 447 hints (main 447 + certs 0), 332358 B raw / 1502 B additions, VERIFIED, trust L4x6
```

The specification, solved as written, needs 497,197 hints (best of 3 seeds); after the count re-encoding the proof
has 447, and cake_lpr accepted it. `trust L4x6` says that six statements outside cake_lpr's check carry the result.
The run is recorded in `runs/steinhaus/pipelines.jsonl`; this reads the record back and prints them:

```
python3 - <<'EOF'
import json
recs = [json.loads(line) for line in open('runs/steinhaus/pipelines.jsonl')]
rec = [r for r in recs if r['steps'] == ['count:projection+cap+mono']][-1]
print(rec['pipeline'], rec['verdict'], rec['total'], 'hints; CNF SHA-256', rec['cnf_sha256'][:16])
for t in rec['trust']:
    print(f"{t['id']} [{t['level']}] {t['statement']}")
    print(f"    proof: {t['proof']}")
EOF
```

```
count:projection+cap+mono VERIFIED 447 hints; CNF SHA-256 4a1ba8eb65d7dc10
T0 [L4] level relaxation: imposing only the odd levels 11..39 enlarges the solution set
    proof: a real configuration satisfies every level, in particular these
E1 [L4] count encoding: u_n(r) = S_n(r) - floor(n r) in {0,1}, b_p(r) = [x_p < r] satisfy bound, monotonicity, step and top clauses for every real configuration
    proof: S_n(k/n) = k exactly (one point per level-n bin) so u_n is 0 or 1 and 0 at k/n; S_n and b_p are nondecreasing in r; S_{n+2} = S_n + b_{n+1} + b_{n+2}; each level-39 bin holds at most one of x_1..x_37
E2 [L4] projection: the pair count D_n(r) = d + u_{n+2}(r) - u_n(r) lies in {0,1,2} and is nondecreasing in r
    proof: D_n(r) = b_{n+1}(r) + b_{n+2}(r) (reconstruction b = [D >= 1], [D >= 2])
E3 [L4] upper capacity: S_m(b) - S_m(a) <= l - k for a = k/N < b = l/N, m < N
    proof: the l - k level-N bins in [a,b) hold at most one point of {x_1..x_N} each
E4 [L4] lower capacity: S_N(b) - S_N(a) >= l - k for a = k/m < b = l/m, m < N
    proof: S_m(b) - S_m(a) = l - k exactly and {x_1..x_m} is a subset of {x_1..x_N}
E5 [L4] S_m - S_n is nondecreasing in r (n < m)
    proof: it counts x_{n+1..m} below r
```

This is the trade behind the 447: the certificate is checked by a verified checker, but the step from the real
problem to this CNF rests on six one-line arguments (S_n(r) is the number of x_1..x_n below r). If you print the
record later, after example 3, the label is `count-D3`: the same steps, run by `bench`.

## 3. Compare routes: the Pareto table

```
bin/proof-compiler bench steinhaus --only baseline,count-prefix+core,count-D3 --seeds 12
```

```
  [baseline] symmetry:reflection:nf: 496404 -> 426222 hints (x1.16) {'mode': 'nf', 'clauses': 19}
[steinhaus] baseline: total 426222 hints (main 426222 + certs 0), 2876096 B raw / 1595360 B additions, VERIFIED, trust L4x3
  [count-prefix+core] count:prefix: 496404 -> 11924 hints (x41.63) {'model': 'prefix', 'dropped': ['T1']}
  [count-prefix+core] core: 11924 -> 11114 hints (x1.07) {'core_of': 'c299f7f43bb4449fdf5a9e8934c74e12d1b7fc1b42c7e5a35301b2f45b9b2cc5', 'kept': 2466, 'of': 16537, 'trust_dropped': []}
[steinhaus] count-prefix+core: total 11114 hints (main 11114 + certs 0), 33429 B raw / 26852 B additions, VERIFIED, trust L4x2
  [count-D3] count:projection+cap+mono: 496404 -> 447 hints (x1110.52) {'model': 'projection+cap+mono', 'dropped': ['T1']}
[steinhaus] count-D3: total 447 hints (main 447 + certs 0), 332358 B raw / 1502 B additions, VERIFIED, trust L4x6
| pipeline | main hints | cert hints | **total** | MB raw (main) | MB additions | solve s | trusted base (beyond cake_lpr) | weakest | Pareto |
|---|---|---|---|---|---|---|---|---|---|
| count:projection+cap+mono | 447 | 0 | **447** | 0.332 | 0.0015 | 0.04 | T0/L4, E1/L4, E2/L4, E3/L4, E4/L4, E5/L4 | L4 | front |
| count-D3 | 447 | 0 | **447** | 0.332 | 0.0015 | 0.04 | T0/L4, E1/L4, E2/L4, E3/L4, E4/L4, E5/L4 | L4 | front |
| count-prefix+core | 11,114 | 0 | **11,114** | 0.033 | 0.0269 | 0.01 | T0/L4, E1/L4 | L4 | front |
| baseline | 426,222 | 0 | **426,222** | 2.876 | 1.5954 | 1.34 | T0/L4, T1/L4, T2/L4 | L4 | front |
```

All rows are on the front, because no route is both smaller and trusts less: `count-prefix+core` needs 25 times
as many hints as route D3 but trusts only T0 and E1, a subset of what D3 trusts, so a reader who does not want to
accept E2-E5 can take it; the baseline is the only route that does not rest on E1 at all. The first row is the
`run` of example 2 (same CNF, same proof, its own label). [BENCHMARKS.md](../BENCHMARKS.md) has every route.

## 4. Let the beam search find a route

On the cover of the Erdős #609 proof, the specification's encoding and its symmetry breaking are Lean theorems (trust
level L1), so the routes to look for are those that add nothing to trust:

```
bin/proof-compiler search erdos609-cover --depth 3 --beam 2 --seeds 12
bin/proof-compiler bench erdos609-cover --only baseline,core+core --seeds 12
```

```
  [auto:core] core: 96262 -> 75375 hints (x1.28) {'core_of': 'c83466c8b57309655a55d2d7c2bead2a9b6472dfdfc46f33263a5df15e90040d', 'kept': 3311, 'of': 71237, 'trust_dropped': []}
[erdos609-cover] auto:core: total 75375 hints (main 75375 + certs 0), 220531 B raw / 201976 B additions, VERIFIED, trust L1x2
  [auto:symmetry:layers] symmetry:layers: not applied (generator (1 2) of layers: clause 40676 (totalizer) maps outside the clause set)
  [auto:count:layercap] count:layercap: 96262 -> 85571 hints (x1.12) {'model': 'layercap', 'dropped': []}
  ...
  [auto:count:layercap+core] core: 85571 -> 72777 hints (x1.18) {'core_of': '332084c9da9090c1efc02fef8bc927e8d2fde9a68853e0782ee691ba807f2b19', 'kept': 3342, 'of': 72891, 'trust_dropped': ['C-layercap']}
  ...
  [auto:count:layercap+core+lemma:mined] lemma:mined: 72777 -> 71038 hints (x1.02) {'lemma': 'mined', 'clauses': 8, 'cert_hints': 136, 'main_hints': 70902, 'before': 72777, 'kept': True, 'certs': 1}
| pipeline | main hints | cert hints | **total** | MB raw (main) | MB additions | solve s | trusted base (beyond cake_lpr) | weakest | Pareto |
|---|---|---|---|---|---|---|---|---|---|
| auto:core+count:layercap | 70,647 | 0 | **70,647** | 0.213 | 0.1919 | 0.05 | G-enc/L1, G-nf/L1, C-layercap/L4 | L4 | front |
| auto:count:layercap+core+lemma:mined | 70,902 | 136 | **71,038** | 0.213 | 0.1951 | 0.03 | G-enc/L1, G-nf/L1, L-mined/L3 | L3 | front |
| auto:count:layercap+core | 72,777 | 0 | **72,777** | 0.219 | 0.2003 | 0.03 | G-enc/L1, G-nf/L1 | L1 | front |
| auto:core | 75,375 | 0 | **75,375** | 0.221 | 0.2020 | 0.61 | G-enc/L1, G-nf/L1 | L1 | dominated by auto:count:layercap+core |
| auto:count:layercap | 85,571 | 0 | **85,571** | 0.530 | 0.3057 | 0.1 | G-enc/L1, G-nf/L1, C-layercap/L4 | L4 | dominated by auto:core |
[erdos609-cover] baseline: total 96262 hints (main 96262 + certs 0), 559856 B raw / 340784 B additions, VERIFIED, trust L1x2
  [core+core] core: 96262 -> 75375 hints (x1.28) {'core_of': 'c83466c8b57309655a55d2d7c2bead2a9b6472dfdfc46f33263a5df15e90040d', 'kept': 3311, 'of': 71237, 'trust_dropped': []}
  [core+core] core: 75375 -> 67642 hints (x1.11) {'core_of': '356ba1df6b8e98aab312cba00c465e4b300a7ceb52d327674a7ba6bcd6c2bcd2', 'kept': 2882, 'of': 3311, 'trust_dropped': []}
[erdos609-cover] core+core: total 67642 hints (main 67642 + certs 0), 204715 B raw / 187780 B additions, VERIFIED, trust L1x2
| pipeline | main hints | cert hints | **total** | MB raw (main) | MB additions | solve s | trusted base (beyond cake_lpr) | weakest | Pareto |
|---|---|---|---|---|---|---|---|---|---|
| core+core | 67,642 | 0 | **67,642** | 0.205 | 0.1878 | 0.03 | G-enc/L1, G-nf/L1 | L1 | front |
| auto:core+count:layercap | 70,647 | 0 | **70,647** | 0.213 | 0.1919 | 0.05 | G-enc/L1, G-nf/L1, C-layercap/L4 | L4 | dominated by core+core |
...
| baseline | 96,262 | 0 | **96,262** | 0.560 | 0.3408 | 0.11 | G-enc/L1, G-nf/L1 | L1 | dominated by auto:core |
```

(Abridged.) What the search did, from the specification: a core re-solve, the declared symmetry (refused: the
totalizer clauses are not syntactically invariant under a swap inside a layer), the class's count model `layercap`,
and a mined lemma (rejected: certificate plus main proof is larger); then it extended the two best states. Note
`trust_dropped: ['C-layercap']`: the core of the layercap route uses none of the layercap clauses, so their trust
item leaves the trusted base. The search never repeats a step within a pipeline, so it cannot find two core
re-solves in a row; the named pipeline `core+core` does, and gives the smallest certificate with nothing new to
trust (L1 only). A failure signature, `SIG-core-of-core`, warns about the second core re-solve: it made an earlier
cover CNF larger three times out of three. The warning is recorded in the history, and the measurement wins.

## 5. Replay a certificate in the Lean kernel

Needs Lean through elan; the first replay downloads Lean v4.33.1.

```
bin/proof-compiler replay steinhaus count-D3
grep -A1 -E '^theorem (replay|unsat)' runs/lean/ReplaySteinhauscountD3.lean
```

```
{"lean": "/path/to/proof-compiler/runs/lean/ReplaySteinhauscountD3.lean", "core_clauses": 337, "steps": 36, "hints": 447, "width": 17, "bytes": 50848, "seconds": 0.6, "peak_rss_mb": 576, "ok": true, "errors": [], "problem": "steinhaus", "pipeline": "count-D3", "proof": "/path/to/proof-compiler/runs/steinhaus/proofs/4a1ba8eb65d7dc10.s1.trim.lrat", "total": 447, "utc": "2026-12-09T02:51:04Z"}
theorem replay : check core steps = true := by decide +kernel

theorem unsat (τ : Nat → Bool) : ¬ ∀ c ∈ coreClauses core, ClauseSat τ c :=
  check_sound core steps replay τ
```

The generated file is `lean/KernelLrat.lean` (an LRAT checker with a soundness proof, no imports) followed by the 337
core clauses and 36 proof steps, packed into hexadecimal numbers. The kernel evaluates `check core steps` itself
(`decide +kernel`), and `check_sound` turns that into `unsat`: no assignment satisfies the core clauses. The replay
says nothing about E1-E5: those remain trust items. A corrupted proof fails in the kernel (the test
`test_lean_replay_of_route_d3`, run with `PROOF_COMPILER_TEST_LEAN=1`).

## 6. Why the grouping matters: the pigeonhole toy

Seven pigeons, six holes, and an explicit counter for "at least 7 ones". The automatic count pass groups the
counter's inputs into cliques of the formula's own exclusion clauses and counts groups instead. The labels keep these
runs apart from the 9-pigeon runs of `bench php` (records are kept per label, not per `--build`):

```
bin/proof-compiler run php count:amo-groups-replace --build holes=6 --label holes6-greedy
bin/proof-compiler run php count:amo-min-replace --build holes=6 --label holes6-min
```

```
  [holes6-greedy] count:amo-groups-replace: 31214 -> 16520 hints (x1.89) {'model': 'amo-groups-replace', 'groups': 7, 'largest': [6, 6, 6, 6, 6, 6], 'singletons': 0, 'replaced': 'atleast', 'fixed_false': 0, 'fixed_true': 0}
[php] holes6-greedy: total 16520 hints (main 16520 + certs 0), 42685 B raw / 39178 B additions, VERIFIED, trust L4x1 L2x1
  [holes6-min] count:amo-min-replace: 31214 -> 2 hints (x15607.00) {'model': 'amo-min-replace', 'groups': 6, 'largest': [7, 7, 7, 7, 7, 7], 'singletons': 0, 'replaced': 'atleast', 'fixed_false': 0, 'fixed_true': 0}
[php] holes6-min: total 2 hints (main 2 + certs 0), 428 B raw / 9 B additions, VERIFIED, trust L4x1 L2x1
```

The greedy grouping takes the 7 pigeons (rows of 6): "at least 7 of 7 groups" is still a pigeonhole problem, and the
proof only halves. The minimum clique cover takes the 6 holes (columns of 7): "at least 7 of 6 groups" is false on
its face, and the proof has 2 hints. Both rest on a new trust item at level L2, checked on this instance: every pair
inside a group has its exclusion clause in the CNF, and the groups partition the counter's inputs (see
`proofcompiler/autocount.py`). With 9 pigeons (`bench php`), the greedy grouping makes the proof larger.

## 7. A CNF file of your own

The `dimacs` problem takes any DIMACS file. It knows nothing about the structure, so only the generic passes apply
(core re-solves, seed sweeps, mined lemmas, relaxations), and the whole file is one family trusted as given (`IN`,
L4). Give each file its own runs folder:

```
PROOF_COMPILER_RUNS=runs/php54 bin/proof-compiler bench dimacs --build path=tests/fixtures/php54.cnf --seeds 12
```

```
[dimacs] spec: total 339 hints (main 339 + certs 0), 807 B raw / 642 B additions, VERIFIED, trust L4x1
  [seeds12] seeds:12: 339 -> 339 hints (x1.00) {'seeds': 12}
  ...
  [mined-lemma] lemma:mined: 339 -> 339 hints (x1.00) (rejected, input kept) {'lemma': 'mined', 'clauses': 8, 'cert_hints': 383, 'main_hints': 30, 'before': 339, 'kept': False, 'certs': 1, 'rejected': True}
  ...
| spec | 339 | 0 | **339** | 0.001 | 0.0006 | 0.01 | IN/L4 | L4 | front |
...
```

On this 45-clause pigeonhole formula nothing helps: the core is the whole formula, twelve seeds find nothing smaller,
and the mined lemmas would shrink the main proof to 30 hints but cost 383 to certify, so the pass rejects them.

`lower` goes the other way: it writes the CNF of any pipeline, with a `.fam` sidecar (the family of each clause) and
a `.names` sidecar (the structured name of each variable), for other solvers or checkers (here into `runs/`, which
git ignores):

```
bin/proof-compiler lower steinhaus runs/d3.cnf count:projection+cap+mono
```

```
runs/d3.cnf: 1232 vars, 112977 clauses, families {'monou': 1131, 'bound': 87, 'range': 804, 'dmono': 4510, 'top': 9, 'cap': 1025, 'capup': 483, 'diffmono': 69952, 'diffmono+': 34976}
```

## 8. A problem module of your own

[`examples/custom_problem.py`](../examples/custom_problem.py) defines van der Waerden's W(2;3,3) = 9 outside the
package: every 2-colouring of 1..9 has a monochromatic 3-term progression. It declares one variable per number
("red"), one clause family with its trust item, and one symmetry (the reversal i -> 10 - i), then registers itself
and runs its pipelines:

```
python3 examples/custom_problem.py
```

```
spec               VERIFIED     74 hints   trusted: V-enc/L4
lex-reverse        VERIFIED     67 hints   trusted: V-enc/L4, W-reverse/L4
lex-reverse+core   VERIFIED     63 hints   trusted: V-enc/L4, W-reverse/L4

| pipeline | main hints | cert hints | **total** | MB raw (main) | MB additions | solve s | trusted base (beyond cake_lpr) | weakest | Pareto |
|---|---|---|---|---|---|---|---|---|---|
| lex-reverse+core | 63 | 0 | **63** | 0.000 | 0.0001 | 0.0 | V-enc/L4, W-reverse/L4 | L4 | front |
| lex-reverse | 67 | 0 | **67** | 0.000 | 0.0001 | 0.0 | V-enc/L4, W-reverse/L4 | L4 | dominated by lex-reverse+core |
| spec | 74 | 0 | **74** | 0.000 | 0.0002 | 0.0 | V-enc/L4 | L4 | front |
```

Symmetry breaking adds the trust item `W-reverse` (lex-leader for the reversal, after the pass checked that the
reversal maps the clause set onto itself). Swapping the two colours is also a symmetry, but it negates variables,
which the symmetry pass does not handle. To use a module like this from the command line, add it to `PROBLEMS` and
`KLASS_MODULES` in `proofcompiler/scheduler.py` ([EXTENDING.md](EXTENDING.md#a-problem-module)).

## 9. The Python API

[`examples/python_api.py`](../examples/python_api.py) does by hand what `run` does: build the specification, solve
it, apply a pass, solve again, read the proof, and finally run and record the same thing as a pipeline:

```
python3 examples/python_api.py
```

```
php-8-7: 272 variables, 945 clauses, families {'hole-amo': 196, 'pigeon-amo': 168, 'atleast': 581}
  trusted base: PHP-enc/L4
specification: VERIFIED, 23583 hints (best of 3 seeds)
count:amo-min-replace: 7 groups, trust added: ['C-amo-min-replace']
  C-amo-min-replace [L2]: at least 8 of the 7 exclusion-clique indicators (groups of X, sizes [8, 8, 8, 8, 8, 8, 8]...)
after the pass: VERIFIED, 2 hints
  proof: 1 added clauses, 2 hints, 2 input clauses used, 696 bytes
pipeline api-example: total 2 hints, VERIFIED, trust L4x1 L2x1
  recorded in /path/to/proof-compiler/runs/php/pipelines.jsonl
```

[API.md](API.md) lists every class and function it uses: `Problem` and its queries, `scheduler.Context` and
`Context.solve`, `passes.REGISTRY`, `lrat.stats` and `scheduler.run_pipeline`.

## 10. A pass and a failure signature of your own

[`examples/custom_pass.py`](../examples/custom_pass.py) registers a pass `shuffle[:SEED]`, which writes the clauses
in a seeded random order, and a failure signature that skips it on CNFs with fewer than 100 clauses:

```
python3 examples/custom_pass.py
```

```
php    example-spec           VERIFIED   23,583 hints   trusted: PHP-enc/L4
php    example-shuffle:1      VERIFIED   37,443 hints   trusted: PHP-enc/L4
php    example-shuffle:2      VERIFIED   22,876 hints   trusted: PHP-enc/L4
php    example-shuffle:3      VERIFIED   38,175 hints   trusted: PHP-enc/L4
dimacs example-shuffle-tiny   VERIFIED      339 hints   step skipped: signature SIG-example-shuffle-tiny: 45 clauses < 100
```

The same clauses in another order give proofs from 22,876 to 38,175 hints, and the trusted base does not change: the
pass is a search choice (L0), like the seed sweep. On the 45-clause file the signature fired, the step was skipped
with its id in the log, and the pipeline kept its input. [EXTENDING.md](EXTENDING.md#a-pass-proofcompilerpassespy)
lists the rules a pass follows.

## 11. What the library has measured

```
bin/proof-compiler history --local
bin/proof-compiler report erdos609-cover
```

`history` summarises every measured pass application per pass and problem class: how often it ran, how often its
result was kept, and the median and best ratio of total hints after to before (below 1 is better). Without
`--local` it also reads the measurements shipped in `library/reference-history.jsonl`, which are those behind
BENCHMARKS.md. Some of the lines after the examples above (the `shuffle` pass of example 10 is there too):

```
core      graph-frame          n=  4 kept=  4 median ratio=0.817 best=0.7830 problems=['erdos609-cover']
count     pigeonhole           n=  3 kept=  3 median ratio=0.000 best=0.0001 problems=['php']
lemma     graph-frame          n=  5 kept=  1 median ratio=1.000 best=0.9761 problems=['erdos609-cover']
shuffle   pigeonhole           n=  3 kept=  3 median ratio=1.588 best=0.9700 problems=['php']
symmetry  monochromatic-progression n=  2 kept=  2 median ratio=0.905 best=0.9054 problems=['vdw']
```

`report` compares the problem's baseline (recorded in example 4) with its best recorded pipeline, with the spread
over the 12 seeds, the Lean cost (measured if a replay was run, else estimated from the cost per hint) and a
corrupted-proof control on both proofs, and writes `runs/report-erdos609-cover.json`. Abridged:

```
{
 "problem": "erdos609-cover",
 "utc": "2026-12-09T02:51:21Z",
 "baseline": {
  "pipeline": "baseline",
  "total": 96262,
  "trust": [
   "G-enc/L1",
   "G-nf/L1"
  ],
  "spread": {"n": 12, "min": 96262, "median": 96262, "max": 96262, "seed1": 96262, ...},
  "lean": {"est_seconds": 96.3, "est_kernel_gb": 13.48},
  "corrupted_control": "REJECTED (c Checking failed at line: 1. Reason: clause not empty or singleton after reduction)",
  ...
 },
 "best": {
  "pipeline": "core+core",
  "total": 67642,
  "trust": [
   "G-enc/L1",
   "G-nf/L1"
  ],
  "spread": {"n": 12, "min": 67642, "median": 67642, "max": 69592, "seed1": 69592, ...},
  "lean": {"est_seconds": 67.6, "est_kernel_gb": 9.47},
  "corrupted_control": "REJECTED (c Checking failed at line: 1. Reason: clause not empty or singleton after reduction)",
  ...
 }
}
```

The Lean figures are estimates from a cost model. BENCHMARKS.md lists measured replays (78.5 s and 14.4 GB for the
baseline, 35.1 s and 8.7 GB for `core+core`); after `bin/proof-compiler replay erdos609-cover core+core` (which needs
about 9 GB of memory), `report` shows the measurement instead of the estimate.
