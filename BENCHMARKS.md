# Benchmarks

Two real problems and two toys, each compiled from its specification by pass pipelines. Measured on 2026-12-09
(UTC) on one shared Apple-silicon desktop, with the tools pinned by `scripts/install-tools.sh`, one solver process at
a time under `nice -n 10`; the first measurements of the two real problems were made on 2026-11-30 with the same
encoders, and this run reproduced every one of them. Rows marked † are Lean replays from 2026-11-30 (same proof, same
checker); the cell marked ‡ was measured with `bin/proof-compiler replay` itself in a later run the same day (0.6 to
1.2 s and 576 MB in four runs); everything else is from the 2026-12-09 run.

* Every number is the best of 12 CaDiCaL seeds (`--seed=1..12`); every proof was trimmed by lrat-trim and accepted
  only on cake_lpr's exact line `s VERIFIED UNSAT`; the baseline and best proof of each problem also failed a
  corrupted-proof control (one hint changed: REJECTED by cake_lpr).
* **Hints** = the LRAT hint count of the trimmed proof (a kernel replay's cost grows with it). **Total** adds the
  hints of every lemma certificate the pipeline relies on. **MB raw** = the trimmed binary LRAT as written; **MB
  additions** = without deletion lines.
* **Trusted base** = what a reader must accept beyond cake_lpr's verdicts, with the weakest level (L1 verified in
  Lean for the class, L2 checked per instance, L3 certified and counted, L4 a written one-line proof).
* Reproduce: `bin/proof-compiler bench PROBLEM --seeds 12` for each of the four problems and `bin/proof-compiler search
  PROBLEM --depth 3 --beam 2 --seeds 12` for the two real ones (about four minutes in all, one solver at a time);
  `replay PROBLEM PIPELINE` for the Lean column. The pass-level measurements ship as `library/reference-history.jsonl`.
  The encodings are byte-identical everywhere (the tests pin the SHA-256 of the main ones, listed under
  [Controls](#controls)), but CaDiCaL's search is deterministic for one binary, not across CPU architectures: the
  counts below are exact for the ARMv8 build, and an x86-64 build finds other proofs (checked the same way), so expect
  nearby but different numbers there.

## Summary

| problem | pipeline | total hints | MB raw / additions | trusted base (weakest) | Lean kernel replay | vs baseline |
|---|---|---|---|---|---|---|
| odd-level Steinhaus, L = 39 (MathOverflow 152722) | baseline: bin encoding + reflection normal form | 426,222 | 2.876 / 1.595 | T0, T1, T2 (L4) | not run (estimated by `report`: about 7 minutes, 60 GB) | 1x |
| | `count:projection+cap+mono` (route D3) | **447** | 0.332 / 0.0015 | T0, E1-E5 (L4) | **0.7 s, 576 MB** ‡ | **953x** |
| | D3 + `lemma:mined` | 445 = 3 + 442 | 0.331 / 0.0019 | + L-mined (L3) | - | 958x |
| | `count:prefix` + `core` (fewest trusted items among the routes above 20x) | 11,114 | 0.033 / 0.027 | T0, E1 (L4) | 6.1 s, 1,831 MB | 38.4x |
| | `symmetry:points` (lex-leader only, bin encoding kept) | 21,003 | 1.339 / 0.079 | T0, T1, W-points (L4) | - | 20.3x |
| Erdős #609 for four colours, the (5,3,3) cover | baseline: the cover CNF of the Lean proof | 96,262 | 0.560 / 0.341 | G-enc, G-nf (L1) | 78.5 s, 14.4 GB † | 1x |
| | `core` + `core` | **67,642** | 0.205 / 0.188 | G-enc, G-nf (L1): **no new trust** | **35.1 s, 8.7 GB** | **-29.7%** (1.42x) |
| | `core` + `count:layercap` (found by the beam search) | 70,647 | 0.213 / 0.192 | + C-layercap (L4) | 46.1 s, 9.1 GB † | -26.6% |
| pigeonhole toy, 9 pigeons, 8 holes | specification (exclusions + at-least-9 counter) | 177,341 | 0.751 / 0.692 | PHP-enc (L4) | - | 1x |
| | `count:amo-min-replace` | **2** | 0.001 / 0.00001 | + C-amo-min-replace (L2) | - | (trivial) |
| Schur toy, S(3) = 13 (n = 14) | specification (lazy sum-free family) | 3,442 | 0.008 / 0.007 | S-enc (L2) | - | 1x |
| | `symmetry:colours` | **597** | 0.002 / 0.0015 | + W-colours (L4) | - | 5.8x |

## Odd-level Steinhaus problem at L = 39 (class `interval-placement`)

Claim: no 39 points x_1..x_39 in [0,1) have, for every odd n = 11..39, the first n points in distinct bins
[k/n, (k+1)/n). The specification is the bin encoding (`steinhaus.build`: 419,160 clauses, 10,495 variables, no
symmetry breaking). The baseline adds the 19 clauses of the reflection normal form. Trust items: T0 (imposing only
the odd levels 11..39 enlarges the solution set), T1 (the bin encoding is sound), T2 (reflection WLOG), W-points
(lex-leader for point permutations inside entry groups), E1-E5 (the count encoding and four one-line counting
families; see `proofcompiler/problems/steinhaus.py` for each statement and its proof).

| pipeline | total | vs baseline | trust added | note |
|---|---|---|---|---|
| specification (no symmetry breaking) | 496,404 | 0.86x | - | |
| baseline = `symmetry:reflection:nf` | 426,222 | 1x | T2 | seeds 1-12: 426,222 to 754,643 hints (median 537,165) |
| `symmetry:reflection` (generic lex-leader) | 788,030 | 0.54x | W-reflection | the class normal form is much better for this symmetry |
| `core` on the specification | 470,907 | 0.91x | - | |
| `symmetry:points` (24 generators, 1,374 clauses) | 21,003 | 20.3x | W-points | |
| `symmetry:points` + `core` | 22,249 | 19.2x | - | the core re-solve is worse here |
| `symmetry:reflection:nf` + `symmetry:points` | refused | | | generator (1 2) does not preserve the reflection clauses |
| `count:prefix` (route B) | 11,924 | 35.7x | E1 (T1 no longer needed) | |
| `count:prefix` + `core` | 11,114 | 38.4x | E1 | |
| `count:prefix` + `lemma:H1` | rejected | | | the main proof rose to 20,908 hints (+187 for the certificates) |
| `count:projection` | 3,872 | 110x | E1, E2 | |
| `count:projection+cap` (route D2) | 1,935 | 220x | E1-E4 | its core re-solve: 3,130 |
| `count:projection+cap+mono` (route D3) | **447** | **953x** | E1-E5 | its core re-solve: 1,084; all 12 seeds give the same proof |
| D3 + `lemma:mined` | 445 = 3 + 442 | 958x | L-mined (L3) | kept by 2 hints: the 8 mined clauses carry the whole proof (proof splitting, not compression) |
| `symmetry:points` + `lemma:mined` | rejected | | | 12,707 + 10,912 > 21,003 |
| `symmetry:points` + `lemma:C3-bins` | skipped | | | failure signature SIG-pigeonhole-lemma (a counting lemma over one-hot variables) |

The beam search (`search steinhaus --depth 3 --beam 2`) reached route D3 by itself from the pass menu: it tried the
core re-solve, both symmetries, the four count models and a mined lemma on the specification, then extended the two
best states. The Lean replays (`replay steinhaus count-D3` and the others) prove the core CNF unsatisfiable with a
kernel-checked LRAT checker; they do not prove E1-E5, which stay L4. The corrupted D3 proof is rejected by cake_lpr
and by the Lean kernel (`tests/test_toolchain.py`).

The answer to MathOverflow question 152722 (37: no sequence passes every odd level up to 39, and 37 terms pass every
odd level up to 37) was first established, with a Lean proof, by the user ethduke on Left to Solve
([pull request 131331](https://github.com/lefttosolve2/open-math-agents/pull/131331), merged 2 December 2026). This
repository compresses certificates of the upper bound; it claims no new answer.

## Erdős Problem #609 for four colours: the (5,3,3) cover (class `graph-frame`)

The cover is the finite claim that needs the largest certificate in the Lean proof of f(4) = 7
([metavert-io/erdos-609-f4](https://github.com/metavert-io/erdos-609-f4)): every graph on 17 vertices with no closed
walk of odd length at most 7, independence number at most 8, maximum degree 5, a given BFS frame around a degree-5
vertex, at most 5 ends of 2-walks at each degree-5 vertex, at least 34 edges and the lex-leader labelling is one of
32 listed graphs. The specification is the Python
form of that proof's generator (71,237 clauses, 4,689 variables); its encoding (G-enc) and its frame and lex-leader
normal form (G-nf) are Lean theorems there, so the baseline trusts L1 items only.

| pipeline | total | vs baseline | trust added | note |
|---|---|---|---|---|
| baseline | 96,262 | 1x | - | all 12 seeds give the same proof |
| `seeds:12` | 96,262 | 1x | - | the seed sweep is a no-op here |
| `core` | 75,375 | -21.7% | - | 3,311 of 71,237 clauses |
| **`core` + `core`** | **67,642** | **-29.7%** | - | 2,882 of those 3,311 clauses; seeds 67,642 to 69,592 |
| `count:layercap` | 85,571 | -11.1% | C-layercap (L4) | layer-pair edge counts under the degree budgets |
| `count:layercap` + `core` | 72,777 | -24.4% | - | the core uses none of the layercap clauses, so C-layercap leaves the trusted base |
| `core` + `count:layercap` | 70,647 | -26.6% | C-layercap | found by the beam search |
| `count:layercap` + `core` + `lemma:mined` | 71,038 = 70,902 + 136 | -26.2% | L-mined (L3) | the lemma paid (-1,739) on this route |
| `lemma:mined` on the baseline / on `core` | rejected | | | 96,262 + 175; 50,894 + 25,769 = 76,663 > 75,375 |
| `symmetry:layers` | refused | | | the totalizer clauses are not syntactically invariant under transpositions inside a layer (the lex chains already in the CNF are justified semantically, in Lean) |

A second core re-solve on an earlier version of this cover made the proof larger three times out of three, which
is why the library carried a signature that skipped it; on this cover it helped, so the signature now only warns.
Both core routes keep a subset of the clauses, so the 67,642-hint certificate could replace the 96,262-hint one in
the Lean proof without new trust once that proof's list of core clauses is regenerated; its kernel replay takes
35.1 s and 8.7 GB against 78.5 s and 14.4 GB. The claim f(4) = 7 and its first proof are due to ipezygj (13 November
2026); see the erdos-609-f4 repository for the credits.

## The toys

**Pigeonhole** (`php`, class `pigeonhole`; 9 pigeons, 8 holes): pairwise exclusions per hole and per pigeon, and a
totalizer for "at least 9 ones". Resolution needs exponentially long proofs for this family.

| pipeline | total | trust added | note |
|---|---|---|---|
| specification | 177,341 | - | seeds 1-12: 177,341 to 293,409 |
| `core` | 232,057 | - | worse |
| `symmetry:holes` | refused | | the totalizer is not syntactically invariant under hole swaps |
| `count:amo-groups` / `count:amo-groups-replace` | 684,845 / 605,150 | C-amo-groups / C-amo-groups-replace (L2) | the greedy cover groups the 9 pigeons (rows): no help |
| `count:amo-min` / **`count:amo-min-replace`** | **2** / **2** | C-amo-min / C-amo-min-replace (L2) | the minimum clique cover groups the 8 holes: "at least 9 of 8 groups" is false on its face |
| `lemma:mined` | rejected | | 111,688 + 176,938 > 177,341 |

**Schur** (`schur`, class `sum-free-colouring`; S(3) = 13, so 3 colours of 1..14): the sum-free family is lazy
(147 clauses in all) and written by the CEGAR loop, every written clause checked.

| pipeline | total | CEGAR rounds / instances written | note |
|---|---|---|---|
| specification | 3,442 | 33 / 141 | no symmetry breaking |
| `symmetry:colours` | **597** | 24 / 122 | lex-leader for the colour swaps |
| + `lazy:1000` | 641 | 1 / 147 | all instances at once: a larger proof |
| + `lazysym:all` | 658 | 10 / 141 | images under every colour swap |
| + `core` | 689 | | worse |
| + `lemma:mined` | rejected | | 102 + 522 > 597 |

The run above searched only the two real problems. On this toy, `search schur --depth 3 --beam 2 --seeds 12` finds a
smaller route with the same trust: `symmetry:colours` + `lazy:50`, 486 hints (16 rounds / 128 instances).

## Which passes generalised

From `bin/proof-compiler history` (ratio = total after / total before; below 1 is better):

| pass | interval-placement (Steinhaus) | graph-frame (Erdős #609 cover) | pigeonhole toy | sum-free toy |
|---|---|---|---|---|
| symmetry (lex-leader) | 0.042 with the point group; the reflection needs the class normal form (generic lex-leader: 1.59) | refused (not syntactically symmetric; the Lean normal form is already in the specification) | refused (totalizer) | 0.17 |
| core re-solve | 0.93 (route B) to 2.43 (route D3); median 1.06 over 7 runs | 0.78 to 0.90 in 7 runs, a second pass included | 1.31 | 1.15 |
| count re-encoding / insertion | to 0.0009 (re-encoding with explicit counts) | 0.89 (layer-pair caps) | 3.9 and 3.4 with greedy groups; 0.00001 with the minimum cover | - |
| certified lemma (kept / measured) | 1 / 5 (by 2 hints) | 1 / 7 (by 2.4%) | 0 / 1 | 0 / 1 |
| seed sweep | best of 12: 426,222 against 494,217 for seed 1 | none (12 identical proofs) | seed 1 was the best (median 229,430) | none (12 identical proofs) |

The passes that carry over between unrelated problems are the cheap, trust-free ones (core re-solve, seed sweep),
and their sign is not predictable: measure every time. Symmetry breaking is decisive wherever the encoding shows the
symmetry syntactically. Count constraints pay a great deal when they replace one-hot placements (Steinhaus, the
pigeonhole toy with the right grouping) and a little when they are added on top of an encoding that already counts
(the #609 cover). Certified lemmas mostly do not pay: 2 of 14 measured lemmas were kept, each by a few per cent or
less.

## A larger case: Erdős Problem #504

The automatic grouped counter was also run on our computer-assisted proof that 33 points in the plane force an angle
of at least 9π/11 ([metavert-io/erdos-504](https://github.com/metavert-io/erdos-504),
[`n33/` note, §5.2](https://github.com/metavert-io/erdos-504/blob/main/n33/note/erdos504-33points.md); an
independent proof of a result first proved by others). As published there, a third certification of the 17 pieces that
hold almost all of that proof's certificates, with an encoding that counts "at least 21 of 28 groups of mutually
incompatible skeletons" instead of 21 skeletons, was checked by cake_lpr with 2.55 GB of trimmed proofs instead of
21.2 GB (8.3x smaller). The encoder for that problem is not part of this repository.

## Controls

* `bin/proof-compiler selftest` (2026-12-09): the archived PHP(5,4) proof VERIFIED; its corrupted copy, a fresh
  proof with one hint changed, and a fresh proof checked against the satisfiable PHP(4,4) all REJECTED.
* `bin/proof-compiler report PROBLEM` (2026-12-09): a corrupted copy (one hint changed) of the baseline and of the
  best proof of each of the four problems: all eight REJECTED by cake_lpr.
* Lean: the corrupted D3 proof fails in the kernel (`tests/test_toolchain.py`, run with `PROOF_COMPILER_TEST_LEAN=1`).
* The encoders are pinned: the SHA-256 of the lowered CNFs of the specification, the baseline, routes B, D2 and D3,
  the #609 cover and the pigeonhole toy is checked by `tests/test_encodings.py`.
