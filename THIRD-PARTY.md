# Third-party software and credits

proof-compiler includes no third-party code. It runs the programs below, which `scripts/install-tools.sh` downloads
and builds (into `tools/`, which git ignores) or which you install yourself. Each keeps its own licence.

| program | authors | licence | version used | role | trusted? |
|---|---|---|---|---|---|
| [CaDiCaL](https://github.com/arminbiere/cadical) | Armin Biere, Katalin Fazekas, Mathias Fleury, Nils Froleyks, Florian Pollitt, Tobias Faller, Emil Landbeck and contributors | MIT | 3.1.0, commit e4d9bd9 | SAT solver; writes the LRAT proofs | no |
| [lrat-trim](https://github.com/arminbiere/lrat-trim) | Armin Biere, Florian Pollitt | MIT | 0.2.1-rc3, commit 4231949 | trims LRAT proofs | no |
| [cake_lpr](https://github.com/tanyongkiam/cake_lpr) | Yong Kiam Tan, Marijn Heule, Magnus Myreen; built with CakeML | CakeML's BSD 3-Clause licence | commit 033aad5 | the verified LRAT checker whose exact line `s VERIFIED UNSAT` is the only accepted verdict | yes |
| [PySAT (python-sat)](https://github.com/pysathq/pysat) | Alexey Ignatiev, Antonio Morgado, Joao Marques-Silva | MIT | 1.9.dev25 | the CEGAR loop for lazy families (CaDiCaL 1.9.5 inside PySAT) and the totalizer of the automatic count pass | the loop no; the totalizer yes (stated in that pass's trust item) |
| [NetworkX](https://networkx.org), [SciPy](https://scipy.org) (with HiGHS), [NumPy](https://numpy.org) | their developers | BSD 3-Clause (NumPy: BSD-3-Clause and bundled permissive licences; HiGHS: MIT) | 3.7, 1.18.1, 2.5.5 | maximal cliques and the set-cover ILP of `count:amo-min*` (a search choice; the result is checked) | no |
| [Lean 4](https://lean-lang.org) | the Lean FRO and contributors | Apache 2.0 | v4.33.1 (`lean-toolchain`) | kernel replay of small proofs (`replay`) | yes (the kernel) |

The versions are the ones the benchmarks were measured with; other versions of the solver and the trimmer give
other (still checked) proofs, and only the pinned cake_lpr was tested with the exact-line check.

## Files with a history elsewhere

* `lean/KernelLrat.lean` is the LRAT checker with its soundness proof from the Lean proof of Erdős Problem #609 for
  four colours (https://github.com/metavert-io/erdos-609-f4, MIT, © 2026 Metavert LLC), where it is the namespace
  `E609Lrat`. Here the namespace is `KernelLrat`, the header says where it comes from, and the soundness theorems
  of the variants `checkI`, `checkR` and `checkRS` have docstrings that state them in words; the definitions and
  proofs are unchanged.
* `data/erdos609-cover-graphs.txt` lists the 32 graphs of the (5,3,3) cover from the same proof.
* `tests/fixtures/php54*.lrat` are proofs of the pigeonhole formula `php54.cnf` made with the tools above.

## Methods this builds on

Lex-leader symmetry breaking: J. Crawford, M. Ginsberg, E. Luks and A. Roy, *Symmetry-breaking predicates for search
problems*, KR 1996. Totalizers: O. Bailleux and Y. Boufkhad, *Efficient CNF encoding of Boolean cardinality
constraints*, CP 2003. The exponential lower bound for resolution proofs of the pigeonhole principle: A. Haken,
*The intractability of resolution*, Theoretical Computer Science 39 (1985). The LRAT format and its trimming:
see the papers cited in README.md (prior art).
