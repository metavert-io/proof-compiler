"""Example: the Python API without the command line: build a problem, apply a pass by hand, solve, read the proof,
then let the scheduler run and record a whole pipeline.

Uses the pigeonhole toy (8 pigeons, 7 holes) and the automatic grouped counter `count:amo-min-replace`, so it needs
python-sat, networkx, scipy and numpy as well as the SAT tools (scripts/install-tools.sh). docs/API.md describes
every function used here.

Run from the repository:
    python3 examples/python_api.py          # a few seconds
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from proofcompiler import lrat, scheduler                              # noqa: E402
from proofcompiler.passes import REGISTRY                              # noqa: E402
from proofcompiler.problems import php                                 # noqa: E402

# 1. The specification: an IR Problem built by its problem module. Nothing is solved yet.
P = php.build(holes=7)
print(f'{P.name}: {P.nv} variables, {len(P.clauses)} clauses, families {P.family_counts()}')
print('  trusted base:', ', '.join(f'{t.id}/{t.level}' for t in P.trust))

# 2. A Context says where CNFs and proofs go and which solver seeds to try; ctx.solve lowers the problem to DIMACS,
#    solves it with every seed, trims the proofs and keeps the smallest one cake_lpr accepts.
ctx = scheduler.Context('php', seeds=[1, 2, 3], jobs=1)
r = ctx.solve(P)
print(f"specification: {r['verdict']}, {r['hints']} hints (best of {r['seeds_tried']} seeds)")

# 3. A pass returns a new Problem and an info dict; its input is left unchanged.
Q, info = REGISTRY['count'].run(P, ['amo-min-replace'], ctx)
added = sorted({t.id for t in Q.trust} - {t.id for t in P.trust})
print(f"count:amo-min-replace: {info['groups']} groups, trust added: {added}")
for t in Q.trust:
    if t.id in added:
        print(f'  {t.id} [{t.level}]: {t.statement}')
r2 = ctx.solve(Q)
print(f"after the pass: {r2['verdict']}, {r2['hints']} hints")

# 4. The trimmed binary LRAT proof is kept on disk; lrat reads it.
st = lrat.stats(len(r2['_problem'].clauses), r2['proof'], want_core=True)
print(f"  proof: {st['adds']} added clauses, {st['hints']} hints, {st['core']} input clauses used, "
      f"{st['raw_bytes']} bytes")

# 5. The scheduler does all of this for a pipeline of steps, and records the result (as `bin/proof-compiler run`).
rec = scheduler.run_pipeline('php', ['count:amo-min-replace'], 'api-example', ctx, build_args={'holes': 7},
                             quiet=True)
print(f"pipeline {rec['pipeline']}: total {rec['total']} hints, {rec['verdict']}, trust {rec['trust_summary']}")
print('  recorded in', os.path.join(ctx.workdir, 'pipelines.jsonl'))
