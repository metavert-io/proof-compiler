"""Example: a pass and a failure signature written outside the package.

The pass `shuffle[:SEED]` writes the clauses in a seeded random order. The clause set does not change, so the pass
adds nothing a reader must trust (L0), but CaDiCaL may find a different proof, which the scheduler measures and
checks like any other step (a cousin of the seed sweep `seeds:N`). The failure signature skips the pass on CNFs with
fewer than 100 clauses: it shows how a signature is registered and how a skip is reported; it is an example, not a
measured rule.

docs/EXTENDING.md explains the rules a pass follows; docs/API.md lists what `Pass`, `library` and `scheduler` offer.

Run from the repository (needs the SAT tools: scripts/install-tools.sh):
    python3 examples/custom_pass.py          # a few seconds
"""
import os
import random
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from proofcompiler import library, scheduler                           # noqa: E402
from proofcompiler.passes import Pass, Skip, register                  # noqa: E402


@register
class Shuffle(Pass):
    name = 'shuffle'              # step syntax: shuffle[:SEED]
    kind = 'search'               # a search choice: the same clauses in another order
    trust_level = 'L0'            # nothing new to trust
    classes = ('*',)              # any problem class
    doc = 'Write the clauses in a seeded random order (the same clause set, so no new trust).'

    def run(self, P, args, ctx):
        if P.has_lazy():
            raise Skip('a lazy family is written at lowering time; shuffle the result of a core re-solve instead')
        seed = int(args[0]) if args else 1
        order = list(range(len(P.clauses)))
        random.Random(seed).shuffle(order)
        Q = P.copy()                                   # never edit the input
        Q.clauses = [P.clauses[i] for i in order]
        Q.fam = [P.fam[i] for i in order]              # every clause keeps its family, and so its trust item
        Q.notes.append(f'shuffle: clause order permuted with seed {seed}')
        return Q, dict(seed=seed, clauses=len(order))


def clauses_under(P, args, params):
    """A signature test: a reason string when the CNF has fewer than params['min'] clauses, else None."""
    n = len(P.clauses)
    return f'{n} clauses < {params["min"]}' if n < params['min'] else None


library.register_test('clauses-under', clauses_under)
library.SIGNATURES.append({
    'id': 'SIG-example-shuffle-tiny', 'pass': 'shuffle', 'test': 'clauses-under', 'params': {'min': 100},
    'action': 'skip', 'when': 'the CNF has fewer than 100 clauses (an example signature)',
    'source': 'examples/custom_pass.py', 'evidence': 'none: this signature illustrates the mechanism'})


if __name__ == '__main__':
    ctx = scheduler.Context('php', seeds=[1, 2, 3], jobs=1)
    for steps in ([], ['shuffle:1'], ['shuffle:2'], ['shuffle:3']):
        label = 'example-' + ('+'.join(steps) or 'spec')
        rec = scheduler.run_pipeline('php', steps, label, ctx, build_args={'holes': 7}, quiet=True)
        trust = ', '.join(f"{t['id']}/{t['level']}" for t in rec['trust'])
        print(f"php    {label:22s} {rec['verdict']:9s} {rec['total']:>7,} hints   trusted: {trust}")
    # the signature screens the pass out on a 45-clause CNF: the step is skipped and the pipeline keeps its input
    ctx = scheduler.Context('dimacs', seeds=[1], jobs=1)
    rec = scheduler.run_pipeline('dimacs', ['shuffle:1'], 'example-shuffle-tiny', ctx,
                                 build_args={'path': os.path.join(ROOT, 'tests', 'fixtures', 'php54.cnf')}, quiet=True)
    print(f"dimacs {rec['pipeline']:22s} {rec['verdict']:9s} {rec['total']:>7,} hints   "
          f"step skipped: {rec['log'][0]['skipped']}")
