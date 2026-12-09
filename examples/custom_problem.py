"""Example: a problem module written outside the package, compiled with a symmetry pass and a core re-solve.

Claim (van der Waerden's theorem for two colours and progressions of length 3; W(2;3,3) = 9, a classical value):
every 2-colouring of 1..9 has three numbers in arithmetic progression with the same colour. UNSAT of "no
monochromatic 3-term progression" proves it; for n = 8 the formula is satisfiable.

The module defines what any problem module defines (KLASS, build, PIPELINES; see docs/EXTENDING.md): variables with
names, one clause family with its meaning and trust item, and a declared symmetry (reversal i -> n + 1 - i maps
progressions to progressions). Swapping the two colours is a symmetry too, but it negates variables, and the symmetry
pass only handles variable permutations.

Run from the repository (needs the SAT tools: scripts/install-tools.sh):
    python3 examples/custom_problem.py          # about a second
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from proofcompiler import scheduler                                    # noqa: E402
from proofcompiler.ir import Problem, Symmetry, TrustItem              # noqa: E402

KLASS = 'monochromatic-progression'
BASELINE = 'spec'


def build(n=9):
    P = Problem(f'vdw-2-3-{n}', KLASS, f'every 2-colouring of 1..{n} has a monochromatic 3-term progression')
    P.meta['n'] = n
    x = {i: P.var(('red', i)) for i in range(1, n + 1)}
    f = P.family('no-mono-ap', 'no 3-term progression is all red or all blue', trust='V-enc')
    for a in range(1, n + 1):
        for d in range(1, n):
            if a + 2 * d > n:
                break
            ap = [x[a], x[a + d], x[a + 2 * d]]
            P.add([-v for v in ap], f)          # not all red
            P.add(ap, f)                        # not all blue
    P.add_trust(TrustItem('V-enc', 'L4', 'the encoding states the claim',
                          'a colouring with no monochromatic progression satisfies every clause', 'spec'))
    reverse = {x[i]: x[n + 1 - i] for i in range(1, n + 1) if n + 1 - i != i}
    P.symmetries.append(Symmetry('reverse', [reverse], 'i -> n + 1 - i maps progressions to progressions',
                                 gen_names=['i -> n+1-i']))
    return P


PIPELINES = {
    'spec': [],
    'lex-reverse': ['symmetry:reverse'],
    'lex-reverse+core': ['symmetry:reverse', 'core'],
}


if __name__ == '__main__':
    scheduler.register_problem('vdw', __name__, klass=KLASS)
    ctx = scheduler.Context('vdw', seeds=range(1, 4), jobs=1)
    for label, steps in PIPELINES.items():
        rec = scheduler.run_pipeline('vdw', steps, label, ctx, quiet=True)
        trust = ', '.join(f"{t['id']}/{t['level']}" for t in rec['trust'])
        print(f"{label:18s} {rec['verdict']:9s} {rec['total']:>5} hints   trusted: {trust}")
    print()
    print(scheduler.pareto_table('vdw'))
