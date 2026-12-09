"""Toy: the pigeonhole principle with an explicit counter (class 'pigeonhole').

Claim: a `pigeons` x `holes` 0/1 matrix with at most one 1 in every column (hole) and in every row (pigeon) has
fewer than `pigeons` ones when pigeons > holes. UNSAT of "at least `pigeons` ones" proves it.

Spec encoding: x[i,h] = "pigeon i sits in hole h"; pairwise exclusions per hole and per pigeon, and a totalizer
for "at least `pigeons` of the x". Resolution proofs of the pigeonhole principle are exponentially long (Haken 1985),
and the proof CaDiCaL finds is a count over pairwise exclusions: the signature the automatic count pass looks for.
Grouping the x by holes (the minimum clique cover of the exclusion graph, `count:amo-min-replace`) leaves "at least
pigeons of `holes` group indicators", which is false on its face. The greedy grouping (`count:amo-groups-replace`)
takes the rows instead and leaves a pigeonhole problem as hard as before: the toy shows why the exact cover exists.
"""
from ..ir import Problem, Symmetry, TrustItem

KLASS = 'pigeonhole'
BASELINE = 'spec'


def atleast(P, lits, k, fam, tag='tot'):
    """'At least k of lits' as a totalizer (only the clauses that make an output imply enough true inputs) with the
    output 'at least k' asserted. Setting every output to the true count of its subtree satisfies the clauses, so
    every assignment with k true inputs extends to a model; and every model has k true inputs."""
    def rec(ls):
        if len(ls) == 1:
            return [ls[0]]
        a, b = rec(ls[:len(ls) // 2]), rec(ls[len(ls) // 2:])
        m = min(k, len(a) + len(b))
        out = [P.var((tag, len(P.clauses), t)) for t in range(m)]      # out[t]: at least t+1 true below
        for t in range(m):
            for i in range(t + 1):                    # out[t] -> left >= i+1 or right >= j+1, for i + j = t
                j = t - i
                if i > len(a) or j > len(b):          # implied by the clause with i = len(a) (j = len(b))
                    continue
                c = [-out[t]]
                if i < len(a):
                    c.append(a[i])
                if j < len(b):
                    c.append(b[j])
                P.add(c, fam)
        return out
    if k <= 0:
        return
    if len(lits) < k:
        raise ValueError(f'at least {k} of {len(lits)} inputs')
    out = rec(list(lits))
    P.add([out[k - 1]], fam)


def build(holes=8, pigeons=None):
    pigeons = pigeons or holes + 1
    P = Problem(f'php-{pigeons}-{holes}', KLASS,
                f'no {pigeons} x {holes} 0/1 matrix with at most one 1 per row and per column has {pigeons} ones')
    P.meta.update(pigeons=pigeons, holes=holes)
    x = {(i, h): P.var(('x', i, h)) for i in range(pigeons) for h in range(holes)}
    fh = P.family('hole-amo', 'at most one pigeon per hole', trust='PHP-enc')
    fp = P.family('pigeon-amo', 'at most one hole per pigeon', trust='PHP-enc')
    fa = P.family('atleast', f'at least {pigeons} of the x (totalizer)', trust='PHP-enc')
    for h in range(holes):
        for i in range(pigeons):
            for i2 in range(i + 1, pigeons):
                P.add([-x[i, h], -x[i2, h]], fh)
    for i in range(pigeons):
        for h in range(holes):
            for h2 in range(h + 1, holes):
                P.add([-x[i, h], -x[i, h2]], fp)
    atleast(P, [x[i, h] for i in range(pigeons) for h in range(holes)], pigeons, fa)
    P.add_trust(TrustItem('PHP-enc', 'L4', 'the encoding states the claim',
                          'a counterexample matrix gives a model: the exclusions hold by definition, and setting each '
                          'totalizer output to the number of ones below it satisfies the counter', 'spec'))

    def swap(kind, a, b):
        perm = {}
        for (i, h), v in x.items():
            i2 = (b if i == a else a if i == b else i) if kind == 'pigeon' else i
            h2 = (b if h == a else a if h == b else h) if kind == 'hole' else h
            if (i2, h2) != (i, h):
                perm[v] = x[i2, h2]
        return perm
    arg = 'relabelling the holes (pigeons) maps counterexamples to counterexamples'
    P.symmetries.append(Symmetry('holes', [swap('hole', h, h + 1) for h in range(holes - 1)], arg,
                                 gen_names=[f'({h} {h + 1})' for h in range(holes - 1)]))
    P.symmetries.append(Symmetry('pigeons', [swap('pigeon', i, i + 1) for i in range(pigeons - 1)], arg,
                                 gen_names=[f'({i} {i + 1})' for i in range(pigeons - 1)]))
    return P


def cardinality_constraints(P):
    """The class's at-least constraints for the automatic count pass: (inputs, k, family that encodes it)."""
    xs = sorted((nm[1], nm[2], v) for v, nm in P.names.items() if nm[0] == 'x')
    return [([v for _, _, v in xs], P.meta['pigeons'], 'atleast')]


COUNT_MODELS = {}


def lemma_candidates(P):
    return []


PIPELINES = {
    'spec': [],
    'core': ['core'],
    'symmetry-holes': ['symmetry:holes'],
    'amo-groups': ['count:amo-groups'],
    'amo-groups-replace': ['count:amo-groups-replace'],
    'amo-min': ['count:amo-min'],
    'amo-min-replace': ['count:amo-min-replace'],
    'mined-lemma': ['lemma:mined'],
}
