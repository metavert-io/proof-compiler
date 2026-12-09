"""Toy: Schur's theorem for three colours, S(3) = 13 (class 'sum-free-colouring').

Claim: every colouring of 1..n with k colours has a monochromatic solution of x + y = z (Schur 1916); for k = 3
the largest n with a sum-free colouring is 13 (S(3) = 13, a classical value), so the default n = 14 is UNSAT.

Spec encoding: c[i,j] = "number i has colour j"; family 'colour' (every number has a colour) and the lazy family
'sum-free' (for every colour j and every x <= y with x + y <= n: x, y and x + y do not all have colour j). The family
is small here (147 clauses for n = 14) and is written lazily anyway, to show the mechanism: lowering writes only the
instances that models violate (CEGAR), checks every written clause against the family's definition, and the written
CNF is a subset of the full encoding, so its UNSAT proves the claim. Declared symmetry: permutations of the colours.
"""
from ..ir import LazyFamily, Problem, Symmetry, TrustItem

KLASS = 'sum-free-colouring'
BASELINE = 'spec'


class SumFree(LazyFamily):
    def __init__(self, c, n, k):
        self.c, self.n, self.k = c, n, k
        self.inv = {v: key for key, v in c.items()}

    def clause(self, x, y, j):
        nums = sorted({x, y, x + y})
        return sorted(-self.c[i, j] for i in nums)

    def separate(self, true_vars, limit):
        out, seen = [], set()
        for j in range(self.k):
            A = sorted(i for i in range(1, self.n + 1) if self.c[i, j] in true_vars)
            S = set(A)
            for a, x in enumerate(A):
                for y in A[a:]:
                    if x + y > self.n:
                        break
                    if x + y in S:
                        cl = self.clause(x, y, j)
                        if tuple(cl) not in seen:
                            seen.add(tuple(cl))
                            out.append(cl)
                            if len(out) >= limit:
                                return out
        return out

    def is_instance(self, clause):
        if any(lit > 0 or -lit not in self.inv for lit in clause):
            return False
        keys = [self.inv[-lit] for lit in clause]
        cols = {j for _, j in keys}
        nums = sorted(i for i, _ in keys)
        if len(cols) != 1 or len(set(nums)) != len(nums):
            return False
        if len(nums) == 2:
            return nums[1] == 2 * nums[0]
        return len(nums) == 3 and nums[0] + nums[1] == nums[2]

    def size(self):
        pairs = sum(1 for x in range(1, self.n + 1) for y in range(x, self.n + 1) if x + y <= self.n)
        return pairs * self.k

    def invariant_under(self, perm):
        """True if perm renames the colours the same way for every number (then it maps the family onto itself)."""
        sigma = {}
        for j in range(self.k):
            v = perm.get(self.c[1, j], self.c[1, j])
            if v not in self.inv or self.inv[v][0] != 1:
                return False
            sigma[j] = self.inv[v][1]
        if sorted(sigma.values()) != list(range(self.k)):
            return False
        moved = {v for v, w in perm.items() if v != w}
        if not moved <= set(self.inv):
            return False
        return all(perm.get(self.c[i, j], self.c[i, j]) == self.c[i, sigma[j]]
                   for i in range(1, self.n + 1) for j in range(self.k))

    def image_maps(self, kind):
        ts = [(j, j + 1) for j in range(self.k - 1)] if kind == 'adjacent' else \
            [(a, b) for a in range(self.k) for b in range(a + 1, self.k)]
        return [{a: b, b: a} for a, b in ts]

    def image(self, clause, g):
        keys = [self.inv[-lit] for lit in clause]
        return sorted(-self.c[i, g.get(j, j)] for i, j in keys)


def build(n=14, k=3):
    P = Problem(f'schur-{k}-{n}', KLASS,
                f'every {k}-colouring of 1..{n} has a monochromatic x + y = z')
    P.meta.update(n=n, k=k)
    c = {(i, j): P.var(('c', i, j)) for i in range(1, n + 1) for j in range(k)}
    enc = TrustItem('S-enc', 'L2', 'the encoding states the claim (sum-free clauses: a written subset, found by the '
                    'CEGAR loop)', 'a sum-free colouring satisfies every clause; each written sum-free clause was '
                    'checked to be an instance; a subset of a valid encoding is valid', 'spec')
    fc = P.family('colour', 'every number has a colour', trust='S-enc')
    for i in range(1, n + 1):
        P.add([c[i, j] for j in range(k)], fc)
    P.family('sum-free', 'no colour class contains x, y and x + y', kind='lazy', trust='S-enc',
             lazy=SumFree(c, n, k))
    P.add_trust(enc)

    def swap(a, b):
        return {c[i, j]: c[i, b if j == a else a] for i in range(1, n + 1) for j in (a, b)}
    P.symmetries.append(Symmetry('colours', [swap(j, j + 1) for j in range(k - 1)],
                                 'renaming the colours maps sum-free colourings to sum-free colourings',
                                 gen_names=[f'({j} {j + 1})' for j in range(k - 1)]))
    return P


COUNT_MODELS = {}


def lemma_candidates(P):
    return []


PIPELINES = {
    'spec': [],
    'lex-colours': ['symmetry:colours'],
    'lex-colours+lazy1000': ['symmetry:colours', 'lazy:1000'],
    'lex-colours+lazysym-all': ['symmetry:colours', 'lazysym:all'],
    'lex-colours+core': ['symmetry:colours', 'core'],
    'lex-colours+mined-lemma': ['symmetry:colours', 'lemma:mined'],
}
