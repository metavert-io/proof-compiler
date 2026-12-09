"""Any DIMACS CNF file as a problem (class 'dimacs'), for the passes that need no problem knowledge.

Usage: `bin/proof-compiler bench dimacs --build path=FILE.cnf` (or `run dimacs core --build path=FILE.cnf`). The whole
file is one family, trusted as given (L4: "the CNF encodes the claim" is the file author's statement). Core re-solves,
seed sweeps, mined lemmas and relaxations work on it; symmetry, count and lazy passes need a problem module that
knows the structure. Runs of different files share the 'dimacs' records, so give each file its own runs folder
(PROOF_COMPILER_RUNS=...).
"""
import os

from ..ir import Problem, TrustItem

KLASS = 'dimacs'
BASELINE = 'spec'


def read_dimacs(path):
    """(number of variables, clauses) of a DIMACS CNF file; clauses may span lines, comments start with 'c'."""
    nv, clauses, cur = 0, [], []
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0] == 'c' or t[0].startswith('%'):
                continue
            if t[0] == 'p':
                nv = int(t[2])
                continue
            for x in map(int, t):
                if x == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(x)
                    nv = max(nv, abs(x))
    if cur:
        clauses.append(cur)
    return nv, clauses


def build(path=None):
    if not path:
        raise SystemExit('the dimacs problem needs --build path=FILE.cnf')
    nv, clauses = read_dimacs(path)
    name = os.path.basename(path)
    P = Problem(name, KLASS, f'the CNF {name} is unsatisfiable')
    P.meta['path'] = os.path.abspath(path)
    for _ in range(nv):
        P.var()
    fi = P.family('input', f'the clauses of {name}', trust='IN')
    for c in clauses:
        P.add(c, fi)
    P.add_trust(TrustItem('IN', 'L4', f'{name} encodes the claim', 'the statement of whoever wrote the file', 'spec'))
    return P


COUNT_MODELS = {}


def lemma_candidates(P):
    return []


PIPELINES = {
    'spec': [],
    'seeds12': ['seeds:12'],
    'core': ['core'],
    'mined-lemma': ['lemma:mined'],
    'core+mined-lemma': ['core', 'lemma:mined'],
}
