"""Erdős Problem #609 for four colours, the (5,3,3) cover (class 'graph-frame').

Claim (UNSAT of the cover CNF): every graph G on 17 vertices with no closed walk of odd length <= 7, alpha(G) <= 8,
maximum degree 5, vertex 0 of degree 5 with BFS layers (|N1|,|N2|,|N3|,|Z|) = (5,5,3,3) (the frame), at most 5 ends
of 2-walks at each degree-5 vertex, at least 34 edges and the lex-leader labelling, is one of the 32 graphs of the
cover (data/erdos609-cover-graphs.txt). This is the finite claim of the Lean proof of f(4) = 7
(https://github.com/metavert-io/erdos-609-f4) that needs the largest certificate (96,262 hints).

Spec encoding: the Python form of that proof's CNF generator. Its clause families are those of the Lean generator
`E609Graph.ggen`, whose theorem `ggen_sound` proves every generated clause true for the canonical assignment of a
graph through a frame relabelling, and `exists_frame`, `exists_lexmin` and `lex_of_min` prove the frame and
lex-leader normal form: so the encoding and its symmetry breaking are trust level L1 (verified once in Lean for this
class). The SHA-256 of the lowered CNF is pinned in tests/test_encodings.py.
"""
import itertools
import os

from ..ir import Problem, Symmetry, TrustItem
from ..util import DATA

KLASS = 'graph-frame'
CLAIM = ('every frame-(5,5,3,3) graph on 17 vertices with odd girth > 7, alpha <= 8, max degree 5, <= 5 2-walk ends '
         'at degree-5 vertices, >= 34 edges and lex-leader labelling is one of the 32 cover graphs (Erdős #609, '
         'f(4) = 7, the (5,3,3) cover)')
LEX_LEVEL = 'L1'
N = 17
G1 = TrustItem('G-enc', 'L1', 'the graph encoding is sound (every clause family of ggen, incl. the cover\'s '
               'blocking clauses, is true for the canonical assignment of a graph through a frame relabelling)',
               'Lean: E609Graph.ggen_sound (proof/Erdos609_f4_eq_seven.lean in github.com/metavert-io/erdos-609-f4)',
               'spec')
G2 = TrustItem('G-nf', 'L1', 'frame and lex-leader normal form (transpositions inside the layers)',
               'Lean: E609Graph.exists_frame, exists_lexmin, lex_of_min (same file)', 'spec')

TAGS = {0: ('walk-ext', 'a walk of length d from r ending at v extends along an edge v-w'),
        1: ('walk-odd', 'no closed walk of odd length <= 7 (two walk ends joined by an edge)'),
        2: ('alpha', 'every 9-set spans an edge (alpha <= 8)'),
        3: ('nonpos', 'positions u >= w are not edges'),
        4: ('frame', 'the BFS frame of vertex 0: fixed edges and non-edges'),
        5: ('layer-adj', 'every N2 (N3) vertex has a neighbour in N1 (N2)'),
        6: ('totalizer', 'totalizer (lower outputs)'), 7: ('totalizer', 'totalizer (upper outputs)'),
        8: ('deg-le5', 'maximum degree 5'), 9: ('w2-le5', 'a degree-5 vertex has <= 5 ends of 2-walks'),
        10: ('w3', 'degree-5 vertex: <= 8 ends of 3-walks'), 11: ('emin', 'at least 34 edges'),
        12: ('lex', 'lex-leader chains'), 13: ('lex', 'lex-leader chains'), 14: ('lex', 'lex-leader chains'),
        15: ('lex', 'lex-leader chains'), 16: ('cover', 'G is not one of the 32 cover graphs')}


def build(s3=3, emin=34, cover=os.path.join(DATA, 'erdos609-cover-graphs.txt'), w3=False):
    P = Problem('erdos609-cover533', KLASS, CLAIM)
    P.meta.update(s3=s3, emin=emin, w3=w3)

    def layerOf(u):
        if u == 0:
            return 0
        if u <= 5:
            return 1
        if u <= 10:
            return 2
        if u <= 10 + s3:
            return 3
        return 4
    OK = {(1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 4)}
    TR = [(x, y) for x in range(17) for y in range(17) if x < y and 1 <= layerOf(x) and layerOf(x) == layerOf(y)]

    def sortpos(u, w): return 17 * u + w if u < w else 17 * w + u

    def tau(t, z):
        x, y = TR[t]
        return y if z == x else (x if z == y else z)

    def tpos(t, q): return sortpos(tau(t, q // 17), tau(t, q % 17)) if q // 17 < q % 17 else q
    def wof(v, i): return i if i < v else i + 1
    def xv(p): return 1 + p
    def xs(u, w): return xv(sortpos(u, w))
    def Rv(r, d, w): return 300 + 289 * (d - 2) + 17 * r + w
    def rv(r, d, w): return xs(r, w) if d == 1 else Rv(r, d, w)
    MOF = [16, 16, 17, 289]
    KOF = [6, 6, 8, 34]

    def inp(kind, v, i):
        return [lambda: xs(v, wof(v, i)), lambda: Rv(v, 2, wof(v, i)), lambda: Rv(v, 3, i), lambda: xv(i)][kind]()

    def Tv(kind, v, k, s): return 2000 + 35 * k + s if kind == 3 else 40000 + 9 * (64 * (17 * kind + v) + k) + s
    def ev(t, q): return 70000 + 290 * (17 * TR[t][0] + TR[t][1]) + q

    def tnode(m, k):
        if k <= 1:
            return (0, m)
        lo, hi = tnode(m, k // 2)
        mid = lo + (hi - lo) // 2
        return (lo, mid) if k % 2 == 0 else (mid, hi)

    def outL(kind, v, k, s):
        lo, hi = tnode(MOF[kind], k)
        return inp(kind, v, lo) if hi - lo == 1 else Tv(kind, v, k, s)
    pool = {}

    def sv(x):
        v = abs(x)
        if v not in pool:
            pool[v] = P.var(('s', v))
        return pool[v] if x > 0 else -pool[v]
    fam = {}

    def add(lits, tag):
        nm, meaning = TAGS[tag]
        if nm not in fam:
            fam[nm] = P.family(nm, meaning, trust='G-nf' if nm == 'lex' else 'G-enc',
                               kind='lexleader' if nm == 'lex' else 'spec')
        P.add([sv(l) for l in lits], fam[nm])
    for r in range(N):
        for d in (1, 2):
            for v in range(N):
                if d == 1 and v == r:
                    continue
                for w in range(N):
                    if w == v:
                        continue
                    add([-rv(r, d, v), -xs(v, w), Rv(r, d + 1, w)], 0)
        for d in (1, 2, 3):
            for v in range(N):
                if d == 1 and v == r:
                    continue
                for w in range(v + 1, N):
                    if d == 1 and w == r:
                        continue
                    add([-rv(r, d, v), -rv(r, d, w), -xs(v, w)], 1)
    for q in range(289):
        if q // 17 >= q % 17:
            add([-xv(q)], 3)
    for S in itertools.combinations(range(N), 9):
        add([xs(u, w) for u, w in itertools.combinations(S, 2)], 2)
    for u in range(N):
        for w in range(u + 1, N):
            if u == 0 and layerOf(w) == 1:
                add([xs(u, w)], 4)
            elif (layerOf(u), layerOf(w)) in OK:
                continue
            else:
                add([-xs(u, w)], 4)
    for w in range(N):
        if layerOf(w) == 2:
            add([xs(w, x) for x in range(N) if layerOf(x) == 1], 5)
        if layerOf(w) == 3:
            add([xs(w, x) for x in range(N) if layerOf(x) == 2], 5)

    def totalizer(kind, v):
        m, K = MOF[kind], KOF[kind]

        def bld(k):
            lo, hi = tnode(m, k)
            if hi - lo == 1:
                return
            bld(2 * k)
            bld(2 * k + 1)
            mid = lo + (hi - lo) // 2
            p, q = min(K, mid - lo), min(K, hi - mid)
            mm = min(K, hi - lo)
            for i in range(p + 1):
                for j in range(q + 1):
                    if 1 <= i + j <= mm:
                        c = [outL(kind, v, k, i + j)]
                        if i > 0:
                            c.append(-outL(kind, v, 2 * k, i))
                        if j > 0:
                            c.append(-outL(kind, v, 2 * k + 1, j))
                        add(c, 6)
                    if i + j + 1 <= mm:
                        c = [-outL(kind, v, k, i + j + 1)]
                        if i < p:
                            c.append(outL(kind, v, 2 * k, i + 1))
                        if j < q:
                            c.append(outL(kind, v, 2 * k + 1, j + 1))
                        add(c, 7)
        bld(1)
    for v in range(N):
        totalizer(0, v)
        totalizer(1, v)
        if w3:
            totalizer(2, v)
    totalizer(3, 0)
    for v in range(N):
        add([-outL(0, v, 1, 6)], 8)
        add([-outL(0, v, 1, 5), -outL(1, v, 1, 6)], 9)
        if w3:
            add([-outL(0, v, 1, 5), -outL(2, v, 1, 8)], 10)
    add([outL(3, 0, 1, emin)], 11)
    for t in range(len(TR)):
        seq = [q for q in range(289) if q // 17 < q % 17 and tpos(t, q) > q]
        add([ev(t, seq[0])], 15)
        for idx, q in enumerate(seq):
            tq = tpos(t, q)
            add([-ev(t, q), -xv(q), xv(tq)], 12)
            if idx + 1 < len(seq):
                qn = seq[idx + 1]
                add([-ev(t, q), -xv(q), -xv(tq), ev(t, qn)], 13)
                add([-ev(t, q), xv(q), xv(tq), ev(t, qn)], 14)
    if cover:
        with open(cover) as f:
            graphs = [line for line in f if line.strip()]
        for line in graphs:
            E = set(tuple(map(int, e.split('-'))) for e in line.split())
            add([(-xv(17 * u + w) if (u, w) in E else xv(17 * u + w)) for u in range(N) for w in range(u + 1, N)], 16)
    P.add_trust(G1)
    P.add_trust(G2)
    # structured edge variables for the count models: solver var of edge (u, w)
    P.meta['edge'] = {f'{u}-{w}': pool[xs(u, w)] for u in range(N) for w in range(u + 1, N) if xs(u, w) in pool}
    P.meta['layer'] = {u: layerOf(u) for u in range(N)}
    # declared symmetry: transpositions inside the layers acting on edge variables (for the precondition check)
    gens, names = [], []
    for (x, y) in TR:
        perm = {}
        ti = TR.index((x, y))
        for u in range(N):                      # edge variables
            for w in range(u + 1, N):
                a, b = tau(ti, u), tau(ti, w)
                s, t = xs(u, w), xs(a, b)
                if s in pool and t in pool and pool[s] != pool[t]:
                    perm[pool[s]] = pool[t]
        for r in range(N):                      # walk-end variables R(r, d, w), d = 2, 3
            for d in (2, 3):
                for w in range(N):
                    s, t = Rv(r, d, w), Rv(tau(ti, r), d, tau(ti, w))
                    if s in pool and t in pool and pool[s] != pool[t]:
                        perm[pool[s]] = pool[t]
        gens.append(perm)
        names.append(f'({x} {y})')
    P.symmetries.append(Symmetry('layers', gens, 'relabelling inside a BFS layer maps frame graphs to frame graphs '
                                 '(the walk, alpha and degree families are invariant; the cover lists labelled graphs)',
                                 gen_names=names))
    return P


# ---------------------------------------------------------------- count models -----------------------------------
def _atmost(P, lits, k, fi, tag):
    """At most k of lits, by a totalizer (only the clauses needed for 'at most'): out[j] = 'at least j+1 true'."""
    def rec(ls):
        if len(ls) == 1:
            return [ls[0]]
        a, b = rec(ls[:len(ls) // 2]), rec(ls[len(ls) // 2:])
        m = min(k + 1, len(a) + len(b))
        out = [P.var((tag, len(P.clauses), j)) for j in range(m)]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                s = i + j
                if s == 0 or s > m:
                    continue
                c = [out[s - 1]]
                if i:
                    c.append(-a[i - 1])
                if j:
                    c.append(-b[j - 1])
                P.add(c, fi)
        return out
    out = rec(list(lits))
    if len(out) > k:
        P.add([-out[k]], fi)


def layercap(P0, D=5):
    """Layer-pair edge counts under the degree budgets (proposed by Codex):
    e(N1,N2) <= (D-1)|N1|, e(N1,N2) + e(N2,N3) <= D|N2|, e(N2,N3) + e(N3,Z) <= D|N3| (one-line consequences of
    maximum degree D and the frame: N1 vertices have one edge to 0 and none inside N1; N2, N3 have no edges inside
    their layer)."""
    P = P0.copy()
    lay, E = P.meta['layer'], P.meta['edge']
    L = {i: [u for u in range(N) if lay[u] == i] for i in range(5)}

    def grp(a, b):
        return [E[f'{min(u, w)}-{max(u, w)}'] for u in L[a] for w in L[b] if f'{min(u, w)}-{max(u, w)}' in E]
    fi = P.family('layercap', 'layer-pair edge counts under the degree budgets', kind='implied', origin='count:layercap',
                  trust='C-layercap')
    for lits, cap in ((grp(1, 2), (D - 1) * len(L[1])), (grp(1, 2) + grp(2, 3), D * len(L[2])),
                      (grp(2, 3) + grp(3, 4), D * len(L[3]))):
        if cap < len(lits):
            _atmost(P, lits, cap, fi, 'lc')
    P.add_trust(TrustItem('C-layercap', 'L4', f'e(N1,N2) <= {(D - 1) * len(L[1])}, e(N1,N2) + e(N2,N3) <= '
                          f'{D * len(L[2])}, e(N2,N3) + e(N3,Z) <= {D * len(L[3])}',
                          f'every vertex has degree <= {D}; an N1 vertex spends one edge on vertex 0 and has no N1 '
                          'neighbour; N2 and N3 vertices have no neighbour in their own layer (frame)', 'count:layercap'))
    return P


COUNT_MODELS = {
    'layercap': (layercap, 'layer-pair edge counts under the degree budgets (proposed by Codex)'),
}


def lemma_candidates(P):
    return []


PIPELINES = {
    'baseline': [],
    'seeds12': ['seeds:12'],
    'core': ['core'],
    'core+core': ['core', 'core'],
    'layercap': ['count:layercap'],
    'layercap+core': ['count:layercap', 'core'],
    'symmetry-layers': ['symmetry:layers'],
    'mined-lemma': ['lemma:mined'],
    'core+mined-lemma': ['core', 'lemma:mined'],
}

BASELINE = 'baseline'
