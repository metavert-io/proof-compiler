"""The odd-level Steinhaus problem at L = 39 (MathOverflow question 152722; class 'interval-placement').

Claim: there are no points x_1..x_39 in [0,1) such that for every odd level n = 11..39 the first n points lie in
distinct bins [k/n, (k+1)/n) (UNSAT at L = 39 shows that no sequence passes every odd level up to 39; the
answer to the question is 37).

Spec encoding: the bin encoding, y[i,n,k] = "point i lies in bin k of level n" (the SHA-256 of every lowered CNF
below is pinned in tests/test_encodings.py). Declared symmetries: the point permutations inside entry groups
({1..11}, {12,13}, ..., {38,39}) and the reflection x -> 1 - x. Count models (for the count re-encoding pass): the
prefix-count encoding (route B) and the projection with the capacity families (routes D2, D3), each with its
soundness lemmas (E1-E5). Route names follow BENCHMARKS.md.
"""
import itertools as it
from fractions import Fraction as Fr
from math import floor

from ..ir import Problem, Symmetry, TrustItem

KLASS = 'interval-placement'
CLAIM = ('no x_1..x_39 in [0,1) with, for every odd n = 11..39, x_1..x_n in pairwise distinct bins [k/n,(k+1)/n) '
         '(mo-152722 at L = 39; UNSAT => odd-level Steinhaus number < 39)')


def meets(n, k, m, l):
    return Fr(k, n) < Fr(l + 1, m) and Fr(l, m) < Fr(k + 1, n)


T0 = TrustItem('T0', 'L4', 'level relaxation: imposing only the odd levels 11..39 enlarges the solution set',
               'a real configuration satisfies every level, in particular these', 'spec')
T1 = TrustItem('T1', 'L4', 'the bin encoding is sound: a real configuration gives a model of the bin CNF',
               'put y[i,n,k] = [x_i in [k/n,(k+1)/n)]: one bin per point and level (palo/pamo), distinct bins '
               '(bamo), every bin of level n holds one of x_1..x_n (balo, pigeonhole), and a point in bin k of level '
               'n is in a bin of level m that meets it (sup/supr)', 'spec')


def build(L=39, levels=None):
    """The bin encoding without any symmetry breaking, in a fixed clause order."""
    lv = sorted(levels) if levels else list(range(11, L + 1, 2))
    P = Problem(f'mo-152722-L{L}', KLASS, CLAIM)
    P.meta.update(L=L, levels=lv)
    y = {}
    for n in lv:
        for i in range(1, n + 1):
            for k in range(n):
                y[i, n, k] = P.var(('y', i, n, k))
    P.meta['nv_bins'] = P.nv
    F = {nm: P.family(nm, m, trust='T1') for nm, m in [
        ('palo', 'point i lies in some bin of level n'), ('pamo', 'point i lies in at most one bin of level n'),
        ('balo', 'bin k of level n holds one of x_1..x_n'), ('bamo', 'bin k of level n holds at most one of x_1..x_n'),
        ('sup', 'a point in bin k of level n lies in a level-m bin meeting it (m > n)'),
        ('supr', 'a point in bin l of level m lies in a level-n bin meeting it (m > n)')]}
    for n in lv:
        for i in range(1, n + 1):
            P.add([y[i, n, k] for k in range(n)], F['palo'])
            for k in range(n):
                for k2 in range(k + 1, n):
                    P.add([-y[i, n, k], -y[i, n, k2]], F['pamo'])
        for k in range(n):
            P.add([y[i, n, k] for i in range(1, n + 1)], F['balo'])
            for i in range(1, n + 1):
                for i2 in range(i + 1, n + 1):
                    P.add([-y[i, n, k], -y[i2, n, k]], F['bamo'])
    for a, n in enumerate(lv):
        for m in lv[a + 1:]:
            for i in range(1, n + 1):
                for k in range(n):
                    P.add([-y[i, n, k]] + [y[i, m, l] for l in range(m) if meets(n, k, m, l)], F['sup'])
                for l in range(m):
                    P.add([-y[i, m, l]] + [y[i, n, k] for k in range(n) if meets(n, k, m, l)], F['supr'])
    P.add_trust(T0)
    P.add_trust(T1)
    P.meta['y'] = None          # (rebuilt on demand; not deep-copied)
    _declare_symmetries(P, lv, y)
    return P


def _declare_symmetries(P, lv, y):
    groups = [list(range(1, lv[0] + 1))] + [[n - 1, n] for n in lv[1:]]
    gens, gnames = [], []
    for g in groups:
        for a, b in zip(g, g[1:]):
            perm = {}
            for (i, n, k), v in y.items():
                if i in (a, b):
                    j = b if i == a else a
                    perm[v] = y[j, n, k]
            gens.append(perm)
            gnames.append(f'({a} {b})')
    # lex chain prefix: the variables of each point at the level where its group enters
    first = {}
    for (i, n, k), v in y.items():
        first.setdefault(i, n)
    prefix = {v for (i, n, k), v in y.items() if n == max(first[i], lv[0]) and n == min(m for m in lv if m >= i)}
    P.symmetries.append(Symmetry(
        'points', gens,
        'the condition at level n depends only on the set {x_1..x_n}; every imposed level contains all of '
        'x_1..x_11 and each pair {x_2m, x_2m+1} wholly or not at all, so permuting points inside an entry group maps '
        'configurations to configurations', prefix=prefix, gen_names=gnames))
    refl = {v: y[i, n, n - 1 - k] for (i, n, k), v in y.items() if n - 1 - k != k}
    P.symmetries.append(Symmetry(
        'reflection', [refl], 'x -> 1 - x maps bin k of level n to bin n-1-k and configurations to configurations',
        normal_form='reflection-top', gen_names=['x->1-x']))


def normal_form(P, sym, name):
    """Class-supplied WLOG clauses. 'reflection-top': x_1 lies in the left half at the top level
    (bins 0..(top-1)/2), justified by the reflection (T2)."""
    assert name == 'reflection-top'
    top = P.meta['levels'][-1]
    yv = {nm[1:]: v for v, nm in P.names.items() if nm[0] == 'y'}
    cls = [[-yv[1, top, k]] for k in range((top + 1) // 2, top)]
    item = TrustItem('T2', 'L4', 'reflection WLOG: x_1 lies in bins 0..%d of level %d' % ((top - 1) // 2, top),
                     'if a configuration has x_1 in the right half, its mirror image x -> 1 - x is a configuration '
                     'with x_1 in the left half (the middle bin maps to itself)', 'symmetry:reflection')
    return cls, item


# ---------------------------------------------------------------- count models (re-encodings) --------------------
E1 = TrustItem('E1', 'L4', 'count encoding: u_n(r) = S_n(r) - floor(n r) in {0,1}, b_p(r) = [x_p < r] satisfy '
               'bound, monotonicity, step and top clauses for every real configuration',
               'S_n(k/n) = k exactly (one point per level-n bin) so u_n is 0 or 1 and 0 at k/n; S_n and b_p are '
               'nondecreasing in r; S_{n+2} = S_n + b_{n+1} + b_{n+2}; each level-39 bin holds at most one of '
               'x_1..x_37', 'count:prefix')
E2 = TrustItem('E2', 'L4', 'projection: the pair count D_n(r) = d + u_{n+2}(r) - u_n(r) lies in {0,1,2} and is '
               'nondecreasing in r', 'D_n(r) = b_{n+1}(r) + b_{n+2}(r) (reconstruction b = [D >= 1], [D >= 2])',
               'count:projection')
E3 = TrustItem('E3', 'L4', 'upper capacity: S_m(b) - S_m(a) <= l - k for a = k/N < b = l/N, m < N',
               'the l - k level-N bins in [a,b) hold at most one point of {x_1..x_N} each', 'count:projection')
E4 = TrustItem('E4', 'L4', 'lower capacity: S_N(b) - S_N(a) >= l - k for a = k/m < b = l/m, m < N',
               'S_m(b) - S_m(a) = l - k exactly and {x_1..x_m} is a subset of {x_1..x_N}', 'count:projection')
E5 = TrustItem('E5', 'L4', 'S_m - S_n is nondecreasing in r (n < m)', 'it counts x_{n+1..m} below r',
               'count:projection')


def _grid(T, C):
    LV = list(range(11, T + 1, 2))
    R = sorted({Fr(k, n) for n in LV for k in range(1, floor(C * n) + 1)})
    return LV, R


def _prime(valid, k):
    imp = []
    for sig in it.product((0, 1, -1), repeat=k):
        cl = [(j, s) for j, s in enumerate(sig) if s]
        if cl and all(any((v[j] == 1) == (s > 0) for j, s in cl) for v in valid):
            imp.append(cl)
    return [c for c in imp if not any(set(o) < set(c) for o in imp)]


def count_prefix(P0, T=39, C=Fr(5, 18)):
    """Route B: u[n,t] for n = 11..T-2 and b[p,t] for both arrivals of every pair (proposed by Gemini as a
    prefix-count re-encoding; this form, with both arrivals and no symmetry step, is Claude's variant)."""
    LV, R = _grid(T, C)
    M = len(R)
    P = Problem(P0.name + '-count', KLASS, P0.claim)
    P.meta.update(P0.meta)
    P.meta.update(encoding='prefix', T=T, C=str(C), R=[str(r) for r in R])
    u, b = {}, {}
    ulev = [n for n in LV if n <= T - 2]
    for n in ulev:
        for t in range(M):
            u[n, t] = P.var(('u', n, str(R[t])))
    pts = list(range(12, T - 1))
    for p in pts:
        for t in range(M):
            b[p, t] = P.var(('b', p, str(R[t])))
    f = {nm: P.family(nm, m, trust='E1', origin='count:prefix') for nm, m in [
        ('bound', 'u_n(k/n) = 0'), ('monou', 'u_n nondecreasing where floor(n r) is constant'),
        ('monob', 'b_p nondecreasing in r'), ('step', 'u_{n+2} + d = u_n + b_{n+1} + b_{n+2}'),
        ('top', 'level-T bins hold at most one of x_1..x_{T-2}')]}
    for n in ulev:
        for t in range(M):
            if (R[t] * n).denominator == 1:
                P.add([-u[n, t]], f['bound'])
            if t + 1 < M and floor(n * R[t]) == floor(n * R[t + 1]):
                P.add([-u[n, t], u[n, t + 1]], f['monou'])
    for p in pts:
        for t in range(M - 1):
            P.add([-b[p, t], b[p, t + 1]], f['monob'])
    for n in ulev:
        if n + 2 > T - 2:
            continue
        for t in range(M):
            d = floor((n + 2) * R[t]) - floor(n * R[t])
            V = [u[n, t], u[n + 2, t], b[n + 1, t], b[n + 2, t]]
            for vals in it.product((0, 1), repeat=4):
                U, U2, B1, B2 = vals
                if U2 + d != U + B1 + B2:
                    P.add([(-v if x else v) for v, x in zip(V, vals)], f['step'])
    top = T - 2
    for l in range(1, T):
        if Fr(l + 1, T) > C or Fr(l, T) not in R or Fr(l + 1, T) not in R:
            continue
        P.add([-u[top, R.index(Fr(l + 1, T))], u[top, R.index(Fr(l, T))]], f['top'])
    P.add_trust(T0)
    P.add_trust(E1)
    P.lineage = list(P0.lineage)
    return P


def count_projection(P0, T=39, C=Fr(5, 18), cap=False, capup=False, mono=False):
    """The projection (proposed by Codex: only the pair counts matter), optionally with the upper capacity family
    (`cap`, Codex), the lower capacity family (`capup`, Claude) and the family 'S_m - S_n nondecreasing in r'
    (`mono`, proposed by Gemini and completed by Claude). Route D2 = cap + capup, route D3 = D2 + mono."""
    LV, R = _grid(T, C)
    M = len(R)
    P = Problem(P0.name + '-proj', KLASS, P0.claim)
    P.meta.update(P0.meta)
    P.meta.update(encoding='projection', T=T, C=str(C), cap=cap, capup=capup, mono=mono)
    ulev = [n for n in LV if n <= T - 2]
    u = {}
    for n in ulev:
        for t in range(M):
            u[n, t] = P.var(('u', n, str(R[t])))
    fam = {}

    def F(nm, meaning, trust):
        if nm not in fam:
            fam[nm] = P.family(nm, meaning, trust=trust, origin='count:projection')
        return fam[nm]
    for n in ulev:
        for t in range(M):
            if (R[t] * n).denominator == 1:
                P.add([-u[n, t]], F('bound', 'u_n(k/n) = 0', 'E1'))
            if t + 1 < M and floor(n * R[t]) == floor(n * R[t + 1]):
                P.add([-u[n, t], u[n, t + 1]], F('monou', 'u_n nondecreasing', 'E1'))
    for n in ulev:
        if n + 2 > T - 2:
            continue
        for t in range(M):
            d = floor((n + 2) * R[t]) - floor(n * R[t])
            V = [u[n, t], u[n + 2, t]]
            valid = [v for v in it.product((0, 1), repeat=2) if 0 <= d + v[1] - v[0] <= 2]
            for cl in _prime(valid, 2):
                P.add([(V[j] if s > 0 else -V[j]) for j, s in cl], F('range', 'D_n(r) in {0,1,2}', 'E2'))
            if t + 1 < M:
                d2 = floor((n + 2) * R[t + 1]) - floor(n * R[t + 1])
                V4 = [u[n, t], u[n + 2, t], u[n, t + 1], u[n + 2, t + 1]]
                valid = [v for v in it.product((0, 1), repeat=4)
                         if 0 <= d + v[1] - v[0] <= 2 and 0 <= d2 + v[3] - v[2] <= 2 and
                         d + v[1] - v[0] <= d2 + v[3] - v[2]]
                for cl in _prime(valid, 4):
                    P.add([(V4[j] if s > 0 else -V4[j]) for j, s in cl], F('dmono', 'D_n nondecreasing in r', 'E2'))
    top = T - 2
    for l in range(1, T):
        if Fr(l + 1, T) > C or Fr(l, T) not in R or Fr(l + 1, T) not in R:
            continue
        P.add([-u[top, R.index(Fr(l + 1, T))], u[top, R.index(Fr(l, T))]], F('top', 'level-T bins: at most one', 'E1'))
    P.add_trust(T0)
    P.add_trust(E1)
    P.add_trust(E2)
    if cap:
        seen = set()
        for m in ulev:
            for N in LV:
                if N <= m:
                    continue
                ends = [r for r in R if (N * r).denominator == 1]
                for x, yy in it.combinations(ends, 2):
                    h = int(N * (yy - x))
                    if floor(m * yy) - floor(m * x) == h and (m, x, yy) not in seen:
                        seen.add((m, x, yy))
                        P.add([-u[m, R.index(yy)], u[m, R.index(x)]], F('cap', 'S_m(b) - S_m(a) <= l - k', 'E3'))
        P.add_trust(E3)
    if capup:
        for m in ulev:
            ends = [r for r in R if (m * r).denominator == 1]
            for N in ulev:
                if N <= m:
                    continue
                for x, yy in it.combinations(ends, 2):
                    h = int(m * (yy - x))
                    if floor(N * yy) - floor(N * x) == h:
                        P.add([u[N, R.index(yy)], -u[N, R.index(x)]], F('capup', 'S_N(b) - S_N(a) >= l - k', 'E4'))
        P.add_trust(E4)
    if mono:
        for n in ulev:
            for m in ulev:
                if m <= n:
                    continue
                dd = [floor(m * R[t]) - floor(n * R[t]) for t in range(M)]
                for t1 in range(M):
                    for t2 in range(t1 + 1, M):
                        if dd[t1] - dd[t2] == 1:
                            g = F('diffmono', 'S_m - S_n nondecreasing in r', 'E5')
                            P.add([u[n, t1], u[m, t2]], g)
                            P.add([-u[m, t1], -u[n, t2]], g)
                            P.add([-u[n, t2], u[n, t1]], g)
                            P.add([-u[m, t1], u[m, t2]], g)
                            g2 = F('diffmono+', 'S_m - S_n nondecreasing in r (the two completing clauses)', 'E5')
                            P.add([-u[m, t1], u[n, t1]], g2)
                            P.add([-u[n, t2], u[m, t2]], g2)
        P.add_trust(E5)
    P.lineage = list(P0.lineage)
    return P


COUNT_MODELS = {
    'prefix': (lambda P: count_prefix(P), 'route B: prefix counts u, b (E1)'),
    'projection': (lambda P: count_projection(P), 'projection (E1, E2)'),
    'projection+cap': (lambda P: count_projection(P, cap=True, capup=True), 'route D2: projection + capacities (E1-E4)'),
    'projection+cap+mono': (lambda P: count_projection(P, cap=True, capup=True, mono=True),
                            'route D3: D2 + S_m - S_n nondecreasing (E1-E5)'),
}


# ---------------------------------------------------------------- lemma candidates --------------------------------
def lemma_candidates(P):
    """Class-provided lemma candidates for the certified-lemma pass.
    'H1' on the prefix-count encoding: at most one of x_{n+1}, x_{n+2} lies below r0 = max R (proposed by Gemini,
    certified on 13 two-threshold count CNFs). 'C3-bins' on the bin encoding: at most one new point of each pair
    below (n-1)/(2n) at level n+2: a counting statement over one-hot variables (its certificates measured 23,805
    to 24.7M hints), kept as the example a failure signature screens out."""
    out = []
    if P.meta.get('encoding') == 'prefix':
        R = [Fr(r) for r in P.meta['R']]
        t0 = len(R) - 1
        bv = {(nm[1], nm[2]): v for v, nm in P.names.items() if nm[0] == 'b'}
        cls = []
        for n in range(11, 36, 2):
            if (n + 1, str(R[t0])) in bv and (n + 2, str(R[t0])) in bv:
                cls.append([-bv[n + 1, str(R[t0])], -bv[n + 2, str(R[t0])]])
        out.append(dict(name='H1', kind='count-local', clauses=cls, certify=h1_certificates,
                        statement='at most one of x_{n+1}, x_{n+2} lies below %s (n = 11..35)' % R[t0]))
    if P.meta.get('encoding') is None and 'nv_bins' in P.meta:
        out.append(dict(name='C3-bins', kind='cardinality-over-onehot', clauses=None, certify=None,
                        statement='at most one of x_{n+1}, x_{n+2} below (n-1)/(2n) (bin encoding)'))
    return out


def h1_certificates(P, workdir):
    """13 count CNFs: levels {n, n+2}, thresholds {8/29, (n-1)/(2n)}, E1 families, and NOT(lemma).
    Returns a list of CNF paths (each must be UNSAT)."""
    import os
    r0 = Fr(8, 29)
    paths = []
    for n in range(11, 36, 2):
        rs = Fr(n - 1, 2 * n)
        Rg = [r0, rs]
        nv = 0
        u, b = {}, {}
        for lev in (n, n + 2):
            for t in range(2):
                nv += 1
                u[lev, t] = nv
        for p in (n + 1, n + 2):
            for t in range(2):
                nv += 1
                b[p, t] = nv
        cls = []
        for lev in (n, n + 2):
            for t in range(2):
                if (Rg[t] * lev).denominator == 1:
                    cls.append([-u[lev, t]])
            if floor(lev * Rg[0]) == floor(lev * Rg[1]):
                cls.append([-u[lev, 0], u[lev, 1]])
        for p in (n + 1, n + 2):
            cls.append([-b[p, 0], b[p, 1]])
        for t in range(2):
            d = floor((n + 2) * Rg[t]) - floor(n * Rg[t])
            V = [u[n, t], u[n + 2, t], b[n + 1, t], b[n + 2, t]]
            for vals in it.product((0, 1), repeat=4):
                if vals[1] + d != vals[0] + vals[2] + vals[3]:
                    cls.append([(-v if x else v) for v, x in zip(V, vals)])
        cls += [[b[n + 1, 0]], [b[n + 2, 0]]]
        pth = os.path.join(workdir, f'h1-{n}.cnf')
        with open(pth, 'w') as f:
            f.write(f'p cnf {nv} {len(cls)}\n')
            for c in cls:
                f.write(' '.join(map(str, c)) + ' 0\n')
        paths.append(pth)
    return paths


PIPELINES = {
    'baseline': ['symmetry:reflection:nf'],
    'lex-points': ['symmetry:points'],
    'lex-points+core': ['symmetry:points', 'core'],
    'reflection+lex-points': ['symmetry:reflection:nf', 'symmetry:points'],
    'count-prefix': ['count:prefix'],
    'count-prefix+H1': ['count:prefix', 'lemma:H1'],
    'count-prefix+core': ['count:prefix', 'core'],
    'count-projection': ['count:projection'],
    'count-D2': ['count:projection+cap'],
    'count-D3': ['count:projection+cap+mono'],
    'count-D2+core': ['count:projection+cap', 'core'],
    'lex-points+mined-lemma': ['symmetry:points', 'lemma:mined'],
    'C3-lemma-on-bins': ['symmetry:points', 'lemma:C3-bins'],
}

BASELINE = 'baseline'
