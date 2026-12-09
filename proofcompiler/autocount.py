"""Automatic count-model proposals (the `count:amo-groups[-replace]` and `count:amo-min[-replace]` passes).

Signature it looks for (the one core mining finds in the Steinhaus bin encoding and in pigeonhole-like CNFs): a
cardinality constraint "at least k of X" whose inputs X are tied by many pairwise exclusion clauses (-a or -b), and a
proof whose hints are dominated by those exclusions (a pigeonhole-style count done by resolution).

Proposal: partition X into cliques of the exclusion graph (greedy, highest degree first; or a minimum clique cover
from maximal cliques and a set-cover ILP), give each group G an indicator g_G with g_G -> OR(G), and state "at least
k of the indicators" (python-sat totalizer). Optionally drop the original counter ('replace').

Per-instance soundness check (L2), run on every proposal before it is used:
  (1) the groups partition X;
  (2) every pair (a, b) inside a group has the clause (-a or -b) in the CNF itself (so |S n G| <= 1 in every model);
  (3) the new clauses are exactly: g_G -> OR(G) per group, and the totalizer for >= k over the indicators.
Then in any model, setting g_G = [S n G non-empty] satisfies the new clauses, because sum_G g_G = sum_G |S n G| =
|S| >= k by (1) and (2). So the new CNF has a model whenever the old one does (the converse is not needed).
"""


def conflict_graph(P, X):
    Xs = set(X)
    adj = {x: set() for x in X}
    fixed_true, fixed_false = set(), set()
    pairs = set()
    for c in P.clauses:
        if len(c) == 2 and c[0] < 0 and c[1] < 0 and -c[0] in Xs and -c[1] in Xs:
            a, b = -c[0], -c[1]
            adj[a].add(b)
            adj[b].add(a)
            pairs.add((min(a, b), max(a, b)))
        elif len(c) == 1 and abs(c[0]) in Xs:
            (fixed_true if c[0] > 0 else fixed_false).add(abs(c[0]))
    return adj, pairs, fixed_true, fixed_false


def clique_partition(X, adj, drop=()):
    """Greedy partition of X (minus `drop`) into cliques of the exclusion graph."""
    left = [x for x in X if x not in set(drop)]
    order = sorted(left, key=lambda x: -len(adj[x] & set(left)))
    done, groups = set(), []
    for v in order:
        if v in done:
            continue
        G = [v]
        for u in order:
            if u not in done and u != v and all(u in adj[w] for w in G):
                G.append(u)
        for u in G:
            done.add(u)
        groups.append(sorted(G))
    return groups


def ilp_partition(X, adj, pairs, drop=()):
    """Minimum clique cover of the exclusion graph (maximal cliques + set-cover ILP, HiGHS), made a partition by
    assigning each vertex to the first chosen clique that contains it (a subset of a clique is a clique)."""
    import networkx as nx
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    free = [x for x in X if x not in set(drop)]
    G = nx.Graph()
    G.add_nodes_from(free)
    G.add_edges_from((a, b) for a, b in pairs if a in G and b in G)
    cl = [sorted(C) for C in nx.find_cliques(G)]
    idx = {x: i for i, x in enumerate(free)}
    A = np.zeros((len(free), len(cl)))
    for j, C in enumerate(cl):
        for x in C:
            A[idx[x], j] = 1
    r = milp(c=np.ones(len(cl)), constraints=LinearConstraint(A, 1, np.inf), integrality=np.ones(len(cl)),
             bounds=Bounds(0, 1), options={'time_limit': 60})
    chosen = [cl[j] for j in range(len(cl)) if r.x is not None and r.x[j] > 0.5]
    seen, groups = set(), []
    for C in sorted(chosen, key=len, reverse=True):
        G2 = [x for x in C if x not in seen]
        if G2:
            groups.append(G2)
            seen.update(G2)
    return groups


def propose(P, X, k, replace_family=None, name='amo-groups', method='greedy'):
    """Returns (Q, info): Q is a copy of P with the grouped counter (family `name`) and its trust item C-<name>
    added. Raises ValueError if the soundness check fails."""
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from .ir import TrustItem
    adj, pairs, ft, ff = conflict_graph(P, X)
    groups = clique_partition(X, adj, drop=ff) if method == 'greedy' else ilp_partition(X, adj, pairs, drop=ff)
    # (1) partition of X minus the variables fixed false (those contribute nothing to any count)
    cover = sorted(x for G in groups for x in G)
    if cover != sorted(set(X) - ff) or len(cover) != len(set(cover)):
        raise ValueError('the groups do not partition the counter\'s inputs')
    # (2) every in-group pair excluded by a clause of the CNF
    for G in groups:
        for i, a in enumerate(G):
            for b in G[i + 1:]:
                if (min(a, b), max(a, b)) not in pairs:
                    raise ValueError(f'group pair {a},{b} has no exclusion clause')
    Q = P.copy()
    if replace_family:
        keep = [(c, f) for c, f in zip(Q.clauses, Q.fam) if Q.families[f].name != replace_family]
        Q.clauses = [c for c, f in keep]
        Q.fam = [f for c, f in keep]
    fi = Q.family(name, f'at least {k} of {len(groups)} exclusion-clique indicators', kind='implied',
                  origin=f'count:{name}', trust='C-' + name)
    ind = []
    for G in groups:
        if len(G) == 1:
            ind.append(G[0])
            continue
        g = Q.var(('grp', tuple(G)))
        Q.add([-g] + G, fi)
        ind.append(g)
    if k > len(ind):
        # fewer groups than k: no model of the input has k true inputs (one per group at most), so the
        # constraint is false; written as two contradictory units on a fresh variable
        z = Q.var(('grp-false',))
        Q.add([z], fi)
        Q.add([-z], fi)
    elif k > 0:
        pool = IDPool(start_from=Q.nv + 1)
        card = CardEnc.atleast(lits=ind, bound=k, vpool=pool, encoding=EncType.totalizer)
        for c in card.clauses:
            Q.add(c, fi)
        Q.nv = max(Q.nv, pool.top)
    sizes = sorted((len(G) for G in groups), reverse=True)
    item = TrustItem('C-' + name, 'L2', f'at least {k} of the {len(groups)} exclusion-clique indicators '
                     f'(groups of X, sizes {sizes[:8]}...)',
                     'each group is a clique of exclusion clauses present in the CNF (checked), and the groups '
                     'partition X, so |S| = sum_G |S n G| <= sum_G [S n G non-empty]; the class declares that X '
                     'holds at least k true variables in every counterexample, and the at-least-k totalizer over the '
                     'indicators (python-sat) is trusted to accept every assignment with k of them true',
                     f'count:{name}', evidence=f'{len(groups)} groups, {sum(len(G) * (len(G) - 1) // 2 for G in groups)} '
                     f'in-group pairs each matched to a binary clause of the input CNF; {len(ff)} inputs fixed false '
                     f'dropped' + (f'; original family {replace_family} removed' if replace_family else ''))
    Q.add_trust(item)
    info = dict(groups=len(groups), largest=sizes[:6], singletons=sum(1 for s in sizes if s == 1),
                replaced=replace_family, fixed_false=len(ff), fixed_true=len(ft))
    return Q, info
