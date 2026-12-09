"""Lowering lazy families: a counterexample-guided loop (CEGAR) that writes instances until the CNF is UNSAT.

Solve the clauses written so far (CaDiCaL through python-sat; this solver is not trusted); if there is a model, ask
each lazy family for instances the model violates (`LazyFamily.separate`) and add them; repeat until UNSAT. With
the `lazysym` pass, every new instance is also written with its images under the family's structure maps. At the end
every written clause is checked to be an instance of its family (`LazyFamily.is_instance`, a per-instance check,
trust level L2). The written CNF is a subset of the full encoding, so its UNSAT proves the claim; the proof of that
UNSAT comes from the backend like any other (CaDiCaL -> lrat-trim -> cake_lpr), not from this loop.

Parameters (problem meta): `cegar_limit` (instances written per family and round, default 12; the `lazy:N` pass),
`cegar_images` (`lazysym:adjacent|all`), `cegar_budget_s` (time limit, default 300 s), `cegar_solver` (a python-sat
solver name, default cadical195).
"""
import copy
import sys
import time


def materialise(P, ctx=None, limit=None, max_rounds=200000):
    """Write instances of every lazy family of P (in place) until the written CNF is UNSAT. Raises RuntimeError when
    the budget runs out, when a model violates no instance (the claim would be false), or when a written clause
    fails its instance check."""
    from pysat.solvers import Solver
    limit = limit or P.meta.get('cegar_limit', 12)
    for fi, fam in enumerate(P.families):
        if fam.lazy is None or getattr(fam, 'lazy_done', False):
            continue
        lazy = fam.lazy
        t0 = time.time()
        s = Solver(name=P.meta.get('cegar_solver', 'cadical195'), bootstrap_with=[c for c in P.clauses])
        rounds = added = 0
        budget = P.meta.get('cegar_budget_s', 300)
        written = set()
        maps = lazy.image_maps(P.meta['cegar_images']) if P.meta.get('cegar_images') else []
        try:
            while s.solve():
                rounds += 1
                if time.time() - t0 > budget:
                    raise RuntimeError(f'CEGAR lowering budget {budget} s exceeded ({rounds} rounds, {added} instances)')
                new = lazy.separate({v for v in s.get_model() if v > 0}, limit)
                if not new:
                    raise RuntimeError(f'counterexample: a model violates no instance of {fam.name} '
                                       f'(the claim would be false)')
                if maps:                       # the lazysym pass: also write the images of every new instance
                    imgs, keys = [], {tuple(c) for c in new}
                    for c in new:
                        for g in maps:
                            ci = lazy.image(c, g)
                            if ci is not None and tuple(ci) not in keys and tuple(ci) not in written:
                                keys.add(tuple(ci))
                                imgs.append(ci)
                    new = new + imgs
                for c in new:
                    if tuple(c) in written:
                        continue
                    written.add(tuple(c))
                    s.add_clause(c)
                    P.add(c, fi)
                    added += 1
                if rounds % 500 == 0:
                    print(f'    CEGAR {fam.name}: {rounds} rounds, {added} instances, {time.time() - t0:.0f} s',
                          file=sys.stderr, flush=True)
                if rounds >= max_rounds:
                    raise RuntimeError('CEGAR round limit')
        finally:
            s.delete()
        bad = sum(1 for c, f in zip(P.clauses, P.fam) if f == fi and not lazy.is_instance(c))
        if bad:
            raise RuntimeError(f'{bad} written clauses are not instances of {fam.name}')
        nf = copy.copy(fam)
        nf.lazy_done = True
        P.families[fi] = nf
        P.meta.setdefault('cegar', []).append(dict(family=fam.name, rounds=rounds, instances=added,
                                                   seconds=round(time.time() - t0, 2), checked=added,
                                                   images=P.meta.get('cegar_images')))
        P.notes.append(f'CEGAR {fam.name}: {rounds} rounds, {added} instances written and checked, '
                       f'{time.time() - t0:.1f} s')
    return P
