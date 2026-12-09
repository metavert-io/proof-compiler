"""The pass library's memory: measured history and failure signatures.

* history: <runs>/history.jsonl, one JSON object per measured pass application and per finished pipeline
  (appended by the scheduler; never rewritten). library/reference-history.jsonl holds the measurements shipped with
  the repository (the benchmarks in BENCHMARKS.md); `summary()` reads both.
* failure signatures: "known to fail when ..." records with a cheap test, loaded from library/signatures.json and from
  any other file passed to `load_signatures`. Each signature names a pass, a test (a function registered here by
  name), parameters, an action ('skip' or 'warn') and its source. The scheduler asks `predict(pass_name, problem,
  args)` before running a pass and skips it when a 'skip' signature fires; the skip is logged in the history with
  the signature id.
* tests: `register_test(name, fn)`; fn(problem, args, params) -> str or None (a reason string means it fires).
"""
import json
import os

from .util import LIBRARY, RUNS, mkdir, utc

HISTORY = os.path.join(RUNS, 'history.jsonl')
REFERENCE = os.path.join(LIBRARY, 'reference-history.jsonl')
SIGFILE = os.path.join(LIBRARY, 'signatures.json')

TESTS = {}
SIGNATURES = []


def register_test(name, fn):
    TESTS[name] = fn


def _t_lemma_kind(P, args, params):
    k = args.get('lemma_kind')
    return f"lemma kind {k}" if k and k in params.get('kinds', []) else None


def _t_lineage_has(P, args, params):
    n = sum(1 for s in P.lineage if s.split(':')[0] == params['pass'])
    return f"lineage already has {n} x {params['pass']}" if n >= params.get('min', 1) else None


def _t_clauses_over(P, args, params):
    n = len(P.clauses)
    return f'{n} clauses > {params["max"]}' if n > params['max'] else None


def _t_has_family_kind(P, args, params):
    fams = {P.families[f].name for f in set(P.fam)}
    hit = sorted(fams & set(params['families']))
    if hit and args.get('model') in params.get('models', [args.get('model')]):
        return 'families present: ' + ', '.join(hit)
    return None


def _t_lazy_unbroken(P, args, params):
    """A lazy family with no symmetry breaking yet; only for families of at least `min_size` instances (a family
    that does not report its size counts as large)."""
    big = [f for f in P.families if f.lazy is not None and not getattr(f, 'lazy_done', False)
           and (f.lazy.size() is None or f.lazy.size() >= params.get('min_size', 100000))]
    broken = any(P.families[i].kind in ('lexleader', 'normalform') for i in set(P.fam))
    return 'large lazy family and no symmetry breaking yet' if big and not broken else None


for _n, _f in [('lazy-unbroken', _t_lazy_unbroken), ('lemma-kind', _t_lemma_kind), ('lineage-has', _t_lineage_has),
               ('clauses-over', _t_clauses_over), ('has-families', _t_has_family_kind)]:
    register_test(_n, _f)


def load_signatures(path=SIGFILE):
    """Merge signatures from a JSON list file (ids already loaded are replaced)."""
    if not os.path.exists(path):
        return 0
    with open(path) as f:
        rows = json.load(f)
    ids = {r['id'] for r in rows}
    SIGNATURES[:] = [s for s in SIGNATURES if s['id'] not in ids] + rows
    return len(rows)


def predict(pass_name, P, args):
    """Signatures that fire for this pass on this problem: list of (signature, reason)."""
    out = []
    for s in SIGNATURES:
        if s['pass'] != pass_name:
            continue
        if s.get('classes') and P.klass not in s['classes']:
            continue
        fn = TESTS.get(s['test'])
        if fn is None:
            continue
        try:
            why = fn(P, args, s.get('params', {}))
        except Exception as e:          # a broken test never blocks a pass
            why = None
            out.append((dict(s, action='warn'), f'test error: {e}'))
        if why:
            out.append((s, why))
    return out


def append(rec):
    mkdir(RUNS)
    rec = dict(rec)
    rec.setdefault('utc', utc())
    with open(HISTORY, 'a') as f:
        f.write(json.dumps(rec) + '\n')


def history(reference=True):
    out = []
    for path in ([REFERENCE] if reference else []) + [HISTORY]:
        if os.path.exists(path):
            with open(path) as f:
                out += [json.loads(line) for line in f if line.strip()]
    return out


def summary(reference=True):
    """Per pass and problem class: applications measured, kept, median and best ratio (hints after / before)."""
    import statistics as S
    rows = {}
    for r in history(reference):
        if r.get('kind') != 'pass' or r.get('ratio') is None:
            continue
        key = (r['pass'], r['klass'])
        rows.setdefault(key, []).append(r)
    out = []
    for (p, k), rs in sorted(rows.items()):
        ratios = [r['ratio'] for r in rs]
        out.append(dict(pass_=p, klass=k, n=len(rs), kept=sum(1 for r in rs if r.get('kept')),
                        median=round(S.median(ratios), 3), best=round(min(ratios), 4),
                        problems=sorted({r['problem'] for r in rs})))
    return out


load_signatures()
