"""Benchmark report: baseline vs best pipeline of a problem, seed spread, corrupted-proof controls and the Lean replay
cost (measured where a replay was run, else estimated). Writes <runs>/report-<problem>.json."""
import json
import os
import statistics as S

from . import backend
from .scheduler import latest_records, pareto, problem_module
from .util import RUNS, utc

REPLAYS = os.path.join(RUNS, 'lean', 'replays.jsonl')


def seed_spread(sha):
    hs = {}
    if not os.path.exists(backend.CACHE):
        return None
    with open(backend.CACHE) as f:
        for line in f:
            r = json.loads(line)
            if r.get('sha256') == sha and r.get('verdict') == 'VERIFIED':
                hs[r.get('seed')] = (r['hints'], r['solve_s'])
    if not hs:
        return None
    h = sorted(v[0] for v in hs.values())
    return dict(n=len(h), min=h[0], median=int(S.median(h)), max=h[-1],
                seed1=hs.get(1, (None,))[0], solve_median=S.median(v[1] for v in hs.values()))


def replays():
    """The latest accepted Lean replay of each proof, by proof path (a replay that failed or could not start is not a
    measurement)."""
    out = {}
    if os.path.exists(REPLAYS):
        with open(REPLAYS) as f:
            for line in f:
                r = json.loads(line)
                if r.get('ok'):
                    out[r['proof']] = r
    return out


def lean_estimate(hints):
    """Cost model measured with lean/KernelLrat.lean: about 1 ms of kernel time and 0.11-0.16 GB of memory per
    thousand hints for the replay itself (see BENCHMARKS.md); an estimate, not a measurement."""
    return dict(est_seconds=round(hints * 1e-3, 1), est_kernel_gb=round(hints * 0.14e-3, 2))


def report(problem, controls=True):
    recs = pareto([r for r in latest_records(problem) if r.get('verdict') == 'VERIFIED'])
    if not recs:
        raise SystemExit(f'no verified pipeline runs recorded for {problem}: run `bench {problem}` first')
    base_label = getattr(problem_module(problem), 'BASELINE', 'baseline')
    base = next((r for r in recs if r['pipeline'] == base_label), None)
    best = min(recs, key=lambda r: (r['total'], len(r['trust'])))
    rp = replays()
    out = dict(problem=problem, utc=utc())
    for tag, r in (('baseline', base), ('best', best)):
        if r is None:
            continue
        d = dict(pipeline=r['pipeline'], steps=r['steps'], total=r['total'], hints=r['hints'],
                 cert_hints=r['cert_hints'], raw_mb=round(r['raw_bytes'] / 1e6, 4),
                 add_mb=round((r['add_bytes'] + r['cert_add_bytes']) / 1e6, 5), solve_s=r['solve_s'],
                 cake_s=r['cake_s'], weakest=r['weakest'], trust=[t['id'] + '/' + t['level'] for t in r['trust']],
                 clauses=r['clauses'], cnf_sha256=r['cnf_sha256'], proof=r['proof'], seed=r['seed'],
                 spread=seed_spread(r['cnf_sha256']), lean=rp.get(r['proof']) or lean_estimate(r['total']))
        if controls and r.get('proof'):
            v, last = backend.corrupted_control(r['cnf'], r['proof'], os.path.dirname(r['proof']))
            d['corrupted_control'] = f'{v} ({last})'
        out[tag] = d
    with open(os.path.join(RUNS, f'report-{problem}.json'), 'w') as f:
        json.dump(out, f, indent=1)
    return out
