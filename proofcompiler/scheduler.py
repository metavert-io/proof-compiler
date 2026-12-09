"""The scheduler: runs pass pipelines on a problem, measures every step through the SAT backend (CaDiCaL ->
lrat-trim -> cake_lpr, accepted only on `s VERIFIED UNSAT`), screens passes with the failure signatures, appends what
it measured to the pass library's history, and reports a Pareto table of total certificate size against trusted
base."""
import importlib
import json
import os
import time

from . import backend, lazy, library
from .passes import REGISTRY, Skip, parse_step
from .util import RUNS, mkdir, sha256, utc

PROBLEMS = {
    'steinhaus': 'proofcompiler.problems.steinhaus',
    'erdos609-cover': 'proofcompiler.problems.erdos609_cover',
    'php': 'proofcompiler.problems.php',
    'schur': 'proofcompiler.problems.schur',
    'dimacs': 'proofcompiler.problems.dimacs',
}
KLASS_MODULES = {
    'interval-placement': 'proofcompiler.problems.steinhaus',
    'graph-frame': 'proofcompiler.problems.erdos609_cover',
    'pigeonhole': 'proofcompiler.problems.php',
    'sum-free-colouring': 'proofcompiler.problems.schur',
    'dimacs': 'proofcompiler.problems.dimacs',
}


def problem_module(name):
    if name not in PROBLEMS:
        raise SystemExit(f'unknown problem {name!r} (known: {", ".join(sorted(PROBLEMS))})')
    return importlib.import_module(PROBLEMS[name])


def register_problem(name, module, klass=None):
    """Add a problem module (an importable module path) to the menu; `klass` registers its class adapters too."""
    PROBLEMS[name] = module
    if klass:
        KLASS_MODULES[klass] = module


class Context:
    def __init__(self, problem, seeds=(1, 2, 3), jobs=6, workdir=None):
        self.problem = problem
        self.seeds = list(seeds)
        self.jobs = jobs
        self.workdir = mkdir(workdir or os.path.join(RUNS, problem))
        mkdir(os.path.join(self.workdir, 'cnf'))
        mkdir(os.path.join(self.workdir, 'proofs'))

    def klass_module(self, P):
        return importlib.import_module(KLASS_MODULES[P.klass])

    def lower(self, P):
        """Write the CNF of P (lazy families are written on a copy, CEGAR style); returns (path, sha16, lowered P)."""
        if P.has_lazy():
            P = P.copy()
            getattr(self.klass_module(P), 'materialise', lazy.materialise)(P, self)
        tmp = os.path.join(self.workdir, 'cnf', f'tmp-{os.getpid()}-{time.time_ns()}.cnf')
        P.lower(tmp, sidecars=True)
        h = sha256(tmp, 16)
        dst = os.path.join(self.workdir, 'cnf', h + '.cnf')
        for ext in ('', '.fam', '.names'):
            os.replace(tmp + ext, dst + ext)
        return dst, h, P

    def solve(self, P, label=''):
        cnf, h, PL = self.lower(P)
        seeds = P.meta.get('seeds', self.seeds)
        opts = tuple(P.meta.get('solver_opts', ()))
        tag = h + ''.join(o.replace('-', '') for o in opts)
        best, allr = backend.best_of_seeds(cnf, os.path.join(self.workdir, 'proofs', tag), seeds, opts=opts,
                                           jobs=self.jobs)
        best = dict(best)
        best['cnf'] = cnf
        best['seeds_tried'] = len(allr)
        ok = [r for r in allr if r.get('verdict') == 'VERIFIED']
        if ok:
            hs = sorted(r['hints'] for r in ok)
            best['hints_median'] = hs[len(hs) // 2]
            best['solve_s_median'] = sorted(r['solve_s'] for r in ok)[len(ok) // 2]
        best['all_verdicts'] = sorted({r.get('verdict', r.get('result')) for r in allr})
        best['_problem'] = PL
        best['cegar'] = PL.meta.get('cegar')
        return best


def total_of(P, res):
    """(total hints, certificate hints) of a verified result; (None, certificate hints) otherwise."""
    cert = sum(c['hints'] for c in P.certs)
    if res is None or res.get('verdict') != 'VERIFIED':
        return None, cert
    return res['hints'] + cert, cert


def apply_step(problem, P, prev, step, ctx, label, quiet=False, last=True):
    """Apply one pipeline step: failure signatures first, then the precondition, the pass, and a measurement.
    Returns (P', result', log entry); P' is P when the step was skipped."""
    name, args = parse_step(step)
    ps = REGISTRY.get(name)
    if ps is None:                       # say so: a misspelled step must not look like one that ran
        why = f'unknown pass {name}; known: {", ".join(sorted(REGISTRY))}'
        if not quiet:
            print(f'  [{label}] {step}: not applied ({why})', flush=True)
        return P, prev, dict(step=step, skipped=why)
    argd = dict(args=args)
    if name == 'lemma' and args:
        cands = {c['name']: c for c in getattr(ctx.klass_module(P), 'lemma_candidates', lambda P: [])(P)}
        if args[0] in cands:
            argd['lemma_kind'] = cands[args[0]]['kind']
    if name == 'count' and args:
        argd['model'] = args[0]
    fired = library.predict(name, P, argd)
    skips = [(s, why) for s, why in fired if s.get('action') == 'skip']
    warns = [(s, why) for s, why in fired if s.get('action') != 'skip']
    if skips:
        s, why = skips[0]
        library.append({'kind': 'pass', 'problem': problem, 'klass': P.klass, 'pipeline': label, 'step': step,
                        'pass': name, 'skipped_by': s['id'], 'reason': why, 'ratio': None})
        if not quiet:
            print(f'  [{label}] {step}: skipped by signature {s["id"]} ({why})', flush=True)
        return P, prev, dict(step=step, skipped=f'signature {s["id"]}: {why}')
    why = ps.applies(P, args)
    if not why and ps.needs_proof and prev is None and P.meta.get('no_spec_measure') and not P.lineage:
        why = 'needs a proof of its input, and this specification is too expensive to lower (no_spec_measure)'
    if why:
        if not quiet:
            print(f'  [{label}] {step}: not applicable ({why})', flush=True)
        return P, prev, dict(step=step, skipped=why)
    if prev is None and not P.meta.get('measure_final_only') and not (P.meta.get('no_spec_measure') and not P.lineage):
        prev = ctx.solve(P, 'in')
    before = total_of(P, prev)[0] if prev is not None else None
    try:
        Q, info = ps.run(P, args, ctx)
    except Skip as e:
        library.append({'kind': 'pass', 'problem': problem, 'klass': P.klass, 'pipeline': label, 'step': step,
                        'pass': name, 'skipped_by': 'precondition', 'reason': str(e), 'ratio': None})
        if not quiet:
            print(f'  [{label}] {step}: not applied ({e})', flush=True)
        return P, prev, dict(step=step, skipped=str(e))
    Q.lineage = list(P.lineage) + [step]
    if P.meta.get('measure_final_only') and not last:
        # expensive problems (solves of many minutes): measure only the pipeline's result
        library.append({'kind': 'pass', 'problem': problem, 'klass': P.klass, 'pipeline': label, 'step': step,
                        'pass': name, 'args': args, 'before': before, 'after': None, 'ratio': None, 'kept': True,
                        'info': {k: v for k, v in info.items() if k not in ('certs',)}, 'unmeasured': True})
        if not quiet:
            print(f'  [{label}] {step}: applied, not measured (measure_final_only) {info}', flush=True)
        return Q, None, dict(step=step, info=info, unmeasured=True)
    try:
        res = ctx.solve(Q, step)
    except RuntimeError as e:
        library.append({'kind': 'pass', 'problem': problem, 'klass': P.klass, 'pipeline': label, 'step': step,
                        'pass': name, 'skipped_by': 'lowering', 'reason': str(e), 'ratio': None})
        if not quiet:
            print(f'  [{label}] {step}: result not lowered ({e})', flush=True)
        return P, prev, dict(step=step, skipped=str(e))
    if res.get('verdict') != 'VERIFIED':
        # e.g. a relaxation that dropped a family the claim needs: the result is satisfiable, so the step is rejected
        why = f'result {res.get("result")} / {res.get("verdict")}: not a verified refutation, step rejected'
        library.append({'kind': 'pass', 'problem': problem, 'klass': P.klass, 'pipeline': label, 'step': step,
                        'pass': name, 'skipped_by': 'unverified', 'reason': why, 'ratio': None})
        if not quiet:
            print(f'  [{label}] {step}: {why}', flush=True)
        return P, prev, dict(step=step, skipped=why)
    after, cert = total_of(Q, res)
    kept = not info.get('rejected', False)
    trust_added = sorted({t.id for t in Q.trust} - {t.id for t in P.trust})
    rec = {'kind': 'pass', 'problem': problem, 'klass': P.klass, 'pipeline': label, 'step': step, 'pass': name,
           'args': args, 'before': before, 'after': after, 'cert_hints': cert,
           'ratio': round(after / before, 5) if before else None, 'kept': kept,
           'info': {k: v for k, v in info.items() if k not in ('certs',)}, 'trust_added': trust_added,
           'warnings': [s['id'] for s, _ in warns], 'clauses': len(Q.clauses), 'vars': Q.nv,
           'verdict': res.get('verdict'), 'seeds': len(Q.meta.get('seeds', ctx.seeds))}
    library.append(rec)
    if not quiet:
        print(f'  [{label}] {step}: {before} -> {after} hints (x{(before or 0) / max(after, 1):.2f})'
              f'{"" if kept else " (rejected, input kept)"} {info}', flush=True)
    return Q, res, dict(step=step, before=before, after=after, info=info, trust_added=trust_added)


def finish(problem, P, res, steps, label, ctx, log, t0, quiet=False):
    tot, cert = total_of(P, res)
    out = dict(kind='pipeline', problem=problem, klass=P.klass, pipeline=label, steps=steps, lineage=P.lineage,
               hints=res.get('hints'), cert_hints=cert, total=tot, raw_bytes=res.get('raw_bytes'),
               add_bytes=res.get('add_bytes'), cert_raw_bytes=sum(c['raw_bytes'] for c in P.certs),
               cert_add_bytes=sum(c['add_bytes'] for c in P.certs),
               solve_s=res.get('solve_s'), cake_s=res.get('cake_s'), verdict=res.get('verdict'),
               seed=res.get('seed'), seeds=res.get('seeds_tried'), hints_median=res.get('hints_median'),
               cnf=res.get('cnf'), cnf_sha256=res.get('sha256'), proof=res.get('proof'),
               clauses=len(res['_problem'].clauses) if res.get('_problem') is not None else len(P.clauses),
               cegar=res.get('cegar'),
               vars=P.nv, trust=[t.as_dict() for t in P.trust], trust_summary=P.trust_summary(),
               weakest=P.weakest_level(), certs=[{k: v for k, v in c.items()} for c in P.certs],
               notes=P.notes, log=log, wall_s=round(time.time() - t0, 1), utc=utc())
    library.append(out)
    with open(os.path.join(ctx.workdir, 'pipelines.jsonl'), 'a') as f:
        f.write(json.dumps(out) + '\n')
    if not quiet:
        print(f'[{problem}] {label}: total {tot} hints (main {res.get("hints")} + certs {cert}), '
              f'{res.get("raw_bytes")} B raw / {res.get("add_bytes")} B additions, {res.get("verdict")}, '
              f'trust {P.trust_summary()}', flush=True)
    return out


def run_pipeline(problem, steps, label=None, ctx=None, build_args=None, quiet=False):
    """Run one pipeline; returns the pipeline record (also appended to the history)."""
    mod = problem_module(problem)
    ctx = ctx or Context(problem)
    label = label or '+'.join(steps) or 'spec'
    t0 = time.time()
    P = mod.build(**(build_args or {}))
    log, prev = [], None
    for i, step in enumerate(steps):
        P, prev, entry = apply_step(problem, P, prev, step, ctx, label, quiet, last=(i == len(steps) - 1))
        log.append(entry)
    res = prev if prev is not None else ctx.solve(P, 'final')
    return finish(problem, P, res, steps, label, ctx, log, t0, quiet)


def candidate_steps(P, ctx):
    """The pass menu for a problem state: core, every declared symmetry (lex-leader; a class normal form only through
    a named pipeline), every count model of the class (once per pipeline), the lazy granularities and images while a
    lazy family is left, mined lemmas and the class's named lemmas."""
    mod = ctx.klass_module(P)
    out = ['core']
    for s in P.symmetries:
        out.append(f'symmetry:{s.name}')
    if not any(st.startswith('count:') for st in P.lineage):     # a second re-encoding = another first choice
        for m in getattr(mod, 'COUNT_MODELS', {}):
            out.append(f'count:{m}')
    if P.has_lazy():
        out += ['lazy:50', 'lazy:200', 'lazy:1000', 'lazysym:adjacent', 'lazysym:all']
    out.append('lemma:mined')
    for c in getattr(mod, 'lemma_candidates', lambda P: [])(P):
        out.append(f'lemma:{c["name"]}')
    return out


def search(problem, ctx, depth=3, beam=2, quiet=False, build_args=None):
    """Beam search over pipelines: from the specification, try every applicable step of the menu on the `beam`
    best states (by total hints), up to `depth` steps; every state reached is measured, recorded and kept in the
    Pareto table under the label 'auto:<steps>'. Steps a state already took are not repeated."""
    mod = problem_module(problem)
    t0 = time.time()
    P0 = mod.build(**(build_args or {}))
    if P0.meta.get('no_spec_measure'):
        r0 = None
        states = [(float('inf'), [], P0, None, [])]
        seen = set()
    else:
        r0 = ctx.solve(P0, 'spec')
        t0v = total_of(P0, r0)[0]
        states = [(t0v if t0v is not None else float('inf'), [], P0, r0, [])]
        seen = {r0['sha256']}
    expanded = set()
    allrecs = []
    for d in range(depth):
        cands = []
        for tot, steps, P, res, log in states:
            if tuple(steps) in expanded:
                continue
            expanded.add(tuple(steps))
            for step in candidate_steps(P, ctx):
                if step in steps:
                    continue
                label = 'auto:' + '+'.join(steps + [step])
                Q, r2, entry = apply_step(problem, P, res, step, ctx, label, quiet)
                if Q is P or r2 is None or r2.get('verdict') != 'VERIFIED' or entry.get('info', {}).get('rejected'):
                    continue
                if r2['sha256'] in seen and not Q.certs:
                    continue
                seen.add(r2['sha256'])
                rec = finish(problem, Q, r2, steps + [step], label, ctx, log + [entry], t0, quiet)
                allrecs.append(rec)
                cands.append((rec['total'], steps + [step], Q, r2, log + [entry]))
        if not cands:
            break
        states = sorted(states + cands, key=lambda t: t[0])[:beam]
    return allrecs


def pareto(records):
    """Mark each pipeline record as on the Pareto front of (total hints, trusted base) or dominated. A record A
    dominates B when A's total <= B's and A's trusted items are a subset of B's (by id), one of them strictly."""
    for r in records:
        r['trust_ids'] = sorted(t['id'] for t in r['trust'])
    for r in records:
        r['dominated_by'] = None
        for s in records:
            if s is r or s.get('verdict') != 'VERIFIED':
                continue
            a, b = set(s['trust_ids']), set(r['trust_ids'])
            if s['total'] <= r['total'] and a <= b and (s['total'] < r['total'] or a < b):
                r['dominated_by'] = s['pipeline']
                break
    return records


def latest_records(problem):
    path = os.path.join(RUNS, problem, 'pipelines.jsonl')
    if not os.path.exists(path):
        return []
    recs = {}
    with open(path) as f:
        for line in f:
            r = json.loads(line)
            recs[r['pipeline']] = r          # latest run of each pipeline
    return list(recs.values())


def pareto_table(problem):
    recs = pareto([r for r in latest_records(problem) if r.get('verdict') == 'VERIFIED'])
    recs.sort(key=lambda r: r['total'])
    lines = ['| pipeline | main hints | cert hints | **total** | MB raw (main) | MB additions | solve s | trusted base '
             '(beyond cake_lpr) | weakest | Pareto |', '|---|---|---|---|---|---|---|---|---|---|']
    for r in recs:
        lines.append(f"| {r['pipeline']} | {r['hints']:,} | {r['cert_hints']:,} | **{r['total']:,}** | "
                     f"{r['raw_bytes'] / 1e6:.3f} | {(r['add_bytes'] + r['cert_add_bytes']) / 1e6:.4f} | "
                     f"{r['solve_s']} | {', '.join(t['id'] + '/' + t['level'] for t in r['trust'])} | {r['weakest']} | "
                     f"{'front' if not r['dominated_by'] else 'dominated by ' + r['dominated_by']} |")
    return '\n'.join(lines)
