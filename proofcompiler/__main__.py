"""proof-compiler: an optimizing compiler for checkable proofs of finite combinatorial claims. See README.md.

usage (bin/proof-compiler COMMAND ..., or python3 -m proofcompiler COMMAND ...):
  selftest                         checker controls: a good proof is VERIFIED, corrupted proofs are REJECTED
  tools                            where the external tools were found
  problems                         the problems this checkout knows, with their named pipelines
  passes                           the pass library (kind, trust level, classes, failure signatures)
  run PROBLEM STEP[,STEP...]       one pipeline, e.g. `run steinhaus count:projection+cap+mono --seeds 12`
  bench PROBLEM [--only a,b]       the problem's named pipelines, then the Pareto table
  search PROBLEM [--depth 3] [--beam 2]   beam search over the pass menu
  pareto PROBLEM                   Pareto table (total hints against trusted base) from the recorded runs
  report PROBLEM                   baseline vs best, seed spread, corrupted-proof control (JSON)
  replay PROBLEM PIPELINE          Lean kernel replay of that pipeline's proof (lean/KernelLrat.lean)
  history [--local]                pass x problem class: runs, kept, median and best ratio
  lower PROBLEM OUT.cnf [STEP,...] write the CNF a pipeline produces (no solving unless a pass needs a proof)
Common options: --seeds N (solve with seeds 1..N, keep the smallest verified proof; default 3), --jobs N (solver
processes at once; default 2), --build k=v,... (problem parameters, e.g. --build holes=8).
"""
import argparse
import json
import os
import sys

from . import backend, library, scheduler
from .passes import REGISTRY, parse_step
from .util import RUNS, ToolMissing, tool, utc


def _build_args(s):
    out = {}
    for kv in (s or '').split(','):
        if not kv:
            continue
        k, v = kv.split('=', 1)
        try:
            v = int(v)
        except ValueError:
            pass
        out[k] = v
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(prog='proof-compiler', description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cmd')
    ap.add_argument('rest', nargs='*')
    ap.add_argument('--label')
    ap.add_argument('--seeds', type=int, default=3)
    ap.add_argument('--only')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--depth', type=int, default=3)
    ap.add_argument('--beam', type=int, default=2)
    ap.add_argument('--build', default='', help='problem parameters, e.g. holes=8')
    ap.add_argument('--local', action='store_true', help='history: only this checkout\'s runs')
    a = ap.parse_args(argv)
    try:
        return _run(a, ap)
    except ToolMissing as e:
        print(f'error: {e}', file=sys.stderr)
        return 2


def _run(a, ap):
    bargs = _build_args(a.build)
    if a.cmd == 'selftest':
        ok = True
        for name, outcome, good in backend.selftest():
            print(f'{"ok  " if good else "FAIL"} {name}: {outcome}')
            ok &= good
        return 0 if ok else 1
    if a.cmd == 'tools':
        for t in ('cadical', 'lrat-trim', 'cake_lpr', 'lratstat', 'lratcore'):
            print(f'{t:10s} {tool(t, required=False) or "(not found)"}')
        print(f'{"runs":10s} {RUNS}')
        return 0
    if a.cmd == 'problems':
        for name in sorted(scheduler.PROBLEMS):
            mod = scheduler.problem_module(name)
            doc = (mod.__doc__ or '').strip().split('\n')[0]
            print(f'{name:15s} {doc}\n{"":15s} pipelines: {", ".join(mod.PIPELINES)}')
        return 0
    if a.cmd == 'passes':
        for n, p in REGISTRY.items():
            sigs = [s['id'] for s in library.SIGNATURES if s['pass'] == n]
            print(f'{n:9s} kind={p.kind:10s} trust={p.trust_level} classes={",".join(p.classes)} signatures={sigs}\n'
                  f'          {p.doc}')
        return 0
    if a.cmd == 'history':
        for r in library.summary(reference=not a.local):
            print(f"{r['pass_']:9s} {r['klass']:20s} n={r['n']:3d} kept={r['kept']:3d} median ratio={r['median']:.3f} "
                  f"best={r['best']:.4f} problems={r['problems']}")
        return 0
    if not a.rest:
        ap.error(f'{a.cmd} needs a problem name')
    prob = a.rest[0]
    if a.cmd == 'run':
        steps = [s for s in (a.rest[1].split(',') if len(a.rest) > 1 else []) if s]
        ctx = scheduler.Context(prob, seeds=range(1, a.seeds + 1), jobs=a.jobs)
        scheduler.run_pipeline(prob, steps, a.label, ctx, build_args=bargs)
        return 0
    if a.cmd == 'bench':
        mod = scheduler.problem_module(prob)
        ctx = scheduler.Context(prob, seeds=range(1, a.seeds + 1), jobs=a.jobs)
        only = set(a.only.split(',')) if a.only else None
        for label, steps in mod.PIPELINES.items():
            if only and label not in only:
                continue
            scheduler.run_pipeline(prob, steps, label, ctx, build_args=bargs)
        print(scheduler.pareto_table(prob))
        return 0
    if a.cmd == 'search':
        ctx = scheduler.Context(prob, seeds=range(1, a.seeds + 1), jobs=a.jobs)
        scheduler.search(prob, ctx, depth=a.depth, beam=a.beam, build_args=bargs)
        print(scheduler.pareto_table(prob))
        return 0
    if a.cmd == 'pareto':
        print(scheduler.pareto_table(prob))
        return 0
    if a.cmd == 'report':
        from . import report
        print(json.dumps(report.report(prob), indent=1))
        return 0
    if a.cmd == 'replay':
        from . import leanreplay
        if len(a.rest) < 2:
            ap.error('replay needs PROBLEM PIPELINE')
        label = a.rest[1]
        r = next((r for r in scheduler.latest_records(prob) if r['pipeline'] == label), None)
        if r is None or r.get('verdict') != 'VERIFIED':
            raise SystemExit(f'no verified run of pipeline {label!r} recorded for {prob}')
        tag = ''.join(ch for ch in (prob + label).title() if ch.isalnum())
        lean_dir = os.path.join(RUNS, 'lean')
        info = leanreplay.replay(r['cnf'], r['proof'], lean_dir, tag)
        info.update(problem=prob, pipeline=label, proof=r['proof'], total=r['total'], utc=utc())
        with open(os.path.join(lean_dir, 'replays.jsonl'), 'a') as f:
            f.write(json.dumps(info) + '\n')
        print(json.dumps(info))
        return 0 if info['ok'] else 1
    if a.cmd == 'lower':
        if len(a.rest) < 2:
            ap.error('lower needs PROBLEM OUT.cnf [STEPS]')
        out = a.rest[1]
        steps = [s for s in (a.rest[2].split(',') if len(a.rest) > 2 else []) if s]
        mod = scheduler.problem_module(prob)
        ctx = scheduler.Context(prob, seeds=range(1, a.seeds + 1), jobs=a.jobs)
        P = mod.build(**bargs)
        for st in steps:
            n, args = parse_step(st)
            P, info = REGISTRY[n].run(P, args, ctx)
            P.lineage.append(st)
        if P.has_lazy():
            from . import lazy
            getattr(ctx.klass_module(P), 'materialise', lazy.materialise)(P, ctx)
        P.lower(out)
        print(f'{out}: {P.nv} vars, {len(P.clauses)} clauses, families {P.family_counts()}')
        return 0
    ap.error(f'unknown command {a.cmd}')


if __name__ == '__main__':
    sys.exit(main())
