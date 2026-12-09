"""The SAT backend: CaDiCaL (binary LRAT) -> lrat-trim -> cake_lpr.

A certificate is accepted only on the exact line `s VERIFIED UNSAT` from cake_lpr (it exits 0 even when it rejects;
never gate on its exit code). lrat-trim exits 20 on success (SAT-solver convention), so it is judged by the trimmed
file and by cake_lpr. Every solver process runs under `nice -n 10`. Results are cached by (CNF SHA-256, seed,
options) in <runs>/cache.jsonl so pipelines that reach the same CNF do not re-solve it.
"""
import json
import os
import subprocess
import threading
import time

from . import lrat
from .util import FIXTURES, RUNS, mkdir, sha256, tool, utc

CACHE = os.path.join(RUNS, 'cache.jsonl')
VERIFIED = 's VERIFIED UNSAT'

_cake_slots = threading.Semaphore(3)        # cake_lpr peaks at ~1.5 GB + 40 x proof size; keep at most 3 at once
_cake_big = threading.Semaphore(1)          # proofs above 300 MB (~13 GB of checker heap each): one at a time
_cache_lock = threading.Lock()


def cake_heap_mb(proof_bytes):
    return int(min(16000, max(2000, 1500 + 40 * proof_bytes / 1e6 + 500)))


def cake_check(cnf, proof, timeout=3600):
    """Run cake_lpr; return (verdict, seconds, last line). verdict is 'VERIFIED' only on the exact line."""
    cake = tool('cake_lpr')
    heap = cake_heap_mb(os.path.getsize(proof))
    t0 = time.time()
    big = os.path.getsize(proof) > 3e8
    with _cake_slots, (_cake_big if big else threading.Semaphore(1)):
        p = subprocess.run(['nice', '-n', '10', cake, f'--CML_HEAP_SIZE={heap}',
                            f'--CML_STACK_SIZE={max(1000, heap // 4)}', cnf, proof],
                           capture_output=True, text=True, timeout=timeout)
    out = (p.stdout + p.stderr).splitlines()
    ok = any(line == VERIFIED for line in out)        # the exact line, nothing else
    last = out[-1] if out else ''
    return ('VERIFIED' if ok else 'REJECTED'), round(time.time() - t0, 2), last


def _cache_get(key):
    if not os.path.exists(CACHE):
        return None
    hit = None
    with _cache_lock, open(CACHE) as f:
        for line in f:
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if r.get('key') == key and os.path.exists(r.get('proof', '') or '/nonexistent'):
                hit = r
    return hit


def _cache_put(rec):
    mkdir(os.path.dirname(CACHE))
    with _cache_lock, open(CACHE, 'a') as f:
        f.write(json.dumps(rec) + '\n')


def solve(cnf, out_prefix, seed=None, opts=(), timeout=None, check=True, use_cache=True, nclauses=None):
    """Solve, trim, measure and check one CNF. Returns a dict with result ('UNSAT'/'SAT'/'UNKNOWN'), solve_s, trim_s,
    cake_s, verdict, hints, adds, core, raw_bytes, add_bytes, proof path, cnf sha256."""
    mkdir(os.path.dirname(out_prefix) or '.')
    sha = sha256(cnf)
    key = f'{sha}|{seed}|{" ".join(opts)}'
    if use_cache:
        hit = _cache_get(key)
        if hit and (hit.get('verdict') == 'VERIFIED' or not check or hit.get('result') != 'UNSAT'):
            hit = dict(hit)
            hit['cached'] = True
            return hit
    if nclauses is None:
        with open(cnf) as f:
            for line in f:
                if line.startswith('p cnf'):
                    nclauses = int(line.split()[3])
                    break
    cmd = ['nice', '-n', '10', tool('cadical'), '-q'] + ([f'--seed={seed}'] if seed is not None else []) + list(opts)
    if timeout:
        cmd += ['-t', str(int(timeout))]
    raw = out_prefix + '.lrat'
    t0 = time.time()
    p = subprocess.run(cmd + ['--lrat', cnf, raw], capture_output=True, text=True)
    solve_s = round(time.time() - t0, 2)
    res = 'UNSAT' if '\ns UNSATISFIABLE' in '\n' + p.stdout else ('SAT' if '\ns SATISFIABLE' in '\n' + p.stdout
                                                                    else 'UNKNOWN')
    rec = dict(key=key, cnf=cnf, sha256=sha, seed=seed, opts=list(opts), result=res, solve_s=solve_s,
               clauses=nclauses, utc=utc())
    if res != 'UNSAT':
        if os.path.exists(raw):
            os.remove(raw)
        if res == 'SAT':
            rec['model'] = [int(x) for line in p.stdout.splitlines() if line.startswith('v ')
                            for x in line.split()[1:] if x != '0']
        _cache_put({k: v for k, v in rec.items() if k != 'model'})
        return rec
    trim = out_prefix + '.trim.lrat'
    t1 = time.time()
    subprocess.run(['nice', '-n', '10', tool('lrat-trim'), '-q', cnf, raw, trim], capture_output=True, text=True)
    rec['trim_s'] = round(time.time() - t1, 2)
    os.remove(raw)
    if not os.path.exists(trim) or os.path.getsize(trim) == 0:
        rec.update(verdict='TRIM-FAILED')
        return rec
    rec.update(fast_stats(nclauses, trim))
    rec['proof'] = trim
    if check:
        v, cs, last = cake_check(cnf, trim)
        rec.update(verdict=v, cake_s=cs, cake_last=last)
    else:
        rec['verdict'] = 'UNCHECKED'
    _cache_put(rec)
    return rec


def fast_stats(nclauses, proof):
    """LRAT statistics; the C reader (lratstat, built from csrc/) for big proofs, the Python one otherwise."""
    cstat = tool('lratstat', required=False)
    if os.path.getsize(proof) > 2e7 and cstat:
        r = json.loads(subprocess.run([cstat, str(nclauses), proof], capture_output=True, text=True).stdout)
        return {k: r[k] for k in ('adds', 'hints', 'lits', 'core', 'raw_bytes', 'add_bytes')}
    return lrat.stats(nclauses, proof)


def core_ids(nclauses, proof):
    ccore = tool('lratcore', required=False)
    if os.path.getsize(proof) > 2e7 and ccore:
        out = subprocess.run([ccore, str(nclauses), proof], capture_output=True, text=True).stdout
        return [int(line.split()[0]) for line in out.splitlines() if line.strip()]
    return lrat.stats(nclauses, proof, want_core=True)['core_ids']


def best_of_seeds(cnf, out_prefix, seeds, opts=(), jobs=6, check=True):
    """Solve with several seeds in parallel (at most `jobs` solver processes); return (best, all), best = fewest
    hints among VERIFIED results (ties: fewer raw bytes)."""
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=min(jobs, max(1, len(seeds)))) as ex:
        futs = [ex.submit(solve, cnf, f'{out_prefix}.s{s}', s, opts, None, check) for s in seeds]
        allr = [f.result() for f in futs]
    ok = [r for r in allr if r.get('verdict') == 'VERIFIED']
    best = min(ok, key=lambda r: (r['hints'], r['raw_bytes'])) if ok else (allr[0] if allr else None)
    return best, allr


def selftest(workdir=None):
    """The controls: the archived PHP(5,4) proof is VERIFIED; its corrupted copy, a fresh proof with one hint
    changed and a fresh proof checked against the satisfiable PHP(4,4) are all REJECTED; a fresh
    CaDiCaL -> lrat-trim -> cake_lpr run is VERIFIED. Returns a list of (control, outcome, ok)."""
    wd = mkdir(workdir or os.path.join(RUNS, 'selftest'))
    php54, php44 = os.path.join(FIXTURES, 'php54.cnf'), os.path.join(FIXTURES, 'php44.cnf')
    out = []
    v, _, _ = cake_check(php54, os.path.join(FIXTURES, 'php54.trim.lrat'))
    out.append(('PHP(5,4) archived trimmed proof', v, v == 'VERIFIED'))
    v, _, last = cake_check(php54, os.path.join(FIXTURES, 'php54.bad.lrat'))
    out.append(('PHP(5,4) archived corrupted proof', f'{v} ({last})', v == 'REJECTED'))
    r = solve(php54, os.path.join(wd, 'php54'), use_cache=False)
    out.append(('PHP(5,4) fresh CaDiCaL -> lrat-trim -> cake_lpr', r.get('verdict'), r.get('verdict') == 'VERIFIED'))
    if r.get('verdict') != 'VERIFIED':
        return out
    bad = lrat.corrupt_copy(r['proof'], os.path.join(wd, 'php54.corrupt.lrat'))
    v, _, last = cake_check(php54, bad)
    out.append(('fresh proof with one hint changed', f'{v} ({last})', v == 'REJECTED'))
    v, _, last = cake_check(php44, r['proof'])
    out.append(('fresh PHP(5,4) proof against satisfiable PHP(4,4)', f'{v} ({last})', v == 'REJECTED'))
    return out


def corrupted_control(cnf, proof, workdir):
    """Corrupt one hint of `proof` and check that cake_lpr rejects it (run on every benchmark's best proof)."""
    bad = lrat.corrupt_copy(proof, os.path.join(workdir, os.path.basename(proof) + '.corrupt'))
    v, s, last = cake_check(cnf, bad)
    os.remove(bad)
    return v, last
