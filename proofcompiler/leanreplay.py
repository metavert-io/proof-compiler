"""Lean replay of a small certificate: kernel-check a trimmed LRAT proof with lean/KernelLrat.lean (no imports,
`check_sound`), to measure what a kernel proof of a compiled problem would cost.

The generated file is KernelLrat.lean followed by the data (core clauses `i, k, l1..lk` with their CNF ids, proof
steps `i, k, l1..lk, m, h1..hm`, literal v -> 2v, -v -> 2v+1; deletions dropped), packed w bits per field in hex
chunks (`unpackC`), and
  theorem replay : check core steps = true := by decide +kernel
  theorem unsat (tau) : not (every core clause is satisfied by tau)       -- from check_sound
The replay proves that the core clauses (a subset of the CNF) are unsatisfiable. It says nothing about the
encoding: the trust items of the pipeline still apply.

It is compiled with $PROOF_COMPILER_LEAN (default `lean`, run in the repository so that elan picks the toolchain
from lean-toolchain), timed, with the peak memory from /usr/bin/time where available.
"""
import os
import re
import shlex
import subprocess
import sys
import time

from . import lrat
from .util import LEAN_DIR, ROOT, mkdir

KERNEL = os.path.join(LEAN_DIR, 'KernelLrat.lean')


def _cnf(path):
    cls = []
    with open(path) as f:
        for line in f:
            if line.startswith(('p', 'c')) or not line.strip():
                continue
            cls.append([int(x) for x in line.split()[:-1]])
    return cls


def _enc(lit):
    return 2 * lit if lit > 0 else 2 * (-lit) + 1


def build(cnf, proof, out):
    cls = _cnf(cnf)
    nc = len(cls)
    core_ids, steps = set(), []
    for st in lrat.steps(proof):
        if st[0] != 'a':
            continue
        _, cid, lits, hints = st
        if any(h < 0 for h in hints):
            raise ValueError('RAT hints are not supported by the kernel checker')
        core_ids.update(h for h in hints if h <= nc)
        steps.append((cid, lits, hints))
    core = []
    for i in sorted(core_ids):
        c = cls[i - 1]
        core += [i, len(c)] + [_enc(x) for x in c]
    flat = []
    for cid, lits, hints in steps:
        flat += [cid, len(lits)] + [_enc(x) for x in lits] + [len(hints)] + hints
    w = max(max(core + flat).bit_length(), 1)
    per = max(1, 2000 // w)

    def pack(xs):
        chunks = []
        for a in range(0, len(xs), per):
            v = 0
            for j, x in enumerate(xs[a:a + per]):
                v |= x << (w * j)
            chunks.append(hex(v))
        return chunks
    pc, ps = pack(core), pack(flat)
    name = re.sub(r'[^A-Za-z0-9]', '', os.path.basename(out).split('.')[0]) or 'Replay'
    with open(KERNEL) as f:
        body = f.read()
    with open(out, 'w') as f:
        f.write(body)
        f.write(f'\n\nnamespace ProofCompilerReplay{name}\nopen KernelLrat\n\n')
        f.write('/-- Core clauses of the CNF (ids, lengths, literals), packed. -/\n')
        f.write('def coreD : List Nat := [' + ', '.join(pc) + ']\n\n')
        f.write('/-- Proof steps (deletions dropped), packed. -/\n')
        f.write('def stepD : List Nat := [' + ', '.join(ps) + ']\n\n')
        f.write(f'noncomputable def core : List Nat := unpackC {w} {per} {len(core)} coreD\n')
        f.write(f'noncomputable def steps : List Nat := unpackC {w} {per} {len(flat)} stepD\n\n')
        f.write('theorem replay : check core steps = true := by decide +kernel\n\n')
        f.write('theorem unsat (τ : Nat → Bool) : ¬ ∀ c ∈ coreClauses core, ClauseSat τ c :=\n'
                '  check_sound core steps replay τ\n\n')
        f.write(f'end ProofCompilerReplay{name}\n')
    hints = sum(len(h) for _, _, h in steps)
    return dict(lean=out, core_clauses=len(core_ids), steps=len(steps), hints=hints, width=w,
                bytes=os.path.getsize(out))


def _timer():
    """(prefix command, parser of its stderr for the peak RSS in MB) for /usr/bin/time, if it can report memory."""
    if not os.path.exists('/usr/bin/time'):
        return [], lambda err: None
    if sys.platform == 'darwin':
        def parse(err):
            m = re.search(r'(\d+)\s+maximum resident set size', err)       # bytes
            return round(int(m.group(1)) / 1e6) if m else None
        return ['/usr/bin/time', '-l'], parse

    def parse(err):
        m = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', err)  # GNU time, kilobytes
        return round(int(m.group(1)) / 1e3) if m else None
    return ['/usr/bin/time', '-v'], parse


def replay(cnf, proof, workdir, tag):
    d = mkdir(workdir)
    out = os.path.join(d, f'Replay{tag}.lean')
    info = build(cnf, proof, out)
    lean = shlex.split(os.environ.get('PROOF_COMPILER_LEAN', 'lean'))
    pre, parse = _timer()
    t0 = time.time()
    p = subprocess.run(pre + ['nice', '-n', '10'] + lean + [out], capture_output=True, text=True, cwd=ROOT)
    info['seconds'] = round(time.time() - t0, 1)
    info['peak_rss_mb'] = parse(p.stderr)
    errs = [line for line in (p.stdout + p.stderr).splitlines() if 'error' in line.lower()]
    info['ok'] = p.returncode == 0 and not errs
    info['errors'] = errs[:5]
    return info
