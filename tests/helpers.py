"""Shared test setup: a temporary runs folder (set before proofcompiler is imported) and a brute-force SAT check."""
import atexit
import itertools
import os
import shutil
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
if 'PROOF_COMPILER_RUNS' not in os.environ:
    os.environ['PROOF_COMPILER_RUNS'] = tempfile.mkdtemp(prefix='proof-compiler-test-')
    atexit.register(shutil.rmtree, os.environ['PROOF_COMPILER_RUNS'], True)


def have_pysat():
    try:
        import pysat  # noqa: F401
        return True
    except ImportError:
        return False


def have_ilp():
    try:
        import networkx  # noqa: F401
        import scipy  # noqa: F401
        import numpy  # noqa: F401
        return True
    except ImportError:
        return False


def have_tools():
    from proofcompiler.util import tool
    return all(tool(t, required=False) for t in ('cadical', 'lrat-trim', 'cake_lpr'))


def satisfiable(clauses, fixed=None):
    """Brute force over the variables of `clauses` not fixed by `fixed` (dict var -> bool); for tiny formulas."""
    fixed = dict(fixed or {})
    vs = sorted({abs(lit) for c in clauses for lit in c} - set(fixed))
    for bits in itertools.product((False, True), repeat=len(vs)):
        a = dict(fixed)
        a.update(zip(vs, bits))
        if all(any(a[abs(lit)] == (lit > 0) for lit in c) for c in clauses):
            return True
    return False


def tmpdir():
    d = tempfile.mkdtemp(prefix='proof-compiler-test-')
    return d, lambda: shutil.rmtree(d, ignore_errors=True)
