"""Small helpers shared by the proof compiler: paths, external tools, UTC times, hashing.

Environment variables (all optional):
  PROOF_COMPILER_BIN    folder with cadical, lrat-trim, cake_lpr, lratstat, lratcore (default: <repo>/tools/bin,
                        filled by scripts/install-tools.sh); tools not found there are looked up on PATH
  PROOF_COMPILER_RUNS   where CNFs, proofs, the result cache and the measured history go (default: <repo>/runs)
  PROOF_COMPILER_LEAN   the command that compiles a Lean file for `replay` (default: `lean`; elan picks the
                        toolchain from <repo>/lean-toolchain)
"""
import hashlib
import os
import shutil
import time

PKG = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(PKG)                                   # the repository checkout
RUNS = os.path.abspath(os.environ.get('PROOF_COMPILER_RUNS') or os.path.join(ROOT, 'runs'))
LIBRARY = os.path.join(ROOT, 'library')
DATA = os.path.join(ROOT, 'data')
LEAN_DIR = os.path.join(ROOT, 'lean')
FIXTURES = os.path.join(ROOT, 'tests', 'fixtures')
TOOLS_BIN = os.path.abspath(os.environ.get('PROOF_COMPILER_BIN') or os.path.join(ROOT, 'tools', 'bin'))


class ToolMissing(RuntimeError):
    pass


def tool(name, required=True):
    """Path of an external program: TOOLS_BIN first, then PATH. Raises ToolMissing when required and not found."""
    p = os.path.join(TOOLS_BIN, name)
    if os.path.isfile(p) and os.access(p, os.X_OK):
        return p
    p = shutil.which(name)
    if p or not required:
        return p
    raise ToolMissing(f'{name} not found in {TOOLS_BIN} or on PATH: run scripts/install-tools.sh '
                      f'(or set PROOF_COMPILER_BIN)')


def utc():
    """The current UTC time, e.g. 2026-11-30T21:58:17Z."""
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def sha256(path, n=None):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    d = h.hexdigest()
    return d[:n] if n else d


def mkdir(p):
    os.makedirs(p, exist_ok=True)
    return p


def rel(path):
    """A path relative to the repository when it lies inside it (for records that may be shared)."""
    try:
        r = os.path.relpath(path, ROOT)
    except ValueError:
        return path
    return path if r.startswith('..') else r
