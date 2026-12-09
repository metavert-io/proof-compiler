"""The shipped encoders are pinned: every lowered CNF below must keep its SHA-256 (BENCHMARKS.md refers to them).
Lowering needs no SAT solver; the Steinhaus encodings take a few seconds each."""
import os
import unittest

from helpers import tmpdir
from proofcompiler import scheduler
from proofcompiler.passes import REGISTRY, parse_step
from proofcompiler.util import sha256

PINNED = [
    # (problem, steps, SHA-256 of the lowered CNF, clauses)
    ('steinhaus', [], '5b27aacbbed6e369d23ad95ebca22d1a61f8871e57defc530f6286784fbb836a', 419160),
    ('steinhaus', ['symmetry:reflection:nf'], 'c5842a038fbdae377ed7f0d42e95f7c30dca0190d21b1756d477920bcd595c78',
     419179),
    ('steinhaus', ['count:prefix'], 'c299f7f43bb4449fdf5a9e8934c74e12d1b7fc1b42c7e5a35301b2f45b9b2cc5', 16537),
    ('steinhaus', ['count:projection+cap'], 'd3996bc4efabf9781c559854c99f46593f9c0a96384be96bce7094e36b513a03', 8049),
    ('steinhaus', ['count:projection+cap+mono'], '4a1ba8eb65d7dc10690e841c10e06560ccdc9f50d0de3d6ce168e74d90f255d5',
     112977),
    ('erdos609-cover', [], 'c83466c8b57309655a55d2d7c2bead2a9b6472dfdfc46f33263a5df15e90040d', 71237),
    ('php', [], 'bcc048ce7532e89abaccc7e7ed7f60b7d4eac88f858dd848d4d2384a007ba03f', 1376),
]


def lower(problem, steps, path):
    ctx = scheduler.Context(problem)
    P = scheduler.problem_module(problem).build()
    for st in steps:
        n, args = parse_step(st)
        P, _ = REGISTRY[n].run(P, args, ctx)
    P.lower(path, sidecars=False)
    return P


class PinnedEncodings(unittest.TestCase):
    def test_pinned(self):
        d, done = tmpdir()
        try:
            for problem, steps, want, nclauses in PINNED:
                with self.subTest(problem=problem, steps=steps):
                    path = os.path.join(d, 'x.cnf')
                    P = lower(problem, steps, path)
                    self.assertEqual(len(P.clauses), nclauses)
                    self.assertEqual(sha256(path), want)
        finally:
            done()

    def test_trusted_bases(self):
        ctx = scheduler.Context('steinhaus')
        P = scheduler.problem_module('steinhaus').build()
        self.assertEqual(sorted(t.id for t in P.trust), ['T0', 'T1'])
        Q, _ = REGISTRY['count'].run(P, ['projection+cap+mono'], ctx)
        self.assertEqual(sorted(t.id for t in Q.trust), ['E1', 'E2', 'E3', 'E4', 'E5', 'T0'])
        self.assertEqual(Q.weakest_level(), 'L4')
        C = scheduler.problem_module('erdos609-cover').build()
        self.assertEqual({t.level for t in C.trust}, {'L1'})


if __name__ == '__main__':
    unittest.main()
