"""The LRAT reader: binary and ASCII forms, statistics, core, learned clauses, the corrupted-proof control."""
import os
import unittest

import helpers  # noqa: F401  (sets up the import path and a temporary runs folder)
from proofcompiler import lrat
from proofcompiler.util import FIXTURES

BIN = os.path.join(FIXTURES, 'php54.trim.lrat')
TXT = os.path.join(FIXTURES, 'php54.trim.txt.lrat')
BAD = os.path.join(FIXTURES, 'php54.bad.lrat')
NCLAUSES = 45          # php54.cnf


class LratReader(unittest.TestCase):
    def test_binary_and_ascii_agree(self):
        b, a = list(lrat.steps(BIN)), list(lrat.steps(TXT))
        self.assertEqual(b, a)
        self.assertEqual(sum(1 for s in b if s[0] == 'a'), 40)

    def test_stats(self):
        st = lrat.stats(NCLAUSES, BIN, want_core=True, want_learned=True)
        self.assertEqual((st['adds'], st['hints'], st['core']), (40, 339, 45))
        self.assertEqual(st['raw_bytes'], os.path.getsize(BIN))
        self.assertLess(st['add_bytes'], st['raw_bytes'])          # deletion steps are not additions
        self.assertEqual(st['core_ids'], list(range(1, 46)))
        self.assertTrue(all(cid > NCLAUSES for cid in st['learned']))
        self.assertEqual(lrat.stats(NCLAUSES, TXT)['hints'], 339)

    def test_the_last_step_derives_the_empty_clause(self):
        adds = [s for s in lrat.steps(BIN) if s[0] == 'a']
        self.assertEqual(adds[-1][2], [])

    def test_corrupt_copy_changes_one_hint(self):
        d, done = __import__('helpers').tmpdir()
        try:
            out = lrat.corrupt_copy(BIN, os.path.join(d, 'bad.lrat'))
            good, bad = list(lrat.steps(BIN)), list(lrat.steps(out))
            self.assertEqual(len(good), len(bad))
            diff = [(g, b) for g, b in zip(good, bad) if g != b]
            self.assertEqual(len(diff), 1)
            g, b = diff[0]
            self.assertEqual((g[0], g[1], g[2]), (b[0], b[1], b[2]))   # same step, same clause
            self.assertEqual(sum(1 for x, y in zip(g[3], b[3]) if x != y), 1)
        finally:
            done()

    def test_c_readers_agree_with_python(self):
        import json
        import subprocess
        from proofcompiler.util import tool
        cstat, ccore = tool('lratstat', required=False), tool('lratcore', required=False)
        if not (cstat and ccore):
            self.skipTest('lratstat/lratcore not built (make -C csrc)')
        py = lrat.stats(NCLAUSES, BIN, want_core=True)
        c = json.loads(subprocess.run([cstat, str(NCLAUSES), BIN], capture_output=True, text=True).stdout)
        for k in ('adds', 'hints', 'lits', 'core', 'raw_bytes', 'add_bytes'):
            self.assertEqual(c[k], py[k], k)
        out = subprocess.run([ccore, str(NCLAUSES), BIN], capture_output=True, text=True).stdout
        self.assertEqual([int(line.split()[0]) for line in out.splitlines()], py['core_ids'])

    def test_archived_bad_proof_differs_from_the_good_one(self):
        good, bad = list(lrat.steps(TXT)), list(lrat.steps(BAD))
        self.assertEqual(sum(1 for x, y in zip(good, bad) if x != y), 1)


if __name__ == '__main__':
    unittest.main()
