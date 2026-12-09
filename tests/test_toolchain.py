"""End to end with the SAT toolchain (CaDiCaL -> lrat-trim -> cake_lpr). Skipped when the tools are missing (run
scripts/install-tools.sh). The Lean replay test runs only with PROOF_COMPILER_TEST_LEAN=1 (it needs elan or lean)."""
import os
import platform
import subprocess
import unittest

import helpers
from proofcompiler import backend, scheduler
from proofcompiler.util import tool

TOOLS = helpers.have_tools()


def pinned_cadical():
    """The benchmark's exact numbers hold for CaDiCaL 3.1.0 on ARMv8 (its search is deterministic for one binary,
    not across architectures); elsewhere the tests check only what any correct build must give."""
    if not TOOLS or platform.machine().lower() not in ('arm64', 'aarch64'):
        return False
    out = subprocess.run([tool('cadical'), '--version'], capture_output=True, text=True).stdout.strip()
    return out == '3.1.0'


@unittest.skipUnless(TOOLS, 'cadical, lrat-trim and cake_lpr not found (scripts/install-tools.sh)')
class Toolchain(unittest.TestCase):
    def test_selftest_controls(self):
        for name, outcome, ok in backend.selftest():
            with self.subTest(control=name):
                self.assertTrue(ok, f'{name}: {outcome}')

    def test_steinhaus_route_d3(self):
        ctx = scheduler.Context('steinhaus', seeds=[1], jobs=1)
        rec = scheduler.run_pipeline('steinhaus', ['count:projection+cap+mono'], 'test-D3', ctx, quiet=True)
        self.assertEqual(rec['verdict'], 'VERIFIED')
        self.assertEqual(rec['cnf_sha256'], '4a1ba8eb65d7dc10690e841c10e06560ccdc9f50d0de3d6ce168e74d90f255d5')
        self.assertLess(rec['hints'], 2000)
        if pinned_cadical():
            self.assertEqual(rec['hints'], 447)
        v, _ = backend.corrupted_control(rec['cnf'], rec['proof'], os.path.dirname(rec['proof']))
        self.assertEqual(v, 'REJECTED')

    @unittest.skipUnless(helpers.have_pysat() and helpers.have_ilp(), 'python-sat, networkx or scipy not installed')
    def test_pigeonhole_counts_by_holes(self):
        ctx = scheduler.Context('php', seeds=[1], jobs=1)
        rec = scheduler.run_pipeline('php', ['count:amo-min-replace'], 'test-amo-min', ctx, build_args={'holes': 6},
                                     quiet=True)
        self.assertEqual(rec['verdict'], 'VERIFIED')
        self.assertLessEqual(rec['hints'], 5)
        self.assertIn('C-amo-min-replace', [t['id'] for t in rec['trust']])

    def test_core_keeps_the_trust_a_certified_lemma_rests_on(self):
        ctx = scheduler.Context('steinhaus', seeds=[1], jobs=1)
        rec = scheduler.run_pipeline('steinhaus', ['count:projection+cap+mono', 'lemma:mined', 'core'], 'test-lemma',
                                     ctx, quiet=True)
        self.assertEqual(rec['verdict'], 'VERIFIED')
        ids = sorted(t['id'] for t in rec['trust'])
        if 'L-mined' not in ids:
            self.skipTest('the mined lemma did not pay with this solver build')
        if pinned_cadical():
            self.assertEqual((rec['hints'], rec['cert_hints']), (3, 442))
        self.assertEqual(ids, ['E1', 'E2', 'E3', 'E4', 'E5', 'L-mined', 'T0'])   # the certificate used E1-E4 too

    def test_a_relaxation_that_loses_the_claim_is_rejected(self):
        ctx = scheduler.Context('php', seeds=[1], jobs=1)
        rec = scheduler.run_pipeline('php', ['relax:atleast'], 'test-relax', ctx, build_args={'holes': 3}, quiet=True)
        self.assertIn('not a verified refutation', rec['log'][0]['skipped'])
        self.assertEqual(rec['verdict'], 'VERIFIED')               # the pipeline keeps its input
        self.assertEqual(rec['steps'], ['relax:atleast'])
        self.assertEqual(rec['lineage'], [])

    @unittest.skipUnless(helpers.have_pysat(), 'python-sat not installed')
    def test_schur_lazy_family_with_colour_symmetry(self):
        ctx = scheduler.Context('schur', seeds=[1, 2], jobs=1)
        rec = scheduler.run_pipeline('schur', ['symmetry:colours'], 'test-lex', ctx, quiet=True)
        self.assertEqual(rec['verdict'], 'VERIFIED')
        self.assertEqual(rec['cegar'][0]['family'], 'sum-free')
        self.assertEqual(rec['cegar'][0]['checked'], rec['cegar'][0]['instances'])

    @unittest.skipUnless(os.environ.get('PROOF_COMPILER_TEST_LEAN') == '1', 'set PROOF_COMPILER_TEST_LEAN=1')
    def test_lean_replay_of_route_d3(self):
        from proofcompiler import leanreplay
        ctx = scheduler.Context('steinhaus', seeds=[1], jobs=1)
        rec = scheduler.run_pipeline('steinhaus', ['count:projection+cap+mono'], 'test-D3', ctx, quiet=True)
        d, done = helpers.tmpdir()
        try:
            info = leanreplay.replay(rec['cnf'], rec['proof'], d, 'TestD3')
            self.assertTrue(info['ok'], info['errors'])
            bad = os.path.join(d, 'bad.lrat')
            from proofcompiler import lrat
            lrat.corrupt_copy(rec['proof'], bad)
            info = leanreplay.replay(rec['cnf'], bad, d, 'TestD3Corrupt')
            self.assertFalse(info['ok'])                         # the kernel rejects the corrupted proof
        finally:
            done()


if __name__ == '__main__':
    unittest.main()
