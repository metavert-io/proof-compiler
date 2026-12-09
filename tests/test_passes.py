"""Passes and encodings, checked by brute force on small cases (no SAT solver binaries needed)."""
import itertools
import unittest

import helpers
from helpers import satisfiable
from proofcompiler import autocount, passes
from proofcompiler.ir import Problem, Symmetry
from proofcompiler.problems import php, schur


def lex_leq(xs, ys):
    return tuple(xs) <= tuple(ys)


class LexLeader(unittest.TestCase):
    def chain(self, perm, nv, prefix=None):
        P = Problem('t', 'test', 'test')
        for _ in range(nv):
            P.var()
        fam = P.family('lex', 'lex chain', kind='lexleader')
        passes.lex_chain(P, perm, list(range(1, nv + 1)), prefix, fam)
        return P

    def test_chain_is_exactly_lex_leader_for_involutions(self):
        # (1 3)(2 4) on 5 variables: the chain must accept exactly the x with x <=lex sigma(x)
        perm = {1: 3, 3: 1, 2: 4, 4: 2}
        P = self.chain(perm, 5)
        for bits in itertools.product((False, True), repeat=5):
            x = dict(zip(range(1, 6), bits))
            sx = [x[perm.get(v, v)] for v in range(1, 6)]
            want = lex_leq([x[v] for v in range(1, 6)], sx)
            self.assertEqual(satisfiable(P.clauses, x), want, bits)

    def test_prefix_truncates_the_comparison(self):
        perm = {1: 2, 2: 1, 3: 4, 4: 3}
        P = self.chain(perm, 4, prefix={1, 2})
        for bits in itertools.product((False, True), repeat=4):
            x = dict(zip(range(1, 5), bits))
            self.assertEqual(satisfiable(P.clauses, x), x[1] <= x[2], bits)

    def test_prefix_that_is_not_initial_is_cut_at_the_first_gap(self):
        perm = {1: 2, 2: 1, 3: 4, 4: 3}
        P = self.chain(perm, 4, prefix={3, 4})       # the first moved variable is outside: no comparison at all
        self.assertEqual(P.clauses, [])

    def test_involution_check(self):
        self.assertTrue(passes.is_involution({1: 2, 2: 1}))
        self.assertFalse(passes.is_involution({1: 2, 2: 3, 3: 1}))


class Invariance(unittest.TestCase):
    def test_hole_swap_preserves_the_exclusions_but_not_the_counter(self):
        P = php.build(holes=3)
        g = P.symmetries[0].generators[0]
        Q = P.copy()
        keep = [(c, f) for c, f in zip(Q.clauses, Q.fam) if Q.families[f].name != 'atleast']
        Q.clauses, Q.fam = [c for c, _ in keep], [f for _, f in keep]
        self.assertIsNone(passes._invariance(Q, g))
        self.assertIn('atleast', passes._invariance(P, g))

    def test_symmetry_pass_refuses_a_non_involution(self):
        P = Problem('t', 'test', 'test')
        for _ in range(3):
            P.var()
        P.symmetries.append(Symmetry('cyc', [{1: 2, 2: 3, 3: 1}], 'test'))
        with self.assertRaises(passes.Skip):
            passes.REGISTRY['symmetry'].run(P, ['cyc'], None)


class PigeonholeToy(unittest.TestCase):
    def test_totalizer_counts(self):
        for n, k in ((1, 1), (4, 2), (5, 3), (6, 6)):
            P = Problem('t', 'test', 'test')
            xs = [P.var() for _ in range(n)]
            fam = P.family('atleast', 'test')
            php.atleast(P, xs, k, fam)
            for bits in itertools.product((False, True), repeat=n):
                self.assertEqual(satisfiable(P.clauses, dict(zip(xs, bits))), sum(bits) >= k, (n, k, bits))

    def test_spec_is_unsat_iff_more_pigeons_than_holes(self):
        self.assertFalse(satisfiable(php.build(holes=2).clauses))
        self.assertTrue(satisfiable(php.build(holes=2, pigeons=2).clauses))

    def test_greedy_groups_rows_and_the_minimum_cover_groups_holes(self):
        P = php.build(holes=3)
        X, k, fam = php.cardinality_constraints(P)[0]
        adj, pairs, _, _ = autocount.conflict_graph(P, X)
        greedy = autocount.clique_partition(X, adj)
        self.assertEqual(len(greedy), 4)                          # the 4 pigeons (rows)
        if helpers.have_ilp():
            self.assertEqual(len(autocount.ilp_partition(X, adj, pairs)), 3)     # the 3 holes

    @unittest.skipUnless(helpers.have_pysat(), 'python-sat not installed')
    def test_propose_is_checked_and_sound(self):
        P = php.build(holes=3)
        X, k, fam = php.cardinality_constraints(P)[0]
        Q, info = autocount.propose(P, X, k, replace_family=fam, name='amo-groups-replace')
        self.assertEqual(info['groups'], 4)
        self.assertFalse(satisfiable(Q.clauses))
        orig = autocount.clique_partition
        try:                                                      # a group that is not a clique must be refused
            autocount.clique_partition = lambda X, adj, drop=(): [[X[0], X[4]]] + [[x] for x in X[1:4] + X[5:]]
            with self.assertRaises(ValueError):
                autocount.propose(P, X, k, name='amo-groups')
        finally:
            autocount.clique_partition = orig

    @unittest.skipUnless(helpers.have_pysat() and helpers.have_ilp(), 'python-sat, networkx or scipy not installed')
    def test_fewer_groups_than_k_is_a_contradiction(self):
        P = php.build(holes=3)
        X, k, fam = php.cardinality_constraints(P)[0]
        Q, info = autocount.propose(P, X, k, replace_family=fam, name='amo-min-replace', method='ilp')
        self.assertEqual(info['groups'], 3)
        units = [c[0] for c in Q.clauses if len(c) == 1 and Q.families[Q.fam[Q.clauses.index(c)]].name ==
                 'amo-min-replace']
        self.assertTrue(any(-u in units for u in units))


class SchurToy(unittest.TestCase):
    def setUp(self):
        self.P = schur.build(n=14, k=3)
        self.fam = next(f for f in self.P.families if f.lazy is not None)
        self.lazy = self.fam.lazy

    def full_family(self, n=14, k=3):
        return {tuple(self.lazy.clause(x, y, j)) for j in range(k) for x in range(1, n + 1)
                for y in range(x, n + 1) if x + y <= n}

    def test_size_and_instances(self):
        full = self.full_family()
        self.assertEqual(len(full), self.lazy.size())
        self.assertEqual(self.lazy.size(), 147)
        self.assertTrue(all(self.lazy.is_instance(list(c)) for c in full))
        c = self.P.names
        inv = {nm: v for v, nm in c.items()}
        self.assertFalse(self.lazy.is_instance([-inv['c', 1, 0], -inv['c', 2, 0], -inv['c', 4, 0]]))  # 1 + 2 != 4
        self.assertFalse(self.lazy.is_instance([-inv['c', 1, 0], -inv['c', 2, 1], -inv['c', 3, 0]]))  # two colours

    def test_separation_finds_monochromatic_sums(self):
        inv = {nm: v for v, nm in self.P.names.items()}
        model = {inv['c', i, 0] for i in range(1, 15)}             # everything colour 0
        out = self.lazy.separate(model, 1000)
        self.assertEqual({tuple(c) for c in out}, {c for c in self.full_family() if self.lazy.inv[-c[0]][1] == 0})

    def test_colour_swaps_are_symmetries_of_the_family(self):
        for g in self.P.symmetries[0].generators:
            self.assertTrue(self.lazy.invariant_under(g))
            self.assertIsNone(passes._invariance(self.P, g))
        self.assertFalse(self.lazy.invariant_under({1: 4, 4: 1}))  # moves a number, not a colour
        for g in self.lazy.image_maps('all'):
            for c in self.full_family():
                self.assertIn(tuple(self.lazy.image(list(c), g)), self.full_family())

    @unittest.skipUnless(helpers.have_pysat(), 'python-sat not installed')
    def test_cegar_writes_a_checked_subset_until_unsat(self):
        from proofcompiler import lazy
        P = self.P.copy()
        lazy.materialise(P)
        written = {tuple(c) for c, f in zip(P.clauses, P.fam) if P.families[f].kind == 'lazy'}
        self.assertTrue(written and written <= self.full_family())
        from pysat.solvers import Solver
        with Solver(name='cadical195', bootstrap_with=P.clauses) as s:
            self.assertFalse(s.solve())

    @unittest.skipUnless(helpers.have_pysat(), 'python-sat not installed')
    def test_cegar_reports_a_counterexample_when_the_claim_is_false(self):
        from proofcompiler import lazy
        with self.assertRaises(RuntimeError) as cm:
            lazy.materialise(schur.build(n=13, k=3))              # S(3) = 13: a sum-free colouring of 1..13 exists
        self.assertIn('counterexample', str(cm.exception))


if __name__ == '__main__':
    unittest.main()
