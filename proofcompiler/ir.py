"""The proof compiler's intermediate form (IR) for finite combinatorial problems.

A `Problem` is a claim about a finite structure, stated so that UNSAT means the claim holds:
  * variables with structured names (`names[v]`, e.g. ('y', point, level, bin));
  * clauses in a fixed global order, each tagged with the constraint family it belongs to;
  * `Family` records: what the family means, where it came from (the specification or a pass) and which trust item
    justifies it; a family may be *lazy* (too large to write out: its instances are produced on demand by a
    separation oracle during lowering, CEGAR style, and each produced clause is checked to be an instance);
  * declared symmetries (variable permutations that map the meaning to itself), with the argument why;
  * the trusted base: `TrustItem`s with a level L0-L4 (see TRUST_LEVELS) and a one-line proof or evidence;
  * certificates of lemmas used by passes (their size is part of the total);
  * `meta`: the problem's parameters (the class adapters rebuild encodings from these) and `lineage` (passes applied).
`lower(path)` writes DIMACS CNF (byte-compatible with the original encoders when the clause order is kept) plus a
`.fam` sidecar (family of each clause) and a `.names` sidecar. Lazy families must be written first
(`proofcompiler.lazy.materialise`; the scheduler does this).
"""
import copy

TRUST_LEVELS = {
    'L0': 'no new trust (a subset of the clauses, a search choice, or nothing changed)',
    'L1': 'verified once in Lean for its class',
    'L2': 'validated per instance, by a Lean proof or an independent checker run on this instance',
    'L3': 'certified by the solver (its lemma certificate is cake_lpr-checked and its size counted)',
    'L4': 'trusted, with a written one-line proof recorded in the output',
}
LEVEL_RANK = {'L0': 0, 'L1': 1, 'L2': 2, 'L3': 3, 'L4': 4}


class TrustItem:
    def __init__(self, id, level, statement, proof, origin, evidence=''):
        assert level in TRUST_LEVELS, level
        self.id, self.level, self.statement, self.proof, self.origin, self.evidence = \
            id, level, statement, proof, origin, evidence

    def as_dict(self):
        return dict(id=self.id, level=self.level, statement=self.statement, proof=self.proof, origin=self.origin,
                    evidence=self.evidence)

    def __repr__(self):
        return f'{self.id}[{self.level}]'


class Family:
    """kind: 'spec' (part of the specification's encoding), 'implied' (a consequence added by a pass),
    'lexleader' (symmetry-breaking chains for one global variable order), 'normalform' (problem-supplied WLOG
    clauses), 'lemma' (certified consequence), 'lazy' (instances produced on demand)."""

    def __init__(self, name, meaning, kind='spec', origin='spec', trust=None, lazy=None, order_id=None):
        self.name, self.meaning, self.kind, self.origin, self.trust = name, meaning, kind, origin, trust
        self.lazy = lazy                  # LazyFamily or None
        self.order_id = order_id          # lex order id for 'lexleader' families

    def as_dict(self):
        return dict(name=self.name, meaning=self.meaning, kind=self.kind, origin=self.origin, trust=self.trust)


class LazyFamily:
    """Interface for a family too large to write out.

    `separate(true_vars, limit)` returns up to `limit` clauses of the family violated by a model (the set of true
    variables); `is_instance(clause)` checks that a clause belongs to the family (the per-instance validation, L2);
    `invariant_under(perm)` says whether the whole family is mapped onto itself by a variable permutation (needed
    before symmetry breaking). Optional: `size()` (number of instances, or None if unknown) and, for the `lazysym`
    pass, `image_maps(kind)` (permutations of the family's structure, e.g. adjacent or all transpositions) with
    `image(clause, g)` (the instance a written clause maps to, re-derived from its witness, or None)."""

    def separate(self, true_vars, limit):
        raise NotImplementedError

    def is_instance(self, clause):
        raise NotImplementedError

    def invariant_under(self, perm):
        raise NotImplementedError

    def size(self):
        return None

    def image_maps(self, kind):
        return []

    def image(self, clause, g):
        return None


class Symmetry:
    """A declared symmetry group, given by generators (dicts var -> var, unsigned permutations of the variables
    that map the problem's meaning to itself). `order` is the global variable order used for lex-leader
    (default: variable index order); `prefix` optionally limits each lex chain to the first variables of the order
    (a prefix of a lex comparison is implied by the whole one). `normal_form` optionally names class-supplied WLOG
    clauses for this group."""

    def __init__(self, name, generators, argument, order=None, prefix=None, normal_form=None, gen_names=None):
        self.name, self.generators, self.argument = name, generators, argument
        self.order, self.prefix, self.normal_form = order, prefix, normal_form
        self.gen_names = gen_names or [f'g{i}' for i in range(len(generators))]


class Problem:
    def __init__(self, name, klass, claim):
        self.name, self.klass, self.claim = name, klass, claim
        self.nv = 0
        self.names = {}
        self.clauses = []            # list of lists of ints (treated as immutable)
        self.fam = []                # family index of each clause
        self.families = []
        self.symmetries = []
        self.trust = []              # TrustItems
        self.certs = []              # dicts: name, cnf, hints, raw_bytes, add_bytes, verdict, ...
        self.meta = {}
        self.lineage = []
        self.notes = []

    # ---- construction -------------------------------------------------------------------------------------------
    def var(self, name=None):
        self.nv += 1
        if name is not None:
            self.names[self.nv] = name
        return self.nv

    def family(self, name, meaning, **kw):
        for i, f in enumerate(self.families):
            if f.name == name:
                return i
        self.families.append(Family(name, meaning, **kw))
        return len(self.families) - 1

    def add(self, clause, fam):
        self.clauses.append(list(clause))
        self.fam.append(fam)

    def add_trust(self, item):
        self.trust = [t for t in self.trust if t.id != item.id] + [item]

    def drop_trust(self, ids):
        self.trust = [t for t in self.trust if t.id not in set(ids)]

    def copy(self):
        q = copy.copy(self)
        q.names = dict(self.names)
        q.clauses = list(self.clauses)
        q.fam = list(self.fam)
        q.families = list(self.families)
        q.symmetries = list(self.symmetries)
        q.trust = list(self.trust)
        q.certs = list(self.certs)
        q.meta = copy.deepcopy(self.meta)
        q.lineage = list(self.lineage)
        q.notes = list(self.notes)
        return q

    # ---- queries ------------------------------------------------------------------------------------------------
    def family_counts(self):
        c = {}
        for f in self.fam:
            n = self.families[f].name
            c[n] = c.get(n, 0) + 1
        return c

    def kinds(self):
        return {self.families[f].kind for f in set(self.fam)}

    def has_lazy(self):
        return any(f.lazy is not None and not getattr(f, 'lazy_done', False) for f in self.families)

    def trust_summary(self):
        """Levels of the trusted base, weakest first, e.g. 'L4x3 L2x1 L1x2'."""
        c = {}
        for t in self.trust:
            c[t.level] = c.get(t.level, 0) + 1
        return ' '.join(f'{lv}x{c[lv]}' for lv in sorted(c, key=lambda x: -LEVEL_RANK[x]))

    def weakest_level(self):
        return max((t.level for t in self.trust), key=lambda x: LEVEL_RANK[x], default='L0')

    # ---- lowering -----------------------------------------------------------------------------------------------
    def lower(self, path, sidecars=True):
        """Write DIMACS CNF (`p cnf NV NC`, one clause per line ending in 0) and sidecars. Lazy families must be
        materialised first."""
        with open(path, 'w') as f:
            f.write(f'p cnf {self.nv} {len(self.clauses)}\n')
            f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in self.clauses))
        if sidecars:
            with open(path + '.fam', 'w') as f:
                f.write(''.join(self.families[i].name + '\n' for i in self.fam))
            with open(path + '.names', 'w') as f:
                f.write(''.join(f'{v} {" ".join(map(str, n)) if isinstance(n, tuple) else n}\n'
                                for v, n in sorted(self.names.items())))
        return path

    def summary(self):
        return dict(name=self.name, klass=self.klass, vars=self.nv, clauses=len(self.clauses),
                    families=self.family_counts(), trust=[t.as_dict() for t in self.trust],
                    lineage=list(self.lineage), certs=[{k: v for k, v in c.items() if k != 'files'}
                                                       for c in self.certs])
