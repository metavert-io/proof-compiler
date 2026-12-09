"""The pass library. Each pass has a name, preconditions (problem classes and a check), a transformation, the trust
level of what it adds, known failure signatures (library/signatures.json) and a measured history
(<runs>/history.jsonl, appended by the scheduler; library/reference-history.jsonl holds the shipped measurements).

Pipeline step syntax: 'name[:arg[:arg]]', e.g. 'core', 'seeds:12', 'symmetry:points', 'symmetry:reflection:nf',
'count:prefix', 'lemma:H1', 'lemma:mined'.
"""
import os

from . import backend, lrat
from .ir import TrustItem
from .util import mkdir

REGISTRY = {}


def register(cls):
    REGISTRY[cls.name] = cls()
    return cls


class Skip(Exception):
    """A pass does not apply (precondition false) or was screened out by a failure signature."""


def unused_trust(P, Q):
    """Trust items that justified only families P had and Q no longer has, and that no certificate Q keeps was
    derived under (a certified lemma rests on every trust item of the problem it was certified in)."""
    before = {P.families[f].trust for f in set(P.fam)}
    after = {Q.families[f].trust for f in set(Q.fam)}
    needed = {d for c in Q.certs for d in c.get('trust_deps', [])}
    return sorted(t for t in before - after if t and t not in needed)


def keep_used_certs(Q):
    """Drop the certificates (and so their size) of lemma families that no clause of Q uses any more."""
    used = {Q.families[f].name for f in set(Q.fam)}
    Q.certs = [c for c in Q.certs if c.get('family') is None or c['family'] in used]


class Pass:
    name = ''
    needs_proof = False         # True: the pass solves its input first (core, lemma)
    kind = ''
    trust_level = 'L0'
    classes = ('*',)
    doc = ''

    def applies(self, P, args):
        if self.classes != ('*',) and P.klass not in self.classes:
            return f'class {P.klass} not in {self.classes}'
        return None

    def run(self, P, args, ctx):
        raise NotImplementedError


# ------------------------------------------------------------------------------------------------ core re-solve ----
@register
class CoreResolve(Pass):
    name = 'core'
    needs_proof = True
    kind = 'relaxation'
    trust_level = 'L0'
    doc = ('Re-solve on the proof\'s own core: keep only the original clauses used as hints by the best proof. '
           'A subset of the clauses, so UNSAT of the subset implies UNSAT of the input: no new trust.')

    def run(self, P, args, ctx):
        res = ctx.solve(P, 'pre-core')
        if res.get('verdict') != 'VERIFIED':
            raise Skip('input not verified UNSAT')
        keep = backend.core_ids(len(res.get('_problem', P).clauses), res['proof'])
        src = res.get('_problem', P)          # the lowered problem (with written instances of lazy families)
        Q = src.copy()
        Q.clauses = [src.clauses[i - 1] for i in keep]
        Q.fam = [src.fam[i - 1] for i in keep]
        Q.symmetries = []          # a subset is no longer invariant: symmetry passes must not follow
        Q.notes.append(f'core: {len(keep)} of {len(src.clauses)} clauses of CNF {res["sha256"][:16]} '
                       f'(proof seed {res["seed"]}); each kept clause is clause #i of the input (subset check)')
        import copy as _c
        for i, fam in enumerate(Q.families):
            if fam.lazy is not None:
                nf = _c.copy(fam)
                nf.lazy = None     # the written instances are kept; nothing more is written for a core
                Q.families[i] = nf
        # trust items that justified only families the core no longer uses leave the trusted base, unless a kept
        # certificate was derived under them
        keep_used_certs(Q)
        gone = unused_trust(src, Q)
        if gone:
            Q.drop_trust(gone)
            Q.notes.append(f'core: trust items no longer needed: {gone}')
        return Q, dict(core_of=res['sha256'], kept=len(keep), of=len(src.clauses), trust_dropped=gone)


@register
class SolverOptions(Pass):
    name = 'solver'
    kind = 'search'
    trust_level = 'L0'
    doc = 'CaDiCaL options for the final solve, e.g. solver:unsat (preset) - a search choice, no new trust.'

    def run(self, P, args, ctx):
        Q = P.copy()
        Q.meta['solver_opts'] = ['--' + a for a in args]
        return Q, dict(opts=Q.meta['solver_opts'])


# ------------------------------------------------------------------------------------------------ relaxation -------
@register
class Relax(Pass):
    name = 'relax'
    needs_proof = False
    kind = 'relaxation'
    trust_level = 'L0'
    doc = ('Drop a whole clause family (core-guided: chosen because cores of this or related proofs do not use it). '
           'A subset of the clauses: UNSAT of the result still proves the claim, and the family\'s trust item leaves '
           'the trusted base when no other family needs it. If the result is satisfiable the step is rejected.')

    def run(self, P, args, ctx):
        if not args:
            raise Skip('which family?')
        names = set(args[0].split('+'))
        present = {P.families[f].name for f in set(P.fam)}
        if not names & present:
            raise Skip(f'no family {sorted(names)} (has {sorted(present)})')
        Q = P.copy()
        keep = [(c, f) for c, f in zip(Q.clauses, Q.fam) if Q.families[f].name not in names]
        Q.clauses = [c for c, f in keep]
        Q.fam = [f for c, f in keep]
        keep_used_certs(Q)
        gone = unused_trust(P, Q)
        Q.drop_trust(gone)
        Q.symmetries = [s for s in Q.symmetries]      # a relaxation keeps symmetries only if they were family-wide
        Q.notes.append(f'relax: dropped {sorted(names)} ({len(P.clauses) - len(Q.clauses)} clauses); '
                       f'trust items no longer needed: {gone}')
        return Q, dict(dropped=sorted(names), clauses=len(P.clauses) - len(Q.clauses), trust_dropped=gone)


# ------------------------------------------------------------------------------------------------ seed sweep -------
@register
class SeedSweep(Pass):
    name = 'seeds'
    kind = 'search'
    trust_level = 'L0'
    doc = 'Solve with seeds 1..N and keep the smallest verified proof (no change to the CNF, no new trust).'

    def run(self, P, args, ctx):
        n = int(args[0]) if args else 12
        Q = P.copy()
        Q.meta['seeds'] = list(range(1, n + 1))
        return Q, dict(seeds=n)


# ------------------------------------------------------------------------------------------------ lazy granularity -
@register
class LazyGranularity(Pass):
    name = 'lazy'
    kind = 'search'
    trust_level = 'L0'
    doc = ('For problems with a lazy family: how many violated instances the CEGAR lowering writes per round '
           '(a search choice: any subset of a valid family is valid, so no new trust).')

    def applies(self, P, args):
        return None if P.has_lazy() else 'no lazy family'

    def run(self, P, args, ctx):
        Q = P.copy()
        Q.meta['cegar_limit'] = int(args[0]) if args else 12
        return Q, dict(cegar_limit=Q.meta['cegar_limit'])


@register
class LazyImages(Pass):
    name = 'lazysym'
    kind = 'search'
    trust_level = 'L0'
    doc = ('For problems with a lazy family invariant under a symmetry group: write, with every violated instance the '
           'CEGAR lowering finds, its images under the group\'s generators (adjacent or all transpositions). Images '
           'are instances of the same family (re-checked from their witnesses), so no new trust.')

    def applies(self, P, args):
        return None if P.has_lazy() else 'no lazy family'

    def run(self, P, args, ctx):
        Q = P.copy()
        Q.meta['cegar_images'] = args[0] if args else 'adjacent'
        return Q, dict(cegar_images=Q.meta['cegar_images'])


# ------------------------------------------------------------------------------------------------ symmetry ---------
def _invariance(P, perm, skip_kinds=('lexleader', 'lazy')):
    """Does the variable permutation map the clause set (except families of the skipped kinds) onto itself? Lazy
    families answer for themselves. Returns None if invariant, else a reason."""
    sup = set(perm)
    idx = [i for i, c in enumerate(P.clauses)
           if P.families[P.fam[i]].kind not in skip_kinds and any(abs(l) in sup for l in c)]
    if not idx:
        return None
    base = {tuple(sorted(P.clauses[i])) for i in idx}
    for i in idx:
        img = tuple(sorted((perm.get(abs(l), abs(l)) * (1 if l > 0 else -1)) for l in P.clauses[i]))
        if img not in base:
            return f'clause {i + 1} ({P.families[P.fam[i]].name}) maps outside the clause set'
    for f in P.families:
        if f.lazy is not None and not f.lazy.invariant_under(perm):
            return f'lazy family {f.name} not invariant'
    return None


def is_involution(perm):
    return all(perm.get(f, f) == v for v, f in perm.items())


def lex_chain(P, perm, order, prefix, fam):
    """Lex-leader x <=_lex perm(x) over the variable order, as clauses with one auxiliary 'equal so far' variable
    per step (the chain of the Erdős #609 Lean generator). `perm` must be an involution: then the comparison only
    needs the first variable of each moved pair (v, perm v), since fixed variables and the second variable of a
    pair can never be the first difference. With `prefix`, the chain stops at the first moved variable outside
    `prefix` (a prefix of a lex comparison is implied by the whole comparison)."""
    seq, seen = [], set()
    for v in order:
        f = perm.get(v, v)
        if f == v or v in seen:
            continue
        if prefix is not None and v not in prefix:
            break
        seen.add(f)
        seq.append((v, f))
    prev = None
    for i, (e, f) in enumerate(seq):
        cl = [-e, f]
        P.add(cl if prev is None else [-prev] + cl, fam)
        if i + 1 < len(seq):
            nxt = P.var(('lexeq', fam, i))
            for cl in ([-e, -f, nxt], [e, f, nxt]):
                P.add(cl if prev is None else [-prev] + cl, fam)
            prev = nxt
    return len(seq)


@register
class SymmetryBreak(Pass):
    name = 'symmetry'
    kind = 'symmetry'
    trust_level = 'L4'      # L1 where the class's normal form is Lean-verified (Erdős #609); invariance check is L2 evidence
    doc = ('Lex-leader constraints for a declared symmetry group (or the class\'s normal-form clauses for it). '
           'Precondition: every generator maps the current clause set (except earlier lex-leader chains of the same '
           'variable order) onto itself; checked on this instance.')

    def run(self, P, args, ctx):
        if not args:
            raise Skip('which symmetry?')
        sym = next((s for s in P.symmetries if s.name == args[0]), None)
        if sym is None:
            raise Skip(f'no declared symmetry {args[0]} (declared: {[s.name for s in P.symmetries]})')
        mode = args[1] if len(args) > 1 else 'lex'
        if mode == 'nf' and (sym.normal_form is None or not hasattr(ctx.klass_module(P), 'normal_form')):
            raise Skip(f'the class has no normal form for {sym.name}')
        # re-check every generator already used for lex-leader, and the new ones
        old = P.meta.get('lex_generators', [])
        gens = [(sym.name, g, n) for g, n in zip(sym.generators, sym.gen_names)]
        olds = [(nm, gs) for nm, gs in old]
        for nm, g, gn in gens:
            if mode != 'nf' and not is_involution(g):
                raise Skip(f'generator {gn} of {nm} is not an involution (the lex chain needs one)')
            why = _invariance(P, g)
            if why:
                raise Skip(f'generator {gn} of {nm}: {why}')
        for nm, gi in olds:
            s0 = next((s for s in P.symmetries if s.name == nm), None)
            if s0 is not None:
                for g in s0.generators:
                    why = _invariance(P, g)
                    if why:
                        raise Skip(f'earlier lex-leader group {nm} no longer invariant: {why}')
        ncheck = sum(1 for c in P.clauses)
        Q = P.copy()
        if mode == 'nf':
            mod = ctx.klass_module(P)
            cls, item = mod.normal_form(Q, sym, sym.normal_form)
            fi = Q.family(f'nf-{sym.name}', f'normal form for {sym.name}: {item.statement}', kind='normalform',
                          origin=f'symmetry:{sym.name}:nf', trust=item.id)
            for c in cls:
                Q.add(c, fi)
            # WLOG clauses are not consequences: every lex-leader generator used earlier must still preserve the
            # clause set with them (otherwise e.g. 'sort the points' then 'reflect' would be unsound)
            for nm, gi in olds:
                s0 = next((s for s in P.symmetries if s.name == nm), None)
                for g, gn in zip(s0.generators if s0 else [], s0.gen_names if s0 else []):
                    why = _invariance(Q, g)
                    if why:
                        raise Skip(f'normal form {sym.normal_form} breaks the earlier lex-leader group {nm} '
                                   f'(generator {gn}: {why})')
            item.evidence = (f'generator(s) {", ".join(sym.gen_names)} checked to map the {ncheck}-clause CNF onto '
                             f'itself (invariance check, L2)')
            Q.add_trust(item)
            info = dict(mode='nf', clauses=len(cls))
        else:
            order = sym.order or list(range(1, P.nv + 1))
            fi = Q.family(f'lex-{sym.name}', f'lex-leader x <= sigma(x) for the generators of {sym.name}',
                          kind='lexleader', origin=f'symmetry:{sym.name}', trust='W-' + sym.name, order_id='index')
            n0 = len(Q.clauses)
            pairs = 0
            for g in sym.generators:
                pairs += lex_chain(Q, g, order, sym.prefix, fi)
            Q.meta['lex_generators'] = olds + [(sym.name, len(sym.generators))]
            lvl = ctx.klass_module(P).__dict__.get('LEX_LEVEL', 'L4')
            Q.add_trust(TrustItem(
                'W-' + sym.name, lvl, f'symmetry breaking by lex-leader for {sym.name} '
                f'({len(sym.generators)} generators)',
                f'{sym.argument}; the lex-least model of an orbit (variable index order) satisfies x <= sigma(x) for '
                f'every group element sigma, and a prefix of a lex comparison is implied by the whole one '
                f'(Crawford-Ginsberg-Luks-Roy 1996)', f'symmetry:{sym.name}',
                evidence=f'all {len(sym.generators)} generators checked to map the {ncheck}-clause CNF (lex chains '
                         f'excluded) onto itself (invariance check, L2)'))
            info = dict(mode='lex', generators=len(sym.generators), pairs=pairs, clauses=len(Q.clauses) - n0)
        Q.notes.append(f'symmetry {sym.name} ({mode}): {info}')
        return Q, info


# ------------------------------------------------------------------------------------------------ count ------------
@register
class CountReencode(Pass):
    name = 'count'
    kind = 'reencode'
    trust_level = 'L4'
    doc = ('Replace one-hot placements by explicit counts (or add explicit count constraints), using the problem '
           'class\'s count model; records each soundness lemma with its trust level.')

    def run(self, P, args, ctx):
        mod = ctx.klass_module(P)
        models = getattr(mod, 'COUNT_MODELS', {})
        if args and args[0] in ('amo-groups', 'amo-groups-replace', 'amo-min', 'amo-min-replace'):
            # automatic proposal (generic): exclusion cliques among a counter's inputs, checked per instance (L2)
            cc = getattr(mod, 'cardinality_constraints', None)
            cons = cc(P) if cc is not None else []
            if not cons:
                raise Skip(f'class {P.klass} declares no cardinality constraints for this problem')
            from . import autocount
            Q, info = P, {}
            for X, k, famname in cons:
                try:
                    Q, inf = autocount.propose(Q, X, k, replace_family=famname if args[0].endswith('replace') else None,
                                               name=args[0], method='ilp' if args[0].startswith('amo-min') else 'greedy')
                except ValueError as e:
                    raise Skip(f'soundness check failed: {e}')
                except ImportError as e:
                    raise Skip(f'{e}: the automatic count passes need python-sat (amo-min also networkx, scipy, numpy)')
                info.update(inf)
            Q.notes = list(P.notes) + [f'count model {args[0]} (automatic): {info}']
            return Q, dict(model=args[0], **info)
        if not args or args[0] not in models:
            raise Skip(f'no count model {args[:1]} for class {P.klass} (has: {sorted(models)})')
        fn, desc = models[args[0]]
        Q = fn(P)
        Q.lineage = list(P.lineage)
        names = {f.name for f in Q.families}
        # certificates stay only while their lemma clauses do (a replacing re-encoding drops them)
        Q.certs = [c for c in P.certs if c.get('family', 'lemma-' + c['name'].split(':')[0]) in names]
        Q.trust = [t for t in Q.trust if not t.id.startswith('L-') or 'lemma-' + t.id[2:] in names]
        dropped = sorted({t.id for t in P.trust} - {t.id for t in Q.trust})
        Q.notes = list(P.notes) + [f'count model {args[0]}: {desc}; trust items dropped: {dropped}']
        return Q, dict(model=args[0], dropped=dropped)


# ------------------------------------------------------------------------------------------------ lemma ------------
@register
class CertifiedLemma(Pass):
    name = 'lemma'
    needs_proof = True
    kind = 'lemma'
    trust_level = 'L3'
    doc = ('Insert lemma clauses certified separately (F_sub AND NOT lemma is UNSAT, cake_lpr-checked); keep them only '
           'if main proof + lemma certificate gets smaller than the main proof alone. Lemmas come from the class '
           '(named) or are mined from the current proof (short learned clauses with the most reuse).')

    def run(self, P, args, ctx):
        which = args[0] if args else 'mined'
        base = ctx.solve(P, 'pre-lemma')
        if base.get('verdict') != 'VERIFIED':
            raise Skip('input not verified UNSAT')
        h0 = base['hints']
        wd = mkdir(os.path.join(ctx.workdir, f'lemma-{which}-{base["sha256"][:12]}'))
        certs = []
        if which == 'mined':
            k = int(args[1]) if len(args) > 1 else 8
            maxlen = int(args[2]) if len(args) > 2 else 2
            st = lrat.stats(len(base.get('_problem', P).clauses), base['proof'], want_learned=True)
            cand = [(ls, u) for cid, (ls, u) in st['learned'].items() if 0 < len(ls) <= maxlen and u > 0]
            cand.sort(key=lambda t: (-t[1], len(t[0])))
            lem = [ls for ls, u in cand[:k]]
            if not lem:
                raise Skip('no short learned clauses to mine')
            statement = f'{len(lem)} mined clauses (length <= {maxlen}, most reused in the proof)'
            # one certificate: F AND (s_1 or ... or s_k) AND (s_j -> not l) for l in C_j
            path = os.path.join(wd, 'cert.cnf')
            src = base.get('_problem', P)
            nv = src.nv
            sel, extra = [], []
            for C in lem:
                nv += 1
                sel.append(nv)
                for l in C:
                    extra.append([-nv, -l])
            extra.append(sel)
            with open(path, 'w') as f:
                f.write(f'p cnf {nv} {len(src.clauses) + len(extra)}\n')
                f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in src.clauses))
                f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in extra))
            cert_paths = [path]
        else:
            mod = ctx.klass_module(P)
            cands = {c['name']: c for c in getattr(mod, 'lemma_candidates', lambda P: [])(P)}
            if which not in cands:
                raise Skip(f'no lemma {which} for this encoding (has: {sorted(cands)})')
            c = cands[which]
            if c.get('certify') is None or not c.get('clauses'):
                raise Skip(f'lemma {which} has no certificate builder')
            lem = c['clauses']
            statement = c['statement']
            cert_paths = c['certify'](P, wd)
        hc = 0
        deps = sorted({t.id for t in P.trust})          # the certificate CNFs rest on the problem's trusted base
        for cp in cert_paths:
            r = backend.solve(cp, cp[:-4], seed=None)
            if r.get('verdict') != 'VERIFIED':
                raise Skip(f'lemma certificate {os.path.basename(cp)} not verified: {r.get("result")} '
                           f'{r.get("verdict")}')
            hc += r['hints']
            certs.append(dict(name=f'{which}:{os.path.basename(cp)}', family=f'lemma-{which}', trust_deps=deps,
                              cnf=cp, sha256=r['sha256'], hints=r['hints'],
                              raw_bytes=r['raw_bytes'], add_bytes=r['add_bytes'], verdict=r['verdict'],
                              proof=r['proof']))
        Q = P.copy()
        fi = Q.family(f'lemma-{which}', statement, kind='lemma', origin=f'lemma:{which}', trust=f'L-{which}')
        for C in lem:
            Q.add(C, fi)
        main = ctx.solve(Q, f'lemma-{which}-main')
        if main.get('verdict') != 'VERIFIED':
            raise Skip('main proof with the lemma not verified')
        h1 = main['hints']
        keep = h1 + hc < h0
        info = dict(lemma=which, clauses=len(lem), cert_hints=hc, main_hints=h1, before=h0, kept=keep,
                    certs=len(certs))
        if not keep:
            P2 = P.copy()
            P2.notes.append(f'lemma {which} rejected: main {h1} + certificate {hc} = {h1 + hc} >= {h0}')
            info['rejected'] = True
            return P2, info
        Q.certs = list(P.certs) + certs
        Q.add_trust(TrustItem(f'L-{which}', 'L3', statement,
                              f'certified: {len(certs)} certificate CNF(s) UNSAT, cake_lpr s VERIFIED UNSAT, '
                              f'{hc} hints counted in the total; derived under {", ".join(deps)}', f'lemma:{which}',
                              evidence=', '.join(c['sha256'][:16] for c in certs)))
        Q.notes.append(f'lemma {which} kept: main {h1} + certificate {hc} = {h1 + hc} < {h0}')
        return Q, info


def parse_step(step):
    parts = step.split(':')
    return parts[0], parts[1:]
