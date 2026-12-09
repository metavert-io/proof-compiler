# Extending proof-compiler: problems, passes, failure signatures

The compiler is a small Python package (`proofcompiler/`, standard library only for the core). This page describes
the pieces you touch to add a problem or a pass. Two complete, runnable examples live outside the package:
`examples/custom_problem.py` (a problem module) and `examples/custom_pass.py` (a pass and a failure signature);
[EXAMPLES.md](EXAMPLES.md) shows their output, and [API.md](API.md) lists every class and function by module.

## The intermediate form (`proofcompiler/ir.py`)

A `Problem(name, klass, claim)` states a finite claim so that **UNSAT means the claim holds**.

| member | meaning |
|---|---|
| `var(name)` | a new variable; `name` is any tuple, e.g. `('y', point, level, bin)` (kept in `names`) |
| `family(name, meaning, kind=..., origin=..., trust=..., lazy=...)` | a clause family; returns its index. Kinds: `spec`, `implied`, `lexleader`, `normalform`, `lemma`, `lazy` |
| `add(clause, family_index)` | append a clause (a list of non-zero ints, DIMACS literals) |
| `add_trust(TrustItem(id, level, statement, proof, origin, evidence))` | something a reader must accept, with its level L0-L4 and a one-line proof |
| `symmetries` | `Symmetry(name, generators, argument, order=None, prefix=None, normal_form=None, gen_names=None)`; generators are dicts var -> var |
| `certs` | lemma certificates a pass relied on (their hints count in the total) |
| `meta` | parameters; the class adapters rebuild encodings from them |
| `lower(path)` | write DIMACS (`p cnf NV NC`, one clause per line) plus `.fam` and `.names` sidecars |

Every family names the trust item that justifies it. Passes use that link: when a family disappears (a core
re-solve, a relaxation, a re-encoding), its trust item leaves the trusted base unless another family, or a kept
lemma certificate, still rests on it.

**Lazy families.** A family too large to write out is given by a `LazyFamily` object: `separate(true_vars, limit)`
returns instances a model violates, `is_instance(clause)` checks one written clause against the family's
definition, `invariant_under(perm)` answers for symmetry passes, and `size()`, `image_maps(kind)`, `image(clause, g)`
are optional. Lowering (`proofcompiler/lazy.py`) writes instances until the CNF is UNSAT and then checks every
written clause; the written CNF is a subset of the full encoding. `proofcompiler/problems/schur.py` is the small
example.

## A problem module

A problem module is a Python module with:

| name | required | what |
|---|---|---|
| `KLASS` | yes | the problem class; passes look up class adapters by it |
| `build(**params) -> Problem` | yes | the specification, without symmetry breaking |
| `PIPELINES` | yes | named step lists for `bench` |
| `BASELINE` | no | the pipeline `report` compares against (default `'baseline'`) |
| `COUNT_MODELS` | no | `{name: (function(P) -> Problem, description)}` for `count:NAME` |
| `normal_form(P, sym, name)` | no | `(clauses, TrustItem)` of the class's WLOG clauses for `symmetry:GROUP:nf` |
| `lemma_candidates(P)` | no | list of dicts `name, kind, clauses, statement, certify(P, workdir) -> [CNF paths]` for `lemma:NAME` |
| `cardinality_constraints(P)` | no | list of `(inputs, k, family name)`: "at least k of inputs" in every counterexample, for the automatic count passes |
| `LEX_LEVEL` | no | trust level of lex-leader breaks in this class (default L4; L1 if the class has a Lean proof of it) |
| `materialise(P, ctx)` | no | a custom lowering for lazy families (default: `proofcompiler.lazy.materialise`) |

Keys of `P.meta` the compiler itself reads: `seeds` (set by `seeds:N`), `solver_opts` (`solver:...`), `cegar_limit`,
`cegar_images`, `cegar_budget_s` and `cegar_solver` (lazy lowering), `lex_generators` (set by the symmetry pass),
`no_spec_measure` (the specification is too expensive to solve as written: passes that need a proof of their input
wait until another pass has run) and `measure_final_only` (solves take many minutes: measure only a pipeline's
result, not each step).

Register it with `scheduler.register_problem(name, 'module.path', klass=KLASS)`, or add it to `PROBLEMS` and
`KLASS_MODULES` in `proofcompiler/scheduler.py` to make it available on the command line.

If you port an existing encoder, pin its output: lower with `bin/proof-compiler lower` and add the CNF's SHA-256 to
`tests/test_encodings.py`, as the shipped examples do.

## A pass (`proofcompiler/passes.py`)

The outline of a pass (`examples/custom_pass.py` is a complete one):

```python
from proofcompiler.passes import Pass, Skip, register
from proofcompiler.ir import TrustItem

@register
class MyPass(Pass):
    name = 'mypass'              # step syntax: mypass[:arg...]
    kind = 'reencode'            # relaxation | search | symmetry | reencode | lemma
    trust_level = 'L4'           # the strongest trust it may add
    classes = ('*',)             # or the problem classes it applies to
    needs_proof = False          # True: it solves its input first (ctx.solve)
    doc = 'one paragraph for `bin/proof-compiler passes`'

    def run(self, P, args, ctx):
        if not ...:
            raise Skip('why it does not apply')
        Q = P.copy()
        fi = Q.family('my-family', 'what the clauses mean', kind='implied', origin='mypass', trust='M1')
        Q.add([...], fi)
        Q.add_trust(TrustItem('M1', 'L4', 'statement', 'one-line proof', 'mypass'))
        return Q, {'clauses': 1}
```

Rules that keep results honest:

* Return a new `Problem` (start from `P.copy()`); never edit `P`.
* Tag every clause you add with a family whose `trust` names the item that justifies it.
* If the pass may make things worse by its own measure (a lemma that does not pay), return the input and
  `info['rejected'] = True`.
* `ctx.solve(P)` lowers and solves its argument (cached by CNF hash); the result has `verdict`, `hints`, `proof`,
  `sha256` and `_problem` (the lowered problem, with the written instances of lazy families).
* Problem knowledge (a count model, a normal form, lemma candidates) belongs in the problem module's adapters, not
  in the pass.

The scheduler measures every step: failure signatures first, then the precondition, the pass, a solve with every
seed, cake_lpr. A step whose result is not a verified refutation is rejected and the pipeline keeps its input.

## Failure signatures (`library/signatures.json`)

Each record says when a pass is known to fail and what to do about it:

```json
{"id": "SIG-core-of-core", "pass": "core", "when": "...", "test": "lineage-has",
 "params": {"pass": "core", "min": 1}, "action": "warn", "source": "...", "evidence": "..."}
```

`action` is `skip` (the step is not run and the skip is logged with the signature's id) or `warn` (it runs, and the
warning is recorded). `classes` optionally limits a signature to problem classes. Tests are functions registered by
name: `lemma-kind`, `lineage-has`, `clauses-over`, `has-families`, `lazy-unbroken`. Add your own with
`library.register_test(name, fn)`, where `fn(problem, args, params)` returns a reason string when it fires (`args` is
a dict: the step's arguments under `args`, plus `lemma_kind` for `lemma:NAME` and `model` for `count:MODEL`), and load
more records with `library.load_signatures(path)` (a JSON list in the format above) or append them to
`library.SIGNATURES` (as `examples/custom_pass.py` does). A signature should cite its evidence; when a measurement
contradicts one, weaken it (as `SIG-core-of-core` was weakened from skip to warn) rather than keep a rule the data
no longer supports.
