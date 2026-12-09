"""Reading LRAT proofs (binary as CaDiCaL/lrat-trim write them, or ASCII): statistics, the core (original clauses
used as hints), learned clauses with their reuse, additions-only bytes, and a corrupted copy for the control.
Binary LRAT: 'a' id lits... 0 hints... 0 ; 'd' ids... 0, varint encoded (literal l -> 2|l| + (l<0), hint likewise).
"""
import os


def _is_binary(data):
    return data[:1] in (b'a', b'd') and not data[:2].isdigit()


def steps(path):
    """Yield ('a', id, lits, hints) and ('d', ids) for every step of a binary or ASCII LRAT file."""
    with open(path, 'rb') as f:
        data = f.read()
    if _is_binary(data):
        n = len(data)
        i = 0
        while i < n:
            c = data[i]
            i += 1
            vals = []
            if c == 97:                        # 'a'
                # id, lits..0, hints..0
                x = s = 0
                while True:
                    b = data[i]; i += 1
                    x |= (b & 0x7f) << s; s += 7
                    if b < 0x80:
                        break
                cid = x >> 1
                lits = []
                while True:
                    x = s = 0
                    while True:
                        b = data[i]; i += 1
                        x |= (b & 0x7f) << s; s += 7
                        if b < 0x80:
                            break
                    if x == 0:
                        break
                    lits.append(-(x >> 1) if x & 1 else (x >> 1))
                hints = []
                while True:
                    x = s = 0
                    while True:
                        b = data[i]; i += 1
                        x |= (b & 0x7f) << s; s += 7
                        if b < 0x80:
                            break
                    if x == 0:
                        break
                    hints.append(-(x >> 1) if x & 1 else (x >> 1))
                yield ('a', cid, lits, hints)
            elif c == 100:                     # 'd'
                while True:
                    x = s = 0
                    while True:
                        b = data[i]; i += 1
                        x |= (b & 0x7f) << s; s += 7
                        if b < 0x80:
                            break
                    if x == 0:
                        break
                    vals.append(x >> 1)
                yield ('d', vals)
            else:
                raise ValueError(f'bad LRAT byte {c} at {i - 1}')
    else:
        for line in data.decode().split('\n'):
            t = line.split()
            if not t:
                continue
            if t[1] == 'd':
                yield ('d', [int(x) for x in t[2:-1]])
                continue
            z = t.index('0', 1)
            yield ('a', int(t[0]), [int(x) for x in t[1:z]], [int(x) for x in t[z + 1:-1]])


def stats(cnf_clauses, path, want_core=False, want_learned=False):
    """Additions, hints, literals, core size (original clauses used as hints), raw and additions-only bytes.
    With want_core: the sorted core clause ids; with want_learned: {id: (lits, uses)} for learned clauses."""
    adds = hints = lits = 0
    core = set()
    learned = {}
    uses = {}
    for st in steps(path):
        if st[0] == 'a':
            _, cid, ls, hs = st
            adds += 1
            lits += len(ls)
            hints += len(hs)
            for h in hs:
                h = abs(h)
                if h <= cnf_clauses:
                    core.add(h)
                elif want_learned:
                    uses[h] = uses.get(h, 0) + 1
            if want_learned:
                learned[cid] = ls
    out = dict(adds=adds, hints=hints, lits=lits, core=len(core), raw_bytes=os.path.getsize(path),
               add_bytes=additions_bytes(path))
    if want_core:
        out['core_ids'] = sorted(core)
    if want_learned:
        out['learned'] = {cid: (ls, uses.get(cid, 0)) for cid, ls in learned.items()}
    return out


def additions_bytes(path):
    """Bytes of the addition steps only (deletion steps just free memory). For ASCII proofs: total bytes."""
    with open(path, 'rb') as f:
        data = f.read()
    if not _is_binary(data):
        return len(data)
    pos = 0
    ab = 0
    n = len(data)

    def rd():
        nonlocal pos
        x = s = 0
        while True:
            b = data[pos]; pos += 1
            x |= (b & 0x7f) << s; s += 7
            if b < 0x80:
                return x
    while pos < n:
        st = pos
        c = data[pos]; pos += 1
        if c == 97:
            rd()
            while rd() != 0:
                pass
            while rd() != 0:
                pass
            ab += pos - st
        elif c == 100:
            while rd() != 0:
                pass
        else:
            raise ValueError('bad byte')
    return ab


def corrupt_copy(src, dst):
    """A copy of a binary LRAT proof with one hint of the first addition step that has hints changed to point at a
    different clause (the corrupted-proof control: cake_lpr must reject it)."""
    with open(src, 'rb') as f:
        data = bytearray(f.read())
    pos = 0

    def rd():
        nonlocal pos
        x = s = 0
        st = pos
        while True:
            b = data[pos]; pos += 1
            x |= (b & 0x7f) << s; s += 7
            if b < 0x80:
                return x, st
    while pos < len(data):
        c = data[pos]; pos += 1
        if c == 97:
            rd()
            while rd()[0] != 0:
                pass
            while True:
                v, st = rd()
                if v == 0:
                    break
                if (v >> 1) > 2:                 # flip bit 2 of the lowest varint byte: the hint id moves by 2
                    data[st] ^= 0x04
                    with open(dst, 'wb') as f:
                        f.write(bytes(data))
                    return dst
        elif c == 100:
            while rd()[0] != 0:
                pass
    raise ValueError('no one-byte hint found to corrupt')
