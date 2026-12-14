"""Finite checks behind S26 (64 uniform readings of the parity reader's output that lose the count).

Usage:  python3 -I check_uniform.py            the checks behind the paper's results (seconds)
        python3 -I check_uniform.py wide       the 11-cell census of Section 4 (descriptive)
        python3 -I check_uniform.py boundary   the reading P := S S (S S) of Section 4 (descriptive)

Plain Python 3, standard library only; it shares no code with lean-ski or the research scripts.

Outcome rule (fixed before the first run).  The default mode exits 0 iff
  1. CHAIN: the top entry after (de)^2, (de)^3 and the symbolic steps Pe -> Pe, Po -> Po are those of Lemma 5;
  2. CERT:  every table T in {e,b,SS,S(SS)} x {e,b} x {e,b,SS,S(SS)} x {e,b} (order T0,T1,T2,T3) has a pattern W
     that passes closure, the 4 fresh and 8 continued bases and the probes (Lemma 6), CAP = 5000;
  3. REST:  for each of the other 561 tables over {d,e,b,SS,S(SS)} and each n = 8..11, some read of the fresh run
     takes more than CAP steps;
  4. DIRECT: plain head reduction of the concrete terms, a second implementation, gives the same data for
     the 64 tables, n = 5,6,7,8 and the three prefixes, and the split of Corollary 3 for n = 5..12.
  5. GROWTH: for P := S S (S S) the fresh run reads everything for n = 6..25 with e-gap 25n+73 (n even), 25n+70 (n odd).
Any other result is printed and the exit code is 1.  Added after the first run: each W has one variable, and for
T = (e,e,e,e) one block closes W (both also decide the exit code); the modes wide and boundary have no outcome rule.
Added after review, also deciding the exit code: the certified datum is compared with the table of Theorem 2 as printed
(GH below), the largest pointer with P10, and the pattern, gaps and substitution of Example 7 with the paper's.

Machine.  Atoms: 'S'; an int p = the tape from position p on (a pointer); other strings = free variables.
An application is a pair.  A stack is a list with the top at the end.  A pointer at the head unfolds to its cell
applied to the next pointer (no step: the two are the same term); the pointer at the end of the tape is the
marker K.  Relative to the frontier k, the pointer p is P_(k-p), the last k-p cells applied to K.
"""
import itertools
import random
import sys

sys.setrecursionlimit(100000)
CAP = 5000
S = 'S'


def ap(*ts):
    t = ts[0]
    for x in ts[1:]:
        t = (t, x)
    return t


def closed(n):
    """closed S-terms with n leaves"""
    if n == 1:
        return [S]
    return [(f, x) for i in range(1, n) for f in closed(i) for x in closed(n - i)]


A = ap(S, ap(S, S), S)
b = ap(S, A)
e = ap(S, ap(S, ap(S, ap(S, S)), b))
d = S
R = ap(S, ap(S, S), S, S, S, S)
SS, SSS = ap(S, S), ap(S, ap(S, S))
V = ['V%d' % i for i in range(1, 7)]
NAME = {d: 'd', e: 'e', b: 'b'}
PROBES = ((d,), (e,), (d, d), (d, e), (e, d), (e, e))


def pp(t, inner=False):
    if not isinstance(t, tuple):
        return 'P%d' % t if isinstance(t, int) else t
    if t in (e, b):
        return NAME[t]
    s = pp(t[0]) + ' ' + pp(t[1], True)
    return '(' + s + ')' if inner else s


# ---------------------------------------------------------------- the machine
def run(h, st, tape, cap=CAP):
    """head reduction to the next read event; (status, steps); st is changed in place.
    status R read, C more than cap steps, H fewer than three entries, else the variable at the head"""
    n, k = 0, len(tape)
    while True:
        while isinstance(h, tuple):
            st.append(h[1])
            h = h[0]
        if isinstance(h, int):
            if h == k:
                return 'R', n
            h = (tape[h], h + 1)
        elif h != S:
            return h, n
        elif len(st) < 3:
            return 'H', n
        elif n == cap:
            return 'C', n
        else:
            x, y, z = st.pop(), st.pop(), st.pop()
            st.append((y, z))
            st.append(z)
            h = x
            n += 1


def read(st, tape, cells, cap=CAP):
    """read cells one by one; (status, gaps, stack, tape)"""
    st, tape, gaps = list(st), list(tape), []
    for c in cells:
        tape.append(c)
        s, n = run((c, len(tape)), st, tape, cap)
        if s != 'R':
            return s, gaps, st, tape
        gaps.append(n)
    return 'R', gaps, st, tape


def start():
    st = V[::-1] + [0]
    s, n = run(R, st, [])
    assert (s, n) == ('R', 18)
    return st


def datum(st, tape):
    """(status, gaps) for each probe"""
    return tuple((s, tuple(g)) for s, g, _, _ in (read(st, tape, p) for p in PROBES))


# ---------------------------------------------------------------- patterns
class Terms:
    """hash-consing, so that equality is identity"""

    def __init__(self):
        self.tab = {}

    def mk(self, f, x):
        return self.tab.setdefault((id(f), id(x)), (f, x))

    def atom(self, a):
        return self.tab.setdefault(a, a)

    def conv(self, ts, fn):
        memo = {}

        def go(t):
            r = memo.get(id(t)) if isinstance(t, tuple) else None
            if r is None:
                if isinstance(t, tuple):
                    r = memo[id(t)] = self.mk(go(t[0]), go(t[1]))
                else:
                    r = self.atom(fn(t))
            return r
        return [go(t) for t in ts]

    def rel(self, ts, k, body):
        """absolute -> relative pointers; a pointer to a place before the body becomes the atom 'pre..'"""
        return self.conv(ts, lambda a: a if isinstance(a, str) else k - a if a >= body else 'pre%d' % a)


def isvar(a):
    return isinstance(a, str) and a[0] in 'Yx'


def absol(T, W, k):
    return T.conv(W, lambda a: k - a if isinstance(a, int) else a)


def match(W, ts):
    """binding of the variables of W that gives ts, or None; both hash-consed in one table"""
    sub, seen = {}, set()

    def go(p, t):
        if (id(p), id(t)) in seen:
            return True
        seen.add((id(p), id(t)))
        if isinstance(p, tuple):
            return isinstance(t, tuple) and go(p[0], t[0]) and go(p[1], t[1])
        if isvar(p):
            return sub.setdefault(p, t) is t
        return p is t
    return sub if len(W) == len(ts) and all(go(p, t) for p, t in zip(W, ts)) else None


def lgg(T, us, vs):
    """least general generalisation; 'pre' atoms always become variables"""
    memo = {}

    def go(u, v):
        key = (id(u), id(v))
        if key not in memo:
            if isinstance(u, tuple) and isinstance(v, tuple):
                memo[key] = T.mk(go(u[0], v[0]), go(u[1], v[1]))
            elif u is v and not isinstance(u, tuple) and not isvar(u) and not str(u).startswith('pre'):
                memo[key] = u
            else:
                go.n += 1
                memo[key] = T.atom('Y%d' % go.n)
        return memo[key]
    go.n = 0
    return [go(u, v) for u, v in zip(us, vs)], go.n


# ---------------------------------------------------------------- the words C(n) and their readings
def chain(n):
    """Lemma 5: the list of S, b and even positions j (for P_j)"""
    k = (n - 1) // 2
    out = [4 * k + 2, S] if n % 2 == 0 else []
    for i in range(k, 0, -1):
        out += [b, b, 4 * i, S, 4 * i - 2, S]
    return out


def phi(T, n):
    return [T[(c // 2) % 4] if isinstance(c, int) else c for c in chain(n)]


def block(T, i):
    return [b, b, T[(2 * i) % 4], S, T[(2 * i - 1) % 4], S]


K_, P2 = 0, 2          # relative pointers
X = ['x%d' % i for i in range(6)]
_f = ap(S, ap(P2, X[0]))
PE = [_f, ap(b, ap(K_, _f)), X[1], X[2], X[3], X[4]]
_g = ap(S, ap(b, X[0]))
PO = [_g, ap(K_, _g, ap(S, ap(K_, _g)), X[1]), X[2], X[3], X[4], X[5]]


def check_chain():
    T, ok = Terms(), True
    st0 = start()
    for n in range(2, 30):
        s, g, st, tape = read(st0, [], [d, e] * n)
        t, out = st[-1], []
        ok &= t[0] == S
        t = t[1]
        while isinstance(t, tuple):
            out.append(t[0])
            t = t[1]
        ok &= s == 'R' and out == chain(n) and t == 0
        pat = T.conv(PE if n % 2 == 0 else PO, lambda a: a)
        ok &= match(pat, T.rel(st[:-7:-1], len(tape), 0)) is not None
    print('1. CHAIN: top entry after (de)^n is S C(n)[P_0] and the stack matches Pe/Po, n = 2..29: %s' % ok)
    for name, P, new in (('Pe', PE, [S, b, b, 4, S, 6]), ('Po', PO, [b, 2, S, 4, S, b])):
        tape = [d, e] * 4
        st = absol(T, P, 8)[::-1]
        s, g, st, tape = read(st, tape, [d, e, d, e])
        sub = match(T.conv(P, lambda a: a), T.rel(st[:-7:-1], len(tape), 0))
        t, out = sub and sub['x0'], []
        while isinstance(t, tuple):
            out.append(t[0])
            t = t[1]
        good = s == 'R' and out == new and t == 'x0'
        ok &= good
        print('   %s --dede--> %s, gaps %s, x0 := %s . x0: %s' % (name, name, g, ' '.join(pp(c, True) for c in out), good))
    return ok


# ---------------------------------------------------------------- certificates
def bases(T):
    """(label, stack, tape, start of the body) at the first boundary before an even block (or the end), >= 2 blocks"""
    out, st0 = [], start()
    for par in (0, 1):                           # n = 2k+2 (even), 2k+1 (odd)
        for k in (2, 3):
            n = 2 * k + 2 - par
            head = [T[(2 * k + 1) % 4], S] if par == 0 else []
            body = [c for i in range(k, k - (2 + k % 2), -1) for c in block(T, i)]
            out.append(('fresh n=%d mod 4' % (n % 4), st0, [], head, body))
            pat = PO if par else PE
            pre = [d, e] * n
            frame = Terms().conv(pat, lambda a: len(pre) - a if isinstance(a, int) else a)[::-1]
            for y in ([], [e]):
                out.append(('cont y=%s n=%d mod 4' % ('e' if y else '-', n % 4), frame, pre, y + head, body))
    return out


def certify(T, h=4, skip=lambda label: False):
    """(W, variables, datum, ..) or a string saying what failed; bases whose label satisfies skip are left out"""
    tab, tops = Terms(), []
    for label, st, tape, head, body in bases(T):
        if skip(label):
            continue
        s, g, st, tape = read(st, tape, head + body)
        if s != 'R':
            return 'base %s: %s' % (label, s)
        if len(st) < h:
            return 'base %s: short' % label
        tops.append(tab.rel(st[:-h - 1:-1], len(tape), len(tape) - len(body)))
    period = block(T, 2) + block(T, 1)
    tape0 = period * 20
    W, nv = tops[0], 0
    for _ in range(40):
        for t in tops:
            if match(W, t) is None or any(isinstance(a, str) and a.startswith('pre') for a in atoms(W)):
                W, nv = lgg(tab, W, t)
        s, g, st, tape = read(absol(tab, W, len(tape0))[::-1], tape0, period)
        if s != 'R':
            return 'closure: %s' % s
        new = tab.rel(st[:-h - 1:-1], len(tape), 0)
        if match(W, new) is not None:
            break
        W, nv = lgg(tab, W, new)
    else:
        return 'no fixpoint'
    # final re-check of everything for this W
    assert all(match(W, t) is not None for t in tops) and match(W, new) is not None
    assert all(a <= len(tape0) for a in atoms(W) if isinstance(a, int))
    D = datum(absol(tab, W, len(tape0))[::-1], tape0)
    for s, g in D:
        if s not in 'RC':
            return 'probe: %s' % s
    return W, nv, D, g_of(T, tab, W, tape0), match(W, new)


def atoms(ts):
    seen, out, todo = set(), set(), list(ts)
    while todo:
        t = todo.pop()
        if isinstance(t, tuple):
            if id(t) not in seen:
                seen.add(id(t))
                todo += t
        else:
            out.add(t)
    return out


def g_of(T, tab, W, tape0):
    return read(absol(tab, W, len(tape0))[::-1], tape0, block(T, 2) + block(T, 1))[1]


LOW = [('e', e), ('b', b), ('SS', SS), ('S(SS)', SSS)]
CERT = [tuple(t) for t in itertools.product([e, b, SS, SSS], [e, b], [e, b, SS, SSS], [e, b])]
SMALL = {d: 'd', e: 'e', b: 'b', SS: 'SS', SSS: 'S(SS)'}


def nameT(T):
    return '(' + ','.join(SMALL.get(t) or pp(t) for t in T) + ')'


def GH(T):
    """the table of Theorem 2, as printed in the paper"""
    if T[1] == e:
        return 49, 11
    return {e: 31, b: 31, SSS: 34, SS: 39 if T[3] == e else 40}[T[2]], 12


def theorem2(T):
    g, h = GH(T)
    return (('R', (1,)), ('R', (g,)), ('R', (1, 1)), ('C', (1,)), ('R', (g, 1)), ('R', (g, h)))


def example7():
    M = ap(S, (3, ap(S, (b, (7, ap(S, (9, ap(S, 'Y1'))))))))
    Q = (1, M)
    bQ = (b, Q)
    W = [bQ, (M, bQ), (1, Q), ap(bQ, (Q, bQ), (1, Q))]
    return W, [33, 11, 11, 1, 18, 1], {'Y1': (b, (13, ap(S, (15, ap(S, 'Y1')))))}


def check_cert():
    ok, data, groups, big = True, {}, {}, 0
    for T in CERT:
        r = certify(T)
        if isinstance(r, str):
            ok = False
            print('   %s FAILED %s' % (nameT(T), r))
            continue
        W, nv, D, g, sub = r
        data[T] = D
        groups.setdefault(D, []).append(T)
        ok &= nv == 1
        if D != theorem2(T):
            ok = False
            print('   %s: datum differs from the table of Theorem 2' % nameT(T))
        big = max([big] + [a for a in atoms(W) if isinstance(a, int)])
        if T == (e,) * 4:
            print('2. CERT: pattern for T = (e,e,e,e), top entry first:')
            for t in W:
                print('     ' + pp(t))
            print('   gaps over two blocks %s' % g)
            tab, tape0 = Terms(), block(T, 1) * 40
            W1 = tab.conv(W, lambda a: a)
            s, g1, st, tape = read(absol(tab, W1, 240)[::-1], tape0, block(T, 1))
            one = match(W1, tab.rel(st[:-5:-1], 246, 0))
            ex = (list(W), g1, one) == example7()
            ok &= s == 'R' and one is not None and ex
            print('   already closed after one block: gaps %s, %s' % (
                g1, one and ', '.join('%s := %s' % (v, pp(t)) for v, t in one.items())))
            print('   the variable after two blocks: %s' % ', '.join('%s := %s' % (v, pp(t)) for v, t in sub.items()))
            print('   pattern, gaps and substitution are those of Example 7: %s' % ex)
    ok &= big == 10
    print('   certified with four entries and one variable: %d of %d; largest pointer P%d' % (len(data), len(CERT), big))
    print('   data equal to the table of Theorem 2: %d of %d' % (sum(data[T] == theorem2(T) for T in data), len(CERT)))
    for D, Ts in sorted(groups.items(), key=lambda x: repr(x[0])):
        print('   datum %s' % ' '.join('%s%s' % (','.join(map(str, g)), '' if s == 'R' else ',>%d' % CAP) for s, g in D))
        print('     %2d tables: %s' % (len(Ts), ' '.join(nameT(T) for T in Ts)))
    return ok, data


def fresh_status(T, n, st0):
    return read(st0, [], phi(T, n))


def check_rest():
    st0, ok, cnt, first = start(), True, 0, {}
    for T in itertools.product([d, e, b, SS, SSS], repeat=4):
        if T in CERT_SET:
            continue
        ss = [fresh_status(T, n, st0)[0] for n in range(8, 12)]
        cnt += 1
        if ss != ['C'] * 4:
            ok = False
            print('   %s: %s' % (nameT(T), ss))
    print('3. REST: %d other tables over {d,e,b,SS,S(SS)}; a read of more than %d steps for each n = 8..11: %s' % (
        cnt, CAP, ok))
    return ok


# ---------------------------------------------------------------- plain head reduction on concrete terms
def arrival(cells, cap_total):
    """first step after which K heads R (c1 (c2 ... (cL K))) V1..V6; None if later than cap_total"""
    t = 'K'
    for c in reversed(cells):
        t = (c, t)
    h, st, n = R, V[::-1] + [t], 0
    while True:
        while isinstance(h, tuple):
            st.append(h[1])
            h = h[0]
        if h == 'K':
            return n
        assert h == S and len(st) >= 3
        if n == cap_total:
            return None
        x, y, z = st.pop(), st.pop(), st.pop()
        st.append((y, z))
        st.append(z)
        h = x
        n += 1


def arr_datum(w):
    N = arrival(w, 10 ** 5)
    if N is None:
        return None
    out = []
    for p in PROBES:
        g, prev, s = [], N, 'R'
        for i in range(1, len(p) + 1):
            cur = arrival(w + list(p[:i]), prev + CAP)
            if cur is None:
                s = 'C'
                break
            g.append(cur - prev)
            prev = cur
        out.append((s, tuple(g)))
    return tuple(out)


def check_direct(data):
    bad = tot = 0
    for T in CERT:
        for n in (5, 6, 7, 8):
            for pre in ([], [d, e] * n, [d, e] * n + [e]):
                tot += 1
                bad += arr_datum(pre + phi(T, n)) != data.get(T)
    print('4. DIRECT: %d runs of plain head reduction, %d differ from the certified datum' % (tot, bad))
    U, split = (e, b), []
    for n in range(5, 13):
        w = [U[((2 * n - c) // 2) % 2] if isinstance(c, int) else c for c in chain(n)]
        row = [arr_datum(pre + w)[1][1][0] for pre in ([], [d, e] * n, [d, e] * n + [e])]
        split.append(row == [31 if n % 2 == 0 else 49] * 3)
        print('   right-anchored (e,b), n=%2d: e-gaps %s' % (n, row))
    return bad == 0 and all(split)


def check_growth():
    X0, st0, ok = ap(S, S, ap(S, S)), start(), True
    gs = []
    for n in range(6, 26):
        s, g, st, tape = read(st0, [], phi((X0,) * 4, n), 20000)
        s2, g2, _, _ = read(st, tape, [e], 20000)
        good = s == s2 == 'R' and g2 == [25 * n + (73 if n % 2 == 0 else 70)]
        ok &= good
        gs.append(g2[0] if g2 else None)
    print('5. GROWTH: P := S S (S S), fresh, n = 6..25 read; e-gaps %s; as stated: %s' % (gs, ok))
    return ok


def visits(st, tape, cells, cap):
    """read(), also returning for each cell the set of positions whose pointer is unfolded during its read"""
    st, tape, gaps, vis = list(st), list(tape), [], []
    for c in cells:
        tape.append(c)
        log = Log(tape)
        s, n = run((c, len(tape)), st, log, cap)
        vis.append(log.seen)
        if s != 'R':
            return s, gaps, st, tape, vis
        gaps.append(n)
    return 'R', gaps, st, tape, vis


class Log(list):
    """a tape that records the order in which its cells are fetched"""

    def __init__(self, tape):
        super().__init__(tape)
        self.seen = []

    def __getitem__(self, i):
        self.seen.append(i)
        return super().__getitem__(i)


def statuses(st, tape, letters, depth, cap):
    """status and gap of every word over letters of length <= depth (a word is cut at its first unfinished read)"""
    out = {}

    def go(st, tape, w):
        for i, c in enumerate(letters):
            s, g, st2, tape2 = read(st, tape, [c], cap)
            out[w + (i,)] = (s, tuple(g))
            if s == 'R' and len(w) + 1 < depth:
                go(st2, tape2, w + (i,))
    go(st, tape, ())
    return out


def eleven():
    cells = [d, e, b] + [t for n in (2, 3, 4) for t in closed(n)]
    assert len(set(cells)) == 11
    return cells


def boundary():
    """Section 4, P := S S (S S), fresh, CAP 20000 (descriptive; no outcome rule)"""
    cap, X0, st0 = 20000, ap(S, S, ap(S, S)), start()
    for n in (12, 13):
        w, head = phi((X0,) * 4, n), 2 if n % 2 == 0 else 0
        s, g, st, tape, vis = visits(st0, [], w, cap)
        print('6. n=%d: gaps of the first and second b of each block %s' % (n, [(g[i], g[i + 1]) for i in range(head, len(w), 6)]))
        for i in range(head, len(w)):
            blk = (i - head) // 6
            old = [j for j in vis[i] if head <= j < head + 6 * blk]
            if (i - head) % 6 < 2 and blk:
                passes = []
                for j in vis[i]:
                    if j == 0:
                        passes.append([])
                    passes[-1].append(j)
                each = {tuple(sorted({j - head - 6 * q for j in ps if 0 <= j - head - 6 * q < 6}))
                        for ps in passes for q in range(blk)}
                print('   block %d, b number %d: %d passes from position 0; offsets run in each older block by each pass: %s' % (
                    blk + 1, (i - head) % 6 + 1, len(passes), ' or '.join(map(str, sorted(each)))))
            elif old:
                print('   block %d, cell %d re-runs old blocks' % (blk + 1, (i - head) % 6))
    tot = dict(live=0, status=0, gaps=0, datum=0, body_unread=0, never=0)
    kinds, base_st = {}, {}
    for n in range(10, 14):
        w, head = phi((X0,) * 4, n), 2 if n % 2 == 0 else 0
        nb = (len(w) - head) // 6
        _, _, st, tape, _ = visits(st0, [], w, cap)
        base, D0 = statuses(st, tape, (d, e, b), 3, cap), None
        D0 = [visits(st, tape, p, cap)[:2] for p in PROBES]
        for s, _ in base.values():
            base_st[s] = base_st.get(s, 0) + 1
        for p in range(head + 6 * (nb - 2)):
            for c in eleven():
                if c == w[p]:
                    continue
                s, g, st, tape, vis = visits(st0, [], w[:p] + [c] + w[p + 1:], cap)
                if s != 'R':
                    kinds[s] = kinds.get(s, 0) + 1
                    continue
                tot['live'] += 1
                new = statuses(st, tape, (d, e, b), 3, cap)
                tot['status'] += {z: v[0] for z, v in new.items()} != {z: v[0] for z, v in base.items()}
                tot['gaps'] += new != base
                D = [visits(st, tape, q, cap) for q in PROBES]
                if [x[:2] for x in D] != D0:
                    tot['datum'] += 1
                    if not any(p in v for v in vis[p + 1:]):
                        tot['body_unread'] += 1
                        tot['never'] += not any(p in v for x in D for v in x[4])
    print('7. one cell replaced, at least two blocks before the last, n = 10..13:')
    print('   not read to the end: %s (C: a read of more than %d steps)' % (kinds, cap))
    print('   read to the end: %(live)d; of these, a status of a word in {d,e,b}^<=3 changes: %(status)d;'
          ' a status or gap changes: %(gaps)d' % tot)
    print('   the probe data change: %(datum)d; of these, the replaced cell is not re-run by a later read of the'
          ' word: %(body_unread)d; nor by a probe: %(never)d' % tot)
    print('   statuses of the unmodified runs (words cut at the first unfinished read): %s' % base_st)
    rng, res, pk = random.Random(26), [0, 0, 0], {}
    for n in range(10, 14):
        w, head = phi((X0,) * 4, n), 2 if n % 2 == 0 else 0
        _, _, st, tape = read(st0, [], w, cap)
        base = {z: v[0] for z, v in statuses(st, tape, (d, e, b), 3, cap).items()}
        for _ in range(300):
            w2 = list(w)
            for p in rng.sample(range(len(w) - 12), 2):
                w2[p] = rng.choice([c for c in eleven() if c != w[p]])
            s, _, st, tape = read(st0, [], w2, cap)
            res[0] += 1
            pk[s] = pk.get(s, 0) + 1
            if s == 'R':
                res[1] += 1
                res[2] += {z: v[0] for z, v in statuses(st, tape, (d, e, b), 3, cap).items()} != base
    print('   random pairs of such replacements: %d; read to the end %d; status changes %d; statuses of the words %s' % (*res, pk))
    live = statuses(st0, [], (d, e), 8, CAP)
    bad = sum((s == 'R') != ((0, 0, 1) not in [z[i:i + 3] for i in range(len(z))]) for z, (s, _) in live.items())
    print('8. {d,e}^<=8 from the start: %d words tried (cut at the first unfinished read), statuses %s;' % (
        len(live), sorted({s for s, _ in live.values()})))
    print('   words whose status differs from "read iff d d e does not occur": %d' % bad)


def why(r):
    """the part of the certificate that fails: base, closure or probe"""
    return 'certified' if not isinstance(r, str) else r.split()[0].rstrip(':') + ' fails (%s)' % (
        'censored' if r.endswith(': C') else 'a variable at the head' if r.split()[-1][0] in 'Yx' else r)


def wide():
    cells, st0, cnt, part, ex = eleven(), start(), {}, {}, {}
    kinds, probes = set(), set()
    pre = {(n, y): read(st0, [], [d, e] * n + [e] * y)[2:] for n in range(8, 16) for y in (0, 1)}
    for T in itertools.product(cells, repeat=4):
        runs = [fresh_status(T, n, st0) for n in range(8, 16)]
        kinds |= {r[0] for r in runs}
        ss = {r[0] for r in runs}
        if ss != {'R'}:
            per = [r[0] for r in runs[4:]]
            key = 'a read > %d for every n = 12..15' % CAP if per == ['C'] * 4 else 'other %s' % [r[0] for r in runs]
        else:
            Ds = {datum(r[2], r[3]) for r in runs}
            probes |= {s for D in Ds for s, _ in D}
            r = certify(T)
            key = 'read, %s, data on n = 8..15: %d' % ('certified' if not isinstance(r, str) else 'not certified', len(Ds))
            if isinstance(r, str) and len(Ds) == 1:
                f = certify(T, skip=lambda l: l.startswith('cont'))
                # the eight continued bases (de)^n y u, all instances; then whole words (de)^n y phi(C(n)), n = 8..15
                base = {l: read(st, tape, h + body)[0] for l, st, tape, h, body in bases(T) if l.startswith('cont')}
                pat = [''.join(base['cont y=%s n=%d mod 4' % (y, c)] for c in range(4)) for y in '-e']
                whole = [''.join(read(*pre[n, y], phi(T, n))[0] for n in range(8, 16)) for y in (0, 1)]
                g = certify(T, skip=lambda l: base.get(l) == 'C')
                k2 = ('started reader: ' + why(f), 'u after (de)^n, (de)^n e for n mod 4 = 0,1,2,3: %s, %s' % tuple(pat),
                      'whole words, n = 8..15: %s, %s' % tuple(whole), 'without the censored bases: ' + why(g))
                if pat == ['CRCR', 'CRCR']:  # crossed: the word of n after the state of (de)^m and (de)^m e
                    x = {(m, y): ''.join(read(*pre[m, y], phi(T, n))[0] for n in range(8, 16))
                         for m in range(8, 12) for y in (0, 1)}
                    k2 += ('crossed, word n = 8..15 after (de)^m, (de)^m e, m = 8..11: %s' % ' '.join(sorted(set(x.values()))),)
                part[k2] = part.get(k2, 0) + 1
                ex.setdefault(k2, nameT(T))
        cnt[key] = cnt.get(key, 0) + 1
    print('wide: %d tables over %d cells' % (len(cells) ** 4, len(cells)))
    for k in sorted(cnt):
        print('   %6d  %s' % (cnt[k], k))
    print('statuses of the words for n = 8..15: %s; of the probes after the words read: %s' % (sorted(kinds), sorted(probes)))
    print('the uncertified tables with one datum (R read, C a read > %d):' % CAP)
    for k in sorted(part):
        print('   %6d  e.g. %s\n           %s' % (part[k], ex[k], '\n           '.join(k)))


CERT_SET = set(CERT)


def main():
    if sys.argv[1:] == ['wide']:
        return wide()
    if sys.argv[1:] == ['boundary']:
        return boundary()
    ok1 = check_chain()
    ok2, data = check_cert()
    ok3 = check_rest()
    ok4 = check_direct(data)
    ok5 = check_growth()
    print('all checks: %s' % ('PASS' if ok1 and ok2 and ok3 and ok4 and ok5 else 'FAIL'))
    sys.exit(0 if ok1 and ok2 and ok3 and ok4 and ok5 else 1)


if __name__ == '__main__':
    main()
