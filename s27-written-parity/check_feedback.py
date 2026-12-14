"""Finite checks behind S27 (fillers with which the parity reader's second round shows a digit of n).

Usage:  python3 -I check_feedback.py            Theorems 2-4, Example 7 and the direct runs (seconds)
        python3 -I check_feedback.py fillers    the enumeration of Section 5; writes fillers.txt (minutes)
        python3 -I check_feedback.py censored   the censored leaves of Section 5 at a higher cap (minutes)

Plain Python 3, standard library only.  The hash-consing and matching code (Terms, match; lgg with small changes) is taken from the
script of S26, check_uniform.py.  The plain reducer (plain, trace) is separate and uses neither patterns nor matching.
Every mode compares its results with the values printed in the paper (PAPER below), ends in `all checks: PASS` or
`all checks: FAIL`, and exits 0 iff it passes.

Machine.  Atoms: 'S'; an int = a pointer (a tape position); other strings = inert symbols (tail entries V1.., holes _0..,
pattern variables y0.. and x0..).  An application is a pair.  A stack is a list with the top at the end.
Positions p >= 0 index the list `tape`, whose end is the front.  Positions p < 0 belong to the START ZONE: p + OFF indexes
the list `zone`, the first cells of the tape (Section 2).  A pointer at the head is an arrival; a pointer that is not the
front is replaced by its cell applied to the next pointer, which is no step, since the two are the same term.
"""
import itertools
import os
import sys

sys.setrecursionlimit(100000)
CAP = 5000             # probes, certificates
SCAP = 3000            # reads of the search
OFF = 10 ** 6
S = 'S'


def ap(*ts):
    t = ts[0]
    for x in ts[1:]:
        t = (t, x)
    return t


def parse(s):
    tok = s.replace('(', ' ( ').replace(')', ' ) ').split()

    def go(i):
        t = None
        while i < len(tok) and tok[i] != ')':
            if tok[i] == '(':
                a, i = go(i + 1)
            else:
                a = tok[i]
            i += 1
            t = a if t is None else (t, a)
        return t, i
    return go(0)[0]


def pp(t, inner=False):
    if not isinstance(t, tuple):
        return str(t)
    s = pp(t[0]) + ' ' + pp(t[1], True)
    return '(' + s + ')' if inner else s


def closed(n):
    return [S] if n == 1 else [(f, x) for i in range(1, n) for f in closed(i) for x in closed(n - i)]


b = parse('S (S (S S) S)')
e = ap(S, ap(S, ap(S, ap(S, S)), b))
d = S
R = parse('S (S S) S S S S')
STAR = parse('S (S S) S'), parse('S (S (S (S S) (S S)))')
JUMP = parse('S (S (S S)) S')
V = ['V%d' % i for i in range(1, 7)]
Q5 = (('d', (d,)), ('e', (e,)), ('b', (b,)), ('ee', (e, e)), ('SS', ((S, S),)))
# the twelve probes of Section 5: e, b, ee and the nine closed S-terms with at most four leaves
Q12 = (('e', (e,)), ('b', (b,)), ('ee', (e, e))) + tuple((pp(t), (t,)) for n in (1, 2, 3, 4) for t in closed(n))


def block(X, Y):
    return [b, b, X, S, Y, S]


# ---------------------------------------------------------------- the machine
def run(h, st, tape, zone=(), low=0, cap=CAP):
    """head reduction to the next read event; (status, steps, arrivals).  st is changed in place.
    status R read, C more than cap steps, H fewer than three entries, 'deep' a cell outside both zones, else the symbol at the head"""
    n, k, arr = 0, len(tape), []
    while True:
        while isinstance(h, tuple):
            st.append(h[1])
            h = h[0]
        if h is S or h == S:
            if len(st) < 3:
                return 'H', n, arr
            if n == cap:
                return 'C', n, arr
            x, y, z = st.pop(), st.pop(), st.pop()
            st.append((y, z))
            st.append(z)
            h = x
            n += 1
        elif isinstance(h, int):
            arr.append(h)
            if h == k:
                return 'R', n, arr
            if h >= low:
                h = (tape[h], h + 1)
            elif h < 0 and 0 <= h + OFF < len(zone):
                h = (zone[h + OFF], h + 1)
            else:
                return 'deep', n, arr
        else:
            return h, n, arr


def read(st, tape, cells, zone=(), low=0, cap=CAP):
    """read cells one by one; (status, gaps, stack, tape, arrivals)"""
    st, tape, gaps, arr = list(st), list(tape), [], []
    for c in cells:
        tape.append(c)
        s, n, a = run((c, len(tape)), st, tape, zone, low, cap)
        if s != 'R':
            return s, gaps, st, tape, arr
        gaps.append(n)
        arr += a
    return 'R', gaps, st, tape, arr


# ---------------------------------------------------------------- patterns (hash-consed: equality is identity)
class Terms:
    def __init__(self):
        self.tab = {}

    def mk(self, f, x):
        return self.tab.setdefault((id(f), id(x)), (f, x))

    def atom(self, a):
        return self.tab.setdefault(a, a)

    def conv(self, ts, fn):
        memo = {}

        def go(t):
            if not isinstance(t, tuple):
                return self.atom(fn(t))
            r = memo.get(id(t))
            if r is None:
                r = memo[id(t)] = self.mk(go(t[0]), go(t[1]))
            return r
        return [go(t) for t in ts]


def isvar(a):
    return isinstance(a, str) and a[0] in 'yx'


def atoms(ts):
    seen, out, todo = set(), set(), list(ts)
    while todo:
        t = todo.pop()
        if not isinstance(t, tuple):
            out.add(t)
        elif id(t) not in seen:
            seen.add(id(t))
            todo += t
    return out


def match(W, ts):
    """the substitution for the variables of W that gives ts, or None; both hash-consed in one table"""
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
    memo = {}

    def go(u, v):
        k = (id(u), id(v))
        if k not in memo:
            if isinstance(u, tuple) and isinstance(v, tuple):
                memo[k] = T.mk(go(u[0], v[0]), go(u[1], v[1]))
            elif u is v and not isinstance(u, tuple) and not isvar(u):
                memo[k] = u
            else:
                memo[k] = T.atom('y%d' % sum(1 for a in memo.values() if isvar(a)))
        return memo[k]
    return [go(u, v) for u, v in zip(us, vs)]


# Frames are kept top first.  In a pattern a pointer into the front zone is an int i >= 0, the number of cells between it and
# the front (P_i); a pointer into the start zone is the int p < 0 of the machine.
def rel(T, ts, k):
    return T.conv(ts, lambda a: k - a if isinstance(a, int) and a >= 0 else a)


# S24's patterns after (de)^m, m even / odd, with the two cells they can see
K_, P2 = 0, 2
_f = ap(S, ap(P2, 'x0'))
PE = [_f, ap(b, ap(K_, _f)), 'x1', 'x2', 'x3', 'x4']
_g = ap(S, ap(b, 'x0'))
PO = [_g, ap(K_, _g, ap(S, ap(K_, _g)), 'x1'), 'x2', 'x3', 'x4', 'x5']


def start(kind):
    """(stack, tape) at the reader's first read event, or at S24's pattern"""
    if kind == '-':
        st = V[::-1] + [0]
        s, n, _ = run(R, st, [])
        assert (s, n) == ('R', 18)
        return st, []
    P = PE if kind[0] == 'E' else PO
    return Terms().conv(P, lambda a: 2 - a if isinstance(a, int) else a)[::-1], [d, e]


# starts: the reader's first read event; after (de)^m, m even (E) or odd (O), m >= 2; the same followed by e
STARTS = ('-', 'E', 'O', 'Ee', 'Oe')


def word(X, Y, head, k):
    return ([Y, S] if head else []) + block(X, Y) * k


def base(kind, X, Y, head, k, cap=CAP):
    """read [Y S] B^k from a start; (status, stack, tape, position of the word's first letter)"""
    st, tape = start(kind)
    y = [e] if kind[1:] else []
    s, g, st, t2, _ = read(st, tape, y + word(X, Y, head, k), cap=cap)
    return s, st, t2, len(tape) + len(y)


def probes(st, tape, zone, low, w0, Q):
    """datum: for each probe (name, status, gaps, path).  A path lists arrivals; an int i is the position i cells after the front at the
    start of the probe, ('w', i) is the i-th cell of the word (start zone), counted from 0."""
    N, out = len(tape), []
    for nm, p in Q:
        s, g, _, _, a = read(st, tape, p, zone, low)
        out.append((nm, s if s in ('R', 'C', 'H', 'deep') else '?' + str(s)[0], tuple(g),
                    tuple(j - N if j >= 0 else ('w', j + OFF - w0) for j in a) if s == 'R' else ()))
    return tuple(out)


def certify(kind, X, Y, head, j, h, Z, step, Q):
    """pattern W of h entries with  (B) base [Y S] B^j,  (C) closure under B^step,  (P) the probes.  Z None: pointers to before the
    body become variables; Z >= 0: pointers to before the body's cell Z are kept, in the start zone.  Returns a dict or a string."""
    s, st, tape, w0 = base(kind, X, Y, head, j)
    if s != 'R':
        return 'base ' + s
    if len(st) < h:
        return 'short'
    T, B = Terms(), block(X, Y)
    body = len(tape) - 6 * j

    def lab(a):
        if not isinstance(a, int) or a >= body + (Z or 0):
            return len(tape) - a if isinstance(a, int) else a
        return 'x_pre%d' % a if Z is None else a - OFF
    top = T.conv(st[:-h - 1:-1], lab)
    W = top if Z is not None or not any(str(a).startswith('x_pre') for a in atoms(top)) else lgg(T, top, top)
    tape0 = B * (j + 2)
    N, low, zone = len(tape0), len(tape0) - 6 * j, tape
    absol = lambda: T.conv(W, lambda a: N - a if isinstance(a, int) and a >= 0 else a)[::-1]
    for _ in range(30):
        if max([a for a in atoms(W) if isinstance(a, int)] + [0]) > 6 * j:
            return 'pointer too deep'
        s, g, st2, t2, _a = read(absol(), tape0, B * step, zone, low)
        if s != 'R':
            return 'closure ' + s
        new = rel(T, st2[:-h - 1:-1], len(t2))
        sub = match(W, new)
        if sub is not None:
            break
        W = lgg(T, W, new)
    else:
        return 'no fixpoint'
    if match(W, top) is None:
        return 'base not an instance'
    return dict(W=W, T=T, D=probes(absol(), tape0, zone, low, w0, Q), j=j, h=h, Z=Z, gaps=g, sub=sub)


def image(D, N, w0):
    """the datum with all positions counted from the front, for a tape of length N"""
    return tuple((nm, s, g, tuple(a if isinstance(a, int) else a[1] + w0 - N for a in p)) for nm, s, g, p in D)


def direct(kind, X, Y, head, k, Q):
    s, st, tape, w0 = base(kind, X, Y, head, k)
    return None if s != 'R' else (probes(st, tape, (), 0, w0, Q), len(tape), w0)


# ---------------------------------------------------------------- what the paper prints
QQ = 'S (S (S S))'
PAPER = {
    'theorem': {1: (('d', (1,), (1,)), ('e', (29,), (-3, -2, -1, 0, 1)), ('b', (38,), (-3, -2, -1, 0, -1, 0, 1)),
                    ('ee', (29, 12), (-3, -2, -1, 0, 1, 2)), ('SS', (21,), (-3, -2, -1, 0, 1))),
                0: (('d', (1,), (1,)), ('e', (18,), (-1, 0, -1, 0, 1)), ('b', (18,), (-1, 0, -1, 0, 1)),
                    ('ee', (18, 12), (-1, 0, -1, 0, 1, -1, 0, 2)), ('SS', (9,), (-1, 0, -1, 0, 1)))},
    # Lemma 6: M, Q / F, G expanded; y0, y1 here are y1, y2 in the paper; an int i is P_i
    'W': {1: (lambda M: (lambda Q: [ap(Q, ap(1, ap(M, Q))), ap(M, Q, ap(Q, ap(1, ap(M, Q))))])(ap(3, (S, 3), M)))(ap(S, ap(S, S, ap('y0', (S, 'y1'))))),
          0: (lambda F: (lambda G: [ap(G, (S, G), ('y1', G)), ap(F, ap(G, (S, G), ('y1', G)))])((1, F)))(ap(S, 'y0', ap(3, (S, 3), (S, 'y0'))))},
    'sub': {1: {'y0': 7, 'y1': ap(S, S, ap('y0', (S, 'y1')))}, 0: {'y0': ap(7, ap(S, 'y0', ap(9, (S, 9), (S, 'y0')))), 'y1': 5}},
    'block': {1: [38, 8, 4, 1, 10, 1], 0: [18, 12, 4, 1, 14, 1]},
    'n3': (49,),                    # the gap of e for n = 3 and even m
    'jump_s3': (61, 80),            # Y = S (S S) (S S), probe S (S (S S)), n odd / even
    'jump_range': (11, 97),
    'digit_n0': 6,
    'missed': 8,                    # parity ends that e, b, ee do not show
    'fillers': ({'CENSORED': 7564, 'READ': 3308, 'OPEN': 27223},
                {'gaps and statuses show const, paths show const': 3106, 'gaps and statuses show n, paths show n': 31,
                 'gaps and statuses show n, paths show const': 2, 'gaps and statuses show n/2, paths show n/2': 29,
                 'uncertified': 140},
                {'T2': 1, 'T3': 32, 'T4': 29, 'uncertified': 140}, 32, 4, {(10, True): 131, (5, False): 9},
                {(11, 'S S', '?_'): 130, (11, QQ, '?_'): 104, (11, QQ, 'deep'): 2}),
    'censored': ({('C', 'C'): 6255, ('R', 'C'): 550, ('C', '?'): 759}, 550, 550, ('S', 'S (S (S (S S)))')),
}


# ---------------------------------------------------------------- S24's patterns, with pointers
def check_patterns():
    T, ok = Terms(), True
    for m, P in ((2, PE), (3, PO)):
        s, g, st, tape, _ = read(start('-')[0], [], [d, e] * m)
        ok &= s == 'R' and match(T.conv(P, lambda a: a), rel(T, st[:-7:-1], len(tape))) is not None
        st = T.conv(P, lambda a: 2 - a if isinstance(a, int) else a)[::-1]
        s, g, st, tape, _ = read(st, [d, e], [d, e, d, e])
        ok &= s == 'R' and match(T.conv(P, lambda a: a), rel(T, st[:-7:-1], len(tape))) is not None
    print('0. PATTERNS: (de)^2 ends at Pe, (de)^3 at Po, and dede maps each to itself, with pointers: %s' % ok)
    return ok


# ---------------------------------------------------------------- Theorem 2
def common(X, Y, head, bases, h, Q):
    """one pattern for several bases (kind, j), closed under one block, one anchor"""
    T, B, tops = Terms(), block(X, Y), []
    for kind, j in bases:
        s, st, tape, w0 = base(kind, X, Y, head, j)
        assert s == 'R'
        body = len(tape) - 6 * j
        tops.append(T.conv(st[:-h - 1:-1], lambda a: a if not isinstance(a, int) else len(tape) - a if a >= body else 'x_pre%d' % a))
    W = lgg(T, tops[0], tops[0])
    tape0 = B * 10
    N = len(tape0)
    for _ in range(40):
        for t in tops:
            if match(W, t) is None:
                W = lgg(T, W, t)
        st = T.conv(W, lambda a: N - a if isinstance(a, int) else a)[::-1]
        s, g, st2, t2, _a = read(st, tape0, B)
        if s != 'R':
            return 'closure ' + s
        new = rel(T, st2[:-h - 1:-1], len(t2))
        if match(W, new) is not None:
            break
        W = lgg(T, W, new)
    ok = all(match(W, t) is not None for t in tops)
    return dict(W=W, T=T, ok=ok, gaps=g, sub=match(W, new), D=probes(st, tape0, (), 0, 0, Q),
                big=max(a for a in atoms(W) if isinstance(a, int)))


def strip(D):
    return tuple((nm, g, p) for nm, s, g, p in D if s == 'R')


def check_theorem():
    X, Y = STAR
    ok, out = True, {}
    for head in (1, 0):
        need = [(k, 1) for k in STARTS] if head else [('-', 1), ('O', 1), ('Oe', 1), ('E', 2), ('Ee', 2)]
        r = common(X, Y, head, need, 2, Q5)
        if isinstance(r, str):
            print('   head %d: %s' % (head, r))
            return False, None
        good = (r['ok'] and strip(r['D']) == PAPER['theorem'][head] and r['W'] == PAPER['W'][head] and
                r['sub'] == PAPER['sub'][head] and r['gaps'] == PAPER['block'][head] and r['big'] == 3)
        out[head] = r
        ok &= good
        print('1. %s, %d starts: W = %s' % ('Y S B^k, k >= 1 (n even)' if head else 'B^k, k >= 1 (n odd; after (de)^m with m even, k >= 2)',
                                            len(need), [pp(t) for t in r['W']]))
        print('   block gaps %s, substitution %s, largest pointer P%d' % (r['gaps'], {k: pp(v) for k, v in r['sub'].items()}, r['big']))
        for q in r['D']:
            print('      %-3s %s gaps %s path %s' % q)
        print('   as printed: %s' % good)
    ex = True
    for kd in ('E', 'Ee'):
        x = direct(kd, X, Y, 0, 1, Q5)
        ex &= x is not None and x[0][1][:3] == ('e', 'R', PAPER['n3'])
        print('   the exception n = 3 after (de)^m%s, m even, e has gap 49: %s: %s' % (' e' if kd[1:] else '', ex, [q[:3] for q in x[0]] if x else None))
    return ok and ex, out


# ---------------------------------------------------------------- a second implementation on concrete terms
def plain(cells, cap=20000):
    """plain head reduction of R (c1 (.. (cL K))) V1..V6; suffixes are ordinary subterms, recognised by identity.
    [(gap, visited suffixes)] for each read, or None"""
    t = ['K']
    keep = [t]
    for c in reversed(cells):
        t = (c, t)
        keep.append(t)
    L = len(cells)
    suf = {id(x): L - i for i, x in enumerate(keep)}
    h, st, n, last, far, arr, out = R, V[::-1] + [t], 0, 0, -1, [], []
    while True:
        while True:
            j = suf.get(id(h))
            if j is not None:
                arr.append(j)
                if j > far:
                    out.append((n - last, arr))
                    far, last, arr = j, n, []
            if not isinstance(h, tuple):
                break
            st.append(h[1])
            h = h[0]
        if h != S:
            return out if far == L else None
        if n - last > cap or len(st) < 3:
            return None
        x, y, z = st.pop(), st.pop(), st.pop()
        st.append((y, z))
        st.append(z)
        h = x
        n += 1


def plain_datum(w, p):
    r = plain(list(w) + list(p))
    if r is None:
        return None
    N, r = len(w), r[-len(p):]
    return tuple(g for g, _ in r), tuple(j - N for _, a in r for j in a)


def fill(t, z=S):
    return (fill(t[0], z), fill(t[1], z)) if isinstance(t, tuple) else z if t[0] == '_' else t


def check_direct():
    X, Y = STAR
    n_ok = n_bad = 0
    for n in range(3, 13):
        for m, y in [(0, 0)] + [(m, y) for m in (2, 3, 4, 5, n) for y in (0, 1)]:
            if n == 3 and m and m % 2 == 0:
                continue
            w = [d, e] * m + [e] * y + word(X, Y, n % 2 == 0, (n - 1) // 2)
            for nm, g, p in PAPER['theorem'][1 - n % 2]:
                good = plain_datum(w, dict(Q5)[nm]) == (g, p)
                n_ok += good
                n_bad += not good
    print('2. DIRECT: plain head reduction, n = 3..12, after nothing and after (de)^m, (de)^m e, m = 2..5 and m = n: %d agree, %d differ' % (n_ok, n_bad))
    return n_bad == 0


# ---------------------------------------------------------------- the example
EX_TERM = {3: 'S (S S) S S S S (S (S (S S) S) (S (S (S S) S) (S (S (S S)) S (S (S (S (S S)) S (S (S (S (S (S S)) (S (S (S S) S))) K)))))))',
           4: 'S (S S) S S S S (S (S (S S)) S (S (S (S (S S) S) (S (S (S S) S) (S (S (S S)) S (S (S (S (S S)) S (S (S (S (S (S S)) (S (S (S S) S))) K)))))))))'}


def trace(w, p):
    """the head at each moment of the read of the cell p after w, plainly: S for a step, the position for an arrival"""
    t = ['K']
    keep = [t]
    for c in reversed(list(w) + [p]):
        t = (c, t)
        keep.append(t)
    L = len(w) + 1
    suf = {id(x): L - i for i, x in enumerate(keep)}
    h, st, far, out = R, V[::-1] + [t], -1, []
    while True:
        while True:
            j = suf.get(id(h))
            if j is not None:
                far = max(far, j)
                if far >= L - 1:
                    out.append(j)
                if j == L:
                    return out
            if not isinstance(h, tuple):
                break
            st.append(h[1])
            h = h[0]
        x, y, z = st.pop(), st.pop(), st.pop()
        st.append((y, z))
        st.append(z)
        h = x
        if far >= L - 1:
            out.append('S')


def check_example():
    X = Y = JUMP
    ok = True
    for n in (3, 4):
        t = 'K'
        for c in reversed(word(X, Y, n % 2 == 0, 1) + [e]):
            t = (c, t)
        size = pp((R, t)).count('S')
        good = pp((R, t)) == EX_TERM[n] and size == {3: 39, 4: 45}[n]
        ok &= good
        print('3. EXAMPLE n = %d, %d occurrences of S: %s  (%s)' % (n, size, pp((R, t)), good))
    for n in range(3, 24):
        w = word(X, Y, n % 2 == 0, (n - 1) // 2)
        N = len(w)
        want = [N] + ['S'] * 6 + [0] + (['S'] * 5 if n % 2 else ['S'] * 4 + [1] + ['S'] + [2] + ['S'] * 5) + [N + 1]
        good = trace(w, e) == want
        ok &= good
        if n in (3, 4, 7, 8):
            print('   n = %d, word of %d cells, read of e: %s  (%s)' % (n, N, ' '.join(map(str, trace(w, e))), good))
    print('   the same form for n = 3..23: %s' % ok)
    for head in (0, 1):                                     # the invariant: the first entry is S t_0
        st, tape = start('-')
        w, first = word(ap(S, ap(S, ap(S, S)), '_0'), ap(S, ap(S, ap(S, S)), '_1'), head, 5), None
        for i, c in enumerate(w):
            s, g, st, tape, a = read(st, tape, [c])
            if c == b:
                first = i if first is None else first
                ok &= s == 'R' and st[-1] == (S, 0) and (i == first or g == [[11], [16]][head])
            elif i > first if first is not None else False:
                ok &= s == 'R' and (c != S or st[-1] == (S, 0)) and g == ([1] if c == S else [4])
    print('   from the first b on, the first entry is S t_0 after each b, X S and Y S: %s' % ok)
    r = {}
    for head in (0, 1):
        for kp in (0, 1):
            c = best('-', ap(S, ap(S, ap(S, S)), '_0'), ap(S, ap(S, ap(S, S)), '_1'), head, kp, Q5)
            ok &= isinstance(c, dict)
            r[head, kp] = c
            print('   X = S (S (S S)) _0, Y = S (S (S S)) _1, started afresh, front pair %d, k = %d mod 2: base k = %s, %s' % (
                head, kp, c['j'], [(q[0], q[1], q[2], q[3]) for q in c['D']][1]))
            if head == 1 and kp == 1:
                print('      W = %s' % [pp(t) for t in c['W']])
    for head, g, p in ((0, (11,), (('w', 0), 1)), (1, (16,), (('w', 0), ('w', 1), ('w', 2), 1))):
        ok &= all(r[head, kp]['D'][1] == ('e', 'R', g, p) for kp in (0, 1))
    return ok


# ---------------------------------------------------------------- certificates for one class
def best(kind, X, Y, head, kp, Q, jmax=8):
    """first certificate for the words [Y S] B^k, k = kp mod 2, in which the fewest probes stop at a symbol"""
    found, why = None, 'none'
    for j in range(1, jmax + 1):
        if j % 2 != kp:
            continue
        for Z in (None, 0, 6):
            for h in range(2, 6):
                r = certify(kind, X, Y, head, j, h, Z, 2, Q)
                if isinstance(r, str):
                    why = r
                    if r.startswith('base'):
                        return r
                    continue
                r['bad'] = sum(q[1] not in 'RC' for q in r['D'])
                if found is None or r['bad'] < found['bad']:
                    found = r
                if not r['bad']:
                    return r
        if found and j >= found['j'] + 2:
            break
    return found or why


# ---------------------------------------------------------------- the search of Section 5
def subst(t, i, r):
    return (subst(t[0], i, r), subst(t[1], i, r)) if isinstance(t, tuple) else r if t == i else t


def size(t):
    return size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1


def leaves(budget):
    """narrowing: (kind, X, Y), kind READ, CENSORED or OPEN.  A hole that reaches the head while B^9 or Y S B^9 is read is refined"""
    st0 = start('-')[0]
    todo = [('_0', '_1', 2)]
    while todo:
        X, Y, nx = todo.pop()
        res = 'READ'
        for head in (0, 1):
            s = read(st0, [], word(X, Y, head, 9), cap=SCAP)[0]
            if s != 'R':
                res = s
                break
        if res in ('C', 'H') or res[0] == 'V':
            yield 'CENSORED' if res == 'C' else 'STOPPED', X, Y
        elif res == 'READ':
            yield 'READ', X, Y
        elif size(X) + size(Y) > budget:
            yield 'OPEN', X, Y
        else:
            u, v = '_%d' % nx, '_%d' % (nx + 1)
            for r in (((S, u), v), (S, u), S):
                todo.append((subst(X, res, r), subst(Y, res, r), nx + 2))


def norm(X, Y):
    """number the holes in order of appearance"""
    names = {}

    def go(t):
        if isinstance(t, tuple):
            return go(t[0]), go(t[1])
        return names.setdefault(t, 'uvwxyzabcdefgh'[len(names)]) if t[0] == '_' else t
    return pp(go(X)), pp(go(Y))


def law(D):
    """D: data for n = 0, 1, 2, 3 mod 4.  Which function of n do they show?  k = floor((n-1)/2) is the number of blocks"""
    for name, p in (('const', (0, 0, 0, 0)), ('n', (0, 1, 0, 1)), ('n/2', (0, 0, 1, 1)), ('k', (0, 1, 1, 0))):
        if all((D[i] == D[j]) == (p[i] == p[j]) for i in range(4) for j in range(i)):
            return name
    return 'other'


CLS = {0: (1, 1), 1: (0, 0), 2: (1, 0), 3: (0, 1)}      # n mod 4 -> (head, k mod 2);  n = 2k+2 or 2k+1


def keep(C):
    """the probes that no certificate in C stops at a symbol"""
    return [i for i in range(len(Q12)) if all(c['D'][i][1] in 'RC' for c in C)]


def started(X, Y):
    """certificates of the reader started afresh for n = 0..3 mod 4, or None"""
    C = [best('-', X, Y, *CLS[c], Q12, jmax=6) for c in range(4)]
    return None if any(isinstance(c, str) for c in C) else C


def laws(C):
    """what the gaps and statuses show, and what the paths show"""
    q = keep(C)
    return (law([tuple(c['D'][i][:3] for i in q) for c in C]), law([tuple((c['D'][i][1], c['D'][i][3]) for i in q) for c in C]))


def crossed(X, Y):
    """all starts and word classes: (signature, certificates, kept probes).  A signature gives, for each start, the gaps and statuses after
    B^even, B^odd, Y S B^even, Y S B^odd as letters; ? = some read of the word is censored or stops at a symbol"""
    C = {(kd, h, p): best(kd, X, Y, h, p, Q12, jmax=6) for kd in STARTS for h in (0, 1) for p in (0, 1)}
    q = keep([c for c in C.values() if isinstance(c, dict)])
    ids = {}
    sig = ' '.join(kd + ':' + ''.join('?' if isinstance(C[kd, h, p], str) else
                                      'abcdefgh'[ids.setdefault(tuple(C[kd, h, p]['D'][i][:3] for i in q), len(ids))]
                                      for h in (0, 1) for p in (0, 1)) for kd in STARTS)
    return sig, C, q


def kmin(kd, X, Y, h, C, q):
    """least k0 such that the certified data hold for all k >= k0: the certificates start at k <= 6, smaller k by symbolic runs"""
    for k in range(8, 0, -1):
        c, x = C[kd, h, k % 2], direct(kd, X, Y, h, k, Q12)
        if isinstance(c, str) or x is None:
            return k + 1
        u, v = image(c['D'], x[1], x[2]), image(x[0], x[1], x[2])
        if any(u[i] != v[i] for i in q):
            return k + 1
    return 1


CELLS = ['S (S S) (S S)', 'S (S (S S)) _0', 'S (S S) (S (S S))', 'S (S (S (S S))) S', 'S (S S) (S (S (S S)))',
         'S (S (S (S S))) (S S)', 'S S (S (S S) (S S))', 'S S (S (S (S S)) _0)']          # the eight cells of Theorem 3
JSIG = '-:aabb E:cccc O:aaaa Ee:cccc Oe:aaaa'
PQ = [nm for nm, _ in Q12].index(QQ)


def check_jump():
    ok, gaps, stops = True, [], {}
    for xs, ys in itertools.product(CELLS, repeat=2):
        X, Y = parse(xs), parse(ys.replace('_0', '_1'))
        sig, C, q = crossed(X, Y)
        good = sig == JSIG and set(range(12)) - set(q) == ({PQ} if ys in (CELLS[1], CELLS[4], CELLS[7]) else set())
        if PQ not in q:                                     # why the probe S (S (S S)) is left out
            for (kd, h, p), c in C.items():
                want = '?_' if ys != CELLS[4] else '?x' if kd[0] == 'O' else 'deep'
                good &= c['D'][PQ][1] == want
                stops[want] = stops.get(want, 0) + 1
                if want == '?x':                            # it is the unknown x0 of Po: run it on the words themselves
                    for k in (2, 3):
                        s, st, tape, w0 = base(kd, X, Y, h, k)
                        good &= s == 'R' and read(st, tape, Q12[PQ][1])[0] == 'x0'
        i = PQ if ys == CELLS[0] else 0                     # the probe that shows the parity from the start
        o, v = C['-', 0, 0]['D'][i], C['-', 1, 0]['D'][i]
        good &= i in q and o[1] == v[1] == 'R' and o[2] != v[2]
        good &= i == 0 or (o[2][0], v[2][0]) == PAPER['jump_s3']
        gaps += [o[2][0], v[2][0]]
        good &= ('w', 0) in o[3] and ('w', 0) in v[3] and ((o[3] != v[3]) == (ys != CELLS[4]))
        good &= all(kmin(kd, X, Y, h, C, q) <= 1 for kd in STARTS for h in (0, 1))
        ok &= good
        print('   X = %-22s Y = %-22s %s: gap %2d (n odd), %3d (n even)%s%s' % (
            xs, ys.replace('_0', '_1'), Q12[i][0], o[2][0], v[2][0], '' if len(q) == 12 else '; probe %s left out' % QQ, '' if good else '  BAD'))
    ok &= (min(gaps), max(gaps)) == PAPER['jump_range']
    print('   cases in which %s stops, by reason (?_ a hole, ?x the unknown x0 of Po, deep the tape between the zones): %s; gaps from %d to %d' % (
        QQ, stops, min(gaps), max(gaps)))
    print('4. JUMP: 64 pairs, signature %s, every k >= 1: %s' % (JSIG, ok))
    return ok


# Theorem 4: Y -> (the cells X, signature).  k-laws: see the paper
_A, _B5 = ['S S', 'S (S S)'], ['S S', 'S (S S)', 'S (S S S)', 'S (S S (S S))', 'S (S (S S) S)']
G1, G2 = '-:abba E:baba O:abba Ee:baba Oe:abba', '-:abba E:baba O:abab Ee:baba Oe:abab'
G3, G4 = '-:abba E:baba O:ab?? Ee:baba Oe:ab??', '-:abba E:??ab O:abab Ee:??ab Oe:abab'
DIGIT = [('S (S (S (S S) (S S)))', _B5, G1), ('S (S S (S (S (S S) (S S))))', _A, G1), ('S S (S (S (S (S S) (S S))))', _A, G1),
         ('S (S (S (S S) (S (S S) (S S))))', _A[:1], G1), ('S (S S (S (S (S (S S)) (S S))))', _A[:1], G1),
         ('S (S S (S (S (S S _0) (S S))))', _A[:1], G1), ('S (S (S S) (S (S (S S) (S S))))', _A[:1], G1),
         ('S (S S) (S (S (S (S S) (S S))))', _A[:1], G1),
         ('S (S S) (S (S (S S)))', _B5, G2), ('S S (S (S S) (S (S (S S))))', _A, G2), ('S (S S) (S (S S) (S (S (S S))))', _A[:1], G2),
         ('S (S (S (S (S (S S)) (S S))))', _A, G3), ('S (S (S (S (S S _0) (S S))))', _A, G3),
         ('S (S (S (S (S (S (S S))) (S S))))', _A[:1], G3), ('S (S (S (S (S (S S _0)) (S S))))', _A[:1], G3),
         ('S (S (S (S S)) (S (S (S S))))', _A[:1], G4)]


def check_digit():
    ok, ks, n = True, {}, 0
    for ys, xs, want in DIGIT:
        for x in xs:
            X, Y = parse(x), parse(ys)
            sig, C, q = crossed(X, Y)
            real = [C['-', *CLS[c]] for c in range(4)]
            cont = [C['EO'[c % 2], *CLS[c]] for c in range(4)]
            good = sig == want and laws(real) == ('n/2', 'n/2') and laws(cont)[0] == ('k' if want == G4 else 'n/2') and len(q) == 12
            i = 1 if want == G4 else 0                      # the probe printed: e, or b where e is censored in one class
            good &= {c for c in C.values() if isinstance(c, str)} == {G3: {'base x0'}, G4: {'base C'}}.get(want, set())
            u, v = real[0]['D'][i], real[2]['D'][i]
            good &= u[1] == v[1] == 'R' and u[2] != v[2] and u[3] != v[3]
            good &= all(isinstance(a, int) for c in real for x_ in c['D'] for a in x_[3])      # no arrival in the start zone
            k0 = {(kd, h): kmin(kd, X, Y, h, C, q) for kd, h in (('-', 0), ('-', 1), ('E', 1), ('O', 0), ('Ee', 1), ('Oe', 0))}
            for kk, z in k0.items():
                ks[kk] = max(ks.get(kk, 0), z)
            n += 1
            ok &= good
            print('   X = %-14s Y = %-36s %s: gap %3d (n = 0, 1 mod 4), %3d (n = 2, 3)  k >= %s%s' % (
                x, ys, u[0], u[2][0], v[2][0], sorted(set(k0.values())), '' if good else '  BAD %s %s %s' % (sig, laws(real), laws(cont))))
    n0 = 1 + max(2 * (v - 1) + (1 if kk[1] == 0 else 2) for kk, v in ks.items())       # 1 + the largest n not covered
    ok &= n == 29 and n0 == PAPER['digit_n0']
    print('5. DIGIT: %d pairs; certified data from k >= %s, that is for every n >= %d: %s' % (n, ks, n0, ok))
    return ok


def check_more():
    """plain head reduction for the pairs of Theorems 3 and 4, holes := e, n = 6..9, started and after (de)^n"""
    pairs = [(x, y) for x in CELLS for y in CELLS] + [(x, y) for y, xs, _ in DIGIT for x in xs]
    same = diff = 0
    for xs, ys in pairs:
        X, Y = fill(parse(xs), e), fill(parse(ys), e)
        for n in range(6, 10):
            k, h = (n - 1) // 2, 1 - n % 2
            for kd, pre in (('-', []), ('EO'[n % 2], [d, e] * n)):
                c = best(kd, parse(xs), parse(ys.replace('_0', '_1')), h, k % 2, Q12, jmax=6)
                w = pre + word(X, Y, h, k)
                for (nm, s, g, p), (_, cells) in zip(image(c['D'], len(w), len(pre)), Q12):
                    if s == 'R':
                        good = plain_datum(w, cells) == (g, p)
                        same += good
                        diff += not good
    print('6. DIRECT: plain head reduction, %d pairs, holes := e, n = 6..9, started afresh and after (de)^n, the finished reads: %d agree, %d differ' % (len(pairs), same, diff))
    return diff == 0


def fillers():
    cnt, rows = {}, []
    for kind, X, Y in leaves(12):
        cnt[kind] = cnt.get(kind, 0) + 1
        if kind == 'READ':
            rows.append((X, Y))
    print('leaves %s, %d in all' % (cnt, sum(cnt.values())), flush=True)
    tab, lst, jmax, part, missed = {}, [], 0, {}, 0
    stop = {}                                               # probes that stop at a hole / a variable, over all READ leaves
    for X, Y in rows:
        C = started(X, Y)
        if C is None:
            key = 'uncertified'
            D = {(h, k): direct('-', X, Y, h, k, Q12)[0] for h in (0, 1) for k in range(5, 10)}
            g = {u: tuple(q[:3] for q in v) for u, v in D.items()}
            p = (len(set(g.values())), all(g[0, k] != g[1, k] for k in range(5, 10)))
            part[p] = part.get(p, 0) + 1
        else:
            jmax = max([jmax] + [c['j'] for c in C])
            a = laws(C)
            key = 'gaps and statuses show %s, paths show %s' % a
            few = [tuple(c['D'][i][1:] for i in range(3)) for c in C]             # e, b, ee only
            missed += a[0] == 'n' and len(set(few)) == 1
            q = len(keep(C))
            if q < 12:
                i, = set(range(12)) - set(keep(C))
                t = (q, Q12[i][0], min({c['D'][i][1] for c in C} - {'R', 'C'}))
                stop[t] = stop.get(t, 0) + 1
        tab[key] = tab.get(key, 0) + 1
        if 'show const, paths show const' not in key:
            lst.append((key, X, Y))
    print('the READ leaves, reader started afresh, certificates from k <= %d:' % jmax)
    for k in sorted(tab):
        print('   %5d  %s' % (tab[k], k))
    print('certified leaves with a probe left out, by (probes kept, probe left out, reason: ?_ a hole is seated, deep the middle of the tape is run): %s' % stop)
    print('uncertified leaves, k = 5..9, by (distinct lists of statuses and gaps, parity separated at each k): %s' % part)
    print('parity ends with the same data on e, b and ee for all n: %d' % missed)
    cls = {norm(*STAR): 'T2'}
    for xs, ys in itertools.product(CELLS, repeat=2):
        cls[norm(parse(xs), parse(ys.replace('_0', '_1')))] = 'T3'
    for ys, xs, _ in DIGIT:
        for x in xs:
            cls[norm(parse(x), parse(ys))] = 'T4'
    got = {}
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fillers.txt'), 'w') as f:
        f.write('# Budget 12, READ leaves whose data depend on n or have no certificate (check_feedback.py fillers).\n'
                '# family | X | Y ; letters other than S are free holes (any closed terms)\n')
        for key, X, Y in sorted(lst, key=lambda r: (r[0], size(r[1]) + size(r[2]), pp(r[1]), pp(r[2]))):
            fam = 'uncertified' if key == 'uncertified' else cls.get(norm(X, Y), 'UNLISTED')
            got[fam] = got.get(fam, 0) + 1
            f.write('%s | %s | %s\n' % ((fam,) + norm(X, Y)))
    small = sum(size(parse(x)) + size(parse(y)) <= 12 for x in CELLS for y in CELLS)
    print('leaves by theorem: %s; pairs of Theorem 3 of size at most 12: %d' % (got, small))
    res = (cnt, tab, got, small, jmax, part, stop)
    ok = res == PAPER['fillers'] and missed == PAPER['missed']
    if not ok:
        print(res)
    return ok


def censored():
    """the CENSORED leaves again at cap 20000, words B^9 and Y S B^9"""
    st0, out, cert, one, jm, ex = start('-')[0], {}, 0, 0, 0, None
    for kind, X, Y in leaves(12):
        if kind != 'CENSORED':
            continue
        r = tuple(read(st0, [], word(X, Y, h, 9), cap=20000)[0] for h in (0, 1))
        r = tuple(x if x in ('R', 'C') else '?' for x in r)
        out[r] = out.get(r, 0) + 1
        if r == ('R', 'C'):
            C = [best('-', X, Y, 0, p, (), jmax=6) for p in (0, 1)]
            cert += all(isinstance(c, dict) for c in C)
            jm = max([jm] + [c['j'] for c in C if isinstance(c, dict)])
            one += read(st0, [], word(X, Y, 1, 1), cap=20000)[0] == 'C'
            ex = ex or norm(X, Y)
    print('censored leaves at cap 20000, statuses of (B^9, Y S B^9), ? = a hole is seated: %s' % out)
    print('of the leaves with statuses (R, C), e.g. %s: B^k is certified to be read for every k >= %d in %d, and for k <= 9 it is a prefix of B^9;' % (ex, jm, cert))
    print('   Y S B has a read of more than 20000 steps in %d, so Y S B^k has one for every k >= 1' % one)
    return (out, cert, one, ex) == PAPER['censored'] and jm <= 9


def main():
    mode = sys.argv[1:]
    if mode == ['fillers']:
        ok = fillers()
    elif mode == ['censored']:
        ok = censored()
    else:
        ok = all([check_patterns(), check_theorem()[0], check_direct(), check_example(), check_jump(), check_digit(), check_more()])
    print('all checks: %s' % ('PASS' if ok else 'FAIL'))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
