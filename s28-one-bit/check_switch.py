"""Finite checks behind S28 (three blocks of cells that keep, flip and clear one bit of the parity reader).

Usage:  python3 -I check_switch.py        (about a second)

Plain Python 3, standard library only; it imports nothing from lean-ski or the research scripts.  Its two reducers
are adapted from them: read() from the script of S26 and fb19_cert.py, plain() from fb21_round3.py.  The theorem itself is
proved in Lean; this script recomputes its tables, proves nothing that the paper takes from Lean, and is the only
support for the paths (Proposition 12) and the evaluated parts of Section 3.  It does not test Propositions 10 and 11.

Outcome rule (the printed values of items 2, 5 and 7 were entered after the first run; after review, item 4 also runs from
the start, item 5 compares the printed terms and sums, and item 6 the gap of every cell).  Exit code 0 iff
  1. STEPS: the 15 blocks read from the five patterns, with y, z, u as symbols, have the gaps of Lemma 4 and end in the
     stated patterns; no symbol reaches the head and only the two entries of the pattern are used;
  2. FIRST: the three blocks read from the start (no tail) end in the stated patterns, gaps as printed;
  3. PROBES: e and ee from the five patterns have the gaps of Lemma 6 and the paths of Proposition 12;
  4. HOW: the computations of Section 3 hold on symbols: v after the first beta, second beta, X of keep and flip, Q,
     Q in keep, the passes and end of flip, the end of clear, from the five patterns and from the start;
  5. EXAMPLE: the two terms, their sizes, the gaps and the sums of Example 8 are those printed;
  6. DIRECT: plain head reduction of the concrete terms, a second implementation, gives the gap of every cell of the
     program and of e e, and the path of the first e, that the tables predict, for all programs of length 1..6 and 300 random ones of length 7..60 (fixed seed), no tail;
  7. PROBE DESTROYS: after keep e keep the next e has gap 49, after keep e clear it has gap 18.

Machine.  Atoms: 'S'; an int p = the tape from position p on (a pointer); other strings = symbols.  An application is a
pair.  A stack is a list with the top at the end.  A pointer at the head unfolds to its cell applied to the next pointer
(no step: the two are the same term); the pointer at the end of the tape is the marker.
"""
import itertools
import random
import sys

S = 'S'


def ap(*ts):
    t = ts[0]
    for x in ts[1:]:
        t = (t, x)
    return t


SS = ap(S, S)
A = ap(S, SS, S)
B = ap(S, A)
E = ap(S, ap(S, ap(S, SS), B))
Q = ap(S, ap(S, ap(S, SS, SS)))
R = ap(S, SS, S, S, S, S)
BLOCK = {'keep': [B, B, ap(S, SS, S), S, Q, S], 'flip': [B, B, ap(S, SS), S, Q, S], 'clear': [B, B, E, S, E, S]}
OPS = ('keep', 'flip', 'clear')
ACT = {'keep': lambda q: q, 'flip': lambda q: 1 - q, 'clear': lambda q: 0}

# as printed in the paper
STATES = [('keep', 0), ('keep', 1), ('flip', 0), ('flip', 1), ('clear', 0)]
TABLE1 = {
    ('keep', 0): {'keep': [18, 12, 4, 1, 14, 1], 'flip': [18, 12, 3, 1, 48, 1], 'clear': [18, 12, 12, 1, 18, 1]},
    ('flip', 0): {'keep': [24, 12, 4, 1, 14, 1], 'flip': [24, 12, 3, 1, 48, 1], 'clear': [24, 12, 12, 1, 18, 1]},
    ('clear', 0): {'keep': [33, 11, 4, 1, 13, 1], 'flip': [33, 11, 3, 1, 47, 1], 'clear': [33, 11, 11, 1, 18, 1]},
    ('keep', 1): {'keep': [38, 8, 4, 1, 10, 1], 'flip': [38, 8, 3, 1, 36, 1], 'clear': [38, 8, 8, 1, 29, 1]},
    ('flip', 1): {'keep': [21, 8, 4, 1, 10, 1], 'flip': [21, 8, 3, 1, 36, 1], 'clear': [21, 8, 8, 1, 29, 1]}}
TABLE2 = {('keep', 0): (18, 12, [-1, 0, -1, 0, 1]), ('keep', 1): (29, 12, [-3, -2, -1, 0, 1]),
          ('flip', 0): (55, 11, [-1, 0, -1, 0, 1]), ('flip', 1): (12, 12, [1]), ('clear', 0): (49, 11, [-1, 0, 1])}


def read(st, tape, cells, cap=2000, tops=None):
    """read cells one by one: (status, gaps, stack, tape, arrivals, least stack length seen at a step)"""
    st, tape, gaps, arr, low = list(st), list(tape), [], [], len(st)
    for c in cells:
        tape.append(c)
        h, k, n = (c, len(tape)), len(tape), 0
        while True:
            while isinstance(h, tuple):
                st.append(h[1])
                h = h[0]
            if isinstance(h, int):
                arr.append(h)
                if tops is not None:
                    tops.append((h, st[-1]))
                if h == k:
                    break
                h = (tape[h], h + 1)
            elif h != S:
                return h, gaps, st, tape, arr, low
            elif len(st) < 3 or n == cap:
                return 'stop', gaps, st, tape, arr, low
            else:
                x, y, z = st.pop(), st.pop(), st.pop()
                low = min(low, len(st))
                st += [(y, z), z]
                h = x
                n += 1
        gaps.append(n)
    return 'R', gaps, st, tape, arr, low


def patterns(o, k):
    """the pattern of Definition 3 for last block o and each bit, as functions of the variables; frontier k"""
    p1, p3, p4 = k - 1, k - 3, k - 4

    def two(f, g):
        return [f, (g, f)]

    def w(a):
        return ap(p3, ap(S, p3), ap(S, a))

    def K0(y, z):
        g = ap(S, y, w(y))
        h = ap(p1, g)
        return two(ap(h, ap(S, h), ap(z, h)), g)

    def K1(u):
        a = ap(S, S, u)
        g = ap(S, a, w(a))
        return two(ap(w(a), ap(p1, g)), g)

    def C0(u):
        a = ap(S, S, u)
        g = ap(S, ap(S, a), ap(p4, ap(S, a)))
        return two(ap(p1, ap(p1, g)), g)

    def C1(y):
        g = ap(S, ap(p4, ap(S, y)))
        return two(ap(S, S, ap(p1, g)), g)

    def E0(y):
        g = ap(S, ap(p3, ap(S, y)))
        return two(ap(B, ap(p1, g)), g)
    return {'keep': {0: (K0, 'yz'), 1: (K1, 'u')}, 'flip': {0: (C0, 'u'), 1: (C1, 'y')}, 'clear': {0: (E0, 'y')}}[o]


def unify(p, t, sub, k):
    """t is an instance of p, symbols of p bound in sub; a pointer equals its unfolding only if written the same"""
    if isinstance(p, tuple):
        return isinstance(t, tuple) and unify(p[0], t[0], sub, k) and unify(p[1], t[1], sub, k)
    if p in ('y*', 'z*', 'u*'):
        return sub.setdefault(p, t) == t
    return p == t


def instance(st, o, q, k):
    f, vs = patterns(o, k)[q]
    sub = {}
    return all(unify(p, t, sub, k) for p, t in zip(f(*[v + '*' for v in vs]), st[:-3:-1]))


def start():
    s = [0]
    h, n = R, 0
    while True:
        while isinstance(h, tuple):
            s.append(h[1])
            h = h[0]
        if h == 0:
            return s, n
        x, y, z = s.pop(), s.pop(), s.pop()
        s += [(y, z), z]
        h = x
        n += 1


def steps():
    ok = True
    for o, q in STATES:
        f, vs = patterns(o, 7)[q]
        tape = ['Z'] + BLOCK[o]                     # 'Z': an unknown cell before the last block
        st = f(*vs)[::-1]
        for o2 in OPS:
            s, g, st2, t2, arr, low = read(st, tape, BLOCK[o2])
            good = s == 'R' and g == TABLE1[o, q][o2] and min(arr) >= 1 and instance(st2, o2, ACT[o2](q), len(t2))
            ok &= good
            print('   %-5s %d --%-5s--> %-5s %d  gaps %s = %d: %s' % (o, q, o2, o2, ACT[o2](q), g, sum(g), good))
    print('1. STEPS: %s; largest block time %d' % (ok, max(sum(g) for t in TABLE1.values() for g in t.values())))
    return ok


FIRST = {'keep': [16, 11, 4, 1, 13, 1], 'flip': [16, 11, 3, 1, 47, 1], 'clear': [16, 11, 11, 1, 18, 1]}


def first():
    ok, (st, n) = True, start()
    ok &= n == 18
    for o in OPS:
        s, g, st2, t2, arr, low = read(st, [], BLOCK[o])
        good = s == 'R' and g == FIRST[o] and instance(st2, o, ACT[o](0), len(t2))
        ok &= good
        print('   start --%-5s--> %s %d  gaps %s: %s' % (o, o, ACT[o](0), g, good))
    print('2. FIRST: first read event after %d steps: %s' % (n, ok))
    return ok


def probes():
    ok = True
    for o, q in STATES:
        f, vs = patterns(o, 7)[q]
        s, g, _, _, arr, _ = read(f(*vs)[::-1], ['Z'] + BLOCK[o], [E, E])
        s1, g1, _, _, a1, _ = read(f(*vs)[::-1], ['Z'] + BLOCK[o], [E])
        path = [j - 7 for j in a1]
        good = s == s1 == 'R' and g == list(TABLE2[o, q][:2]) and path == TABLE2[o, q][2]
        ok &= good
        print('   %-5s %d: e, e gaps %s; path of e %s: %s' % (o, q, g, path, good))
    print('3. PROBES: %s' % ok)
    return ok


def hand():
    """cells read on a free stack; tape 'Z' then the cells named"""
    ok = True
    # the second beta, from [v, r1, ..], v = S (S g c): g = S, A, or a pointer to beta
    for nm, g, gap in (('S', S, 8), ('A', A, 11), ('pointer to beta', 1, 12)):
        v = ap(S, ap(S, g, 'c'))
        s, gs, st, t, arr, _ = read(['r2', 'r1', v], ['Z', B], [B])
        k = len(t)
        M = ap(v, ap(S, v), ap(k, v))
        good = s == 'R' and gs == [gap] and st[-1] == v and st[-2] == M
        ok &= good
        print('   second beta, g = %s: gap %s, stack v, v (S v) (k v), ..: %s' % (nm, gs, good))
    s, gs, st, t, _, _ = read(['r', 'x1', 'x0'], ['Z'], [BLOCK['keep'][2]])
    u = ap(1 + 1, ap(S, 2), 'x0')
    good = s == 'R' and gs == [4] and st[::-1][:3] == [u, ('x0', u), 'x1']
    s, gs, st, t, _, _ = read(['r', 'x1', 'x0'], ['Z'], [BLOCK['flip'][2]])
    good &= s == 'R' and gs == [3] and st[::-1][:3] == ['x0', 'x1', ap('x0', (2, 'x0'), 'x1')]
    print('   X of keep (4 steps) and of flip (3 steps): %s' % good)
    ok &= good
    # Q on a free stack: after 7 steps x0 is at the head
    st, h, n = ['r', 'x1', 'x0', 'k'], Q, 0
    while True:
        while isinstance(h, tuple):
            st.append(h[1])
            h = h[0]
        if h != S:
            break
        x, y, z = st.pop(), st.pop(), st.pop()
        st += [(y, z), z]
        h = x
        n += 1
    k = ('k', 'x0')
    m = ('x0', k)
    w = ap(k, ap(S, S, k), m)
    good = (h, n) == ('x0', 7) and st[::-1][:3] == [k, w, ap(k, m, w)]
    print('   Q k x0: after %d steps x0 (k x0) w (k x0 (x0 (k x0)) w), w = k x0 (S S (k x0)) (x0 (k x0)): %s' % (n, good))
    ok &= good
    # Q in keep: x0 = v u, v = S (S g c)
    for nm, g, gap in (('S', S, 10), ('A', A, 13), ('pointer to beta', 1, 14)):
        v = ap(S, ap(S, g, 'c'))
        x0 = ap(v, 'w')
        s, gs, st, t, _, _ = read(['r', 'x1', x0], ['Z', B], [Q])
        k = (len(t), x0)
        z = {'S': None, 'A': 'c', 'pointer to beta': 2}[nm]
        f = ap('w', k) if g == S else ap(k, ap(S, k), ap(z, k))
        good = s == 'R' and gs == [gap] and st[-1] == x0 and st[-2] == f
        ok &= good
        print('   Q in keep, g = %s: gap %s, then v w and %s: %s' % (nm, gs, 'w k' if g == S else 'k (S k) (z k)', good))
    s, gs, st, t, _, _ = read(start()[0], [], [B])
    good = st[-1] == (S, 0) and t[0] == B
    print('   start: v after the first beta is S (the whole tape): %s' % good)
    ok &= good
    for o2 in ('flip', 'clear'):                    # the same from the start: v = S (tape), bit 0
        s, gs, st, t, arr, _ = read(start()[0], [], BLOCK[o2][:4])
        tops = []
        s, gs, st, t, arr, _ = read(st, t, BLOCK[o2][4:5], tops=tops)
        v, k, P = (S, 0), len(t), len(t) - 3
        g = ap(S, (P, v)) if o2 == 'flip' else ap(S, (P + 1, v))
        good = s == 'R' and st[-1] == g and st[-2] == (ap(S, S, (k, g)) if o2 == 'flip' else ap(B, (k, g)))
        if o2 == 'flip':
            good &= arr.count(P) == 3 and arr[-10:-1] == [P, P + 1, P + 2] * 3 and all(x == v for j, x in tops if j == P)
        ok &= good
        print('   start: %s%s ends as printed: %s' % (o2, ' makes 3 passes and' if o2 == 'flip' else '', good))
    for (o, q) in STATES:                           # from each pattern: first beta, then flip and clear to the fifth cell
        f, vs = patterns(o, 7)[q]
        s, gs, st, t, _, _ = read(f(*vs)[::-1], ['Z'] + BLOCK[o], [B])
        ff, p1 = f(*vs)[0], 6
        want = {('keep', 0): lambda: (S, ff[0][0]), ('keep', 1): lambda: ap(S, ap(S, S, (p1, ap(S, ap(S, S, 'u')))))}.get((o, q), lambda: (S, ff))()
        v = st[-1]
        g = v[1][0][1] if isinstance(v[1][0], tuple) else t[v[1][0]]
        good = v == want and (v[1][0] == p1 or g == (S if q else A))      # S gamma c, or P1 c = S (pointer to beta) c
        good &= p1 == 6 and t[6] == S and t[7] == B
        for o2 in ('flip', 'clear'):
            s, gs, st, t, arr, _ = read(f(*vs)[::-1], ['Z'] + BLOCK[o], BLOCK[o2][:4])
            tops = []
            s, gs, st, t, arr, _ = read(st, t, BLOCK[o2][4:5], tops=tops)
            k, P, P2 = len(t), len(t) - 3, len(t) - 2
            if o2 == 'flip':
                g = ap(S, v, (P, v)) if q else ap(S, (P, v))
                end = (k, (k, g)) if q else ap(S, S, (k, g))
                good &= all(x == v for j, x in tops if j == P)        # v is first at the start of every pass
                good &= arr.count(P) == (2 if q else 3) and arr[-1 - 3 * (2 if q else 3):-1] == [P, P + 1, P + 2] * (2 if q else 3)
            else:
                g = ap(S, (P2, v))
                end = ap(B, (k, g))
            good &= st[-1] == g and st[-2] == end
        ok &= good
        print('   %-5s %d: v after the first beta; flip ends after %d passes; clear: %s' % (o, q, 2 if q else 3, good))
    print('4. HOW: %s' % ok)
    return ok


# ---------------------------------------------------------------- second implementation: plain terms
def plain(word, cap=3000):
    """head reduction of R (c1 (.. (cm END))); arrivals = the head is (by identity) a suffix of the tape.
    returns a list of (first arrival step, arrivals since the previous first arrival) and the term"""
    t = ['END']
    suf, keep = {id(t): len(word)}, [t]
    for i in range(len(word) - 1, -1, -1):
        t = (word[i], t)
        suf[id(t)] = i
        keep.append(t)
    term = (R, t)
    h, st, n, far, arr, out = R, [t], 0, -1, [], []
    while True:
        while True:
            j = suf.get(id(h))
            if j is not None:
                arr.append(j)
                if j > far:
                    out.append((n, arr))
                    far, arr = j, []
            if not isinstance(h, tuple):
                break
            st.append(h[1])
            h = h[0]
        if h != S or len(st) < 3 or n > cap * (len(word) + 1):
            return far == len(word), out, term
        x, y, z = st.pop(), st.pop(), st.pop()
        st += [(y, z), z]
        h = x
        n += 1


def pp(t, inner=False):
    if t == ['END']:
        return 'K'
    if not isinstance(t, tuple):
        return str(t)
    r = pp(t[0]) + ' ' + pp(t[1], True)
    return '(' + r + ')' if inner else r


def leaves(t):
    return leaves(t[0]) + leaves(t[1]) if isinstance(t, tuple) else int(t == S)


def tape_of(p):
    return [c for o in p for c in BLOCK[o]]


def bit(p):
    q = 0
    for o in p:
        q = ACT[o](q)
    return q


# size, gaps per block, gap of e, the sum as printed, the term as printed
EXAMPLE = {
    ('keep',): (40, [[16, 11, 4, 1, 13, 1]], 18, [18, 46, 18, 82],
            'S (S S) S S S S (S (S (S S) S) (S (S (S S) S) (S (S S) S (S (S (S (S (S S) (S S))) (S (S (S (S '
            '(S S)) (S (S (S S) S))) K)))))))'),
    ('flip', 'keep'): (62, [[16, 11, 3, 1, 47, 1], [21, 8, 4, 1, 10, 1]], 29, [18, 79, 45, 29, 171],
            'S (S S) S S S S (S (S (S S) S) (S (S (S S) S) (S (S S) (S (S (S (S (S S) (S S))) (S (S (S (S S) '
            'S) (S (S (S S) S) (S (S S) S (S (S (S (S (S S) (S S))) (S (S (S (S (S S)) (S (S (S S) S))) '
            'K)))))))))))))')}


def example():
    ok = True
    for p, (size, blocks, ge, total, text) in EXAMPLE.items():
        good, out, term = plain(tape_of(p) + [E])
        at = [a for a, _ in out]
        gaps = [b - a for a, b in zip(at, at[1:])]
        ok &= good and at[0] == 18 and gaps == sum(blocks, []) + [ge] and leaves(term) == size and pp(term) == text
        ok &= total == [18] + [sum(g) for g in blocks] + [ge, at[-1]] and sum(total[:-1]) == total[-1]
        print('   %s, e: %d S, bit %d\n      %s' % (' '.join(p), leaves(term), bit(p), pp(term)))
        for i, (a, v) in enumerate(out):
            print('      first arrival at %2d: step %3d%s' % (i, a, '' if i == 0 else ', gap %d, arrivals %s' % (a - out[i - 1][0], v)))
    print('5. EXAMPLE: %s' % ok)
    return ok


def direct():
    rnd, bad, n, longest = random.Random(28), 0, 0, 0
    ps = [p for m in range(1, 7) for p in itertools.product(OPS, repeat=m)]
    ps += [tuple(rnd.choices(OPS, (4, 4, 1), k=rnd.randint(7, 60))) for _ in range(300)]
    for p in ps:
        w = tape_of(p)
        good, out, _ = plain(w + [E, E])
        g, g2, path = TABLE2[p[-1], bit(p)]
        want = list(FIRST[p[0]])
        for i in range(1, len(p)):
            want += TABLE1[p[i - 1], bit(p[:i])][p[i]]
        at = [a for a, _ in out]
        bad += not (good and at[0] == 18 and [b - a for a, b in zip(at, at[1:])] == want + [g, g2] and [j - len(w) for j in out[-2][1]] == path)
        n += 1
    print('6. DIRECT: %d programs, %d mismatches' % (n, bad))
    return not bad


def destroys():
    ok = True
    for o, g in (('keep', 49), ('clear', 18)):
        good, out, _ = plain(BLOCK['keep'] + [E] + BLOCK[o] + [E])
        ok &= good and out[-1][0] - out[-2][0] == g
        print('   keep e %s, then e: gap %d' % (o, out[-1][0] - out[-2][0]))
    print('7. PROBE DESTROYS: %s' % ok)
    return ok


if __name__ == '__main__':
    good = [steps(), first(), probes(), hand(), example(), direct(), destroys()]
    print('all checks: %s' % ('PASS' if all(good) else 'FAIL'))
    sys.exit(0 if all(good) else 1)
