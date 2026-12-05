"""Check, on concrete terms, the finite facts that S25 states about bare runs.

Usage:  python3 -I check_bare.py [EMAX] [NMAX] [CAP]

Plain Python 3, standard library only; it shares no code with lean-ski or the research notes.
Defaults: EMAX 6 (leaves of the cell e), NMAX 24 (chain length), CAP 4000 (head steps per run).

The bare run of a word w = c_1 ... c_m with reader R (or none) is head reduction of
R c_1 ... c_m x_{m+1} x_{m+2} ... (fresh variables supplied when the head S has fewer than three
arguments); node(w) is its first state with a variable at the head.  Every leaf S carries a colour:
0 for the reader, i for the cell at position i.  The script computes, for the last letter of w,
the segment from node(w-) to node(w): status, gap, offset rho, and the origins (m - colour, or 'R'
for the reader) of the contracted leaves, each with a first-fire bit.  It checks:

  1. Example 18 (R = none, d = S, e = S S): for 3 <= n <= 60 the cell e e after S^n is read with gap
     4 and rho 1; its origins are 0,0,0,0 for odd n and 0,0,1,1 for even n; so its time datum is
     constant and its seat datum alternates.
  2. Lemma 10 (the chain node): for every reader R of at most RMAX leaves or none, every prefix x of
     at most two letters with t_x in the language L, and every cell e of 2..EMAX leaves, node(x S^N)
     is x_{m+1} applied to x_{m+2} and (Lambda x_{m+1} x_{m+2}), Lambda closed, for 2 <= N <= NMAX.
  3. Lemma 11 (the chain column): the segment of the N-th chain letter is (R, rho 1, [(0, first)]).
  4. Lemma 13 (the e column): the symbolic run Sigma from e W2 (O e W2) W3 ... either reads W_i
     without seating O, and then every concrete segment of x S^N e (2 <= N <= NMAX) equals Sigma's;
     or seats O after g0 steps, and then every concrete read of e has gap >= g0 + N - 3; or neither
     within CAP (counted, not checked).
Exits non-zero on any mismatch.  Runs that hit CAP count as censored and are reported.
"""
import sys
from itertools import product

EMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 24
CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
RMAX = 4

# Terms: ('S', colour) | ('V', i) | ('O',) | ('@', f, x).  Templates use colour None.
S0 = ('S', None)


def ap(f, x):
    return ('@', f, x)


def trees(n):
    """All closed pure-S terms with n leaves (templates)."""
    if n == 1:
        return [S0]
    out = []
    for k in range(1, n):
        for f in trees(k):
            for x in trees(n - k):
                out.append(ap(f, x))
    return out


def col(t, c):
    if t[0] == 'S':
        return ('S', c)
    if t[0] == '@':
        return ('@', col(t[1], c), col(t[2], c))
    return t


def show(t):
    if t[0] == 'S':
        return 'S'
    if t[0] == 'V':
        return 'x%d' % t[1]
    if t[0] == 'O':
        return 'O'
    f, x = show(t[1]), show(t[2])
    return f + ' ' + (x if t[2][0] != '@' else '(' + x + ')')


def spine(t):
    args = []
    while t[0] == '@':
        args.append(t[2])
        t = t[1]
    args.reverse()
    return t, args


def has_var_above(t, m):
    if t[0] == 'V':
        return t[1] > m
    if t[0] == '@':
        return has_var_above(t[1], m) or has_var_above(t[2], m)
    return False


def in_L(t):
    """t in L = {S, S S} u {S S A S^j}."""
    h, a = spine(t)
    if not a:
        return True
    if a[0][0] != 'S':
        return False
    if len(a) == 1:
        return True
    return all(b[0] == 'S' for b in a[2:])


class Run:
    """The bare run on the word w (templates) with reader R (template or None)."""

    def __init__(self, R, w, cap):
        self.m = len(w)
        self.cells = {i + 1: c for i, c in enumerate(w)}
        if R is None:
            h, st, L = ('V', 1), [], 1
        else:
            h, st, L = col(R, 0), [], 0
        self.events = []            # (steps, j) at each variable head x_j with j > known k
        self.trace = []             # (colour, first-fire bit) per step
        fired = set()
        k, n = 0, 0
        while True:
            hh, args = spine(h)     # unfold the head
            st.extend(reversed(args))
            h = hh
            if h[0] == 'V':
                j = h[1]
                if j > k:
                    self.events.append((n, j))
                    if j > self.m:
                        self.status, self.h, self.st, self.L = 'node', h, st, L
                        return
                    k = j
                h = col(self.cells[j], j)
                continue
            if h[0] == 'O':
                raise RuntimeError('label in a concrete run')
            if n >= cap:
                self.status = 'cap'
                return
            while len(st) < 3:      # pull the next fresh variable to the bottom
                L += 1
                st.insert(0, ('V', L))
            c = h[1]
            self.trace.append((c, c not in fired))
            fired.add(c)
            a, b, z = st.pop(), st.pop(), st.pop()
            st.append(ap(b, z))
            st.append(z)
            h = a
            n += 1

    def segment(self):
        """Segment of the last letter: ('par',), ('skip', r), ('E',) (cap) or ('R', rho, trace)."""
        m = self.m
        first = [e for e in self.events if e[1] >= m]
        if not first:
            return ('par',) if self.status == 'cap' else ('?',)
        n0, j0 = first[0]
        if j0 > m:
            return ('skip', j0 - m)
        if self.status != 'node':
            return ('E',)
        n1, j1 = self.events[-1]
        tr = tuple(('R' if c == 0 else m - c, f) for c, f in self.trace[n0:n1])
        return ('R', j1 - m, tr)


def time_datum(seg):
    if seg[0] != 'R':
        return seg
    tr = seg[2]
    return ('R', len(tr), seg[1], tuple((o, s + 1) for s, (o, f) in enumerate(tr) if f))


def seat_datum(seg):
    if seg[0] != 'R':
        return seg
    rle = []
    for o, f in seg[2]:
        if rle and rle[-1][0] == o:
            rle[-1][1] += 1
        else:
            rle.append([o, 1])
    return time_datum(seg) + (tuple(tuple(x) for x in rle),)


def sigma(e, cap):
    """Symbolic run from e W2 (O e W2) W3 ...; W_i is ('V', i)."""
    ec = col(e, 'c')
    h, st, L = ec, [ap(ap(('O',), ec), ('V', 2)), ('V', 2)], 2
    n = 0
    while True:
        hh, args = spine(h)
        st.extend(reversed(args))
        h = hh
        if h[0] == 'V':
            return ('read', n, h[1] - 1)
        if h[0] == 'O':
            return ('seat', n)
        if n >= cap:
            return ('cap', n)
        while len(st) < 3:
            L += 1
            st.insert(0, ('V', L))
        a, b, z = st.pop(), st.pop(), st.pop()
        st.append(ap(b, z))
        st.append(z)
        h = a
        n += 1


def main():
    bad = 0
    SS = ap(S0, S0)
    # 1. Example 18.
    for n in range(3, 61):
        seg = Run(None, [S0] * n + [SS, SS], 10 * CAP).segment()
        orig = (0, 0, 0, 0) if n % 2 else (0, 0, 1, 1)
        ok = seg[0] == 'R' and seg[1] == 1 and tuple(o for o, f in seg[2]) == orig \
            and time_datum(seg) == ('R', 4, 1, ((0, 1),))
        if not ok:
            bad += 1
            print('MISMATCH example n=%d %s' % (n, seg))
    print('1. example: n = 3..60 checked; seat data', seat_datum(Run(None, [S0] * 5 + [SS, SS], CAP).segment())[4],
          'and', seat_datum(Run(None, [S0] * 6 + [SS, SS], CAP).segment())[4])
    # 2-4. Lemmas 10, 11, 13.
    readers = [None] + [t for r in range(1, RMAX + 1) for t in trees(r)]
    cellsE = [t for r in range(2, EMAX + 1) for t in trees(r)]
    cases = {'read': 0, 'seat': 0, 'cap': 0}
    nodes = chain = segs = reads_after_seat = censored = 0
    minslack = None
    for e in cellsE:
        sg = sigma(e, CAP)
        cases[sg[0]] += 1
        letters = {'d': S0, 'e': e}
        for R in readers:
            for lx in range(0, 3):
                for xs in product('de', repeat=lx):
                    x = [letters[c] for c in xs]
                    if R is None and not x:
                        continue
                    tx = x[0] if R is None else R
                    for c in x[1 if R is None else 0:]:
                        tx = ap(tx, c)
                    if not in_L(tx):
                        continue
                    for N in range(2, NMAX + 1):
                        w = x + [S0] * N
                        m = len(w)
                        r = Run(R, w, CAP)
                        nodes += 1
                        if r.status != 'node':
                            bad += 1
                            print('MISMATCH node missing', show(e), R and show(R), xs, N)
                            continue
                        top = r.st[::-1]
                        lam_ok = (len(top) == 2 and top[0] == ('V', m + 2) and r.h == ('V', m + 1)
                                  and r.L == m + 2)
                        if lam_ok:
                            hh, aa = spine(top[1])
                            lam_ok = (len(aa) >= 2 and aa[-2] == ('V', m + 1) and aa[-1] == ('V', m + 2)
                                      and not has_var_above(spine_prefix(top[1], 2), m))
                        if not lam_ok:
                            bad += 1
                            print('MISMATCH chain node', show(e), R and show(R), xs, N)
                        if N >= 3:
                            chain += 1
                            seg = r.segment()
                            if seg != ('R', 1, ((0, True),)):
                                bad += 1
                                print('MISMATCH chain column', show(e), R and show(R), xs, N, seg)
                        segs += 1
                        seg = Run(R, w + [e], CAP).segment()
                        if seg[0] == 'E':
                            censored += 1
                        if sg[0] == 'read':
                            want = ('R', sg[2], tuple((0, s == 0) for s in range(sg[1])))
                            if seg != want:
                                bad += 1
                                print('MISMATCH e column (no seat)', show(e), R and show(R), xs, N, seg, sg)
                        elif sg[0] == 'seat' and seg[0] == 'R':
                            reads_after_seat += 1
                            slack = len(seg[2]) - (sg[1] + N - 3)
                            minslack = slack if minslack is None else min(minslack, slack)
                            if slack < 0:
                                bad += 1
                                print('MISMATCH e column (seat)', show(e), R and show(R), xs, N,
                                      len(seg[2]), sg)
    print('2. chain nodes checked: %d' % nodes)
    print('3. chain segments checked: %d' % chain)
    print('4. Sigma over %d cells e: read %d, seat %d, undecided within cap %d'
          % (len(cellsE), cases['read'], cases['seat'], cases['cap']))
    print('   e segments: %d (censored at cap: %d); reads after a seat checked against g0 + N - 3: %d'
          % (segs, censored, reads_after_seat))
    print('   least value of gap - (g0 + N - 3) over those reads: %s' % minslack)
    print('mismatches: %d' % bad)
    sys.exit(1 if bad else 0)


def spine_prefix(t, k):
    """Drop the last k arguments of t."""
    for _ in range(k):
        t = t[1]
    return t


if __name__ == '__main__':
    main()
