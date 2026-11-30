"""check_fireskip.py: computational checks for S20 (the F-skip continuation is silent and eternal).

Run (from this directory):  python3 -I check_fireskip.py [REVS]

Plain Python 3, standard library only.  Every check is an assertion; the script prints a summary and
"ALL CHECKS PASSED" at the end.  REVS (default 16382 = 2^14 - 2) is the number of revolutions of the
direct run checked in part 4.

Terms are hash-consed: an integer per distinct term, so equality of terms is equality of integers.
Atom 0 is S; the other atoms are free variables (X, c, u, V, W), on which no step may ever stall.

Numbers refer to the paper (main.tex).
  1. Lemma 5 (opening): [tw7, S, X, c] with X, c free runs 7 steps to [b7, b8, c], with seats
     tw7, ..., tw2, S; and b7 = ((X b2) b4) b6, whose function part's function part is an application,
     while that of F is the leaf S.  The eighth step has seat b7, headed by the free X, so it is not run
     symbolically; instead args(b7) = args(X) ++ [b2, b4, b6] is checked for four concrete X.
  2. Lemma 6 (descent): args(P_j) ++ [u], u free, runs 2j steps to [tw7, S, Gs_j(u)] ++ ws_j(u), with
     seats A_{j-1}, P_{j-1}, ..., A_0, P_0, for j <= 12.
  3. Theorem 7 (one revolution): for every counter state with base P_k or A_k (k <= 6) and at most 3
     G-layers G_j (j <= 5, in any order), with c free and a free sentinel W below c, the run of
     [tw7, S, X, c, W] takes exactly g(X) steps to [tw7, S, next(X)] ++ tl(X, c) ++ [W], no seat is F,
     no later seat is tw7, and before every step at least three entries lie at or above c, so no step
     reads below c (a step reads exactly the top three entries).
  4. The direct run of [tw8, tw8, S, V, W] (V, W free).  A revolution ends at the first frame after its
     start whose seat is tw7.  At revolution i the frame is [tw7, S, X_i, c_i] ++ ..., where X_i, decoded
     from the term, equals the closed form in binary (Theorem 10) and next(X_{i-1}); c_i is the head of
     tl(X_{i-1}, c_{i-1}); the length is g(X_i) = 9 + 2 v2(i+2), or 2m + 6 when i + 2 = 2^m; the number
     of steps before revolution n is 1 + 9n + 2(N - s2(N)) - 3 floor(log2 N), N = n + 1 (Corollary 11);
     no seat is F; no seat contains V or W; before every step at least three entries lie at or above
     c_i, so no step reads below c_i.
  5. The witness: t0 = S F S S S has seat F at step 0, its head reduct is F S (S S) S, and
     args(F S (S S) S) = [tw8, tw8, S, S S, S].
"""
import sys

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- hash-consed terms
ATOMS = ['S', 'X', 'c', 'u', 'V', 'W']
S, Xv, Cv, Uv, Vv, Wv = range(len(ATOMS))
L = [None] * len(ATOMS)
R = [None] * len(ATOMS)
H = {}


def ap(a, b):
    k = (a, b)
    t = H.get(k)
    if t is None:
        t = len(L)
        L.append(a)
        R.append(b)
        H[k] = t
    return t


def apl(*ts):
    t = ts[0]
    for u in ts[1:]:
        t = ap(t, u)
    return t


class Stuck(Exception):
    pass


def args(t):
    out = []
    while L[t] is not None:
        out.append(R[t])
        t = L[t]
    if t != S:
        raise Stuck(ATOMS[t])
    out.reverse()
    return out


_TW = {1: S}


def tw(n):
    """right comb with n leaves: tw1 = S, tw(n+1) = S tw(n)."""
    if n not in _TW:
        _TW[n] = ap(S, tw(n - 1))
    return _TW[n]


TW8, TW7 = tw(8), tw(7)
F = apl(S, TW8, TW8)
D = ap(TW8, S)

_P = {0: D}


def P(k):
    if k not in _P:
        a = A(k - 1)
        _P[k] = apl(S, a, G(k - 1))
    return _P[k]


def A(k):
    return ap(S, P(k))


def G(k):
    return ap(A(k), ap(S, A(k)))


def bseq(X):
    """b_0 .. b_8 for X: b0 = S, b1 = X, b_{k+1} = b_{k-1} b_k."""
    b = [S, X]
    for _ in range(7):
        b.append(ap(b[-2], b[-1]))
    return b


def Gs(j, u):
    for i in range(j - 1, -1, -1):
        u = ap(G(i), u)
    return u


def ws(j, u):
    if j == 0:
        return []
    return ws(j - 1, ap(G(j - 1), u)) + [ap(u, ap(G(j - 1), u))]


# ---------------------------------------------------------------- counter states
# a state is (base, k, bits): base 'P' or 'A', bits = tuple of G-indices, outermost first.
def st_term(s):
    base, k, bits = s
    t = P(k) if base == 'P' else A(k)
    for j in reversed(bits):
        t = ap(G(j), t)
    return t


def st_next(s):
    base, k, bits = s
    if bits:
        j = bits[0]
        return (base, k, tuple(range(j)) + bits[1:])
    if base == 'P':
        return ('A', k, tuple(range(k)))
    return ('P', k + 1, tuple(range(k)))


def st_gap(s):
    base, k, bits = s
    if bits:
        return 9 + 2 * bits[0]
    return 8 + 2 * k if base == 'P' else 9 + 2 * k


def st_tl(s, c):
    """Lean's FireSkip.tl."""
    base, k, bits = s
    X = st_term(s)
    b = bseq(X)
    if bits:
        j = bits[0]
        Y = st_term((base, k, bits[1:]))
        return ws(j, Y) + [ap(ap(S, A(j)), Y), b[2], b[4], b[6], c, ap(b[8], c)]
    if base == 'P':
        return ws(k, b[2]) + [b[4], b[6], c, ap(b[8], c)]
    return ws(k, b[4]) + [ap(b[2], b[4]), b[6], c, ap(b[8], c)]


BASE = {}
GINV = {}


def decode(t):
    """the state whose term is t, read off the term itself; None if t is not a counter term."""
    bits = []
    while t not in BASE:
        if L[t] is None:
            return None
        f = L[t]
        hit = GINV.get(f)
        if hit is None:
            return None
        bits.append(hit)
        t = R[t]
    base, k = BASE[t]
    return (base, k, tuple(bits))


def closed_form(i):
    """Theorem 10: the state of revolution i."""
    if i == 0:
        return ('P', 0, ())
    k = (i + 1).bit_length() - 1          # 2^k - 1 <= i <= 2^(k+1) - 2
    assert 2 ** k - 1 <= i <= 2 ** (k + 1) - 2
    if i <= 3 * 2 ** (k - 1) - 2:
        base, kk, v = 'A', k - 1, 3 * 2 ** (k - 1) - 2 - i
    else:
        base, kk, v = 'P', k, 2 ** (k + 1) - 2 - i
    assert 0 <= v < 2 ** (k - 1)
    return (base, kk, tuple(j for j in range(k) if v >> j & 1))


def v2(n):
    return (n & -n).bit_length() - 1


def steps_law(n):
    """Corollary 11: head steps before revolution n (n >= 1)."""
    N = n + 1
    return 1 + 9 * n + 2 * (N - bin(N).count('1')) - 3 * (N.bit_length() - 1)


def gap_law(i):
    n = i + 2
    if n & (n - 1) == 0:
        return 2 * v2(n) + 6
    return 9 + 2 * v2(n)


# ---------------------------------------------------------------- the frame machine
class Frame:
    """a frame, top (first entry) at the end of a Python list."""

    def __init__(self, entries):
        self.st = list(reversed(entries))

    def top(self, n):
        return list(reversed(self.st[-n:]))

    def step(self):
        st = self.st
        if len(st) < 3:
            raise Stuck('short frame')
        x = st.pop(); y = st.pop(); z = st.pop()
        st.append(ap(y, z)); st.append(z)
        st.extend(reversed(args(x)))
        return x

    def entries(self):
        return list(reversed(self.st))


_CONT = {}


def contains_free(t):
    """does t contain V or W?"""
    r = _CONT.get(t)
    if r is None:
        if L[t] is None:
            r = t in (Vv, Wv)
        else:
            r = contains_free(L[t]) or contains_free(R[t])
        _CONT[t] = r
    return r


# ---------------------------------------------------------------- checks
def check_R():
    fr = Frame([TW7, S, Xv, Cv])
    seats = [fr.step() for _ in range(7)]
    b = bseq(Xv)
    assert seats == [tw(7), tw(6), tw(5), tw(4), tw(3), tw(2), S], 'Lemma R seats'
    assert fr.entries() == [b[7], b[8], Cv], 'Lemma R frame after 7 steps'
    assert b[7] == apl(Xv, b[2], b[4], b[6])
    assert L[L[b[7]]] is not None and L[L[F]] == S, 'b7 differs from F'
    # the eighth step, for a concrete X: args(b7) = args(X) ++ [b2, b4, b6]
    for X in (D, A(0), G(1), P(2)):
        bb = bseq(X)
        assert args(bb[7]) == args(X) + [bb[2], bb[4], bb[6]]
    print('Lemma R: 7 symbolic steps with X, c free; seats tw7..tw2, S; b7 != F; args(b7) for 4 concrete X: ok')


def check_C(J=12):
    for j in range(J + 1):
        fr = Frame(args(P(j)) + [Uv])
        seats = [fr.step() for _ in range(2 * j)]
        exp = []
        for i in range(j - 1, -1, -1):
            exp += [A(i), P(i)]
        assert seats == exp, ('Lemma C seats', j)
        assert fr.entries() == [TW7, S, Gs(j, Uv)] + ws(j, Uv), ('Lemma C', j)
    print('Lemma C: j = 0..%d with u free: ok' % J)


def all_states(K=6, J=5, M=3):
    def bitlists(m):
        if m == 0:
            yield ()
            return
        for rest in bitlists(m - 1):
            yield rest
            if len(rest) == m - 1:
                for j in range(J + 1):
                    yield (j,) + rest
    seen = set()
    for k in range(K + 1):
        for base in ('P', 'A'):
            for bits in bitlists(M):
                s = (base, k, bits)
                if s not in seen:
                    seen.add(s)
                    yield s


def check_T():
    """The frame carries a sentinel tail [W] below c.  A step reads its window, the top three entries;
    it reads nothing below c iff, before the step, at least three entries lie at or above c."""
    n = 0
    margin = None
    for s in all_states():
        X = st_term(s)
        fr = Frame([TW7, S, X, Cv, Wv])
        base_len = len(fr.st) - 4          # index of c in fr.st
        assert fr.st[base_len] == Cv
        g = st_gap(s)
        for t in range(g):
            m = len(fr.st) - base_len      # entries at or above c, before this step
            margin = m if margin is None else min(margin, m)
            assert m >= 3, ('Theorem T reads below c', s, t)
            x = fr.step()
            assert x != F, ('Theorem T seat F', s)
            assert t == 0 or x != TW7, ('Theorem T early tw7', s, t)
        e = fr.entries()
        assert e == [TW7, S, st_term(st_next(s))] + st_tl(s, Cv) + [Wv], ('Theorem T', s)
        n += 1
    print('Theorem T: %d counter states (bases P_k, A_k, k <= 6; <= 3 layers G_j, j <= 5), c free: ok'
          % n)
    print('  no step reads below c; least number of entries at or above c before a step: %d' % margin)


def check_run(REVS, verbose=True):
    for k in range(40):
        BASE[P(k)] = ('P', k)
        BASE[A(k)] = ('A', k)
        GINV[G(k)] = k
    fr = Frame([TW8, TW8, S, Vv, Wv])
    x = fr.step()
    assert x == TW8 and fr.top(4) == [TW7, S, D, Vv]
    steps = 1
    c_prev = None
    s_prev = None
    gaps = []
    states = []
    margin = None
    for i in range(REVS):
        top = fr.top(4)
        assert top[:2] == [TW7, S], ('revolution frame', i)
        s = decode(top[2])
        assert s is not None, ('not a counter term', i)
        assert s == closed_form(i), ('closed form', i, s, closed_form(i))
        if i == 0:
            assert top[3] == Vv
        else:
            assert s == st_next(s_prev)
            assert top[3] == st_tl(s_prev, c_prev)[0], ('c_i', i)
        base_len = len(fr.st) - 4          # index of c_i in fr.st
        g = 0
        while True:
            m = len(fr.st) - base_len      # entries at or above c_i, before this step
            margin = m if margin is None else min(margin, m)
            assert m >= 3, ('step reads below c_i', i, g)
            x = fr.step()
            g += 1
            assert x != F, ('seat F', steps)
            assert not contains_free(x), ('seat contains V or W', steps)
            if fr.st[-1] == TW7:
                break
        assert g == st_gap(s) == gap_law(i), ('gap', i, g, st_gap(s), gap_law(i))
        gaps.append(g)
        states.append(s)
        steps += g
        assert steps == steps_law(i + 1), ('step count', i)
        s_prev, c_prev = s, top[3]
    final = closed_form(REVS)
    assert decode(fr.top(3)[2]) == final
    if verbose:
        print('direct run of [tw8, tw8, S, V, W]: %d revolutions, %d steps, frame length %d: ok'
              % (REVS, steps, len(fr.st)))
        print('  no step reads below c_i; least number of entries at or above c_i before a step: %d'
              % margin)
        print('  first gaps:', ' '.join(map(str, gaps[:30])))
    return states, gaps


def check_witness():
    t0 = apl(S, F, S, S, S)
    assert args(t0)[0] == F
    a = args(t0)
    t1 = apl(a[0], a[2], ap(a[1], a[2]), *a[3:])
    assert t1 == apl(F, S, ap(S, S), S)
    assert args(t1) == [TW8, TW8, S, ap(S, S), S]
    print('witness: S F S S S fires at step 0; head reduct F S (S S) S has frame [tw8, tw8, S, SS, S]: ok')


def main():
    REVS = int(sys.argv[1]) if len(sys.argv) > 1 else 2 ** 14 - 2
    check_R()
    check_C()
    check_T()
    check_run(REVS)
    check_witness()
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
