"""check_opaque.py -- computed checks for S22 (the Opaque Lemma).

Plain Python 3, standard library only.  Run from this directory:

    python3 -I check_opaque.py all            # hnf 10, nodes, skip 12 10000, spine 11 4000, opaque 6 3 3000
    python3 -I check_opaque.py hnf NMAX       # fold self-test; hnf-less terms by size
    python3 -I check_opaque.py nodes          # Lemma T: first stable root of F S V and u_LR = V
    python3 -I check_opaque.py skip NMAX B    # Theorem A hypothesis: the omega-run of M w (w w)
    python3 -I check_opaque.py spine NMAX B   # Theorem D (spine decomposition), all |t| <= NMAX
    python3 -I check_opaque.py opaque K KF B  # Opaque Lemma, multi-hole contexts

Terms are hash-consed: id 0 is the leaf S, and id i > 0 is the application (L[i], R[i]).  The
constant omega (written w) is id -1; it occurs only in contexts.  Frames are stacks whose top is the
first entry, and a step is [x, y, z] ++ r -> args(x) ++ [z, y z] ++ r (S10, S20).

The block of a term is computed bottom-up from the 38 x 38 table of S1 (lean-ski HnfS.blockTable,
transcribed below by a script from the Lean source); block 36 means "no head normal form" (S1).

Verdicts.  A firing ('F') and a halt ('H') are exact.  'U' means the step budget ran out and says
nothing; such cells are counted and skipped, never counted as agreement.
"""
import sys
import time
from collections import Counter

sys.setrecursionlimit(100000)

BOT = 36
BLOCK = [
    [1, 2, 4, 5, 8, 9, 10, 11, 17, 18, 9, 9, 10, 9, 18, 19, 20, 17, 27, 18, 27, 18, 28, 27, 18, 27, 20, 27, 18, 27, 27, 27, 18, 18, 27, 18, 27, 27],
    [3, 6, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
    [7, 13, 14, 21, 29, 29, 21, 30, 30, 30, 29, 30, 21, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    [6, 14, 22, 23, 30, 31, 23, 25, 30, 31, 31, 31, 23, 31, 31, 34, 34, 30, 31, 31, 31, 31, 31, 31, 31, 31, 34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [15, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
    [16, 24, 32, 33, 23, 23, 33, 25, 25, 25, 23, 25, 33, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
    [12, 21, 22, 33, 30, 31, 32, 25, 30, 31, 31, 31, 32, 31, 31, 34, 34, 30, 31, 31, 31, 31, 31, 31, 31, 31, 34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [14, 22, 30, 31, 30, 31, 31, 31, 30, 31, 31, 31, 31, 31, 31, 31, 31, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [14, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    [25, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [26, 32, 32, 32, 23, 23, 32, 25, 25, 25, 23, 25, 32, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
    [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
    [12, 30, 22, 25, 30, 31, 25, 25, 30, 31, 31, 31, 25, 31, 31, 34, 34, 30, 31, 31, 31, 31, 31, 31, 31, 31, 34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [23, 32, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
    [25, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [22, 25, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [21, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    [34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [35, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34],
    [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34],
    [23, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [31, 25, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [34, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [33, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [31, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [30, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [37, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [34, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31],
    [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [25, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [32, 31, 31, 36, 31, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [25, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
    [36, 31, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36],
]
assert len(BLOCK) == 38 and all(len(r) == 38 for r in BLOCK)

W = -1                      # the inert constant omega
L = [0]; R = [0]; SZ = [1]; FO = [0]; IDX = {}


def beta(a, b):
    return BLOCK[a][b]


def mk(a, b):
    k = (a, b)
    i = IDX.get(k)
    if i is None:
        i = len(L); IDX[k] = i
        L.append(a); R.append(b)
        if a == W or b == W:            # omega-containing contexts: no size or block needed
            SZ.append(0); FO.append(-1)
        else:
            SZ.append(SZ[a] + SZ[b]); FO.append(beta(FO[a], FO[b]))
    return i


def ap(*xs):
    t = xs[0]
    for x in xs[1:]:
        t = mk(t, x)
    return t


def tw(n):
    t = 0
    for _ in range(n - 1):
        t = mk(0, t)
    return t


def show(u):
    if u == 0:
        return 'S'
    if u == W:
        return 'w'
    hd, xs = u, []
    while hd > 0:
        xs.append(R[hd]); hd = L[hd]
    out = ['S' if hd == 0 else 'w']
    for x in reversed(xs):
        s = show(x)
        out.append('(' + s + ')' if x > 0 else s)
    return ' '.join(out)


def trees(n, leaves, memo=None):
    """all ids with exactly n leaves drawn from `leaves`."""
    if memo is None:
        memo = {}
    if n in memo:
        return memo[n]
    if n == 1:
        r = list(leaves)
    else:
        r = [mk(a, b) for i in range(1, n) for a in trees(i, leaves, memo) for b in trees(n - i, leaves, memo)]
    memo[n] = r
    return r


def contains(u, a):
    st = [u]
    while st:
        v = st.pop()
        if v == a:
            return True
        if v > 0:
            st.append(L[v]); st.append(R[v])
    return False


def fill(c, t):
    if c == W:
        return t
    if c <= 0:
        return c
    return mk(fill(L[c], t), fill(R[c], t))


def hnfless(u):
    return FO[u] == BOT


def normal(u):
    """no redex S a b c anywhere."""
    st = [u]
    while st:
        v = st.pop()
        k = 0; h = v
        while h > 0:
            st.append(R[h]); h = L[h]; k += 1
        if h == 0 and k >= 3:
            return False
    return True


TW8 = tw(8)
FM = ap(0, TW8, TW8)                 # the marker F = S tw8 tw8 of S10 and S20
SSS = ap(0, 0, 0)
MARKERS = [('SSS', SSS), ('tw3', tw(3)), ('S(SSS)S', ap(0, SSS, 0)), ('F', FM)]
D = mk(TW8, 0); A0 = mk(0, D)
SIGMA_SMALL = {tw(n) for n in range(1, 9)} | {D, A0}   # the members of Sigma of size <= 16 (P_k, A_k grow)
H = ap(FM, 0, 0)                     # h = F S S
T0F = ap(0, FM, 0, 0, 0)             # S20's t0 = S F S S S
T1F = ap(FM, 0, mk(0, 0), 0)         # its head reduct


# ---------------- runs ----------------
def push_args(st, x):
    while x > 0:
        st.append(R[x]); x = L[x]
    return x                          # the head: 0 (S) or W


def run(u, marker, budget):
    """Head run of u.  ('F', n): seat = marker at step n; ('H', n): halted; ('W', n): omega reached
    the head (contexts only); ('U', n): budget."""
    st = []
    if push_args(st, u) == W:
        return ('W', 0)
    n = 0
    while True:
        if len(st) < 3:
            return ('H', n)
        if st[-1] == marker:
            return ('F', n)
        if n >= budget:
            return ('U', n)
        x = st.pop(); y = st.pop(); z = st.pop()
        st.append(mk(y, z)); st.append(z)
        n += 1
        if push_args(st, x) == W:
            return ('W', n)


def node(u, steps):
    """Berarducci node rule at the first stable root: head-reduce u until the current term f w has f
    without hnf (block 36) or f w an hnf.  Returns (n_star, seats before n_star, children or None)."""
    if u == 0:
        return 0, [], None
    st = []
    push_args(st, u)
    n = 0; seats = []
    while True:
        k = len(st)
        if k <= 2:
            break
        fo = 0
        for i in range(k - 1):
            fo = beta(fo, FO[st[-1 - i]])
            if fo == BOT:
                break
        if fo == BOT:
            break
        if n >= steps:
            return None
        seats.append(st[-1])
        x = st.pop(); y = st.pop(); z = st.pop()
        st.append(mk(y, z)); st.append(z)
        n += 1
        push_args(st, x)
    f = 0
    for i in range(len(st) - 1):
        f = mk(f, st[-1 - i])
    return n, seats, (f, st[0])


# ---------------- runs on plain tuples (no hash-consing, so long runs free their memory) ----------------
TUP = {0: 'S', W: 'w'}


def tup(u):
    r = TUP.get(u)
    if r is None:
        r = (tup(L[u]), tup(R[u]))
        TUP[u] = r
    return r


def run_t(t, marker, budget):
    """Head run of the tuple term t (leaves 'S' and, in contexts, 'w').  ('F', n): the seat at step
    n is the marker; ('H', n): halted (fewer than 3 entries); ('W', n): omega reached the head;
    ('U', n): budget exhausted."""
    st = []
    x = t
    while isinstance(x, tuple):
        st.append(x[1]); x = x[0]
    if x == 'w':
        return ('W', 0)
    n = 0
    while True:
        if len(st) < 3:
            return ('H', n)
        if st[-1] == marker:
            return ('F', n)
        if n >= budget:
            return ('U', n)
        x = st.pop(); y = st.pop(); z = st.pop()
        st.append((y, z)); st.append(z)
        n += 1
        while isinstance(x, tuple):
            st.append(x[1]); x = x[0]
        if x == 'w':
            return ('W', n)


def fill_t(c, t):
    if c == 'w':
        return t
    if c == 'S':
        return c
    return (fill_t(c[0], t), fill_t(c[1], t))


NEVER = ('never',)


# ---------------- hnf: the block test against the head run ----------------
def cmd_hnf(nmax):
    print(f'# hnf: every closed S-term of size <= {nmax}; block 36 = no hnf (S1)')
    bad = 0
    for n in range(1, nmax + 1):
        ts = trees(n, [0])
        less = [u for u in ts if hnfless(u)]
        c = Counter()
        for u in ts:
            r = run_t(tup(u), NEVER, 10000 if not hnfless(u) else 2000)[0]
            c[('hnf' if not hnfless(u) else 'hnf-less') + ' ' + r] += 1
            if (not hnfless(u)) and r != 'H':
                bad += 1
            if hnfless(u) and r == 'H':
                bad += 1
        print(f'  size {n}: {len(ts)} terms, {len(less)} without hnf; head runs {dict(sorted(c.items()))}')
        if n == 8:
            print('   the hnf-less terms of size 8:', '; '.join(show(u) for u in less))
    print(f'  inconsistencies (hnf term not halting in 10000 steps, or hnf-less term halting): {bad}')
    return bad


# ---------------- Lemma T ----------------
def cmd_nodes():
    print('# nodes (Lemma T): t_V = F S V; first stable root, u_L stable at once, u_LR = V')
    Vs = [0, mk(0, 0), SSS, mk(0, mk(0, 0)), ap(0, SSS, 0), FM, ap(0, 0, 0, 0), T0F]
    bad = 0
    for V in Vs:
        t = ap(FM, 0, V)
        n1, seats1, (f, w) = node(t, 10**5)
        n2, _, (f2, w2) = node(f, 10**5)
        ok = hnfless(t) and n1 == 9 and n2 == 0 and w2 == V and not any(normal(s) and s not in SIGMA_SMALL
                                                                       for s in seats1)
        bad += not ok
        print(f'  V = {show(V)}: hnf-less {hnfless(t)}; first stable step {n1}; |u_R| = {SZ[w]};'
              f' u_L stable after {n2} more steps; u_LR = V: {w2 == V}; {"ok" if ok else "FAIL"}')
    # Off the spine: S t0 (t0 = S F S S S) halts silently; its node R = t0 has n* = 0 (no local
    # firing); its node RL = S F S S fires locally at F.
    u = mk(0, T0F)
    r0 = run_t(tup(u), tup(FM), 100)[0]
    _, _, (fl, fr) = node(u, 100)
    nR, sR, (gl, _) = node(fr, 100)
    nRL, sRL, _ = node(gl, 100)
    ok = r0 == 'H' and fr == T0F and nR == 0 and not sR and gl == ap(0, FM, 0, 0) and FM in sRL
    bad += not ok
    print(f'  S t0: run {r0}; node R = t0: n* = {nR}; node RL = {show(gl).replace(show(FM), "F")}:'
          f' n* = {nRL}, seats F: {FM in sRL}; {"ok" if ok else "FAIL"}')
    return bad


# ---------------- Theorem A, hypothesis (ii) ----------------
def cmd_skip(nmax, B):
    print(f'# skip: normal M, 2 <= |M| <= {nmax}: the omega-run of M w (w w); budget {B}')
    print('#   W = omega reaches the head first, H = halts, F = seats M (hypothesis fails), U = budget')
    out = Counter(); bad = []
    for n in range(2, nmax + 1):
        for u in trees(n, [0]):
            if not normal(u):
                continue
            r = run_t(((tup(u), 'w'), ('w', 'w')), tup(u), B)[0]
            key = ('Sigma ' if u in SIGMA_SMALL else '') + r
            out[key] += 1
            if r in ('F', 'U'):
                bad.append((show(u), r))
        print(f'  |M| <= {n}:', dict(sorted(out.items())), flush=True)
    for s in bad[:10]:
        print('  fails or unknown:', s)
    print('  M = F:', run_t(((tup(FM), 'w'), ('w', 'w')), tup(FM), B))
    return sum(1 for _, r in bad if r == 'F')


# ---------------- Theorem D ----------------
def cmd_spine(nmax, B):
    print(f'# spine (Theorem D): Fire_M(t) <=> some left-spine node u_(L^k)(t) fires locally;'
          f' all |t| <= {nmax}, budget {B}')
    tot = Counter()
    for mname, M in MARKERS:
        mt = tup(M)
        c = Counter()
        for n in range(1, nmax + 1):
            for t in trees(n, [0]):
                fr = run_t(tup(t), mt, B)[0]
                if fr == 'U':
                    c['U'] += 1; continue
                u = t; hit = False; used = 0; k = 0; capped = False
                while True:
                    r = node(u, B)
                    if r is None:
                        capped = True; break
                    ns, seats, ch = r
                    used += ns
                    if M in seats:
                        hit = True; break
                    if ch is None:
                        break
                    u = ch[0]; k += 1
                    if used > B + 10 or k > 4 * B:
                        capped = True; break
                if capped:
                    c['spine cap'] += 1; continue
                if (fr == 'F') == hit:
                    c['agree ' + fr] += 1; c['agree'] += 1
                else:
                    c['MISMATCH'] += 1
                    if c['MISMATCH'] <= 5:
                        print('  MISMATCH', mname, show(t), fr, hit)
        print(f'  {mname}:', dict(sorted(c.items())), flush=True)
        tot.update(c)
    print(f'  TOTAL agree {tot["agree"]} MISMATCH {tot["MISMATCH"]}')
    return tot['MISMATCH']


# ---------------- Opaque Lemma ----------------
def cmd_opaque(K, KF, B):
    Ts = [('S F S S S', T0F), ('F S (S S) S', T1F), ('F S S', H), ('F S (S S)', ap(FM, 0, mk(0, 0))),
          ('F S F', ap(FM, 0, FM))]
    Ts += [(show(u), u) for u in trees(8, [0]) if hnfless(u)]
    assert all(hnfless(u) for _, u in Ts)
    ctxs = [c for k in range(1, K + 1) for c in trees(k, [0, W], {}) if contains(c, W)]
    memo = {}
    ctxs += [c for k in range(2, KF + 1) for c in trees(k, [0, FM, W], memo)
             if contains(c, W) and contains(c, FM)]
    multi = sum(1 for c in ctxs if _holes(c) >= 2)
    print(f'# opaque: {len(Ts)} hnf-less terms t, {len(ctxs)} contexts ({multi} with two or more holes),'
          f' markers {[m for m, _ in MARKERS]}, budget {B}')
    print('#   E = the omega-run seats M first; H = omega reaches the head first; prediction E or (H and Fire(t))')
    tot = Counter()
    for mname, M in MARKERS:
        mt = tup(M)
        fire_t = {name: run_t(tup(t), mt, B)[0] for name, t in Ts}
        if mname == 'F':
            # S20, skip_silent_eternal (Lean): [tw8, tw8, S, V] ++ R never fires
            for name in ('F S (S S) S', 'F S S', 'F S (S S)', 'F S F'):
                fire_t[name] = 'H'
        c = Counter()
        for C in ctxs:
            Ct = tup(C)
            ew = run_t(Ct, mt, B)[0]
            for name, t in Ts:
                real = run_t(fill_t(Ct, tup(t)), mt, B)[0]
                if real == 'U':
                    c['skip: C[t] budget'] += 1
                    if ew == 'W' and fire_t[name] != 'F':
                        c['skip: C[t] budget, H and not Fire(t)'] += 1
                    continue
                if ew == 'F':
                    pred = 'F'
                elif ew == 'W':
                    if fire_t[name] == 'U':
                        c['skip: Fire(t) budget'] += 1; continue
                    pred = 'F' if fire_t[name] == 'F' else 'S'
                elif ew == 'U':
                    c['skip: C[w] budget'] += 1; continue
                else:
                    pred = 'S'
                rr = 'F' if real == 'F' else 'S'
                c['agree' if rr == pred else 'MISMATCH'] += 1
                c[f'cell E={int(ew == "F")} H={int(ew == "W")} fires={int(rr == "F")}'] += 1
                if rr != pred and c['MISMATCH'] <= 5:
                    print('  MISMATCH', mname, show(C), name, real, ew, fire_t[name])
        print(f'  {mname}: Fire(t) {dict(Counter(fire_t.values()))}', dict(sorted(c.items())), flush=True)
        tot.update(c)
    print(f'  TOTAL agree {tot["agree"]} MISMATCH {tot["MISMATCH"]}')
    return tot['MISMATCH']


def _holes(c):
    if c == W:
        return 1
    if c <= 0:
        return 0
    return _holes(L[c]) + _holes(R[c])


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'all'
    a = [int(x) for x in sys.argv[2:]]
    t0 = time.time()
    if cmd == 'all':
        bad = cmd_hnf(10) + cmd_nodes() + cmd_skip(12, 10000) + cmd_spine(11, 4000) + cmd_opaque(6, 3, 3000)
    else:
        bad = {'hnf': cmd_hnf, 'nodes': cmd_nodes, 'skip': cmd_skip, 'spine': cmd_spine,
               'opaque': cmd_opaque}[cmd](*a)
    print(f'# {cmd}: {bad} failures; {time.time() - t0:.1f} s')
    sys.exit(1 if bad else 0)
