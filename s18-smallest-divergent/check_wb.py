"""check_wb.py: the finite computations of S18 ("The Head Run of a Smallest Non-Normalizing S-Term, and a Criterion
for Freezing to Bounded Depth").  See README.md in this directory.
Pure Python 3, no imports beyond sys and functools.  Every check is an assertion; the script prints what it checked.

Run (from this directory):  python3 -I check_wb.py [MOVES]
MOVES (default 500000) is the number of moves of the run of B checked literally against the main theorem (Table 1).
The full run of 5 x 10^5 moves peaks near 600 MB of memory; a smaller MOVES needs less.

Terms are hash-consed; 0 is S, 1 is a variable z (used only for the uniform lemmas).  The 38-block table of S1 is
copied below from lean-ski, Ski/HnfS.lean, `blockTable` (the same copy as in S17's check_sep.py).

Checks, in order:
  (1) the table: 38 x 38, the S-law, bot = 36 absorbing on the left, S a and S a b never of block bot;
  (2) W = S S S (S S) S S has size 7 and head-reduces in exactly 8 steps to the hnf S A B, A = S (S S) c normal of
      size 9, B = c A of size 15 and block bot, c = S (S (S S) S) S; every closed S-term of size <= 6 has a normal
      form, and of the 132 terms of size 7 all but W and S (S S) S S S S do (the latter reduces to W in one step);
      every closed S-term of size <= 7 has an hnf;
  (3) the three uniform lemmas (L-x), (L-0), (L-c) on the variable z, with every intermediate term as printed in
      the paper, every frame with at least three items, and every intermediate prefix reaching an hnf in at most
      two head steps; and the instantiations Y = x_{j+1}, S a z Y = e_j x_{j+1} (z = S x_j), Y = U_j (z = V_j),
      Z = V_j (z = x_{j+1}), Z = Q_j (z = U_j; W in the code below), literally, for j < 30;
  (4) the prelude: the first 30 moves of the run of B take 80 head steps and end in the state x_0 (S x_0);
  (5) the phases: from move 31 on, every move of the raw run (first stable frames, computed by head reduction)
      equals Table 1 of the paper (tooth, new state, number of head steps), for MOVES moves; phase j starts at
      move j^2 + 9j + 30 and at head step j^2 + 22j + 80;
  (6) the tooth kinds: B (block bot), X (an hnf with an item of block bot), N (normal), for every tooth checked,
      giving the word  prelude . prod_j B^{j+2} X B^{j+3} X B X N  (the paper writes kappa_bot, kappa_X, kappa_N);
  (7) the blocks: block(x_j) = 31 and the block of every tooth template, from the table alone;
  (8) |x_j| = 38 * 2^j - 14 for j < 200;
  (9) the freeze times m(W, d) of the parallel-outermost strategy for d <= 12 (Section 4 of the paper).

A frame S u_1 ... u_m (m >= 3) on a head run is taken to be stable when the block of S u_1 ... u_{m-1} is bot;
block bot implies no hnf (HnfS.no_hnf_of_bot).  A frame is taken to be unstable only when head reduction of its
prefix is seen to reach an hnf.  So every cut the script makes is certified on both sides.
"""
import sys, functools
print = functools.partial(print, flush=True)
sys.setrecursionlimit(1000000)

BOT = 36
TAB = [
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

R = range(38)


def check_table():
    assert len(TAB) == 38 and all(len(r) == 38 for r in TAB)
    assert all(TAB[TAB[TAB[0][a]][b]][c] == TAB[TAB[a][c]][TAB[b][c]] for a in R for b in R for c in R)
    assert all(TAB[BOT][a] == BOT for a in R)
    assert all(TAB[0][a] != BOT and TAB[TAB[0][a]][b] != BOT for a in R for b in R)
    print('(1) block table: 38 x 38, S-law holds, bot absorbing on the left, S a and S a b never bot')


# ---- terms, hash-consed: 0 is S, 1 is the variable z, 2 is a leaf "x" of block 31 (for the block templates)
S, Z, X31 = 0, 1, 2
L, Rt, BLK, SZ, IDS = [None, None, None], [None, None, None], [0, None, 31], [1, 1, 1], {}


def app(a, b):
    k = (a, b)
    i = IDS.get(k)
    if i is None:
        i = len(L)
        L.append(a); Rt.append(b); SZ.append(SZ[a] + SZ[b])
        BLK.append(None if BLK[a] is None or BLK[b] is None else TAB[BLK[a]][BLK[b]])
        IDS[k] = i
    return i


def Ap(*xs):
    t = xs[0]
    for x in xs[1:]:
        t = app(t, x)
    return t


def spine(t):
    """(head leaf, items): t = head u_1 ... u_m."""
    xs = []
    while t > 2:
        xs.append(Rt[t]); t = L[t]
    return t, xs[::-1]


def parse(s):
    toks = [ch for ch in s if ch in 'S()']
    pos = 0

    def seq():
        nonlocal pos
        acc = None
        while pos < len(toks) and toks[pos] != ')':
            if toks[pos] == 'S':
                x = S; pos += 1
            else:
                pos += 1; x = seq(); assert toks[pos] == ')'; pos += 1
            acc = x if acc is None else app(acc, x)
        return acc
    r = seq()
    assert pos == len(toks)
    return r


NAMES = {}


def show(t):
    if t in NAMES:
        return NAMES[t]
    h, xs = spine(t)
    out = {S: 'S', Z: 'z', X31: 'x'}[h]
    for x in xs:
        sx = show(x)
        out += ' ' + (sx if x <= 2 or x in NAMES else '(' + sx + ')')
    return out


def head_step(t):
    h, xs = spine(t)
    assert h == S and len(xs) >= 3, 'no head step'
    x, y, z = xs[:3]
    r = app(app(x, z), app(y, z))
    for w in xs[3:]:
        r = app(r, w)
    return r


def hnf_steps(t, k):
    """number of head steps (<= k) after which t is an hnf S, S a or S a b; None if not seen."""
    n = 0
    while True:
        h, xs = spine(t)
        if h == S and len(xs) <= 2:
            return n
        if h != S or n == k:
            return None
        t = head_step(t); n += 1


HNF = {}


def has_hnf_cert(p):
    r = HNF.get(p)
    if r is None:
        r = hnf_steps(p, 64) is not None
        HNF[p] = r
    return r


def first_stable(P, budget=10 ** 5):
    """(f, w, n): the first stable frame f w on the head run of P, reached after n head steps.  Stable is
    certified by block(f) = bot; each earlier frame is certified unstable by an hnf of its prefix."""
    g, n = P, 0
    while True:
        h, xs = spine(g)
        assert h == S and len(xs) >= 3, 'the run reached an hnf'
        p, w = L[g], Rt[g]
        if BLK[p] == BOT:
            return p, w, n
        assert has_hnf_cert(p), 'prefix neither bot nor seen to reach an hnf'
        g = head_step(g); n += 1
        assert n < budget


def nf(t, fuel):
    """a normal form of t by head reduction to an hnf and then the items; None if fuel or size runs out."""
    while True:
        h, xs = spine(t)
        if len(xs) <= 2:
            break
        if fuel[0] <= 0 or SZ[t] > 10 ** 5:
            return None
        fuel[0] -= 1
        t = head_step(t)
    ys = []
    for x in xs:
        y = nf(x, fuel)
        if y is None:
            return None
        ys.append(y)
    return Ap(S, *ys)


NORMAL = {}


def is_normal(t):
    r = NORMAL.get(t)
    if r is None:
        h, xs = spine(t)
        r = h == S and len(xs) <= 2 and all(is_normal(x) for x in xs)
        NORMAL[t] = r
    return r


def subst(t, v, memo=None):
    """t with the variable z replaced by v."""
    if memo is None:
        memo = {}
    if t == Z:
        return v
    if t <= 2:
        return t
    r = memo.get(t)
    if r is None:
        r = app(subst(L[t], v, memo), subst(Rt[t], v, memo))
        memo[t] = r
    return r


# ---- the terms of the paper
s2 = Ap(S, S)
u = Ap(S, s2, S)
c = Ap(S, u, S)
A = Ap(S, s2, c)
B = Ap(c, A)
a = Ap(S, Ap(S, A))
XS = [Ap(S, a, Ap(S, a))]


def x(j):
    while len(XS) <= j:
        XS.append(Ap(S, XS[-1], e(len(XS) - 1)))
    return XS[j]


def e(j):
    return Ap(S, a, Ap(S, x(j)))


def VUW(j):
    xp = x(j + 1)
    V = Ap(xp, Ap(S, xp), Ap(S, xp))
    U = Ap(V, Ap(S, a, V))
    W = Ap(U, Ap(S, U), Ap(S, U))
    return V, U, W


def phase(j):
    """Table 1: the 2j+10 moves of phase j as (tooth, new state, head steps, kind)."""
    xj, xp, ej = x(j), x(j + 1), e(j)
    V, U, W = VUW(j)
    out = []
    for i in range(j - 1, -1, -1):
        out.append((Ap(e(i), Ap(S, xj)), Ap(x(i), Ap(S, xj)), 1, 'B'))
    out.append((Ap(xp, Ap(c, xp), Ap(ej, xp)), Ap(c, xp, Ap(ej, xp)), 6, 'B'))
    out.append((Ap(ej, xp), Ap(c, xp), 0, 'B'))
    out.append((Ap(S, xp, V), Ap(xp, V), 5, 'X'))
    for i in range(j, -1, -1):
        out.append((Ap(e(i), V), Ap(x(i), V), 1, 'B'))
    out.append((Ap(U, Ap(c, U), Ap(S, a, V, U)), Ap(c, U, Ap(S, a, V, U)), 6, 'B'))
    out.append((Ap(S, a, V, U), Ap(c, U), 0, 'B'))
    out.append((Ap(S, U, W), Ap(U, W), 5, 'X'))
    out.append((W, U, 0, 'B'))
    out.append((Ap(S, a, V), V, 0, 'X'))
    out.append((Ap(S, xp), Ap(xp, Ap(S, xp)), 0, 'N'))
    return out


def phase_kind(w):
    """the kind of a phase tooth, by its shape: B = block bot; X = an hnf S y z with an item of block bot; N = normal."""
    if BLK[w] == BOT:
        return 'B'
    h, xs = spine(w)
    if h == S and len(xs) <= 2 and any(BLK[y] == BOT for y in xs):
        return 'X'
    if is_normal(w):
        return 'N'
    return '?'


def general_kind(w, depth=8):
    """kind of an arbitrary tooth: B (block bot), N (a normal form is found), X (an hnf is reached, and along hnf
    items a subterm of block bot is reached, so w has no normal form)."""
    if BLK[w] == BOT:
        return 'B'
    if nf(w, [10 ** 4]) is not None:
        return 'N'

    def witness(t, dd):
        if BLK[t] == BOT:
            return True
        if dd == 0:
            return False
        k = hnf_steps(t, 10 ** 4)
        assert k is not None
        for _ in range(k):
            t = head_step(t)
        return any(witness(y, dd - 1) for y in spine(t)[1])
    assert witness(w, depth), 'kind undecided'
    return 'X'


# ---- (2) W, A, B; minimality
def check_W():
    W = parse('S S S (S S) S S')
    assert SZ[W] == 7
    t, n = W, 0
    while len(spine(t)[1]) >= 3:
        t = head_step(t); n += 1
    assert n == 8 and t == Ap(S, A, B), (n, show(t))
    assert SZ[A] == 9 and SZ[B] == 15 and is_normal(A) and BLK[B] == BOT and SZ[c] == 6
    gen = {1: [S]}
    for n in range(2, 8):
        gen[n] = [app(p, q) for k in range(1, n) for p in gen[k] for q in gen[n - k]]
    assert [len(gen[n]) for n in range(1, 8)] == [1, 1, 2, 5, 14, 42, 132]
    bad = []
    for n in range(1, 8):
        for t in gen[n]:
            assert BLK[t] != BOT and hnf_steps(t, 10 ** 4) is not None      # every term of size <= 7 has an hnf
            if nf(t, [10 ** 4]) is None:
                bad.append(t)
    W2 = parse('S (S S) S S S S')
    assert sorted(bad) == sorted([W, W2]) and head_step(W2) == W
    print('(2) W = %s: size 7, 8 head steps to S A B; A normal (size 9), B = c A (size 15, block bot)' % show(W))
    print('    all 197 closed S-terms of size <= 7 have an hnf; all have a normal form except W and S (S S) S S S S -> W')
    return W


# ---- (3) the uniform lemmas
def check_lemmas():
    z = Z
    Saz = Ap(S, a, z)
    Y = Ap(z, Saz)
    SazY = Ap(S, a, z, Y)
    cY = Ap(c, Y)
    L0 = [Ap(x(0), z), Ap(a, z, Saz), Ap(S, A, Saz, Y), Ap(A, Y, SazY), Ap(s2, Y, cY, SazY),
          Ap(S, cY, Ap(Y, cY), SazY), Ap(c, Y, SazY, Ap(Y, cY, SazY))]
    Sz = Ap(S, z)
    Zt = Ap(z, Sz, Sz)
    Lc = [Ap(c, z), Ap(u, z, Sz), Ap(s2, z, Sz, Sz), Ap(S, Sz, Ap(z, Sz), Sz), Ap(S, z, Sz, Zt), Ap(z, Zt, Ap(S, z, Zt))]
    for seq, name in ((L0, 'L-0'), (Lc, 'L-c')):
        for k in range(len(seq) - 1):
            assert head_step(seq[k]) == seq[k + 1], (name, k)
            assert hnf_steps(L[seq[k]], 2) is not None, (name, k)     # the prefix reaches an hnf in <= 2 steps
        assert len(spine(seq[-1])[1]) >= 2
    for i in range(12):
        assert head_step(Ap(x(i + 1), z)) == Ap(x(i), z, Ap(e(i), z)) and hnf_steps(x(i + 1), 0) == 0
    for j in range(30):
        xj, xp = x(j), x(j + 1)
        V, U, W = VUW(j)
        assert subst(Y, Ap(S, xj)) == xp and subst(SazY, Ap(S, xj)) == Ap(e(j), xp)
        assert subst(L0[-1], Ap(S, xj)) == Ap(c, xp, Ap(e(j), xp), Ap(xp, Ap(c, xp), Ap(e(j), xp)))
        assert subst(Y, V) == U and subst(L0[-1], V) == Ap(c, U, Ap(S, a, V, U), Ap(U, Ap(c, U), Ap(S, a, V, U)))
        assert subst(Zt, xp) == V and subst(Lc[-1], xp) == Ap(xp, V, Ap(S, xp, V))
        assert subst(Zt, U) == W and subst(Lc[-1], U) == Ap(U, W, Ap(S, U, W))
    print('(3) lemmas: (L-x) 1 step, (L-0) 6 steps, (L-c) 5 steps on a variable z, intermediates as printed,')
    print('    every intermediate prefix reaches an hnf in <= 2 head steps; instantiations literal for j < 30')


# ---- (4)-(6) the run
def check_run(N):
    t = B
    pre = []
    for k in range(30):
        f, w, n = first_stable(t)
        pre.append((w, f, n)); t = f
    assert t == Ap(x(0), Ap(S, x(0))), 'P_30 != x_0 (S x_0)'
    assert sum(p[2] for p in pre) == 80
    pword = ''.join(general_kind(w) for w, f, n in pre)
    assert pword == 'BXXBBNBBXBBXBBBNBBXBXBNXBBXBXN', pword
    print('(4) prelude: 30 moves, 80 head steps, P_30 = x_0 (S x_0); tooth kinds', pword)
    print('    head steps per prelude move:', ' '.join(str(p[2]) for p in pre))
    for k, (w, f, n) in enumerate(pre):
        print('    move %2d: %2d steps, kind %s, |tooth| %3d, state %s' % (k + 1, n, pword[k], SZ[w], show(f)))
    n, j, steps, word = 30, 0, 80, []
    teeth = set(p[0] for p in pre)
    while n < N:
        assert n == j * j + 9 * j + 30 and steps == j * j + 22 * j + 80, (n, j, steps)
        ph = phase(j)
        assert len(ph) == 2 * j + 10 and sum(m[2] for m in ph) == 2 * j + 23
        for (tw, st, hs, kd) in ph:
            f, w, k = first_stable(t)
            assert (w, f, k) == (tw, st, hs), ('mismatch at move', n + 1, 'phase', j)
            assert phase_kind(w) == kd, ('kind', n + 1)
            word.append(kd); teeth.add(w)
            n += 1; steps += k; t = f
            if n >= N:
                break
        HNF.clear()
        j += 1
    assert len(teeth) == n          # the teeth checked are pairwise distinct
    w = ''.join(word)
    exp = ''.join('B' * (i + 2) + 'X' + 'B' * (i + 3) + 'XBXN' for i in range(j + 1))
    assert exp.startswith(w)
    print('(5) moves 31..%d (phases 0..%d, %d head steps in all) equal Table 1 literally; teeth pairwise distinct'
          % (n, j - 1, steps))
    print('(6) tooth kinds match prod_j B^{j+2} X B^{j+3} X B X N for all %d phase teeth; phases 0-2: %s'
          % (len(w), w[:10 + 12 + 14]))


# ---- (7) blocks
def check_blocks():
    assert BLK[x(0)] == 31
    bx = X31                                    # a leaf of block 31 stands for any x_i
    ex = Ap(S, a, Ap(S, bx))
    assert BLK[Ap(S, bx, ex)] == 31             # block(x_{j+1}) = block(S x_j e_j) = 31 when block(x_j) = 31
    for j in range(40):
        assert BLK[x(j)] == 31 and BLK[e(j)] == BLK[ex]
    V = Ap(bx, Ap(S, bx), Ap(S, bx)); U = Ap(V, Ap(S, a, V)); W = Ap(U, Ap(S, U), Ap(S, U))
    bot_teeth = [Ap(ex, Ap(S, bx)), Ap(bx, Ap(c, bx), Ap(ex, bx)), Ap(ex, bx), Ap(ex, V),
                 Ap(U, Ap(c, U), Ap(S, a, V, U)), Ap(S, a, V, U), W]
    states = [Ap(bx, Ap(S, bx)), Ap(c, bx, Ap(ex, bx)), Ap(c, bx), Ap(bx, V), V, Ap(c, U, Ap(S, a, V, U)),
              Ap(c, U), Ap(U, W), U]
    assert all(BLK[t] == BOT for t in bot_teeth + states)
    assert BLK[Ap(S, bx)] != BOT and BLK[Ap(S, bx, V)] != BOT
    print('(7) blocks: S %d, S S %d, u %d, c %d, A %d, a %d, x_0 %d, e_j %d; block(x_j) = 31 for all j;'
          % (BLK[S], BLK[s2], BLK[u], BLK[c], BLK[A], BLK[a], BLK[x(0)], BLK[ex]))
    print('    the 7 B-tooth templates and the 9 state templates have block bot')


def check_sizes():
    for j in range(200):
        assert SZ[x(j)] == 38 * 2 ** j - 14
    assert all(SZ[e(j)] == SZ[a] + 2 + SZ[x(j)] for j in range(200))
    print('(8) |x_j| = 38 * 2^j - 14 for j < 200; |a| = %d, |x_0| = %d, |e_0| = %d' % (SZ[a], SZ[x(0)], SZ[e(0)]))


# ---- (9) freeze times along the parallel-outermost strategy
FM = {}


def Fpo(t):
    """one round of the parallel-outermost strategy: contract every outermost redex."""
    r = FM.get(t)
    if r is None:
        if t <= 2:
            r = t
        else:
            h, xs = spine(t)
            r = head_step(t) if (h == S and len(xs) == 3) else app(Fpo(L[t]), Fpo(Rt[t]))
        FM[t] = r
    return r


def frozen(t, d, memo):
    """Fr(t, d): every application node q at depth < d has arity <= 2 or a left child of block bot."""
    if d <= 0 or t <= 2:
        return True
    k = (t, d)
    r = memo.get(k)
    if r is None:
        r = (len(spine(t)[1]) <= 2 or BLK[L[t]] == BOT) and frozen(L[t], d - 1, memo) and frozen(Rt[t], d - 1, memo)
        memo[k] = r
    return r


def prefix(t, d, memo):
    if t <= 2:
        return t
    if d == 0:
        return '@'
    k = (t, d)
    r = memo.get(k)
    if r is None:
        r = (prefix(L[t], d - 1, memo), prefix(Rt[t], d - 1, memo))
        memo[k] = r
    return r


def check_freeze(W, D=12, extra=40):
    orbit = [W]
    out = []
    for d in range(1, D + 1):
        m = 0
        while True:
            while len(orbit) <= m + extra:
                orbit.append(Fpo(orbit[-1]))
            if frozen(orbit[m], d, {}):
                break
            m += 1
        pm = {}
        p = prefix(orbit[m], d, pm)
        assert all(prefix(orbit[i], d, pm) == p for i in range(m, m + extra))     # constant afterwards (sample)
        assert all(frozen(orbit[i], d, {}) for i in range(m, m + extra))
        out.append(m)
    print('(9) parallel-outermost freeze times m(W, d), d = 1..%d:' % D, out)
    return out


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 500000
    check_table()
    NAMES.update({s2: 'SS', u: 'u', c: 'c', A: 'A', B: 'B', a: 'a', x(0): 'x0', e(0): 'e0', x(1): 'x1'})
    W = check_W()
    check_lemmas()
    check_run(N)
    check_blocks()
    check_sizes()
    check_freeze(W)
    print('all checks passed')


if __name__ == '__main__':
    main()
