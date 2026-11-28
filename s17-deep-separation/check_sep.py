"""check_sep.py: the finite computation of S17 ("Two S-Terms of Sizes 10 and 14 Whose Prefixes First Differ at Depth 17").
Pure Python 3, no imports beyond sys.  Every check is an assertion; the script prints what it checked.

It recomputes, with its own head reducer and the 38-block table of S1 (copied below from
lean-ski, Ski/HnfS.lean, `blockTable`), the prefixes pi_d of the two terms
    t = S (S (S S)) (S S) (S S) S S                 (size 10)
    u = S (S (S S)) (S S) (S S (S S (S S S))) S     (size 14)
and checks:
  - the table: 38 x 38, the S-law, bot absorbing, and S a, S a b never of block bot;
  - pi_d(t) = pi_d(u) for d <= 16 and pi_17(t) != pi_17(u), so sep(t, u) = 17;
  - the prefixes of t^inf in the sense of S3 (pi_d cut to depth d, S5 Def. 1): equal for d <= 17, different at 18;
  - the head runs: t reaches its first stable frame after 16 head steps (7 items), u after 9 steps (6 items);
  - the labelled trees T(t), T(u) to depth 16: the differing nodes are exactly (i) f^10 w^4 a and (ii) f^14 w a,
    both at depth 16, with the t-side hnfs and the u-side term V stated in the paper;
  - the block chain of V: 12, 12, 12, 25, 31, 36 = bot;
  - wrapping: sep(S^k t, S^k u) = 17 + k for k <= 4 and sep(S t S, S u S) = 19;
  - the comb variants: sep(t, X (S^k) S) for k = 3..12, with X = S (S (S S)) (S S) and S^k the left comb.

Prefixes follow S6, Section 2: pi_0 = pi_{-1} = hole, and pi_{d+1}(t) is S, S pi_d(a), S pi_{d-1}(a) pi_d(b)
or pi_d(f) pi_d(w), according as the head run of t reaches S, S a, S a b or the stable frame f w first.
A frame S u_1 ... u_m with m >= 3 is taken to be stable when the block of S u_1 ... u_{m-1} is bot (36).
Block bot implies no hnf (HnfS.no_hnf_of_bot); and since every run below ends at an hnf or at a bot prefix,
fold invariance certifies that each earlier prefix had an hnf, so the run did not pass a stable frame.
"""
import sys, functools
print = functools.partial(print, flush=True)
sys.setrecursionlimit(100000)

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
    # the S-law s a b c = a c (b c), with s = block 0
    assert all(TAB[TAB[TAB[0][a]][b]][c] == TAB[TAB[a][c]][TAB[b][c]] for a in R for b in R for c in R)
    assert all(TAB[BOT][a] == BOT for a in R)                      # bot a = bot
    assert all(TAB[0][a] != BOT and TAB[TAB[0][a]][b] != BOT for a in R for b in R)  # hnfs are not bot
    print('block table: 38 x 38, S-law holds, bot absorbing, S a and S a b never bot')


# ---- terms, hash-consed: 0 is S, n > 0 is an application L[n] R[n]
L, Rt, BLK, SZ, IDS = [None], [None], [0], [1], {}


def app(a, b):
    k = (a, b)
    i = IDS.get(k)
    if i is None:
        i = len(L)
        L.append(a); Rt.append(b); BLK.append(TAB[BLK[a]][BLK[b]]); SZ.append(SZ[a] + SZ[b])
        IDS[k] = i
    return i


def parse(s):
    toks = [c for c in s if c in 'S()']
    pos = 0

    def seq():
        nonlocal pos
        acc = None
        while pos < len(toks) and toks[pos] != ')':
            if toks[pos] == 'S':
                x = 0; pos += 1
            else:
                pos += 1; x = seq(); assert toks[pos] == ')'; pos += 1
            acc = x if acc is None else app(acc, x)
        return acc
    r = seq()
    assert pos == len(toks)
    return r


def items(t):
    xs = []
    while t != 0:
        xs.append(Rt[t]); t = L[t]
    return xs[::-1]


def build(xs):
    t = 0
    for x in xs:
        t = app(t, x)
    return t


def show(t):
    if t == 0:
        return 'S'
    return 'S ' + ' '.join('S' if x == 0 else '(' + show(x) + ')' for x in items(t))


# ---- head runs
RUN, STEPS = {}, {}


def run(t):
    """('hnf', items) or ('frame', f, w): the first hnf or stable frame on the head run of t."""
    if t in RUN:
        return RUN[t]
    xs, steps = items(t), 0
    while True:
        if len(xs) <= 2:
            r = ('hnf', tuple(xs)); break
        f = build(xs[:-1])
        if BLK[f] == BOT:
            r = ('frame', f, xs[-1]); break
        u1, u2, u3 = xs[0], xs[1], xs[2]
        xs = items(u1) + [u3, app(u2, u3)] + xs[3:]
        steps += 1
        assert steps < 10 ** 6
    RUN[t] = r
    STEPS[t] = (steps, len(xs))
    return r


# ---- prefixes, hash-consed: 'S', '?' (hole), or an int id of a binary node
PN, PIDS, PI = [], {}, {}


def pnode(a, b):
    k = (a, b)
    i = PIDS.get(k)
    if i is None:
        i = len(PN); PN.append(k); PIDS[k] = i
    return i


def pi(t, d):
    if d <= 0:
        return '?'
    k = (t, d)
    if k in PI:
        return PI[k]
    r = run(t)
    if r[0] == 'hnf':
        xs = r[1]
        if len(xs) == 0:
            v = 'S'
        elif len(xs) == 1:
            v = pnode('S', pi(xs[0], d - 1))
        else:
            v = pnode(pnode('S', pi(xs[0], d - 2)), pi(xs[1], d - 1))
    else:
        v = pnode(pi(r[1], d - 1), pi(r[2], d - 1))
    PI[k] = v
    return v


def cut(P, k):
    """Replace every node at depth k of the prefix tree P by a hole (S5, Def. 1)."""
    if k == 0:
        return '?'
    if P in ('S', '?'):
        return P
    a, b = PN[P]
    return pnode(cut(a, k - 1), cut(b, k - 1))


def nf(t, d):
    """The depth-d prefix of t^inf in the sense of S3: pi_d(t) cut to depth d."""
    return cut(pi(t, d), d)


def sep(t, u, cap=40):
    for d in range(1, cap + 1):
        if pi(t, d) != pi(u, d):
            return d
    return None


# ---- the labelled tree T(t): K0, K1, K2 or KB at each node
def label(t):
    r = run(t)
    return 'K%d' % len(r[1]) if r[0] == 'hnf' else 'KB'


def children(t):
    r = run(t)
    if r[0] == 'frame':
        return [('f', 1, r[1]), ('w', 1, r[2])]
    xs = r[1]
    if len(xs) == 1:
        return [('a', 1, xs[0])]
    if len(xs) == 2:
        return [('a', 2, xs[0]), ('b', 1, xs[1])]
    return []


def diffs(t, u, D):
    """All nodes of depth <= D where the labels of T(t) and T(u) differ (not below a difference)."""
    out, stack = [], [(0, '', t, u)]
    while stack:
        dep, path, a, b = stack.pop()
        if dep > D:
            continue
        if label(a) != label(b):
            out.append((dep, path, a, b)); continue
        for (n, o, x), (_, _, y) in zip(children(a), children(b)):
            stack.append((dep + o, path + n, x, y))
    return sorted(out)


def main():
    check_table()
    t = parse('S (S (S S)) (S S) (S S) S S')
    u = parse('S (S (S S)) (S S) (S S (S S (S S S))) S')
    assert SZ[t] == 10 and SZ[u] == 14
    assert BLK[t] == BOT and BLK[u] == BOT
    print('t =', show(t), '  size', SZ[t], ' block', BLK[t])
    print('u =', show(u), '  size', SZ[u], ' block', BLK[u])

    for d in range(1, 17):
        assert pi(t, d) == pi(u, d), d
    assert pi(t, 17) != pi(u, 17)
    assert sep(t, u) == 17
    for d in range(1, 18):
        assert nf(t, d) == nf(u, d), d
    assert nf(t, 18) != nf(u, 18)
    print('prefixes of t^inf (pi_d cut to depth d): equal for d <= 17, different at d = 18')
    run(t); run(u)
    assert STEPS[t] == (16, 7) and STEPS[u] == (9, 6)
    print('head runs: t reaches its first stable frame after 16 steps (7 items), u after 9 steps (6 items)')
    print('pi_d(t) = pi_d(u) for 1 <= d <= 16; pi_17(t) != pi_17(u)')

    # the differing nodes of T(t) and T(u)
    ds = diffs(t, u, 16)
    V = parse('S S (S S S) (S S (S S (S S S)) (S S (S S (S S (S S S))))) S')
    assert SZ[V] == 22 and BLK[V] == BOT
    want = [(16, 'f' * 10 + 'wwww' + 'a', parse('S (S S (S S) (S S (S S (S S))) S) S'), V),
            (16, 'f' * 14 + 'w' + 'a', parse('S (S (S S (S S) (S S (S S (S S))) S) S)'), V)]
    first = [x for x in ds if x[0] == ds[0][0]]
    assert sorted(first) == sorted(want), first
    assert not any(x[0] < 16 for x in ds)
    for dep, path, a, b in first:
        print('differs at depth %d, path %s:  t side %s [%s, block %d]   u side %s [%s, block %d]'
              % (dep, path, show(a), label(a), BLK[a], show(b), label(b), BLK[b]))
    # sep = 1 + least depth of a differing node (Lemma 0)
    assert sep(t, u) == 1 + first[0][0]

    # the block of V, bottom up
    chain = [('S S (S S S)', 12), ('S S (S S (S S S))', 12), ('S S (S S (S S (S S S)))', 12),
             ('S S (S S (S S S)) (S S (S S (S S (S S S))))', 25),
             ('S S (S S S) (S S (S S (S S S)) (S S (S S (S S (S S S)))))', 31),
             ('S S (S S S) (S S (S S (S S S)) (S S (S S (S S (S S S))))) S', 36)]
    for s, b in chain:
        assert BLK[parse(s)] == b, s
    print('block of V: 12, 12, 12, 25, 31, 36 = bot along its construction')

    # wrapping: S [] adds 1, S [] S adds 2
    w1 = [sep(app(0, t), app(0, u))]
    w2 = [sep(app(app(0, t), 0), app(app(0, u), 0))]
    assert w1 == [18] and w2 == [19]
    tk, uk = t, u
    for k in range(1, 5):
        tk, uk = app(0, tk), app(0, uk)
        assert sep(tk, uk) == 17 + k
    print('sep(S t, S u) = 18, sep(S t S, S u S) = 19, sep(S^k t, S^k u) = 17 + k for k <= 4')
    # the comb variants X (S^k) S, with S^k the left comb of k S's
    X = parse('S (S (S S)) (S S)')
    assert app(app(app(X, parse('S S')), 0), 0) == t and app(app(X, parse('S S (S S (S S S))')), 0) == u
    seps = [sep(t, app(app(X, parse(' '.join(['S'] * k))), 0)) for k in range(3, 13)]
    assert seps == [3, 6, 4, 6, 17, 5, 5, 5, 5, 5], seps
    print('t = X (S S) S S, u = X C S; sep(t, X (S^k) S) for k = 3..12:', seps)
    print('all checks passed')


if __name__ == '__main__':
    main()
