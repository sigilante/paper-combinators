"""S21 check script: Law H in head mode, exhaustively by size; the L1 counterexample; the Garden of Eden.

Plain Python 3, standard library only.  Run from this directory:

    python3 -I check_lawh.py selftest           self-test (clause detectors, moves, regression, control)
    python3 -I check_lawh.py lawh K N           all reachable head-mode frames with K boxes, size <= N
    python3 -I check_lawh.py l1                 the L1 counterexample t = S(SS)S, D1 = D2 = D3 = S
    python3 -I check_lawh.py eden               the Garden-of-Eden obstruction and its run
    python3 -I check_lawh.py all                selftest, l1, eden, then lawh at the bounds of the paper

Terms are built from S and boxes x1..x26 (a box is a variable standing for an intact copy of a datum).
A term is stored in Polish notation: '.' is application, 'S' the leaf S, 'a'..'z' the boxes x1..x26.  A
left-nested spine h u1 .. un is '.'*n + h + u1 + .. + un, so head steps and openings are string
operations.

The open system O (head mode).  Start: t x1 .. xK with t closed.  Moves:
  * head S-step   S a b c r..  ->  a c (b c) r..;
  * head opening  x_j r1..rn  ->  D r1..rn  for j >= 2 and ANY closed D with need(D) <= n, where
                  need(D) = 3 - (number of spine items of D);
  * x1 never opens: when x1 heads, the run ends.  (Rule 'any' lets x1 open too: the control.)
Every move is size non-decreasing (an S-step adds |c| - 1 leaves, an opening |D| - 1), so the forward
closure cut at size N contains every reachable frame of size <= N, whatever the number of steps or
openings.  No other cap applies.

Clauses at a node f a (boxes are the variables; 'closed' = no box):
  CP   a closed => f closed
  W    a not a box => every box of every item of f occurs in a
  NOB  f a box, a not a box => f occurs in a
  DOM  every box of f is <= some box of a (in particular a is not closed if f is not)
  Q    f = g a1, g closed, a1 non-closed and not a box  =>  a is not a box
  E    f = g b1 b2, g closed, b1 non-closed, a a box  =>  neither b1 nor b2 is hungry
  W0, NOB0   W and NOB required only when a is non-closed
Law H is CP, W, NOB and DOM at every node of every frame.
"""
import sys
import time

sys.setrecursionlimit(10000)

CP, W, NOB, DOM, Q, E, W0, NOB0 = 1, 2, 4, 8, 16, 32, 64, 128
NAMES = [('CP', CP), ('W', W), ('NOB', NOB), ('DOM', DOM), ('Q', Q), ('E', E), ('W0', W0), ('NOB0', NOB0)]
LAWH = CP | W | NOB | DOM


def names(bits):
    return '+'.join(n for n, b in NAMES if bits & b) or '-'


def BX(j):
    """The character of box x_j (1 <= j <= 26): 'a' for x1, 'b' for x2, ..."""
    assert 1 <= j <= 26
    return chr(96 + j)


def BJ(ch):
    """The index j of a box character."""
    return ord(ch) - 96


def isbox(ch):
    return 'a' <= ch <= 'z'


# ------------------------------------------------------------------ terms
def parse(s):
    """'S (S x1) x2' -> Polish string."""
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = [0]

    def atom():
        t = toks[pos[0]]
        pos[0] += 1
        if t == '(':
            r = seq()
            pos[0] += 1
            return r
        if t == 'S':
            return 'S'
        if t[0] == 'x' and t[1:].isdigit() and 1 <= int(t[1:]) <= 26:
            return BX(int(t[1:]))
        raise ValueError(t)

    def seq():
        r = atom()
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            r = '.' + r + atom()
        return r
    return seq()


def end_of(s, i):
    """Index just after the subterm that starts at s[i]."""
    need = 1
    while need:
        need += 1 if s[i] == '.' else -1
        i += 1
    return i


def spine(s):
    """(head leaf, [items])."""
    n = 0
    while s[n] == '.':
        n += 1
    h = s[n]
    items = []
    i = n + 1
    for _ in range(n):
        j = end_of(s, i)
        items.append(s[i:j])
        i = j
    return h, items


def ap(h, items):
    return '.' * len(items) + h + ''.join(items)


def show(s, top=True):
    h, items = spine(s)
    hs = 'S' if h == 'S' else 'x%d' % BJ(h)
    if not items:
        return hs
    r = ' '.join([hs] + [show(u, False) for u in items])
    return r if top else '(' + r + ')'


def size(s):
    return len(s) - s.count('.')


def boxes(s):
    m = 0
    for ch in s:
        if isbox(ch):
            m |= 1 << BJ(ch)
    return m


# ------------------------------------------------------------------ clauses
# A node record: (vm, iv, kind, hungry, f, x) with kind 0 = S, 1 = box, 2 = application.
def check(s):
    """Bitmask of the clauses failing at some node of s."""
    st = []
    bad = 0
    for ch in reversed(s):
        if ch == 'S':
            st.append((0, 0, 0, False, None, None))
        elif ch != '.':
            st.append((1 << BJ(ch), 0, 1, False, None, None))
        else:
            f = st.pop()
            a = st.pop()
            vf, va = f[0], a[0]
            av = a[2] == 1
            if va == 0 and vf:
                bad |= CP
            if not av and (f[1] & ~va):
                bad |= W
            if f[2] == 1 and not av and not (vf & va):
                bad |= NOB
            if va and not av and (f[1] & ~va):
                bad |= W0
            if va and f[2] == 1 and not av and not (vf & va):
                bad |= NOB0
            if vf and (va == 0 or vf.bit_length() > va.bit_length()):
                bad |= DOM
            hun = False
            if vf == 0 and va and not av:
                hun = True
            if f[2] == 2:
                g, a1 = f[4], f[5]
                if g[0] == 0 and a1[0] and a1[2] != 1 and av:
                    bad |= Q
                if g[0] == 0 and a1[0] and va and (a1[3] or a[3]):
                    hun = True
                if g[2] == 2:
                    g2, b1, b2 = g[4], g[5], f[5]
                    if g2[0] == 0 and b1[0] and av and (b1[3] or b2[3]):
                        bad |= E
            st.append((vf | va, f[1] | va, 2, hun, f, a))
    return bad


def first_bad_node(s, mask):
    """A smallest subterm of s at which a clause in mask fails, for display."""
    best = None
    i = 0
    while i < len(s):
        if s[i] == '.':
            j = end_of(s, i)
            sub = s[i:j]
            if check(sub) & mask and (best is None or len(sub) < len(best)):
                best = sub
        i += 1
    return best


# ------------------------------------------------------------------ closed terms
_CL = {1: ['S']}


def closed_of_size(n):
    r = _CL.get(n)
    if r is None:
        r = _CL[n] = ['.' + f + x for k in range(1, n) for f in closed_of_size(k) for x in closed_of_size(n - k)]
    return r


_CLN = {}


def closed_by_need(n, items):
    """Closed terms of size n with need <= items (need = 3 - leading dots)."""
    k = (n, min(items, 3))
    r = _CLN.get(k)
    if r is None:
        lim = 3 - min(items, 3)
        r = _CLN[k] = [D for D in closed_of_size(n) if (len(D) - len(D.lstrip('.'))) >= lim]
    return r


# ------------------------------------------------------------------ moves
def head_succ(u, N, rule='nonleast'):
    """Head moves of u: S-steps (any size) and openings (to size <= N)."""
    h, its = spine(u)
    if h == 'S':
        if len(its) >= 3:
            a, b, c = its[0], its[1], its[2]
            return [('.' * (2 + len(its) - 3) + a + c + '.' + b + c + ''.join(its[3:]), 'S')]
        return []
    if h == 'a' and rule != 'any':
        return []
    out = []
    budget = N - size(u) + 1
    tail = ''.join(its)
    pre = '.' * len(its)
    for n in range(1, budget + 1):
        for D in closed_by_need(n, len(its)):
            out.append((pre + D + tail, 'x%d:=%s' % (BJ(h), show(D))))
    return out


def head_pred(u, KMAX):
    """Inverse head moves (head mode): every v with a head move v -> u."""
    h, its = spine(u)
    out = []
    n = len(its)
    for i in range(1, n):          # inverse S-step: u = a c (b c) r.., c = its[i-1], its[i] = b c
        p = its[i]
        if p[0] == '.':
            fh, fits = spine(p)
            last = fits[-1]
            if last == its[i - 1]:
                b = ap(fh, fits[:-1])
                a = ap(h, its[:i - 1])
                out.append(ap('S', [a, b, its[i - 1]] + its[i + 1:]))
    if h == 'S':                   # inverse opening: u = D r.., D = S q1..qk closed, n - k >= need(D)
        for k in range(0, n + 1):
            if k > 0 and boxes(its[k - 1]):
                break
            if n - k >= 3 - k:
                for j in range(2, KMAX + 1):
                    out.append(ap(BX(j), its[k:]))
    return out


def all_pred(u, KMAX):
    """Inverse moves in all-position mode (S-steps anywhere; openings of normal-form D where a box heads
    a maximal spine): every v with a move v -> u."""
    out = []

    def is_nf(s):
        h, its = spine(s)
        return len(its) <= 2 and all(is_nf(q) for q in its)

    def go(s, rebuild, maximal):
        if s[0] != '.':
            return
        j = end_of(s, 1)
        f, x = s[1:j], s[j:]
        if f[0] == '.' and x[0] == '.':     # inverse S-step at s = (a c)(b c)
            jf = end_of(f, 1)
            jx = end_of(x, 1)
            if f[jf:] == x[jx:]:
                out.append(rebuild('...S' + f[1:jf] + x[1:jx] + f[jf:]))
        if maximal:
            h, its = spine(s)
            n = len(its)
            if h == 'S':
                for k in range(0, n + 1):
                    if k > 0 and boxes(its[k - 1]):
                        break
                    if k > 2 or (k > 0 and not is_nf(its[k - 1])):
                        break
                    if n - k >= 3 - k:
                        for jj in range(2, KMAX + 1):
                            out.append(rebuild(ap(BX(jj), its[k:])))
        go(f, lambda z, x=x, rb=rebuild: rb('.' + z + x), False)
        go(x, lambda z, f=f, rb=rebuild: rb('.' + f + z), True)
    go(u, lambda z: z, True)
    return out


# ------------------------------------------------------------------ forward closure
def starts(K, N):
    xs = ''.join(BX(j) for j in range(1, K + 1))
    for tn in range(1, N - K + 1):
        for t in closed_of_size(tn):
            yield '.' * K + t + xs


def fwd(K, N, rule='nonleast', quiet=False):
    t0 = time.time()
    seen = set()
    stack = []
    nst = 0
    for u in starts(K, N):
        if u not in seen:
            seen.add(u)
            stack.append(u)
            nst += 1
    fails = {}
    wit = {}
    while stack:
        u = stack.pop()
        b = check(u)
        if b:
            for nm, bit in NAMES:
                if b & bit:
                    fails[nm] = fails.get(nm, 0) + 1
                    if nm not in wit or size(u) < size(wit[nm]):
                        wit[nm] = u
        if b & LAWH:
            continue               # a Law H failure ends the branch
        for v, _ in head_succ(u, N, rule):
            if size(v) <= N and v not in seen:
                seen.add(v)
                stack.append(v)
    dt = time.time() - t0
    if not quiet:
        print('lawh K=%d N=%d rule=%s: %d starts, %d reachable frames of size <= %d, %.1f s' % (
            K, N, rule, nst, len(seen), N, dt))
        print('   frames failing: %s' % ', '.join('%s %d' % (nm, fails.get(nm, 0)) for nm, _ in NAMES))
        for nm in ('CP', 'W', 'NOB', 'DOM'):
            if nm in wit:
                print('   smallest %s failure: %s' % (nm, show(wit[nm])))
        sys.stdout.flush()
    return seen, fails, wit


# ------------------------------------------------------------------ L1 counterexample
def l1():
    """Head run of t D1 D2 D3, t = S(SS)S, D = S, S, S, with unfired copies as boxes.
    occ: only the firing occurrence is opened (law L1); col: every box of the colour is opened (L1c)."""
    t, D = parse('S (S S) S'), {1: 'S', 2: 'S', 3: 'S'}
    real = '...' + t + 'SSS'
    print('L1 counterexample: t = S (S S) S, D1 = D2 = D3 = S')
    ok = True
    for mode in ('occ', 'col'):
        u = '...' + t + 'abc'
        r = real
        fired = set()
        seen_W = seen_N = None
        print(' reading %s:' % mode)
        for n in range(12):
            b = check(u)
            mask = (W | NOB) if mode == 'occ' else (W0 | NOB0)
            print('  %2d %-46s fired %-9s %s' % (n, show(u), sorted(fired), names(b & mask)))
            if b & mask & (W | W0) and seen_W is None:
                seen_W = n
            if b & mask & (NOB | NOB0) and seen_N is None:
                seen_N = n
            erased = ''.join(D[BJ(ch)] if isbox(ch) else ch for ch in u)
            assert erased == r, 'projection mismatch at frame %d' % n
            h, its = spine(u)
            if h != 'S':
                j = BJ(h)
                Dj = D[j]
                if len(its) < 3 - (len(Dj) - len(Dj.lstrip('.'))):
                    break
                fired.add(j)
                if mode == 'occ':
                    u = ap(Dj, its)          # Dj is a leaf here
                else:
                    u = u.replace(h, Dj)
                print('     open x%d (%s)' % (j, 'this occurrence' if mode == 'occ' else 'every copy'))
                continue
            if len(its) < 3:
                break
            u = head_succ(u, 10 ** 9)[0][0]
            r = head_succ(r, 10 ** 9)[0][0]
        print('  first W failure at frame %s, first NOB failure at frame %s' % (seen_W, seen_N))
        if mode == 'occ':
            ok &= seen_W is not None and seen_N is not None
        else:
            ok &= seen_W is None and seen_N is None
    print('L1 is false (occ fails W and NOB), and the per-colour reading has no W0/NOB0 failure: %s' % (
        'CONFIRMED' if ok else 'NOT CONFIRMED'))
    return ok


# ------------------------------------------------------------------ Garden of Eden
OBSTRUCTION = 'x2 (x2 (S x2) x3) (x1 x2 x3) x4'


def relabelings(u, KMAX):
    vs = [j for j in range(1, 27) if (boxes(u) >> j) & 1]
    assert vs[0] == 1
    from itertools import combinations
    res = []
    for img in combinations(range(2, KMAX + 1), len(vs) - 1):
        mp = dict(zip([BX(v) for v in vs], ['a'] + [BX(i) for i in img]))
        res.append(''.join(mp.get(ch, ch) for ch in u))
    return res


def eden():
    u = parse(OBSTRUCTION)
    b = check(u)
    print('Obstruction %s (size %d): failing clauses %s' % (OBSTRUCTION, size(u), names(b)))
    rl = relabelings(u, 8)
    hp = sum(len(head_pred(v, 8)) for v in rl)
    apd = sum(len(all_pred(v, 8)) for v in rl)
    print('   %d order-preserving relabelings into x1..x8 fixing x1; predecessors: head mode %d, all-position %d'
          % (len(rl), hp, apd))
    # its run in O, opening every head box x_j (j >= 2) to S
    print('   O run, opening each head box x_j (j >= 2) to S:')
    v = u
    firstW = None
    for n in range(12):
        bb = check(v)
        print('   %2d %-52s %s' % (n, show(v), names(bb & (CP | W | NOB | DOM | Q))))
        if bb & W and firstW is None:
            firstW = n
        if bb & NOB:
            break
        h, its = spine(v)
        if h == 'a':
            break
        if h != 'S':
            v = ap('S', its)
            continue
        if len(its) < 3:
            break
        v = head_succ(v, 10 ** 9)[0][0]
    ok = b == 0 and hp == 0 and apd == 0 and firstW is not None
    print('Garden of Eden (all clauses hold, no predecessor, W fails two openings later): %s' % (
        'CONFIRMED' if ok else 'NOT CONFIRMED'))
    return ok


# ------------------------------------------------------------------ self-test
def selftest():
    ok = True
    # 1. clause detectors on hand-made terms
    cases = [('x1 (x2 x3)', NOB), ('S x1 x2 (x3 x3)', W), ('S x1 S', CP), ('x2 x1', DOM),
             ('S (x1 x2) x3', Q), ('S (S (x1 x2)) (x1 x2) x3', E), ('S S x1 x2 x3', 0),
             ('x1 x2 (S x1 x2)', 0)]
    for s, bit in cases:
        b = check(parse(s))
        good = (b & bit) if bit else (b == 0)
        print('detector %-28s fails %-10s expected %-4s %s' % (s, names(b), names(bit) if bit else '-',
                                                             'ok' if good else 'FAIL'))
        ok &= bool(good)
    # 2. moves: inverse moves against forward moves on a small closure
    for K, N in ((3, 9), (4, 9)):
        seen, _, _ = fwd(K, N, quiet=True)
        e1 = e2 = n1 = n2 = 0
        for u in seen:
            if check(u) & LAWH:
                continue
            for v, _ in head_succ(u, N):
                if size(v) > N:
                    continue
                n1 += 1
                if u not in head_pred(v, K):
                    e1 += 1
            for p in head_pred(u, K):
                n2 += 1
                if u not in [v for v, _ in head_succ(p, size(u))]:
                    e2 += 1
        print('moves K=%d N=%d: %d forward edges, %d without inverse; %d inverse edges, %d not forward' % (
            K, N, n1, e1, n2, e2))
        ok &= e1 == 0 and e2 == 0 and n1 > 0
    # 3. regression against the independent implementation of the notes (lm_reach.py), size <= 13
    for K, want in ((2, 46037), (3, 16865), (4, 6099)):
        seen, fails, _ = fwd(K, 13, quiet=True)
        lawh = sum(fails.get(nm, 0) for nm in ('CP', 'W', 'NOB', 'DOM'))
        print('regression K=%d N=13: %d reachable frames (expected %d), Law H failures %d' % (
            K, len(seen), want, lawh))
        ok &= len(seen) == want and lawh == 0
    # 4. positive control: if x1 may open too, W fails (the L1 counterexample, shifted into O)
    seen, fails, wit = fwd(3, 11, rule='any', quiet=True)
    print('control rule=any K=3 N=11: %d frames, W failures %d, smallest %s' % (
        len(seen), fails.get('W', 0), show(wit['W']) if 'W' in wit else '-'))
    ok &= fails.get('W', 0) > 0
    print('SELFTEST %s' % ('PASS' if ok else 'FAIL'))
    return ok


BOUNDS = [(K, 16) for K in range(2, 16)] + [(K, 17) for K in range(3, 17)]

if __name__ == '__main__':
    a = sys.argv[1:] or ['all']
    if a[0] == 'selftest':
        sys.exit(0 if selftest() else 1)
    elif a[0] == 'lawh':
        _, f, _ = fwd(int(a[1]), int(a[2]), a[3] if len(a) > 3 else 'nonleast')
        sys.exit(1 if any(f.get(nm, 0) for nm in ('CP', 'W', 'NOB', 'DOM')) else 0)
    elif a[0] == 'l1':
        sys.exit(0 if l1() else 1)
    elif a[0] == 'eden':
        sys.exit(0 if eden() else 1)
    elif a[0] == 'all':
        t0 = time.time()
        ok = selftest() and l1() and eden()
        for K, N in BOUNDS:
            _, f, _ = fwd(K, N)
            ok &= not any(f.get(nm, 0) for nm in ('CP', 'W', 'NOB', 'DOM'))
        print('ALL %s, %.0f s' % ('PASS' if ok else 'FAIL', time.time() - t0))
        sys.exit(0 if ok else 1)
