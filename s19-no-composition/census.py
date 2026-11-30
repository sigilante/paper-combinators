"""S19 census: which of I, B, C, T a small closed S-term realizes up to tail junk.

Usage:  python3 -I census.py [MAXSIZE] [CAP]      (defaults 11 and 300)

For every closed S-term t of size (number of S's) at most MAXSIZE and every n = 1..6, the script
head-reduces t v1 ... vn for at most CAP head steps.  If it reaches a head normal form h F1 ... Fs
(h a variable), it records, for each X among I, B, C, T of arity k <= n and m = n - k spare
arguments, whether the hnf has the form X<x> w1 ... wm J1 ... Jr (r >= 0), with x = v1..vk and
w = v(k+1)..vn.  Every target item has at most two leaves, a step never lowers the leaf count and
never creates or deletes a variable, and the items of a variable-headed term reduce independently, so
"Fi reduces to the target item" is literal equality; by standardization a term reduces to a
variable-headed term iff its head run reaches one.  So a term that reaches an hnf within CAP steps is
decided exactly; the others are counted as censored.

It also checks, as assertions: the three realizers of I quoted in the paper, by their exact head
runs; and the detector on hand-written positive controls for B, C and T.

Scope: D1 (tail junk) only, sizes <= MAXSIZE, m <= 6 - k, a head-step cap.  The paper's negative
results for B, C and T are proved (and mechanized); here they serve only as a control.
"""
import sys
import time

S = 'S'


def var(i):
    return ('v', i)


def isvar(u):
    return isinstance(u, tuple) and len(u) == 2 and u[0] == 'v'


def app(*xs):
    u = xs[0]
    for x in xs[1:]:
        u = (u, x)
    return u


def unwind(u):
    """Return (head, list of items)."""
    items = []
    while not (u == S or isvar(u)):
        u, a = u
        items.append(a)
    items.reverse()
    return u, items


def head_run(u, cap):
    """Head-reduce u; return (steps, head, items) at an hnf, or None if cap is reached."""
    h, items = unwind(u)
    steps = 0
    while h == S and len(items) >= 3:
        if steps == cap:
            return None
        a, b, c = items[0], items[1], items[2]
        h2, a_items = unwind(a)
        items = a_items + [c, (b, c)] + items[3:]
        h = h2
        steps += 1
    return steps, h, items


def terms(n, memo={}):
    if n in memo:
        return memo[n]
    if n == 1:
        out = [S]
    else:
        out = []
        for k in range(1, n):
            for f in terms(k):
                for a in terms(n - k):
                    out.append((f, a))
    memo[n] = out
    return out


def show(u):
    if u == S:
        return 'S'
    if isvar(u):
        return 'xyzwpqrs'[u[1]] if u[1] < 8 else 'v%d' % u[1]
    f, a = u
    sa = show(a)
    if not (a == S or isvar(a)):
        sa = '(' + sa + ')'
    return show(f) + ' ' + sa


# Targets: X -> (arity k, head variable index, list of target items over x1..xk)
X0, X1, X2 = var(0), var(1), var(2)
TARGETS = {
    'I': (1, 0, []),
    'B': (3, 0, [(X1, X2)]),
    'C': (3, 0, [X2, X1]),
    'T': (2, 1, [X0]),
}


def realizes(X, n, hnf):
    """hnf = (head, items) of t v0..v(n-1); does it read X<x> w1..wm J..., m = n - k?"""
    k, hv, its = TARGETS[X]
    if k > n:
        return False
    h, items = hnf
    want = its + [var(i) for i in range(k, n)]
    return h == var(hv) and len(items) >= len(want) and items[:len(want)] == want


def check_witnesses():
    x, w1, w2 = var(0), var(1), var(2)
    SS = (S, S)
    SSS = (SS, S)
    cases = [
        # (t, n, expected hnf as a term, expected head steps)
        (app(S, SSS, S), 1, app(x, (S, x), app(S, x, (S, x))), 3),
        (SSS, 2, app(x, w1, app(S, x, w1)), 2),
        ((S, SS), 3, app(x, w1, w2, app(w1, (x, w1), w2)), 3),
    ]
    for t, n, want, nsteps in cases:
        r = head_run(app(t, *[var(i) for i in range(n)]), 50)
        assert r is not None
        steps, h, items = r
        assert app(h, *items) == want, (show(t), show(app(h, *items)))
        assert steps == nsteps, (show(t), steps)
        assert realizes('I', n, (h, items))
        print('witness  %-10s m=%d  ->  %s   (%d head steps)' % (show(t), n - 1, show(want), steps))


def check_controls():
    x, y, z, w = var(0), var(1), var(2), var(3)
    J = app(S, x, y)
    assert realizes('B', 4, (x, [(y, z), w, J]))
    assert realizes('C', 3, (x, [z, y, J]))
    assert realizes('T', 2, (y, [x]))
    assert not realizes('C', 3, (x, [y, z, J]))
    assert not realizes('B', 3, (x, [y, z]))
    assert not realizes('I', 2, (x, [J]))
    print('controls ok')


def main():
    maxsize = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    t0 = time.time()
    check_witnesses()
    check_controls()
    NMAX = 6
    found = {(X, n - TARGETS[X][0]): [] for X in TARGETS for n in range(1, NMAX + 1)
             if TARGETS[X][0] <= n}
    censored = [0] * (NMAX + 1)
    total = 0
    for size in range(1, maxsize + 1):
        for t in terms(size):
            total += 1
            for n in range(1, NMAX + 1):
                r = head_run(app(t, *[var(i) for i in range(n)]), cap)
                if r is None:
                    censored[n] += 1
                    continue
                _, h, items = r
                for X in TARGETS:
                    if realizes(X, n, (h, items)):
                        found[(X, n - TARGETS[X][0])].append(t)
    print('sizes 1..%d: %d closed S-terms; head-step cap %d' % (maxsize, total, cap))
    for n in range(1, NMAX + 1):
        print('  n=%d variables: %d terms censored (no hnf within the cap)' % (n, censored[n]))
    for (X, m) in sorted(found):
        ts = found[(X, m)]
        ex = ', '.join(show(t) for t in sorted(ts, key=lambda u: (len(show(u)), show(u)))[:3])
        print('  %s at m=%d: %d realizers%s' % (X, m, len(ts), ('; e.g. ' + ex) if ts else ''))
    for X in 'BCT':
        assert all(not found[(X, m)] for (Y, m) in found if Y == X), X
    print('B, C, T: no realizer among decided terms (as Corollaries 7 and 10 of the paper require)')
    print('time %.1f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
