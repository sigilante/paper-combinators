"""Checks for Sections 10 to 13 of the working document "Computing with S alone".  Plain Python 3, standard library only; no code shared with Lean or the research scripts.
    python3 -I check_rounds.py        last line: all checks: PASS
Terms: 'S', any other string (an opaque symbol, or an address listed in `live`), or a pair (function, argument)."""
import itertools, random
S = 'S'; fails = []


def ap(*t):
    r = t[0]
    for u in t[1:]: r = (r, u)
    return r


SS = (S, S); k = (S, SS); b = (S, ap(S, SS, S)); E = lambda g: (S, ap(S, k, g)); W = (S, E(S)); J = lambda c: (S, (SS, c)); XS = ap(S, k, S); theta = (SS, SS)


def run(t, args, live={}, stop=None, cap=200000):
    """head run; stop(address, steps, stack) may end it at a live address; otherwise it ends at an opaque head"""
    st = list(reversed(args)); n = 0
    while True:
        while type(t) is tuple: st.append(t[1]); t = t[0]
        if t in live:
            if stop and stop(t, n, st): return t, n, st[::-1]
            t = live[t]; continue
        if t != S: return t, n, st[::-1]
        if len(st) < 3 or n >= cap: return 'stopped' if n < cap else 'cap', n, st[::-1]
        x, y, z = st.pop(), st.pop(), st.pop(); st.append((y, z)); st.append(z); t = x; n += 1


def tape(cells, end, name):
    """live table: name0, name1, .. are the addresses"""
    a = [name + str(i) for i in range(len(cells))] + [end]; return {a[i]: (c, a[i + 1]) for i, c in enumerate(cells)}


def check(name, ok):
    print('%-104s %s' % (name, 'ok' if ok else 'FAIL'))
    if not ok: fails.append(name)


# transfer loop
ok = True
for m in range(16):
    M = [(S, 'a')]
    for _ in range(m): M.append((S, ap(SS, 'P', M[-1])))
    R = 'A'
    for i in range(m, -1, -1): R = ap('P', M[i], R)
    h, n, st = run(ap(SS, 'P'), [M[m], 'A', 'r']); ok &= (h, n) == ('a', 3 * (m + 1)) and st[0] == R
    tops = []; h, n, st = run(R, ['r'], {'P': (S, (b, 'E'))}, lambda t, n, s: tops.append(s[-1])); ok &= (h, n) == ('A', 6 * (m + 1)) and tops == M
check('transfer loop: 3(m+1) steps, the result, and its m+1 calls, m <= 15', ok)
# successor
ok = True
for n in range(9):
    L = tape([XS, b] + [W, SS, S, b] * n, 'q', 't'); h, s, st = run('t0', ['x', 'r'], L); N = (S, 't1')
    for i in range(n): N = (S, ('t%d' % (3 + 4 * i), N))
    ok &= (h, s) == ('q', 15 + n * (9 * n + 26)) and st[0] == N
check('successor: the tape makes the number n after 15 + n(9n+26) steps, n <= 8', ok)
# stack of addresses: random programs on opaque addresses, against the model
TEST = (S, (S, b)); DEC = (S, ap(S, SS, S, S, S)); INC = lambda F: ap(W, ap(SS, (S, (SS, F)))); rnd = random.Random(2); ok = True
for _ in range(150):
    x = (S, (b, 'Z')); stk = ['Z']
    for i in range(12):
        op = rnd.choice('IIDT')
        if op == 'I': F = 'F%d' % i; stk.append(F); h, _n, st = run(INC(F), [x, 'r1', 'r2'])
        elif op == 'T': h, _n, st = run(TEST, ['P', x, 'r1', 'r2'])
        else:
            if len(stk) > 1: stk.pop()
            h, _n, st = run(DEC, ['P', x, 'r1', 'r2'])
        ok &= h == stk[-1]; x = st[0]
check('push, look, pop: 150 random sequences of 12, every address as in the model', ok)
# count on a fixed tape
ok = True
for c in (S, 'c'):
    WJ = (S, E(J(c))); L = tape([WJ, S, WJ, S, SS, J(c), S, J(c)], 'q', 't'); V = [(J(c), ('t1', 'x'))]; arr = []
    run('t0', ['x', 'r'], L, lambda t, n, s: t == 't2' and (arr.append((n, s[-1], s[-2])) or len(arr) == 16))
    for i, (n, top, sec) in enumerate(arr): ok &= n == 7 + i * (6 * i + 13) and top == V[-1] and sec == ('x', top); V.append((J(c), ('t3', V[-1])))
    for i in range(16): h, n, st = run('t5', [V[i], 'r'], L); ok &= (h, n) == ('q', 14 * i + 30)
check('count on a fixed tape: 7 + n(6n+13) steps, and down in 14n + 30, n <= 15, c = S and opaque', ok)
# a number on its successor
ok = True
for c in (S, 'c'):
    for i in range(3):
        g = ap(S, k, J(c))
        for _ in range(i): g = ap(S, (S, g), J(c))
        st = [S, g]; t = g; n = 0; seen = 0; N = g; ga = []; u = g
        while type(u) is tuple: ga.append(u[1]); u = u[0]
        while seen < 12:
            while type(t) is tuple: st.append(t[1]); t = t[0]
            if st[-len(ga):] == ga and st[-len(ga) - 1] == N:
                ok &= n == seen * (3 * (i + 1) * seen + 5 * i + 1); seen += 1
                for _ in range(i + 1): N = (J(c), N)
            x, y, z = st.pop(), st.pop(), st.pop(); st.append((y, z)); st.append(z); t = x; n += 1
check('g g S: J^((i+1)n)(g) on top at the stated steps, n <= 11, i <= 2', ok)
check('g g S has 17 leaves for c = S', str(ap(ap(S, k, J(S)), ap(S, k, J(S)), S)).count("'S'") == 17)
# races
La = lambda c, N: (S, (J(c), N))
def num(c, a, P):
    for _ in range(a): P = La(c, P)
    return P


ok = True
for a, l in itertools.product(range(13), repeat=2):
    h, n, st = run(num('c', a, 'u'), ['B', (num('d', l, 'z'), 'Y')]); ok &= (h, n) == (('u', 8 * a) if a <= l else ('z', 8 * l + 4))
check('race of sizes a, l <= 12', ok)
h, n, st = run('i0', ['N', 'r'], tape([W, S, SS], 'q', 'i')); ok = (h, n) == ('q', 13) and st[0] == (S, ('i1', 'N'))      # i1 is the address S (S S q) = J_q
for m in range(1, 9): h, n, st = run('i0', [num('c', m, (S, 'u')), 'r'], tape([J(SS), S], 'q', 'i')); ok &= (h, n) == ('q', 10) and st[0][0] == num('c', m - 1, (S, 'u'))
for m in range(1, 16):
    c = [0]; h, n, st = run('d0', [num('d0', m, (S, 'u')), 'r'], tape([J(SS), S, W, SS], 'q', 'd'), lambda t, n, s: c.__setitem__(0, c[0] + (t == 'd0'))); ok &= (h, n, c[0]) == ('u', 32 * m - 13, m)
check('add one in 13 steps, take one off in 10, the returning round in 32m - 13', ok)
C0 = (S, (J(S), SS)); EC = E(C0); L = tape([J((S, (S, 'r'))), S, J(S)], 'next', 'u')
check('branch by parity, 1 <= m <= 24', all(run(num(EC, m, (S, 'u0')), ['a', (C0, 'h'), 'r1', 'r2', 'r3'], L)[0] == ('r' if m % 2 else 'next') for m in range(1, 25)))
# selectors and the slot law
check('S and S S select the first and the second of two entries', run(S, ['a', 'b', 'r'])[:2] == ('a', 1) and run(SS, ['a', 'b', 'r'])[:2] == ('b', 2))


def closed(n, memo={1: [S]}):
    if n not in memo: memo[n] = [(f, x) for i in range(1, n) for f in closed(i) for x in closed(n - i)]
    return memo[n]


def taken(g, c, N, cap=400):
    """first step after the state (eq:race) at which the marked slot entry is used"""
    M = ('B', g); t = g; st = ['r2', 'r1', M, ap(c, g, (N, g)), (N, g)]; n = 0
    while n < cap:
        while type(t) is tuple: st.append(t[1]); t = t[0]
        if t != S or len(st) < 3: return None
        x, y, z = st.pop(), st.pop(), st.pop(); n += 1
        if M is x or M is y or M is z: return n
        st.append((y, z)); st.append(z); t = x
    return None


ok = True; cnt = 0
for g in [g for n in range(1, 6) for g in closed(n)]:
    s = 1; u = g
    while type(u) is tuple and u[0] == S: u = u[1]; s += 1
    for c, N in itertools.product([x for n in range(1, 4) for x in closed(n)], [x for n in range(1, 5) for x in closed(n)]): ok &= taken(g, c, N) == (s if u == S else None); cnt += 1
check('slot law: %d cases, taken only by towers, after as many steps as leaves (cap 400)' % cnt, ok)
# only the difference matters
ok = True; D = {}; small = [x for n in range(1, 6) for x in closed(n)] + ['m']
for _ in range(60):
    c, u, z = rnd.choice(small), (rnd.choice(small), 'm'), (rnd.choice(small), 'm'); t = lambda a, l: run(ap(S, theta, num(c, l, (S, z)), num(c, a, (S, u))), ['r1', 'r2'], cap=1500)[0] == 'm'
    ok &= all(len({t(a, a + d) for a in (2, 3, 4)}) == 1 for d in range(4)) and all(len({t(l + d, l) for l in (1, 2, 3)}) == 1 for d in range(1, 4))
check('two numbers written once: only the difference matters, 60 random c, u, z (cap 1500)', ok)
# data in the base
ok = True; L = {**tape([S, W, SS], 'p', 'c'), **tape([W, SS], 'p0', 'u')}; L2 = {**L, **tape([S, SS, S], 'next', 't')}
for a, l in itertools.product(range(15), repeat=2):
    C = num('c0', a, (S, 'u0')); V = num('c0', l, (S, ('t', C))); h, n, st = run(C, ['B', (V, 'Y'), 'r1', 'r2'], L); ok &= (h, n) == ('t', 8 * l + 5 if a > l else 8 * a + 10 + 20 * (l - a)) and st[0] == C
    if a < 10 and l < 10: V = num('c0', l, (S, ('t0', C))); h, n, st = run(C, ['B', (V, 'Y'), 'r1', 'r2'], L2, cap=5000); ok &= (h == 'next') == (a <= l) and (a > l or st[0][0] == C)
check('data in the base: C comes back whole, a, l <= 14; three cells split the cases, a, l <= 9', ok)
print('all checks: %s' % ('PASS' if not fails else 'FAIL ' + str(fails)))
