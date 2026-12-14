"""Checks for the draft "No finite automaton decides whether head reduction of S with one constant stops".  Plain Python 3, standard library only.
    python3 -I check_stop.py        last line: all checks: PASS
Terms: 'S', 'k' (the constant), or a pair (function, argument).  "Endless" is tested as "no stop within CAP steps"; everything else is exact."""
import random
S = 'S'; CAP = 6000; fails = []


def ap(*t):
    r = t[0]
    for u in t[1:]: r = (r, u)
    return r


def run(t, cap=CAP):
    """(steps, head) when the run stops, or None"""
    st = []; n = 0
    while True:
        while type(t) is tuple: st.append(t[1]); t = t[0]
        if t != S or len(st) < 3: return n, t
        if n >= cap: return None
        x, y, z = st.pop(), st.pop(), st.pop(); st.append((y, z)); st.append(z); t = x; n += 1


def check(name, ok):
    print('%-92s %s' % (name, 'ok' if ok else 'FAIL'))
    if not ok: fails.append(name)


def size(t):
    n = 0; s = [t]
    while s:
        t = s.pop()
        if type(t) is tuple: s += t
        else: n += 1
    return n


def count(t): return count(t[0]) + count(t[1]) if type(t) is tuple else t == 'k'


SS = (S, S); SSS = ap(S, S, S); O = ap(SSS, SSS, SSS); L = lambda c, N: (S, ((S, (SS, c)), N)); beta = (S, ap(S, SS, S)); W = (S, (S, ap(S, (S, SS), S)))


def num(cs, P):
    for c in reversed(cs): P = L(c, P)
    return P


check('Omega has an endless run (cap)', run(O) is None)
A = lambda k: (num([S] * k, 'k'), S); B = lambda l: (num([S] * l, O), S)
check('two chains: k at the head at step 8k iff k <= l, and k occurs once, k, l <= 20', all(count((A(k), B(l))) == 1 for k in (0, 3) for l in (0, 2)) and all(run((A(k), B(l))) == ((8 * k, 'k') if k <= l else None) for k in range(21) for l in range(21)))
check('Lemma 2, different payloads: foot of the first chain at step 8k if k <= l, of the second at 8l + 4 if k > l, k, l <= 12', all(run(ap(num(['c%d' % i for i in range(k)], 'p'), 'b', (num(['d%d' % i for i in range(l)], 'q'), 'x'))) == ((8 * k, 'p') if k <= l else (8 * l + 4, 'q')) for k in range(13) for l in range(13)))
w = (W, (SS, O)); U = lambda k: num([O] * k, (S, w)); T = lambda k, ks: ap(U(k), S, (num([U(i) for i in ks], (S, (beta, 'k'))), S))


def accepts(c, ks):
    for k in ks: c = k if c == 0 else c - 1
    return c == 0


rnd = random.Random(1); ok = True; yes = 0
for _ in range(1500):
    ks = [rnd.randrange(5) for _ in range(rnd.randrange(16))]; k = rnd.randrange(6); r = run(T(k, ks)); a = accepts(k, ks); yes += a; ok &= (r is not None) == a and (r is None or r[1] == 'k')
check('counter law, 1500 random lists (%d accepted)' % yes, ok)
check('division: exact step, or no stop, k <= 6, l <= 30', all(run(T(k, [k] * l)) == ((l // (k + 1) * (8 * k + 20) + 8 * k + 24, 'k') if (l + 1) % (k + 1) == 0 else None) for k in range(7) for l in range(31)))
check('size of T_{k,l}, k <= 5, l <= 12', all(size(T(k, [k] * l)) == 13 * k * l + 13 * k + 23 * l + 28 for k in range(6) for l in range(13)))
# the displayed runs of the counter law, with a symbol o in place of Omega
wo = (W, (SS, 'o')); Uo = lambda k: num(['o'] * k, (S, wo))
check('w x with a link: the payload at the head after 19 steps', run((wo, (L('c', 'N'), 's'))) == (19, 'c'))
check('v x: Omega at the head after 18 steps with a link, 33 without; w y, v [y]: k after 9 + 14', [run(((beta, 'k'), (Uo(m), 's'))) for m in (3, 1, 0)] == [(18, 'o'), (18, 'o'), (33, 'o')] and run((wo, ((S, (beta, 'k')), 's'))) == (23, 'k'))
pat = [0, 1, 4, 5, 9, 16, 17]; ks = [0] * 17
for a, b in zip(pat, pat[1:]): ks[a] = b - a - 1
check('a list that holds the pattern %s' % pat, all((run(T(pat[0], ks[:l])) is not None) == (l in pat) for l in range(18)))
x = lambda n: num([O] * n, (S, (beta, 'k')))
check('a chain against its own copy: k at step 8n + 25, n <= 20', all(run(ap(x(n), S, (x(n), S))) == (8 * n + 25, 'k') for n in range(21)))
check('two different chains, the shorter in front: no stop, i < j <= 8', all(run(ap(x(i), S, (x(j), S))) is None for j in range(9) for i in range(j)))
y = SSS; ok = True
for n in range(16): ok &= run(ap(y, 'k', S), 10 ** 6) == (7 * 2 ** n - 5, 'k'); y = (SSS, (S, y))
check('one rule, exponential time: k at step 7 * 2^n - 5, n <= 15', ok)
th = ap(SS, SS); rep = lambda c, k, P: num([c] * k, P); ok = True; dep = 0; pool = [S, 'k', SS, (S, SS), SSS, O, (S, 'k'), (beta, 'k'), (S, (beta, 'k')), (SS, 'k'), w, (S, w)]
for _ in range(400):
    c, P, Q = (rnd.choice(pool) for _ in range(3)); hit = lambda k, l, r: (lambda z: z is not None and z[1] == 'k')(run(ap(S, th, rep(c, l, Q), rep(c, k, P), *r), 1500)); row = []
    for d in range(-3, 4):
        v = {hit(k, k + d, [rnd.choice(pool) for _ in range(rnd.randrange(4))]) for k in range(2, 6) if k + d >= 1}; ok &= len(v) == 1; row.append(v)
    dep += len({tuple(v) for v in row}) > 1
check('S theta V U: only l - k matters, 400 random c, P, Q (cap 1500; %d depend on l - k)' % dep, ok)
print('all checks: %s' % ('PASS' if not fails else 'FAIL ' + str(fails)))
