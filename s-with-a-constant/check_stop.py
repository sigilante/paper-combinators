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


SS = (S, S); SSS = ap(S, S, S); O = ap(SSS, SSS, SSS); L = lambda c, N: (S, ((S, (SS, c)), N)); beta = (S, ap(S, SS, S)); W = (S, (S, ap(S, (S, SS), S)))


def num(cs, P):
    for c in reversed(cs): P = L(c, P)
    return P


check('O has an endless run (cap)', run(O) is None)
A = lambda k: (num([S] * k, 'k'), S); B = lambda l: (num([S] * l, O), S)
check('race: k at the head at step 8k iff k <= l, k, l <= 20', all(run((A(k), B(l))) == ((8 * k, 'k') if k <= l else None) for k in range(21) for l in range(21)))
check('chain: stops iff k + m <= l, k, m <= 6, l <= 14', all((run(ap(num([S] * k, (S, A(m))), S, B(l))) is not None) == (k + m <= l) for k in range(7) for m in range(7) for l in range(15)))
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
x = lambda n: num([O] * n, (S, (beta, 'k')))
check('a number against its own copy: k at step 8n + 25, n <= 20', all(run(ap(x(n), S, (x(n), S))) == (8 * n + 25, 'k') for n in range(21)))
check('two different numbers, the smaller in front: no stop, i < j <= 8', all(run(ap(x(i), S, (x(j), S))) is None for j in range(9) for i in range(j)))
y = SSS; ok = True
for n in range(16): ok &= run(ap(y, 'k', S), 10 ** 6) == (7 * 2 ** n - 5, 'k'); y = (SSS, (S, y))
check('one rule, exponential time: k at step 7 * 2^n - 5, n <= 15', ok)
print('all checks: %s' % ('PASS' if not fails else 'FAIL ' + str(fails)))
