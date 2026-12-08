"""Checks for the draft "Adding One Counter to Another in Pure S".  Plain Python 3, standard library only.
    python3 -I check_transfer.py        last line: all checks: PASS
Terms: an atom (a string; only 'S' has a rule) or a pair (function, argument).  Every step count is exact.  A rule checked with atoms for its variables holds for all terms in their places, because no atom comes to the head before the end.
The runs of the machine start from one term.  The script starts, plants and stops nothing after that.  A mark at the head is replaced by its program and noted; this takes no step."""
S = 'S'; CAP = 10 ** 6; fails = []


def ap(*t):
    r = t[0]
    for u in t[1:]: r = (r, u)
    return r


def run(t, cap=CAP, marks=None, seen=None, stop=None):
    """head steps until the head is an atom other than S, or fewer than three arguments follow, or `stop` steps.  Returns head, steps, arguments"""
    st = []; n = 0
    while True:
        while type(t) is tuple: st.append(t[1]); t = t[0]
        if n == stop: return t, n, st[::-1]
        if marks and t in marks: seen.append((t, n, st[::-1][:2])); t = marks[t]; continue
        if t != S or len(st) < 3: return t, n, st[::-1]
        if n >= cap: return None, n, []
        x, y, z = st.pop(), st.pop(), st.pop(); st.append((y, z)); st.append(z); t = x; n += 1


def check(name, ok):
    print('%-118s %s' % (name, 'ok' if ok else 'FAIL'))
    if not ok: fails.append(name)


ANY = object()


def fits(p, t):
    """t is p, with any term for ANY"""
    return p is ANY or p == t or type(p) is tuple and type(t) is tuple and fits(p[0], t[0]) and fits(p[1], t[1])


def rule(name, left, n, right):
    """left r => right .. in exactly n steps, literally, with any further arguments"""
    h, k, a = run(ap(left, 'r'), stop=n); hh, b = right, []
    while type(hh) is tuple: b.append(hh[1]); hh = hh[0]
    b.reverse(); check('rule %-5s %3d steps' % (name, n), h == hh and k == n and len(a) >= len(b) and all(fits(x, y) for x, y in zip(b, a)))


def size(t, memo=None):
    if type(t) is not tuple: return 1
    memo = {} if memo is None else memo
    if id(t) not in memo: memo[id(t)] = size(t[0], memo) + size(t[1], memo)
    return memo[id(t)]


SS = (S, S); T = (S, (S, SS)); g = (T, S); J = lambda c: (S, (SS, c)); U = lambda A, M: ap(S, (S, M), A); nu = lambda u: (SS, u); sg = lambda w: (S, (T, w)); pair = lambda Y, Z: ap(S, (T, Y), Z); hold = lambda P, q: ap(SS, P, (SS, q))
F = U(S, U(T, ap(S, U(SS, SS), S))); phi = lambda y: (S, (S, (T, (S, (T, y))))); mu = lambda y: ap(S, (S, F), J(phi(y))); beta = lambda C: U(J(C), (J(S), SS)); omega = lambda X, y: U(J(X), U(ap(S, S, S), y))
rho = lambda Q, h: (T, (S, ap(S, (T, S), ap(SS, Q, (T, h))))); Lam = lambda Q: U(T, U((SS, Q), U((S, (T, S)), U(S, ap(S, (T, S), T))))); Sig = lambda P: U(SS, U((SS, P), U(T, ap(S, g, S))))
L = U(S, U(T, U(S, U((S, (S, g)), ap(S, (S, g), SS))))); m_ = lambda q: (SS, ap(S, (S, g), (S, (T, (S, q))))); x_ = lambda q: ap(S, (T, (S, q)), (S, m_(q))); l1 = lambda q: ap(S, x_(q), ap(S, q, ap(S, m_(q), (S, x_(q))))); l2 = lambda q, n: ap(S, m_(q), n); packet = lambda q, n: (S, ap(S, (T, (S, q)), n))
eps = (S, (SS, (S, SS))); round_ = lambda M: Lam((S, (S, M))); base = lambda K: ap(S, g, sg(K)); C = base(round_(U(eps, L))); C0 = base(round_(L)); P = (S, g); D = lambda p: (S, ap(S, (SS, g), sg(ap(SS, p, (T, SS))))); X = lambda d: (S, Sig(d)); eta = lambda p, z: sg(hold(D(p), z))
rest = lambda y, V, n: pair(y, (n, (V, n))); join = lambda h, Q: ap(T, h, (S, rest('y', rho(Q, h), nu('u'))))


def it(f, n, y):
    for _ in range(n): y = f(y)
    return y


def start(a, b, c, d, e='o'): return ap(L, pair(it(mu, a, omega(X(d), beta(c))), it(lambda q: (eps, q), b, e)))


def rules():
    n = nu('u'); d = nu((J('C'), 'A')); Q = (S, (S, U(eps, L))); r = rho('Q', 'h'); e = eta('P', 'z'); R = rho(Q, 'h')
    check('rule W     the writer, 2 steps', run(ap(U('A', 'M'), 'x'))[0] == 'M' and run(ap(U('A', 'M'), 'x'))[1:] == (2, [('A', 'x'), ('x', ('A', 'x'))]))
    rule('V1', ap(r, 'a', 'b'), 4, 'a'); rule('V2', ap(l1('q'), 'a', 'b'), 6, 'a'); rule('V3', ap(l2('q', 'c'), 'a', 'b'), 3, 'a')
    rule('L1', (Lam('Q'), 'h'), 38, ('h', r)); rule('L2', (L, 'q'), 40, ('q', l1('q'))); rule('L3', ap(l1('q'), n, 'x'), 9, ('q', l2('q', n))); rule('L4', ap(l2('q', n), d, 'x'), 43, ap('C', packet('q', d), ANY))
    rule('S1', (mu('y'), 'V'), 46, ('y', ap(S, (J(phi('y')), 'V'), ANY))); rule('S2', ap(S, (J('c'), 'V'), 'a', n), 6, ap('V', n, ap('c', n, ('V', n)))); rule('S3', (omega('X', 'y'), 'V'), 4, ('y', ap(S, S, S, (J('X'), 'V')))); rule('S4', ap(S, S, S, (J('X'), 'V'), n), 7, ap('V', n, ap('X', n, ('V', n)))); rule('S5', (beta('C'), 'A'), 10, ap('A', d, ap('C', d, ('A', d))))
    rule('R1', ap(r, n, ap(phi('y'), n, (r, n))), 75, ap('Q', (T, 'h'), (S, rest('y', r, n)))); rule('R2', ap(r, n, ap('X', n, 'x')), 12, ap('X', n, 'x')); rule('R3', ap((S, (S, 'M')), 'a', 'b'), 2, ('M', ('a', 'b')))
    rule('C1', ap(C, packet('q', 'n'), 'b'), 17, ('q', (round_(U(eps, L)), ap(S, 'q', ANY)))); rule('E1', ap(X('D'), n, 'z'), 35, ('z', sg(hold('D', 'z'))))
    rule('P1', (pair('Y', 'Z'), 'V'), 5, ap('V', ('Y', 'V'), ('Z', 'V'))); rule('P2', (pair('Y', 'Z'), sg('w')), 10, ('Z', sg('w'))); rule('P3', ap(eps, 'q', 'V'), 3, ap('V', ('q', 'V'))); rule('P4', (join('h', 'Q'), 'V'), 5, (rest('y', rho('Q', 'h'), n), 'V'))
    rule('D1', ap(R, n, e), 199, ('h', e)); rule('D2', (join('h', Q), e), 216, ('h', e)); h, k, a = run(ap(eps, 'q', e, 'r')); b = run(ap(P, *a)); check('rule D3     91 steps to P, 37 more from P = S g', (h, k) == ('P', 91) and b[:2] == ('q', 37) and b[2][0] == e)


def ell(j): return 5 if j == 0 else 3


def f_(j, v): return 5 + v if j == 0 else 13 + 2 * v


def isp(q, j, Z):
    """first side of q if q is literally a pair with j units on Z, as in the definition of pairs; None otherwise"""
    if j == 0: return q[0][1][1] if q == pair(q[0][1][1], Z) else None
    if q[0] != eps: return None
    h = q[1][0][1]; y = q[1][1][1][0][1][1]; V = rho((S, (S, U(eps, L))), h); n = q[1][1][1][1][0]
    return y if n[0] == SS and h[0][0] == S and q[1] == ap(T, h, (S, rest(y, V, n))) and isp(h[0][1], j - 1, Z) == mu(y) else None


def machine(Ma, Mb):
    ok = [True] * 8; TRC = []
    for a in range(Ma + 1):
        for b in range(Mb + 1):
            N = 501 + 781 * a + 78 * a * a + 128 * b; h, k, ar = run(start(a, b, C, D(P))); ok[0] &= (h, k) == ('o', N) and ar[0] == eta(P, ar[0][1][1][1][1]); ok[1] &= size(start(a, b, C, D(P))) - 1 == 188 + 33 * a + 6 * b
            s = []; h, k, ar = run(start(a, b, 'c', D('p')), marks={'c': C, 'p': P}, seen=s); w = [x[0] for x in s]; ok[2] &= (h, k) == ('o', N) and w == ['c'] * (a + 1) + ['p'] * (a + b); B = it(lambda q: (eps, q), b, 'o')
            for i in range(a + 1):
                pk = s[i][2][0]; q = pk[1][0][1][1][1]; ok[3] &= pk == packet(q, pk[1][1]) and isp(q, i, B) == it(mu, a - i, omega(X(D('p')), beta('c')))
                x = run(ap(q, 'x', 'r')); ok[4] &= x[:2] == ('x', ell(i)); v = run(ap(q, eta('p', 'z'), 'r'), marks={'p': P}, seen=(u := [])); ok[5] &= v[0] == 'o' and v[2][0] == eta('p', 'z') and len(u) == i + b and v[1] == 10 + 345 * i + 128 * b
            e = []; run(start(a, b, C, 'd'), marks={'d': D(P)}, seen=e); ok[6] &= len(e) == 2 + 4 * a + 2 * b
            e = []; h = run(start(a, b, 'c', D('p')), marks={'c': C0, 'p': P}, seen=e)[0]; ok[7] &= h == 'o' and [x[0] for x in e] == ['c'] * (a + 1) + ['p'] * b
            if (a, b) == (2, 1): TRC = [x[1] for x in s] + [k]
    r = 'a <= %d, b <= %d' % (Ma, Mb)
    check('the closed start comes to o on a visitor eta after exactly 501 + 781 a + 78 a^2 + 128 b steps; ' + r, ok[0]); check('leaves of the start: 188 + 33 a + 6 b besides o; ' + r, ok[1]); check('marked: C a + 1 times, then P a + b times, then o, in the same number of steps; ' + r, ok[2])
    check('call i + 1 of C: a packet with a pair of i units on B, literally, first side mu^(a-i) alpha; ' + r, ok[3]); check('each of these pairs calls a constant x after 5 (i = 0) or 3 steps; ' + r, ok[4]); check('eta on this pair alone: P i + b times, then o, after 10 + 345 i + 128 b steps; ' + r, ok[5])
    check('the text D is called 2 + 4 a + 2 b times; ' + r, ok[6]); check('control, rounds that put no unit on: C a + 1 times, then P b times, then o; ' + r, ok[7]); return TRC


if __name__ == '__main__':
    check('sizes: letter 33, unit 6, loader 30, round program 71, C 82, P 6, D 28, X 50, alpha 71 besides C', (size(mu('y')) - 1, size(eps), size(L), size(round_(U(eps, L))), size(C), size(P), size(D(P)), size(X(D(P))), size(omega(X(D(P)), beta('C'))) - 1) == (33, 6, 30, 71, 82, 6, 28, 50, 71)); rules()
    s = []; run(start(0, 0, 'c', D('p'), S), marks={'c': C, 'p': P}, seen=s, stop=3501); u = [x[1] for x in s if x[1] > 501]; check('an exit that runs on, e = S, a = b = 0: C once up to step 501, no P; then P again, first at step 501 + 108', [x[0] for x in s if x[1] <= 501] == ['c'] and [x[0] for x in s if x[1] > 501][:1] == ['p'] and u[0] == 609)
    check('M(a, b) with exit eps e is M(a, b + 1) with exit e; a, b <= 4', all(start(a, b, C, D(P), (eps, 'o')) == start(a, b + 1, C, D(P)) for a in range(5) for b in range(5)))
    t = machine(8, 5); print('   trace a = 2, b = 1: calls at', t)
    print('all checks: PASS' if not fails else 'FAILED: %s' % fails)
