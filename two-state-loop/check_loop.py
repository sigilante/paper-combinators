"""Checks for the draft "A Loop with Two Stores in Pure S".  Plain Python 3, standard library only.
    python3 -I check_loop.py        last line: all checks: PASS
Terms: an atom (a string; only 'S' has a rule) or a pair (function, argument).  Every step count is exact.  A rule checked with atoms for its variables holds for all terms in their places, because no atom comes to the head before the end."""
S = 'S'; CAP = 10 ** 6; fails = []


def ap(*t):
    r = t[0]
    for u in t[1:]: r = (r, u)
    return r


def run(t, cap=CAP, marks=None, seen=None, stop=None):
    """head steps until the head is an atom other than S, or fewer than three arguments, or `stop` steps.  A head in `marks` is replaced by its program and noted in `seen`.  Returns head, steps, arguments"""
    st = []; n = 0
    while True:
        while type(t) is tuple: st.append(t[1]); t = t[0]
        if n == stop: return t, n, st[::-1]
        if marks and t in marks: seen.append((t, n, st[::-1][:2])); t = marks[t]; continue
        if t != S or len(st) < 3: return t, n, st[::-1]
        if n >= cap: return None, n, []
        x, y, z = st.pop(), st.pop(), st.pop(); st.append((y, z)); st.append(z); t = x; n += 1


def rule(name, left, n, right):
    """left r => right .. in exactly n steps: the run of `left` (with an atom r after it) is at `right`, literally, with any further arguments"""
    h, k, a = run(ap(left, 'r'), stop=n); hh, b = right, []
    while type(hh) is tuple: b.append(hh[1]); hh = hh[0]
    b.reverse(); check('rule %-12s %3d steps' % (name, n), h == hh and k == n and len(a) >= len(b) and all(x is None or x == y for x, y in zip(b, a)))


def check(name, ok):
    print('%-92s %s' % (name, 'ok' if ok else 'FAIL'))
    if not ok: fails.append(name)


def size(t): return size(t[0]) + size(t[1]) if type(t) is tuple else 1


SS = (S, S); T = (S, (S, SS)); g = (T, S); J = lambda c: (S, (SS, c)); U = lambda A, M: ap(S, (S, M), A); n = (SS, 'u')
sg = lambda w: (S, (T, w)); F1 = U(S, U(T, ap(S, U(SS, SS), S))); F2 = U(S, U(SS, ap(S, g, (S, (S, g)))))
phi = lambda y: (S, (S, (T, (S, (T, y))))); mu = lambda y: ap(S, (S, F1), J(phi(y))); beta = lambda C: U(J(C), (J(S), SS)); layer = lambda k, A, q: ap(S, (J(k), A), q)
rho = lambda Q, h: (T, (S, ap(S, (T, S), ap(SS, Q, (T, h))))); lam = lambda Q: U(T, U((SS, Q), U((S, (T, S)), U(S, ap(S, (T, S), T)))))
hold = lambda P, q: ap(SS, P, (SS, q)); kap = lambda P: U(SS, U((SS, P), U(T, ap(S, g, S)))); pi = (S, (S, (T, S))); pair = lambda Y, Z: ap(S, (T, Y), Z)
rest = lambda y, V: pair(y, (n, (V, n))); shell = lambda L, h: ap(T, h, (S, rest('y', rho((S, (S, L)), h)))); front = lambda Q: (S, (S, ap(S, ap(S, S, S), sg(Q))))
R1 = U(pi, lam((S, (S, F1)))); R0 = lam((S, (S, kap(R1)))); C2 = front(R0); RO = lam((S, (S, F1))); C = front(RO); CY = (S, kap((S, F2))); bottom = lambda N: ap(S, (S, g), (SS, (S, N))); pack = lambda N: (S, ap(SS, (S, N), n))


def stack(b, m):
    for _ in range(m): b = mu(b)
    return b


def rules():
    r_ = rho('Q', 'h'); a = run(ap(mu('y'), 'A', 'r'), stop=46)
    check('rule %-12s  46 steps' % 'letter', a[0] == 'y' and a[2][0][0] == (S, (J(phi('y')), 'A')))
    rule('layer', (layer('k', 'A', 'q'), n), 6, ap('A', n, ap('k', n, ('A', n)))); u = (J('C'), 'G'); nu = (SS, u); rule('base', (beta('C'), 'G'), 10, ap('G', nu, ap('C', nu, ('G', nu))))
    rule('plain', ap(n, 'p', 'q'), 2, 'p'); rule('reader', ap(r_, 'p', 'q'), 4, 'p'); rule('sigma', ap(sg('w'), 'p', 'q'), 5, 'q')
    rule('start F1', (F1, 'q'), 16, ('q', sg((S, 'q')))); rule('start kappa', (kap('P'), 'q'), 34, ('q', sg(hold('P', 'q')))); rule('start reader', (lam('Q'), 'h'), 38, ('h', r_)); rule('start pi', (U(pi, lam('Q')), (SS, 'q')), 59, ('q', rho('Q', (pi, (SS, 'q'))))); rule('start F2', (F2, 'N'), 15, ('N', bottom('N')))
    rule('read', ap(r_, n, ap(phi('y'), n, (r_, n))), 75, ap('Q', (T, 'h'), (S, rest('y', r_)))); rule('read base', ap(r_, n, ap('C', n, 'X')), 12, ap('C', n, 'X')); s = sg(hold('P', 'h')); rule('read sigma', ap(s, n, ap(phi('y'), n, (s, n))), 32, ap('P', (SS, 'h'), rest('y', s)))
    rule('join', ap((S, (S, 'L')), 'a', 'b'), 2, ('L', ('a', 'b')))
    rule('pair 1', (pair('Y', 'Z'), 'V'), 5, ap('V', ('Y', 'V'), ('Z', 'V'))); rule('pair 2', (pair('Y', 'Z'), sg('w')), 10, ('Z', sg('w')))
    rule('shell to E', (shell('L', 'h'), 'V'), 5, (rest('y', rho((S, (S, 'L')), 'h')), 'V')); h, k, a = run(ap(shell('L', 'h'), 'V', 'r')); check('rule %-12s  10 steps' % 'shell 1', h == 'V' and k == 10 and a[0] == ('y', 'V'))
    for nm, L, x, y in (('F1', F1, 77, 60), ('kappa', kap('P'), 95, 78)): rule('shell 2 ' + nm, (shell(L, 'h'), sg('w')), x, ('h', sg('w'))); rule('back ' + nm, ap(rho((S, (S, L)), 'h'), n, sg('w')), y, ('h', sg('w')))
    v = sg('w'); h, k, a = run(ap(shell('L', 'h'), v, 'r')); c = run(ap(T, 'h', v, sg('v'), 'r')); b = run(ap(rho((S, (S, 'L')), 'h'), n, v, 'r')); check('re-entry: a shell, and a reader alone, call L on T h (sigma w) after %d and %d steps; T h (sigma w) (sigma v) gives sigma w to h after %d' % (k, b[1], c[1]), (h, a[0]) == ('L', ap(T, 'h', v)) == (b[0], b[2][0]) and (c[0], c[2][0]) == ('h', v) and k + c[1] == 61 and b[1] + c[1] == 44)
    rule('pi', ap(pi, (SS, 'q'), sg('w')), 13, ('q', sg('w')))
    h, k, a = run(ap(front('Q'), sg((S, 'q')), 't', 'r')); check('rule %-12s  16 steps' % 'front 0', (h, k) == ('q', 16) and a[0][0] == 'Q' and a[0][1][0] == (S, 'q')); rule('front 1', ap(front('Q'), sg(hold('P', 'q')), 't'), 24, ap('P', (SS, 'q')))
    h, k, a = run(ap(front('Q'), sg(hold((S, F2), 'R')), 't', 'r')); b = run(ap(lam('Z'), *a)); check('rule front end    53 + 82 steps', (h, k, b[0], b[1]) == ('Q', 53, 't', 82))
    rule('end', ap(CY, 'n', 'R'), 35, ('R', sg(hold((S, F2), 'R')))); nu = (SS, (J('C'), 'G')); rule('bottom', ap(bottom('N'), nu), 23, ap('C', (S, ap(SS, (S, 'N'), nu)))); rule('bottom 1st', ap(bottom('N'), 'p', 'q'), 8, 'p'); rule('packet', (pack('N')[1], 'V'), 4, ap('V', ap(S, 'N', n, 'V')))


def opens(h, a, t):
    """does the term with head h and arguments a begin with t?"""
    b = []
    while type(t) is tuple: b.append(t[1]); t = t[0]
    b.reverse(); return h == t and a[:len(b)] == b


def meets(t, goals, cap):
    """the first term in `goals` with which the run of t r begins at some step < cap, and the step"""
    for k in range(cap):
        h, j, a = run((t, 'r'), stop=k)
        if j < k: break
        for x in goals:
            if opens(h, a, x): return x, k
    return None, None


def depth(y):
    """letters of a store, counted from outside: a plain visitor S S b calls b at each letter, and the rest is the second argument"""
    c = 0
    while c < 40:
        h, _, a = run(ap(y, (SS, 'b'), 'r'))
        if h != 'b': return c, h
        c += 1; y = a[1]


def loop(M, K, two):
    """two = False: the loop of the theorem;  two = True: the version with two round programs in turn"""
    ok = [True] * 5; X = C2 if two else C
    for m in range(M + 1):
        for k in range(K + 1):
            D = stack(beta('D'), k + 1); start = lambda c: ap(F1, pair(stack(beta(CY), m), ap(S, c, D))); s = []; h, steps, a = run(start('c'), marks={'c': X}, seen=s); N = a[0][1][0][1][1] if h == 'D' else None
            ok[0] &= h == 'D' and a[0] == (S, ap(SS, (S, N), a[0][1][1])) and N[0] == (S, (T, stack(beta('D'), k))) and depth(N) == (k, 'D')
            ok[1] &= len(s) == m + 2 and (two or steps == 516 + 104 * k + 336 * m + 65 * m * m)
            for i in range(m + 1):
                V, t = s[i][2]; odd = two and i % 2; q = V[1][1][1][1] if odd else V[1][1][1]; ok[2] &= V == (sg(hold(R1, q)) if odd else sg((S, q))) and t == (D, V)
                for W in (rho('X', 'x'), (SS, 'x')): ok[2] &= meets((q, W), [(y, W) for y in STK], 40)[0] == (stack(beta(CY), m - i), W)
                n_ = meets((q, sg('w')), [ap(S, 'c', D, sg('w'))], 4000)[1]; ok[2] &= n_ is not None and (two or n_ == 10 + 78 * i)
            e = []
            if two: run(start(front('0')), marks={'0': lam((S, (S, kap('1')))), '1': R1}, seen=e); w = ''.join(x[0] for x in e); ok[3] &= w == ('01' * (m + 1))[:m + 1] + '0' and (w.count('0'), w.count('1')) == ((m + 2) // 2 + 1, (m + 1) // 2)
            else: run(ap(F1, pair(stack(beta('y'), m), ap(S, X, D))), marks={'y': (S, kap('e')), 'e': (S, F2)}, seen=e); ok[3] &= [x[0] for x in e] == ['y', 'e', 'e']
            ok[4] &= size(start(X)) == (245 if two else 182) + 33 * m + 33 * k + 1
            if not two and (m, k) == (2, 1): TR.extend([(x[1], x[0]) for x in s] + [(steps, 'D')])
    r = 'm <= %d, k <= %d' % (M, K); p = 'two programs: ' if two else 'loop: '
    check(p + 'D gets a packet whose store is S (T y) X, y the stack of k letters literally; ' + r, ok[0]); check(p + 'm + 2 calls' + ('; ' if two else ', D after 516 + 104 k + 336 m + 65 m^2 steps; ') + r, ok[1]); check(p + 'call i + 1: a pair with m - i letters and S C B literally; ' + r, ok[2])
    check(p + ('round programs 0 1 0 .. (m + 1 of them), then 0 once more; ' if two else 'the end program is called once and S F2 in it twice; ') + r, ok[3]); check(p + 'leaves of the start; ' + r, ok[4])


# the race of the last section; EVERY STEP IS STARTED HERE, not by the machine
wt = lambda X, p: ap(S, (T, SS), ap(S, (T, S), ap(SS, (S, (T, X)), (T, p)))); cr = lambda X, p: sg(wt(X, p)); rl = lambda X: U(T, U((SS, (S, (T, X))), U((S, (T, S)), U((S, (T, SS)), U(T, ap(S, g, S)))))); join = lambda L: (S, (S, L)); step1 = lambda X: lam(join(rl(X))); step2 = lambda X: lam(join(step1(X)))
def turned(r): return r[2][0][1][1] if r[0] and r[2] and r[2][0][0] == S and r[2][0][1][0] == SS else None


def in_front(t):
    h, _, a = run(ap(t, rho('Q', 'h'), 'r'))
    if h != 'Q': return 0, h
    c, e = depth((a[1], SS)); return c + 1, e


def race(M):
    ok = on = True
    for N in range(M + 1):
        B = (S, kap((S, rl('EVEN')))); t = (cr('b', stack(beta(B), N + 1)), cr('a', stack(beta('A'), N)))
        for i in range(N // 2): r = run(ap(step2('b'), t, 'r')); ok &= r[0] == 'a' and in_front(turned(r)) == (N - i, 'A'); r = run(ap(step1('a'), turned(r), 'r')); ok &= r[0] == 'b'; t = turned(r)
        r = run(ap(step2('b'), t, 'r')); ok &= (r[0], in_front(turned(r))) == (('a', ((N + 1) // 2, 'A')) if N % 2 else ('EVEN', (N // 2, 'A')))
        if N % 2: r = run(ap(step1('a'), turned(r), 'r')); ok &= r[0] == 'b'; on &= run(ap(step2('b'), turned(r), 'r'))[0] == 'EVEN'
    check('race continued in the same way: odd N also comes to EVEN; N <= %d' % M, on); check('race, every step started by this script: N/2 and EVEN, or (N + 1)/2 and not EVEN; N <= %d' % M, ok)


TR = []
STK = [stack(beta(CY), m) for m in range(10)]
if __name__ == '__main__':
    check('sizes: F1 17, letter 33, loop program 61, with two round programs 124, end program 43', (size(F1), size(mu('y')) - 1, size(C), size(C2), size(CY)) == (17, 33, 61, 124, 43)); rules()
    r_ = rho('Q', 'h'); x = meets(ap(r_, n, ap(phi('y'), n, (r_, n))), [ap(r_, n, (S, rest('y', r_)))], 75)[1]; z = meets(ap(r_, n, ap(phi('y'), n, (r_, n))), [ap(n, (r_, n), (S, rest('y', r_)))], 45)[1]; check('in the rule read the run comes to nu (rho nu) (S E) after %s steps, and to rho nu (S E) after %s' % (z, x), x == 45 and z is not None)
    loop(8, 4, False); check('trace m = 2, k = 1: C at 27, 392, 793, 1157; D at 1552', TR == [(27, 'c'), (392, 'c'), (793, 'c'), (1157, 'c'), (1552, 'D')]); loop(8, 3, True); race(12)
    print('all checks: PASS' if not fails else 'FAILED: %s' % fails)
