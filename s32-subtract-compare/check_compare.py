"""Checks for the draft "Subtract and Compare in Pure S" (S32, EMBARGOED).  Plain Python 3, standard library only.
    python3 -I check_compare.py        last line: all checks: PASS
Terms: an atom (a string; only 'S' has a rule) or a pair (function, argument).  Every step count is exact.  A rule checked with
atoms for its variables holds for all terms in their places, because no atom comes to the head before the end.
The runs of the theorem start from one term.  The script starts, plants and stops nothing after that.

REGISTERED BEFORE THE FIRST RUN (2026-12-09).  Expected, from the Lean module Ski/Subtract.lean (pure-s-launch @ f28f833):
  R  rules: (W) writer 2;  (A1) mu y V => y (S (J_{phi_y} V) *) 46;  (A2) S (J_c V) x <u> => V <u> (c <u> (V <u>)) 6;
     (A3) beta G => G <J_C G> (C <J_C G> (G <J_C G>)) 10;  (H1) [Y|X] V => V (Y V) (X V) 5;  (H2) S N n V => N V (n V) 1;
     (B1) Lambda_P h => h (r_P h) 33;  (B2) r_P h x y => x 4;  (B3) r_{pi_q} h <u> (phi_y <u> (r <u>)) => q (S R (S q (S R))) 81,
     R = [y | <u> (r <u>)];  (B4) r <u> (C <u> (r <u>)) => C <u> (r <u>) 12;  (P) put M q => M (nu q) 10, five arguments more;
     (P') pmu M y => M (mu y) 16.
  L1 mu^k beta V => V <u> (c <u> (V <u>)) in 10 + 52 k, c = C for k = 0, phi_{mu^(k-1) beta} for k >= 1; k <= 10.
  L2 nu q on a store of k + 1 letters: q on S [mu^k beta | X] n in 124 + 52 (k + 1) (bare store) or 134 + 52 (k + 1)
     (store S [mu^(k+1) beta | X] n); k <= 10.   L3 Lambda_P on beta: C after 55; on S [beta | X] n: after 65.
  T  for a, b <= 12, with atoms M, C, e:  nu^b M (mu^a beta_{e,C}):  b <= a: M at the head after st(a - b, b) steps,
     st(d, b) = 26 b^2 + 160 b + 52 d b - 10 for b >= 1, 0 for b = 0;  its first argument is mu^a beta literally (b = 0) or
     S [mu^(a-b) beta | X] n (b >= 1).  a < b: C after se(a) = 26 a^2 + 160 a + 55, first argument S S u, second argument
     r_{pi_q}(N) (S S u) with q = nu^(b-a-1) M, N = beta (a = 0) or S [beta | X] n (a >= 1).  The other atom never comes first.
  V  Lean's st_values, se_values: st = 0, 0, 176, 280, 414, 1172; se = 55, 241, 479, 769.
  F  for a, b <= 5, base parameter e = S: the run with S-terms M, C (two choices) is, step by step up to the call, the run with
     atoms K, I put back; before the call the head of the marked run is S.
  P2 puts: b nested writers on nu^c M give M' (nu^(c+b) M) in 10 b steps, with 5 b arguments more; b, c <= 4.
  Z  sizes: nu q = 36 + |q|, mu y = 33 + |y|, beta_{e,C} = 10 + |e| + |C|, put M = 46 + |M|, pmu M = 49 + |M|, Lambda_P = 26 + |P|
     (by hand);  the start nu^b M (mu^a beta) has 13 + 36 b + 33 a leaves with atoms M, C, e.
  Z2 the store handed to M for a = 6, b = 1 (marks as atoms) has 7805198 leaves as a tree (Lean header, "tested, not proved").
  CONTROL: with LQ-letters (FirstReader) in place of nu, a letter costs 6 steps less: 118 in place of 124 on mu^1 beta.

AFTER THE FIRST RUN (2026-12-09), recorded, not hidden:
  - CONTROL: the registered "118 in place of 124" was my arithmetic error: 118 and 124 are the constant parts of the Lean
    formulas (FirstReader.pop, Subtract.nu_pop); on mu^1 beta the store adds 52, so 170 and 176.  The difference, 6, held.
    The check now tests 170 and 176.
  - T failed at (0, 1) by a bug of this script (it took the program of the reader from the wrong subterm), not of the theorem;
    the head and the number of steps were right.  Fixed.
  - F was killed by the memory guard (all interned nodes of all runs were kept).  The table is now cleared for each pair.
  - Second run: T failed again at (0, 1), by a second bug of the same check (it compared the head of a subterm where it
    meant the subterm); the reader is now compared whole.  Z failed because the code still compared Lambda_P with 26, a
    leftover of my wrong hand count 25 + |P|, corrected to 26 + |P| in this docstring before the first run (so 27 for an atom P).
"""
S = 'S'; CAP = 10 ** 6; fails = []


def ap(*t):
    r = t[0]
    for u in t[1:]: r = (r, u)
    return r


def run(t, cap=CAP, stop=None):
    """head steps until the head is an atom other than S, or fewer than three arguments follow, or `stop` steps.  Returns head, steps, arguments"""
    st = []; n = 0
    while True:
        while type(t) is tuple: st.append(t[1]); t = t[0]
        if n == stop: return t, n, st[::-1]
        if t != S or len(st) < 3: return t, n, st[::-1]
        if n >= cap: return None, n, []
        x, y, z = st.pop(), st.pop(), st.pop(); st.append((y, z)); st.append(z); t = x; n += 1


def check(name, ok):
    print('%-122s %s' % (name, 'ok' if ok else 'FAIL'), flush=True)
    if not ok: fails.append(name)


ANY = object()


def fits(p, t):
    return p is ANY or p == t or type(p) is tuple and type(t) is tuple and fits(p[0], t[0]) and fits(p[1], t[1])


def rule(name, left, n, right):
    """left r => right .. in exactly n steps, literally, with any further arguments"""
    h, k, a = run(ap(left, 'r'), stop=n); hh, b = right, []
    while type(hh) is tuple: b.append(hh[1]); hh = hh[0]
    b.reverse(); ok = h == hh and k == n and len(a) >= len(b) and all(fits(x, y) for x, y in zip(b, a))
    check('rule %-4s %3d steps' % (name, n), ok); return a


def size(t, memo=None):
    if type(t) is not tuple: return 1
    memo = {} if memo is None else memo
    if id(t) not in memo: memo[id(t)] = size(t[0], memo) + size(t[1], memo)
    return memo[id(t)]


def it(f, n, y):
    for _ in range(n): y = f(y)
    return y


# the parts, as in the paper
SS = (S, S); T = (S, (S, SS)); g = (T, S); U = lambda A, M: ap(S, (S, M), A); J = lambda c: (S, (SS, c)); br = lambda u: (SS, u); hold = lambda Y, X: ap(S, (T, Y), X)
F = U(S, U(T, ap(S, U(SS, SS), S))); phi = lambda y: (S, (S, (T, (S, (T, y))))); mu = lambda y: ap(S, (S, F), J(phi(y))); beta = lambda e, C: U(J(C), (J(e), SS))
Phi = U((S, (T, S)), U(S, ap(S, (T, S), T))); Lam = lambda P: U((S, (SS, P)), Phi); rd = lambda P, h: (T, (S, ap(S, (T, S), ap(S, (SS, P), h))))
pi = lambda q: ap(S, (S, (S, (S, g))), (S, q)); nu = lambda q: Lam(pi(q)); put = lambda M: U(S, U((S, (S, (S, (S, g)))), U(SS, U(S, U((S, (S, Phi)), M)))))
pmu = lambda M: U(T, U(S, U(T, U(S, U(S, U(SS, U(S, U((S, (S, F)), M))))))))
LQ = lambda Q: Lam(ap(S, (S, (S, Q)), S))   # FirstReader's letter, for the control only


def st_(d, b): return 0 if b == 0 else 26 * b * b + 160 * b + 52 * d * b - 10


def se_(a): return 26 * a * a + 160 * a + 55


def is_wrapped(N, Y):
    """N = S [Y | X] n for some X, n"""
    return type(N) is tuple and type(N[0]) is tuple and N[0][0] == S and type(N[0][1]) is tuple and type(N[0][1][0]) is tuple and N[0][1][0] == (S, (T, Y))


def rules():
    u = br('u'); r = rd('P', 'h'); rq = rd(pi('q'), 'h')
    check('rule W      the writer, 2 steps', run(ap(U('A', 'M'), 'x')) == ('M', 2, [('A', 'x'), ('x', ('A', 'x'))]))
    rule('A1', (mu('y'), 'V'), 46, ('y', ap(S, (J(phi('y')), 'V'), ANY)))
    rule('A2', ap(S, (J('c'), 'V'), 'x', u), 6, ap('V', u, ap('c', u, ('V', u))))
    d = br((J('C'), 'G')); rule('A3', (beta('e', 'C'), 'G'), 10, ap('G', d, ap('C', d, ('G', d))))
    rule('H1', (hold('Y', 'X'), 'V'), 5, ap('V', ('Y', 'V'), ('X', 'V'))); rule('H2', ap(S, 'N', 'n', 'V'), 1, ap('N', 'V', ('n', 'V')))
    rule('B1', (Lam('P'), 'h'), 33, ('h', r)); rule('B2', ap(r, 'x', 'y'), 4, 'x')
    R = hold('y', (u, (rq, u))); rule('B3', ap(rq, u, ap(phi('y'), u, (rq, u))), 81, ('q', ap(S, R, ap(S, 'q', (S, R)))))
    rule('B4', ap(r, u, ap('C', u, (r, u))), 12, ap('C', u, (r, u)))
    h, k, a = run(ap(put('M'), 'q', 'r')); check('rule P     put M q => M (nu q) in 10 steps, with 5 new arguments before the old one', (h, k) == ('M', 10) and a[0] == nu('q') and len(a) == 7 and a[-1] == 'r')
    h, k, a = run(ap(pmu('M'), 'y', 'r')); check("rule P'    pmu M y => M (mu y) in 16 steps (StackTable.mu_push); %d new arguments" % (len(a) - 2), (h, k) == ('M', 16) and a[0] == mu('y') and a[-1] == 'r')


def lemmas():
    ok1 = ok2 = True
    for k in range(11):
        A = it(mu, k, beta('e', 'C')); h, n, a = run(ap(A, 'V', 'r'))
        c = 'C' if k == 0 else phi(it(mu, k - 1, beta('e', 'C')))
        ok1 = ok1 and h == 'V' and n == 10 + 52 * k and a[0][0] == SS and a[1] == ap(c, a[0], ('V', a[0]))
        for wrapped in (False, True):
            Y = it(mu, k + 1, beta('e', 'C')); N = ap(S, hold(Y, 'X'), 'n') if wrapped else Y
            h, n, a = run(ap(nu('q'), N, 'r')); ok2 = ok2 and h == 'q' and n == (134 if wrapped else 124) + 52 * (k + 1) and is_wrapped(a[0], it(mu, k, beta('e', 'C')))
    check('L1 mu^k beta V => V <u> (c <u> (V <u>)) in 10 + 52 k steps; k <= 10', ok1)
    check('L2 nu q on k + 1 letters: q on S [mu^k beta | X] n, 124 + 52 (k + 1) bare, 134 + 52 (k + 1) wrapped; k <= 10', ok2)
    b0 = beta('e', 'C'); r0 = run(ap(Lam('P'), b0, 'r')); N1 = ap(S, hold(b0, 'X'), 'n'); r1 = run(ap(Lam('P'), N1, 'r'))
    ok3 = r0[:2] == ('C', 55) and r0[2][1] == (rd('P', b0), r0[2][0]) and r1[:2] == ('C', 65) and r1[2][1] == (rd('P', N1), r1[2][0])
    check('L3 Lambda_P on the empty store: C <u> (r_P(N) <u>) after 55 (beta) or 65 (S [beta | X] n)', ok3)
    c = run(ap(LQ('Q'), it(mu, 1, b0), 'r')); n = run(ap(nu('Q'), it(mu, 1, b0), 'r'))
    check('CONTROL: on mu beta, LQ Q calls Q after %d steps, nu Q after %d: 6 more' % (c[1], n[1]), c[0] == 'Q' and n[0] == 'Q' and n[1] - c[1] == 6 and c[1] == 170)


def theorem(top=12):
    ok = True; bad = None; ex = {}
    for a in range(top + 1):
        for b in range(top + 1):
            t = ap(it(nu, b, 'M'), it(mu, a, beta('e', 'C')), 'r'); h, n, args = run(t)
            if b <= a:
                Y = it(mu, a - b, beta('e', 'C'))
                good = h == 'M' and n == st_(a - b, b) and (args[0] == Y if b == 0 else is_wrapped(args[0], Y))
            else:
                good = h == 'C' and n == se_(a) and args[0][0] == SS and type(args[1]) is tuple and args[1][1] == args[0]
                if good:
                    v = args[1][0]; N = v[1][1][1][1]
                    good = v == rd(pi(it(nu, b - a - 1, 'M')), N) and (N == beta('e', 'C') if a == 0 else is_wrapped(N, beta('e', 'C')))
            ok = ok and good; bad = bad or (None if good else (a, b, h, n)); ex[(a, b)] = (h, n)
    check('T  nu^b M (mu^a beta): M after st(a-b, b) on S [mu^(a-b) beta | X] n, or C after se(a) with the reader of nu^(b-a-1) M; a, b <= %d' % top, ok)
    if bad: print('   first failure', bad)
    check('V  st, se agree with Lean st_values, se_values', [st_(0, 0), st_(5, 0), st_(0, 1), st_(2, 1), st_(0, 2), st_(3, 3)] == [0, 0, 176, 280, 414, 1172] and [se_(i) for i in range(4)] == [55, 241, 479, 769])
    return ex


# hash-consed terms, for the step-by-step comparison of a run with its marked run
TAB = {}


def mk(f, x):
    k = (id(f), id(x)); n = TAB.get(k)
    if n is None: n = TAB[k] = (f, x)
    return n


def intern(t, memo):
    if type(t) is not tuple: return t
    if id(t) not in memo: memo[id(t)] = mk(intern(t[0], memo), intern(t[1], memo))
    return memo[id(t)]


def step1(t):
    """one head step on an interned term; None if the head is not S with three arguments"""
    st = []
    while type(t) is tuple: st.append(t[1]); t = t[0]
    if t != S or len(st) < 3: return None
    x, y, z = st.pop(), st.pop(), st.pop(); r = mk(mk(x, z), mk(y, z))
    while st: r = mk(r, st.pop())
    return r


def head(t):
    while type(t) is tuple: t = t[0]
    return t


def first(top=5):
    Ms = [(S, S), ap(S, (S, S), S)]; Cs = [S, (S, (S, S))]; ok = True; bad = None
    for a in range(top + 1):
        for b in range(top + 1):
            TAB.clear(); n = st_(a - b, b) if b <= a else se_(a); im = {}; m = intern(ap(it(nu, b, 'K'), it(mu, a, beta(S, 'I'))), im)
            for M, C in zip(Ms, Cs):
                sub = {}
                def sb(t):
                    if type(t) is not tuple: return {'K': iM, 'I': iC}.get(t, t)
                    if id(t) not in sub: sub[id(t)] = mk(sb(t[0]), sb(t[1]))
                    return sub[id(t)]
                iM = intern(M, {}); iC = intern(C, {}); p = intern(ap(it(nu, b, M), it(mu, a, beta(S, C))), {}); x = m; good = p is sb(x)
                for k in range(n):
                    good = good and head(x) == S; x = step1(x); p = step1(p); good = good and x is not None and p is sb(x)
                    if not good: break
                good = good and head(x) == ('K' if b <= a else 'I'); ok = ok and good; bad = bad or (None if good else (a, b, M, C))
    check('F  for e = S and two pairs of S-terms M, C: every step up to the call is the marked run with M, C for K, I; a, b <= %d' % top, ok)
    if bad: print('   first failure', bad)


def writers():
    ok = True
    for b in range(5):
        for c in range(5):
            W = it(put, b, 'N'); h, n, a = run(ap(W, it(nu, c, 'M'), 'r'))
            ok = ok and h == 'N' and n == 10 * b and a[0] == it(nu, c + b, 'M') and len(a) == 2 + 5 * b
    check("P2 b nested writers on nu^c M: N (nu^(c+b) M) in 10 b steps, 5 b arguments more; b, c <= 4", ok)


def sizes():
    q = 'q'; ok = size(nu(q)) == 37 and size(mu(q)) == 34 and size(beta('e', 'C')) == 12 and size(put('M')) == 47 and size(pmu('M')) == 50 and size(Lam('P')) == 27
    check('Z  leaves: nu q = 36 + |q|, mu y = 33 + |y|, beta = 10 + |e| + |C|, put M = 46 + |M|, pmu M = 49 + |M|, Lambda_P = 26 + |P|', ok)
    ok = all(size(ap(it(nu, b, 'M'), it(mu, a, beta('e', 'C')))) == 13 + 36 * b + 33 * a for a in range(9) for b in range(9))
    check('Z  the start nu^b M (mu^a beta_{e,C}) has 13 + 36 b + 33 a leaves with atoms M, C, e; a, b <= 8', ok)
    h, n, a = run(ap(nu('M'), it(mu, 6, beta('e', 'C')))); z = size(a[0]); zs = size(run(ap(nu('M'), it(mu, 6, beta(S, 'C'))))[2][0])
    print('   store handed to M for a = 6, b = 1: %d leaves (e an atom), %d (e = S); start %d leaves' % (z, zs, size(ap(nu('M'), it(mu, 6, beta('e', 'C'))))))
    check('Z2 the store handed to M for a = 6, b = 1 has 7805198 leaves as a tree', z == 7805198 and zs == 7805198)


rules(); lemmas(); ex = theorem(); first(); writers(); sizes()
print('   examples: a = 4, b = 2: %s;  a = 2, b = 4: %s;  a = b = 0 with nu M as the number: C at %s' % (ex[(4, 2)], ex[(2, 4)], ex[(0, 1)]))
print('   st(a - b, b), a = 0..6, b = 1..a: %s' % [[st_(a - b, b) for b in range(1, a + 1)] for a in range(1, 7)])
print('all checks: %s' % ('PASS' if not fails else 'FAIL: %s' % fails))
