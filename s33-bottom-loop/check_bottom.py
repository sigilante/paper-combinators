"""Checks for the draft "Two Loops in Pure S That Find Their Program Again" (S33, EMBARGOED).  Plain Python 3, standard library only.
    python3 -I check_bottom.py        last line: all checks: PASS
Terms: an atom (a string; only 'S' has a rule) or a pair (function, argument).  All terms are hash-consed, so that equal terms are
the same object and comparisons are cheap even when the terms share much.  Every step count is exact.  A rule checked with atoms
for its variables holds for all terms in their places, because no atom comes to the head before the end.
The runs of the theorem start from one term.  The script starts, plants and stops nothing after that; in the marked run it replaces
the mark at the head by the text, which is what a call is.

REGISTERED BEFORE THE FIRST RUN (2026-12-09).  Expected, from the Lean module Ski/PausedCounter.lean (pure-s-launch @ f55667e):
  Parts: T = S (S (S S)), u(P) = T (S P), U_A M = S (S M) A, W = T (S S S), Z = U_S (U_T (u(W))),
         C_0(B) = S S S B,  C_{k+1}(B) = S S S (S C_k(B) V_k),  V_k = S W (u(C_k(B))).
  R  rules: (U) U_A M x => M (A x) (x (A x)) 2;  (F) u(P) a z => a (S P a) z (S P a (a (S P a)) z) 4;  (R) S P a x => P x (a x) 1;
     (W) W H z => H (S S S H) z (S S S H (H (S S S H)) z) 4;  (V) S S S H v => H v (S H v) 2;
     (A) Z C => u(W) (u C) (S C (u C)) (C (S C)) 4.
  P  the round in its parts, any C (atom): Z C =>4 u(W) (u C) ..;  =>4 u(C) V ..;  =>4 V H ..;  ->1 W H ..;  =>4 H (S S S H) ..;
     ->1 C (S S S H) ..;  V = S W (u C), H = S C V.  18 steps in all.
  E  C_k(B) v => B v .. in exactly 2 + 3 k steps, k <= 14 (B, v atoms).
  O  Z C_k(B) => B C_{k+1}(B) .. in exactly 20 + 3 k steps, k <= 14 (B an atom).
  L  marked run of W K d (K the mark, replaced by Z whenever it is at the head), for d = 'd' (an atom), d = S and d = S S:
     the mark is at the head exactly at the steps s_n = 4 + 20 n + 3 n (n - 1) / 2, n = 0..25, and at no other step up to s_25 = 1404;
     at s_n its first argument is C_n(K) literally.  First values 4, 24, 47, 73, 102, 134, 169, 207, 248.  The head is S at all other steps.
  Q  pure run of W Z d, d = S and d = S S: for every step up to s_25 it is the marked run with Z put for K (Lean: loop_same, d over S);
     at step s_n it is Z C_n(Z) .. literally (Lean: loop_pure).
  Q2 (script only, NOT in Lean)  in the pure run of W Z S, up to s_25, the term has the form Z r_1 .. r_j (j >= 0) exactly at the steps s_n.
  Z  leaves: |W| = 7, |Z| = 21, |u(P)| = 5 + |P|;  |C_k(B)| = 2^k (|B| + 20) - 17 for k <= 25;  C_k(K) holds 2^k marks, k <= 25;
     W K d holds K once for d = S, S S.  For B = Z: |C_k(Z)| = 41 * 2^k - 17.
  X  (exploratory, no prediction)  the size of the whole term of the pure run of W Z S at the calls n = 0..12.

AFTER THE FIRST RUN (2026-12-09), recorded: every registered check held at the first run, Q2 included; nothing was changed in the
code.  This paragraph was added afterwards, and the script was run once more to write check_bottom-out.txt for the final file.

PART 2, THE COUNTDOWN.  REGISTERED BEFORE THE FIRST RUN OF THIS PART (2026-12-09).  Expected, from the Lean module
Ski/PausedCounter.lean (pure-s-launch @ 4d6b619; the countdown is under review):
  Parts: the unit that carries X: c_X(P) = S (T (S X)) (S P);  N_0(X, M) = M, N_{k+1}(X, M) = c_X(N_k(X, M));  the text Y = T (S S);
         V_1 = S S N_k,  V_{j+1} = S S (S N_{k-j} V_j)  (Lean vz X M k (j - 1) = V_j).
  R2 rules: (T) T X a z => a (X a) z (X a (a (X a)) z) 4 (X, a, z atoms: the general form of (F), (W), (Y));
     (C) c_X(P) V => V (S X V) (S P V) (S X V (V (S X V)) (S P V)) 5;  (A) S S w A B => A B (w A B) 2;
     (C') c_X(P) (S S w) => X (S P (S S w)) .. 8;  (Y) Y H z => H (S S H) z (S S H (H (S S H)) z) 4;
     (H) S N_{i+1} a (S S w) => X (S N_i (S S w)) .. 9 (i <= 5);  S M a v -> M v (a v) 1.
  D  marked run of K N_k(K, M) d (K the mark, at the head and in every unit; replaced by Y whenever it is at the head), M and d atoms,
     and M = S S, d = S;  k = 0..14:  K at the head at step 0 on N_k, and for j = 1..k at step 12 + 13 (j - 1) with first argument
     S N_{k-j}(K, M) V_j literally, and at no other step;  then M is at the head (M an atom: the run stops there) after exactly 13 k + 4
     steps, with first argument V_{k+1};  k + 1 calls in all.  The head is S at every other step before 13 k + 4.
  DP pure run of Y N_k(Y, M) d, M = S S, d = S, k <= 14: up to step 13 k + 4 it is the marked run with Y put for K, step by step
     (Lean: countdown_same, M, d over S), and at 13 k + 4 it is M V_{k+1}(Y) .. (countdown_pure).
  D2 (script only, NOT in Lean)  in that pure run, up to step 13 k + 4, the term has the form Y r_1 .. r_j exactly at the call steps.
  Z2 leaves: |Y| = 6, |c_X(P)| = 7 + |X| + |P|;  K N_k(K, M) d holds K k + 1 times for M = S S, d = S, k <= 14.

AFTER THE FIRST RUN OF PART 2 (2026-12-09), recorded: every registered check of part 2 held at the first run, D2 included; the
code was not changed.  This paragraph was added afterwards, and the script was run once more for check_bottom-out.txt.
"""
S = 'S'; fails = []
TAB = {}


def mk(f, x):
    k = (id(f), id(x)); n = TAB.get(k)
    if n is None: n = TAB[k] = (f, x)
    return n


def ap(*t):
    r = t[0]
    for u in t[1:]: r = mk(r, u)
    return r


def spine(t):
    st = []
    while type(t) is tuple: st.append(t[1]); t = t[0]
    return t, st[::-1]


def step1(t):
    """one head step; None if the head is not S with at least three arguments"""
    h, a = spine(t)
    if h != S or len(a) < 3: return None
    r = mk(mk(a[0], a[2]), mk(a[1], a[2]))
    for x in a[3:]: r = mk(r, x)
    return r


def run(t, n):
    """exactly n head steps with S at the head at every one of them; None if that fails"""
    for _ in range(n):
        t = step1(t)
        if t is None: return None
    return t


def check(name, ok):
    print('%-122s %s' % (name, 'ok' if ok else 'FAIL'), flush=True)
    if not ok: fails.append(name)


def size(t, memo):
    if type(t) is not tuple: return 1
    if id(t) not in memo: memo[id(t)] = size(t[0], memo) + size(t[1], memo)
    return memo[id(t)]


def count(t, a, memo):
    if type(t) is not tuple: return 1 if t == a else 0
    if id(t) not in memo: memo[id(t)] = count(t[0], a, memo) + count(t[1], a, memo)
    return memo[id(t)]


def has_prefix(t, p):
    """t = p r_1 .. r_j for some j >= 0"""
    while True:
        if t is p: return True
        if type(t) is not tuple: return False
        t = t[0]


# the parts, as in the paper
SS = mk(S, S); SSS = mk(SS, S); T = mk(S, mk(S, SS))
u = lambda P: mk(T, mk(S, P)); U = lambda A, M: ap(S, mk(S, M), A)
W = mk(T, SSS); Z = U(S, U(T, u(W)))


def C(B, k):
    c = mk(SSS, B)
    for _ in range(k): c = mk(SSS, ap(S, c, ap(S, W, u(c))))
    return c


def s(n): return 4 + 20 * n + 3 * n * (n - 1) // 2


def rule(name, left, n, right):
    got = run(left, n); check('rule %-3s %2d steps' % (name, n), got is right and run(left, n - 1) is not None and spine(run(left, n - 1))[0] == S)


def rules():
    rule('U', ap(U('A', 'M'), 'x'), 2, ap('M', mk('A', 'x'), ap('x', mk('A', 'x'))))
    J = ap(S, 'P', 'a', ap('a', ap(S, 'P', 'a')), 'z'); rule('F', ap(u('P'), 'a', 'z'), 4, ap('a', ap(S, 'P', 'a'), 'z', J))
    rule('R', ap(S, 'P', 'a', 'x'), 1, ap('P', 'x', mk('a', 'x')))
    w = mk(SSS, 'H'); rule('W', ap(W, 'H', 'z'), 4, ap('H', w, 'z', ap(w, mk('H', w), 'z')))
    rule('V', ap(SSS, 'H', 'v'), 2, ap('H', 'v', ap(S, 'H', 'v')))
    rule('A', ap(Z, 'C'), 4, ap(u(W), u('C'), ap(S, 'C', u('C')), ap('C', mk(S, 'C'))))


def parts():
    V = ap(S, W, u('C')); H = ap(S, 'C', V); t = ap(Z, 'C'); ok = True; tot = 0
    for n, want in ((4, ap(u(W), u('C'))), (4, ap(u('C'), V)), (4, ap(V, H)), (1, ap(W, H)), (4, ap(H, mk(SSS, H))), (1, ap('C', mk(SSS, H)))):
        t = run(t, n); tot += n; ok = ok and t is not None and has_prefix(t, want) and spine(t)[1][:len(spine(want)[1])] == spine(want)[1]
    check('P  the round in its parts: 4 + 4 + 4 + 1 + 4 + 1 = %d steps, C fired with S S S (S C (S W (u C)))' % tot, ok and tot == 18)


def counters(top=14):
    ok = True
    for k in range(top + 1):
        t = run(ap(C('B', k), 'v'), 2 + 3 * k); ok = ok and t is not None and spine(t)[0] == 'B' and spine(t)[1][0] == 'v'
        ok = ok and spine(run(ap(C('B', k), 'v'), 1 + 3 * k))[0] == S
    check('E  C_k(B) v => B v .. in exactly 2 + 3 k steps; k <= %d' % top, ok)
    ok = True
    for k in range(top + 1):
        t = run(ap(Z, C('B', k)), 20 + 3 * k); ok = ok and t is not None and spine(t)[0] == 'B' and spine(t)[1][0] is C('B', k + 1)
        ok = ok and spine(run(ap(Z, C('B', k)), 19 + 3 * k))[0] == S
    check('O  Z C_k(B) => B C_{k+1}(B) .. in exactly 20 + 3 k steps; k <= %d' % top, ok)


def marked(d, N=25):
    """the marked run of W K d up to step s_N: the steps at which K is at the head, with its first argument; the terms, step by step"""
    t = ap(W, 'K', d); calls = []; terms = []; n = 0; good = True
    while n <= s(N):
        h, a = spine(t)
        if h == 'K':
            calls.append((n, a[0] if a else None)); t = ap(Z, *a)   # the call: the mark at the head is replaced by the text
            h, a = spine(t)
        terms.append(t)
        if n == s(N): break
        if h != S: good = False; break
        t = step1(t)
        if t is None: good = False; break
        n += 1
    return calls, terms, good


def loop():
    res = {}
    for d in ('d', S, SS):
        calls, terms, good = marked(d)
        ok = good and [c[0] for c in calls] == [s(n) for n in range(26)] and all(c[1] is C('K', i) for i, c in enumerate(calls))
        check('L  marked run of W K d, d = %-6s: K at the head exactly at s_n, n = 0..25, on C_n(K) literally' % str(d), ok); res[d] = (calls, terms)
    print('   first steps of the calls:', [c[0] for c in res['d'][0][:9]])
    return res


def subst(t, memo):
    if type(t) is not tuple: return Z if t == 'K' else t
    if id(t) not in memo: memo[id(t)] = mk(subst(t[0], memo), subst(t[1], memo))
    return memo[id(t)]


def pure(res):
    for d in (S, SS):
        calls, terms = res[d]; memo = {}; p = ap(W, Z, d); ok = True; at = []
        for n, x in enumerate(terms):
            # at a call the marked term is recorded after the mark was replaced, which is the same term after the substitution
            ok = ok and p is subst(x, memo)
            if has_prefix(p, Z): at.append(n)
            if n < len(terms) - 1: p = step1(p)
        ok2 = all(has_prefix(run(ap(W, Z, d), s(i)), mk(Z, C(Z, i))) for i in range(13))
        check('Q  pure run of W Z d, d = %-4s: the marked run with Z for K at every step up to %d; at s_n it is Z C_n(Z) .. (n <= 12)' % (str(d), len(terms) - 1), ok and ok2)
        if d == S:
            check('Q2 (script only) pure run of W Z S: the form Z r_1 .. r_j occurs exactly at the steps s_n, up to step %d' % (len(terms) - 1), at == [s(i) for i in range(26)])
            if at != [s(i) for i in range(26)]: print('   steps with Z in front:', at[:40])


def sizes():
    m = {}; ok = size(W, m) == 7 and size(Z, m) == 21 and size(u('P'), m) == 6
    check('Z  leaves: W 7, Z 21, u(P) 5 + |P|', ok)
    ok = all(size(C(B, k), {}) == 2 ** k * (size(B, {}) + 20) - 17 for B in ('B', Z, SSS) for k in range(26))
    check('Z  |C_k(B)| = 2^k (|B| + 20) - 17 for B = an atom, Z, S S S; k <= 25', ok)
    ok = all(count(C('K', k), 'K', {}) == 2 ** k for k in range(26)) and all(count(ap(W, 'K', d), 'K', {}) == 1 for d in (S, SS))
    check('Z  C_k(K) holds 2^k marks, k <= 25; W K d holds K once for d = S, S S', ok)
    print('   |C_k(Z)| for k = 0..6:', [size(C(Z, k), {}) for k in range(7)], ' 41 * 2^k - 17:', [41 * 2 ** k - 17 for k in range(7)])
    print('   X (exploratory) whole term of the pure run of W Z S at the calls n = 0..12, in leaves:',
          [size(run(ap(W, Z, S), s(i)), {}) for i in range(13)])


# PART 2: the countdown
Y = mk(T, SS)
cu = lambda X, P: ap(S, mk(T, mk(S, X)), mk(S, P))


def Nt(X, M, k):
    t = M
    for _ in range(k): t = cu(X, t)
    return t


def Vs(X, M, k):
    """[None, V_1, .., V_{k+1}]"""
    v = [None, ap(S, S, Nt(X, M, k))]
    for j in range(1, k + 1): v.append(ap(S, S, ap(S, Nt(X, M, k - j), v[j])))
    return v


def rule_pre(name, left, n, want):
    """left => want .. in exactly n steps (want a prefix of the result), head S before"""
    t = left; ok = True
    for _ in range(n):
        ok = ok and spine(t)[0] == S; t = step1(t)
        if t is None: ok = False; break
    check('rule %-3s %2d steps' % (name, n), ok and has_prefix(t, want))


def rules2():
    rule('T', ap(T, 'X', 'a', 'z'), 4, ap('a', mk('X', 'a'), 'z', ap('X', 'a', ap('a', mk('X', 'a')), 'z')))
    V = 'V'; SXV = ap(S, 'X', V); SPV = ap(S, 'P', V)
    rule('C', ap(cu('X', 'P'), V), 5, ap(V, SXV, SPV, ap(SXV, mk(V, SXV), SPV)))
    rule('A', ap(S, S, 'w', 'A', 'B'), 2, ap('A', 'B', ap('w', 'A', 'B')))
    w = ap(S, S, 'w'); rule_pre("C'", ap(cu('X', 'P'), w), 8, mk('X', ap(S, 'P', w)))
    rule('Y', ap(Y, 'H', 'z'), 4, ap('H', ap(S, S, 'H'), 'z', ap(ap(S, S, 'H'), mk('H', ap(S, S, 'H')), 'z')))
    for i in range(6): rule_pre('H%d' % i, ap(S, Nt('X', 'M', i + 1), 'a', w), 9, mk('X', ap(S, Nt('X', 'M', i), w)))
    rule('H', ap(S, 'M', 'a', 'v'), 1, ap('M', 'v', mk('a', 'v')))


def marked2(M, d, k):
    """marked run of K N_k(K, M) d up to step 13 k + 4: calls (step, first argument), the terms, and whether the head was S elsewhere"""
    t = ap('K', Nt('K', M, k), d); calls = []; terms = []; n = 0; good = True; end = 13 * k + 4
    while True:
        h, a = spine(t)
        if h == 'K': calls.append((n, a[0])); t = ap(Y, *a); h, a = spine(t)
        terms.append(t)
        if n == end: break
        if h != S: good = False; break
        t = step1(t)
        if t is None: good = False; break
        n += 1
    return calls, terms, good


def countdown(top=14):
    for M, d in (('M', 'd'), (SS, S)):
        ok = True; bad = None
        for k in range(top + 1):
            calls, terms, good = marked2(M, d, k); V = Vs('K', M, k)
            want = [(0, Nt('K', M, k))] + [(12 + 13 * (j - 1), ap(S, Nt('K', M, k - j), V[j])) for j in range(1, k + 1)]
            g = good and len(calls) == k + 1 and all(c[0] == w_[0] and c[1] is w_[1] for c, w_ in zip(calls, want)) and has_prefix(terms[-1], mk(M, V[k + 1]))
            ok = ok and g; bad = bad or (None if g else (k, [c[0] for c in calls]))
        check('D  marked run of K N_k(K, M) d, M = %-10s d = %-4s: calls at 0 and 12 + 13 (j - 1) on S N_{k-j} V_j, M at 13 k + 4 on V_{k+1}; k <= %d' % (str(M), str(d), top), ok)
        if bad: print('   first failure', bad)
    print('   calls for k = 4:', [c[0] for c in marked2('M', 'd', 4)[0]], ' M at', 13 * 4 + 4)
    M, d = SS, S; ok = ok2 = True
    for k in range(top + 1):
        calls, terms, good = marked2(M, d, k); memo = {}; p = ap(Y, Nt(Y, M, k), d); at = []
        sub = lambda t: subst2(t, memo)
        for n, x in enumerate(terms):
            ok = ok and p is sub(x)
            if has_prefix(p, Y): at.append(n)
            if n < len(terms) - 1: p = step1(p)
        ok = ok and has_prefix(p, mk(M, Vs(Y, M, k)[k + 1]))
        ok2 = ok2 and at == [c[0] for c in calls]
    check('DP pure run of Y N_k(Y, S S) S: the marked run with Y for K at every step up to 13 k + 4, then M V_{k+1}(Y) ..; k <= %d' % top, ok)
    check('D2 (script only) in that pure run the form Y r_1 .. r_j occurs exactly at the call steps; k <= %d' % top, ok2)
    ok = size(Y, {}) == 6 and size(cu('X', 'P'), {}) == 9 and all(count(ap('K', Nt('K', SS, k), S), 'K', {}) == k + 1 for k in range(top + 1))
    check('Z2 leaves: Y 6, c_X(P) 7 + |X| + |P|; K N_k(K, S S) S holds K k + 1 times; k <= %d' % top, ok)


def subst2(t, memo):
    if type(t) is not tuple: return Y if t == 'K' else t
    if id(t) not in memo: memo[id(t)] = mk(subst2(t[0], memo), subst2(t[1], memo))
    return memo[id(t)]


rules(); parts(); counters(); res = loop(); pure(res); sizes(); rules2(); countdown()
print('all checks: %s' % ('PASS' if not fails else 'FAIL: %s' % fails))
