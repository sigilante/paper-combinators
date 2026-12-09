"""Checks for the draft "A Loop Whose Program Sits at the Bottom of Its Counter" (S33, EMBARGOED).  Plain Python 3, standard library only.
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


rules(); parts(); counters(); res = loop(); pure(res); sizes()
print('all checks: %s' % ('PASS' if not fails else 'FAIL: %s' % fails))
