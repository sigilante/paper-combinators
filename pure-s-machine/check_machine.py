"""Checks for the working document "Computing with S alone".  Plain Python 3, standard library only.   python3 -I check_machine.py
Terms: 'S', any other string (an opaque symbol), an int i (the rest of the tape from cell i on), or a pair (function, argument).
Every head step is S x y z r.. -> x z (y z) r..; unfolding an int costs no step."""
import sys

S = 'S'
BAR = object()          # nothing below this entry may be used


def ap(*t):
    r = t[0]
    for u in t[1:]: r = (r, u)
    return r


SS = (S, S); k = (S, SS); A0 = ap(S, SS, S); b = (S, A0); E_ = lambda g: (S, ap(S, k, g)); e = E_(b); X = lambda u: ap(S, k, u)
Q = (S, (S, ap(S, SS, SS))); L = ap(S, SS, SS); J = lambda c: (S, (SS, c)); W = (S, E_(S)); RDR = ap(S, SS, S, S, S, S)
CELL = {'S': S, 'k': k, 'b': b, 'e': e, 'a': SS, 'q': ap(S, S, S), 'X': X(S), 'Y': X(b), 'L': L, 'p': A0, 'Q': Q, 'J': J(b), 'W': W}
CT = ap(S, ap(S, S, S), SS)                                   # the code of the second pump
BODIES = 'Spb kpb kJb bXb eXb aSb aXb qpb Xpb XQb XWb Ypb LXb ppb pWb QXb JXb Wbb Wbe WbL WbQ WbJ Wpb'.split()
fails = []


def check(name, ok, info=''):
    print('%-92s %s%s' % (name, 'ok' if ok else 'FAIL', '  ' + info if info else ''))
    if not ok: fails.append(name)


class Run:
    """head run of `head args..` on the tape w; events() yields at each arrival at a tape position and at an opaque head"""
    def __init__(s, head, args, w=()):
        s.h = head; s.st = list(reversed(args)); s.w = w; s.n = 0; s.seen = {}

    def go(s, stop=(), cap=200000):
        """run until an opaque symbol or a position in `stop` is at the head; returns it"""
        while True:
            while type(s.h) is tuple: s.st.append(s.h[1]); s.h = s.h[0]
            if type(s.h) is int:
                s.seen[s.h] = s.seen.get(s.h, 0) + 1
                if s.h in stop: return s.h
                s.unfold(); continue
            if s.h != S: return s.h
            if len(s.st) < 3 or BAR in s.st[-3:]: return 'short'
            if s.n >= cap: return 'cap'
            x, y, z = s.st.pop(), s.st.pop(), s.st.pop(); s.st.append((y, z)); s.st.append(z); s.h = x; s.n += 1

    def unfold(s): s.h = (s.w[s.h], s.h + 1)

    def args(s): return s.st[::-1]


def rule(t, args, head, res, n, name):
    r = Run(t, args); h = r.go(); check(name, (h, r.n) == (head, n) and r.args()[:len(res)] == res, '%d steps' % r.n)


# 1 ------------------------------------------------------------------------------------------------ the rules, all letters opaque
D = ap('y', (S, 'y'), ('t', 'y'))
rule(b, ['t', 'y'], 'y', [D, ap('t', 'y', D)], 5, '1 beta t y -> y D (t y D)')
rule(J('c'), ['K', 'x'], 'x', [('K', 'x'), ap('c', 'x', ('K', 'x'))], 3, '1 jump rule')
E1 = ap('c', (S, 't'), ('K', (S, 't'))); rule(J('c'), ['K', (S, 't')], 't', [E1, ap('K', (S, 't'), E1)], 4, '1 jump on S t goes to t')
rule(J('c'), ['K', (b, 't')], 'K', [(b, 't')], 8, '1 jump on beta t goes on')
rule(W, ['K', 'x'], 'K', ['x', (S, ('K', 'x'))], 6, '1 W K x -> K x (S (K x))')
rule(k, ['K', 'x', 'y'], 'K', ['x', 'y'], 3, '1 wait')
rule(X('u'), ['K', 'x'], 'K', [('u', 'K'), 'x'], 4, '1 push')

# 2 ------------------------------------------------------------------------------------------------ the first pump
ok = True
for n in range(13):
    B = [(S, 't')]
    for _ in range(n): B.append((S, ap(B[-1], ('K', B[-1]))))
    r = Run(B[n], ['A', 'C', 'r']); h = r.go(); ok &= h == 't' and r.n == n + 1 and r.args() == ['C'] + [ap('K', B[i], 'C') for i in range(n)] + [('A', 'C'), 'r']
check('2 unrolling, n <= 12', ok)
ok = True
for m in range(0, 5):
    w = [X(S)] + [k] * m + [J((S, b))]; K = len(w); r = Run(RDR, [0], w); r.go(stop=(1,)); B = (S, 1); tops = []
    for n in range(13):
        ok &= r.h == 1 and r.st[-1] == B; n0 = r.n
        for i in range(3):
            r.unfold(); ok &= r.go(stop=(1, K)) == 1
            if i == 0: ok &= r.st[-1] == ap(S, b, B, (K, B))
            if i == 1: q = ap(B, (K, B)); ok &= r.st[-1] == ap(q, (S, q), ap(K, B, q))
        ok &= r.n - n0 == 9 * m + 3 * n + 18; B = (S, ap(B, (K, B)))
check('2 the loop MARK k^m J: B_n every third arrival, 9m+3n+18 steps, m <= 4, n <= 12', ok)

# 3 ------------------------------------------------------------------------------------------------ countdown numerals
ok = True
for m in range(4):
    w = [S] + [k] * m + [SS]
    for n in range(13):
        N = 'Z'
        for i in range(n): N = ap(S, (S, (0, 'P%d' % i)), N)
        r = Run(N, ['B', 'A', 'r'], w); h = r.go(); ok &= h == 'Z' and r.args()[0] == 'B' and r.n == (5 + 3 * m) * n and r.seen.get(0, 0) == n and r.seen.get(len(w), 0) == 0
check('3 countdown law, n <= 12, up to 3 waits', ok)
w = [X(S), W, S, SS, J(ap(S, ap(S, S, S), S))]; r = Run(RDR, [0], w); ent = []
while len(ent) < 31 and r.go(stop=(1, len(w))) == 1: ent.append(r.st[-1]); r.unfold()
ok = len(ent) == 31
for i in range(2, 31):
    q = Run(ent[i], ['B', 'A', 'r1', 'r2', 'r3'], w); h = q.go(); ok &= h == 'B' and q.n == 5 * i and q.seen.get(3, 0) == i
check('3 the loop MARK W S (SS) J: entry i enters the handler i times, 5i steps, then B; i = 2..%d' % (len(ent) - 1), ok)

# 4 ------------------------------------------------------------------------------------------------ the numbers T_n
nxt = lambda T: (S, ap(SS, T, (S, ap(S, T, (SS, T)))))
DT = (S, ap(S, 'T', (SS, 'T'))); X1 = ap('T', DT, 'A'); rule(nxt('T'), ['B', 'A'], 'T', [X1, ap(SS, 'T', X1), ('A', X1), ('B', 'A')], 5, '4 run rule of T_{n+1}')
p = 4; stretch = {}; ok = ok2 = ok3 = True
for body in BODIES:
    w = [X(S)] + [CELL[a] for a in body] + [J(CT)]; r = Run(RDR, [0], w); r.go(stop=(p, 5)); x = r.st[-1]; t = x[1]; ok &= r.h == p and x[0] == S and type(t) is int and t != p
    q = Run(t, ['w', 'y', BAR], w); h = q.go(); hand = h == 'w' and q.args().index(BAR) >= 2 and p not in q.seen and q.seen[t] == 1; ok2 &= hand; stretch[body] = (t, q.n, q.seen)
    T = x
    for n in range(8):
        q = Run(T, ['B', 'X', BAR], w); h = q.go(); ok3 &= h == 'X' and q.seen[t] == 2 ** n and q.n == 2 ** n * (stretch[body][1] + 8) - 7
        T = nxt(T)
check('4 first arrival at J has S t on top, t in front of J (23 loops)', ok)
check('4 hand-over: t w y -> w u v .., one visit to t, J not read, two arguments suffice', ok2)
check('4 exit law with opaque X, 2^n visits, 2^n (s + 8) - 7 steps, n <= 7', ok3)
print('   t and s: ' + ', '.join('%s t=%d s=%d' % (q, stretch[q][0], stretch[q][1]) for q in BODIES))

# 5 ------------------------------------------------------------------------------------------------ one cycle of the second pump, T symbolic
cyc = {}; bad = []
for body in BODIES:
    w = [X(S)] + [CELL[a] for a in body] + [J(CT)]; t, s, _ = stretch[body]
    r = Run(p, ['T', BAR], w); r.unfold(); runs = 0; res = None
    while runs < 200:
        h = r.go(stop=(p, 5), cap=20000)
        if h == 'T':                                             # T B A rho -> .. -> t A y rho', y and rho' unknown
            a = r.args()
            if len(a) < 2 or BAR in a[:2]: res = 'T short'; break
            runs += 1; r.h = t; r.st = [BAR, 'y%d' % runs, a[1]]; continue
        res = h; break
    good = res == p and r.st[-1] == nxt('T'); cyc[body] = (runs, r.n - runs * s)            # a real run of T up to t A y takes a_n - s steps
    if not good: bad.append((body, res, runs, r.st[-1] if res == p and len(str(r.st[-1])) < 300 else ''))
check('5 from J with T on top the next arrival at J has S (S S T D) on top, T symbolic', not bad, '%d of 23' % (23 - len(bad)))
for q in bad[:6]: print('   ', q)
print('   cycle h a_n + g, (h, g):  ' + ', '.join('%s %s' % (q, cyc[q]) for q in BODIES))
ok = True
for body in BODIES:                                              # the same on the real run, from the reader's start
    w = [X(S)] + [CELL[a] for a in body] + [J(CT)]; t, s, _ = stretch[body]; r = Run(RDR, [0], w); T = (S, t); last = None
    for n in range(7):
        h = r.go(stop=(p, 5), cap=10 ** 6); ok &= h == p and r.st[-1] == T and (last is None or r.n - last == cyc[body][0] * (2 ** (n - 1) * (s + 8) - 7) + cyc[body][1])
        last = r.n; T = nxt(T); r.unfold()
check('5 real run: T_0, .., T_6 on top at the successive arrivals at J, cycle times as computed', ok)

# 6 ------------------------------------------------------------------------------------------------ reuse and the gate
ok = ok2 = ok3 = True
for body in BODIES:
    t, s, _ = stretch[body]; T = (S, t)
    for n in range(8):
        an = 2 ** n * (s + 8) - 7
        w = [X(S)] + [CELL[a] for a in body] + [J(CT)] + [J(b)] * 3; r = Run(5, [T, BAR], w); r.unfold()
        for j in range(1, 4):
            n0 = r.n; r.seen = {}; h = r.go(stop=(5 + j,)); ok &= h == 5 + j and r.st[-1] == T and r.seen[t] == 2 ** n and r.n - n0 == an + 8 and p not in r.seen
            if j < 3: r.unfold()
        w = [X(S)] + [CELL[a] for a in body] + [J(CT), S, S, J(b)]
        r = Run(5, [(b, p), T, BAR], w); r.unfold(); h = r.go(stop=(p, 8)); ok2 &= h == p and r.st[-1] == T and r.seen[t] == 2 ** n and r.n == an + 10
        r = Run(5, [(S, p), T, BAR], w); r.unfold(); h = r.go(stop=(8,)); ok3 &= h == 8 and r.st[-1] == ap(S, p, T) and r.n == 9 and t not in r.seen
        T = nxt(T)
check('6 reuse: three beta-jumps, T_n on top after each, 2^n visits, a_n + 8 steps, n <= 7', ok)
check('6 gate, flag beta p: p with T_n on top, 2^n visits, a_n + 10 steps', ok2)
check('6 gate, flag S p: the cell after the gate with S p T_n on top, 9 steps, no visit', ok3)
print('all checks: PASS' if not fails else 'FAILED: %s' % fails); sys.exit(bool(fails))
