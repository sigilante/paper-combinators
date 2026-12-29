#!/usr/bin/env python3
"""SI7: evaluate the 16-element matrix proposed for {B,W,I,K} vs T (Poet, 2026-12-29).
V = subsets of {x, y, bot, inf}; D = sets containing inf.  Evaluation only."""
import itertools
X, Y, BOT, INF = 1, 2, 4, 8
def imp(S, U):
    r = 0
    if S == 0 or U & X: r |= X
    if S == 0 or U & BOT: r |= BOT
    if S == 0 or U & Y or (U & BOT and S & ~(X | BOT) == 0): r |= Y
    if U & INF or S & ~U == 0: r |= INF
    return r
D = lambda v: bool(v & INF)
V = range(16)
F = {
 'S': lambda a, b, c: imp(imp(a, imp(b, c)), imp(imp(a, b), imp(a, c))),
 'B': lambda a, b, c: imp(imp(b, c), imp(imp(a, b), imp(a, c))),
 'C': lambda a, b, c: imp(imp(a, imp(b, c)), imp(b, imp(a, c))),
 'W': lambda a, b, c: imp(imp(a, imp(a, b)), imp(a, b)),
 'T': lambda a, b, c: imp(a, imp(imp(a, b), b)),
 'I': lambda a, b, c: imp(a, a),
 'J': lambda a, b, c: imp(imp(a, imp(b, b)), imp(a, imp(b, imp(a, b)))),
 'K': lambda a, b, c: imp(a, imp(b, a)),
}
print('MP', all(not (D(a) and D(imp(a, b))) or D(b) for a in V for b in V))
print('valid:', ''.join(n if all(D(f(a, b, c)) for a in V for b in V for c in V) else '.' for n, f in F.items()))
print('table rows (S -> U as 4-bit numbers x=1,y=2,bot=4,inf=8):')
print([[imp(S, U) for U in V] for S in V])
