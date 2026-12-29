#!/usr/bin/env python3
"""SI7: evaluate Karpenko's five three-valued matrices (Studia Logica 66, 2000, Theorem 1) on the
eight principal types and on K1 = (p>q)>(r>(p>q)).  Evaluation only."""
import itertools
def mk(rows): return lambda a, b: rows[a][b]
M = {1: ([[2,2,2],[0,0,2],[0,0,2]], {2}), 2: ([[2,2,2],[2,2,2],[0,2,2]], {2}),
     3: ([[2,2,2],[0,2,2],[0,0,2]], {2}), 4: ([[2,2,2],[1,2,2],[0,1,2]], {2}),
     5: ([[2,2,2],[0,1,2],[0,0,2]], {1,2})}
for k, (rows, D) in M.items():
    i = mk(rows)
    F = {'S': lambda a,b,c: i(i(a,i(b,c)), i(i(a,b),i(a,c))), 'B': lambda a,b,c: i(i(b,c), i(i(a,b),i(a,c))),
         'C': lambda a,b,c: i(i(a,i(b,c)), i(b,i(a,c))), 'W': lambda a,b,c: i(i(a,i(a,b)), i(a,b)),
         'T': lambda a,b,c: i(a, i(i(a,b),b)), 'I': lambda a,b,c: i(a,a),
         'J': lambda a,b,c: i(i(a,i(b,b)), i(a,i(b,i(a,b)))), 'K': lambda a,b,c: i(a,i(b,a)),
         'K1': lambda a,b,c: i(i(a,b), i(c,i(a,b)))}
    mp = all(not (a in D and i(a,b) in D) or b in D for a in range(3) for b in range(3))
    print('Matrix', k, 'MP', mp, 'valid:', ' '.join(n for n, f in F.items()
          if all(f(a,b,c) in D for a in range(3) for b in range(3) for c in range(3))))
