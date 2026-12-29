#!/usr/bin/env python3
"""SI7: the three tables as proved in Lean (rules = Lean's urules, trules, and J from K for the
logics); no open cells since Ski/KInter.lean and Ski/KJK.lean.  Counts, closed bases, minimal sets, named logics.
Evaluation only."""
import itertools
CO = 'SBCWTIJK'
T_RULES = [('C', 'BT'), ('T', 'CI'), ('W', 'SC'), ('W', 'ST'), ('S', 'BCW'), ('J', 'SBC'),
           ('I', 'WK'), ('I', 'CK'), ('B', 'SK'), ('W', 'SK'), ('C', 'SBK')]
U_RULES = T_RULES + [('T', 'IJ'), ('C', 'TJ'), ('B', 'TJ'), ('W', 'CJ')]
L_RULES = T_RULES + [('J', 'K')]
def cl(bs, rules):
    c = set(bs); ch = True
    while ch:
        ch = False
        for X, need in rules:
            if X not in c and all(n in c for n in need): c.add(X); ch = True
    return ''.join(x for x in CO if x in c)
bases = [''.join(ch for ch, k in zip(CO, bits) if k) for bits in itertools.product([1, 0], repeat=8)]
def uopen(b, X): return False   # was: S,C,T,J from BWK, BWIK; B from JK.  Closed by Lean (KInter, KJK).
def topen(b, X): return False   # was: J from BWK, BWIK.
def minimal(rules, X):
    sets = [b for b in bases if X in cl(b, rules)]
    return sorted([b for b in sets if not any(set(c) < set(b) for c in sets)], key=lambda b: (len(b), b))
for name, rules, op in [('untyped', U_RULES, uopen), ('typed', T_RULES, topen), ('logic', L_RULES, lambda b, X: False)]:
    cells = [(b, X) for b in bases for X in CO if X not in b]
    P = sum(1 for b, X in cells if X in cl(b, rules)); O = sum(1 for b, X in cells if op(b, X))
    closed = [b for b in bases if cl(b, rules) == b]
    closed_sure = [b for b in closed if not any(op(b, X) for X in CO)]
    full = [b for b in bases if cl(b, rules) == CO]
    print('%-8s P %d  N %d  open %d  closed %d (%d of them have no open cell)  K-free closed %d  complete %d'
          % (name, P, len(cells) - P - O, O, len(closed), len(closed_sure),
             sum(1 for b in closed if 'K' not in b), len(full)))
    for X in CO: print('    %s: %s' % (X, ', '.join(minimal(rules, X))))
    if name == 'logic':
        print('    closed with K:', ' '.join(b for b in sorted(closed, key=lambda b: (len(b), b)) if 'K' in b))
        for nm, ax in [('BCI', 'BCI'), ('BCK', 'BCK'), ('relevant R->', 'BCWI'), ('intuitionistic', 'SK'),
                       ('BCKW', 'BCWK'), ('K alone', 'K'), ('BK', 'BK'), ('BWK', 'BWK'), ('CK', 'CK'), ('WK', 'WK'), ('TK', 'TK'), ('WTK', 'WTK')]:
            print('    %-16s axioms %-5s proves %s' % (nm, ax, cl(ax, rules)))
