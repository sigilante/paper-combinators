#!/usr/bin/env python3
"""SI7: the three tables as proved in Lean (rules = Lean's urules, trules, and J from K for the
logics).  Counts, closed bases, minimal sets, named logics.  Evaluation only.
The script computes the POSITIVE side (the closure under the rules).  N is the complement of P: that
every other pair is negative is Lean's utable8_total, ttable8'_total and thm8_iff, not this script."""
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
def minimal(rules, X):
    sets = [b for b in bases if X in cl(b, rules)]
    return sorted([b for b in sets if not any(set(c) < set(b) for c in sets)], key=lambda b: (len(b), b))
for name, rules in [('untyped', U_RULES), ('typed', T_RULES), ('logic', L_RULES)]:
    cells = [(b, X) for b in bases for X in CO if X not in b]
    P = sum(1 for b, X in cells if X in cl(b, rules))
    closed = [b for b in bases if cl(b, rules) == b]
    full = [b for b in bases if cl(b, rules) == CO]
    print('%-8s P %d  N (complement) %d  closed %d  K-free closed %d  complete %d'
          % (name, P, len(cells) - P, len(closed),
             sum(1 for b in closed if 'K' not in b), len(full)))
    for X in CO: print('    %s: %s' % (X, ', '.join(minimal(rules, X))))
    if name == 'logic':
        print('    closed with K:', ' '.join(b for b in sorted(closed, key=lambda b: (len(b), b)) if 'K' in b))
        for nm, ax in [('BCI', 'BCI'), ('BCK', 'BCK'), ('relevant R->', 'BCWI'), ('intuitionistic', 'SK'),
                       ('BCKW', 'BCWK'), ('K alone', 'K'), ('BK', 'BK'), ('BWK', 'BWK'), ('CK', 'CK'), ('WK', 'WK'), ('TK', 'TK'), ('WTK', 'WTK')]:
            print('    %-16s axioms %-5s proves %s' % (nm, ax, cl(ax, rules)))
