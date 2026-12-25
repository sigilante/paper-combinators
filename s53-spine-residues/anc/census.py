#!/usr/bin/env python3
"""Census for "A Twelve-Leaf Term of the Combinator S Whose Spine Length Avoids a Residue Mod 3".

Self-contained; standard library only.  Usage:  python3 census.py [N] [FUEL]     (defaults 12, 20000)

Terms are 'S' or pairs (f, x).  The head run of a term is followed on its spine: the head S with its argument
list.  A head step needs three arguments: S a b c d... -> a c (b c) d...  The SPINE LENGTH is the number of
arguments of the head.  For every closed term with at most N leaves the script follows the head run from the
term itself (step 0 included) until one of:
  halt  the head has fewer than three arguments (a head normal form is reached);
  all   the spine lengths seen so far cover all three residues mod 3;
  open  FUEL steps were made without either.
A term counted under `all` does not avoid a residue; this is a finite, rigorous refutation.  A term counted
under `halt` has a head normal form.  A term left `open` is only a candidate: the script proves nothing about it.
"""
import sys
from functools import lru_cache

S = 'S'

@lru_cache(None)
def terms(n):
    if n == 1:
        return (S,)
    return tuple((f, x) for i in range(1, n) for f in terms(i) for x in terms(n - i))

def scan(t, fuel):
    stack = []                      # arguments, innermost last
    h = t
    seen = set()
    for step in range(fuel + 1):
        while isinstance(h, tuple):
            stack.append(h[1]); h = h[0]
        if len(stack) < 3:
            return 'halt', seen, step
        seen.add(len(stack) % 3)
        if len(seen) == 3:
            return 'all', seen, step
        a, b, c = stack.pop(), stack.pop(), stack.pop()
        stack.append((b, c)); stack.append(c); h = a
    return 'open', seen, fuel

def show(t):
    if t == S:
        return 'S'
    parts = []
    while isinstance(t, tuple):
        parts.append(t[1]); t = t[0]
    return '(' + ' '.join(['S'] + [show(x) for x in reversed(parts)]) + ')'

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    fuel = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    total = 0
    for n in range(1, N + 1):
        count = {'halt': 0, 'all': 0, 'open': 0}
        cands = []
        for t in terms(n):
            total += 1
            kind, seen, step = scan(t, fuel)
            count[kind] += 1
            if kind == 'open':
                cands.append((t, sorted(seen)))
        print('leaves %2d: %6d terms: halt %6d, all three residues %6d, open %d'
              % (n, len(terms(n)), count['halt'], count['all'], count['open']))
        for t, seen in cands:
            print('      open, residues seen %s: %s' % (seen, show(t)))
    print('total', total)

if __name__ == '__main__':
    main()
