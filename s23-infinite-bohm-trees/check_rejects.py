"""Recompute, from the table of lean-ski, the computed facts of S23 that need only the table.

Usage:  python3 -I check_rejects.py PATH/TO/lean-ski/Ski/FinBTData.lean [NMAX]

Reads the bit-packed rows (8 bits per entry) and the accepting set of M_d from FinBTData.lean,
counts the closed S-terms of each size up to NMAX (default 14) and how many of them M_d rejects,
by dynamic programming over values, lists the rejected terms of the smallest size, and prints the
values of Example 8.  Plain Python 3, standard library only.  Exits non-zero if a count differs
from the paper.
"""
import re
import sys

PAPER = {8: 4, 9: 19, 10: 61, 11: 227, 12: 629, 13: 2082, 14: 6010}


def load(path):
    src = open(path, encoding="utf-8").read()
    rows = [int(x) for x in re.search(r"def rows : List Nat := \[([0-9, ]*)\]", src).group(1).split(",")]
    acc = int(re.search(r"def accN : Nat := ([0-9]+)", src).group(1))
    n = len(rows)
    tab = [[(rows[a] >> (8 * b)) & 255 for b in range(n)] for a in range(n)]
    return n, tab, [(acc >> d) & 1 for d in range(n)]


def main():
    n, tab, acc = load(sys.argv[1])
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    print(f"M_d: {n} elements, |F| = {sum(acc)}")
    cnt = [None, {0: 1}]
    for m in range(2, nmax + 1):
        c = {}
        for k in range(1, m):
            for p, x in cnt[k].items():
                row = tab[p]
                for q, y in cnt[m - k].items():
                    v = row[q]
                    c[v] = c.get(v, 0) + x * y
        cnt.append(c)
    bad = 0
    tot_all = tot_rej = 0
    for m in range(1, nmax + 1):
        tot = sum(cnt[m].values())
        rej = sum(x for v, x in cnt[m].items() if not acc[v])
        tot_all += tot
        tot_rej += rej
        flag = "" if PAPER.get(m, 0) == rej else "  MISMATCH"
        bad += bool(flag)
        print(f"size {m:2}: {tot:7} terms, {rej:5} rejected{flag}")
    print(f"total: {tot_all} terms, {tot_rej} rejected")

    def terms(m):
        if m == 1:
            yield "S", 0
            return
        for k in range(1, m):
            for f, p in terms(k):
                for x, q in terms(m - k):
                    yield f + " " + (x if x == "S" else "(" + x + ")"), tab[p][q]

    small = min((m for m in range(1, nmax + 1) if PAPER.get(m)), default=None)
    if small:
        print(f"rejected terms of size {small}:", [t for t, v in terms(small) if not acc[v]])
    ap = lambda a, b: tab[a][b]
    s = 0
    T = ap(s, s)
    X = ap(ap(s, ap(s, T)), T)
    t0 = ap(ap(ap(ap(s, s), s), ap(s, T)), T)
    TX = ap(T, X)
    XTX = ap(X, TX)
    print(f"Example 8: h(t0) = {t0} (accepted {acc[t0]}), h(T X) = {TX} (accepted {acc[TX]}), "
          f"h(X (T X)) = {XTX} (accepted {acc[XTX]}), h(S (T X) (X (T X))) = {ap(ap(s, TX), XTX)}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
