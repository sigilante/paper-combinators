"""Check the computed half of S23, Proposition 9: every closed S-term of size <= NMAX that M_d
accepts has a finite Boehm tree.

Usage:  python3 -I check_finite.py PATH/TO/lean-ski/Ski/FinBTData.lean [NMAX F0 D0 F1 D1]
        defaults: NMAX 14, small caps F0 = 20000 head steps / D0 = 60 tree depth,
                  big caps F1 = 400000 / D1 = 1000 for the terms the small caps leave open.

For every term t of each size, in the order of enumeration, it expands BT(t) completely:
  * a node u is a leaf bot when phi(h(u)) = 36, where h is the fold into M_d and phi its map to
    S1's blocks.  This is sound: h and phi give S1's block of u (Lean `MD.md_block`), and block 36
    means no head normal form (Lean `HnfS.no_hnf_of_bot`);
  * otherwise it head-reduces u to S, S a or S a b and expands the items a, b.
The expansion of t succeeds when every branch ends, within a budget of head steps for the whole
tree and a bound on its depth; success shows that BT(t) is finite.  A term the small caps leave
open is retried with the big caps.  It reports, per size, the accepted terms shown finite, the
accepted terms left open, and, as a sanity check of Theorem 6, any rejected term shown finite.
It exits non-zero if an accepted term stays open or a rejected term is shown finite.
Plain Python 3, standard library only.  Adapted from a reviewer's independent checker.
"""
import re
import sys
import time

sys.setrecursionlimit(100000)
S = "S"


def load(path):
    src = open(path, encoding="utf-8").read()
    rows = [int(x) for x in re.search(r"def rows : List Nat := \[([0-9, ]*)\]", src).group(1).split(",")]
    acc = int(re.search(r"def accN : Nat := ([0-9]+)", src).group(1))
    phi = int(re.search(r"def phiN : Nat := ([0-9]+)", src).group(1))
    n = len(rows)
    tab = [[(rows[a] >> (8 * b)) & 255 for b in range(n)] for a in range(n)]
    return tab, [(acc >> d) & 1 for d in range(n)], [(phi >> (6 * d)) & 63 for d in range(n)]


TAB, ACC, PHI = load(sys.argv[1])
MEMO = {}  # id(term) -> (value, term); the term is kept alive so that its id is not reused


def h(t):
    if t == S:
        return 0
    r = MEMO.get(id(t))
    if r is None:
        v = TAB[h(t[0])][h(t[1])]
        MEMO[id(t)] = (v, t)
        return v
    return r[0]


def spine(t):
    args = []
    while t != S:
        args.append(t[1])
        t = t[0]
    return args[::-1]


class Out(Exception):
    pass


def hnf(t, fuel):
    """Head-reduce t to S, S a or S a b; return its items."""
    args = spine(t)
    while len(args) >= 3:
        fuel[0] -= 1
        if fuel[0] < 0:
            raise Out
        x, y, z = args[0], args[1], args[2]
        args = spine(x) + [z, (y, z)] + args[3:]
    return args


def bt(t, fuel, depth, maxdepth):
    if PHI[h(t)] == 36:
        return
    if depth > maxdepth:
        raise Out
    for a in hnf(t, fuel):
        bt(a, fuel, depth + 1, maxdepth)


def finite(t, f, d):
    MEMO.clear()
    try:
        bt(t, [f], 0, d)
        return True
    except (Out, RecursionError):
        return False


def terms(m):
    if m == 1:
        yield S
        return
    for k in range(1, m):
        for f in terms(k):
            for x in terms(m - k):
                yield (f, x)


def show(t):
    if t == S:
        return "S"
    f, x = t
    return show(f) + " " + (show(x) if x == S else "(" + show(x) + ")")


def main():
    nmax, f0, d0, f1, d1 = ([int(x) for x in sys.argv[2:7]] + [14, 20000, 60, 400000, 1000][len(sys.argv[2:7]):])
    print(f"caps: small {f0} steps / depth {d0}; big {f1} / {d1}", flush=True)
    bad = 0
    tot = {"acc": 0, "small": 0, "big": 0, "open": 0, "rej": 0, "rejfin": 0}
    t_start = time.time()
    for m in range(1, nmax + 1):
        c = {"acc": 0, "small": 0, "big": 0, "open": 0, "rej": 0, "rejfin": 0}
        retry = []
        for t in terms(m):
            MEMO.clear()
            a = ACC[h(t)]
            ok = finite(t, f0, d0)
            if a:
                c["acc"] += 1
                if ok:
                    c["small"] += 1
                else:
                    retry.append(t)
            else:
                c["rej"] += 1
                c["rejfin"] += ok
                if ok:
                    print("  REJECTED BUT FINITE:", show(t), flush=True)
        for t in retry:
            if finite(t, f1, d1):
                c["big"] += 1
            else:
                c["open"] += 1
                print("  OPEN:", show(t), flush=True)
        for k in tot:
            tot[k] += c[k]
        bad += c["open"] + c["rejfin"]
        print(f"size {m:2}: accepted {c['acc']:6} (finite: {c['small']} at small caps, {c['big']} at big caps;"
              f" open {c['open']}), rejected {c['rej']:5} (shown finite {c['rejfin']})"
              f"  [{time.time() - t_start:.0f}s]", flush=True)
    print(f"total: accepted {tot['acc']} (finite {tot['small'] + tot['big']}, of which {tot['big']} at big caps;"
          f" open {tot['open']}), rejected {tot['rej']} (shown finite {tot['rejfin']})", flush=True)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
