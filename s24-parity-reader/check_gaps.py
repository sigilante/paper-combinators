"""Recompute, from scratch, the gap table of S24 (the pure-S parity reader).

Usage:  python3 -I check_gaps.py [NMAX] [CAP]

Plain Python 3, standard library only; it shares no code with lean-ski or the research notes.
Terms are nested pairs over the atoms S, K (the end of the tape) and V1..V6 (the tail).  The
script runs head reduction S x y z r -> x z (y z) r on R (c1 (c2 (... (cL K)))) V1 ... V6, with
R = S (S S) S S S S, d = S, e = S (S (S (S S)) (S (S (S S) S))), and records N(w), the first step
after which K is at the head.  It stops with an error if a V_i reaches the head or the run halts.
It prints:
  1. the gaps of the cells of (de)^n, n = NMAX (default 40);
  2. for 2 <= n <= NMAX, the gaps of the probes e, ee, ed, de after (de)^n (the table of the paper);
  3. for 2 <= n <= 12, the gaps of e^k after (de)^n, k <= 6 (repeated readout; beyond Lean);
  4. for 2 <= n <= 12, the gaps of d e after (de)^n e^k, k <= 3 (beyond Lean);
  5. for 2 <= n <= 5, whether K reaches the head on (de)^n d d e within CAP steps (default 100,000).
Exits non-zero if a value of items 1-5 differs from the paper.
"""
import sys

S, K = "S", "K"
V = ["V%d" % i for i in range(1, 7)]


def ap(*ts):
    t = ts[0]
    for x in ts[1:]:
        t = (t, x)
    return t


A = ap(S, ap(S, S), S)
R = ap(S, ap(S, S), S, S, S, S)
d = S
e = ap(S, ap(S, ap(S, ap(S, S)), ap(S, ap(S, ap(S, S), S))))
CELL = {"d": d, "e": e}


def spine(t):
    """Head atom and argument list of t."""
    args = []
    while isinstance(t, tuple):
        args.append(t[1])
        t = t[0]
    args.reverse()
    return t, args


def tape(w, end):
    t = end
    for c in reversed(w):
        t = (CELL[c], t)
    return t


def arrival(w, cap):
    """First step N after which K heads R (tape w K) V1..V6; None if not within cap."""
    h, a = spine(ap(R, tape(w, K), *V))
    st = list(reversed(a))  # st[-1] is the first argument
    for n in range(1, cap + 1):
        if len(st) < 3:
            raise RuntimeError("run halts on %s" % w)
        x = st.pop()
        y = st.pop()
        z = st.pop()
        hx, ax = spine(x)
        st.append((y, z))
        st.append(z)
        st.extend(reversed(ax))
        if hx == K:
            return n
        if hx != S:
            raise RuntimeError("%s reaches the head on %s" % (hx, w))
    return None


def gaps(prefix, probe, cap):
    out, prev = [], arrival(prefix, cap)
    for i in range(1, len(probe) + 1):
        cur = arrival(prefix + probe[:i], cap)
        out.append(cur - prev)
        prev = cur
    return prev, out


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    bad = 0

    w = "de" * nmax
    first = arrival("", cap)
    _, g = gaps("", w, cap)
    print("1. N(empty) = %d; gaps of (de)^%d, one pair per line:" % (first, nmax))
    for k in range(nmax):
        print("   block %2d: d %2d, e %2d" % (k + 1, g[2 * k], g[2 * k + 1]))
    want = [18] + [1, 30, 1, 18] + [x for k in range(3, nmax + 1) for x in (1, 49 if k % 2 else 18)]
    if [first] + g != want:
        bad += 1
        print("   MISMATCH with 18; 1,30; 1,18; then 1,49 / 1,18 alternating")

    print("2. after (de)^n:      N      e    ee     ed     de")
    for n in range(2, nmax + 1):
        p = "de" * n
        N = arrival(p, cap)
        row = [gaps(p, y, cap)[1] for y in ("e", "ee", "ed", "de")]
        g1 = 12 if n % 2 == 0 else 11
        g2 = 49 if n % 2 == 0 else 18
        ok = row == [[g1], [g1, g1], [g1, 1], [1, g2]]
        bad += not ok
        print("   n = %2d  %6d  %5s %6s %6s %6s%s" % (
            n, N, *(",".join(map(str, r)) for r in row), "" if ok else "  MISMATCH"))

    print("3. e^k after (de)^n, k <= 6 (gaps of the e's):")
    for n in range(2, 13):
        g = gaps("de" * n, "e" * 6, cap)[1]
        ok = g == [12 if n % 2 == 0 else 11] * 6
        bad += not ok
        print("   n = %2d: %s%s" % (n, g, "" if ok else "  MISMATCH"))

    print("4. (de)^n e^k d e, k <= 3 (gaps of the final d e; the d's number n + 1 for every k):")
    for n in range(2, 13):
        g = [gaps("de" * n + "e" * k, "de", cap)[1] for k in range(4)]
        ok = g == [[1, 49 if n % 2 == 0 else 18]] * 4
        bad += not ok
        print("   n = %2d: %s%s" % (n, g, "" if ok else "  MISMATCH"))

    print("5. (de)^n d d e, cap %d:" % cap)
    for n in range(2, 6):
        p = "de" * n
        N = arrival(p, cap)
        r = [arrival(p + y, cap) for y in ("d", "dd", "dde")]
        ok = r[0] == N + 1 and r[1] == N + 2 and r[2] is None
        bad += not ok
        print("   n = %d: N((de)^n d) = %s, N(.. d d) = %s, N(.. d d e) = %s%s" % (
            n, r[0], r[1], "not within cap" if r[2] is None else r[2], "" if ok else "  MISMATCH"))

    print("mismatches: %d" % bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
