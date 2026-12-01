# S21: Pure S on Closed Data: Unfired Inputs Are Variables

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Theorem 2 (prefix theorem), Lemma 3 (one step) | Lean: `ColourOrd.prefix_proj`, `ColourOrd.proj_step`, `ColourOrd.proj_steps` (lean-ski v1.29.0, `Ski/PrefixThm.lean`) |
| Corollary 4 (CP, W, NOB, Q, E, ORD for the unfired data) | Lean: `ColourOrd.prefix_good`, `ColourOrd.prefix_w_nob`, via `Routing.good_reach` and `Routing.Dom` |
| Example 5 (S19's laundering example is in-order computation) | Pencil |
| Proposition 7 (L1, the per-occurrence law, is false: t = S(SS)S, D = S, S, S) | Computed (`check_lawh.py l1`) and checked by hand |
| Conjecture 8 (Law M) | Open |
| Lemma 9 (closing a variable by a closed term keeps W0 and NOB0) | Pencil |
| Per-colour reading: Law M implies it; for head runs it implies Law M (§4.2) | Pencil |
| Proposition 11 (Law H implies Law M for head runs) | Pencil |
| Lemma 12 (moves of O are size non-decreasing) | Pencil |
| Proposition 13 (Law H at every reachable head-mode frame of size <= 16, K >= 2; size <= 17, K >= 3) | Computed, exhaustive by Lemma 12 (`check_lawh.py`); vacuous for K >= N |
| Corollary 14 (Law M for head runs, and the per-colour reading, at every frame of size <= 16) | Pencil from Proposition 11, Lemma 9 and Proposition 13 |
| Theorem 15, Appendix A (data without hnf never act on their surroundings: no redex crosses their boundary) | Pencil (one simultaneous induction on (a) and (b)) |
| Remark 16, Appendix A (prefix theorem at any position, internal steps invisible) | Pencil |
| Proposition 17, Appendix B (Garden of Eden: all node clauses hold, W fails after four moves, two openings and two steps; no predecessor) | Pencil, and computed for the 35 relabelings in head and any-position mode |
| Law H at any position (any-position reading), Law M beyond head runs | Open; not covered by the computation |
| Universality of pure S | Not decided by anything here |

Theorem numbers are those of the built PDF (one shared counter). Law H itself is open; the
computation is bounded by size.

The Lean module is gated in `Ski/Audit.lean` of lean-ski v1.29.0 (propext and Quot.sound only, for
all 25 declarations of `Ski/PrefixThm.lean`), which pins the statements of `prefix_proj`,
`prefix_good`, `prefix_w_nob`, `proj_step` and `proj_steps`. Its hypothesis `LStepsLe m` forbids
every contraction of a leaf of colour above m, internal steps of a datum included.

## check_lawh.py

Plain Python 3, standard library only. Run it from this directory:

    python3 -I check_lawh.py all          # self-test, l1, eden, then the exhaustive closures
    python3 -I check_lawh.py selftest
    python3 -I check_lawh.py l1
    python3 -I check_lawh.py eden
    python3 -I check_lawh.py lawh K N [any]

`all` takes about a minute (39-65 s observed) and peaks at about 500 MB (log: `check_lawh-out.txt`). Terms are Polish-notation strings
over `S`, `.` (application) and the boxes `a`..`z` (x1..x26), so head steps and openings are string
operations.

What it checks:

1. **Self-test.** The clause detectors (CP, W, NOB, DOM = ORD, Q, E) on hand-made terms, positive and
   negative; the inverse moves against the forward moves on the closures K = 3, 4 at size <= 9
   (0 mismatches); a regression against the independent implementation used in the research notes:
   K = 2, 3, 4 at size <= 13 give 46,037, 16,865 and 6,099 reachable frames, exactly; and the
   control, rule `any` (x1 may open too), which must find a W failure (it does, at size 11).
2. **l1.** The head run of S(SS)S x1 x2 x3 with D = S, S, S, opened per occurrence (L1) and per
   colour (L1c). Every frame, with boxes replaced by S, is checked against the run of the closed
   term. L1 fails W at frame 8 and NOB at frame 9; the per-colour reading has no W0/NOB0 failure in
   its first twelve frames.
3. **eden.** The term x2 (x2 (S x2) x3) (x1 x2 x3) x4: no clause fails; none of its 35
   order-preserving relabelings into x1..x8 fixing x1 has a predecessor in head mode or in
   all-position mode; its O run (each head box x_j, j >= 2, opened to S) fails Q, then W, then NOB.
4. **lawh.** The forward closure of O in head mode from every start t x1 .. xK with |t| <= N - K, every
   head step, and every opening of a head box x_j (j >= 2) to every closed D of every size that keeps
   the frame within size N. By size monotonicity (Lemma 12) this is every reachable frame of size
   <= N, with no cap on steps or openings. `all` runs K = 2..15 at N = 16 and K = 3..16 at N = 17.

Results (`check_lawh-out.txt`): 0 CP/W/NOB/DOM failures in every run. Largest runs: K = 2, N = 16:
1,944,909 frames; K = 3, N = 17: 2,375,041 frames. Q and E do fail at some reachable frames (K = 3,
N = 16: 207 and 23), so S19's full invariant does not extend to O.

Scope: head mode only; size <= 16 for every K >= 2 and <= 17 for K >= 3 (K = 2 at size 17 does not fit
in 1 GB with this script). The research notes report the same counts at size <= 16 for K = 3..6 and
size <= 15 for K = 2 from an independent implementation; this script reproduces those (the K = 2 count at size 15, 551,202, with `check_lawh.py lawh 2 15`, which `all` does not run) and extends
K = 2 to 16 and K >= 3 to 17. The K = 2 row at size 16, the rows K = 7..15 at size 16 and all size-17
rows rest on this script alone. "Every K" is complete because a start t x1 .. xK has size >= K + 1, so
for K >= N no frame of size <= N exists and the claim is vacuous.
