# S18: The Head Run of the Smallest Non-Normalizing S-Term, and a Criterion for Freezing to Bounded Depth

`main.tex` is the paper; `make` builds `main.pdf` and `anc/reachability.pdf` with latexmk. This file holds the data and the
details of the checks that the paper moved out of its text.

## Scripts

Both scripts are plain Python 3 with no imports beyond the standard library. Run them from `~/Code/ski`
under the memory guard:

    notes/checks/s4/gcert/guard.sh 1000 python3 -I <this dir>/check_wb.py [MOVES]
    notes/checks/s4/gcert/guard.sh 1000 python3 -I <this dir>/spiral_fig.py

`MOVES` (default 500000) is the number of moves of the run of B checked against Table 1.

### check_wb.py

It has its own head reducer and a copy of the block table of S1 (`blockTable` in `Ski/HnfS.lean` of
lean-ski; the same copy as S17's `check_sep.py`). Every check is an assertion. In order, it checks:

1. the table: 38 x 38, the S-law, bot = 36 absorbing on the left, `S a` and `S a b` never of block bot;
2. `W = S S S (S S) S S` head-reduces in 8 steps to `S A B`, with the sizes of the paper; among the 197
   closed terms of size at most 7 exactly `W` and `S (S S) S S S S` have no normal form, and all have an
   hnf;
3. Lemma 3 (the three head runs) on a variable `z`, every intermediate term as printed and every
   intermediate stem reaching an hnf in at most two head steps; and its instances for j < 30
   (`Q_j` of the paper is `W` in `VUW(j)` of the script, and `Wj` in the Lean);
4. the prelude (Theorem 4(a)) and its tooth kinds;
5. every move from 31 to MOVES against Table 1, by computing first stable frames on the raw run, with
   `M_j` and `T_j` checked at each phase start;
6. the kind of every tooth;
7. the blocks used in the proof of Theorem 4(c);
8. `|x_j| = 38 * 2^j - 14` for j < 200;
9. the freeze times of `W` under parallel-outermost reduction for d <= 12.

On the raw run a frame counts as stable only if its stem has block bot (no hnf, by
`HnfS.no_hnf_of_bot`), and as unstable only if head reduction of its stem is seen to reach an hnf, so
every cut is certified on both sides.

At the default 5 x 10^5 moves the run covers phases 0-701 and part of phase 702, 509,184 head steps
(the figures of the run at commit 6c6133a). The rerun for this revision used 20,000 moves (phases
0-135 and part of 136, 21,826 head steps); all checks passed, peak 44 MB.

### spiral_fig.py

It draws Figure 1 into `fig_spiral.tex`, reads the drawing back, and checks that each picture is `x_j`
exactly, with orange rings at the roots of the two occurrences of `x_{j-1}` (of `a` in `x_0`).

## The prelude (Theorem 4(a))

The first 30 moves of the run of B take 80 head steps and end in the state `P_30 = x_0 (S x_0)`.

Head steps `s_1, ..., s_30`, in groups of ten:

    8 0 5 0 3 0 9 0 5 5 | 0 5 0 0 4 0 10 0 5 0 | 0 5 0 5 6 0 5 0 0 0

Tooth kinds (the script writes B, X, N for the paper's kappa_bot, kappa_X, kappa_N):

    BXXBBNBBXB BXBBBNBBXB XBNXBBXBXN

In particular `tau_6 = S A` and `tau_30 = S x_0`. The script prints every prelude move with its steps,
kind, tooth size and state.

## Freeze times (Section 4)

Along the parallel-outermost strategy the freeze times `m(W, d)` for d = 1, ..., 12 are

    8, 16, 16, 21, 21, 24, 28, 33, 37, 38, 43, 47

The first is the eight head steps from `W` to `S A B`.

## Lean

The Lean lemmas cited (`Phi.hasHnf_iff_head`, `HnfS.no_hnf_of_bot`, `HnfSound.sound`,
`InfSN.not_weakInf`) are in lean-ski version 1.26.0 and in its axiom gate `Ski/Audit.lean`, which admits
only `propext` and `Quot.sound`. The module `Ski/SmallestDivergent.lean` (version 1.26.0) mechanizes the
head runs, the block facts of Theorem 4 and Corollary 5 (`B_no_nf`, `SAB_no_nf`, `W_no_nf`); the paper's Data availability section states its scope.

## Ancillary note

`anc/reachability.tex` (built to `anc/reachability.pdf`) states the rational-reachability question,
observers and traces, and the choice of Gross-Knuth reduction as the canonical strategy, so that the
paper's Section 4 and Corollary 8 stand without unpublished sources.
