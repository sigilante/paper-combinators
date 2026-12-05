# S25: Pure S Cannot Count and Keep Reading on a Bare List

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim, the Lean declarations behind it, and how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Lemma 2 (substitution, under any map of colours, commutes with head steps) | By hand (one line) |
| Lemma 3 (prefixes: the run of `w` is the run of a prefix `v` with the cells of `w` substituted, up to `node(v)`) | By hand, from Lemma 2. This is the transfer of runs between word lengths; Lean's `BareShift.shift` is for one fixed word length only |
| Definition 4 (trace, admissible datum; time and seat data) | Definition (by cases on whether a node exists: excluded middle) |
| Theorem 5 (an eventually periodic column with least period >= 2: for n >= 5 no extension `x u^n y z`, `z` nonempty, is read) | By hand, on the Lean leaves of Theorem 6 |
| Theorem 6 (a) `S a b S^K`, `a != S`, has no hnf for some K <= 5 | Lean: `HnfDeath.D_fold` |
| Theorem 6 (b) a cyclic chain with a cell other than `S` reaches a prefix without hnf, K <= 8s | Lean: `HnfDeath.liveS_fold` (a rank induction plus finite checks) |
| Theorem 6 (c) `J S^N e c c'`, `J` in L, N >= 4, `e != S`, `c, c'` in `{S, e}`, has no hnf | Lean: `HnfDeath.depth2` (via `HnfDeath.fold_InL_four`); exactly three cells after `J S^N` |
| Lemma 7 (a node needs an hnf of the program; no hnf, no node of any extension) | By hand. Machine forms in Lean (not used by the proof): see below |
| Lemma 8 (head predecessors of L are in L) | By hand |
| Proposition 9 (a chain with a node for every n has only `S` cells and `t_x` in L) | By hand from Theorem 6 (a), (b) and Lemmas 3, 7, 8 |
| Lemma 10 (the chain node `W1 W2 (Lambda_N W1 W2)`, `Lambda_N = H S^(N-2)`) | By hand (computation) |
| Lemma 11 (the chain column is constant) | By hand |
| Lemma 12 (closed top: `r` closed arguments delay a variable head by `r - 1` steps) | By hand |
| Lemma 13 (the `e` column is not eventually periodic with least period >= 2) | By hand. **Classical** case split on the symbolic run Sigma. The run with the opaque variable `O` and the symbolic colour of `e` is Lemma 2, not mechanized |
| Lemma 14 (live column) | By hand. **Classical** (excluded middle on whether a node exists) |
| Lemma 15 (shape) | By hand from Theorem 6 (c) and Lemma 7 |
| Corollary 16 (forms (T) and (W)) | By hand from Theorem 5 |
| Proposition 17 (a counterexample to (L) has `y = d^a e c` and chain length <= 3 at both members of its pair) | By hand |
| Example 18 (no reader, `d = S`, `e = S S`: `S^n e e` is read, its seat datum has least period 2, n >= 3; not continued for n >= 5) | By hand; the death step is Lean `HnfDeath.ex_drain`. Computed for n <= 60 (`check_bare.py`) |
| Form (L) | Open |

Theorem numbers are those of the built PDF (one shared counter). The classical steps (the datum's
definition, Lemmas 13 and 14) serve only Theorem 5 and Corollary 16, which are negations, and
Proposition 17, whose conclusions are decidable. The theorem is a hand proof whose facts about terms
without head normal form are Lean theorems; it is not mechanized.

Not part of the paper: a hand argument for the right combs with an even number of leaves and an
exhaustive computation over cells of at most 10 leaves (research notes, not reviewed in final form)
indicate that (L) holds for those cells.

## Lean

lean-ski release v1.35.0 (commit `82b9936`):
https://github.com/sigilante/lean-ski/releases/tag/v1.35.0. `Ski/Audit.lean` gates every declaration
named here to `propext` and `Quot.sound`.

* `Ski/HnfDeath.lean`: `HnfDeath.D_fold`, `HnfDeath.liveS_fold`, `HnfDeath.depth2`
  (Theorem 6), `HnfDeath.ex_drain` (Example 18). Each shows that the fold is ⊥ using finite checks
  on the block table (`decide +kernel`); `liveS_fold` is an induction on a rank of the blocks.
  None of them uses `HnfSound.sound`.
* `Ski/BareLookahead.lean` models the bare run as a lazy machine that appends a variable when the
  head `S` has fewer than three arguments.
* `Ski/BareShift.lean`, on that machine (corroboration only; the paper does not use these):
  * `BareShift.shift`: at a fixed word length `m`, the machine's steps are the head steps of
    `t_w x_{m+1} x_{m+2} ...`. It relates no two word lengths; Lemma 3 is by hand.
  * `BareShift.closed_death` (`closed_death_none` for no reader): the case "`t_w` has no hnf" of
    Lemma 7(b), for a single word.
  * `BareShift.live_iff`: the run is `Live` (its known prefix is unbounded; equivalently, by
    `BareShift.live_iff_reads`, it makes unboundedly many reads) iff every program `t_w` along it
    has an hnf.
  * `BareShift.chain_not_live`: with `t_x` as the machine's reader, a cyclic chain with a cell
    other than `S` is not `Live` (the first step of Proposition 9).
  * `BareShift.depth2_no_read_prefix`: the death step of Lemma 15.

Not in Lean: every lemma, proposition, theorem and corollary of the paper as stated there (Lemma 7
only in the machine forms above), and the computation in Example 18. In particular the passage
from the symbolic run Sigma to the concrete runs in Lemma 13 is not mechanized.

## check_bare.py

Plain Python 3, standard library only; it shares no code with lean-ski or the research scripts.

    python3 -I check_bare.py [EMAX] [NMAX] [CAP]

Defaults: EMAX 6 (leaves of the cell `e`), NMAX 24 (chain length), CAP 4000 (head steps per run).
Scope: every reader of at most four leaves or none, every prefix `x` of at most two letters with
`t_x` in L, every cell `e` of 2 to 6 leaves. It checks:

* Example 18 for 3 <= n <= 60;
* the chain node (Lemma 10) for 2 <= N <= 24 (30,245 nodes);
* the chain column (Lemma 11) for 3 <= N <= 24 (28,930 segments);
* the cases (A) and (C) of Lemma 13: when Sigma reads without seating `O`, the concrete segment
  equals Sigma's; when Sigma seats `O` after g0 steps, every concrete read of `e` has gap
  >= g0 + N - 3 (6,801 reads; least slack 2, so the bound g0 + N would fail). Every Sigma in scope
  reaches a variable head within the cap (47 read, 17 seat). Of the 30,245 `e` segments, 1,088 are
  censored at the cap; all lie in case (C) (a censored segment in case (A) would be a mismatch) and
  are checked only when read.

It exits non-zero on any mismatch. It takes about 30 seconds and under 20 MB (log:
`check_bare-out.txt`). It is a check, not part of a proof.
