# S25: Pure S Cannot Count and Keep Reading on a Bare List

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Lemma 2 (substitution commutes with head steps) | By hand (one line) |
| Lemma 3 (prefixes: the run of `w` is the run of a prefix `v` with the cells of `w` substituted, up to `node(v)`) | By hand, from Lemma 2. This is the transfer of runs between word lengths; Lean's `BareShift.shift` is for one fixed word length only |
| Definition 4 (trace, admissible datum; time and seat data) | Definition |
| Theorem 5 (an eventually periodic column with least period >= 2 is not continued for any n >= 5) | By hand, on the Lean leaves of Theorem 6 |
| Theorem 6 (a) `S a b S^K`, `a != S`, has no hnf for some K <= 5 | Lean: `HnfDeath.D_fold` |
| Theorem 6 (b) a cyclic chain with a cell other than `S` reaches a prefix without hnf, K <= 8s | Lean: `HnfDeath.liveS_fold` |
| Theorem 6 (c) `J S^N e c c'`, `J` in L, N >= 4, `e != S`, `c, c'` in `{S, e}`, has no hnf | Lean: `HnfDeath.depth2` (via `HnfDeath.fold_InL_four`); exactly three cells after `J S^N` |
| Lemma 7 (a node needs an hnf of the program; no hnf, no node of any extension) | By hand. Machine form in Lean: `BareShift.closed_death`, `BareShift.closed_death_none`, `BareShift.live_iff` (not used by the proof) |
| Lemma 8 (head predecessors of L are in L) | By hand |
| Proposition 9 (a chain with a node for every n has only `S` cells and `t_x` in L) | By hand from Theorem 6 (a), (b) and Lemmas 3, 7, 8. Lean `BareShift.chain_not_live` is the machine form of the first step for an empty prefix |
| Lemma 10 (the chain node `W1 W2 (Lambda_N W1 W2)`, `Lambda_N = H S^(N-2)`) | By hand (computation) |
| Lemma 11 (the chain column is constant) | By hand |
| Lemma 12 (closed top: `r` closed arguments delay a variable head by `r - 1` steps) | By hand |
| Lemma 13 (the `e` column is not eventually periodic with least period >= 2) | By hand. **Classical** case split on the symbolic run Sigma (removable, since the statement is a negation). The run with the opaque variable `O` is Lemma 2, not mechanized |
| Lemma 14 (live column) | By hand |
| Lemma 15 (shape: after a chain of length >= 4, a read probe has at most `e c` after its `d`s, a continued one at most `e`) | By hand from Theorem 6 (c) and Lemma 7. Machine form of the death step in Lean: `BareShift.depth2_no_read_prefix` (not used) |
| Corollary 16 (forms (T) and (W)) | By hand from Theorem 5 |
| Proposition 17 (a counterexample to (L) has `y = d^a e c` and chain length <= 3 at both members of its pair) | By hand |
| Example 18 (no reader, `d = S`, `e = S S`: the seat datum of `S^n e e` has least period 2, n >= 3; not continued for n >= 5) | By hand; the death step is Lean `HnfDeath.ex_drain`. Computed for n <= 60 (`check_bare.py`) |
| Form (L) for every cell | Open (closing paragraph). The paper states without proof that unpublished arguments indicate (L) for cells of at most 10 leaves and for even right combs |
| Lemmas 10, 11, 13 on concrete terms (readers <= 4 leaves or none, prefixes <= 2 letters with `t_x` in L, cells `e` of 2-6 leaves, N <= 24) | Computed (`check_bare.py`); a check, not part of a proof |

Theorem numbers are those of the built PDF (one shared counter). The datum is defined by cases on
whether a node exists, which uses excluded middle; so does the case split in Lemma 13. Nothing is
called mechanized: the theorem is a hand proof whose facts about terms without head normal form are
Lean theorems.

The Lean declarations are in lean-ski release v1.35.0 (commit `82b9936`):
https://github.com/sigilante/lean-ski/releases/tag/v1.35.0, modules `Ski/HnfDeath.lean`,
`Ski/BareShift.lean`, `Ski/BareLookahead.lean`. `Ski/Audit.lean` gates every cited declaration to
`propext` and `Quot.sound`. None of the cited `HnfDeath` theorems uses `HnfSound.sound`.

## check_bare.py

Plain Python 3, standard library only; it shares no code with lean-ski or the research scripts.

    python3 -I check_bare.py [EMAX] [NMAX] [CAP]

Defaults: EMAX 6 (leaves of the cell `e`), NMAX 24 (chain length), CAP 4000 (head steps per run).
It runs bare runs on concrete terms with coloured leaves and checks Example 18 for 3 <= n <= 60, the
chain node (Lemma 10) and the chain column (Lemma 11), and the cases (A) and (C) of Lemma 13 (the
segment equals the symbolic run's when Sigma reads without seating; every read after a seat has gap
>= g0 + N - 3). It exits non-zero on any mismatch. The least slack of the bound in case (C) is 2, so
the bound `g0 + N - 1` would also pass and `g0 + N` would fail. It takes about 30 seconds and
under 20 MB (log: `check_bare-out.txt`).
