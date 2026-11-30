# S20: A Silent Binary Counter: Firing Is Not Invariant Under Head Steps of the Combinator S

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file says how to run the checks.

## Scripts

Both scripts are plain Python 3 with no imports beyond the standard library. Run them from this
directory:

    python3 -I check_fireskip.py [REVS]
    python3 -I counter_fig.py

`REVS` (default 16382 = 2^14 - 2) is the number of revolutions of the direct run that are checked.
The default run takes under a second and peaks near 60 MB.

### check_fireskip.py

It has its own hash-consed terms and frame machine, with `S` and the free variables `X`, `c`, `u`,
`V`, `W` as atoms; a step whose seat is headed by a free variable raises an error. Every check is an
assertion. In order, it checks:

1. Lemma 5 (opening): the first seven steps from `[tw7, S, X, c]` with `X`, `c` free, their seats,
   and that `b7` is not `F`; the eighth step has seat `b7`, headed by the free `X`, so it is checked
   only as `args(b7) = args(X) ++ [b2, b4, b6]` for four concrete `X`;
2. Lemma 6 (descent): the `2j` steps from `args(P_j) ++ [u]` with `u` free, for `j <= 12`;
3. Theorem 7 (one revolution), with `c` free and a free sentinel `W` below it, on all 3626 counter
   terms with base `P_k` or `A_k` (`k <= 6`) and at most three layers `G_j` (`j <= 5`, in any order):
   the length `g(X)`, the frame `[tw7, S, next(X)] ++ tl(X, c) ++ [W]`, no seat `F`, no seat `tw7`
   before the end, and, before every step, at least three entries at or above `c`, so that no step
   reads below `c` (a step reads exactly the top three entries);
4. the direct run of `[tw8, tw8, S, V, W]` for `REVS` revolutions, a revolution ending at the next
   seat `tw7`: at each revolution the state `X_i` decoded from the term against Theorem 10 and against
   `next(X_{i-1})`, the entry `c_i` against Lean's `tl`, the length against Corollary 11
   (`9 + 2 v2(i+2)`, or `2m + 6` when `i + 2 = 2^m`), the step count `T(n)`, that no seat is `F` or
   contains `V` or `W`, and, before every step, at least three entries at or above `c_i`, so that no
   step reads below `c_i`;
5. the witness: `S F S S S` has seat `F` at step 0, and its head reduct `F S (S S) S` has the frame
   `[tw8, tw8, S, S S, S]`.

At the default bound the direct run makes 180,138 steps, and its final frame has 98,219 entries.
In parts 3 and 4 the least number of entries at or above `c` before a step is exactly 3, so the
bound is tight: step 8 of every revolution reads `c` itself.
The first lengths are

    8 9 10 9 11 9 12 9 11 9 13 9 11 9 14 9 11 9 13 9 11 9 15 9 11 9 13 9 11 9

### counter_fig.py

It draws Figure 1 into `fig_counter.tex`. It takes the states and lengths of revolutions 0-62 from
the direct run of `check_fireskip.py` (decoded from the terms, not from the closed form), checks
them against Theorem 10, emits the picture, reads it back, and checks that its cells, base bands and
bars are exactly those states and lengths.

## Lean

The module `Ski/FireSkip.lean` of lean-ski, version 1.27.0 (forthcoming), proves Lemmas 4-6,
Theorems 7 and 8, `skip_deposit` (Remark 9, first nine steps), Corollary 12, the first claim of
Corollary 13 and Corollary 14. Its main theorems are `skip_silent_eternal`, `fire_not_step_closed`,
`not_step_invariant` and `no_fold_recognizer`. Every declaration of the module is in the axiom gate
`Ski/Audit.lean`, which admits only `propext` and `Quot.sound`. Theorem 10, Corollary 11 and the
statement about general models in Corollary 13 are proved by hand only. The version number is set
once, in the macro `\leanver` of `main.tex`.
