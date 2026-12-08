# S26: Sixty-Four Uniform Readings That Lose the Parity Reader's Count

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| The reader reads `(de)^n`, n >= 2, and ends at an instance of the even or odd pattern | Lean, from S24: `ParityReader.even_state`, `odd_state` |
| Bridge from completed reads to first arrivals of `K` | Lean, from S24: `Run.terms`, `Run.firstK` |
| The read of `e` after `wd` takes more than 5000 head steps | By hand from `Run.terms` and Lemma 6 |
| Lemma 4 (symbolic runs hold for all instances) | By hand |
| Lemma 5 (the output word C(n), all n >= 2) | Computer-assisted: two base runs and two symbolic runs (`check_uniform.py`, item 1), then induction by hand |
| Lemma 6 (certificates for the 64 tables: 12 base runs, 1 closure run, 6 probe runs each) | Computer-assisted: finite symbolic runs (`check_uniform.py`, item 2); extended to all instances by Lemma 4. Not mechanized |
| Theorem 2 (n >= 5; gaps independent of n; `de` up to 5000 steps) | By hand from Lemmas 5, 6 and S24 |
| Corollary 3 (a reading that depends on n shows the parity: 31/49) | By hand from Theorem 2 |
| Example 7 (pattern and one-block closure for T = (e,e,e,e)) | Computed (`check_uniform.py`, item 2) |
| The other 561 tables over five cells have a read of more than 5000 steps, every n >= 8 | Computed for n = 8..11 (item 3); larger n by the prefix remark in Section 4. Whether these reads end: open |
| Census over 11 cells: 12,337 censored; 1228 certified; 1012 uncertified, with the same probe gaps for n = 8..15; 64 with gaps that vary with n | Computed (`wide`) |
| The 1012: for 780 the started reader is certified for every n >= 5; for 860 the status of u after (de)^n or (de)^n e (cap 5000) depends on n mod 4; for the 780 the whole word is read in the finished classes, and for 100 of these the status shows the parity of n | Computed (`wide`: symbolic runs); all n >= 5 by Lemma 4, the closure run and S24 |
| For those 100, the word and not the state supplies the parity | Computed (`wide`: words of n = 8..15 after (de)^m, (de)^m e, m = 8..11) |
| Every pointer read as `S S (S S)`: word read for n = 6..25, gap of `e` 25n+73 / 25n+70 | Computed (item 5) |
| Passes over the old tape (n = 12, 13); replacements (n = 10..13); `dde`-free words of length at most 8 | Computed (`boundary`) |

Theorem numbers are those of the built PDF (one shared counter). No claim uses classical reasoning.

The Lean development is `Ski/ParityReader.lean` in lean-ski, release v1.32.0 (commit `b9c38fc`):
https://github.com/sigilante/lean-ski/releases/tag/v1.32.0.

## check_uniform.py

Plain Python 3, standard library only; it shares no code with lean-ski or the research scripts.

    python3 -I check_uniform.py            # items 1-5; exits non-zero if a check fails
    python3 -I check_uniform.py boundary   # Section 4, S S (S S)
    python3 -I check_uniform.py wide       # Section 4, 11-cell census

The default mode compares its results with Lemma 5, the table of Theorem 2, Corollary 3, Example 7 and the gaps
25n+73 / 25n+70 copied from the paper. *Its last line is `all checks: PASS`.* The other two modes only print.

The default mode takes about five seconds, `boundary` about half a minute and `wide` several minutes; each
uses under 50 MB. Logs: `check_uniform-out.txt`, `check_uniform-boundary-out.txt`,
`check_uniform-wide-out.txt`. Item 4 compares the symbolic results with a separate reducer on the
concrete terms.
