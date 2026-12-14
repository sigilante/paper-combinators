# S27: Fillers That Show the Parity or the Next Digit in the Parity Reader's Second Round

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| The output word C(n) | S26, Lemma 5 (computer-assisted) |
| After `(de)^m`, m >= 2, the reader is at an instance of the even or odd pattern | Lean, from S24: `ParityReader.even_state`, `odd_state`; recomputed with pointers (item 0) |
| Lemma 5 (symbolic runs: gaps, paths, holes, two zones) | By hand |
| Lemma 6 (the two patterns of Theorem 2) | Computer-assisted: finite symbolic runs (item 1). Not mechanized |
| Theorem 2 (n >= 3; parity of n in gaps and paths, independent of m for n >= 4) | By hand from Lemmas 5 and 6 |
| Theorem 3 (64 pairs of cells; n >= 3, m >= 2) | Computer-assisted: 20 certificates per pair (item 4), by Lemma 5 and induction |
| Theorem 4 (29 pairs; floor(n/2) mod 2, n >= 6) | Computer-assisted: certificates (item 5), by Lemma 5 and induction |
| Example 7 (terms, traces) | By hand, except the first reads of `b`, which the script runs (item 3) |
| Lemma 8 (convertible cells give the same paths), Proposition 9 (what the search covers) | By hand, from confluence and standardization |
| Section 5, counts of the search | Computed (`fillers`); the certified rows hold for every n >= 9 |
| Section 5, the 7564 censored ends at cap 20000 | Computed (`censored`). For 550 of them, at that cap: B^k is read for every k >= 1 (certificates from k >= 3; smaller k are prefixes of B^9), and Y S B^k is censored for every k >= 1 because Y S B is |

Statuses in Theorems 3 and 4 are at a cap of 5000 steps per read; whether a censored read ends is open.
Extracting C(n) from the reader's state, filling it and laying it out as a tape are done by hand, outside the calculus. Theorem numbers are those of the built PDF (one shared counter).

The Lean development is `Ski/ParityReader.lean` in lean-ski, release v1.32.0 (commit `b9c38fc`):
https://github.com/sigilante/lean-ski/releases/tag/v1.32.0.

## check_feedback.py

Plain Python 3, standard library only. The code for hash-consing and matching is taken from S26's script, `check_uniform.py`; the plain
reducer used for the direct runs is separate and uses neither.

    python3 -I check_feedback.py            # items 0-6: Theorems 2-4, Example 7, direct runs
    python3 -I check_feedback.py fillers    # Section 5; writes fillers.txt
    python3 -I check_feedback.py censored   # Section 5, the censored ends

Each mode compares its results with the values copied from the paper, *ends in `all checks: PASS`*, and exits non-zero
if a check fails. The modes take about ten seconds, half a minute and one minute, under 50 MB each. Logs:
`check_feedback-out.txt`, `check_feedback-fillers-out.txt`, `check_feedback-censored-out.txt`.

In the logs, `_0` and `_1` are holes; a start is `-` (a fresh start, the reader's first read event), `E`, `O` (after `(de)^m`, m even, odd),
`Ee`, `Oe` (the same followed by `e`); and a signature such as `-:aabb` gives, for that start, the data after
B^even, B^odd, Y S B^even, Y S B^odd, equal letters for equal statuses and gaps.

`spiral_fig.py` draws Figure 1 (`fig_spiral.tex`) from the terms of `check_feedback.py`, parses the drawing back into the term, and compares the arrivals and step
numbers with the plain reducer. Run it as `python3 -I spiral_fig.py`.

`fillers.txt` lists the 62 shapes whose data depend on n (T2: 1, T3: 32, T4: 29, by the theorem that covers them) and the 140 without a
certificate. Letters other than S are holes: any closed S-term may be put there.
