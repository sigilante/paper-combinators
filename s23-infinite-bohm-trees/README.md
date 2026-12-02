# S23: Rejection by a 226-State S-Algebra Certifies an Infinite Böhm Tree

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Well-definedness of BT (convertible terms have equal trees at every depth) | By hand, from Church–Rosser |
| Theorem 1 (S1): block ⊥ implies no hnf; block not ⊥ implies an hnf, reached by head reduction | Lean: `HnfS.no_hnf_of_bot`, `HnfSound.sound`, `HnfSound.sound_head` (S1) |
| Lemma 3 (finite BT implies FinBT) | By hand |
| Lemma 4 (certificate: S-law on 226³ triples, φ a homomorphism, conditions (iii), (iv)) | Lean, kernel evaluation: `MD.checks`, `MD.md_slaw` (904 S-law chunks in `Ski/FinBTK/`) |
| Lemma 5 (invariance, φ∘h = b, rejected terms have an hnf) | Lean: `MD.md_wsteps`, `MD.md_block`, `MD.rejected_hasHnf`; the head-reduction clause of (c) via `HnfSound.sound_head` |
| Theorem 6, first sentence (rejected implies ¬FinBT) | Lean: `MD.half_a : PureS t → isAcc (foldM t) = false → ¬ MD.FinBT t` |
| Theorem 6, second sentence (BT infinite) | By hand, from the Lean theorem and Lemma 3 |
| Remark 7 (a computable infinite path) | By hand, from Lemma 5(c); not stated in Lean |
| Example 8 (values; rejected terms of size 8) | Computed (`check_rejects.py`) |
| Table of Section 5 (rejected terms per size) | Computed (`check_rejects.py`) |
| Proposition 9 | Theorem 6 for one implication; the other computed by the research census procedure, conditional on Waldmann's theorem as transcribed from *Dance* Fig. 11 (agrees with brute force on every term of size <= 9 and in counts at size 10; brute-force non-normalization is cap-based) and on the procedure's fold, head reduction and term enumeration. M_d was learned from this census |
| Conjecture 10 (accepted implies finite BT) | Open; about 352,000 accepted terms given a finite verdict, none infinite; about 1,044 undecided at the caps; 752 generated terms never run |

Theorem numbers are those of the built PDF (one shared counter).

The Lean development is lean-ski v1.31.0 (PR #115): `Ski/FinBT.lean`, `FinBTBase.lean`,
`FinBTSem.lean`, `FinBTSlaw.lean`, `FinBTData.lean` and `Ski/FinBTK/` (117 files). `Ski/Audit.lean`
gates `MD.half_a` and 32 further `MD` declarations, and the S1 declarations above, to `propext` and
`Quot.sound`. The census scripts are research code and are not distributed.

## check_rejects.py

Plain Python 3, standard library only. It reads the table from lean-ski's `Ski/FinBTData.lean`:

    python3 -I check_rejects.py PATH/TO/lean-ski/Ski/FinBTData.lean [NMAX]

It counts the closed S-terms of each size up to NMAX (default 14) and the rejected ones, by dynamic
programming over values; lists the rejected terms of size 8; and prints the values of Example 8.
It exits non-zero if a count differs from the paper. It runs in under a second and about 12 MB
(log: `check_rejects-out.txt`).
