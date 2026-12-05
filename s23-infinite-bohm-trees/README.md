# S23: Rejection by a 226-State S-Algebra Certifies an Infinite Böhm Tree

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check scripts.

## Status of the claims

| Claim | Status |
|---|---|
| Well-definedness of BT (convertible terms have equal trees at every depth) | By hand, from Church–Rosser |
| Theorem 1 (S1): block ⊥ implies no hnf; block not ⊥ implies an hnf, reached by head reduction | Lean: `HnfS.no_hnf_of_bot`, `HnfSound.sound`, `HnfSound.sound_head` (S1) |
| Lemma 3 (finite BT implies FinBT) | By hand |
| Lemma 4 (certificate: S-law on 226³ triples, φ a homomorphism, conditions (iii), (iv)) | Lean, kernel evaluation: `MD.checks`, `MD.md_slaw` (904 S-law chunks in `Ski/FinBTK/`) |
| Lemma 5 (invariance, φ∘h = b, rejected terms have an hnf) | Lean: `MD.md_wsteps`, `MD.md_block`, `MD.rejected_hasHnf`; the clause "head reduction reaches one" in (c) composes `MD.rejected_hasHnf` with `HnfSound.sound_head` by hand |
| Theorem 6, first sentence (rejected implies ¬FinBT) | Lean: `MD.half_a : PureS t → isAcc (foldM t) = false → ¬ MD.FinBT t` |
| Theorem 6, second sentence (BT infinite) | By hand, from the Lean theorem and Lemma 3 |
| Remark 7 (a computable infinite path) | By hand, from Lemma 5(c); not stated in Lean |
| Example 8 (values; rejected terms of size 8) | Computed (`check_rejects.py`) |
| Table of Section 5 (rejected terms per size) | Computed (`check_rejects.py`) |
| Proposition 9 | Theorem 6 for one implication; the other computed by `check_finite.py` (every accepted term with \|t\| <= 14 has its BT expanded to the end; bot leaves via `MD.md_block` and `HnfS.no_hnf_of_bot`). Conditional only on the scripts' term enumeration, fold and head reduction. M_d was learned from this census, so the agreement is no evidence for Conjecture 10 |
| Recursive enumerability of FIN_BT (Section 6) | By hand, from Theorem 1 |
| Conjecture 10 (accepted implies finite BT) | Open; about 352,000 finite decisions on accepted terms by the research decider (hunts may overlap), no infinite one; about 1,044 undecided at the caps; 752 generated terms never decided |

Theorem numbers are those of the built PDF (one shared counter).

The Lean development is lean-ski v1.31.0 (PR #115): `Ski/FinBT.lean`, `FinBTBase.lean`,
`FinBTSem.lean`, `FinBTSlaw.lean`, `FinBTData.lean` and `Ski/FinBTK/` (117 files). `Ski/Audit.lean`
gates `MD.half_a` and 32 further `MD` declarations, and the S1 declarations above, to `propext` and
`Quot.sound`. The research scripts behind the evidence for Conjecture 10 are not distributed.

## check_rejects.py

Plain Python 3, standard library only. It reads the table from lean-ski's `Ski/FinBTData.lean`:

    python3 -I check_rejects.py PATH/TO/lean-ski/Ski/FinBTData.lean [NMAX]

It counts the closed S-terms of each size up to NMAX (default 14) and the rejected ones, by dynamic
programming over values; lists the rejected terms of size 8; and prints the values of Example 8.
It exits non-zero if a count differs from the paper. It runs in under a second and about 12 MB
(log: `check_rejects-out.txt`).

## check_finite.py

Plain Python 3, standard library only. It reads the same table:

    python3 -I check_finite.py PATH/TO/lean-ski/Ski/FinBTData.lean [NMAX F0 D0 F1 D1]

Defaults: NMAX 14; small caps 20,000 head steps and depth 60 per tree; big caps 400,000 and 1,000 for
the terms the small caps leave open. For every term of size <= NMAX it expands the Böhm tree by head
reduction, closing a node as bot when its M_d value lies over S1's block 36. It exits non-zero if an
accepted term stays open or a rejected term comes out finite. Result (`check_finite-out.txt`): all
1,024,380 accepted terms finite (46 of size 14 need the big caps), 0 open, 0 of the 9,032 rejected
terms finite. It takes about 18 s and 131 MB. It is adapted from a reviewer's independent checker.
