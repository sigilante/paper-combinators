# S23: Rejection by a 226-State S-Algebra Certifies an Infinite Böhm Tree

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim.

## Status of the claims

| Claim | Status |
|---|---|
| Theorem 1 (S1, Soundness): block not ⊥ implies an hnf | Lean: `HnfSound.sound` (S1) |
| Lemma 3 (finite BT implies FinBT) | By hand; uses Church–Rosser through the definition of BT |
| Lemma 4 (certificate: S-law on 226³ triples, φ a homomorphism, acceptance conditions (iii), (iv)) | Lean, kernel evaluation: `MD.checks`, `MD.md_slaw` |
| Lemma 5 (invariance, φ∘h = b, rejected terms have an hnf) | Lean: `MD.md_wsteps`, `MD.md_block`, `MD.rejected_hasHnf` |
| Theorem 6, first sentence (rejected implies ¬FinBT) | Lean: `MD.half_a : PureS t → isAcc (foldM t) = false → ¬ MD.FinBT t` |
| Theorem 6, second sentence (BT infinite) | By hand, from the Lean theorem and Lemma 3 |
| Remark 7 (a computable infinite path) | By hand; not stated in Lean |
| Example 8 (values of t0 and its reducts; the four rejected terms of size 8) | Computed from the table |
| Proposition 9, "if" | Theorem 6 |
| Proposition 9, "only if" (complete for \|t\| <= 14) | Computed with the research decider; conditional on its implementation of Waldmann's automaton (brute-force checked to \|t\| <= 10) and on the decider; M_d was learned from this census |
| Rejection counts per size (0 up to 7; 4, 19, 61, 227, 629, 2082, 6010) | Computed from the table by counting terms per value and size |
| Conjecture 10 (accepted implies finite BT) | Open; about 352,000 accepted-term decisions, none infinite (computed) |

Theorem numbers are those of the built PDF (one shared counter).

The Lean development is lean-ski v1.31.0 (PR #115): `Ski/FinBT.lean`, `FinBTBase.lean`,
`FinBTSem.lean`, `FinBTSlaw.lean`, `FinBTData.lean` and `Ski/FinBTK/` (117 files). `Ski/Audit.lean`
gates `MD.half_a` and 32 further `MD` declarations to `propext` and `Quot.sound`. The table in
`FinBTData.lean` is generated from the research table `lstar_d.json`. No check script ships with
this paper; the census scripts are research code and are not distributed.
