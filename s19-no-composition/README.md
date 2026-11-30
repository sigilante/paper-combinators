# S19: Pure S Cannot Compose Its Inputs

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file holds the details of the
check that the paper moved out of its text.

## Status of the claims

| Claim | Status | Credit |
|---|---|---|
| Lemma 3 (closed prefix), Theorem 5 (W and NOB), Corollary 7 (no B) | Lean (`Routing.shape`, `Routing.shape_item`, `Routing.theorem_W`, `Routing.nob`, `Routing.no_B`; all four clauses as the invariant `Routing.Good`, established at every node of every reduct by `Routing.good_reach`) | New as far as the literature check found; HRM cannot give it since B is HRM. |
| Lemma 6 (no step makes a term hungry) | Lean (`Routing.mono`), under the full invariant `Good` rather than the closed-prefix condition alone | Ours. |
| Lemma 9 (ORD: the largest variable never decreases along a spine) | Lean (`Routing.ord`; `Routing.no_order_break` for items, the head case by `ord`) | Known in substance as the hereditary right-maximal (HRM) invariant (Trigg-Hindley-Bunder 1994, Def. 2.4, for combinatory terms; Bunder 1996, §8, and Broda-Damas-Finger-Silva e Silva 2004, Def. 2.2, Prop. 2.3, Property 2.4, for λ-terms; Padovani 2013). It also follows for distinct variables from THB Lemma 3.2 and Def. 3.4 by simulating S-steps. Ours: the statement for weak reduction of pure S, its direct proof and the mechanization. |
| Corollary 10 (no C, no T, even up to junk anywhere) | Lean (`Routing.no_C`, `no_junk_C`, `no_T`, `no_T_var`) | Exact forms immediate from HRM; junk forms one line further. |
| Theorem 11 (no realizer of I up to tail junk with m >= 3) | Pencil | Follows from the proof of the Visser-van Oostrom theorem in Dance of the Starlings (Barendregt-Endrullis-Klop-Waldmann 2017, Thm. 22 via Prop. 25); ours only as a realization statement. |
| Theorem 12(a) (I realized up to tail junk with m = 0, 1, 2) | Pencil, and checked by `census.py` | Ours. |
| Theorem 12(b) (I not realized with m >= 3) | Theorem 11 (pencil); `census.py` finds no counterexample, a consistency check | As Theorem 11. |
| Theorem 12(c) (B, C, T never realized, even up to junk anywhere) | From Corollaries 7 and 10 (Lean) | Ours for B; C and T as above. |
| Example 14 (laundering: S S S applied to the data S S S and D2 puts D2 at the head) | Pencil, four steps checked by hand | Ours. |
| Corollary 15, App. A (C not definable from S, B, I in weak equality, even up to junk) | Pencil: Lemma 9's proof extended to the B and I steps | Exact form (β-equality of λ-translations) immediate from Broda et al. 2004, Prop. 2.3, or THB 1994, Thm. 2.5(ii) and Def. 3.4; the junk form also follows from THB Lemma 3.2 by the same simulation. Ours: this statement and its proof. |
| Remark 16, App. B (labelled leaves) | Lean (`Ski/ColourOrd.lean`, v1.28.0), finite reducts, labels in N | The HRM argument on labelled leaves. |

So the classification of I is complete: realized up to tail junk exactly for m = 0, 1, 2.

The paper leaves open whether pure S is computationally universal under some encoding of data as
closed terms (§6). That {S} is not a basis is a standard, different fact: S is a λI-combinator,
conversion preserves free variables (Church 1941, §7, Thm. 7 XVII, p. 17), so K is not S-definable.
Exact I is excluded by the leaf count of Lemma 1.

Junk anywhere is defined only for B, C and T: since x is a subterm of t x, every closed t
would realize I. I is read with tail junk only.

The Lean modules are `Ski/Routing.lean` and `Ski/ColourOrd.lean` of lean-ski version 1.28.0, gated in `Ski/Audit.lean`
(propext and Quot.sound only, for every declaration of the module), which pins the statements of `ord`,
`no_order_break`, `no_C`, `no_junk_C`, `no_T`, `no_T_var`, `shape`, `shape_item`, `theorem_W`, `nob` and
`no_B` and (since 1.28.0) `good_reach`; `Good`, `Hungry` and `mono` are gated but not pinned. Lean states the theorems as "no subterm of a reduct has the form ...";
the reading as realization statements (Definition 2) is not mechanized.

Of the HRM sources, Broda et al. 2004, Padovani (arXiv:1106.1875v6), Trigg-Hindley-Bunder 1994 (TCS 135,
405-422), Bunder 1996 (TCS 169, 3-21) and Bimbó 2005 (J. Philos. Logic 34, 607-620) were read in full.
Helman's 1977 Pittsburgh thesis, credited by Bimbó with HRM and by Trigg-Hindley-Bunder with earlier
characterisations and their abstraction algorithm, was not seen. His 1977 JPL paper (6, 33-46) was read in
full: it concerns Belnap's strict (λI-style) abstraction with pairing in the system U, with no variable
order and no reduction result. Church 1941 (§§4, 7, 17) was read in the archive.org OCR text.

## census.py

Plain Python 3, standard library only. Run it from this directory:

    python3 -I census.py [MAXSIZE] [CAP]

(defaults 11 and 300). The log `census-13.txt` is the run `census.py 13 300`: 290,512 terms, 106 s,
peak 43 MB.

What it does, in order (every check is an assertion):

1. the three head runs of Theorem 12(a), term by term, with their step counts;
2. positive and negative controls of the realization test for B, C, T and I on hand-written terms;
3. for every closed S-term t of size at most MAXSIZE and every n = 1..6, the head run of
   t v1 ... vn for at most CAP head steps. At a head normal form h F1 ... Fs (h a variable) it records,
   for each X among I, B, C, T of arity k <= n, whether the hnf reads X<v1..vk> v(k+1) ... vn J1 ... Jr
   with r >= 0, that is, realization up to tail junk with m = n - k spare arguments;
4. it asserts that no term realizes B, C or T (a control: Corollaries 7 and 10 prove this).

Why literal equality is the right test: every target item has at most two leaves, a step never lowers
the leaf count and never creates or deletes a variable, so an item reduces to a target item only if it
is that item; the items of a variable-headed term reduce independently; and by standardization a term
reduces to a variable-headed term only if its head run reaches one.

Results at MAXSIZE = 13, CAP = 300 (`census-13.txt`):

- I: 72,741 realizers with m = 0, 48,818 with m = 1, one with m = 2 (S (S S)), none with m = 3, 4, 5
  (consistent with Theorem 11, which proves there are none for any m >= 3);
- B, C, T: none, at every m checked;
- censored (no hnf within the cap): 86,436 terms on one variable, 118,408 on each n = 2..6.

Scope: tail junk only; sizes <= 13; m <= 6 - k; terms not decided within the cap are not counted.
