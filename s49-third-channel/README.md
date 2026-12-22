# S49: A Store-in-Front Pair of Pure $S$ Cannot Serve Two Channels at Once

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. 17 pages.

Two obstructions to carrying a second counter past a branch as *passive data*. The one demonstration is
the three-channel obstruction (Theorem 15), proved in full.

## Scope

* **Section 3, passive data.** "Passive" is formalised by two predicates of the library: the item's head
  is $K$ (so no number of further items makes it step, by `hdK_on`), and $I$ does not occur in it (so it
  contains nothing of the live datum, which in these designs is $I$-headed). The section argues why
  neither predicate alone would do. A third class, the *blockers*, is the slightly wider class the
  induction of Section 4 needs.
* **Section 4, tail freedom (Lemma 6)** -- drives Theorem 12 and Theorem 15. A term built from $S$ and
  $K$-headed terms, applied to three blockers and then a tail, never consumes the tail: the same run of
  the same length happens with the tail removed and re-appended.
* **Section 5, the two-branch route.** Four statements, not one theorem: no run of $\ge1$ step reaches an
  atom (Thm 8, $m=0$) or an atom with one item ($m=1$); a run reaching $a\,u_1\,u_2$ forces $u_2=q\,u_1$
  (Thm 9, $m=2$); the shape with selector $S\,S$ and second argument $X\,(S\,S)\,F_0$ cannot deliver a
  live item to $F_1$ (Thm 11); and no pure $T$ applied to three passive items and any further items
  delivers a live item as the first item of a stopped $F$ with $|F|\le1$ (Thm 12; three passive items on
  the start term and at least one further item, which is not the same as $m\ge3$).
  **Remark 13 says these four do not compose**, and names the three gaps.
* **Section 6, the one demonstration.** Theorem 15: for stopped $A,B,C,w$ with $B$ and $C$ free of $I$,
  with $B,C$ and $w,C$ incomparable as left-spine prefixes, and any $b$ built from $S$, $B$, $C$ alone, the runs
  $\mathrm{nn}(u)\,\mathrm{hl}(A,B)\,b\to^* B\cdots$ and $\mathrm{cv}(w)\,\mathrm{hl}(A,B)\,b\to^* C\cdots$
  cannot both exist. The proof runs one abstract term carrying two placeholders ($I\,S$ and $I\,(S\,S)$)
  and reads both channels off that run by substitution (Lemma 14, `hd_subst2`).
* **Section 7 is the scope boundary** and is the point of the paper: nine clauses (a)--(i) naming what is
  *not* ruled out, two open questions (18, 19), and Remark 20, which says in as many words that the working
  summary this paper was written from ("rules out the entire design family", "provably dead-end work")
  is wider than the theorems and is not claimed here.
* **Section 8, limits**, including the formalisation status, which is weaker than this series' usual
  claim; see below.

## Lean

The results are proved in Lean 4 against lean-ski, in two modules that **another session** of this program
wrote on 2026-12-22: `Ski/PureSObstructions.lean` (namespace `PureSObstructions`, importing
`Ski.LazyHolder`; 2,503 lines as committed) and `Ski/Step2Reload.lean` (the positive counterpart). The
commit is `eef5d2a`, on `origin/p5-zero`.

Checked for this paper:

* every theorem statement quoted in the paper, against the module source, declaration by declaration;
* the committed copies, byte for byte against the source that was read: they differ **only** in that the
  trailing `#print axioms` directives moved into `Ski/Audit.lean`;
* `lake build` at that commit (1948 jobs, no error). The log was not kept, so treat the count as a report;
* axioms, printed directly because the build replays cached artefacts (`lake env lean` on a file importing
  `Ski`): the 19 exported names, `Step2Reload.endless` and `reload_o` use `propext`, or `propext` and
  `Quot.sound`; none uses `Classical.choice`.

**Not** checked:

* The proof bodies of `no_two_ignorer_app_gen` and of the declarations the module labels Theorem 1,
  Theorem A and Theorem B -- those are the module's labels, not paper numbers -- were not read line by
  line; their statements were. If `no_two_ignorer_app_gen` were wrong, Theorems 10 and 11 would fall;
  Theorems 8, 9 and 12 do not use it.
* The Witchhunter pass of 2026-12-23 ran against the manuscript as it then stood. Its findings are
  applied; it has not reviewed every later edit.

Gate: 19 names of the first module, 16 of the second. `Step2Reload.reload_o`, which the introduction
cites, is **not** behind the audit macro, though its axioms were printed. Section 8 says so. That is a gap
in the repository, not in the paper.

## Names in Lean

| Paper | Lean |
|---|---|
| head run `t ->^n t'` | `ParityStack.Hd` |
| spine, number of items $\lvert t\rvert$ | `AddrStack.spine` |
| pure | `HnfS.PureS` |
| stopped (head is $K$) | `ParityReader.hdK` |
| $I$-free / live | `PureSObstructions.hasI` (`= false` / `= true`) |
| left-spine prefix, incomparable | `∀ r, on a r ≠ b` (both ways); `on_eq_prefix`, `on_ne_of_incomp` |
| $\mathcal O$ (built from $S$ and $K$-headed terms) | `LazyHolder.Ok`, with `LazyHolder.split` |
| $\mathcal O_F$, $\mathcal O_{B,C}$, $\mathcal O^{\mathrm{ph}}_{B,C}$ | `OkF`, `Ok2`, `OkPh2` |
| blocker (Def. 3) | `TchAny` |
| $T_3$, $\mathrm{cv}$, $\mathrm{nn}$, $\mathrm{hl}$ | `T3_o`, `cv_o`, `nn_o`, `hl_o` |
| tail freedom (Lemma 6) | `three_any_tail_free` |
| $m=0$, $m=1$ (Thm 8) | `hd_succ_not_atom`, `hd_succ_not_one_arg_atom` |
| $m=2$ forcing (Thm 9) | `hd_succ_two_arg_atom` |
| no two-ignorer, used as given (Thm 10) | `no_two_ignorer_app` (and `no_two_ignorer_app_gen`) |
| the $S\,S$ selector at $m=2$ (Thm 11) | `no_two_branch_m2_SS` |
| three passive items in front (Thm 12) | `no_two_branch_m3` |
| two-placeholder substitution (Lemma 14) | `subst2`, `step?_subst2`, `hd_subst2`, `subst2_of_hasI_false` |
| channel step rules (5, 7, 5) | `hl_o_step`, `nn_o_hl_step`, `cv_o_hl_step` |
| run utilities | `hd_trans`, `hd_det_K`, `hd_drop_prefix`, `hd_run_until`, `hd_on_list` |
| four shapes without head $S$ | `OkPh2.head_decomp` |
| the three-channel obstruction (Thm 15) | `three_channel_hl_obstruction` |
| the positive counterpart (Section 1) | `Step2Reload.endless`, `Step2Reload.reload_o`, `Step2Reload.full_pass` |

Theorem numbers above are those of the built PDF, which uses one shared counter.

Not used in the paper, though proved in the same module and of the same standing:
`sat_B_preserved_P`, `sat_B_preserved`, `sat_B_no_bare_arg`, `sat_B_no_apply_V`, `tag_first_S`,
`tag_first_SS`, `tag_first_unique_a`, `tag_first_unique_b`, `tag_first_unique`,
`inert_pair_classification`, `no_distinct_inert_pair`. Of these only `tag_first_unique` is mentioned, in
Remark 13, and only as the reading that motivates the shape of Theorem 11.

## Status of the claims

| Claim | Status |
|---|---|
| Lemma 6 (tail freedom) | `three_any_tail_free`, proof given in the paper (five-way split on $\mathcal O$) |
| Theorem 8 ($m=0,1$), Theorem 9 ($m=2$ forcing) | `hd_succ_not_atom`, `hd_succ_not_one_arg_atom`, `hd_succ_two_arg_atom`; proofs given, one spine-length count each |
| Theorem 10 (no two-ignorer) | `no_two_ignorer_app`. **Stated, not proved here**; Theorem 11 uses its generalised form |
| Theorem 11 ($S\,S$ selector at $m=2$) | `no_two_branch_m2_SS`; proof given, two forced steps and a reduction to `no_two_ignorer_app_gen` |
| Theorem 12 (three passive items in front) | `no_two_branch_m3`; proof given in full |
| Lemma 14 (two-placeholder substitution) | `hd_subst2`; statement given, proof cited |
| Theorem 15 (three channels) -- **the one demonstration** | `three_channel_hl_obstruction`; **proof given in full** |
| That the four statements of Section 5 compose into one obstruction for the two-branch route | **Not proved, and not claimed** (Remark 13, Section 7(g)). There is no `no_two_branch` in the module, and the selector $S$ at $m=2$ has no theorem |
| That the step from Theorem 9's forcing to Theorem 11's start term is a reduction | **By hand.** The module records it in a docstring; the paper records it as a reading |
| That $\lvert F\rvert\le1$ in Theorem 12 can be dropped | **Open** (Question 18). We have no counterexample and no proof |
| That these two predicates are the right formalisation of "passive" | Argued, not proved (Section 3) |
| The positive counterpart (`endless`, $121+5k+2i$) | Another session's result, same formalisation status, **not this paper's demonstration**; two sentences in Section 1 |
| Anything about universality | Not claimed (Section 7(i)) |

## What the paper deliberately does not claim

* That the inert-data family is ruled out. Nine clauses of Section 7 name directions in which it is not.
* That further search in that family is dead-end work. Remark 20 withdraws that sentence explicitly.
* That any two-branch delivery must take one of the shapes treated.
* That anything here decides whether $S$ is universal.

## Status

- 2026-12-22: first draft, 16 pages (latexmk, no errors, no overfull boxes, no undefined references or
  citations; four mildly underfull lines where long typewriter names fall in a narrow measure). Written
  from the Lean source read in place, not from the summary that prompted it; where the two disagree the
  source wins, and Remark 20 records the disagreement.
- 2026-12-23: Wizard, Grammarian and Witchhunter passes run and applied. The Wizard found three false
  checkable facts in Section 8 and a gap in Theorem 11's proof; the Witchhunter found that the first fix for
  that gap printed a reason the Lean does not use, and that Theorem 15 was restated without its hypotheses in
  the introduction and here. 17 pages.
- Owed, before any merge: glossary entries for *passive*, *blocker*, *tail freedom*, *two-placeholder
  substitution*, *third channel* and *store-in-front pair* (the glossary is edited on its own branch and
  this branch does not touch it); a dated status line in the Hub; and S48 merged, since Section 6's motivation rests on it
  and `refs.bib` now cites it as an unmerged branch.
