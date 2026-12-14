# A Token Machine for the Combinator S

This paper is not one of the numbered papers of the series.

Lean: `Ski/Token.lean` (namespace `Token`) in lean-ski, release `v1.37.0` (commit `07ab904`); the module is unchanged since commit `7b72654` on branch pure-s-launch. The release and the commit are the macros `\leanrelease` and `\leancommit` in `main.tex`. All names below are listed in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk). Citations still to be checked against their sources: `TODO-CITATIONS.md`.

## Names in Lean

| Paper | Lean |
|---|---|
| terms; leaf; head step; head run | `Term`; `Leaf`; `step?` under `hdS`; `ParityStack.Hd` |
| node (a word over f, r read from the root) | `Pos`, the REVERSED word (from the node up to the root; `false` = f); `node t o` is the subterm held |
| origin of a node after one head step | `orig m` (`origF m` on words read from the root), `m` the number of arguments behind the redex; total, with an unused value at the three new nodes |
| the origin holds the same leaf | `orig_leaf` |
| origin in `t` of the head of the `n`-th term of the head run | `HdO n t u o` (`HdO.hd`, `HdO.of_hd` relate it to `Hd`) |
| address; tape letter; state; start state | `Ad` (`X`, `Z1`, `Y`, `Z2`); `Sym` (`p`, `l`); `St`; `init` |
| the table at `o` | `sLeaf o` (its eight sides: `sl1`–`sl8`); without the condition on the subscript: `sLeafB` |
| the five rules; `N` transitions | `step` (= `stepG sLeaf`; rewriting lemmas `step_D`, `step_S`, `up_p`, `up_in`, `up_out`); `stepN` |
| final state at a leaf | `leaf_final` |
| Theorem 1 (1): every terminal state is final | `leaf_final` |
| Theorem 1 (2): first sentence; second sentence | `halt_shape` (from `complete`, which also names the end term); `blind_runs`, from `blind_agrees` (`stepB`, `stepNB`) |
| Theorem 1 (3): first sentence; second sentence | `simulation`; `halts_iff` |
| Theorem 1 (3), both sentences in one statement, naming the end term and the final state | `halts_iff_end` |
| Theorem 1 (3), first sentence without origins (the parenthesis after the theorem) | `arrival` (K, I), `stuck` (S on fewer than three arguments) |
| Theorem 1 (4) | `divergence` |
| Theorem 1 (5) | `sound` |
| at most one final state | `halt_det`, `halt_max` |
| regions, relation R | `Reg` (`a`, `c1`, `b`, `c2`, `rest`), `R` (`reg`, `spine`, and the five clauses `n1dp`, `n1dl`, `n1u`, `n2d`, `n2u`); the renaming: `fA`, `fT`, `fL` (`mapA (orig m)`) |
| Lemma 2 (step lemma) | `sim1`, `simN`; uses `sLeaf_map`, `orig_reg`, `reg_node` |
| Lemma 3 | `R_leaf`, `leaf_final` |
| converse, by induction on the length of the token run | `complete_aux` (the forced prefixes: `pre1`, `pre` inside it; `run_or_halt`) |
| the example (Section 5) | `Pins.T3`, `Pins.hd3`, `Pins.tok3` (with `run_stepN`: the state of `run` is reached), `Pins.tok3_not_other`, `Pins.z2_in_log` (some address of the log contains a `Z2`) |

## Not in the library

- Section 7, "Partial involutions" (the four pairs of the table read as the four identifications in the principal type of S): a reading, not a theorem.
- The derivation of the table from the rules of the lambda-IAM on the body of S.
- The run of `T3` of Figure 1 and Section 5 (the order of the arrivals at leaves, 24 transitions, the final log as a single address, never at the other `K`), and the sentence of Section 5 that the last head descends from the second copy of `c`. The run was unfolded by hand and each state checked by `decide` in `route_check.lean` (in this directory; check it with `lake env lean <path>/route_check.lean` from a checkout of lean-ski at the release above). It is not in the library and not in its axiom gate.
- "Each transition on the reduct is matched by one to six transitions": read off the witnesses in the proof of `sim1`; the statement of `sim1` says "at least one".
- The statements about other papers in Section 7.

`fig_spiral.tex` is written by hand (no script): the term is drawn with each green edge turning left by 35 degrees, each blue edge right by 35 degrees, and each edge 0.82 times as long as the one before; the unit is 0.8 cm.

## Status

- 2026-12-12: first complete draft; not yet reviewed (no review of the proofs' fidelity to the Lean source, of the prose, or of the citations).
- 2026-12-12: revised after two reviews: statement fidelity against `Ski/Token.lean` (an independent statement-fidelity review, 19 findings, all applied) and prose (a prose review). The theorem is regrouped into five clauses around "terminal state", each a Lean statement (table above); Corollary 2 is folded into clause (3) and the sentence after the theorem; the example now precedes the proof; related work, scope and formalisation are one closing section. 9 pages in the series format (the 6-page target was not reached). Still open: the citation checks in `TODO-CITATIONS.md`; the hostile review: see the next entry.
- 2026-12-12: second revision, after a hostile review (verdict: revise; it found no false statement and no mismatch with the Lean source, and required seven fixes, R1-R7, all applied). The account of what is new is restated: Section 7 now gives the renaming argument (constants renamed apart make the name of the last head its origin, so for a run ending at `K` or `I` the occurrence would follow from the published adequacy result and a matching of the two machines' runs, which is not carried out) and says what the paper adds: a direct proof, checked in Lean, covering the end at a constant, the end at an `S` on fewer than three arguments, the infinite run, and the table without the condition on the subscript. Claim (ii) is narrowed and acknowledges Abramsky's compiled automata. The sentence on the rules of the lambda-IAM is hedged ("As we read Figure 1"), and the derivation of the table is stated as not shown. The principal-type remark says which two pairs of occurrences of the type variable it uses. Also: the table of Lean names in the paper is replaced by a sentence pointing to the table above; "for every term t" added to the inductions; the unused bibliography entry `dots` removed. No theorem statement changed in content (clause (3) is reordered for clarity only). 9 pages. Still open: the citation checks in `TODO-CITATIONS.md`, including the PDF check of Figure 1 of the lambda-IAM paper, required before submission.
- 2026-12-14: final citation read before merge. Figure 1 of the long version of the lambda-IAM paper was checked in the PDF (arXiv:2002.05649v2); the hedge in Section 3 is removed and the four rules are named as the source names them; Section 7 now gives the numbers of the results it cites from that paper and says that its statements on weak head normal forms are for closed terms. Abramsky 2005 (author's revised version), Abramsky-Haghverdi-Scott 2002 and Abramsky-Lenisa 2005 (author-hosted preprints) were read; two sentences were corrected (claim (ii) and the realizability sentence of Section 7). The library is cited at release v1.37.0, which contains `7b72654`; every Lean name of the paper exists in `Ski/Token.lean` at v1.37.0, identical to the module at `7b72654`. Details in `TODO-CITATIONS.md`. 9 pages; clean build.
