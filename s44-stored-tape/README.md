# S44: Six Layouts in Which Pure S Cannot Read a Stored Tape

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 9 pages.

Lean: lean-ski, modules `Ski/FifthArg.lean`, `Ski/Alternation.lean`, `Ski/HeadPersist.lean`, `Ski/TagAfter.lean`,
`Ski/LaterRead.lean`, `Ski/Interleave.lean`, `Ski/TapeCell.lean`, `Ski/TapeHead.lean`, `Ski/ChainGate.lean` and
`Ski/RenewCell.lean`, at commit `1802ef5` (the macro `\leancommit` in `main.tex`) on `master`, the merge of pull request
155. Every declaration named in the paper is listed in an `#audit_clean` block of `Ski/Audit.lean` at that commit (only
`propext` and `Quot.sound`); the names were checked against that list. The Lean build was not re-run for this paper.

The paper covers six layouts with generic rests and continuations; it excludes no other layout and decides nothing about
universality.

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Setting: head run, items, chains | Lean: `StallLaw.trun`, `FifthArg.chain` |
| Lemma 1 (alternation law: a slot with no chain in its front is dead from then on; contrapositive) | Lean: `Alternation.alternation`, `Alternation.alternation_run`, `Alternation.consumed_needs_chain`; base case `FifthArg.last_kept`, `FifthArg.run_rest` (S28, Prop. 11) |
| Lemma 2 (head persistence; multiplicity) | Lean: `HeadPersist.persist`, `HeadPersist.count_step`, `HeadPersist.count_run` |
| Lemma 3 (fresh last datum: shape; one headed item; `fresh_one`) | Lean: `HeadPersist.fresh_shape`, `HeadPersist.nV_pre`, `HeadPersist.nV_contact`, `HeadPersist.fresh_one`; uses `TagAfter.tstep_last`, `OrbitImage.VarLaw.occ_tstep` |
| Example 4 (`S (S (S S) S) S k` reaches two k-headed items in 4 steps) | Lean, kernel evaluation: `HeadPersist.fresh_two`, `HeadPersist.fresh_two_count` |
| Theorem 5 (interleaved layout: at most one k1-headed item; no k1-tag behind k1) | Lean: `HeadPersist.one_k1_arg_of_laws` (proof given in full, via `persist_var`, `rd_contact`), `TagAfter.one_k1_arg`, `TagAfter.tag1_after_k1_obstructed` |
| Lemma 6 (no item behind a k1-headed slot 3 when slot 2 is S-headed) | Lean: `LaterRead.tag_after_loose`, `TagAfter.tag_after_k1_obstructed`; proof sketched (`LaterRead.badL_run`, `LaterRead.not_badL_rd`) |
| Lemma 7 (later reads, any rest; (4) the read's own part has at most four items) | Lean: `LaterRead.rest_read`, `one_k1_rest`, `tag1_after_rest`, `tag_after_rest`, `rd_steps`, `run_lift`; `LaterRead.rest_mid` (kernel) |
| Definition 8 (argument property) | Definition |
| Lemma 9 (tape first: argument property kept; no cell) and the wrapped variant | Lean: `TapeCell.trun_arg`, `no_store_first`, `no_store_prog`, `no_tape_cell_first`, `no_tape_cell_prog`, `no_wrapped_first` (via S19's order law) |
| Lemma 10 (program first: no branch, also at any position for pure S) | Lean: `TapeHead.tape_never_head`, `no_branch`, `no_branch_spec`, `no_branch_spec_any`, `chain_head`, `tape_instance`, `vsteps_split` |
| Lemma 11 (closed continuations: endless run, T dead; head run only) | Lean: `ChainGate.closed_cont_dead` |
| Fold-cell one-step reads | Lean, kernel evaluation: `RenewCell.branch1`, `RenewCell.branch0` |
| Lemma 12 (fold cell: no renewal) | Lean: `RenewCell.no_renew`, `first_arg_fixed`, `lv_run` |
| Lemma 13 (interleaved, tags before k1) | Lean: `Interleave.read_S` (kernel), `Interleave.second_read`, `Interleave.tag_before_k1_obstructed` |
| Remark 14 (K control) | Lean: `RoutingLaw.routing_fails_K`; the any-position SKI reduction of `S(KK)(S(K(SI))K) R C0 C1` to `C1 R` is by hand |
| Other layouts; non-generic continuations; universality | Not treated |

## Scope

Generic variables only (rest, continuations, k0, k1). Theorem 5 and Lemma 6 concern the first read; Lemma 7 adds any
rest, with only the bound 1 + n(rest) when the rest holds k1-headed tags. Lemma 13 covers letters whose read stops
R-headed with at least four items. Lemma 12 needs a non-chain first letter. The argument property (Definition 8, Lemma 9)
is separate from the alternation law and head persistence. Example 4 marks where a layout could escape: a contact whose
front item is S-headed.

## Status

- 2026-12-19: first draft, 8 pages; build clean (no undefined references, no overfull boxes). No independent Wizard or
  Grammarian review yet.
- 2026-12-19: Wizard and Grammarian edits applied (Lemma 3 hypothesis in the form of `fresh_one`; leaf condition in
  Lemma 1's contrapositive; Lemma 7(4); argument property split out as Definition 8, renumbering Lemmas 9–13 and
  Remark 14; "bit" for a in {0,1}). Now 9 pages; build clean (no undefined references, no overfull boxes).
