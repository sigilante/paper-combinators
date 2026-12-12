# A Token Machine for the Combinator S

This paper is not one of the numbered papers of the series.

Lean: `Ski/Token.lean` (namespace `Token`) in lean-ski, branch pure-s-launch @ `7b72654`. The commit is the macro `\leancommit` in `main.tex`. All names below are listed in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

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
| the table at `o` | `sLeaf o` (its eight lines: `sl1`–`sl8`); without the condition on the subscript: `sLeafB` |
| the five rules; `N` transitions | `step` (= `stepG sLeaf`; rewriting lemmas `step_D`, `step_S`, `up_p`, `up_in`, `up_out`); `stepN` |
| final state at a leaf | `leaf_final` |
| Theorem 1 (1) | `simulation` |
| Theorem 1 (2) | `halt_shape`, `complete`; `blind_agrees`, `blind_runs` (`stepB`, `stepNB`) |
| Theorem 1 (3) | `divergence` |
| Theorem 1 (4) | `sound` |
| Corollary 2 | `halts_iff`, `halts_iff_end`; `arrival` (K, I), `stuck` (S on fewer than three arguments) |
| at most one final state | `halt_det`, `halt_max` |
| regions, relation R | `Reg` (`a`, `c1`, `b`, `c2`, `rest`), `R` (`reg`, `spine`, and the five clauses `n1dp`, `n1dl`, `n1u`, `n2d`, `n2u`); the renaming: `fA`, `fT`, `fL` (`mapA (orig m)`) |
| Lemma 3 (step lemma) | `sim1`, `simN`; uses `sLeaf_map`, `orig_reg`, `reg_node` |
| Lemma 4 | `R_leaf`, `leaf_final` |
| converse, by induction on the length of the token run | `complete_aux` (the forced prefixes: `pre1`, `pre` inside it; `run_or_halt`) |
| the example | `Pins.T3`, `Pins.hd3`, `Pins.tok3`, `Pins.tok3_not_other`, `Pins.z2_in_log` |

## Not in the library

- Remark 5 (the four pairs of the table read as the four identifications in the principal type of S): a reading, not a theorem.
- The derivation of the table from the rules of the lambda-IAM on the body of S.
- The run of `T3` described in the caption of Figure 1 (the order of the arrivals at leaves, 24 transitions, the final log, never at the other `K`), and the sentence of Section 6 that the final head is the second copy of `c`. The run was unfolded by hand and each state checked by `decide` in `route_check.lean` (in this directory; check it with `lake env lean <path>/route_check.lean` from a checkout of lean-ski at the commit above). It is not in the library and not in its axiom gate.
- "Each transition on the reduct is matched by one to six transitions": read off the witnesses in the proof of `sim1`; the statement of `sim1` says "at least one".
- The statements about other papers in the introduction and in Section 7.

`fig_spiral.tex` is written by hand (no script): the term is drawn with each green edge turning left by 35 degrees, each blue edge right by 35 degrees, and each edge 0.82 times as long as the one before.

## Status

- 2026-12-12: first complete draft; not yet reviewed (no review of the proofs' fidelity to the Lean source, of the prose, or of the citations).
