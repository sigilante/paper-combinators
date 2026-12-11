# S34: A Pure S Term Is Not Reborn in a Head Run on Opaque Inputs

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/NoQuine.lean` (namespace `NoQuine`) and the modules it imports, in lean-ski, branch pure-s-launch, commit `486f91d` (local tag `pure-s-return-2026-12-11`; no release). The commit is set once in `main.tex`, macro `\leancommit`.

State (2026-12-11): first draft revised after one mathematical review (proof sound; framing corrected) and one prose review. The paper's proof of Theorem 3 proves item (1) from item (2), whereas Lean proves `never_arg` directly.

## Names in Lean

| Paper | Lean |
|---|---|
| terms; subterm; argument | `Term`; `WriteCompare.Occ`; `Adjacency.AOcc` |
| pure; tainted | `PureS`, `Taint.tb t = false`; `Taint.tb t = true` |
| head step, head run | `ParityStack.Hd n t v` (a step only at a term whose leftmost leaf is `S`) |
| step, `->+`, `->>` | `WStep`, `WSteps` (these also have the rules of K and I, which never fire in pure terms) |
| the new terms (*) of a step | `Adjacency.occ_step` (shape of the step: `Adjacency.step_entries`) |
| (**) "every argument of u' other than b c is an argument of u" | `Adjacency.aocc_step`; along a run, `Adjacency.born` |
| the prefix condition (i) | `Taint.Good (fun t => tb t = true)` |
| Lemma 1 | `Taint.good_step` (along a run: `Taint.good_hd`) |
| Theorem 2 (Waldmann, Cor. 17) | `HeadRec.no_ground_loop` (with `HeadRec.Sub`) |
| property (D) | `NoQuine.Der`; kept by a step: `NoQuine.one`; along a run: `NoQuine.run`; "S a b is pure": `NoQuine.redex_clean` |
| Theorem 3 (1) | `NoQuine.never_arg` |
| Theorem 3 (2) | `NoQuine.no_pure_birth` |
| opaque for w; Corollary 4 | the hypothesis `hx` of `NoQuine.opaqueArgs`; `NoQuine.opaqueArgs` |
| Without (ii): S S S S | `NoQuine.pure_parts_needed` (the run) |
| Without (ii), tainted inputs: S S K (S S S S K) I, 3 steps | `NoQuine.opaque_needed` (the run) |
| Without (i): S K S S | `NoQuine.prefix_needed` (the run) |

For the three examples Lean proves the runs; that the conditions hold or fail at the starts, and that `S S` is an argument of the end terms, is read off the terms.

Not used in the paper: `NoQuine.no_open_piece`, `NoQuine.no_step7`, `NoQuine.hW_const`.

`NoQuine` is in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk). Four pages.
