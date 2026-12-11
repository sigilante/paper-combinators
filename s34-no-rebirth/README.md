# S34: A Pure S Program Run on Opaque Arguments Is Never Reborn

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/NoQuine.lean` (namespace `NoQuine`) and the modules it imports, in lean-ski, branch pure-s-launch, commit `1144ea4` (local tag `pure-s-return-2026-12-11`; no release). The commit is set once in `main.tex`, macro `\leancommit`.

**Nobody has reviewed this text: not the mathematics, not the prose.** It is a first draft (2026-12-11). The paper's proof of Theorem 3 is a human proof written from the Lean proof; it proves part (1) from part (2), whereas Lean proves `never_arg` directly.

## Names in Lean

| Paper | Lean |
|---|---|
| terms; subterm; argument | `Term`; `WriteCompare.Occ`; `Adjacency.AOcc` |
| pure; tainted | `PureS`, `Taint.tb t = false`; `Taint.tb t = true` |
| head step, head run | `ParityStack.Hd n t v` (a step only at a term whose leftmost leaf is `S`) |
| step, `->+`, `->>` | `WStep`, `WSteps` (these also have the rules of K and I, which do not apply in pure terms) |
| the list (*) of new subterms | `Adjacency.occ_step` (shape of the step: `Adjacency.step_entries`) |
| "every argument of u' other than b c is an argument of u" | `Adjacency.aocc_step`; along a run, `Adjacency.born` |
| the prefix condition | `Taint.Good (fun t => tb t = true)` |
| Lemma 1 | `Taint.good_step` (along a run: `Taint.good_hd`) |
| Theorem 2 (Waldmann, Cor. 17) | `HeadRec.no_ground_loop` (with `HeadRec.Sub`) |
| property (D) | `NoQuine.Der`; kept by a step: `NoQuine.one`; along a run: `NoQuine.run`; "S a b is pure": `NoQuine.redex_clean` |
| Theorem 3 (1) | `NoQuine.never_arg` |
| Theorem 3 (2) | `NoQuine.no_pure_birth` |
| Corollary 4 | no separate Lean theorem; the three hypotheses for the start `w (S K) I` are proved inside `NoQuine.no_open_piece` and `NoQuine.no_step7` |
| the lead of the companion paper (S35), not reached | `NoQuine.no_open_piece` (`SlotRound.Zl U w` on `S K :: J`) |
| the lead's term after seven steps (`SlotRound.lead_start`, T = K), not reached | `NoQuine.no_step7` |
| the example in "What is open" | `Predecessor.reassembly_example` |
| **By hand only** | the two one-step examples of Section 4 (`S S S S`, `S K S S`) |

Not used in the paper: `NoQuine.hW_const`.

`NoQuine` is in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk). Four pages.
