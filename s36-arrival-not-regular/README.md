# S36: The Arrival Set of S with One Inert Atom Is Not Regular

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/ArrNotRegular.lean` (namespace `ArrNotRegular`) and `Ski/ReaderCompare.lean`, in lean-ski, branch pure-s-launch @ `486f91d` (local tag `pure-s-return-2026-12-11`, not yet public). The commit is the macro `\leancommit` in `main.tex`. All names below are in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk). Page budget: 3 pages.

## Names in Lean

| Paper | Lean |
|---|---|
| T, u(P), u^k(E) | `Launch.T3`, `PausedCounter.un P`, `PausedCounter.tw E k` |
| t =>^n t' ... (and "also with further arguments") | `ParityStack.Hd n` to `SteeredLoop.on t' l`; the `∀ r` in `compare_le`, `compare_gt` |
| Rules (R1), (R2), (R3), (R4) | `ReaderCompare.r1_take` (= `r1_bottom`), `r1_unit`, `r1_handle`, `r1_bottom_handle` |
| The claim in the proof of Lemma 3 | `ReaderCompare.walk` (with the exact handles `hh`) |
| Lemma 3 (comparison) | `ReaderCompare.compare_le`, `compare_gt` (they also give the arguments) |
| Definition 1 (Arr, sink) | `Arr`, `Sink` |
| Definition 2 (automaton, state, recognises on D) | `FinAlg` (states `Fin N`), `FinAlg.eval`, `FinAlg.Rec` |
| Lemma 4 | `arr_iff` (from `arr_le`, `not_arr_gt`; the family is `fam`) |
| Omega = F_8; no head normal form | `F`, `om`, `om_eq : om = F 8`; `om_no_hnf` (from `BExp.fib_dead`, `HnfS.no_hnf_of_bot`) |
| Lemma 5 | `sink_I`, `sink_of_no_hnf` (from `endless`), `sink_om` |
| Theorem 6 | `arr_not_regular_SK` (terms over S and K: `NoI`), `arr_not_regular'` (all terms, derived); the variant with the sink I: `arr_not_regular`; core `not_rec_of_sink`; pigeonhole `php`, `same_state` |

Not in the library: the equivalence of deterministic and nondeterministic tree automata (not mentioned in the paper; "regular" is defined by Definition 2). In the rules the paper writes X for the second term (Lean: `Q`), Acc for the accepting set (Lean: `acc`).

Reviewed once (mathematics: sound, corrections applied; prose: edits applied), 2026-12-11. The revised text has had no second reading.
