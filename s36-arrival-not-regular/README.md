# S36: The Arrival Set of S with One Inert Atom Is Not Regular

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/ArrNotRegular.lean` (namespace `ArrNotRegular`) and `Ski/ReaderCompare.lean`, in lean-ski, branch pure-s-launch @ `e38c652` (local, no release). The commit is the macro `\leancommit` in `main.tex`. All names below are in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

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
| Omega = F_8; no head normal form | `om` = `(BExp.fibT 8 (S, S)).1`; `om_no_hnf` (from `BExp.fib_dead`, `HnfS.no_hnf_of_bot`) |
| Lemma 5 | `sink_I`, `sink_of_no_hnf` (from `endless`), `sink_om` |
| Theorem 6 | `arr_not_regular_SK` (terms over S and K: `NoI`), `arr_not_regular`; core `not_rec_of_sink`; pigeonhole `php`, `same_state` |

Not in the library: that `om` is literally `F 8` for `F 0 = F 1 = S`, `F (n+2) = F n ⬝ F (n+1)` (checked once by `decide` in a scratch file against the built library); the textbook equivalence of deterministic and nondeterministic tree automata (mentioned as not used).

Nobody has reviewed this text.
