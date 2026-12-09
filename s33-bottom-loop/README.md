# S33: A Loop in Pure S Whose Program Sits at the Bottom of Its Counter

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/PausedCounter.lean` (namespace `PausedCounter`) and the modules it imports, in lean-ski, branch pure-s-launch @ `f55667e` (local, no release). The names used in `main.tex` are collected in the macros `\LN...` in its preamble.

## State of review (2026-12-09)

**Nobody has reviewed this text: not the mathematics, not the prose.** It is a first draft. The loop in the Lean module (`wv`, `zt`, `ct`, `round`, `loop`, `loop_pure`, `loop_endless`, `loop_never`, `loop_same`, `loop_closed`) was reviewed at `107a7f5` (sound with gaps, no false statement; notes `UNIV-P4-FEEDBACK.md` §193). The findings were applied at `f55667e` with four new theorems, `round_parts`, `loop_at`, `ct_size`, `ct_marks`, which **have had no second reader**; the paper uses all four.

## Names in Lean

| Paper | Lean |
|---|---|
| T, U_A M, u(P) | `Launch.T3`, `RaceRound.U A M`, `un P` |
| W (the starter), Z (the text) | `wv`, `zt` = `prog wv [add, take]` |
| C_k(B), V_k(B) | `ct B k`, `vt B k` |
| s_n | `lst n`; the closed form: `lst_eq` |
| the mark kappa; the marked run | the atom `K`; `SelfStop.Run zt` (calls counted, `K` at the head replaced by `zt`) |
| Rule (U) | `RaceRound.U_rule` |
| Rules (F), (R), (W), (V) | `fire`, `resume`, `wv_rule`, `wrap_rule` |
| The add | `add_rule` (with `zt` unfolded) |
| Lemma 2 (the empty counter) | `ct_fire` |
| Lemma 3 (the round) | `round_parts`; in one piece `round_rule` |
| Equation (*) | `round` |
| Theorem 1 (1) | `loop`, `loop_at`, `loop_never`, `loop_endless` |
| Theorem 1 (2) | `loop_pure` (every d); `loop_same` (d over S, one direction: marked run into the pure run) |
| Theorem 1 (3) | `ct_fire` |
| Theorem 1 (4) | `loop_closed` (S-terms, 7 and 21 leaves, W K d holds K once for d over S), `ct_size`, `ct_marks` |
| "the class of counters" in Section 2 | `Num`, `any_order` (not used by the loop) |
| Z at the head of the pure run only at the steps s_n (n <= 25); size of the whole term at the calls | script only |

All of `PausedCounter` is in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

## check_bottom.py

Plain Python 3, standard library, shares no code with Lean or the research scripts: `python3 -I check_bottom.py`; last line `all checks: PASS`. Log: `check_bottom-out.txt`. Its docstring holds the predictions registered before the first run; all held at the first run. It checks every rule of Table 1 and the add, Lemma 3 piece by piece, Lemma 2 and (*) for k <= 14, Theorem 1 (1) for n <= 25 with d an atom, S and S S, Theorem 1 (2) step by step up to step 1404 for d = S and S S, the sizes for k <= 25, and (script only) that in the pure run of W Z S the text stands in front only at the steps s_n, up to step 1404.

Before submission: the Lean release tag (macro `\leanrelease`). No citation is missing.
