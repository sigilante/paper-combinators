# S33: Two Loops in Pure S That Find Their Program Again

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/PausedCounter.lean` (namespace `PausedCounter`) and the modules it imports, in lean-ski, branch pure-s-launch @ `8ad32b6` (local, no release). The first loop is unchanged since `f55667e`; the countdown was added at `4d6b619`, reviewed, and the review applied at `8ad32b6`. The names used in `main.tex` are collected in the macros `\LN...` in its preamble.

## State of review (2026-12-09)

**Nobody has reviewed this text: not the mathematics, not the prose.** It is a first draft.

- First loop: the Lean (`wv`, `zt`, `ct`, `round`, `loop`, `loop_pure`, `loop_endless`, `loop_never`, `loop_same`, `loop_closed`) was reviewed at `107a7f5` (sound with gaps, no false statement; notes `UNIV-P4-FEEDBACK.md` §193). The findings were applied at `f55667e` with four new theorems, `round_parts`, `loop_at`, `ct_size`, `ct_marks`, which **have had no second reader**.
- Second loop (the countdown): the Lean of `4d6b619` was reviewed (sound; wording gaps; notes after §209). The seven corrections of that review were applied to this text. The four theorems added at `8ad32b6` in answer, `countdown_at_all`, `countdown_all_gen`, `countdown_no_more`, `countdown_at_pure`, **have had no second reader**, and I did not build `8ad32b6` myself (no heavy jobs for this agent).

## Names in Lean

| Paper | Lean |
|---|---|
| T, U_A M | `Launch.T3`, `RaceRound.U A M` |
| the mark kappa; the marked run | the atom `K`; `SelfStop.Run text` (calls counted, `K` at the head replaced by the text) |
| Rule (U) | `RaceRound.U_rule` |
| Rule (T) | no general Lean statement; instances `fire`, `wv_rule`, `zc_rule`, and inside `uz_rule` |
| Rules (R), (V), (A), (C) | `resume`, `wrap_rule`, `ssw_applies`, `uz_rule` |
| **First loop** | |
| u(P), W (the starter), Z (the text) | `un P`, `wv`, `zt` = `prog wv [add, take]` |
| C_k(B), V_k(B) | `ct B k`, `vt B k` |
| s_n | `lst n`; the closed form: `lst_eq` |
| The add | `add_rule` (with `zt` unfolded) |
| Lemma 2 (the empty counter) | `ct_fire` |
| Lemma 3 (the round) | `round_parts`; in one piece `round_rule` |
| Equation (*) | `round` |
| Theorem 1 (1) | `loop`, `loop_at`, `loop_never`, `loop_endless` |
| Theorem 1 (2) | `loop_pure` (every d); `loop_same` (d over S, one direction: marked run into the pure run) |
| Theorem 1 (3) | `ct_fire` |
| Theorem 1 (4) | `loop_closed` (S-terms, 7 and 21 leaves, W K d holds K once for d over S), `ct_size`, `ct_marks` |
| "a class of counters" (Section 2) | `Num`, `any_order` (not used) |
| **Second loop** | |
| c_X(P), N_k(X, M), Y (the text) | `uz X P`, `tz X M k`, `zc` |
| V_j | `vz K M k (j - 1)` |
| Lemma 4 (1) | `uz_calls_gen`; for S S w: `uz_calls` |
| Lemma 4 (2) | `tz_handle` |
| Theorem 5 (1) | `countdown_at` (1 <= j <= k; call 1 is the start itself), `countdown_at_all` (every arrival of the mark with at most k calls) |
| Theorem 5 (2) | `countdown` (a marked run: k + 1 calls, at M V_{k+1} .. after 13 k + 4 steps); for an exit whose head is neither S nor the mark: `countdown_all_gen` (no run has more calls or steps; `countdown_all` is M = I) and `countdown_no_more` |
| Theorem 5 (3) | `countdown_pure`, `countdown_at_pure` (every M, d); `countdown_same` (M, d over S, one direction) |
| Theorem 5 (4), sizes of Y and of a unit | `countdown_closed` |
| **Script only** | |
| Z (resp. Y) in front of the pure run only at the call steps (n <= 25; k <= 14); size of the whole term at the calls of loop 1 | `check_bottom.py` |
| Remark in Section 4 (an invariant that guided the second design) | NOT in the library (probe files outside it); not used, not part of the proved material |

All of `PausedCounter` is in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

## check_bottom.py

Plain Python 3, standard library, shares no code with Lean or the research scripts: `python3 -I check_bottom.py`; last line `all checks: PASS`. Log: `check_bottom-out.txt`. Its docstring holds the predictions registered before the first run of each part; all held at the first run. Part 1: every rule of Table 1 and the add, Lemma 3 piece by piece, Lemma 2 and (*) for k <= 14, Theorem 1 (1) for n <= 25 with d an atom, S and S S, Theorem 1 (2) step by step up to step 1404, the sizes for k <= 25. Part 2: rules (T), (C), (A), (Y), Lemma 4 for i <= 5, Theorem 5 (1)-(4) for k <= 14 with M, d atoms and with M = S S, d = S, part (3) step by step.

Before submission: the Lean release tag (macro `\leanrelease`); a second reading of the four theorems of `8ad32b6`. No citation is missing.
