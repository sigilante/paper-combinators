# S32: Subtract and Compare in Pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/Subtract.lean` (namespace `Subtract`) and the modules it imports, in lean-ski, branch pure-s-launch @ `f28f833` (local, no release; the module is unchanged since `1ab9445`). The names used in `main.tex` are collected in the macros `\LN...` in its preamble.

## State of review (2026-12-09)

**Nobody has reviewed this text: not the mathematics, not the prose.** It is a first draft. The Lean module was independently reviewed at `298b030` (no false theorem); the findings were applied at `bdf7c58`, which the same reviewer read again and found sound; three last fixes of that second reading were applied at `1ab9445` by the agent that keeps the notes, with no further reader.

## Names in Lean

| Paper | Lean |
|---|---|
| T, g, U_A M, J_c, <u> = S S u | `T3`, `g`, `U A M`, `J c`, `nn u` |
| [Y \| X] | `FirstReader.hl Y X` |
| F, phi_y, mu(y), beta_{e,C}, A_a | `F1`, `fm y`, `mu y`, `ba e C`, `mus (ba e C) a` |
| Phi, Lambda_P, r_P(h) | `FirstReader.fin`, `FirstReader.l0 P`, `FirstReader.v0 P h` |
| pi_q, nu(q), nu^b(M) | `rho q`, `nu q`, `nus M b` |
| P_M; b writers, one inside the other; W_M | `put M`; `puts M b`; `StackTable.pmu M` |
| L_Q (Section 2) | `FirstReader.LQ Q` |
| Rule for U | `RaceRound.U_rule` |
| Rules A1, A2, A3 | `StackTable.mu_write`, `PushPop.ly_rule`, `SameCopy.base_rule` |
| Rules H1 with B2; H2 | `FirstReader.Pk.hold` (H1 inside its proof); `TruePop.rest_rule` |
| Rules B1, B2, B3, B4 | `FirstReader.launch0`, `FirstReader.picks0`, `read`, `FirstReader.empty0` |
| Writers: P_M q => M nu(q) in 10; b writers in 10 b; W_M y => M mu(y) in 16 | `put_rule`; `puts_rule`; `StackTable.mu_push` |
| Lemma 2 (the visit) | `letter` with `FirstReader.Ms.trip`, `MuPair.nu_mus` (for every store of the class) |
| Definition 3 (stores of cost 0 and 10) | `FirstReader.Ms` with `j = o = 0` or `j = o = 1`; the form with cost 10 is the first of the four of `shape` |
| Lemma 4; Lemma 5 | `nu_pop` (124 + (w + f) + 9 j + o steps); `FirstReader.pop_empty` (55 + 9 j + o) |
| Theorem 1 (1), (2), numbers of steps | `compare` with `st`, `se` (also `subs0`, `subs1`, `st_values`, `se_values`) |
| The form of N in (1) | proof in the paper and script; Lean: `handed` (one of four forms) |
| The form of N in (2) | proof in the paper and script only; Lean's `compare` says only "some N" |
| Theorem 1 (3) | `verdict` (every e), `first` (e = S; with `sb`, `sb_hd`) |
| N determines a - b; nu^b(M) determines b | `ReusedLoop.ms_unique`, `ReusedLoop.ms_unique2`; `nus_unique`, `nus_inj` |
| Both cases again from any store of the class | `compare_ms` (no numbers of steps) |
| Both programs called in one run (a = b = 0, nu(M') for M) | `both` |
| Leaves of nu(q), mu(y) | `nu_size`, `StackTable.mu_size` |
| P_M and nu^b(M) are S-terms with M | `put_closed`, `nus_closed` |
| Other numbers of leaves; the five new arguments of P_M; 7805198 leaves | script only |

All of `Subtract` is in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

## check_compare.py

Plain Python 3, standard library, shares no code with Lean or the research scripts: `python3 -I check_compare.py`; last line `all checks: PASS`. Log: `check_compare-out.txt`. Its docstring holds the predictions registered before the first run and what went wrong in the first two runs: one registered number was wrong by my arithmetic (the control: 170 and 176 steps, not 118 and 124; the difference 6 held), and two checks had bugs of the script. It checks every rule of Table 1 and the two writers, Lemmas 2, 4, 5 for k <= 10, Theorem 1 (1) and (2) for a, b <= 12 with the forms of N, Theorem 1 (3) step by step for a, b <= 5 (e = S, two pairs of S-terms for M and C), the sizes, and the store of 7805198 leaves.

Before submission: the Lean release tag (macro `\leanrelease`). No citation is missing.
