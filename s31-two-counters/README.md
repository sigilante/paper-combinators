# S31: Adding One Counter to Another in Pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/CounterTransfer.lean` (namespace `CounterTransfer`) and the modules it imports, in lean-ski, branch pure-s-launch @ `f28f833` (local, no release). The names used in `main.tex` are collected in the macros `\LN...` in its preamble.

## State of review (2026-12-09)

Nobody has reviewed the text, mathematics or prose. The Lean module was independently reviewed at `6a028fd`: no false theorem; its findings are applied in Lean (`f28f833`) and in this text. The additions of `f28f833` (`same_run`, `calls_before`, `more`, `pr_unique` come from the reviewer; `at_call` is new) have had one second reader or none.

## Names in Lean

| Paper | Lean |
|---|---|
| L; epsilon; B_b | `bt`; `en`; `B` |
| lambda_q, lambda'_{q,nu}; the packet | `bv`, `b1`; `pq` |
| K, Q, C | `rnd lu`, `qf lu`, `cb = pgm (rnd lu)`, with `lu` for U_epsilon L |
| D, P, X | `dt pt`, `pt`, `EndOfPass.ce (dt pt)` |
| mu, phi_y, beta, omega_X, alpha, A_n | `mu`, `fm`, `ba S cb`, `wr`, `A cb pt 0`, `A cb pt n` |
| rho_Q(h), Lambda_Q, Sigma_P, sigma(w), <P, z>, [Y \| Z] | `vk`, `lk`, `ck`, `cv`, `wk`, `hl` |
| eta_z; h = S q x; a join | `vw pt z`; `op` (one particular x); `ut lu` |
| Rules L2, L3, L4, C1, P3 | `load0`, `again1`, `report1`, `answer`, `en_rule` |
| Rules D1 and D2; D3 | `passes_lu`; `at_unit` |
| Lemma 2 | `there`, `nu_A`, `FirstReader.at_letter`, `EndOfPass.at_base` |
| Definition 3; Lemma 4 | `Pr` (with the x of the loop); `Pr.side` (parts 1 and 2), `Sys.walk`, `Sys.walkB` |
| Lemmas 5, 6, 7 | `fetch`, `round`, `finish` |
| M_{a,b}(e); with marks | `Start cb pt e a b`; `Start K I e a b` |
| Theorem 1 (1); (2); (3) | `at_call` (every i; the last one also `at_empty`); `loop`, `calls`; `closed`, `start_size`, `start_pure` |
| The marked run is the run of M_{a,b}(e), for an S-term e | `same_run` |
| No other calls before e; for a constant e | `calls_before` (and `Tr.only`); `calls_all` (one mark at a time) |
| M_{a,b}(epsilon e) = M_{a,b+1}(e) | `more` |
| The count on a pair alone; the pair determines it | `units`; `pr_unique` (also `units_unique`) |
| Control (rounds without a unit) | `control` |
| The number of calls of D | script only |
| The packet opened for any program R in the place of K | `opens`, `open_all` (not used in the paper) |

## check_transfer.py

Plain Python 3, standard library, shares no code with Lean or the research scripts: `python3 -I check_transfer.py`; last line `all checks: PASS`. Log: `check_transfer-out.txt`. It writes `o` for the exit e. It checks every rule of Table 1, the theorem for a <= 8 and b <= 5 (pure and marked runs, the pairs literally as in Definition 3), the count on each pair alone, the calls of D, the control, an exit that runs on (e = S calls P again), and prints the trace of the example.

Before submission: the Lean release tag (macro `\leanrelease`) and one citation marked TODO in the text (Minsky, two-counter machines; no entry in the .bib files of this repository).
