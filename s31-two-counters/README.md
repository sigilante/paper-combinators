# S31: Adding One Counter to Another in Pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: the proof is the probe `wzfinish_Exact.lean` (namespace `Exact`, over lean-ski, branch pure-s-launch @ `1ab9445`, local). It is being moved into the library. **All Lean names below and in `main.tex` (macros `\LN...` in the preamble, and the entry `leanski` in `refs.bib`) are those of the probe and must be updated then.**

## State of review (2026-12-09)

First draft. Nobody has reviewed the text, mathematics or prose. The Lean proof has been re-elaborated (no `sorry`; `propext` and `Quot.sound` only) but **not independently reviewed**.

## Names in Lean (probe; to be updated)

| Paper | Lean |
|---|---|
| L; epsilon; B_b | `bt`; `en`; `B` |
| lambda_q, lambda'_{q,nu}; the packet | `bv`, `b1`; `pq` |
| K, Q, C | `rd`, `Qf`, `cb` |
| D, P, X | `dt pt`, `pt`, `EndOfPass.ce (dt pt)` |
| mu, phi_y, beta, omega_X, alpha, A_n | `mu`, `fm`, `ba S cb`, `wr`, `A cb pt 0`, `A cb pt n` |
| rho_Q(h), Lambda_Q, Sigma_P, sigma(w), <P, z>, [Y \| Z] | `vk`, `lk`, `ck`, `cv`, `wk`, `hl` |
| eta_z; h = S q x; a join | `vw pt z`; `op` (one particular x); `ut` |
| Rules L2, L3, L4, C1, P3 | `load0`, `again1`, `report1`, `answer`, `en_rule` |
| Rules D1, D2, D3 | `past_reader`, `past_join`, `at_unit` |
| Lemma 2 | `trip`, `nu_A`, `FirstReader.at_letter`, `EndOfPass.at_base` |
| Definition 3; Lemma 4 | `Pr` (with the x of the loop); `Pr.led`, `Pr.first`, `Sys.walk`, `Sys.walkB` |
| Lemmas 5, 6, 7 | `fetch`, `round`, `finish` |
| M_{a,b}(e); with marks | `Start cb pt e a b`; `Start K I e a b` |
| Theorem 1 (1); (2); (3) | `at_empty` (i = a; every i: `Sys.transfer`); `loop`, `calls`; `closed`, `B_size`, `start_pure` (the total number of leaves is not in Lean) |
| No other calls | `Tr.only`, `calls_all` (exit an inert constant) |
| The count on a pair alone | `units`, `units_unique` |
| Control (rounds without a unit); the calls of D | script only |

## check_transfer.py

Plain Python 3, standard library, shares no code with Lean or the research scripts: `python3 -I check_transfer.py`; last line `all checks: PASS`. Log: `check_transfer-out.txt`. It writes `o` for the exit e. It checks every rule of Table 1, the theorem for a <= 8 and b <= 5 (pure and marked runs, the pairs literally as in Definition 3), the count on each pair alone, the calls of D, the control, and prints the trace of the example.

Before submission: the Lean release tag (macro `\leanrelease`), the Lean names, and one citation marked TODO in the text (Minsky, two-counter machines; no entry in the .bib files of this repository).
