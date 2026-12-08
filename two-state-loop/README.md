# Draft: A loop with two stores in pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.** No series number; numbering is N. E. Davis's decision. The folder and the branch keep their first name, `two-state-loop`.

Lean: `ReusedLoop` (the theorem), `TwoStateLoop` (one paragraph) and the modules they import, in lean-ski, branch pure-s-launch @ `1c19c5a` (local, no release).

## State of review (2026-12-09)

- The mathematics and the prose of the draft were reviewed at `6f03bc3`; the theorem and all numbers were confirmed. **The revision after `6f03bc3` is not reviewed.**
- Lean: the main theorems of `ReusedLoop` were reviewed at `a6c52f3` and those of `TwoStateLoop` at `17c4982`. The additions of `1c19c5a` are **not reviewed**; the paper uses `called_lit` (Theorem 1(1)) and `TwoStateLoop.called` from them.

## Names in Lean

| Paper | Lean |
|---|---|
| F, G, Lambda_Q, Sigma_P | `F1`, `F2`, `lk`, `ck` |
| nu_u, rho_Q(h), sigma(w), tau_N, <P, q> | `nn`, `vk`, `cv`, `bt2`, `wk` |
| mu, phi_y, beta_D, [Y \| Z] | `mu`, `fm`, `ba` (with any term for the S in J_S), `hl` |
| C, R, Y; gamma_Q | `ReusedLoop.cl`, `rd`, `cy`; `TwoStateLoop.cq` |
| M_{m,k}(D); with kappa for C | `ReusedLoop.Start cl ..`; `Start K ..` |
| Lemma 2 | `SameCopy.base_rule`; `MuPair.nu_mus` with `FirstReader.at_letter` |
| Definition 3; Lemma 4 | `ReusedLoop.Lp` (an inductive class); `Lp.go`, `Lp.first`, `Lp.second`, `again`. The first property of Definition 3 is in Lean only for the terms the loop needs |
| The first side is determined by q | by hand in the paper; `ReusedLoop.pair_unique` proves only that the number of letters agrees |
| Definition 5; k is determined | `FirstReader.Ms`; `ReusedLoop.ms_unique` |
| Lemma 6; Lemma 7 | `ReusedLoop.round`; `finish`, `leave`, `deliver` |
| Theorem 1 (1); (2); (3) | `ReusedLoop.called_lit`; `loop`, `loop_calls` (and `calls_all` for an inert D); `cl_closed`, `start_closed` |
| Empty second store; use of a packet | `ReusedLoop.bare_loop`; `Launch.visit` |
| Two round programs | `TwoStateLoop.called`, `loop`, `one_state`, `calls`, `calls0`, `calls1`, `prog_closed` |

## check_loop.py

Plain Python 3, standard library, shares no code with Lean or the research scripts: `python3 -I check_loop.py`; last line `all checks: PASS`. Log: `check_loop-out.txt`. The script writes F2 for G and kap for Sigma. It checks every rule of Table 1, the theorem for m <= 8 and k <= 4, the example, the version with two round programs for m <= 8 and k <= 3, and the remarks on the empty second store, on the end result without a loop, and on the term X.

Before submission: the Lean release tag (macro `\leanrelease`).
