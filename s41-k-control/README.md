# S41: Which Laws of Head Reduction over S Survive the Rules of K and I: A Control Experiment

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 10 pages.

Lean: lean-ski, modules `Ski/KControl.lean` (namespace `OrbitImage.KControl`), `Ski/ProtectedTower.lean`, `Ski/RaceForget.lean`, `Ski/UnitLaw.lean`, `Ski/UnitProtocol.lean`, `Ski/SpecBound.lean` and `Ski/Ledger.lean`, at commit `f551810` (the macro `\leancommit` in `main.tex`) on `master`, after pull requests [lean-ski #138](https://github.com/sigilante/lean-ski/pull/138) and [#146](https://github.com/sigilante/lean-ski/pull/146). Every theorem named below is listed in an `#audit_clean` block of `Ski/Audit.lean` (only `propext` and `Quot.sound`). The Lean build was not re-run for this paper; the notes `P3-E-endless-search` record a clean `lake build Ski.Audit Ski` for the first six modules, and the merge of #146 a clean build with `Ledger`.

The paper builds no endless search and no loop, and decides nothing about universality.

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Lemma 1 (embedding: an S-run is an SKI-run) | Lean: `KControl.kstep_of_tstep`, `krun_of_trun`, `trun_ne_of_krun_ne` |
| Theorem 2 (frozen first argument; survives) | Lean: `KControl.good_or_fire_K`, `good_krun`, `frozen_arg1_K`; law for S `OrbitCouple.frozen_arg1` |
| Theorem 3 (order law; survives) | Lean: `KControl.ord_kstep`, `ord_krun`, `order_law_K`; law for S `TwinLaw.order_law` (S40, Lemma 4) |
| Definition 4 (frame, call) | Lean: `OrbitNest.NCert` (`ifStart`, `ifEnd`), `OrbitNestS.frameSub`, `endSub`; "every g of T is in a call g a" is `OrbitCouple.Good 0 (g a) T` |
| Theorem 5 (template laws; survive) | Lean: (1) `KControl.bare_law_K`; (2) `bareg_law_K`; (3) `flip_law_K`, instances `try_no_frame_K`, `try_no_frame'_K`; (4) `reentryM_law_K`, also `reentryE_law_K`; invariants `w_kstep`, `w_frame`, `arg0_kstep`, `run_good_or_fire_K`, `noReturn_M_K`. Laws for S: `OrbitNestS.bare_law`, `bareg_law`, `reentryM_law` |
| Theorem 6 (protected towers; survives) | Lean: `ProtectedTower.step_inv`, `iter_inv`; law for S `hd_inv`; S35's round start `rs_ok`, `no_restart_iter`, `no_restart` |
| Theorem 7(1) (no decrement fails) | Law for S: `NoDec.no_dec` (S40, Theorem 10, case k = 0). Witness: `KControl.tDec`, `dec_run_K`, `no_dec_fails_K` |
| Theorem 7(2) (last occurrences fail) | Law for S: `OrbitNestS.lastOcc_trun`. Witness: `KControl.lastOcc_fails_K`, `lastOcc_krun_fails`; also `lastOcc_drop_K`, `lastOcc_I` |
| Theorem 7(3) (twin-pair law fails) | Law for S: `UnitLaw.twin_pair`. Witness: `UnitLaw.tg_step_K`, with `tg_no_step`, `tg_no_run`. That T_g has no twin pair is read off its three arguments BY HAND (Lean states only "the result of no step of S"); a one-line Lean lemma would close this |
| Theorem 7(4) (run after a race fails) | Law for S: `Forget.exit_heads`, stronger form `RaceForget.exit_parallel`. Witness: `RaceForget.exit_K`, `exit_parallel_fails_K` |
| Theorem 7(5) (baton law as stated fails) | Law for S: `OrbitNestS.baton_law`. Witness (identity inner context): `KControl.cBatonK`, `batonK_frame`, `baton_law_fails_K`; sub-lemma `noReturn_baton_fails_K` |
| The left-neighbour law (S40, Lemma 2) | NOT a failure: the run `UnitLaw.neighbour_fails_K` removes a twin, but at index 2, outside the law's hypothesis. The law is not restated for the SKI-run; its survival is not decided |
| Remark 8 (in each witness a step of K discards a term) | By hand, from inspection of the witness runs; not a theorem |
| Definition 9, Proposition 10 (the unit, with K) | Lean: `UnitLaw.UnitSpec`, `tK`, `aK`, `tK_run`, `aK_run`, `unit_K` |
| The exact target T_g (Section 5) | Lean: `UnitLaw.tg_no_run`; its three-step run is that of `FreeInput.start3`, read with atoms |
| Proposition 11 (a round from the routing specification; conditional; a format outside Definition 9) | Lean: `UnitProtocol.Spec`, `entry1`, `fire1`, `entry2`, `round_of_spec` |
| Proposition 12 (two bounds on routing, terms with atoms) | Lean: (1) `SpecBound.start_P0` composed with `needs_copy` (`step_inv`, `run_inv`); (2) `SpecBound.q_run`, `no_SSLAB`. The reading "B must be copied first" is a reading of the proof |
| A unit over S alone; a term over S that satisfies the routing specification; the baton law for SKI-frames with a non-degenerate inner context; the left-neighbour law for the SKI-run | Open; not claimed |
| An endless search, a loop, a driver | Not built |
| Universality of S | Not decided by anything here |

## Not in the paper

From the same round of work (notes `P3-E-endless-search`): `EndlessBridge` (the rounds of S35 as a pump; the outer frames `FrameW`, `FrameM` as hypotheses), `ProtectedTower.no_frameW`, `RaceForget.designB_parallel` and `FreeInput.free_round` (a round with a free input item) are not restated here. All hand arguments of the notes are left out.

## Reviews

- Wizard (statement fidelity against the Lean sources, 2026-12-15), two passes. First verdict MISSTATED: two substantive findings and nine small ones, all applied. (F1) The first draft listed the left-neighbour law as a failure; its witness does not meet the law's index >= 3 hypothesis, so it was removed from the failures and replaced by the twin-pair law. (F2) The first draft said the unit "reduces" to the routing question; the `S S b` format is outside Definition 9, and the text now says so. Second verdict SOUND WITH FIXES: three wording fixes (a proof-summary sentence of Theorem 5, the by-hand label of "T_g has no twin pair", the `start3` citation), all applied.
- Grammarian (Strunk and White, 2026-12-15): verdict needs-pruning; fixes applied (section openings, "unit g a" renamed "call", reused letters, abstract trimmed, claim-inflating words removed). Not applied: a corollary environment for the towers consequence; some terms are still defined by citation only (lead, race, nested certificate).

## Status

- 2026-12-15: first draft, 9 pages; Wizard (two passes) and Grammarian reviews applied. Depends on lean-ski #138 (not merged). Not Witchhunter-reviewed.
