# S40: A Closed Loop Body over S Cannot Take an S-Coded Letter Off and Return

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. Page budget: 8 pages (the draft has 8).

Lean: lean-ski, modules `Ski/TwinLaw.lean`, `Ski/PassengerTouch.lean`, `Ski/NoDec.lean` and `Ski/NoDec2.lean`--`Ski/NoDec4.lean`, all on lean-ski master @ `17d3912` (the macro `\leancommit` in `main.tex`). Every name below is in an `#audit_clean` block of `Ski/Audit.lean` (only `propext` and `Quot.sound`).

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Lemma 2 (count, left neighbour, twin law) | Lean: `TwinLaw.trk_deep`, `trk_left`, `twin` |
| Proposition 3 (frozen nodes) | Lean: `TwinLaw.frozen_run`, `dec_frozen`, `dprime_frozen` |
| Lemma 4 (order law) | Lean: `TwinLaw.ord_step`, `order_law`; trailing items `NoDec2.ord_init_r` |
| Lemma 6 (Z-absorption) | Lean: `NoDec.gB_step`, `absorbed_no_dec`; any forbidden set `NoDec3.gBp_step`, `gBp_first` |
| Lemma 8 (Z-wrap reduction) | Lean: `NoDec.J_step`, `J_final`, `whole_good`, `wrap_wrapN`, `dec_needs_wrapN`; with trailing items `NoDec.main'` composed with `NoDec2.start_J_r` and `NoDec2.ord_init_r` |
| Lemma 9 (first touch) | Lean: `PassengerTouch.inv_step`, `first_touch`, `first_touch_next` |
| Records (e)-(g) of Inv' | Lean: `NoDec.inv_step'` |
| Theorem 10 (atom model) | Lean: `NoDec.start_full`, `noWrapN`, `full_step`, `reach`, `no_wrap_reach`, `no_dec`, `thd_vfree`; `NoDec2.no_dec_trail` |
| Lemma 11 (letter count) | Lean: `NoDec3.sub_ne_lt`, `sub_ne_num`, `notbad`; `NoDec4.rs_ne_lt`, `notbadZ` |
| Theorem 12 (real model) | Lean: `NoDec3.tstep_sub`, `gB_sub`, `sim_step`, `real_no_dec`, `real_no_dec_trail`, `real_no_dec_closed_trail` |
| Definition 13 / hand-over facts | Lean: `NoDec4.trun_rho`, `concrete_before`, `event_unique` |
| Theorem 14 (concrete continuation, first hand-over) | Lean: `NoDec4.concrete_no_dec`, `concrete_no_dec_noP`, `concrete_no_dec_closed_trail` |
| Remark 15 (inert continuation Zc = I, bodies without I, under the inert convention) | Lean for the run (`concrete_no_dec` with Zc = I, `trun_rho`); the one-line I-head argument and the counterexample t' = S(S(SSS)(SI)) (I (e_l A) at step 14) by hand |
| Finite runs: `TwinLaw.dprime_run` (rfl); `NoDec.wrap_to_dec`, `NoDec2.nhead_witness`, `nhead_before_Z`, `marker_l0`-`l2`, `NoDec3.real_wrap_l1`, `l2`, `NoDec4.generic_hit_l1`, `concrete_goes_on_l1` (decide) | Kernel-checked |
| Test for zero, Z-carrying trailing items, later/syntactic hand-overs, conversion, other codes and bases, run-time parameter | Open; not claimed |
| Universality of S | Not decided by anything here |

## Reviews

Each Lean module had a Wizard review recorded in `~/Code/ski/notes/P2-D2` to `P2-D8` (SOUND or SOUND WITH
GAPS, gaps of scope only); the paper had a Wizard review (SOUND WITH FIXES) and a Grammarian review on 2026-12-15, both applied.

## Status

- 2026-12-15: first draft, 8 pages, not yet reviewed.
- 2026-12-15: Wizard (SOUND WITH FIXES) and Grammarian reviews applied: title narrowed; Remark 15 restricted to bodies without I; abstract and introduction rebuilt; Lean paragraph without branch names.

- 2026-12-15: all cited Lean modules are on lean-ski master; the bibliography now cites master at 17d3912 (merge train #130–#135).
- 2026-12-15: Witchhunter (SHIP AFTER FIXES) applied: title narrowed to code S; metavariable x_1 renamed xi; S29 vocabulary mapped; real-model open decrement cited; compositions named; K/I start case; README cites master @ 17d3912.
