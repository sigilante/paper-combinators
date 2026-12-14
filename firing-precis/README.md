# The Firing Law for the Combinator S: A Precis

This paper is not one of the numbered papers of the series. It is a consolidating summary: one law stated and proved, a map of the library results it consolidates (and of three related results that it does not), and what any construction must break. The law is built on the library simulations `FirstCall.lockstep` and, for its positional form, `TwoMark.lockstep2`; it stands behind several of the library's no-go results, not all of them.

Lean: `Ski/Firing.lean` (namespace `Firing`) in lean-ski, release v1.37.0 (commit `07ab904`), which contains the commit `806e8c8` the paper was checked against. The release and commit are the macros `\leanrelease` and `\leancommit` in `main.tex`. Every theorem named below is listed in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk).

## Names in Lean

| Paper | Lean |
|---|---|
| head step; head run `m →c m'` | `step?` under `hdS`; `ParityStack.Hd c m m'` |
| `σ_t` (K ↦ t; S, I fixed) | `SelfStop.er t I` |
| `K u₁ … u_k` | `on K us` (`SteeredLoop.on`) |
| `σ_K` is the identity | `Firing.er_K_id` |
| Theorem 1 (the law, both directions) | `Firing.firing` |
| Theorem 1, uniqueness of the call | `Firing.call_unique` |
| Theorem 1, exclusive for d ≥ 1; overlap at d = 0 | `Firing.excl_pos`; `Firing.branches_overlap` |
| Lemma 2 (commutation) | `SelfStop.er_step`, `SelfStop.er_hd`, `ForLoop.er_on` (as `Firing.sg_call`) |
| Lemma 3 (determinism) | `FirstCall.hd_det`, `CcHalve.hd_split`, `CcHalve.hd_cmp`, `FirstCall.hd_mid` |
| proof: lockstep | `FirstCall.lockstep` |
| proof: no run past the call | `Firing.not_past_call` |
| Corollary 4 (1)-(4) | `Firing.before_call`, `Firing.after_call`, `Firing.same_call`, `Firing.stop_law` |
| Corollary 5 | `Firing.no_return`, `Firing.blind` |
| the hypothesis of Cor. 4(1) is needed | `Firing.before_call_needs_hyp` (= `CcHalve.sealed_needs_noReturn`) |
| datum `I` stops at the call | `Firing.I_datum_stops` |
| Remark 6 (positional form); not an iff | `Firing.firing_img` (`TwoMark.Img`, `TwoMark.lockstep2`); `Firing.img_converse_fails` |
| Remark 7 (token machine) | `Token.arrival`, `Token.simulation` |
| Table 1, reproved rows | `Firing.sealed`, `Firing.core`, `Firing.no_parity_branch`, `Firing.conserve`, `Firing.first_call_law`, `Firing.fresh_after_call`; checked against `CcHalve.sealed`, `CcHalve.core`, `CcHalve.no_parity_branch`, `ValueLaw.conserve`, `FirstCall.first_call_law`, `TwoMark.fresh_after_call` by `type_of%` ascriptions at the end of `Firing.lean`, also `with_reducible` |
| extra ingredients of the reproved rows | `FirstCall.arrival_class`; `TwoStones.stn_hd`; `CcHalve.noReturn_T0`, `CcHalve.Cc_hdS`, `CcHalve.fa_er`, `CcHalve.noReturn_ne_S`; `ValueLaw.state_to_base`, `ValueLaw.fired_to_base_exact` |
| Table 1, hand-graded rows | `SealClosed.copies_no`, `TwoStones.two_stones`, `TwoStones.no_skip_bottom` |
| Table 1, not graded | `SealLayouts` (`layout_between`, `layout_behind`, `layout_prefix`, `layout_ext`), `OneStone.baked_law` |
| facts about data (Section 4) | `BorrowCounter.T0`; `CompactCounter` (format 1 counts `Cc`); `CcHalve.fired_to_base`; `ValueLaw.fired_to_base_exact` |
| novelty: library precursors | `FirstCall.lockstep`, `FirstCall.lockstep_excl` |

## Not in the library

- The routes of the three hand-graded rows of Table 1: a reading of the library proofs, checked by hand on exactly those three results; not a theorem. The two "not graded" entries were not classified.
- Section 5, "What any construction must break": items 1-4 are proved and cite the theorems they rest on; the closing paragraph gives two readings that are not theorems. The scope note on the library's refutations is in Section 6 (Scope).
- Remark 7 (labelled a reading): combines `Token.arrival` / `Token.simulation` with the definition of the call; not a separate library theorem.

## Status

- 2026-12-14: first complete draft, 6 pages. Statements taken from `Ski/Firing.lean` at `d1d1c96` and the module headers of `FirstCall`, `TwoMark`, `TwoStones`, `Seal`, `SealClosed`, `SealLayouts`, `OneStone`, `CcHalve`, `ValueLaw`, `CompactCounter`, `BorrowCounter`, `Token`. Not yet reviewed (statement fidelity, prose, hostile review all still to do).
- 2026-12-14: revised after a statement-fidelity review and a prose review. Table 1 in three labelled groups (six reproved, three related results graded by hand whose proofs do not use the law, two not graded); `first_call_law`, `no_parity_branch`, `core`, `fresh_after_call` and `two_stones` rows restated to match the Lean; "without the library proof" replaced (the law is built on `FirstCall.lockstep` and `TwoMark.lockstep2`, and `Firing.core` reuses the library's proof text); Section 5 reduced to the four proved items in run order, readings in a closing paragraph, scope note moved to Section 6; names qualified; Remark 7 labelled a reading. 7 pages, clean log.
