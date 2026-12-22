# S48 (PROVISIONAL): Re-entry in a Pure-S Reload Loop Reduces to One Routing Term

**The number and the title are provisional.** `s47` is taken by an unpublished draft ("tagged reload")
being corrected in another worktree, so this paper took the next free number; both the number and the
title should be settled before anything is circulated.

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 13 pages.

**The one demonstration** is Theorem 6 (Section 5): if a closed term `A` satisfies the crux
(Definition 5), then `T3 A` is a router, so re-entry in the store-in-front reload loop reduces to that
single property of that single term. The proof is four computed runs and is given in full. Section 6
says what the routing term is up against and states the equivalence it must satisfy
(Conjecture 8, traced and not proved).

Lean: lean-ski, commit `899dbfd` on the branch **`p5-zero`** (the macro `\leancommit` in `main.tex`),
and the scratch file `notes/checks/p4/zero/front2.lean` of the research notes at the same date
(2026-12-22). The two are *not* of the same standing, and the paper says so in Section 8:

* **Gated** (listed in an `#audit_clean` block of `Ski/Audit.lean`, which admits only `propext` and
  `Quot.sound`): the modules `Ski/SpineOrder.lean` (33 names) and `Ski/RouterCost.lean` (6 names), plus
  the library facts of Sections 2--3 (`Launch.L1_launch`, `LoopContract.hl_hold`,
  `LoopContract.PairC.hl`, `LastingPair.hl_second`, `LoopContract.chain_mus` and the loop's own rules).
  **The Lean build was not re-run for this paper**; the gate's acceptance is the one recorded for that
  commit (`lake build Ski.Audit`, 1918 jobs, at the parent commit `b3e73e8` for `SpineOrder`, and the
  six `RouterCost` names recorded at `899dbfd`).
* **Machine-checked but NOT gated**: everything cited from `front2.lean` (namespace `P5g` and the
  prelude it copies). No `sorry`, all names within `propext` and `Quot.sound`, Wizard-reviewed
  (SOUND-WITH-GAPS, findings applied) -- but it is a scratch file that copies scratch, and nothing in
  it is in the audit gate.
* **Evidence**: the four-line table of Section 6, the distance distribution, the saturation measurement
  and every number in Section 7 are machine traces (`notes/checks/p4/zero/trace/t20--t37.py`), recorded
  with their bounds. They are not proofs, and every one of the four searches in Section 7 is
  *fuel-bounded*.

## Names in Lean

| Paper | Lean |
|---|---|
| head run `t ->^n t'` | `ParityStack.Hd` |
| `a ⇒_n b`, `a ⇒ b` (head prefix, whatever follows) | `LoopContract.Go`, `LoopContract.To` |
| loop program `C` (sans serif), visitor `cv`, `zv`, `nn`, `T3`, `F1` | `ReusedLoop.cl`, `LastingPair.cv`, `ReusedLoop.zv`, `SameCopy.nn`, `Launch.T3`, `Launch.F1` |
| `rho` routes to `Z` (2) | `P5.Rt` (`front2.lean`) |
| pair of the loop over `Z` with first side `Y` (3) | `P5.PairL`; literal pairs `LoopContract.PairC`, `P5.PairL.of` |
| store chain over `C` | `LoopContract.Chain`, `P5c.St`, `LoopContract.chain_mus` |
| `hl(y, X)` | `FirstReader.hl`, `LoopContract.hl_hold` |
| zero branch's program `D_{alpha,y}` | `P5g.Dfront`, `P5g.dfront_pure`, `P5g.dfront_pair` |
| router (Definition 2), crux (Definition 5) | `P5g.Router`, `P5g.Crux` (and the stronger `P5g.Pick2`) |
| items `args(t)` | `SpineOrder.argsT`, `SpineOrder.argsT_spine` |
| origins, non-decreasing | `SpineOrder.origins`, `NonDec`, `Pw`, `SpineOrder.ordering_law_hd` |

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Proposition 1 (store in front: `hl(y, rho)` is a pair of the loop with first side `y`, for any router `rho`) | Scratch Lean `P5g.pairL_hl`; its three step counts (43, 5+k, 10) from the gated `LoopContract.PairC.hl`, `LoopContract.hl_hold`, `LastingPair.hl_second` |
| Theorem 3 (conditional endless run, and purity of the start) | Scratch Lean `P5g.next_front`, `endless_front`, `endless_front_lit`, `front_diverges`, `pure_start`, `dfront_pure`. **Conditional**: the hypothesis `Router alpha y` has no known instance |
| Remark 4 (even a completed route is a clock, not a counter) | By hand, from S46 Proposition 2 (constant reloads) |
| Theorem 6 (the reduction) -- **the one demonstration**, given in full | Scratch Lean `P5g.router_of_crux`, with `t3_hands`, `cv_hands`, `w_routes`, `front_diverges`, `pure_start`. Sufficiency only: `router_of_route` is one-directional, and "the crux is forced" is by hand |
| Proposition 7 (the deposited layer, and the escape term routes) | **Gated**: `Cost.t3_deposits`, `Cost.cv_spine` (both `rfl`), `Cost.escape_routes` (45 steps) |
| Conjecture 8 (the cost law: `alpha` routes iff the item after the visitor is a second-picker) | **Traced, not proved.** Positive direction at `t2 = cv v` is a trace (52 steps); the nearest theorem is Proposition 7(3); `Cost.Route` and `Cost.CostLaw` state the open half and do not prove it |
| Lemma 9 (ordering law) with proof | **Gated**: `SpineOrder.ordering_law_hd`, `ordering_law_state`, `Ordered_stepL`, `erase_stepL`, `stepL_relab`, `labels_stepL`. The labels are certified as origins by `stepL_relab` + `labels_stepL` **plus inspection**, not by the erasure simulation; the full ancestor statement has no formal counterpart |
| Corollary 10 (no item with an `alpha`-rightmost leaf behind a visitor) | **Gated**: `Necessity.zero_not_after`, `router_origins`, `alpha_item_first` |
| Remark 11 (the ordering law is silent at the crux: origins saturate) | Measured (`trace/t27.py`). The paper withdraws the earlier claim that the law is the spine of an item-counting argument |
| Section 7, clauses (a)--(d) and the fuel figures | Evidence only. Gnome-audited (CONFIRMED-WITH-CORRECTIONS); recorded as `L-Lean.RouterEnum.1` in `~/Code/ski/notes/LAWS.md` |
| Question 12 (does a router exist?) | Open |

## What the paper deliberately does not claim

* That no `alpha` exists. The searches are bounded and fuel-bounded (64--72% of runs truncated).
* That the ordering law supports the item-counting argument (Remark 11 says the opposite).
* That this gives a counter: the refill is the same store at every reload (Remark 4).
* That any of the `front2.lean` material is gated.

## Status

- 2026-12-22: first draft, 13 pages; build clean with latexmk (no undefined references, no overfull
  boxes; one mildly underfull line in the bibliography). No independent
  Wizard, Grammarian or Witchhunter review yet. No glossary entries added (the glossary is edited on
  its own branches; the new terms -- store-in-front pair, router, crux, second-picker, deposit, cost
  law -- are still owed there).
