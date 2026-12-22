# S48 (PROVISIONAL): The Zero Branch of a Pure-S Reload Loop Reduces to One Routing Term

**The number and the title are provisional.** This paper absorbs the draft that had been numbered `s47`
("A Conditional Endless Reload Loop in Pure S", PR #55), whose subject -- the tag -- is Section 3 here,
"the route this replaces". Settle the number and the title before circulating.

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. 18 pages.

## Scope

Two routes for the zero branch of the S30 loop, and one reduction.

* **Section 3, the route this replaces (absorbed from the `s47` draft).** The next pair is assembled
  router first, as `j(R) tau`, so the store must travel behind the router in an item called a *tag*.
  The tag is defined behaviourally (Definition 1); if a term `D` hands the branch's visitor a tag, the
  loop reloads without end (Theorem 4), and the start is pure S when `D` is. **No `D` that hands over
  tags is known**, pure or otherwise. Section 3.1 is the one end-to-end exhibit either route has:
  four traced runs, for `m = 0,1,2,3`, each completing three reloads, with a `D` that contains `K` --
  and `K`'s erasure is what makes the tag arrive, which pure S cannot do. It is a trace, not a theorem.
* **Sections 4--5, the store in front.** `hl(y, rho)` is a pair of the loop for *any* `rho` that routes
  (Proposition 5), so the store is a parameter and the zero branch needs no tag. One hole is left: a
  closed `alpha` that routes the written visitor (Definition 6). With it, the loop has an infinite head
  reduction from a fixed start (Theorem 7).
* **Section 6, the one demonstration.** Theorem 10: if a closed `A` is a *crux* for `y` (Definition 9)
  -- its continuation heads its second argument, for the two arguments the loop actually supplies --
  then `T3 A` is a router for `y`. The proof is four runs and is given in full.
* **Section 7** says what that continuation is up against and states a conjectured equivalence
  (Conjecture 12, traced, not proved). Section 8 is four bounded searches; Section 9 is the limits.

**Neither route is a counter.** The refill is the same literal store at every reload, so even a
completed route gives a clock, by S46 Proposition 2 -- not re-entry with both counters intact, as
Section 1 defines it. The abstract says so in its third sentence; Remark 8 and Section 9 repeat it.

## Lean

lean-ski, commit `92576aa` on the branch **`p5-zero`** (the macro `\leancommit` in `main.tex`), plus
three scratch files of the research notes at the same date (2026-12-22). The two kinds are *not* of the
same standing, and Section 9 says so.

* **Gated** (listed in an `#audit_clean` block of `Ski/Audit.lean`, which admits only `propext` and
  `Quot.sound`): the modules `Ski/SpineOrder.lean` (33 names) and `Ski/RouterCost.lean` (7 names, the
  namespaces `Cost` and `Necessity`), plus the library facts of Sections 2--4 (`Launch.L1_launch`,
  `LoopContract.hl_hold`, `LoopContract.PairC.hl`, `LastingPair.hl_second`, `LoopContract.chain_mus`,
  `ReusedLoop.cl_closed` and the loop's own rules). **The Lean build was not re-run for this paper**;
  the gate's acceptance is the recorded one: `lake build Ski.Audit` at `b3e73e8` for `SpineOrder`
  (1918 jobs), and the `RouterCost` names at `899dbfd` and `92576aa`, which the branch's own log
  records as a clean full build with 40 names in the gate. An independent review re-ran
  `lake build Ski.Audit` at `92576aa` (exit 0, 40 gated names) and found that the gate has teeth.
* **Machine-checked but NOT gated**, in `~/Code/ski/notes/checks/p4/zero/`:
  * the tag route -- `P5c.Tg`, `tg_lit`, `launchT`, `pairT`, `Hands`, `next`, `endless_of_hands`,
    `endless_lit`, with the rules `P5t.C_writes`, `first_call`, `tag_launch`, `np_go`, `np_first`,
    `np_second` -- in `compose.lean` (ledger in `compose.out`);
  * its purity statement `P5p.pure_start_lit`, on `propext` alone, in `split.lean` (`split.out`);
  * the store-in-front route -- namespace `P5g`: `pairL_hl`, `next_front`, `endless_front`,
    `endless_front_lit`, `front_diverges`, `router_of_crux`, `C_pure`, `ba_pure`, `dfront_pure`,
    `pure_start` -- in `front2.lean` (`front2.out`).

  All three compile with no `sorry` and within `propext` and `Quot.sound`. They share one prelude,
  which a Wizard review found SOUND-WITH-GAPS (findings applied) and whose axiom ledger that review
  extended to every theorem, not only those the files print. **The files are not public**, so a reader
  can check neither them nor the review; the paper says so.
* **Evidence**: three of the four lines of the table in Section 7, the distance distribution, the
  location of the two router-carrying items at the deposit, the saturation measurement, the nine-step
  trace of the deposit, the 7-leaf bound on two adjacent copies, the sixteen step counts of
  Section 3.1, and every number in Section 8 are machine traces
  (`notes/checks/p4/zero/trace/t8.py`, `t20--t38.py`), recorded with their bounds. They are not
  proofs, and every one of the four searches in Section 8 is *fuel-bounded*.

## Names in Lean

| Paper | Lean |
|---|---|
| head run `t ->^n t'` | `ParityStack.Hd` |
| `a ⇒_n b` (head prefix, whatever follows), `a ⇒ b` | `LoopContract.Go` (gated), `P5.To` (scratch) |
| loop program `C` (sans serif), visitor `cv`, `zv`, `nn`, `T3`, `F1` | `ReusedLoop.cl`, `LastingPair.cv`, `ReusedLoop.zv`, `SameCopy.nn`, `Launch.T3`, `Launch.F1` |
| letter `mu`, base, stack of `m` letters | `StackTable.mu`, `SameCopy.ba`, `MuPair.mus` |
| `rho` routes to `Z`, pair of the loop over `Z` | `P5.Rt`, `P5.PairL` (literal pairs `LoopContract.PairC`, `P5.PairL.of`) |
| store chain over `C` | `LoopContract.Chain`, `P5c.St`, `LoopContract.chain_mus` |
| store program `C`, written visitor `w(R)`, `q_1(R,D)` | `P5t.C`, `P5t.w`, `P5t.q1` |
| `j(R)`, acts as a tag (Def. 1), literal tag, hands over tags (Def. 3) | `P5t.z`, `P5c.Tg`, `P5c.tg_lit`, `P5c.Hands` |
| `hl(y, X)` | `FirstReader.hl`, `LoopContract.hl_hold` |
| zero branch's program `D_{alpha,y}` | `P5g.Dfront`, `dfront_pure`, `dfront_pair` |
| router (Def. 6), crux (Def. 9) | `P5g.Router`, `P5g.Crux` (and the stronger `P5g.Pick2`) |
| items `args(t)` | `SpineOrder.argsT`, `SpineOrder.argsT_spine` |
| origins, non-decreasing | `SpineOrder.origins`, `NonDec`, `Pw`, `SpineOrder.ordering_law_hd` |

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Definition 1, Lemma 2, Definition 3, Theorem 4 (the tag route: if `D` hands over tags the loop reloads without end; pure start) | Scratch Lean `P5c.*` in `compose.lean`, `P5p.pure_start_lit` in `split.lean`. **Conditional**: `Hands` has no known instance, in pure S or with constants. Theorem 4(2) asks the *narrower* literal-store class, a stronger demand on `D` than 4(1) |
| Section 3.1 (instance with `K`) | Machine trace only (`trace/t8.out`), `m = 0,1,2,3`, three reloads complete each; **not pure S, not a theorem**. The sixteen step counts are the tracer's and are not reconciled against the step counts quoted elsewhere in the paper |
| `C` has 64 leaves | Counted by hand (carried over from the absorbed draft, where it was recounted from the definitions) |
| Proposition 5 (store in front: `hl(y, rho)` is a pair of the loop with first side `y`, for any `rho` that routes) | Scratch Lean `P5g.pairL_hl`; its three step counts (43, 5+4, 10) from the gated `LoopContract.PairC.hl`, `LoopContract.hl_hold`, `LastingPair.hl_second` |
| Theorem 7 (conditional endless run, and purity of the start) | Scratch Lean `P5g.next_front`, `endless_front`, `endless_front_lit`, `front_diverges`, `pure_start`, `dfront_pure`. **Conditional**: `Router alpha y` has no known instance. The converse in (3) is by inspection |
| Remark 8 (both routes give a clock, not a counter) | By hand, from S46 Proposition 2 (constant reloads) |
| Theorem 10 (the reduction) -- **the one demonstration**, given in full | Scratch Lean `P5g.router_of_crux`, with `t3_hands`, `cv_hands`, `w_routes`, `front_diverges`, `pure_start`. Sufficiency only: `router_of_route` is one-directional, and "the crux is forced" is by hand -- and is too narrow, since two items at the deposit carry the router |
| Proposition 11 (the deposited layer, and the escape term routes) | **Gated**: `Cost.t3_deposits`, `Cost.cv_spine` (both `rfl`), `Cost.escape_routes` (45 steps) |
| The escape state is one head step from a term of the tag route's *shape* carrying the released router `w R` | One head step, shown in Section 7 and recorded in `trace/t40.out` (1 step to the escape, 46 to the reader). A claim about the shape only: `j(w R) x` is **not** a pair of the tag route (`x` need not act as a tag), and that route's own pair carries the reader `R` there, reaching `nn R (cv v)` in one step and `R (cv v)` in eight, with the escape state in none of those eight steps (by inspection of them) |
| Conjecture 12 (the cost law: the deposit routes iff the item after the visitor heads **one of its router-carrying arguments**) | **Traced, not proved, in either direction.** Corrected from an earlier draft, which said "is a second-picker": at step 9 **two** items carry the router (items 2 and 4) and both reach the reader in 38 steps, by `w_routes`, which absorbs trailing items; located in `trace/t38.out`. The nearest proved statement is Proposition 11(3), which routes from the *escape* state, not the deposit. `Cost.Route` and `Cost.CostLaw` are definitions, proved nowhere |
| Lemma 13 (ordering law), **statement only** | **Gated**: `SpineOrder.ordering_law_hd`, `ordering_law_state`, `Ordered_stepL`, `erase_stepL`, `stepL_relab`, `labels_stepL`. The paper no longer carries the proof: Remark 15 says the law constrains nothing at the crux, so only Corollary 14 is used. The labels are certified as origins by `stepL_relab` + `labels_stepL` **plus inspection**, not by the erasure simulation; the full ancestor statement has no formal counterpart |
| Corollary 14 (no origin-0 item behind an origin-≥1 item) | **Gated in its origin-list form**: `Necessity.zero_not_after`, `router_origins`, `alpha_item_first`, `le_after`. The reading in terms of descent needs two further links -- which entry of `origins` is the loop's visitor, and origin 0 = "descends from `alpha`" -- and both are by inspection. The paper says so in the Corollary and in Section 9 |
| Remark 15 (the ordering law is silent at the crux: origins saturate) | Measured (`trace/t27.py`), **on four `alpha` only** (`T3`, `T3 (S S)`, `S (S S)`, `S S`), which the remark now states. The paper withdraws the earlier claim that the law supports an item-counting argument |
| Section 8, clauses (a)--(d) and the fuel figures | Evidence only. Gnome-audited (CONFIRMED-WITH-CORRECTIONS); recorded as `L-Lean.RouterEnum.1` in `~/Code/ski/notes/LAWS.md`. Clause (a)'s stop reasons re-run and reproduced exactly (`trace/t38.out`); its stop reasons, longest terminating run (206 steps), 1,824 reader-headed states over 309 candidates and item accumulation (about 0.47 per step, none shrinking) are recorded at the law's own rig and bound in `trace/t41.out`; clauses (b) and (d) **had no stop-reason run and their breakdowns are withdrawn** |
| Question 16 (does a router exist? does any `D` hand over tags?) | Open |

## What the paper deliberately does not claim

* That no `alpha` exists. The searches are bounded and fuel-bounded (about 64% of runs truncated where
  the stop reasons were recorded).
* That any `D` hands over tags. The one instance uses `K`.
* That the ordering law supports the item-counting argument (Remark 15 says the opposite).
* That this gives a counter, or re-entry as Section 1 defines it: the refill is the same store at every
  reload on both routes (Remark 8).
* That any of the scratch-file material is gated.

## Status

- 2026-12-22: the four conditions of the second Witchhunter pass are applied, and the paper still
  builds to 18 pages (latexmk, no errors, no undefined references). (1) **The bridge sentence of
  Section 7 is rewritten as a claim about the shape**: the escape state is one head step from a term of
  the tag route's shape carrying the *released* router `w R`, and 46 steps from the reader by
  Proposition 11(3); `j(w R) x` is not a pair of that route, and the route's own pair carries the
  reader. The old sentence said one head step took "Section 3's router-first pair, applied to the
  loop's visitor, to exactly this state", which is false of that pair: it reaches `nn R (cv v)` in one
  step and `R (cv v)` in eight. (2) Clause (a)'s **three previously unrecorded figures are recorded**,
  at the law's own rig and bound, in `trace/t41.out`, and Sections 8 and 9 cite it. (3) The
  **tracer-validation sentence is weakened to what the tree supports**: the canonical mirror
  `notes/checks/lib/ski.py` and its seven-case self-test, plus a review's agreement at 7 leaves; the
  claim of 4,000 random terms is gone and the owed differential test against the Lean's step function
  is stated as owed. (4) **`LoopContract` is added to Section 9's gated-namespace list**, with
  `Go`, `front` and `Chain` named. Also, per the same ruling, the second sense of "demonstration" (the
  `K` instance) is renamed to "exhibit", so that the series' term of art keeps one meaning. Declined,
  on the user's ruling: the reviewer's finding 6 (Lemma 13's free `D`, `np_second`'s 8 steps).
- 2026-12-22: merged draft, 18 pages. **s48 absorbs s47** (the user's decision): the tag route is
  Section 3, "the route this replaces", keeping the tag's behavioural definition, that route's
  conditional theorem and the `K` instance, and dropping the absorbed draft's duplicated setting and
  machinery -- its own loop section and S30 rule lemma, its pair and reader definitions, its separate
  Lean table and Limits section, and its open-questions section, all of which Sections 2 and 9 here
  already carry. One demonstration survives, the reduction. The merge also repairs the Witchhunter's
  finding 10: the architecture was motivated by appeal to unpublished work a reader could not check,
  and the route it replaces is now in the paper.
- 2026-12-22: all eleven findings of the Witchhunter pass on the pre-merge draft are answered. The
  substantive ones: the title and Section 1 no longer promise re-entry (the title now names the zero
  branch, and the clock ceiling is in the abstract); the crux's residual self-reference is disclosed in
  Definition 9 and in the abstract; Conjecture 12 is restated as "heads one of its router-carrying
  arguments" and the two-item enumeration that followed the narrower reading is marked as not
  exhaustive; "it is not vacuous" is reworded to say what it is about (the readers, not `Router`);
  clause (a)'s six figures are sourced and clauses (b) and (d)'s unsourced breakdowns are cut; Lemma 13
  keeps its statement and loses its proof; the "one S" arithmetic is corrected (the deposit layer is two
  leaves above the escape's and one above the largest routing layer); S45 is cited with its regime;
  `C_pure` is in the Section 9 list; and Remark 15 says that the saturation was measured on four
  `alpha`.
- Build: `make` with latexmk -- 18 pages, **no undefined references or citations, no overfull boxes**,
  nine mildly underfull lines in the Section 9 lists (long typewriter names in a narrow measure).
- Owed: a Witchhunter pass on the merged draft before any merge; glossary entries for store-in-front
  pair, router, crux, second-picker, router-carrying argument, deposit, cost law and tag (the glossary
  is edited on its own branch by another agent, and this branch does not touch it); a dated status line
  in the Hub.
