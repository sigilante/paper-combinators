# S28: Three Blocks of Cells That Keep, Flip and Clear a Bit in Pure S

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Theorem 2 (1), every program, every pure-S tail, including the empty one | Lean: `ParitySwitch.switch_keep_hr` |
| Theorem 2 (2), every nonempty program | Lean: `ParitySwitch.switch_hr`; on the frame model with any tail, `switch` |
| The bit is the parity of the flips after the last clear (Definition 1) | Lean: `ParitySwitch.bit_spec` |
| Lemma 4 (15 runs, gaps), Lemma 5 (first block), Lemma 6 (test cell) | Lean: `K0_keep` .. `E0_clear`, `lift`, `trans`; `first`; `probes` |
| Proposition 10 (two-argument horizon) | Lean: `Horizon.horizon`, `Horizon.horizon_total` (branch pure-s-launch @ `e5f1052`); for distinct variables and m >= 1, up to renaming, also `WriteOnlyMono.hnf_head` (release v1.33.0) |
| The bound of Visser and van Oostrom from its proof (text after Proposition 10) | By hand, with standardization; the theorem is theirs |
| Proposition 11 (the last argument is never used), for a last argument that is an application, or that is `S`, `K` or a variable occurring in none of the three terms before it | Lean: `FifthArg.run_inv`, `last_kept`, `first_ne`, `inv_step`, `run_rest` (branch p3-endless @ `2d28cfc`, sigilante/lean-ski#138, open, not merged) |
| Proposition 11 for the other last arguments (`S`, `K` or a variable that occurs in the terms before it) | By hand |
| The runs after Proposition 11: the three hypotheses are needed; the run with the rule of K | Lean: `RoutingQ.ce_SS`, `FifthArg.ce_leaf`, `ce_a`, `control_K` (same commit); `Horizon.third_after_open` |
| Neither of Propositions 10 and 11 gives the other | By hand, from those runs |
| Corollary 7 (time; the second cell of a block shows the bit) | By hand from Lemma 4; the gaps of the first block are computed (item 2) |
| The test cell does not preserve the state; Example 8 | Script, concrete terms without a tail (items 7, 5) |
| Section 3: form (1) of the first entry after the first beta | Script (item 4) |
| Lemma 9 (second beta); why keep keeps | By hand; also checked on symbols (item 4) |
| Why flip flips: it loops over its third to fifth cells, twice or three times; why clear clears | Third cell of flip by hand; the rest by script, on symbols (item 4) |
| Proposition 12 (path of the head) | Computer-assisted: finite symbolic runs (items 1-3), then induction by hand. Not mechanized |

Theorem numbers are those of the built PDF (one shared counter). The Lean claims use no axiom beyond `propext` and `Quot.sound`; the claims by hand and by script
are outside that gate.

The Lean development is `Ski/ParitySwitch.lean` in lean-ski, on top of `Ski/ParityReader.lean`. It is on branch pure-s-launch of lean-ski (sigilante/lean-ski#116) @ `3fa9f03`; no release tag yet. Proposition 10 is `Ski/Horizon.lean`, on branch pure-s-launch @ `e5f1052`. Proposition 11 is `Ski/FifthArg.lean`, with `Ski/FifthGoal.lean` (`control_K`) and `Ski/RoutingQ.lean` (`ce_SS`), on branch p3-endless @ `2d28cfc` (sigilante/lean-ski#138), which is open and not merged; the modules are listed in the axiom gate of that commit.

## check_switch.py

Plain Python 3, standard library only. It imports nothing from lean-ski or the research scripts, but its two reducers are adapted from the
research scripts and from the script of S26 (`s26-n-uniform/check_uniform.py`). It shares no code with Lean.

    python3 -I check_switch.py

It compares its results with the values copied from the paper and exits non-zero if a check fails. *Its last line is `all checks: PASS`.* It takes a
few seconds and under 50 MB. Log: `check_switch-out.txt`.

The items: 1 the 15 block runs; 2 the three first blocks; 3 the test cell and its paths; 4 the computations of Section 3; 5 Example 8, with its
terms; 6 the gap of every cell and the path of the first `e`, with the second reducer on the concrete terms; 7 what `e` does to a program that goes on.
