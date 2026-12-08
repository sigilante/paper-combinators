# S28: Three Blocks of Cells That Keep, Flip and Clear a Bit in Pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.** Remove this line when the embargo ends, and set
the release tag (`\leanrelease` in `main.tex`).

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Theorem 2 (1), every program, every pure-S tail, also none | Lean: `ParitySwitch.switch_keep_hr` |
| Theorem 2 (2), every nonempty program | Lean: `ParitySwitch.switch_hr`; on the frame model with any tail, `switch` |
| The bit is the parity of the flips after the last clear (Definition 1) | Lean: `ParitySwitch.bit_spec` |
| Lemma 4 (15 runs, gaps), Lemma 5 (first block), Lemma 6 (test cell) | Lean: `K0_keep` .. `E0_clear`, `trans`; `first`; `probes` |
| Corollary 7 (time; second cell of a block shows the bit) | By hand from Lemma 4; the gaps of the first block are computed (item 2) |
| The test cell does not preserve the state; Example 8 | Computed (items 7, 5) |
| Section 3: form (1) of the first entry after the first beta | Computed (item 4) |
| Lemma 9 (second beta); why keep keeps | By hand; also checked on symbols (item 4) |
| Why flip flips (passes, end), why clear clears (end) | Third cell of flip by hand; the rest evaluated on symbols (item 4) |
| Proposition 10 (path of the head) | Computer-assisted: finite symbolic runs (items 1-3), then induction by hand. Not mechanized |

Theorem numbers are those of the built PDF (one shared counter). No claim uses classical reasoning.

The Lean development is `Ski/ParitySwitch.lean` in lean-ski, on top of `Ski/ParityReader.lean`. **It has no public release yet** (local commit `a1ba13d`).

## check_switch.py

Plain Python 3, standard library only; it shares no code with lean-ski or the research scripts.

    python3 -I check_switch.py

It compares its results with the values copied from the paper and exits non-zero if a check fails. *Its last line is `all checks: PASS`.* It takes a
few seconds and under 50 MB. Log: `check_switch-out.txt`. Item 6 compares with a separate reducer on the concrete terms.
