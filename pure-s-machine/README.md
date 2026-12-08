# Working document: Computing with S Alone

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

A working document, not a numbered paper. It collects the current theorems on computing in pure S, so that they can be split into papers later (Appendix A
suggests how). `main.tex` is the text; `make` builds `main.pdf`. Section 15 gives the grade of every result and the open questions; Section 14 lists the designs for a round machine that failed.

## Lean

None of these modules except the last line has a public release. Local commits in lean-ski:

| Module | Branch @ commit | Used for |
|---|---|---|
| `ParitySwitch` | parity-switch @ `a1ba13d` | the switch (proof in S28) |
| `ParityLoad` | parity-load @ `00f1856` | store, wait, load |
| `Horizon` | pure-s-horizon @ `32d5478` | two-argument horizon |
| `ParityStack` | parity-stack @ `4f5b3ad` | stack of return addresses |
| `Fold` | pure-s-fold @ `fb765c4` | automaton on a register |
| `Unit` | pure-s-unit @ `3ac6953` | numerals that build; two rounds |
| `TransferLoop`, `NoLetter`, `Successor`, `AddrStack` | pure-s-transfer @ `2d7828a` | Section 10 |
| `SteeredLoop`, `Race`, `SlotToll`, `Forget` | pure-s-steer @ `11ecc09` | Sections 11 to 13 |
| `SelfCount` | pure-s-self @ `d8a6d6b` | Section 11 (not reviewed) |
| `ParityReader`, `WriteOnlyMono` | released, v1.32.0, v1.33.0 | the reader; the horizon for distinct variables |

Sections 6 to 9 (jump, pumps, countdown, reuse, gate) are not in Lean. Their proofs have had one independent review within the project (of 53eaf25); the sentences corrected after it have not been reviewed again.

## check_machine.py

Plain Python 3, standard library only; it imports none of the research scripts and shares no code with Lean.

    python3 -I check_machine.py

Its last line is `all checks: PASS`. It takes seconds and little memory. Log: `check_machine-out.txt`. Items: 1 the rules on opaque symbols; 2 the first pump; 3 countdown numerals;
4 the numbers T_n, hand-over and exit; 5 one cycle of the second pump with T_n symbolic (this is part of the proof of the second pump), and real runs; 6 reuse and gate;
7 two remarks that are only computed (each letter of a register is run once; the head is at e K again later). Addresses are detected as terms, not only as tape positions.
`check_rounds.py` (same conditions, log `check_rounds-out.txt`) tests Sections 10 to 13. The searches of Section 14 are research scripts and are not shipped.

Sections 10 to 14 of the text have not been reviewed; Section 15 says which Lean statements have.

The stop-signal line of the status table comes from a research script, not from this one.
