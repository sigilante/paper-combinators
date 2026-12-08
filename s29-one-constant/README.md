# S29: No Finite Automaton Decides Whether Head Reduction of S with One Constant Stops

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.** Numbered S29 by N. E. Davis on 2026-12-09.

Lean: `Race`, `Divide`, `HeadTypes`, `Forget`, `DoubleLetter` in lean-ski, branch pure-s-self @ `c0baf9c` (local, no release).

Review state (2026-12-08). Two reviews of the mathematics (980c0f7, 9198269) and one of the prose (980c0f7). The second found every numbered statement and its Lean counterpart correct; its findings (a false remark on equality tests, the descriptions in Table 1, two loose sentences) are corrected here. **Not reviewed:** these corrections, the remark on equality tests after the proof of Theorem 1 (by hand), and the rewritten prose. All Lean modules used are reviewed.

`check_stop.py` (plain Python 3, standard library, shares no code with Lean or the research scripts): `python3 -I check_stop.py`; last line `all checks: PASS`. Log: `check_stop-out.txt`.

Before submission: the Lean release tag (macro `\leanrelease`). The two missing citations were added on 2026-12-09: Ginsburg and Spanier, Theorem 1.3, read in the paper; Coppo and Dezani-Ciancaglini 1978 and 1980 as credited in Accattoli and Guerrieri (read there, the two originals not read).
