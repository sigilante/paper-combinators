# Draft: A loop with two states and two stores in pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.** No series number; numbering is N. E. Davis's decision.

Lean: `TwoStateLoop`, `ReusedLoop` and the modules they import, in lean-ski, branch pure-s-launch @ `17c4982` (local, no release).

Review state (2026-12-09). `ReusedLoop` is reviewed at `a6c52f3`; the corrections and additions made after that review, and `TwoStateLoop`, are **not yet** reviewed. The text of this draft is **not reviewed**, neither the mathematics nor the prose.

`check_loop.py` (plain Python 3, standard library, shares no code with Lean or the research scripts): `python3 -I check_loop.py`; last line `all checks: PASS`. Log: `check_loop-out.txt`. The race of Section 4 is tested there for N <= 12, with every step started by the script; it is not proved.

Before submission: the Lean release tag (macro `\leanrelease`).
