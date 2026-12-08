# Draft: No finite automaton decides whether head reduction of S with one constant stops

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.** No series number; numbering is N. E. Davis's decision.

Lean: `Race`, `Divide`, `HeadTypes`, `Forget`, `DoubleLetter` in lean-ski, branch pure-s-self @ `98b8b77` (local, no release).

Review state (2026-12-08). The first version of this text (980c0f7) was reviewed for mathematics and for prose, and then rewritten; **the present text has not been reviewed**. The Lean statements of `Race`, `Divide`, `HeadTypes` and `Forget` were reviewed. Added since: the elementary proof of `Race.endless_O`, `no_table*` restricted to terms with one `K`, `HeadTypes.no_bound` (all three from the reviewer's own probe), `Forget.diff_any` (likewise), and `DoubleLetter` (not reviewed).

`check_stop.py` (plain Python 3, standard library, shares no code with Lean or the research scripts): `python3 -I check_stop.py`; last line `all checks: PASS`. Log: `check_stop-out.txt`.

Before submission: the Lean release tag (macro `\leanrelease`), and two citations marked TODO in the text (Ginsburg and Spanier; intersection types and head normalization).
