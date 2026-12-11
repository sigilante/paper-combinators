# S35: A Test That Returns in Pure S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/Rebase.lean`, `Ski/SlotLaw.lean`, `Ski/SlotRound.lean` and the modules they import
(`PausedCounter`, `ReaderCompare`, `ParityStack`), in lean-ski, branch pure-s-launch @ `e38c652` (local, no release).
The commit is the macro `\leancommit` in the preamble of `main.tex`; `refs.bib` uses the same macro.

## State of review (2026-12-11)

**Nobody has reviewed this text: not the mathematics, not the prose.** It is a first draft.
The Lean modules were reviewed (notes `UNIV-P4-FEEDBACK.md` §301); the paper follows the "AFTER REVIEW" blocks of
their headers. I did not rebuild the library for this paper.

## Names in Lean

| Paper | Lean |
|---|---|
| T, u(P), u^k(e) | `Launch.T3` (= `SlotRound.T3`), `PausedCounter.un`, `PausedCounter.tw e k` |
| `t =>^n t' ...` | `ParityStack.Hd n`, from `on t r` to `on t' (l ++ r)` (`SteeredLoop.on`) |
| Rule (T) for units | `PausedCounter.fire` |
| Lemma 1 (one layer against a handle) | `SlotLaw.lay`, `SlotLaw.lay_exit` |
| Lemma 2 (the compare); the term H | `ReaderCompare.compare_le`, `compare_gt`; `ReaderCompare.hh` |
| layer, unit layer, L^k(B) | `Rebase.al g x`, `Rebase.ul`, `Rebase.ut B k`; steps `al_step`, `ul_step` |
| Lemma 3 (rebase) | `Rebase.rebase` (junk `uj`) |
| C_{n,k}(M) | `Rebase.ct M n k` |
| Theorem 4 (1), (2), (3) | `Rebase.cond_lt`, `cond_ge`, `cond_zero` |
| Theorem 5 (1) | `SlotLaw.slot_law` (from `unwind_one`, `unwind_succ`; pieces `walk`, `bot`, `up21`, `up24`, `chain`); Q is `hc` |
| Theorem 5 (2) | `SlotLaw.exit_law` (from `exit_eq`, `exit_lt`; pieces `bot_exit`, `lay_exit`) |
| the lead Z_U(w), the visitor V | `SlotRound.Zl U w`, `SlotRound.Vis` |
| Theorem 6 (1) | `SlotRound.round` (pieces `lead_start`, `fire_vis`, `fall`) |
| Theorem 6 (2) | `SlotRound.exit` |
| Z_U^m(w), s(k, m) | `SlotRound.Zn U w m`, `SlotRound.st k m` |
| Corollary 7 (1), (2) | `SlotRound.rounds`, `SlotRound.search`; the example: `three_rounds` |

All of these are in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

## Not Lean theorems (calculations in the text, marked there)

- The closed form N = 17 j^2 + 64 j + 34 (from the definition of `st`: s(1, j) = 17 j^2 + 54 j).
- The count of leaves of the start of the search, (n - 2)(5 n + |M| + 12) + |w| + 7.
- "Any m >= n - 2 frames give M at the same step" (from `search` for every w and Z^m(w) = Z^(n-2)(Z^(m-n+2)(w))).
- That the lead is three layers, Z_U(w) = l_T(l_S(l_w(S U))) (an identity of terms, by unfolding).
- The closing paragraph's sentence on the companion paper has no citation; the Lean statement behind it is
  `NoQuine.no_open_piece` (same commit).

## Build

`make` (latexmk, pdflatex). 6 pages.
