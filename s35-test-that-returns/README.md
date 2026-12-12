# S35: A Two-Outcome Test in Pure S

(The directory and the branch keep the working name `s35-test-that-returns`.)

Lean: `Ski/ReaderCompare.lean`, `Ski/Rebase.lean`, `Ski/SlotLaw.lean`, `Ski/SlotRound.lean`, `Ski/NoQuine.lean` and
the modules they import (`PausedCounter`, `ParityStack`), in lean-ski, branch pure-s-launch @ `486f91d`
(tag `pure-s-return-2026-12-11`). The commit is the macro `\leancommit` in the preamble of
`main.tex`; `refs.bib` uses the same macro.

## State of review (2026-12-12)

First draft `5cb919b`; revised after one mathematical review (Wizard, binding) and one prose review (Grammarian, with
the coordinator's rulings). The revision had a second reading (five fixes, `dcf6b69`). So the paper is reviewed for statement fidelity and for prose; a hostile final review on 2026-12-12 followed, whose findings are applied in this commit. I did not rebuild the library for this paper.

## Names in Lean

| Paper | Lean |
|---|---|
| T, u(P), u^k(e) | `Launch.T3` (= `SlotRound.T3`), `PausedCounter.un`, `PausedCounter.tw e k` |
| constants | the two inert atoms `K`, `I` |
| `t =>^n t' ...` | `ParityStack.Hd n`, from `on t r` to `on t' (l ++ r)` (`SteeredLoop.on`) |
| Rule (T) | for units only: `PausedCounter.fire` |
| Lemma 1 (one unit against a handle) | `SlotLaw.lay`, `SlotLaw.lay_exit` |
| Lemma 2 (the compare); the term H | `ReaderCompare.compare_le`, `compare_gt`; `ReaderCompare.hh` |
| layer, unit layer, L^k(B) | `Rebase.al g x`, `Rebase.ul`, `Rebase.ut B k`; steps `al_step`, `ul_step` |
| Lemma 3 (rebase) | `Rebase.rebase` (junk `uj`) |
| made counter C_{n,k}(M) | `Rebase.ct M n k` |
| Theorem 4 (1), (2), (3) | `Rebase.cond_lt`, `cond_ge`, `cond_zero` |
| Theorem 5 (1) | `SlotLaw.slot_law` (Q existential; named in `unwind_one`, `unwind_succ` as `hc`; pieces `walk`, `bot`, `up21`, `up24`, `chain`) |
| Theorem 5 (2) | `SlotLaw.exit_law` (from `exit_eq`, `exit_lt`; pieces `bot_exit`, `lay_exit`) |
| the lead Z_U(w), the term V | `SlotRound.Zl U w`, `SlotRound.Vis` |
| Theorem 6 (1) | `SlotRound.round` (pieces `lead_start`, `fire_vis`, `fall`) |
| Theorem 6 (2) | `SlotRound.exit` |
| Z_U^m(w), s(k, m) | `SlotRound.Zn U w m`, `SlotRound.st k m` |
| Corollary 7 (1) | `SlotRound.rounds` (an instance, not in the paper: `three_rounds`, s(1, 3) = 315) |
| Corollary 7 (2) | `SlotRound.search_r` (for every r; from `search`) |
| Open paragraph, the impossible form | `NoQuine.no_open_piece`, `NoQuine.no_step7` (c = `K`, d = `I`) |

All of these are in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

## Calculations (not Lean theorems; each is marked where it occurs, or is a count of leaves)

- Rules (R), (T), (A) for arbitrary terms (Lean has (T) for units).
- Leaf counts: 5 (unit), 9 (unit layer), 12 (lead), and the start of the search,
  (n - 2)(5 n + |M| + 12) + |w| + 7.
- The identity Z_U(w) = l_T(l_S(l_w(S U))), by unfolding.
- The closed form N = 17 j^2 + 64 j + 34 (s(1, j) = 17 j^2 + 54 j from the definition of `st`).
- "Any m >= n - 2 leads give M at the same step" (n >= 3).

## Build

`make` (latexmk, pdflatex). 6 pages.
