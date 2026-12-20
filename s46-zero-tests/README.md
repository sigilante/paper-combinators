# S46: What a Pure-S Zero Test Needs: Clocks, the Right-End Law and a Self-Rebuilder

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 7 pages.

Lean: lean-ski, modules `Ski/VaryTest.lean`, `Ski/ConstClock.lean`, `Ski/LoopBody.lean`, `Ski/RFed.lean` and
`Ski/RTail.lean` (and earlier modules for the certificates, the race and the loop: `MultiCounter`, `Forget`,
`ReloadBase`, `ReloadFix`, `FirstReader`, `Subtract`), at commit `8f8a64d` (the macro `\leancommit` in `main.tex`)
on `master`, the merge of pull request 174. Every theorem named in the paper is listed in an `#audit_clean` block of
`Ski/Audit.lean` at that commit (only `propext` and `Quot.sound`); the names were checked against that list. The
Lean build was not re-run for this paper.

The results concern head runs of `S`, with `K` and `I` as inert atoms standing for variables. Theorem 1 is about
the slot values of a certificate; Proposition 2 about a constant reload value; Proposition 5 about reuse through
`S p R'` only. Nothing is decided about universality.

## Names in Lean

| Paper | Lean |
|---|---|
| head run `t ->^n t'` | `ParityStack.Hd` |
| certificate, slot values `n_r`, uncoupled, phase passes | `MultiCounter.KCert`, `KCert.nAt`, `KCert.Uncoupled`, `KCert.PhaseOk` |
| call on `y`, nested stores `Y_k`, segments | `ConstClock.Call`, `ConstClock.nest`, `ConstClock.Tr` |
| letter `nu(q)`, wrapped store | `Subtract.nu`, `FirstReader.Ms` with indices `n, 46n, 6n, 1, 1` |
| rightmost leaf `rl`, `RL_R` | `RTail.rl`, `RTail.RL` |
| pair `S tau L_c^l(Q) L_c^a(P)`, exit | `Forget.Tl`, `Forget.Exit` |
| loop program `C`, reload program `rho_Y`, pair class | `ReusedLoop.cl`, `ReloadBase.cb`, `ReloadBase.Lq` |

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Theorem 1 (uncoupled: zero test eventually periodic in the round index) | Lean: `VaryTest.zero_periodic`, `VaryTest.zero_res`; transport to the run `MultiCounter.run`, `MultiCounter.sound`; the reading as a statement on zero tests is by hand; converse open |
| Proposition 2 (constant reload value: a clock) | Lean: `ConstClock.clock`, `pat_length`, `pat_get`, segments `seg_dec`, `seg_rel`; no claim that no other call lies between segments |
| Proposition 3 (wrapped store transparent: `186 + 52d` vs `176 + 52d`; empty store `65` / `55`) | Lean: `LoopBody.wrapped_pop`, `bare_pop`, `wrapped_empty`, `bare_empty`, `second`; any number of letters by hand induction |
| Theorem 4 (right-end law) — the one demonstration, given in full | Lean: `RTail.fed_end`, `RTail.never_bare`; steps `rl_step`, `rl_start`, `rl_hd`; weaker invariant `RFed.ord_step`, `RFed.no_tie` |
| Proposition 5 (reuse through `S p R'` re-runs the race: `8a + 7`, `8l + 11` steps) | Lean: `RTail.reround_le`, `RTail.reround_gt`, from `Forget.exit_le`, `Forget.exit_gt` |
| Remark 6 (reuse is circular) | Argument by hand, not a theorem |
| Question 7 (self-rebuilder) and its first consequence (`q >= 1`) | Open; consequence by hand from `ReloadFix.mus_unreach` |
| Trap-model search for Question 7 (sizes 4–6 none, 7–10 timed out) | Evidence only (`~/Code/ski/notes/checks/p3/trapSelf/`), not cited as proof |

## Status

- 2026-12-20: first draft, 7 pages; build clean (no undefined references, no overfull boxes; two mildly underfull
  lines in the bibliography). No independent Wizard or Grammarian review yet. Glossary entries added on the same
  branch.
