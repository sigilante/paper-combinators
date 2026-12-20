# S45: The Zero Exit Cannot Reinstall a Store: A Seven-Element Trap Model for Pure S

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 8 pages.
`check_trap.awk` rechecks the four table conditions (T1)–(T4) of the trap model by brute force, independently of Lean:
`awk -f check_trap.awk` prints four lines ending in `failures 0`.

Lean: lean-ski, modules `Ski/ReloadBase.lean`, `Ski/ReloadRun.lean`, `Ski/ReloadFamily.lean`, `Ski/ReloadFix.lean`,
`Ski/ReloadKeep.lean`, `Ski/RowFour.lean`, `Ski/Installer.lean`, `Ski/NoInstaller.lean`, `Ski/NoInstallerAll.lean`,
`Ski/ClosureGrammar.lean`, `Ski/MidOK.lean`, `Ski/ChainReg.lean`, `Ski/TrapModel.lean` and `Ski/TrapModelAll.lean`
(and earlier modules for the notation and the loop of S30), at commit `b05db4e` (the macro `\leancommit` in
`main.tex`) on `master`, the merge of pull request 172. Every declaration named in the paper is listed in an
`#audit_clean` block of `Ski/Audit.lean` at that commit (only `propext` and `Quot.sound`); the names were checked
against that list. The Lean build was not re-run for this paper.

The main theorem concerns head runs, a pure installer and pure `e`, inert atoms `u` and `R` (the atoms `K`, `I`), and
the target `R [mu^m beta_e(N_u) | R] rho`. It closes one route to an endless reused zero test, decides nothing about
other designs, and decides nothing about universality.

## Names in Lean

| Paper | Lean |
|---|---|
| head run `t ->^n t'` | `ParityStack.Hd` |
| `N_u`, `J_c`, `T`, `F` | `SameCopy.nn`, `SteeredLoop.J`, `Launch.T3`, `Launch.F1` |
| base `beta_e(C)`, letter `mu`, `phi`, store `mu^m beta_e(C)`, holder `[Y \| X]` | `SameCopy.ba`, `StackTable.mu`, `StackTable.fm`, `MuPair.mus`, `FirstReader.hl` |
| loop program `C`, end program `E` | `ReusedLoop.cl`, `ReusedLoop.cy` |
| reload program `rho_Y` | `ReloadBase.cb` |
| value `[[t]]`, table `A`, `H`, `Reach` | `TrapModel.iv`, `TrapModel.tbl`/`A`, `TrapModel.Hl`/`H`, `TrapModel.Reach` |

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Setting: zero branch call `C n R` (22 steps) | Lean: `SameCopy.base_rule`, `EndOfPass.at_base` |
| Setting: reload rule (4 steps), reload (147 steps), pair class, pass for all `m` | Lean: `ReloadBase.cb_rule`, `ReloadBase.reload`, `ReloadBase.Lq`, `ReloadBase.zero`, `ReloadRun.pass` |
| Proposition 1 (two reloads, exactly `5926 + 104k` steps; pure start of `422 + 33k` leaves plus those of `C_D`) | Lean: `ReloadRun.two_reloads`, `ReloadRun.start2_pure`; composition via `ReloadRun.ends` |
| Section 3: family of bases falls through to the bottom program | Lean: `ReloadFamily.cascade`, `ReloadFamily.chain`; that an installer would give an endless run is a sketch (hand), converse not argued |
| Definition 2 (installer) | Definition |
| Installer search (≤ 12 leaves, `e = S`, `m = 0`, ≤ 400 steps, none found) | Evidence only (`~/Code/ski/notes/checks/p3/inst-search/`), not cited as proof |
| Lemma 3 (end shape; data never the whole end of a run) | Lean: `ReloadFix.hd_two`, `mu_unreach`, `ba_unreach`, `mus_unreach`, `cb_unreach`, `hl_reach`; one-line reason by hand |
| Lemma 4 (last argument) | Lean: `ReloadKeep.hd_last`, `ReloadKeep.hd_two_last`; one-line reason by hand |
| Lemma 5 (first contact) | Lean: `RowFour.first_contact_le_one` |
| Reading of the zero branch after Lemma 5 | Lean: `Installer.keep_prefix`, `NoInstaller.first_use`; examples `Installer.two_wrap`, `NoInstaller.first_use_noW₂`; the reading is by hand |
| Definition 6 (trap model) and (T1)–(T4) | Lean (`decide`): `TrapModel.tbl`, `A`, `Hl`, `H`, `Reach`, `iv`, `h_redex`, `h_cong`, `reach_h`, `sink`; rechecked by `check_trap.awk` |
| Theorem 7 (no installer at any depth) — the one demonstration, given in full | Lean: `TrapModelAll.no_installer_all` (case `m = 0`: `TrapModel.no_installer`); steps `TrapModel.step_h`, `hd_reach`, `iv_pure`, `iv_atom`, `TrapModelAll.iv_ba`, `iv_mu`, `iv_mus`, `iv_RW_all` |
| Remark 8 (every reached term has value 1 or 4; other target lists; value 0 suffices) | By hand, from the proof |
| Remark 9 (invariant route and its failure) | Lean: `NoInstallerAll.installer_needs_cl`, `ClosureGrammar.good_hd`, `MidOK.no_installer_of_chain`, `ChainReg.hd_t1`, `hd_t2`, `chain_fails`, `cl_not_hg3`; the regress is by hand |
| Remark 10 (trap models as certificates; Z3 provenance) | General statement by hand (the proof of Theorem 7 is its instance); the Z3 search is provenance |
| Limits: generic values transfer only until `u` or `R` reaches the head | By hand |

## Status

- 2026-12-20: first draft, 8 pages; build clean (no undefined references, no overfull boxes; three mildly underfull
  lines, two of them in the bibliography). No independent Wizard or Grammarian review yet. Glossary entries not yet added (drafted
  outside the repository, to be added when the current goal finishes).
