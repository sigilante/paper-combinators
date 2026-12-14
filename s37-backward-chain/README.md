# S37: Unbounded Growth of a Backward Chain Does Not Detect Regularity

Lean: `Ski/Koopman.lean` (namespace `Koopman`; the file name is historical and the paper does not use the word), with `Ski/ArrNotRegular.lean` (`FinAlg`, `Rec`, `Arr`, `arr_not_regular`), in lean-ski, branch pure-s-launch @ `57f7e81` (tag `pure-s-chain-2026-12-12`). The commit is the macro `\leancommit` in `main.tex`. All names below are in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk). Page budget: 4 pages.

## Names in Lean

| Paper | Lean |
|---|---|
| step `t -> u` (rules of S, K, I at any position); normal | `WStep`; `InfNF.Normal` |
| head step (of a term headed by S) | `HStep` (`step?` under `hdS`) |
| automaton, state, recognises on D | `ArrNotRegular.FinAlg` (states `Fin N`), `FinAlg.eval`, `FinAlg.Rec` |
| stage `L_n`; reaches in m R-steps | `Pre R L n`; `Path R m` |
| `L_0 = L`, `L_n ⊆ L_{n+1}`, the two forms of `L_{n+1}` | `pre_iff`, `pre_mono`, `pre_succ_iff` |
| Lemma 1 (one backward step) | `pre1_recognisable` (any position), `pre1_recognisable_head` (head step); the triple: `preW`, `preW_eval`; `preH`, `preH_eval`; shape: `Shape`, `shapeOf` |
| numbers of states of the construction | `encW_M`, `encH_M` (codes: `Enc`, `Alg.toFin`) |
| every stage of a chain from a regular set is regular | `stage_rec` (instances `nf_stage_rec`, `head_stage_rec`) |
| Proposition 2 (stabilisation) | `pre_stable`, `pre_limit` |
| `V_∞ = Arr` | `arr_iff_stage` |
| Theorem 3 (heading: `nf_chain`, `stages_and_arr`, `head_chain_strict`, `head_stage_index_SK`), part (1) | `nf_chain` (= `nf_stage_rec`, `nf_chain_strict`, `nf_stage_index`); four states: `nfFin_rec`; redex count `rc`, `rc_step`; `t_k` = `tn k`, `tn_stage_iff` |
| Theorem 3, part (2) | `stages_and_arr` (= `head_stage_rec`, `arr_iff_stage`, `arr_not_regular`, `head_stage_index`), `head_chain_strict`, `head_stage_index_SK`; `d_k` = `dl k`, `dl_stage_iff`; target `HK` |
| `Arr` is not regular | `ArrNotRegular.arr_not_regular` (S36) |

Not in the library (cited in the paper, or named as not machine-checked in its closing paragraph): Waldmann's theorem; the equivalence of regular tree languages with deterministic bottom-up automata (determinisation); the counting remark after Proposition 2 (stated for a fixed domain D: the stages agree on D from some stage on). Left out of the paper: the weaker bound from the S36 family (`fam_stage_iff`, `s36_stage_index`).

## Status

- 2026-12-12: draft at ea1ff98, not yet reviewed.
- 2026-12-12: statement-fidelity and prose reviews applied (title without subtitle; first chain stated on the S-terms throughout; the nondeterministic remark and the Gilleron–Tison sentence and reference removed). 4 pages.
- 2026-12-12: final review pass (`7df0d74`). So the paper is reviewed for statement fidelity and for prose.
- 2026-12-12: a hostile final review; its findings are applied in this commit (new title "Unbounded Growth of a Backward Chain Does Not Detect Regularity"; Lemma 1 stated as presumably known; the closing sentence names the determinisation of tree automata as not machine-checked).
