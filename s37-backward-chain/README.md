# S37: The Growth of a Backward Chain Does Not Detect Regularity: Two Chains over S

**Embargoed: do not push, release or circulate this branch until N. E. Davis says so.**

Lean: `Ski/Koopman.lean` (namespace `Koopman`; the file name is historical and the paper does not use the word), with `Ski/ArrNotRegular.lean` (`FinAlg`, `Rec`, `Arr`, `arr_not_regular`), in lean-ski, branch pure-s-launch @ `57f7e81` (not yet public). The commit is the macro `\leancommit` in `main.tex`. All names below are in the axiom gate of `Ski/Audit.lean` (`#audit_clean`, only `propext` and `Quot.sound`).

Build: `make` (latexmk). Page budget: 4 pages.

## Names in Lean

| Paper | Lean |
|---|---|
| step `t -> u` (rules of S, K, I at any position); normal | `WStep`; `InfNF.Normal` |
| head step (of an S-headed term) | `HStep` (`step?` under `hdS`) |
| automaton, state, recognises on D | `ArrNotRegular.FinAlg` (states `Fin N`), `FinAlg.eval`, `FinAlg.Rec` |
| stage `L_n`; reaches in m steps | `Pre R L n`; `Path R m` |
| `L_0 = L`, `L_n ⊆ L_{n+1}`, the two forms of `L_{n+1}` | `pre_iff`, `pre_mono`, `pre_succ_iff` |
| Lemma 1 (one backward step) | `pre1_recognisable` (any position), `pre1_recognisable_head` (head step); the triple: `preW`, `preW_eval`; `preH`, `preH_eval`; shape: `Shape`, `shapeOf` |
| numbers of states of the construction | `encW_M`, `encH_M` (codes: `Enc`, `Alg.toFin`) |
| every stage of a chain from a regular set is regular | `stage_rec` (instances `nf_stage_rec`, `head_stage_rec`) |
| Proposition 2 (stabilisation) | `pre_stable`, `pre_limit` |
| `V_∞ = Arr` | `arr_iff_stage` |
| Theorem 3 (1) | `nf_chain` (= `nf_stage_rec`, `nf_chain_strict`, `nf_stage_index`); four states: `nfFin_rec`; redex count `rc`, `rc_step`; `t_k` = `tn k`, `tn_stage_iff` |
| Theorem 3 (2) | `stages_and_arr` (= `head_stage_rec`, `arr_iff_stage`, `arr_not_regular`, `head_stage_index`), `head_chain_strict`, `head_stage_index_SK`; `d_k` = `dl k`, `dl_stage_iff`; target `HK` |
| `Arr` is not regular | `ArrNotRegular.arr_not_regular` (S36) |

Not in the library (cited or marked in the paper): Waldmann's theorem; the equivalence of regular tree languages with deterministic bottom-up automata; the counting remark after Proposition 2. Left out of the paper: the weaker bound from the S36 family (`fam_stage_iff`, `s36_stage_index`).

Not yet reviewed.
