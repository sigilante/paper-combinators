# S38: The Orbit Algebra of Pure S: Unique Primitive Factorization of Certified Cycles

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. Page budget: 10 pages (the draft has 9).

Lean: lean-ski, branch `p3-cfl` @ `04ddafd` (the macro `\leancommit` in `main.tex`). That branch contains
`p3-prim` @ `3d64bfe` (`Ski/OrbitPrim.lean`, the module of the main theorem) and adds `Ski/OrbitHeis.lean`,
which the paper uses only for Remark 12 (`split21`). `Ski/OrbitAlg.lean` is on lean-ski master (PR #128);
`Ski/MultiCert.lean` and `Ski/StallLaw.lean` are on master. Both branches are local (not pushed) as of
2026-12-15. `MultiCounter.trun_subst`, mentioned after Lemma 1 and not used, is on the sibling branch
`p3-orbC` @ `7c517eb`. Every name below is in the axiom gate of `Ski/Audit.lean` on its branch
(`#audit_clean`, only `propext` and `Quot.sound`).

## Names in Lean

| Paper | Lean |
|---|---|
| head run `t -m-> v`; endless | `ParityStack.Hd`; `Race.Endless` |
| open terms, open run, instance | `StallLaw.Tm`, `StallLaw.trun`, `StallLaw.inst` |
| Lemma 1 | `StallLaw.lift` |
| counter value `X_n`; phase; certificate (six fields) | `MultiCert.MCert.X`; `MultiCert.Phase`; `MultiCert.MCert` |
| fields `c_p, a_p, e_p` | `cY`, `ga`, `yb` |
| round state `R_i(n,Z)`; phase passes; passes for `t` | `MCert.R`; `MCert.phaseOk`; `MultiCert.check` |
| increment / `nxt`; round length; drift; cycle length `Λ_c(n)` | `MCert.nxt`; `MCert.phaseLen`; `MCert.drift`; `MCert.lenK 0 c.len n` |
| `nAt`, `steps` | `MCert.nAt`, `MCert.steps` |
| Lemma 3 | `MCert.phase`, `MCert.cycle`, `MultiCert.run`, `MultiCert.endless`; no normal form: `MultiCert.sound` |
| Example 4 | `MultiCert.c21`, `t21`, `OrbitAlg.check_c21`, `MultiCert.drift_21_32_36`, `MultiCert.cycleLen_21_32_36` |
| entry, generator, generator passes, closed word | `OrbitAlg.Entry`, `OrbitAlg.Gen`, `OrbitAlg.gOk`, `OrbitAlg.closed` |
| Proposition 5 | `OrbitAlg.check_factor`, `OrbitAlg.check_comp` (also `check_iff`, `phaseOk_eq`) |
| Definition 6 | `OrbitAlg.seq`, `OrbitAlg.pow`, `OrbitAlg.conj`; `OrbitPrim.conj_phases` |
| Proposition 7(1) | `OrbitAlg.check_seq`, `drift_seq`, `cycLen_seq` (with `MCert.cnt_add` to read `cnt 0 len n` as `n + drift`) |
| Proposition 7(2) | `OrbitAlg.check_pow`, `steps_pow`, `nAt_pow`, `drift_pow`, `cycLen_pow` |
| Proposition 7(3) | `OrbitAlg.check_conj`, `steps_conj`, `nAt_conj`, `drift_conj` |
| Example 8 | `OrbitAlg.check_pow21`, `check_conj21`, `check_seq21`; `OrbitPrim.cycLen_pow21`, `OrbitPrim.not_times21` |
| equality of certificates | `OrbitPrim.mcert_ext` |
| `v^k`; primitive; decidable; `c21` primitive | `OrbitAlg.rep`; `OrbitPrim.Primitive`; `OrbitPrim.primitive_iff`; `OrbitPrim.primitive21` |
| root, exponent, `per` | `OrbitPrim.root`, `OrbitPrim.wexpo`, `OrbitPrim.per` |
| Lemma 9 | `OrbitPrim.root_factor`, `root_primitive`, `eq_of_rep_eq` (via `Per`, `per_gcd`, `rep_of_per`, `len_eq_of_prim`), `root_rotateLeft` (via `rotateLeft_rep`, `primitive_rotateLeft`) |
| `prim`, `expo` | `OrbitPrim.prim`, `OrbitPrim.expo` |
| Theorem 10 | `OrbitPrim.passing_factor` (with `pow_prim`, `check_prim`, `pow_inj`, `prim_unique`) |
| Corollary 11 | `OrbitPrim.steps_prim`, `nAt_prim`, `len_prim`, `drift_prim`, `cycLen_sum`, `prim_conj`, `prim_conj_comm` |
| after Corollary 11 | `OrbitPrim.prim_pow21`; `OrbitArith.lenK_closed` |
| Remark 12 | `OrbitHeis.c21s`, `OrbitHeis.split21`, `OrbitHeis.split21_ret`, `OrbitHeis.split21_len` |

Not in Lean (pencil, stated as such or as arithmetic in the text): the cycle of `conj(c21,1)` written as
`29 + 16n` (Lean has `OrbitHeis.phi_conj21` and `cycLen_phi`, not cited); the identity
`Λ_c(n) = k Λ_p(n) + B d k(k-1)/2` (from `cycLen_sum` and `lenK_closed`); `seq(c21,c21)` having the phase
list of `pow(c21,2)` (`rep 2 l = l ++ (l ++ [])`); the remark that a cut at the first or last step of a frame
fails (`phaseOk` requires `frameLen ≥ 1`); the closing conjecture.

## Status

- 2026-12-15: first draft, 9 pages, builds clean (no undefined references, no overfull boxes). Not yet
  reviewed (Wizard for statement fidelity, Grammarian for prose).
