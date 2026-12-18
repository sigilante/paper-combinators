# S38: The Orbit Algebra of Pure S: Unique Primitive Factorization of Certified Cycles

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. Page budget: 10 pages (the draft has 10).

Lean: every cited module (`Ski/ParityStack.lean`, `Ski/Race.lean`, `Ski/SpineLift.lean`, `Ski/StallLaw.lean`, `Ski/MultiCert.lean`, `Ski/OrbitAlg.lean`,
`Ski/OrbitArith.lean`, `Ski/OrbitPrim.lean`, `Ski/OrbitHeis.lean`) is on lean-ski master @ `17d3912`, as the
`leanski` entry of `refs.bib` says. Every name below is in the axiom gate of `Ski/Audit.lean` at that commit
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
| port (Lean `Entry`; not the rotating entry Z), generator, generator passes, closed word | `OrbitAlg.Entry`, `OrbitAlg.Gen`, `OrbitAlg.gOk`, `OrbitAlg.closed` |
| Proposition 5 | `OrbitAlg.check_factor`, `OrbitAlg.check_comp` (also `check_iff`, `phaseOk_eq`) |
| Definition 6 | `OrbitAlg.seq`, `OrbitAlg.pow`, `OrbitAlg.conj`; `OrbitPrim.conj_phases` |
| Proposition 7(1) | `OrbitAlg.check_seq`, `drift_seq`, `cycLen_seq` (with `MCert.cnt_add` to read `cnt 0 len n` as `n + drift`) |
| Proposition 7(2) (no passing hypothesis except for the drift) | `OrbitAlg.check_pow`, `steps_pow`, `nAt_pow`, `cycLen_pow`; `drift_pow` (phases pass) |
| Proposition 7(3) | `OrbitAlg.check_conj`, `steps_conj`, `nAt_conj`, `drift_conj` |
| Example 8 | `OrbitAlg.check_pow21`, `check_conj21`, `check_seq21`; `OrbitPrim.cycLen_pow21`, `OrbitPrim.not_times21`; `29 + 16n`: `OrbitHeis.phi_conj21`, `OrbitHeis.cycLen_phi` |
| equality of certificates | `OrbitPrim.mcert_ext` |
| `v^k`; primitive; decidable; `c21` primitive | `OrbitAlg.rep`; `OrbitPrim.Primitive`; `OrbitPrim.primitive_iff`; `OrbitPrim.primitive21` |
| root, exponent, `per` | `OrbitPrim.root`, `OrbitPrim.wexpo`, `OrbitPrim.per` |
| Lemma 9 | `OrbitPrim.root_factor`, `root_primitive`, `wexpo_pos`, `eq_of_rep_eq` (via `Per`, `per_gcd`, `rep_of_per`, `len_eq_of_prim`), `root_rotateLeft` (via `rotateLeft_rep`, `primitive_rotateLeft`) |
| `prim`, `expo` | `OrbitPrim.prim`, `OrbitPrim.expo` |
| Theorem 10 | `OrbitPrim.passing_factor` (with `pow_prim`, `check_prim`, `pow_inj`, `prim_unique`) |
| Corollary 11 | (1) `OrbitPrim.steps_prim`, `nAt_prim`, `zAt_prim`; (2) `len_prim`, `drift_prim`; (3) `cycLen_sum`; (4) `prim_conj`, `prim_conj_comm`; (5) `cycLen_sum`, `OrbitHeis.cycSum_closed`, `OrbitHeis.cycLen_phi`, `OrbitHeis.drift_phi` |
| after Corollary 11 | `OrbitArith.lenK_closed` (slope B = sum of block lengths); `OrbitPrim.prim_pow21` |
| Remark 12 | `OrbitHeis.c21s`, `OrbitHeis.split21`, `OrbitHeis.split21_ret`, `OrbitHeis.split21_len` |
| Remark 13 (gauge shift; Lean at lean-ski `p3-drift` @ `13ac74c`, [PR #151](https://github.com/sigilante/lean-ski/pull/151)) | `DriftOne.sh`, `DriftOne.f21`, `DriftOne.f21_check`, `f21_primitive`, `f21_drift`, `f21_phi` (with `OrbitTimes.phi_powers`, `OrbitHeis.cycLen_phi`); rounds `r ≤ 8` only: `DriftOne.same_cuts`, `same_states`, `labels_differ`; one-phase shift: `DriftOne.d21_ok`, `d21_drift`, `d21_phi` |

Not in Lean (pencil): `seq(c21,c21)` having the phase list of `pow(c21,2)` (`rep 2 l = l ++ (l ++ [])`);
Remark 12's primitivity of the three-phase list (phases 0 and 2 have block lengths 8 and 0;
`split21_len` gives only the lengths 3 and 2); the remark that a cut at the first or last step of a frame
fails (`phaseOk` requires `frameLen ≥ 1`); associativity of `seq` and `pow(pow(c,j),k) = pow(c,jk)` after Definition 6 (list form `OrbitPrim.rep_rep`); in Remark 13, that the round state of `sh(p)` at `n` is that of `p` at `n+1` and that a one-phase shift preserves the drift when the shifted phases still satisfy `c_q ≤ e_p` (telescoping; the integer sum Σ(e − c) is preserved on every list); Conjecture 14 and the unchecked assumption after it (cuts, changes of φ, absorption preserve the integer invariant Σ(e − c)).

## Status

- 2026-12-15: first draft, 9 pages, builds clean (no undefined references, no overfull boxes). Not yet
  reviewed (Wizard for statement fidelity, Grammarian for prose).
- 2026-12-15: revised after Wizard (SOUND WITH FIXES, W1–W12) and Grammarian (G1–G5) reviews:
  introduction rebuilt around the orbit algebra; Proposition 7(2) without a passing hypothesis (removes
  the loop in Theorem 10's proof); Corollary 11(5) added; Conjecture 13 stated once; related work and
  disclaimers moved to §6. 9 pages, builds clean. `\leancommit` macro removed; commit written literally in
  `refs.bib`.

- 2026-12-15: all cited Lean modules are on lean-ski master; the bibliography now cites master at 17d3912 (merge train #130–#135).
- 2026-12-15: Witchhunter (SHIP AFTER FIXES) applied: novelty claim narrowed (root passing is immediate
  from the definitions); interface renamed "port" (Lean `Entry`) to free "entry" for Z/z0; Conjecture 13's
  gauge move stated exactly; operations declared partial (Definition 6 has k ≥ 1; seq only under ∼₀),
  two pencil laws; `wexpo_pos`, `MultiCert.MCert.cnt_add`, `MultiCert.sound` (empty path) made exact;
  bbchallenge authors' initials and Endrullis–Zantema description checked against the sources and fixed;
  fixed date. Lean citation: master @ 17d3912. 10 pages, builds clean.
- Update: Remark 13 (gauge shift) added after Remark 12. Primitivity is a property of the phase list, not of
  the run: `f21`, `pow(c21,2)` with three phases origin-shifted, passes for `t21`, is primitive with drift 2,
  and has the cycle length of `pow(c21,2)`; Lean checks for `r ≤ 8` that the two share step counts and round states.
  Conjecture 14 restated with roots taken after the moves (the old form fails if cuts, choice of φ and
  absorption preserve drift; unchecked). Theorem 10 and Corollary 11 stand. Lean: `DriftOne` on
  lean-ski `p3-drift` @ `13ac74c`, PR #151, not yet merged. 10 pages, builds clean.
- Update: Remark 13 and the paragraph after Conjecture 14 revised after Wizard (sound with gaps) and
  Grammarian (needs pruning). Drift preservation under a shift now holds only while `c_q ≤ e_p`; the
  argument after Conjecture 14 uses the integer invariant Σ(e − c), which rotation and shifts preserve on
  every list; `DriftOne.d21_ok` cited; Remark 13 split into three paragraphs, Conjecture 14 into
  definition and claim; "pencil" defined once. 10 pages, builds clean.
