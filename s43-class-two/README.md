# S43: An Uncoupled Certified Cycle of Pure S Acts as One Heisenberg Element

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 7 pages (six of text; the last holds the end of the references). Context: S39, *The
Certified Cycles of Pure S Map into the Heisenberg Group* (directory `s39-heisenberg-core`), treats one-counter
certificates; this paper treats certificates with k slots, for one orbit.

Lean: lean-ski, modules `Ski/ClassTwoK.lean`, `Ski/Conserve.lean`, `Ski/OrbitJordan.lean` and `Ski/VaryTest.lean` (with `Ski/OrbitImage.lean` for the coupling test and
`Ski/MultiCounter.lean` for the certificates), at commit `8f8a64d` (the macro `\leancommit` in `main.tex`) on
`master`, the merge of pull request 174. Every declaration named below is listed in an `#audit_clean` block of
`Ski/Audit.lean` at that commit (only `propext` and `Quot.sound`); the names were checked against that list. The
Lean build was not re-run for this paper.

The paper composes no certificates and decides nothing about universality.

## Status of the claims

Numbers are those of the built PDF (one shared counter). Unqualified `KCert.` names are in
`MultiCounter.KCert`; `HeisK.` names are in `ClassTwoK.HeisK`.

| Claim | Status |
|---|---|
| Section 2 (certificates with k slots; run; copy-map update; period; drift; time data) | Lean: `MultiCounter.KCert`, `KCert.PhaseOk`, `MultiCounter.check`, `KCert.nAt`, `KCert.steps`, `MultiCounter.run`, `MultiCounter.endless`, `KCert.CoupledAt`, `KCert.Uncoupled`, `KCert.nxt_ap`, `KCert.IsPeriod`, `KCert.period_exists`, `KCert.drift`, `KCert.nAt_per`, `KCert.tcyc`, `KCert.tcyc_len`, `KCert.Dk`, `KCert.cycLen_per`, `Conserve.Conserve`, `KCert.Visible` |
| Lemma 1 (conservation gives uncoupled; equivalence for checked visible certificates) | Lean: `Conserve.uncoupled_of_conserve`, `Conserve.conserve_iff` |
| Definition 2, Lemma 3 (the monoid H_k: associativity, action, power formula, commutator, N^2, N^3) | Lean: `ClassTwoK.HeisK`, `ClassTwoK.dot`, `HeisK.act`, `HeisK.N`, `HeisK.mul_assoc`, `HeisK.one_mul`, `HeisK.mul_one`, `HeisK.act_mul`, `HeisK.pow_formula`, `HeisK.act_pow`, `HeisK.comm_central`, `HeisK.mul_comm_iff`, `HeisK.N_sq`, `HeisK.N_cube`, `HeisK.N_sq_eq_zero_iff` |
| H_k not commutative for k >= 1 (explicit pair); embedding in a generalized Heisenberg group over Z; class two of that group | Pencil (from `mul_comm_iff`; one matrix product; Clement–Majewicz–Zyman 2017). Not used by the theorem |
| Theorem 4 (1) (l cycles act as the eventual element on the orbit, from cycle k + 1; hypothesis: uncoupled and every phase passes, which a check gives) | Lean: `KCert.heisK`, `KCert.st`, `KCert.eventual_heis`, `KCert.phaseOk_all`; under conservation `KCert.eventual_heis_of_conserve`. Proof uses `KCert.phaseLen_eq`, `KCert.tseg_len`, `KCert.steps_tcyc`, `ClassTwoK.lin_eq_dot` |
| Theorem 4 (2) (area term = l Dk l = second difference of the step count) | Lean: `KCert.area_eq`, `KCert.steps_second_diff_K`, `KCert.tseg_len_per` |
| Theorem 4 (3) (N^3 = 0; N^2 != 0 iff second difference != 0) | Lean: `HeisK.N_cube`, `HeisK.N_sq_eq_zero_iff` with `area_eq`. Assembly, and the reading as "nilpotency index exactly three iff time quadratic in the number of periods", by hand |
| Corollary 6 (1) (powers; closed form of the step count) | Lean: `KCert.eventual_heis_pow`, `KCert.steps_heis_pow` |
| Corollary 6 (2) (no cubic term on every residue class) | Lean: `KCert.no_cubic_K`, `KCert.no_cubic_of_conserve` |
| Example 7 (c15: element ((0,1),(0,12),13), area 12, index 3, steps 66 + 43q + 6q^2; the triples heisK(c,1) of c39 and of ofMulti c21, the latter for t21' = S(SSS)S(S(SSS))S; no period proved for these two) | Lean, kernel evaluation: `MultiCounter.Ex15.check15`, `OrbitJordan.Inst.uncoupled15`, `Conserve.conserve15`, `Conserve.visible15`, `OrbitJordan.Inst.isPeriod15`, `ClassTwoK.Inst.heis15`, `area15`, `nsq15`, `steps15_heis`, `OrbitJordan.Inst.steps15`; `ClassTwoK.Inst.heis39`, `nsq39`, `heis21`, `nsq21` |
| ofMulti c21 (MultiCounter.Ex21.c21, for t21') is a different certificate of a different term from S39's c21 (Phi = (1,16,37)) | Stated; the terms differ by inspection |
| The phantom c15' (checked, not visible, not conserving, not uncoupled) | Lean: `Conserve.phantom_witness` |
| Instances are certificates of pure-S terms | Lean: `check15`, `MultiCounter.Ex21.check21K` (t21'), `MultiCounter.Ex39.check39` (the term reached from t39 by a fixed path of head steps and argument choices) |
| Remark 5 (zero tests: whether a slot is zero is eventually periodic in the round index, under the theorem's hypotheses; certificate level, carried to the run when checked) | Lean: `VaryTest.zero_periodic`, `VaryTest.zero_res`, `MultiCounter.sound` |
| Coupling suffices for a zero test with data-dependent outcome (converse of Remark 5) | Open |
| Every checked visible certificate conserves layers | Open |
| A sequencing operator or homomorphism law for certificates with k slots | Not in the library; nothing composes |
| Universality of pure S | Not decided by anything here |

## Scope

The theorem concerns one orbit: the generated monoid is cyclic, so "class two" means membership in the ambient
monoid H_k and the Jordan type of the element (N^2 != 0 = N^3), not a property of the generated monoid. H_k has
natural entries; it is not commutative for k >= 1 and is commutative for k = 0. The eventual cycle map is a
translation only on the orbit's tail and only for l cycles at once. The theorem uses no property of S.

## Status

- 2026-12-18: first draft, 7 pages; Grammarian-style self-pass. No independent Wizard or Grammarian review yet.
- 2026-12-18: revised per Wizard (math correct; provenance error F1 fixed: the paper's c21 is `ofMulti MultiCounter.Ex21.c21` for t21' = S(SSS)S(S(SSS))S, not S39's c21; F2-F8 applied) and Grammarian (abstract leads with the theorem, CoupledAt as a list, Section 5 pruned). 7 pages (six of text).
- 2026-12-20: fidelity check against lean-ski master `8f8a64d` (every cited name compared with its statement; no statement-level mismatch); Part (2) gloss made exact, `conserve39`/`conserve21` cited, Remark 5 (zero tests are eventually periodic under the theorem's hypotheses; converse open) added from `VaryTest`; commit macro moved to `8f8a64d` (pull request 174). 7 pages. No independent review of this revision yet.
