# S42: The Cut Times of a Certified Cycle of Pure S Are Quadratic Progressions

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 5 pages. Definitions
(certificates, passing phases, `steps`, `pow`, drift, cycle length, the Heisenberg image `Phi`) are those of
S38, *The Orbit Algebra of Pure S* (directory `s38-orbit-algebra`), and S39, *The Certified Cycles of Pure S
Map into the Heisenberg Group* (directory `s39-heisenberg-core`).

Lean: lean-ski, modules `Ski/OrbitTimes.lean` and `Ski/InverseTable.lean`, with the modules of S38 and S39
they import, at commit `516d69b` (the macro `\leancommit` in `main.tex`) on `master`, after pull request
[lean-ski #148](https://github.com/sigilante/lean-ski/pull/148). Every declaration named below is listed in an
`#audit_clean` block of `Ski/Audit.lean` at that commit (only `propext` and `Quot.sound`). The Lean build was not
re-run for this paper.

The paper decides nothing about universality.

## Status of the claims

Numbers are those of the built PDF (one shared counter).

| Claim | Status |
|---|---|
| Definition 1 (`A`, `B_r`, `C_r`, residue quadratic `q_r`); `2 q_r(m) = A m^2 + (2 B_r - A) m + 2 C_r`; `A > 0` iff some block is positive and the drift is positive | Lean: `OrbitTimes.A`, `B`, `C`, `qpoly`, `two_qpoly`, `A_pos_iff`; sums `OrbitArith.off`, `blk`, `base` |
| Theorem 2(1) (`steps (m L + r) = q_r(m)`) | Lean: `InverseTable.steps_coeff`, `OrbitTimes.steps_qpoly`; from `OrbitArith.steps_closed`, `OrbitArith.nAt_closed`, `OrbitTimes.qpoly_eq_stepsAt` |
| Theorem 2(2) (the cut times are the union of the `L` progressions) | Lean: `OrbitTimes.times_quadratic_union`, `OrbitArith.len_pos_of_ok` |
| Theorem 2(3) (`C_r` = time of round `r`; `B_r` = first cycle from round `r`; the next cycle is longer by `A`) | Lean: `InverseTable.C_eq`, `B_eq`, `A_eq` |
| Theorem 2(4) (`A = x y`, `B_0 = z + y n0`, `C_0 = tau`) | Lean: `InverseTable.phi_coeffs`; via `OrbitHeis.cycLen_phi`, `OrbitHeis.ret_closed` (S39, Thm. 5, Cor. 6) |
| `B_r = B_0 + sigma_r D`, `B_0 <= B_r <= B_0 + A`; `C_r < C_{r+1}` | Lean: `InverseTable.B_shift`, `B_range`, `C_lt` |
| "Three cut times fix `q_r`" | Pencil from Theorem 2(3) |
| Example 3 (`c21`: `A = 16`, `B = 37, 45`, `C = 14, 29`; second cycle 53 = 37 + 16) | Lean, kernel evaluation: `OrbitTimes.coeffs`, `OrbitArith.arith21`, `InverseTable.d_witness` |
| Corollary 4 (powers: same cut times; `A -> k^2 A`; `B`, `C` of the power) | Lean: `OrbitTimes.pow_same_times`, `InverseTable.pow_A`, `pow_B`, `pow_C_steps`; instance `table_pow` |
| Corollary 5 (`c21` misses 1 mod 3 and 3 mod 7) | Lean: `OrbitTimes.missed21`; method `quad_mod_periodic`, `steps_mod_periodic`, `steps_misses_sound` (sound only) |
| Corollary 6 (density `A N(X)^2 <= L^2 (4 X + 8 A)`) | Lean: `OrbitTimes.density`, `steps_le_iff`; the square-root form is pencil |
| Corollary 7 (`c29`: `steps n = (n+1)(3n+4)`; `c21`: `steps (2m+1) = (m+1)(8m+29)`) | Lean: `InverseTable.c29_factor`, `c21_odd_factor`; "composite" is pencil |
| Values of `A` on the 44 sample certificates: 4, 5, 6, 8, 9, 10, 12, 14, 16; every sample has `x = 1` | Lean, kernel evaluation: `InverseTable.avals_complete`, `grouped`, `table`; `OrbitTimes.phi_table` |
| Whether some passing certificate has `A` in {1, 2, 3, 7, 11, 13, 15} | Open |
| Anything about certificates outside the table, terms without certificates, or several counters | Not claimed |
| Universality of pure S | Not decided by anything here |
