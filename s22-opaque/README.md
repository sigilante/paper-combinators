# S22: A Context Sees a Term Without Head Normal Form Through One Bit

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Theorem 4 (Opaque Lemma): Fire_M(C[t]) iff E_C or (H_C and Fire_M(t)), M normal, t without hnf, C with any number of holes | Lean: `Opaque.opaque_lemma`, frame form `Opaque.fire_frame` (lean-ski v1.30.0, forthcoming, `Ski/Opaque.lean`) |
| Remark 5: E_C implies Fire_M(C[t]) for every t | Lean lemmas `Opaque.cstep_fill`, `Opaque.crun_fill` (no hypothesis on t); the sentence itself is pencil |
| Corollary 6(a): context equivalence of Fire_M on hnf-less terms = agreement on Fire_M | Lean: `Opaque.nerode` (multi-hole contexts) |
| Corollary 6(b): at most two classes; exactly two for M = F | Pencil; the pigeonhole step is classical (excluded middle for Fire_M), not mechanized |
| Lemma 8 (one node), Theorem 9 (spine decomposition) | Pencil (induction on (firing step, frame length), lexicographic); computed for all \|t\| <= 11 |
| Lemma 10 (the counter term F S V): (i) no hnf; (ii) M-silent for M not in Sigma; (iii) first stable root at step 9, node LR = V; (iv) V is the subtree at LR | (i), (ii) for M = F and the first nine steps of (iii): Lean (`FireSkip.skip_silent_eternal`, `FireSkip.skip_deposit`, S20). (ii) for M != F rests on the hand seat list of S20 (Lemmas 5, 6, Theorem 7); Lean proves only that no seat is F. (iii) rest and (iv): pencil. (iii) computed for 8 values of V |
| Theorem 11 (Fire_M not closed under head steps, M not in Sigma, witnesses S M h h -> M h (h h), h = F S S) | Pencil, from Theorem 4 and Lemma 10; its hypothesis (the omega-run of M w (w w) never seats M) is a finite check, computed for normal M with \|M\| <= 12 (9340 markers outside Sigma confirmed, 10 unresolved at 10^4 steps; for F, omega reaches the head at step 17) |
| Corollary 13 (no conversion-respecting map reduces R3 = Fire_M to R4' = Occ_P) | Pencil, for the markers of Theorem 11 |
| Theorem 14 (no context reduces R4' = Occ_P to R3 = Fire_M), P != S normal, M not in Sigma | Pencil. Context reductions only; markers outside Sigma only |
| R3 and R4' equivalent under arbitrary computable many-one reductions? | Open |
| Theorem 14 for markers in Sigma; non-congruent maps; firing at some node of t^inf | Open |

Theorem numbers are those of the built PDF (one shared counter; Theorem 1 is the informal statement
in the introduction).

The Lean module is gated in `Ski/Audit.lean` (propext and Quot.sound only, for every declaration of
`Ski/Opaque.lean`), which pins the statements of `opaque_lemma`, `fire_frame`, `nerode`,
`eternal_of_no_hnf` and `fire_F_iff`. Hypotheses as stated in Lean: `Normal M` and `PureS M`
(the library's term type also has K and I), `PureS t`, `¬ HasHnf t`; contexts are `Ctx`, trees of
S leaves and holes. `HC` does not exclude an earlier M-seat.

## check_opaque.py

Plain Python 3, standard library only. The block table of S1 (`HnfS.blockTable`) is transcribed in
the script from the Lean source by a script. Run it from this directory:

    python3 -I check_opaque.py all              # hnf 10, nodes, skip 12 10000, spine 11 4000, opaque 6 3 3000
    python3 -I check_opaque.py hnf NMAX
    python3 -I check_opaque.py nodes
    python3 -I check_opaque.py skip NMAX BUDGET
    python3 -I check_opaque.py spine NMAX BUDGET
    python3 -I check_opaque.py opaque K KF BUDGET

`all` takes 75-90 s and peaks at 43 MB (log: `check_opaque-out.txt`). It exits non-zero on any
mismatch.

What it checks:

1. **hnf.** The block test (block 36 = no hnf) against head runs for every term of size <= 10: 0
   inconsistencies. Terms without hnf by size: 0 up to size 7, then 15, 136, 741 at sizes 8, 9, 10.
2. **nodes.** Lemma 10(iii) for eight V: first stable root at step 9, node L stable at once, node
   LR = V, every normal seat before step 9 in Sigma. The example after Theorem 9: S t0 halts, its node
   R = t0 has n* = 0, its node RL = S F S S fires locally at F.
3. **skip.** The hypothesis of Theorem 11 for every normal M with 2 <= |M| <= 12, budget 10^4. Outside
   Sigma: 9336 W (omega reaches the head), 4 H (halts), 10 U (budget), no F. M = F: W at step 17.
4. **spine.** Theorem 9 for every t with |t| <= 11 and markers S S S, tw3, S (S S S) S and F, budget
   4000: 82,103 agreements, 0 mismatches; 12,753 cells budget-unknown (the direct run did not finish).
5. **opaque.** Theorem 4 for 20 hnf-less t (S F S S S, F S (S S) S, F S S, F S (S S), F S F and the
   15 of size 8), all 3199 contexts of <= 6 leaves over {S, hole} and of <= 3 leaves over {S, F, hole}
   containing F (2828 with two or more holes), the same markers, budget 3000: 136,153 agreements, 0
   mismatches. For M = F the silence of F S V is taken from S20 (Lean), as the direct runs never finish.

**Honest limit.** The decisive case of Theorem 4, H_C true and t silent, has no definitive cell:
there C[t] runs the eternal run of t, so every such cell exceeds the budget and is skipped (counted
as `skip: C[t] budget, H and not Fire(t)`). That case rests on the proof alone. The computation
reproduces the counts of the research notes at |t| <= 10 and 11 for the spine table.
