# S47: A Conditional Endless Reload Loop in Pure S

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. The draft has 8 pages.

The one demonstration is a conditional theorem: if a term `D` hands over tags (Definition 5), the store loop of S30, with
the zero program of Section 3, reloads without end (Theorem 7). No pure-`S` term `D` that meets the condition is known, so in
pure `S` the theorem may be vacuous. The condition is sufficient, not claimed necessary, and more than the proof uses (it is
asked at every reader for `D`, including readers no run reaches). Nothing is decided about universality.

## Status of the claims

| Claim | Status |
|---|---|
| Lemma 1 (rules of S30) | Quoted from S30, Table 1 and Lemma 2; in lean-ski as `Launch.L1_launch`, `LoopContract.rd_go`, `EndOfPass.at_base`, `ReusedLoop.again`, `SameCopy.base_rule`, `LoopContract.letter_store`; the 93 steps of (iv) are S30 Table 1, (R1)+(R3)+(L2) = 75+2+16 |
| Lemmas 2–4, 6, Theorem 7, first sentence | Proof in the paper. Lean: `P5t.C_writes`, `P5t.first_call`, `P5c.tg_lit`, `P5c.launchT`, `P5c.pairT`, `P5c.next`, `P5c.endless_of_hands`, `P5c.endless_lit`, in a scratch file (`~/Code/ski/notes/checks/p4/zero/split.lean`) that compiles with `propext` and `Quot.sound` only; not in the library, not in its audit gate. Reviewed 2026-12-22: no false theorem, every load-bearing step traced, the axiom ledger extended to every theorem of the file |
| Theorem 7, second sentence (purity of the start) | Lean: `P5p.pure_start_lit`, on `propext` alone. The files said nothing about purity until the 2026-12-22 review; `Term` has `K` and `I` constructors, so being closed is free and being an `S`-term is not |
| `Z` has 64 leaves | Counted by hand; recounted 2026-12-22 from the definitions of `U`, `T`, `F`, `G`, `kappa` |
| Section 5 (instance with `K`) | Machine trace only (`~/Code/ski/notes/checks/p4/zero/trace/t8.out`), for `m = 0, 1, 2, 3`, four passes each, three reloads complete; not pure `S`, not a theorem |
| 91 and 458 steps from the proof, `m = 0` | Arithmetic by hand, equal to the trace; the 16 step counts of the table agree with `t8.out` |

## Not covered

- Whether any `D` at all, pure or not, satisfies Definition 5: the instance of Section 5 is a trace, not a proof.
- The splitter route of the later log entries is not in this paper.

## TODO

- Availability of the Lean file (Section 6 of the paper).

## Status

- 2026-12-22: corrected, Grammarian-passed and Witchhunter-passed (verdict: revise, four fixes applied); PR open.
- 2026-12-22: audited against UNIV-STEP2-LOG entries 54-60. Corrected: the review status of the Lean file (Section 6);
  the store class of `endless_lit` and the class parameter of `Hands`; the purity hypotheses, now named; the scope of
  the S45 non-existence result (Section 1); the three completed reloads (abstract and Section 5); the clock reading
  of a fixed store (Section 7); and the note that Definition 5 asks more than the proof uses (Limits).
