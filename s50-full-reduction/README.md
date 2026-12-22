# S50: Hereditary Invariants for Arbitrary-Order Pure-$S$ Reduction

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. 8 pages.

Obstructions for $S$ that hold under **arbitrary-order** reduction: the contraction may fire at any
subterm position in any order, and the forbidden shape is excluded at every position of every reduct.
The one demonstration is the hereditary invariant of Section 3 (Theorem 4, *one-way taint*), proved in
full; Section 6's invariants are the same method and are stated with a sketch.

## Why arbitrary-order matters here

Every other obstruction in this series is about *head* runs, which carry a side condition: every step is
at the head and every step's source must be $S$-headed. A negative statement about head runs can
therefore be satisfied because the run simply stopped. These results have no such precondition, so that
objection does not arise. Head runs are a special case (Lemma 2), so each result descends to head
reduction.

## Scope

* **$K$ and $I$ are inert atoms.** `FullS` has exactly one rule, the $S$-contraction. $K$ and $I$ carry
  no rules at any position. Designs that use the rule of $K$ or of $I$ are outside the scope of every
  statement in the paper — Section 7(a), stated rather than left to be inferred.
* **$c_n$ is an encoding defined in the paper** (Definition 12): the inert tower $K^n(I)$. It is *not*
  the $\lambda$-calculus numeral, and Theorem 13 is about producing that representation and no other.
  Section 7(f).
* **$K\,K$ is self-application of a marker**, not the combinator $M = S\,I\,I$. Remark 9, Section 7(e).
* **Occurrence, not behaviour.** The theorems forbid a subterm from appearing. Section 7(d).

## Verification

The two modules are the work of this paper's **Google Gemini 4 Neon** author (model identifier
`gemini-4-neon-medium`), written 2026-12-23 in a separate session, on two unmerged branches of lean-ski:
`Ski/TwoStoreObstruction.lean` at `78edbca` (`kiri/co-reduction`) and `Ski/ChurchObstruction.lean` at
`cdbf803` (`kiri/collatz-fractran`).

Checked for this paper: statements read against the source declaration by declaration; `FullS` read to
confirm the single rule; `iterK` read to confirm the indexing of Theorem 13 against the sharpness
witnesses, which agree. Axioms printed directly with `lake env lean` (not from a cached build) — all eighteen names checked,
nine per module, depend on `propext` and nothing else; Section 8 lists them. Supporting lemmas named in
the paper were read but not separately printed.

**Not** checked: neither module was rebuilt here, so the authoring session's job counts are not
reproduced; no adversarial review of this manuscript has been carried out.

The Lean and the manuscript have different authors — the Gemini author wrote the modules, the Claude
Opus author read them, printed the axioms and wrote the paper. Section 8 says so, so that the byline is
not read as joint work on every part.

## Owed before merge

Wizard on statement fidelity, Grammarian on prose, Witchhunter on Sections 7 and 8, and glossary entries
for *one-way taint*, *contamination*, *inert tower*, *arbitrary-order reduction*.
