# Citations to check before submission

Each entry of `refs.bib`, with what was read. "Primary text not accessed" means that only the bibliographic record, an abstract, or another paper's account was available; the sentence in `main.tex` that leans on the entry is named so that it can be checked against the source.

## Primary text not accessed

- `mackie95` (Mackie, The geometry of interaction machine, POPL 1995): record and abstract only. Used in the abstract and the introduction for the attribution of the machine ("after Danos and Regnier and Mackie"). Nothing is stated about its rules or theorems.
- `girard89` (Girard, Geometry of Interaction 1, Logic Colloquium '88): record only. Used in the introduction for the origin of the geometry of interaction.
- `ahs02` (Abramsky, Haghverdi, Scott, MSCS 2002): record only; its content is known through Abramsky 2005 (who calls his theorem "a variation on" theirs) and expositions. Used in Section 7, "Partial involutions", with hedged wording: "the construction builds on that of Abramsky, Haghverdi and Scott"; "In the works we have read, $S$ is a derived element and its involution is not displayed".
- `al05` (Abramsky, Lenisa, APAL 2005): record only. The same authors' report ECS-LFCS-99-414 (1999), which contains the same algebra of partial involutions, was read instead. Used in Section 7 ("use the same algebra for realizability"); the sentence that follows it is limited to "the works we have read". Alternative: cite the 1999 report for this sentence.
- `dots` (Dance of the Starlings): record only in this check. NO LONGER CITED: the caption of Figure 1 now says "drawn as a spiral" with no attribution, because the drawing convention and the page number 73 were copied from an earlier paper of the series and not checked in the source. The entry stays in `refs.bib`, unused. Once p. 73 has been seen, the caption may say "in the style of Dance of the Starlings [p. 73]".

## Read in another version than the one cited

- `abramsky05` (Abramsky, TCS 2005): the revised arXiv version 1111.7154 was read, not the journal text. Used in Section 7 (partial involutions given by rules; "explicit rules for B, C, I, K and for the combinators of the exponential", which are W, D, delta, F; no S).
- `hls25` (Honsell, Lenisa, Scagnetto, MSCS 2025): the arXiv version 2402.07230 was read, not the journal text. The entry has no issue or page numbers. Used in Section 7 as the source of the full proofs (its authors do not include Ciaffaglione; the text names the two author lists separately).
- `chls18` (arXiv:1806.06759): read; it gives the theorem with a sketched proof. Its conference version (LPAR-22, 2018) was not read and is not cited.
- `adv20` (Accattoli, Dal Lago, Vanoni, PPDP 2020): the long arXiv version 2002.05649 was read (the correctness sections in the TeX source). The figure with the transition rules was read through an HTML rendering, twice with the same result, and not in the PDF. Before submission: look at that figure in the PDF and confirm that the four rules at an application are the ones used here (Section 3, "The first, third, fourth and fifth rules are the rules of the lambda-IAM at an application"); then the rules' names in the source can be added. Also confirm against the PDF the three statements that Section 7 ("Precedents") attributes to this paper: soundness as invariance under a step of linear head evaluation; the adequacy results returning, for a term whose head normal form has a free head variable, that variable with its number of arguments, with the pointer "Proposition 10.2 of the long version, stated on linear-head normal forms" (the number is that of the arXiv long version as read; the proposition is stated at sufficient depth; adequacy itself is stated in prose there); the side condition on logged positions never blocking a reachable state. The entry has no page numbers, and the full name of the proceedings is abbreviated to "PPDP 2020".

## Read in full

- `dr99` (Danos, Regnier, TCS 1999): read. Used in the introduction (attribution) and in Section 7 (the remark that a successful run of a net of ground type with constants ends at the constant that is the value).
- `cdhls19` (FSCD 2019): read. Used in Section 7.

## Not part of the literature check

- `lean4`, `leanski`: copied from the bibliography of the series, with the commit of the library changed. The library commit `7b72654` is on branch `pure-s-launch`; it has no tag.

## Claims of absence

The introduction says of the table for S "we have not found it in print", and of a token machine on the terms of a combinator calculus "we have not found one". These rest on a web search and on the sources above; several nearby sources were not read (Regnier's thesis, Mackie's thesis, Lafont's interaction combinators and their token machines). Lafont's combinators are agents of interaction nets, a different object; the paper does not mention them.

## Status

- 2026-12-12: revised after the fidelity review (Wizard) and the prose review (Grammarian). No source was newly read in this revision; every item above that says "not accessed" or "confirm against the PDF" is still open.
