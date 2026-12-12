# Citations to check before submission

Each entry of `refs.bib`, with what was read. "Primary text not accessed" means that only the bibliographic record, an abstract, or another paper's account was available; the sentence in `main.tex` that leans on the entry is named so that it can be checked against the source.

## Primary text not accessed

- `mackie95` (Mackie, The geometry of interaction machine, POPL 1995): record and abstract only. Used in the abstract and the introduction for the attribution of the machine ("after Danos and Regnier and Mackie"). Nothing is stated about its rules or theorems.
- `girard89` (Girard, Geometry of Interaction 1, Logic Colloquium '88): record only. Used in the introduction for the origin of the geometry of interaction.
- `ahs02` (Abramsky, Haghverdi, Scott, MSCS 2002): record only; its content is known through Abramsky 2005 and expositions. Used in Remark 5 ("the construction is that of Abramsky, Haghverdi and Scott"; "$S$ is a derived element and its involution is not displayed").
- `al05` (Abramsky, Lenisa, APAL 2005): record only. The same authors' report ECS-LFCS-99-414 (1999), which contains the same algebra of partial involutions, was read instead. Used in Remark 5 ("use the same algebra for realizability").
- `dots` (Dance of the Starlings): record only in this check. The drawing convention and the page number 73 in the caption of Figure 1 are copied from an earlier paper of this repository (`s17-deep-separation`).

## Read in another version than the one cited

- `abramsky05` (Abramsky, TCS 2005): the revised arXiv version 1111.7154 was read, not the journal text. Used in Remark 5 (partial involutions given by rules; explicit rules for B, C, I, K and for W, D, delta, F; no S).
- `hls25` (Honsell, Lenisa, Scagnetto, MSCS 2025): the arXiv version 2402.07230 was read, not the journal text. The entry has no issue or page numbers. Used in Remark 5.
- `chls18` (arXiv:1806.06759): read. Its conference version (LPAR-22, 2018) was not read and is not cited.
- `adv20` (Accattoli, Dal Lago, Vanoni, PPDP 2020): the long arXiv version 2002.05649 was read (the correctness sections in the TeX source). The figure with the transition rules was read through an HTML rendering, twice with the same result, and not in the PDF. Before submission: look at that figure in the PDF and confirm that the four rules at an application are the ones used here (Section 3, "The first, third, fourth and fifth rules are the rules of the lambda-IAM at an application"); then the rules' names in the source can be added. Also confirm against the PDF the three statements that the introduction and Section 7 attribute to this paper: soundness as invariance under a step of linear head evaluation; adequacy returning a free head variable with its number of arguments; the side condition on logged positions never blocking a reachable state. The entry has no page numbers, and the full name of the proceedings is abbreviated to "PPDP 2020".

## Read in full

- `dr99` (Danos, Regnier, TCS 1999): read. Used in the introduction (attribution; the remark that a successful run of a net of ground type with constants ends at the constant that is the value).
- `cdhls19` (FSCD 2019): read. Used in Remark 5.

## Not part of the literature check

- `lean4`, `leanski`: copied from the bibliography of the series (`s37-backward-chain/refs.bib`), with the commit of the library changed. The library commit `7b72654` is on branch `pure-s-launch`; it has no tag.

## Claims of absence

The introduction says of the table for S "we have not found it in print", and of a token machine on the terms of a combinator calculus "we have not found one". These rest on a web search and on the sources above; several nearby sources were not read (Regnier's thesis, Mackie's thesis, Lafont's interaction combinators and their token machines). Lafont's combinators are agents of interaction nets, a different object; the paper does not mention them.
