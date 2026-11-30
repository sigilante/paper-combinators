# S18: build with latexmk.  `make` builds main.pdf; `make watch` rebuilds on save;
# `make clean` removes auxiliaries; `make distclean` also removes the PDF.
MAIN := main
SRC  := $(MAIN).tex refs.bib fig_spiral.tex

.PHONY: all watch clean distclean
all: $(MAIN).pdf anc/reachability.pdf

anc/reachability.pdf: anc/reachability.tex
	cd anc && latexmk -pdf -interaction=nonstopmode -halt-on-error reachability.tex

$(MAIN).pdf: $(SRC)
	latexmk -pdf -interaction=nonstopmode -halt-on-error $(MAIN).tex

watch:
	latexmk -pdf -pvc -interaction=nonstopmode $(MAIN).tex

clean:
	latexmk -c $(MAIN).tex
	cd anc && latexmk -c reachability.tex
	command rm -f $(MAIN).bbl $(MAIN).run.xml

distclean: clean
	command rm -f $(MAIN).pdf anc/reachability.pdf
