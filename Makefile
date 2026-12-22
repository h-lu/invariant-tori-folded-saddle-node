OUT ?= build
PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1797811200
export FORCE_SOURCE_DATE := 1
export PYTHONDONTWRITEBYTECODE := 1
export OPENBLAS_NUM_THREADS := 1
export MPLCONFIGDIR := $(abspath $(OUT))/matplotlib
export TMPDIR := $(abspath $(OUT))/tmp
MAIN := toral-fsn-g3
ART := cycle-fold circle-lift parameter-shift
.PHONY: all prepare pdf check reproduce analytic numerical intervals
all: pdf

prepare:
	@mkdir -p "$(OUT)/figures" "$(OUT)/tmp" "$(OUT)/results" "$(MPLCONFIGDIR)"

pdf: prepare
	@cp paper/*.tex "$(OUT)/"
	@cp paper/figures/*.tex paper/figures/oscillator.pdf "$(OUT)/figures/"
	@set -e; cd "$(OUT)"; for name in $(ART); do \
	  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=figures \
	    -jobname="$$name" figures/diagram.tex > "figures/$$name.stdout" \
	    || { tail -40 "figures/$$name.stdout"; exit 1; }; \
	done; \
	latexmk -pdf -g -interaction=nonstopmode -halt-on-error $(MAIN).tex > main.stdout 2>&1 || { tail -50 main.stdout; exit 1; }; \
	pdftotext -layout $(MAIN).pdf $(MAIN).txt; \
	pdfinfo $(MAIN).pdf | grep '^Pages:'; \
	if grep -En 'Warning:|pdfTeX warning|Overfull|Underfull|Missing character:|^!' *.log figures/*.log; then exit 1; fi
	@echo "$(OUT)/$(MAIN).pdf"

check: pdf
	$(PYTHON) checks/compare_pdf.py $(MAIN).pdf "$(OUT)/$(MAIN).pdf"

analytic: prepare
	$(PYTHON) checks/exact.py > "$(OUT)/results/exact.txt"
	$(PYTHON) checks/feedback.py > "$(OUT)/results/feedback.txt"
	$(PYTHON) checks/shift_symbolic.py > "$(OUT)/results/shift-symbolic.txt"

numerical: prepare
	$(PYTHON) checks/oscillator.py --refine --csv "$(OUT)/results/oscillator.csv" > "$(OUT)/results/oscillator.txt"
	$(PYTHON) checks/plot_oscillator.py "$(OUT)/results/oscillator.csv" "$(OUT)/results/oscillator.pdf"
	cmp paper/figures/oscillator.pdf "$(OUT)/results/oscillator.pdf"

intervals: prepare
	$(PYTHON) checks/ph_verify.py > "$(OUT)/results/ph-interval.txt"
	$(PYTHON) checks/ph_verify.py --refine > "$(OUT)/results/ph-refined.txt"

reproduce: check analytic numerical intervals
	@set -e; for f in records/*; do cmp "$$f" "$(OUT)/results/$$(basename "$$f")"; echo "match $$f"; done
