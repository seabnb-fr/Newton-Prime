.PHONY: quick extended paper benchmark verify-files
quick:
	bash quick.sh
extended:
	bash extended.sh
paper:
	cd paper && for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode main.tex || exit 1; done
benchmark:
	$(MAKE) -C engine bulk.so
	mkdir -p .local
	python3 engine/matched.py > .local/matched.jsonl
verify-files:
	sha256sum -c SHA256SUMS
