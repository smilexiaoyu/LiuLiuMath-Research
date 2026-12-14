#!/bin/sh
set -eu
cd "$(dirname "$0")"
name=Periodic-AR-Transcendence-Revised
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error "$name.tex"
bibtex "$name"
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error "$name.tex"
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error "$name.tex"
