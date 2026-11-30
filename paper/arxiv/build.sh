#!/bin/sh
# Rebuild the arXiv tarball from paper/main.tex and test it in isolation.
# Run from the project root after `source ./env.sh`:  sh paper/arxiv/build.sh
set -e
cd "$(dirname "$0")"
rm -rf src && mkdir src
cp ../main.tex src/main.tex
grep -q DRAFT src/main.tex && { echo 'draft marker left'; exit 1; }
cp ../refs.bib src/
(cd src && tectonic -X compile --keep-intermediates main.tex)
tar -czf dtw-lean-arxiv.tar.gz -C src main.tex main.bbl refs.bib
T=$(mktemp -d); tar -xzf dtw-lean-arxiv.tar.gz -C "$T"; (cd "$T" && tectonic -X compile main.tex); rm -rf "$T"
echo "OK: dtw-lean-arxiv.tar.gz"
