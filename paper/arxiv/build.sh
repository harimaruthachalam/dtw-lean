#!/bin/sh
# Rebuild the arXiv tarball from paper/main.tex (strips DRAFT markers) and test it in isolation.
# Run from the project root after `source ./env.sh`:  sh paper/arxiv/build.sh
set -e
cd "$(dirname "$0")"
rm -rf src && mkdir src
python3 - <<'PY'
s=open('../main.tex').read()
s=s.replace("% DRAFT -- for Srihari's review and rewrite. Not for submission as is.\n% Compile: tectonic main.tex   (XeLaTeX; Unicode in Lean listings)\n","% Compile with XeLaTeX (Unicode in the Lean listings).\n")
s=s.replace("\\title{A Machine-Checked Theory of Dynamic Time Warping in Lean~4\\\\[0.3em]\n\\large DRAFT --- for author review}","\\title{A Machine-Checked Theory of Dynamic Time Warping in Lean~4}")
assert "DRAFT" not in s, "draft marker left"
open('src/main.tex','w').write(s)
PY
cp ../refs.bib src/
(cd src && tectonic -X compile --keep-intermediates main.tex)
tar -czf dtw-lean-arxiv.tar.gz -C src main.tex main.bbl refs.bib
T=$(mktemp -d); tar -xzf dtw-lean-arxiv.tar.gz -C "$T"; (cd "$T" && tectonic -X compile main.tex); rm -rf "$T"
echo "OK: dtw-lean-arxiv.tar.gz"
