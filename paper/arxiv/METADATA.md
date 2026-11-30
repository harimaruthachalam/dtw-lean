# arXiv submission: metadata to paste (you submit; I do not)

Prepared 2026-11-28; revised 2026-11-30 after an independent review (`review/REVIEW_2026-11-30.md`, local only). Source package: `paper/arxiv/dtw-lean-arxiv.tar.gz` (main.tex, main.bbl,
refs.bib). Test-compiled from the extracted tarball alone in a clean directory (9 pages).

## Processor
**Select `xelatex`** in the submission form (not pdflatex). arXiv has offered xelatex since
November 2025 (https://info.arxiv.org/help/faq/texlive.html). Fonts are loaded by file name
(`DejaVuSansMono` with `Extension=.ttf`), the method that page requires; DejaVu ships with TeX Live.

## Fields
- **Title:** A Machine-Checked Theory of Dynamic Time Warping in Lean 4
- **Authors:** Srihari Maruthachalam
- **Primary category:** cs.LO (Logic in Computer Science)
- **Cross-list:** math.LO (as in the project brief). Moderators may drop a cross-list they consider
  off-topic; cs.LO is the substantive home. Two of the five reviewers thought math.LO a weak fit and
  suggested adding cs.DS (data structures and algorithms); one thought math.LO defensible. Adding
  cs.DS as a second cross-list is optional and your call.
- **License:** CC BY 4.0 (project rule: CC-BY-4.0 for text)
- **Comments:** 9 pages. Lean 4 + mathlib formalization; source code at https://github.com/harimaruthachalam/dtw-lean
- **MSC / ACM class:** optional; left blank (I have not verified specific codes).
- **Abstract** (1330 characters; arXiv limit 1920):

Dynamic time warping (DTW) is a standard dissimilarity measure for time series. In practice, large-scale DTW search depends on two ingredients whose correctness is usually argued on paper: global path constraints such as the Sakoe–Chiba band, and cheap lower bounds such as LB_Kim and LB_Keogh that prune candidates without false dismissals. We present a formalization of DTW in Lean 4 with mathlib, covering: warping paths and DTW as a minimum over them; correctness of the dynamic-programming recurrence; nonnegativity, symmetry and DTW(x,x)=0, with a machine-checked witness of the known failure of the triangle inequality; constrained and Sakoe–Chiba banded DTW; the LB_Kim, LB_KimFL, LB_Yi and LB_Keogh lower bounds, the last restated for an arbitrary global constraint; and an executable row-by-row implementation proved equal to the specification. The recurrence is proved once, for cell costs in an arbitrary linearly ordered additive commutative monoid. Instantiating it at R ∪ {+∞} yields constrained DTW with no separate optimality proof. The development has no sorry, and every main theorem uses only Lean's standard axioms. To our knowledge it is the first formalization of DTW itself in a proof assistant. The mathematics is classical; the contribution is a checked, reusable development and the precision it forces.

## Before you press submit (your checklist)
1. Read every sentence. arXiv holds you fully responsible for the content, however it was generated.
   Reword anything you would not say yourself.
2. ~~Add the repository URL~~ (done 2026-11-30, in the Artifact section and the Comments field).
   The tarball was rebuilt; rebuild again after any edit (`sh paper/arxiv/build.sh`).
3. Keep the "Use of AI tools" paragraph (arXiv policy: significant use of text-to-text generative AI
   must be reported). You may reword it.
4. Check the PDF arXiv shows you during submission (arXiv requires this).
5. This uses 1 of your 2 submissions this month.
