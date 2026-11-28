# Verified references

Each entry records the URL, the date checked, how it was checked, and the exact claim it supports.
Anything not checked is marked **UNVERIFIED** and must stay out of the paper.

| # | Reference | URL | Checked | How | Claim it supports |
|---|-----------|-----|---------|-----|-------------------|
| R1 | vinary-tree/liblevenshtein-rust, `docs/verification/dtw/theories/Indexing/DtwProperties.v` | https://github.com/vinary-tree/liblevenshtein-rust | 2026-11-28 | `gh api` repo metadata (created 2025-10-26, Apache-2.0, HEAD 89526bc3cb); file downloaded and read (179 lines) | The only prior mechanized DTW-related code. It proves single-cell `dtw_step` and envelope arithmetic lemmas, plus a triangle "counterexample" over hand-entered costs, and has no DTW definition or optimality theorem. |
| R2 | facebookresearch/atlas-lean, `CSLibExt/Algorithms/Lean/DynamicProgramming/` | https://github.com/facebookresearch/atlas-lean | 2026-11-28 | `gh api` tree listing (HEAD ecdc662cab); module docstrings of `SequenceAlignment.lean`, `BandedAlignment.lean` and `BandLemma.lean` read | Lean 4 proofs of Needleman–Wunsch optimality, banded optimum ≤ unrestricted optimum (spec-level, with no banded DP table), and Ukkonen's band lemma. No DTW file exists. |
| R3 | mathlib4 commit 2b95c33, "chore: remove `rw_search` tactic (#29196)" | https://github.com/leanprover-community/mathlib4/commit/2b95c333180a76ec65acc618e20c0de59ff86636 | 2026-11-28 | `gh api` commit message | Mathlib's `levenshtein` (Data/List/EditDistance) was removed by this commit. The file list in the commit diff was not inspected by me; it was read separately. |
| R4 | S. Wimmer, S. Hu, T. Nipkow, "Monadification, Memoization and Dynamic Programming", AFP entry, 2018 | https://www.isa-afp.org/entries/Monad_Memo_DP.html | 2026-11-28 | `curl`; title, authors and date (May 22, 2018) read; page mentions `Min_Ed_Dist` | Verified memoized DP in Isabelle, including minimum edit distance. |
| R5 | S. Wimmer, S. Hu, T. Nipkow, "Verified Memoization and Dynamic Programming", ITP 2018, LNCS | https://doi.org/10.1007/978-3-319-94821-8_34 | 2026-11-28 | doi.org redirect to link.springer.com; Crossref metadata (title, authors, year 2018, container "Interactive Theorem Proving") | Paper accompanying R4. |
| R6 | Isabelle AFP front page | https://www.isa-afp.org/ | 2026-11-28 | `curl`; 989 entry links; no "warp"/"dtw"/"levenshtein"/"needleman" | No AFP entry on DTW. |
| R7 | Lean Reservoir search "warping" | https://reservoir.lean-lang.org/packages?q=warping | 2026-11-28 | `curl`; page says "No results found" | No Lean package on DTW. |

## UNVERIFIED (do not cite yet)
- Sakoe & Chiba 1978 (IEEE Trans. ASSP), the Sakoe–Chiba band. To be checked before the paper.
- Keogh & Ratanamahatana 2005 (KAIS), LB_Keogh. To be checked.
- Kim, Park & Chu 2001 (ICDE), LB_Kim. To be checked.
- Srihari's own EMBC 2019 / Interspeech 2018 papers and arXiv 2009.09116. To be checked before
  self-citation.
