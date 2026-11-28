# Novelty check: formalizations of dynamic time warping

Checked on 2026-11-28. Every link below was opened, either by me directly or by fetching it through
`gh api` or `curl`. What each one supports is logged in `refs_verified.md`.

## Bottom line

**No proof assistant (Lean, Isabelle/AFP, Coq/Rocq, HOL, Agda, Dafny, Why3, ACL2, PVS) has a
formalization of DTW proper that we could find.** By "DTW proper" we mean: warping paths, DTW defined
as a minimum over them, the DP recurrence proved to compute that minimum, and lower bounds proved
against that definition.

Two pieces of prior work are close enough that the paper must cite them and position against them
honestly:

1. **A small Rocq/Coq + Verus artifact about DTW-adjacent arithmetic**. This is the only prior
   proof-assistant code that mentions DTW.
2. **Lean 4 formalizations of DTW's relatives**: Needleman–Wunsch/Levenshtein optimality and banded
   alignment in Meta's `atlas-lean`. Its *proof pattern* (DP value = optimum over combinatorial
   objects; banded optimum vs. unrestricted optimum) is the same pattern as our M1 and M3.
   **What is new in M1/M3 is the object (DTW), not the technique.** We must say this plainly.

## 1. Prior work that mentions DTW

### liblevenshtein-rust (Rocq/Coq + Verus)
- https://github.com/vinary-tree/liblevenshtein-rust is a Rust library, Apache-2.0, created
  2025-10-26. HEAD was 89526bc3cb at the time checked.
- `docs/verification/dtw/theories/Indexing/DtwProperties.v` has 179 lines and no `Admitted`. I
  downloaded and read it. It defines `dtw_step n w e local := min3 n w e + local`, i.e. **one cell
  update only**. It has no sequence type, no warping path, no DP table and no optimality theorem.
  - Lemmas: nonnegativity/monotonicity of `dtw_step`; an interval (envelope) lower bound on a local
    cost; "a pointwise ≤ list has ≤ sum" (`prefix_keogh_sum_admissible`); and
    `excessive_length_gap_is_unreachable` (if |m−n| > w the end cell is outside the band).
  - `band_one_dtw_triangle_counterexample` compares `sqrt` of **hand-written** costs for the
    sequences `[0]`, `[1]`, `[1;1]`. The three DTW values are typed in, not computed from a DTW
    definition.
- **Positioning:** our M2 counterexample is proved against our actual `dtw` function, and our
  LB_Kim/LB_Keogh results (M4/M5) are proved end to end against the DTW definition. Their file
  verifies the arithmetic ingredients only. We cite it as the only prior mechanized DTW-related
  artifact.

## 2. Closest relatives: verified DP for sequence comparison

### Lean 4: `facebookresearch/atlas-lean` (2026)
- https://github.com/facebookresearch/atlas-lean, created 2026-05-26; HEAD ecdc662cab, 2026-11-28.
  The GitHub license field is `NOASSERTION`.
- `CSLibExt/Algorithms/Lean/DynamicProgramming/` contains `SequenceAlignment.lean`,
  `BandedAlignment.lean`, `BandLemma.lean`, `EditDistance/{Algorithm,Cost,Metric,Script}.lean`,
  `HirschbergAlignment.lean`, `WavefrontAlignment.lean`, LCS, OptimalBST, Knapsack and more.
- From the module docstrings (read 2026-11-28):
  - `SequenceAlignment.lean` proves the Needleman–Wunsch recurrence and its optimality over
    alignments (`alignmentScore_le_nwScore`, `exists_alignmentScore_eq_nwScore`), plus
    Smith–Waterman.
  - `BandedAlignment.lean` proves banded optimum ≤ unrestricted optimum
    (`bandedScore_le_nwScore`) and that there is no banded alignment when the length gap exceeds w.
    It states: "it does not construct a dynamic-programming table … a tabulated banded DP … is
    future work."
  - `BandLemma.lean` proves Ukkonen's band lemma for unit-cost edit distance.
- A search of all 36,317 file paths found none containing `warp` or `TimeWarp`. Paths matching
  `dtw` were false positives such as "Decoupled**Tw**o…".
- **Positioning:** DTW is not an alignment with gaps. A warping path matches every element at least
  once, allows many-to-many matching, and has no gap penalty. The DTW-specific content is:
  - the step relation and the monotonicity/continuity conditions it implies;
  - the failure of the triangle inequality;
  - Sakoe–Chiba band monotonicity in the width;
  - LB_Kim and LB_Keogh.

  The M1/M3 proof *pattern* matches theirs and must be credited.

### Lean (mathlib): `levenshtein`, removed in 2025
- Mathlib once had `Mathlib/Data/List/EditDistance/{Defs,Bounds,Estimator}.lean`, which defined
  `levenshtein` by a suffix recurrence. The files were deleted by
  https://github.com/leanprover-community/mathlib4/commit/2b95c333180a76ec65acc618e20c0de59ff86636
  ("chore: remove `rw_search` tactic (#29196)"). The files are gone from current master, so any
  citation must say "formerly in mathlib".

### Isabelle AFP
- https://www.isa-afp.org/entries/Monad_Memo_DP.html is "Monadification, Memoization and Dynamic
  Programming", by Simon Wimmer, Shuwei Hu and Tobias Nipkow (2018).
  - It covers verified memoized DP, including minimum edit distance (`Min_Ed_Dist`), LCS, CYK,
    Knapsack, Bellman–Ford and OptBST.
  - The accompanying paper is "Verified Memoization and Dynamic Programming", ITP 2018, LNCS,
    https://doi.org/10.1007/978-3-319-94821-8_34. I checked it via Crossref.
- The AFP front page (https://www.isa-afp.org/, 989 entry links when fetched) contains no
  occurrence of "warp", "dtw", "levenshtein" or "needleman".

### Lean package index
- https://reservoir.lean-lang.org/packages?q=warping returned "No results found".

## 3. Searches that found nothing

- GitHub code search for `"time warping"` returned 0 hits in Lean, Agda, Dafny (`.dfy`) and Why3
  (`.mlw`). In Coq the only hit was the liblevenshtein-rust file above.
  - Caveat: GitHub code search only indexes default branches.
- Web searches for DTW combined with "formal verification", "mechanized", "machine-checked", Coq,
  Isabelle, Lean, Why3, Dafny or ACL2 returned only signal-processing papers, where "verification"
  means signature or speaker verification.
- **Gaps** (not searched specifically): the Lean Zulip archive (only via web search), HOL4/HOL Light
  libraries, PVS NASA libraries, and opam packages. These are low-risk but should be stated as
  limits in the paper.

## Consequence for the project

We continue with the planned scope. The claim we can defend is:

> To our knowledge, this is the first proof-assistant formalization of dynamic time warping itself:
> warping paths, optimality of the DP recurrence, the failure of the triangle inequality, Sakoe–Chiba
> band monotonicity, and the LB_Kim/LB_Keogh lower bounds, all proved against one DTW definition.
> Related verified-DP work covers edit distance and sequence alignment [atlas-lean; AFP
> Monad_Memo_DP]. A small Rocq/Verus artifact checks DTW cell-update and envelope arithmetic only
> [liblevenshtein-rust].

We do **not** claim new mathematics. Every DTW theorem here is classical; the contribution is the
machine-checked development.
