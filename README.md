# dtw-lean: a machine-checked theory of dynamic time warping in Lean 4

This is a Lean 4 + mathlib formalization of **dynamic time warping (DTW)**:

- warping paths, and DTW as the least-cost warping path;
- correctness of the dynamic-programming recurrence;
- basic properties, including a machine-checked counterexample to the triangle inequality;
- the Sakoe–Chiba band;
- the LB_Kim and LB_Keogh lower bounds.

There is no `sorry`, and every listed theorem depends only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). CI checks the axioms via `scripts/Axioms.lean`.

For the novelty check and related work, see [NOVELTY.md](NOVELTY.md).

## Setup

Toolchain `leanprover/lean4:v4.36.0`, mathlib `v4.36.0`.

```sh
source ./env.sh            # project-local elan + thread caps (see STATUS.md)
lake exe cache get
lake build
lake env lean scripts/Axioms.lean   # prints the axioms of every main theorem
```

## Conventions

- A *sequence* with last index `m` (length `m+1`) is `x : ℕ → α`. Only `x 0, …, x m` matter;
  `IsWarpingPath.bounds` proves that path cells stay in `[0,m] × [0,n]`.
- A *warping path* is a list of cells `(i, j)`. It starts at `(0,0)`, ends at `(m,n)`, and each move is
  `(1,0)`, `(0,1)` or `(1,1)`. `step_iff` relates this to the textbook continuity and
  monotonicity conditions.
- The DP core `table C` works for any cell cost `C : ℕ → ℕ → β` into a linearly ordered additive
  monoid. DTW is the instance `C i j = c (x i) (y j)` with a real local cost `c`. Constrained DTW
  uses `β = WithTop ℝ`, with `⊤` outside the admissible region.
- DTW here is the sum of local costs. Some papers put a `√` around it, e.g. Keogh & Ratanamahatana
  2005, Eq. (4). `√` is monotone, so all inequalities transfer.

## Theorem table

| # | Statement (informal) | Lean name | File |
|---|----------------------|-----------|------|
| M1 | The DP table value is the least cost of a warping path (any cell cost, any linearly ordered monoid) | `DTW.isLeast_table` | `DtwLean/Recurrence.lean` |
| M1 | Every warping path to `(i,j)` costs at least `table C i j` | `DTW.table_le_pathCost` | `DtwLean/Recurrence.lean` |
| M1 | Some warping path attains `table C i j` | `DTW.exists_pathCost_eq_table` | `DtwLean/Recurrence.lean` |
| M1 | `dtw c x y m n` is the least warping-path cost | `DTW.isLeast_dtw` | `DtwLean/Recurrence.lean` |
| M1 | `dtw = dtwSpec := sInf {pathCost p ∣ p warping path}` | `DTW.dtw_eq_dtwSpec` | `DtwLean/Recurrence.lean` |
| M1 | The recurrence holds for `dtwSpec` | `DTW.dtwSpec_succ_succ` (+ boundary cases) | `DtwLean/Recurrence.lean` |
| M2 | `0 ≤ c` ⇒ `0 ≤ dtw` | `DTW.dtw_nonneg` | `DtwLean/Properties.lean` |
| M2 | `c` symmetric ⇒ `dtw c x y m n = dtw c y x n m` | `DTW.dtw_comm` | `DtwLean/Properties.lean` |
| M2 | Swapping the sequences = flipping the cost (no assumptions) | `DTW.dtw_flip` | `DtwLean/Properties.lean` |
| M2 | `0 ≤ c`, `c a a = 0` ⇒ `dtw c x x m m = 0` | `DTW.dtw_self` | `DtwLean/Properties.lean` |
| M2 | The triangle inequality fails for `|a-b|`, even for equal lengths: x=(0,0,0), y=(0,0,1), z=(0,1,1) give 2 > 1 + 0 | `DTW.not_triangle_abs` | `DtwLean/Properties.lean` |
| M2 | The same counterexample works for `(a-b)²` | `DTW.not_triangle_sq` | `DtwLean/Properties.lean` |
| M3 | Constrained DTW ≤ the cost of any warping path inside the region | `DTW.dtwRegion_le_of_path` | `DtwLean/Band.lean` |
| M3 | Finite constrained DTW is attained by a path inside the region | `DTW.exists_path_of_dtwRegion_ne_top` | `DtwLean/Band.lean` |
| M3 | Unconstrained DTW ≤ banded DTW | `DTW.dtw_le_dtwBand` | `DtwLean/Band.lean` |
| M3 | Banded DTW is antitone in the band width | `DTW.dtwBand_antitone` | `DtwLean/Band.lean` |
| M3 | A larger admissible region gives smaller DTW | `DTW.dtwRegion_anti` | `DtwLean/Band.lean` |
| M3 | Band width ≥ `max m n` ⇒ banded DTW = DTW | `DTW.dtwBand_eq_dtw` | `DtwLean/Band.lean` |
| M3 | Banded DTW is finite ⇔ `|m - n| ≤ w` | `DTW.dtwBand_ne_top_iff` | `DtwLean/Band.lean` |
| M4 | LB_KimFL: `c(x₀,y₀) + c(xₘ,yₙ) ≤ dtw` for `0 ≤ c`, `(m,n) ≠ (0,0)` | `DTW.lbKimFL_le_dtw` | `DtwLean/LBKim.lean` |
| M4 | LB_Kim (first/last/max/min features) ≤ dtw for cost `f |a-b|`, `f` monotone ≥ 0 | `DTW.lbKim_le_dtw` | `DtwLean/LBKim.lean` |
| M4 | LB_Kim, squared cost | `DTW.lbKim_le_dtw_sq` | `DtwLean/LBKim.lean` |
| M5 | LB_Keogh ≤ R-constrained DTW for **any** global constraint R and unequal lengths (envelope over the rows R admits), cost `f |a-b|`, `f` monotone ≥ 0 | `DTW.lbKeoghRegion_le_dtwRegion` | `DtwLean/LBKeogh.lean` |
| M5 | Sakoe–Chiba instance (KAIS 2005, Prop. 1) | `DTW.lbKeogh_le_dtwBand` | `DtwLean/LBKeogh.lean` |
| Ext | LB_Yi ≤ DTW (the unconstrained instance R = ⊤) | `DTW.lbYi_le_dtw` | `DtwLean/LBKeogh.lean` |
| M5 | LB_Keogh, squared cost (KAIS 2005, Prop. 1, without `√`) | `DTW.lbKeogh_le_dtwBand_sq` | `DtwLean/LBKeogh.lean` |
| Ext | Executable row-by-row DP (one row kept, O(1) work per cell) equals the specification, for any cost type | `DTW.dtwFast_eq_table` | `DtwLean/Fast.lean` |
| — | Every row and column is visited by a warping path | `DTW.IsWarpingPath.exists_mem_row` / `exists_mem_col` | `DtwLean/Path.lean` |
| — | A warping path visits no cell twice | `DTW.IsWarpingPath.nodup` | `DtwLean/LBKeogh.lean` |
| — | `Step` = continuity ∧ monotonicity ∧ no repeated cell | `DTW.step_iff` | `DtwLean/PathLength.lean` |
| — | `max m n + 1 ≤ length ≤ m + n + 1`, with both bounds attained | `DTW.IsWarpingPath.le_length`, `length_le`, `exists_isWarpingPath_length_eq(_max)` | `DtwLean/PathLength.lean` |

## Layout

```
DtwLean/Defs.lean        Step, IsWarpingPath, pathCost, table, localCost, dtw
DtwLean/Path.lean        bounds, row/column coverage, transpose of paths
DtwLean/PathLength.lean  textbook conditions, length bounds
DtwLean/Recurrence.lean  M1
DtwLean/Properties.lean  M2
DtwLean/Band.lean        M3 (global constraints, Sakoe–Chiba band)
DtwLean/LBKim.lean       M4
DtwLean/LBKeogh.lean     M5
DtwLean/Fast.lean        executable O(mn) DTW, proved equal to the specification
scripts/Axioms.lean      axiom audit (run in CI)
scripts/find_triangle_counterexample.py   brute-force search that found the M2 witness
scripts/CrossCheck.lean, scripts/crosscheck.py   executable Lean DTW vs. independent Python DP
upstream/                prepared mathlib contributions (not opened)
```

## References

See `refs_verified.md`. Every reference there was checked on 2026-11-28.

## License

Code: MIT (see `LICENSE`). Documentation: CC-BY-4.0.
