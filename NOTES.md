# NOTES: interview prep for dtw-lean

These are informal proofs, written so each one can be reproduced on a whiteboard. Lean names
are given in `code`.

## 0. Set-up (say this first)

- Sequences have last indices `m` and `n` (0-indexed). A **cell** is a pair `(i,j)`.
- A **warping path** is a list of cells. It starts at `(0,0)`, ends at `(m,n)`, and each move
  is `→ (1,0)`, `↑ (0,1)` or `↗ (1,1)`. That is the whole definition (`IsWarpingPath`).
  - The textbook conditions (KAIS 2005 p.5) are continuity (`Δ ≤ 1`) and monotonicity (`Δ ≥ 0`).
    `step_iff` shows our move set is exactly those two conditions plus "not the same cell".
- **Cost of a path**: `Σ C(i,j)` over its cells. For sequences, `C(i,j) = c(xᵢ, yⱼ)`.
- **DP table**:
  - `D(0,0) = C(0,0)`;
  - `D(i+1,0) = D(i,0) + C(i+1,0)`;
  - `D(0,j+1) = D(0,j) + C(0,j+1)`;
  - `D(i+1,j+1) = min(D(i,j), D(i,j+1), D(i+1,j)) + C(i+1,j+1)`.
- **Key design choice**: everything is stated for a cell cost `C : ℕ → ℕ → β`, where `β` is any
  linearly ordered additive commutative monoid. `ℝ` gives ordinary DTW. `WithTop ℝ` gives
  constrained DTW: set `C = ⊤` outside the allowed region. So M1 is proved once and M3 reuses it.

## M1. The DP computes the minimum (`isLeast_table`)

**Claim.** `D(m,n) = min { cost(p) : p a warping path to (m,n) }`, and the minimum is attained.

**(≥) Every path costs at least D.** By induction on the path, peeling off its last cell.
- Single-cell path: it must be `[(0,0)]`, with cost `C(0,0) = D(0,0)`.
- Path `p ++ [q]`, where `p` ends at `r` and `r → q` is one move: by induction `D(r) ≤ cost(p)`.
  The **one-step lemma** (`table_le_of_step`) says `D(q) ≤ D(r) + C(q)` whenever `r → q`, because
  `D(r)` is one of the terms in the `min` defining `D(q)`. The boundary row and column need a
  small case split. So `D(q) ≤ D(r) + C(q) ≤ cost(p) + C(q) = cost(p ++ [q])`.

**(≤) Some path attains D.** By induction following the recursion of `D` (functional induction,
`fun_induction`). At `(i+1,j+1)`, the `min` is attained by one of the three predecessors. Take
the optimal path to that predecessor (induction hypothesis) and append `(i+1,j+1)`. The
boundary cases have only one predecessor.

**No assumptions on C**: no nonnegativity is needed. The set of paths is finite, so a minimum
exists for any costs. Our proof never uses finiteness; it constructs the minimizer.

**`dtwSpec`**: the textbook definition `sInf {costs}`. Since an `IsLeast` element is the `sInf`,
`dtw = dtwSpec`, and the recurrence transfers to `dtwSpec` (`dtwSpec_succ_succ`).

## M2. Basic properties

- **Nonnegativity** (`dtw_nonneg`): induction on the table. Sums and mins of nonnegatives are
  nonnegative.
- **Symmetry** (`dtw_comm`): `table C i j = table Cᵀ j i`, where `Cᵀ(a,b) = C(b,a)`. Induct on the
  table; the recurrence is symmetric except that the two "straight" predecessors swap roles, which
  `min_comm` fixes. For a symmetric local cost `c`, `Cᵀ` for `(x,y)` is `C` for `(y,x)`. Without
  symmetry you still get `dtw c x y = dtw (flip c) y x` (`dtw_flip`).
- **Identity** (`dtw_self`): along the diagonal, `D(i+1,i+1) ≤ D(i,i) + c(xᵢ₊₁,xᵢ₊₁) = D(i,i)`, so
  `D(m,m) ≤ D(0,0) = 0`. Nonnegativity gives `≥ 0`.
- **Triangle inequality fails** (`not_triangle_abs`, `not_triangle_sq`):
  - Take `x = (0,0,0)`, `y = (0,0,1)`, `z = (0,1,1)`.
  - `DTW(x,y) = 1`: the last `1` of `y` must be matched to some `0` of `x`.
  - `DTW(y,z) = 0`: warp `y`'s `0,0` onto `z`'s first `0`, and `y`'s `1` onto both `1`s of `z`.
  - `DTW(x,z) = 2`: each `1` of `z` must be matched to a `0` of `x`.
  - So `2 > 1 + 0`. Values are 0/1, so `|·|` and `(·)²` give the same numbers.
  - **Why it fails, intuitively:** `y` can "stretch" to fit `z` for free, but `x` cannot. Warping
    is not transitive in cost.
  - All three values are *computed in Lean from the definition*, not typed in. The witness was found
    by `scripts/find_triangle_counterexample.py`. No equal-length witness exists at length ≤ 2 over
    values {0,1,2} for `|·|`, according to the script.

## M3. Constraints and the Sakoe–Chiba band

- **Constrained DTW**: cost `↑c(xᵢ,yⱼ)` inside region `R`, `⊤` outside, computed in `WithTop ℝ`.
  - `pathCost_restrict`: a path's restricted cost is its real cost if it stays in `R`, else `⊤`.
  - Hence M1 gives: constrained DTW = min over paths inside `R` (`dtwRegion_le_of_path`,
    `exists_path_of_dtwRegion_ne_top`).
- **Monotonicity in the cost** (`table_mono`): `C ≤ C'` pointwise ⇒ `table C ≤ table C'`, by
  induction (`+` and `min` are monotone). Everything else follows:
  - `R ⊆ R'` ⇒ `restrict R' C ≤ restrict R C` ⇒ `DTW_R' ≤ DTW_R` (`dtwRegion_anti`);
  - Sakoe–Chiba band `|i-j| ≤ w`: `w ≤ w'` ⇒ band w ⊆ band w' ⇒ `dtwBand` antitone in `w`;
  - `↑C ≤ restrict R C` and the table commutes with `↑` (`table_coe`) ⇒ `DTW ≤ DTW_R`.
- **Wide band changes nothing** (`dtwBand_eq_dtw`): `D(m,n)` only reads cells in `[0,m]×[0,n]`
  (`table_congr`), and if `w ≥ max(m,n)` all of them are in the band.
- **Feasibility** (`dtwBand_ne_top_iff`): banded DTW is finite iff `|m-n| ≤ w`.
  - (⇒) If `(m,n)` is outside the band, the last term `C(m,n)` is `⊤`.
  - (⇐) Induct on the table: if `(i,j)` is in the band, the diagonal predecessor (or, on the
    boundary, the only predecessor) is too.

## M4. LB_Kim

KAIS 2005 p.8: "features are the first and last elements …, together with the maximum and minimum
values. The maximum squared differences … reported as the lower bound."

- **Principle** (`le_dtw_of_forall_path`): DTW is attained by a path, so a bound valid for
  every path is a bound on DTW.
- **First/last**: cells `(0,0)` and `(m,n)` are on every path.
- **Max feature**: say `max x ≥ max y`. Let `xᵢ* = max x`.
  - Every row is visited (`exists_mem_row`), so some cell `(i*, j)` is on the path.
  - `yⱼ ≤ max y`, so `|max x − max y| = max x − max y ≤ xᵢ* − yⱼ ≤ |xᵢ* − yⱼ|`.
  - If `max y > max x`, use column coverage (`exists_mem_col`) instead.
  - The min feature is the same argument.
- **Each feature ≤ one cell's cost ≤ the whole path's cost** (costs ≥ 0), so the max of the four
  is ≤ DTW.
- **Generality**: the cost is `f(|a−b|)` with `f` monotone and nonnegative on `[0,∞)`. Then
  `f = id` gives `|a−b|` and `f = (·)²` gives the paper's squared cost.
- **LB_KimFL** (KDD 2012): `c(x₀,y₀) + c(xₘ,yₙ)`, a *sum* of the two (not a max), valid for any
  `c ≥ 0` once `(m,n) ≠ (0,0)`, because the two cells are distinct cells of every path
  (`eq_cons`).

## M5. LB_Keogh

KAIS 2005 §3.3.3:
- envelope `U_j = max{x_k : |k−j| ≤ w}`, `L_j = min{…}`;
- `LB_Keogh = Σ_j dist(y_j, [L_j,U_j])²`;
- Proposition 1: for the same length and band `w`, `LB_Keogh ≤ DTW_w`.

Proof (`lbKeogh_le_dtwBand`):
1. If banded DTW is `⊤`, there is nothing to prove. Otherwise take an optimal path `p` inside the
   band.
2. For each column `j`, choose a row `g(j)` with `(g(j), j) ∈ p` (column coverage).
3. The band gives `|g(j) − j| ≤ w`, so `x_{g(j)} ∈ [L_j, U_j]`. Then
   `dist(y_j,[L_j,U_j]) ≤ |x_{g(j)} − y_j|`, and `f` is monotone.
4. The cells `(g(j), j)` are distinct (their second coordinates differ). A warping path has no
   repeated cell (`nodup`: `i+j` strictly increases). So
   `Σ_j C(g(j), j) ≤ Σ_{cells of p} C = cost(p)`.

Generalization (`lbKeoghRegion_le_dtwRegion`): step 3 only uses `(g(j), j) ∈ R`. So the theorem
holds for **any** admissible region R, with envelope `U_j = max{x_k : k ≤ m, R k j}`, and for
**unequal lengths**. Sakoe–Chiba (KAIS Prop. 1) is the corollary `lbKeogh_le_dtwBand`.
- Itakura is covered as an instance of R, but we never define the Itakura parallelogram in Lean.
  Say "covers Itakura-shaped constraints", not "we formalized Itakura".
- Don't claim the generalization is new. It's an easy observation once the proof is written
  formally, and it may well be folklore. I have not searched for it.

## LB_Yi (`lbYi_le_dtw`)

KAIS p.8: points of one sequence above the other's max (or below its min) contribute at least
the distance to it. That is LB_Keogh with R = the whole grid. Every row is admissible, so the
envelope is the constant `[min x, max x]`, and constrained DTW with R = ⊤ is plain DTW
(`dtwRegion_top`). It's a one-line corollary. A good interview point: "one general theorem, three
named bounds (LB_Keogh, its banded version, LB_Yi)".

## Executable DP (`dtwFast_eq_table`)

`rows C n i` computes row `i` as a list.
- Row 0 accumulates along the boundary.
- Row `i+1` walks left to right, carrying the value just computed (`left`) and reading the previous
  row's `d` (diagonal) and `u` (up): `v = min d (min u left) + C(i+1, j)`.

Proof: by induction on `i`, `rows C n i = [D(i,0), …, D(i,n)]`. The inner loop has its own induction
on the remaining length. Each step is literally the `table` equation for `(i+1, j+1)`, and the
arguments to `min` are in the same order, so no commutativity is needed. Interview point: this is the
"specification vs. implementation" split. `table` is the clear but exponential spec; `dtwFast` is the
efficient code; the theorem connects them. The O(mn) operation count is *not* proved.

## How the results generalize (brief requires this)

- M1 holds for **any** cell cost in **any** linearly ordered additive commutative monoid: negative
  costs, `WithTop ℝ`, `ℕ`, and so on. Only `+`, `min`, and monotonicity of `+` are used.
- M2 needs: `c ≥ 0` (nonnegativity), `c` symmetric (symmetry), `c a a = 0` (identity). These are
  separate hypotheses, each used only where needed.
- M3 holds for any decidable admissible region `R`, not just the band.
- M4/M5 hold for any cost `f(|a−b|)` with `f` monotone, `f ≥ 0` on `[0,∞)`. This includes all
  `|a−b|^p`, `p > 0`.
  - The scalar structure of ℝ is used only to compare `|·|` values. Multivariate costs (vectors, as
    in EEG) would need a different envelope (per-channel, or a box), so M5 does **not** directly cover
    them.
- What changes with a `√` outside (KAIS Eq. 4): nothing for inequalities, since `√` is monotone.

## Two things the formalization made precise

1. **Repeated cells.** The textbook continuity + monotonicity conditions allow a step `(0,0)`, so a
   cell can be repeated. Our `Step` forbids it (`step_iff`). With `c ≥ 0`, repeating a cell never
   helps, so the minima agree. With negative costs, repeated cells *would* change the minimum.
   KAIS's own length bound `K ≤ m+n−1` implicitly rules repeats out, which is consistent with our
   reading that the intended move set excludes `(0,0)`.
2. **Path length.** KAIS 2005 (p.5, Eq. 3) states `max(m, n) ≤ K < m + n − 1` for lengths `m, n`.
   - We prove `max m n + 1 ≤ K ≤ m + n + 1` in 0-indexed last indices, i.e. `max ≤ K ≤ m + n − 1`
     in their notation, with **both bounds attained** (`exists_isWarpingPath_length_eq`). So the
     strict `<` is an off-by-one slip: for lengths 1 and 1 it would say `1 < 1`.
   - This is minor, and **I haven't checked whether others have noted it**. Present it as "the
     formalization flagged an off-by-one in a commonly quoted bound", not as a discovery.

## The 5 hardest reviewer questions (with short answers)

1. **"This is textbook material. What is new?"**
   No new mathematics. The contribution is a machine-checked, reusable development:
   - the first proof-assistant formalization of DTW proper (NOVELTY.md);
   - one generic DP-optimality theorem that covers unconstrained, constrained and banded DTW;
   - both classic lower bounds proved against the same definition.

   Closest prior work: atlas-lean (Needleman–Wunsch/banded alignment in Lean, with the same proof
   *pattern*) and a Rocq/Verus file with DTW cell arithmetic. Both are cited.
2. **"Your sequences are `ℕ → α` with a separate length. Isn't that sloppy?"**
   Values beyond the last index never matter: `IsWarpingPath.bounds` shows paths stay in the
   rectangle, and `table_congr` shows the table only reads it. This avoids `Fin` arithmetic. A
   `Fin (m+1) → α` wrapper is a thin layer on top if wanted.
3. **"Is `dtw` really the textbook DTW?"**
   Yes, in two senses.
   - Definitionally it *is* the DP recurrence (KAIS Eq. 5).
   - `dtw_eq_dtwSpec` proves it equals the `inf` over warping paths (KAIS Eq. 4 without `√`), and
     `step_iff` relates our path conditions to the textbook ones. The only difference is repeated
     cells; see "Two things" above.
4. **"Why `WithTop ℝ`? Doesn't `⊤` make things awkward?"**
   It makes "no admissible path" a value instead of a side condition. The alternative, `sInf ∅ = 0`
   in ℝ, would make banded DTW silently 0 when `|m−n| > w`, which is wrong. `dtwBand_ne_top_iff`
   characterizes exactly when the value is finite.
5. **"Does LB_Keogh need equal lengths? And what about Itakura?"**
   - Our statement is for equal lengths (`n` and `n`), as in KAIS Proposition 1. With unequal
     lengths the envelope window can be empty near the end.
   - The general theorem handles any region R and unequal lengths (the envelope is over the rows R
     admits). If a column has no admissible row, DTW_R = ⊤ and the bound is trivial. Itakura is an
     instance of R, but it isn't defined in the library.

## Lean-specific talking points

- `fun_induction` (functional induction) gives one case per equation of `table`, with the right
  induction hypotheses. It's the cleanest way to prove facts about a well-founded recursive
  function.
- `table` is defined by well-founded (lexicographic) recursion, so its equations hold by `simp`,
  not `rfl`. This explains why `dtw` needs `noncomputable` on ℝ: `min` on ℝ is noncomputable.
- We use the Lean module system (`module`, `public import`, `@[expose]`), which current mathlib
  requires of its own files.
