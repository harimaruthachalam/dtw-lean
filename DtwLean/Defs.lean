/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.Basic.Real.Basic

/-!
# Dynamic time warping: definitions

We fix a local cost `c : α → α → ℝ` (no assumptions are needed for the
definitions). A *sequence* of length `m + 1` is a function `x : ℕ → α`, of which
only the values `x 0, …, x m` matter; `m` is the *last index*.

* `DTW.Step p q`: `q` is reached from `p` by one of the three admissible moves
  `(1,0)`, `(0,1)`, `(1,1)`.
* `DTW.IsWarpingPath m n p`: `p : List (ℕ × ℕ)` starts at `(0,0)`, ends at `(m,n)`
  and consecutive cells are related by `Step` (boundary + step condition; the
  monotonicity and continuity conditions of the literature follow, see
  `DTW.IsWarpingPath.monotone_fst` etc. in `DtwLean.Path`).
* `DTW.pathCost c x y p = ∑_{(i,j) ∈ p} c (x i) (y j)`.
* `DTW.dtwTable c x y i j`: the dynamic-programming table, and `DTW.dtw c x y m n`
  its value at `(m,n)`.

The main theorem `DTW.isLeast_dtw` (in `DtwLean.Recurrence`) says that `dtw` is the least
cost of a warping path.
-/

@[expose] public section

namespace DTW

variable {α : Type*}

/-- One admissible step of a warping path: right, up, or diagonal. -/
def Step (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

instance : DecidableRel Step := fun _ _ => by unfold Step; infer_instance

/-- A warping path between a sequence with last index `m` and one with last index `n`:
it starts at `(0,0)`, ends at `(m,n)`, and every move is a `Step`. -/
structure IsWarpingPath (m n : ℕ) (p : List (ℕ × ℕ)) : Prop where
  head : p.head? = some (0, 0)
  last : p.getLast? = some (m, n)
  chain : p.IsChain Step

/-- The cost of a path: the sum of local costs of its cells. -/
def pathCost (c : α → α → ℝ) (x y : ℕ → α) (p : List (ℕ × ℕ)) : ℝ :=
  (p.map fun q => c (x q.1) (y q.2)).sum

/-- The dynamic-programming table of DTW:
`D(i,j) = c(xᵢ,yⱼ) + min(D(i-1,j-1), D(i-1,j), D(i,j-1))`, with the obvious
boundary rows. -/
def dtwTable (c : α → α → ℝ) (x y : ℕ → α) : ℕ → ℕ → ℝ
  | 0, 0 => c (x 0) (y 0)
  | i + 1, 0 => dtwTable c x y i 0 + c (x (i + 1)) (y 0)
  | 0, j + 1 => dtwTable c x y 0 j + c (x 0) (y (j + 1))
  | i + 1, j + 1 =>
      min (dtwTable c x y i j) (min (dtwTable c x y i (j + 1)) (dtwTable c x y (i + 1) j)) +
        c (x (i + 1)) (y (j + 1))

/-- The DTW distance between `x` (last index `m`) and `y` (last index `n`),
computed by dynamic programming. -/
def dtw (c : α → α → ℝ) (x y : ℕ → α) (m n : ℕ) : ℝ :=
  dtwTable c x y m n

end DTW

end
