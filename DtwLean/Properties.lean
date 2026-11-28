/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DtwLean.Recurrence
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Tactic.NormNum

/-!
# M2: basic properties of DTW

Assumptions are stated per theorem, and each theorem uses only what it needs:

* `DTW.dtw_nonneg`: `0 ≤ dtw` if `0 ≤ c`;
* `DTW.dtw_comm`: `dtw c x y m n = dtw c y x n m` if `c` is symmetric. Without symmetry,
  `DTW.dtw_flip` relates `dtw c x y m n` to `dtw (flip c) y x n m`;
* `DTW.dtw_self`: `dtw c x x m m = 0` if `0 ≤ c` and `c a a = 0`;
* `DTW.not_triangle_abs`: the triangle inequality fails for `c a b = |a - b|` on `ℝ`, even for
  sequences of equal length (three sequences of length 3). `DTW.not_triangle_sq` shows the
  same for `(a - b)²`.
-/

@[expose] public section

namespace DTW

variable {α : Type*} (c : α → α → ℝ) (x y : ℕ → α)

/-! ### Nonnegativity -/

theorem dtwTable_nonneg (hc : ∀ a b, 0 ≤ c a b) (i j : ℕ) : 0 ≤ dtwTable c x y i j := by
  fun_induction dtwTable c x y i j with
  | case1 => exact hc _ _
  | case2 i ih => exact add_nonneg ih (hc _ _)
  | case3 j ih => exact add_nonneg ih (hc _ _)
  | case4 i j ih₁ ih₂ ih₃ => exact add_nonneg (le_min ih₁ (le_min ih₂ ih₃)) (hc _ _)

/-- **M2.** DTW is nonnegative when the local cost is. -/
theorem dtw_nonneg (hc : ∀ a b, 0 ≤ c a b) (m n : ℕ) : 0 ≤ dtw c x y m n :=
  dtwTable_nonneg c x y hc m n

/-! ### Symmetry -/

theorem dtwTable_flip (i j : ℕ) : dtwTable c x y i j = dtwTable (flip c) y x j i := by
  fun_induction dtwTable c x y i j with
  | case1 => simp [dtwTable, flip]
  | case2 i ih => simp [dtwTable, ih, flip]
  | case3 j ih => simp [dtwTable, ih, flip]
  | case4 i j ih₁ ih₂ ih₃ =>
    simp only [dtwTable, ih₁, ih₂, ih₃, flip]
    rw [min_comm (dtwTable (flip c) y x (j + 1) i)]

/-- Swapping the two sequences corresponds to flipping the cost. -/
theorem dtw_flip (m n : ℕ) : dtw c x y m n = dtw (flip c) y x n m :=
  dtwTable_flip c x y m n

/-- **M2.** DTW is symmetric when the local cost is. -/
theorem dtw_comm (hc : ∀ a b, c a b = c b a) (m n : ℕ) : dtw c x y m n = dtw c y x n m := by
  have : flip c = c := funext₂ fun a b => hc b a
  rw [dtw_flip, this]

/-! ### Identity -/

theorem dtwTable_diag_le (h0 : ∀ a, c a a = 0) (i : ℕ) : dtwTable c x x i i ≤ 0 := by
  induction i with
  | zero => simp [dtwTable, h0]
  | succ i ih =>
    calc dtwTable c x x (i + 1) (i + 1)
        ≤ dtwTable c x x i i + c (x (i + 1)) (x (i + 1)) := dtwTable_succ_succ_le c x x i i
      _ ≤ 0 := by rw [h0, add_zero]; exact ih

/-- **M2.** `DTW(x, x) = 0` for a nonnegative cost vanishing on the diagonal. -/
theorem dtw_self (hc : ∀ a b, 0 ≤ c a b) (h0 : ∀ a, c a a = 0) (m : ℕ) : dtw c x x m m = 0 :=
  le_antisymm (dtwTable_diag_le c x h0 m) (dtw_nonneg c x x hc m m)

/-! ### Failure of the triangle inequality -/

section Counterexample

/-- `x = (0, 0, 0)`. -/
def cexX : ℕ → ℝ := fun _ => 0

/-- `y = (0, 0, 1)`. -/
def cexY : ℕ → ℝ := fun i => if i = 2 then 1 else 0

/-- `z = (0, 1, 1)`. -/
def cexZ : ℕ → ℝ := fun i => if i = 0 then 0 else 1

/-- The absolute-difference cost on `ℝ`. -/
def absCost (a b : ℝ) : ℝ := |a - b|

/-- The squared-difference cost on `ℝ`. -/
def sqCost (a b : ℝ) : ℝ := (a - b) ^ 2

theorem dtw_abs_cexX_cexZ : dtw absCost cexX cexZ 2 2 = 2 := by
  norm_num [dtw, dtwTable, absCost, cexX, cexZ]

theorem dtw_abs_cexX_cexY : dtw absCost cexX cexY 2 2 = 1 := by
  norm_num [dtw, dtwTable, absCost, cexX, cexY]

theorem dtw_abs_cexY_cexZ : dtw absCost cexY cexZ 2 2 = 0 := by
  norm_num [dtw, dtwTable, absCost, cexY, cexZ]

theorem dtw_sq_cexX_cexZ : dtw sqCost cexX cexZ 2 2 = 2 := by
  norm_num [dtw, dtwTable, sqCost, cexX, cexZ]

theorem dtw_sq_cexX_cexY : dtw sqCost cexX cexY 2 2 = 1 := by
  norm_num [dtw, dtwTable, sqCost, cexX, cexY]

theorem dtw_sq_cexY_cexZ : dtw sqCost cexY cexZ 2 2 = 0 := by
  norm_num [dtw, dtwTable, sqCost, cexY, cexZ]

/-- **M2.** DTW with cost `|a - b|` violates the triangle inequality, already for three real
sequences of length 3: `DTW(x,z) = 2 > 1 = DTW(x,y) + DTW(y,z)`. -/
theorem not_triangle_abs :
    ¬ ∀ (x y z : ℕ → ℝ) (m : ℕ),
      dtw absCost x z m m ≤ dtw absCost x y m m + dtw absCost y z m m := by
  intro h
  have := h cexX cexY cexZ 2
  rw [dtw_abs_cexX_cexZ, dtw_abs_cexX_cexY, dtw_abs_cexY_cexZ] at this
  norm_num at this

/-- **M2.** The same counterexample works for the squared cost `(a - b)²`. -/
theorem not_triangle_sq :
    ¬ ∀ (x y z : ℕ → ℝ) (m : ℕ),
      dtw sqCost x z m m ≤ dtw sqCost x y m m + dtw sqCost y z m m := by
  intro h
  have := h cexX cexY cexZ 2
  rw [dtw_sq_cexX_cexZ, dtw_sq_cexX_cexY, dtw_sq_cexY_cexZ] at this
  norm_num at this

end Counterexample

end DTW

end
