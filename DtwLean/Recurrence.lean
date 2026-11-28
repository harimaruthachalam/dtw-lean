/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DtwLean.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# M1: the DP recurrence computes the minimum over warping paths

For an arbitrary local cost `c : α → α → ℝ` (no sign or symmetry assumptions):

* `DTW.dtwTable_le_pathCost`: every warping path to `(i,j)` costs at least `dtwTable c x y i j`;
* `DTW.exists_pathCost_eq_dtwTable`: some warping path to `(i,j)` has exactly that cost;
* `DTW.isLeast_dtw`: hence `dtw c x y m n` is the least cost of a warping path;
* `DTW.dtw_eq_sInf`: `dtw` equals the infimum `dtwSpec` (the textbook definition).
-/

@[expose] public section

namespace DTW

variable {α : Type*} (c : α → α → ℝ) (x y : ℕ → α)

/-! ### Paths -/

@[simp]
theorem pathCost_nil : pathCost c x y [] = 0 := rfl

@[simp]
theorem pathCost_append_singleton (p : List (ℕ × ℕ)) (q : ℕ × ℕ) :
    pathCost c x y (p ++ [q]) = pathCost c x y p + c (x q.1) (y q.2) := by
  simp [pathCost]

@[simp]
theorem pathCost_singleton (q : ℕ × ℕ) : pathCost c x y [q] = c (x q.1) (y q.2) := by
  simp [pathCost]

theorem isWarpingPath_singleton : IsWarpingPath 0 0 [(0, 0)] :=
  ⟨rfl, rfl, List.isChain_singleton _⟩

/-- Extending a warping path to `(a,b)` by one admissible step gives a warping path. -/
theorem IsWarpingPath.snoc {a b : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath a b p) {q : ℕ × ℕ}
    (hq : Step (a, b) q) : IsWarpingPath q.1 q.2 (p ++ [q]) where
  head := by
    obtain ⟨r, l, rfl⟩ : ∃ r l, p = r :: l := by
      cases p with
      | nil => exact absurd hp.head (by simp)
      | cons r l => exact ⟨r, l, rfl⟩
    simpa using hp.head
  last := by simp
  chain := hp.chain.append (List.isChain_singleton q) (by
    intro u hu v hv
    rw [hp.last, Option.mem_some_iff] at hu
    simp only [List.head?_cons, Option.mem_some_iff] at hv
    subst hu hv
    exact hq)

/-! ### The table is a lower bound -/

theorem dtwTable_succ_left_le (a b : ℕ) :
    dtwTable c x y (a + 1) b ≤ dtwTable c x y a b + c (x (a + 1)) (y b) := by
  cases b with
  | zero => simp [dtwTable]
  | succ b =>
    rw [dtwTable]
    gcongr
    exact min_le_of_right_le (min_le_left _ _)

theorem dtwTable_succ_right_le (a b : ℕ) :
    dtwTable c x y a (b + 1) ≤ dtwTable c x y a b + c (x a) (y (b + 1)) := by
  cases a with
  | zero => simp [dtwTable]
  | succ a =>
    rw [dtwTable]
    gcongr
    exact min_le_of_right_le (min_le_right _ _)

theorem dtwTable_succ_succ_le (a b : ℕ) :
    dtwTable c x y (a + 1) (b + 1) ≤ dtwTable c x y a b + c (x (a + 1)) (y (b + 1)) := by
  rw [dtwTable]
  gcongr
  exact min_le_left _ _

/-- One step of the recurrence: the table value at `q` is at most the value at any admissible
predecessor `r` plus the local cost at `q`. -/
theorem dtwTable_le_of_step {r q : ℕ × ℕ} (h : Step r q) :
    dtwTable c x y q.1 q.2 ≤ dtwTable c x y r.1 r.2 + c (x q.1) (y q.2) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  · exact dtwTable_succ_left_le c x y _ _
  · exact dtwTable_succ_right_le c x y _ _
  · exact dtwTable_succ_succ_le c x y _ _

theorem dtwTable_le_pathCost_aux {p : List (ℕ × ℕ)} (hhead : p.head? = some (0, 0))
    (hchain : p.IsChain Step) {e : ℕ × ℕ} (he : p.getLast? = some e) :
    dtwTable c x y e.1 e.2 ≤ pathCost c x y p := by
  induction p using List.reverseRecOn generalizing e with
  | nil => simp at he
  | append_singleton l q ih =>
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at he
    rw [← he]
    rcases hl : l.getLast? with _ | r
    · -- `l = []`, so the path is `[q]` and `q = (0,0)`.
      rw [List.getLast?_eq_none_iff] at hl
      subst hl
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      simp [hhead, dtwTable]
    · have hne : l ≠ [] := by rintro rfl; simp at hl
      have hstep : Step r q :=
        (List.isChain_append.1 hchain).2.2 r hl q (by simp)
      have hhead' : l.head? = some (0, 0) := by
        obtain ⟨s, l', rfl⟩ := List.exists_cons_of_ne_nil hne
        simpa using hhead
      have := ih hhead' hchain.left_of_append hl
      calc dtwTable c x y q.1 q.2
          ≤ dtwTable c x y r.1 r.2 + c (x q.1) (y q.2) := dtwTable_le_of_step c x y hstep
        _ ≤ pathCost c x y l + c (x q.1) (y q.2) := by gcongr
        _ = pathCost c x y (l ++ [q]) := (pathCost_append_singleton c x y l q).symm

/-- **Lower bound.** Every warping path to `(i,j)` costs at least `dtwTable c x y i j`. -/
theorem dtwTable_le_pathCost {i j : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath i j p) :
    dtwTable c x y i j ≤ pathCost c x y p :=
  dtwTable_le_pathCost_aux c x y hp.head hp.chain (e := (i, j)) hp.last

/-! ### The table is attained -/

/-- **Attainment.** Some warping path to `(i,j)` has cost exactly `dtwTable c x y i j`. -/
theorem exists_pathCost_eq_dtwTable (i j : ℕ) :
    ∃ p, IsWarpingPath i j p ∧ pathCost c x y p = dtwTable c x y i j := by
  fun_induction dtwTable c x y i j with
  | case1 => exact ⟨[(0, 0)], isWarpingPath_singleton, by simp⟩
  | case2 i ih =>
    obtain ⟨p, hp, hc⟩ := ih
    exact ⟨p ++ [(i + 1, 0)], hp.snoc (q := (i + 1, 0)) (by simp [Step]), by simp [hc]⟩
  | case3 j ih =>
    obtain ⟨p, hp, hc⟩ := ih
    exact ⟨p ++ [(0, j + 1)], hp.snoc (q := (0, j + 1)) (by simp [Step]), by simp [hc]⟩
  | case4 i j ih₁ ih₂ ih₃ =>
    obtain ⟨p₁, hp₁, hc₁⟩ := ih₁
    obtain ⟨p₂, hp₂, hc₂⟩ := ih₂
    obtain ⟨p₃, hp₃, hc₃⟩ := ih₃
    rcases min_choice (dtwTable c x y i j)
        (min (dtwTable c x y i (j + 1)) (dtwTable c x y (i + 1) j)) with h | h <;>
      rw [h]
    · exact ⟨p₁ ++ [(i + 1, j + 1)], hp₁.snoc (q := (i + 1, j + 1)) (by simp [Step]),
        by simp [hc₁]⟩
    rcases min_choice (dtwTable c x y i (j + 1)) (dtwTable c x y (i + 1) j) with h' | h' <;>
      rw [h']
    · exact ⟨p₂ ++ [(i + 1, j + 1)], hp₂.snoc (q := (i + 1, j + 1)) (by simp [Step]),
        by simp [hc₂]⟩
    · exact ⟨p₃ ++ [(i + 1, j + 1)], hp₃.snoc (q := (i + 1, j + 1)) (by simp [Step]),
        by simp [hc₃]⟩

/-! ### Main theorem -/

/-- The set of costs of warping paths between `x` (last index `m`) and `y` (last index `n`). -/
def pathCosts (m n : ℕ) : Set ℝ :=
  pathCost c x y '' {p | IsWarpingPath m n p}

/-- The textbook definition of DTW: the infimum of warping-path costs. -/
noncomputable def dtwSpec (m n : ℕ) : ℝ :=
  sInf (pathCosts c x y m n)

/-- **M1.** The dynamic-programming value is the least cost of a warping path. -/
theorem isLeast_dtw (m n : ℕ) : IsLeast (pathCosts c x y m n) (dtw c x y m n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hc⟩ := exists_pathCost_eq_dtwTable c x y m n
    exact ⟨p, hp, hc⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact dtwTable_le_pathCost c x y hp

/-- **M1.** The DP value equals the infimum over warping paths. -/
theorem dtw_eq_dtwSpec (m n : ℕ) : dtw c x y m n = dtwSpec c x y m n :=
  (isLeast_dtw c x y m n).csInf_eq.symm

/-- The infimum in `dtwSpec` is attained by some warping path. -/
theorem exists_isWarpingPath_pathCost_eq_dtwSpec (m n : ℕ) :
    ∃ p, IsWarpingPath m n p ∧ pathCost c x y p = dtwSpec c x y m n := by
  rw [← dtw_eq_dtwSpec]
  exact exists_pathCost_eq_dtwTable c x y m n

/-! ### The recurrence, stated for the specification -/

theorem dtwSpec_zero_zero : dtwSpec c x y 0 0 = c (x 0) (y 0) := by
  simp [← dtw_eq_dtwSpec, dtw, dtwTable]

theorem dtwSpec_succ_zero (i : ℕ) :
    dtwSpec c x y (i + 1) 0 = dtwSpec c x y i 0 + c (x (i + 1)) (y 0) := by
  simp only [← dtw_eq_dtwSpec, dtw, dtwTable]

theorem dtwSpec_zero_succ (j : ℕ) :
    dtwSpec c x y 0 (j + 1) = dtwSpec c x y 0 j + c (x 0) (y (j + 1)) := by
  simp only [← dtw_eq_dtwSpec, dtw, dtwTable]

theorem dtwSpec_succ_succ (i j : ℕ) :
    dtwSpec c x y (i + 1) (j + 1) =
      min (dtwSpec c x y i j) (min (dtwSpec c x y i (j + 1)) (dtwSpec c x y (i + 1) j)) +
        c (x (i + 1)) (y (j + 1)) := by
  simp only [← dtw_eq_dtwSpec, dtw, dtwTable]

end DTW

end
