/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DtwLean.Band
public import DtwLean.LBKim
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# M5: the LB_Keogh lower bound for banded DTW

Following Keogh & Ratanamahatana (KAIS 2005, §3.3.3, Eqs. (6)–(9) and Proposition 1): for two
sequences of the same length and a Sakoe–Chiba band of half-width `w`, build the envelope
`U j = max {x k : |k - j| ≤ w}`, `L j = min {x k : |k - j| ≤ w}` of `x`. Then

  `LB_Keogh(x, y) = ∑ⱼ f (dist(y j, [L j, U j])) ≤ DTW_w(x, y)`,

where `DTW_w` is DTW restricted to the band and the local cost is `f |a - b|` with `f` monotone
and nonnegative on `[0,∞)`. The paper's Eq. (9) is the case `f t = t²`, under a square root.

## Main results
* `DTW.IsWarpingPath.nodup`: a warping path visits no cell twice.
* `DTW.lbKeogh_le_dtwBand`: LB_Keogh is a lower bound for banded DTW.
* `DTW.lbKeogh_le_dtwBand_sq`: the squared-cost instance (KAIS 2005, Proposition 1, without the
  square root).
-/

@[expose] public section

namespace DTW

open Finset

/-! ### Warping paths have no repeated cells -/

theorem IsWarpingPath.nodup {m n : ℕ} {p : List (ℕ × ℕ)} (hp : IsWarpingPath m n p) : p.Nodup := by
  have hlt : p.IsChain fun a b => a.1 + a.2 < b.1 + b.2 :=
    hp.chain.imp fun r q h => by rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  have hpw : p.Pairwise fun a b => a.1 + a.2 < b.1 + b.2 :=
    List.isChain_iff_pairwise.1 hlt
  exact hpw.imp fun h heq => by subst heq; exact lt_irrefl _ h

/-- On a path without repeated cells, the cost is the sum over the set of its cells. -/
theorem sum_le_pathCost_of_subset {C : ℕ → ℕ → ℝ} (hC : ∀ i j, 0 ≤ C i j) {p : List (ℕ × ℕ)}
    (hp : p.Nodup) {S : Finset (ℕ × ℕ)} (hS : ∀ s ∈ S, s ∈ p) :
    ∑ s ∈ S, C s.1 s.2 ≤ pathCost C p := by
  have h : pathCost C p = ∑ s ∈ p.toFinset, C s.1 s.2 := by
    rw [pathCost, List.sum_toFinset _ hp]
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.2 (hS s hs))
    fun _ _ _ => hC _ _

/-! ### The envelope -/

/-- The indices `k ≤ n` within the band of `j`. -/
def window (w n j : ℕ) : Finset ℕ := (range (n + 1)).filter fun k => band w k j

theorem mem_window {w n j k : ℕ} : k ∈ window w n j ↔ k ≤ n ∧ band w k j := by
  simp [window, Nat.lt_succ_iff]

theorem window_nonempty {w n j : ℕ} (hj : j ≤ n) : (window w n j).Nonempty :=
  ⟨j, mem_window.2 ⟨hj, by unfold band; omega⟩⟩

open Classical in
/-- Upper envelope `U j = max {x k : k ≤ n, |k - j| ≤ w}` (KAIS 2005, Eq. (6)). -/
noncomputable def upper (w : ℕ) (x : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if h : (window w n j).Nonempty then (window w n j).sup' h x else x j

open Classical in
/-- Lower envelope `L j = min {x k : k ≤ n, |k - j| ≤ w}` (KAIS 2005, Eq. (7)). -/
noncomputable def lower (w : ℕ) (x : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if h : (window w n j).Nonempty then (window w n j).inf' h x else x j

theorem le_upper {w n j k : ℕ} (x : ℕ → ℝ) (hk : k ∈ window w n j) : x k ≤ upper w x n j := by
  unfold upper
  split_ifs with h
  · exact le_sup' x hk
  · exact absurd ⟨k, hk⟩ h

theorem lower_le {w n j k : ℕ} (x : ℕ → ℝ) (hk : k ∈ window w n j) : lower w x n j ≤ x k := by
  unfold lower
  split_ifs with h
  · exact inf'_le x hk
  · exact absurd ⟨k, hk⟩ h

/-- Distance from `a` to the interval `[L, U]`, written as in KAIS 2005, Eq. (9). -/
noncomputable def envDist (L U a : ℝ) : ℝ :=
  if U < a then a - U else if a < L then L - a else 0

theorem envDist_nonneg (L U a : ℝ) : 0 ≤ envDist L U a := by
  unfold envDist
  split_ifs <;> linarith

/-- If `b ∈ [L, U]`, then `a` is at least as far from `b` as from the interval. -/
theorem envDist_le_abs {L U a b : ℝ} (hL : L ≤ b) (hU : b ≤ U) : envDist L U a ≤ |a - b| := by
  unfold envDist
  split_ifs with h₁ h₂
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))
  · exact abs_nonneg _

/-! ### LB_Keogh -/

/-- LB_Keogh for the cost `f |a - b|`: envelope of `x`, summed over `y`, both with last index
`n`, band half-width `w`. -/
noncomputable def lbKeogh (f : ℝ → ℝ) (w : ℕ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), f (envDist (lower w x n j) (upper w x n j) (y j))

/-- **M5.** LB_Keogh is a lower bound for DTW restricted to the Sakoe–Chiba band, for any
cost `f |a - b|` with `f` monotone and nonnegative on `[0,∞)` (KAIS 2005, Proposition 1). -/
theorem lbKeogh_le_dtwBand (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (w : ℕ) (x y : ℕ → ℝ) (n : ℕ) :
    ((lbKeogh f w x y n : ℝ) : WithTop ℝ) ≤ dtwBand (fun a b => f |a - b|) x y w n n := by
  set c : ℝ → ℝ → ℝ := fun a b => f |a - b|
  by_cases htop : dtwBand c x y w n n = ⊤
  · rw [htop]; exact le_top
  obtain ⟨p, hp, hband, hcost⟩ := exists_path_of_dtwRegion_ne_top (band w) c x y htop
  rw [dtwBand, ← hcost, WithTop.coe_le_coe]
  have hC : ∀ i j, 0 ≤ localCost c x y i j := fun _ _ => hf0 _ (abs_nonneg _)
  -- choose, for every column `j`, a row `g j` with `(g j, j) ∈ p`
  have hcol : ∀ j, ∃ i, j ≤ n → (i, j) ∈ p := fun j => by
    by_cases hj : j ≤ n
    · obtain ⟨i, hi⟩ := hp.exists_mem_col hj
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose g hg using hcol
  -- each summand is bounded by the cost of the chosen cell
  have hterm : ∀ j ∈ range (n + 1),
      f (envDist (lower w x n j) (upper w x n j) (y j)) ≤ localCost c x y (g j) j := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hmem := hg j hj'
    have hwin : g j ∈ window w n j := mem_window.2 ⟨(hp.bounds hmem).1, hband _ hmem⟩
    refine hf (envDist_nonneg _ _ _) (abs_nonneg _) ?_
    rw [abs_sub_comm]
    exact envDist_le_abs (lower_le x hwin) (le_upper x hwin)
  calc lbKeogh f w x y n
      ≤ ∑ j ∈ range (n + 1), localCost c x y (g j) j := sum_le_sum hterm
    _ = ∑ s ∈ (range (n + 1)).image (fun j => (g j, j)), localCost c x y s.1 s.2 := by
        rw [sum_image]
        intro a _ b _ h
        exact (Prod.ext_iff.1 h).2
    _ ≤ pathCost (localCost c x y) p := by
        refine sum_le_pathCost_of_subset hC hp.nodup fun s hs => ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
        exact hg j (Nat.lt_succ_iff.1 (mem_range.1 hj))

/-- **M5.** LB_Keogh with the squared cost, as in KAIS 2005, Proposition 1 (without the square
root, which is monotone). -/
theorem lbKeogh_le_dtwBand_sq (w : ℕ) (x y : ℕ → ℝ) (n : ℕ) :
    ((lbKeogh (· ^ 2) w x y n : ℝ) : WithTop ℝ) ≤
      dtwBand (fun a b => |a - b| ^ 2) x y w n n :=
  lbKeogh_le_dtwBand (· ^ 2) (fun _ ha _ _ hab => pow_le_pow_left₀ ha hab 2)
    (fun _ _ => sq_nonneg _) w x y n

end DTW

end
