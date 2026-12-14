import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuBridge
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore

/-!
SPDX-License-Identifier: Apache-2.0
The first two steps are free. At depth three a negative branch may stop.
Only children of continuing branches can incur the fourth charge.
-/

noncomputable section
namespace WuChen.Tree

open Finset Mesh Pack
open WuChen.Pack.Grid (firstWeight cost_three cost_four highCost lowCost sum_three sum_four)
open WuChen.Bridge (dom3 dom4 triple_valid cost_three_nonneg highCost_nonneg lowCost_nonneg)
open scoped Classical

variable {n i j k l : ℕ}

private theorem live_root (n : ℕ) : live n [] = cells n h a := by
  simp [live, next_nil, openStep, Drop, Charge, PayHigh, PayLow]

private theorem live_first (n i : ℕ) : live n [i] = cells n h (min b (bot n i)) := by
  simp [live, next, bound, cut, openStep, Drop, Charge, PayHigh, PayLow]

private theorem next_second (hj : j ∈ cells n h (min b (bot n i))) :
    next n [i,j] = cells n h (min (bot n j) ((D-top n i-top n j)/3)) := by
  have hj' : j ∈ next n [i] := (mem_live.mp ((live_first n i).symm ▸ hj : j ∈ live n [i])).1
  have hc : cut n [i,j] = bot n j := on_snoc hj' (by simp)
  have he : Even [i,j].length := ⟨1,rfl⟩
  rw [next, bound, ite_eq_right (by simp : [i,j] ≠ []), ite_eq_left he, hc]
  simp only [left, mass_cons, mass_nil, add_zero, sub_add_eq_sub_sub]

private theorem next_third (hk : k ∈ live n [i,j]) :
    next n [i,j,k] = cells n h (bot n k) := by
  have hc : cut n [i,j,k] = bot n k := on_snoc (mem_live.mp hk).1 (by simp)
  have ho : ¬ Even [i,j,k].length := by simp [Nat.even_iff]
  rw [next, bound, ite_eq_right (by simp : [i,j,k] ≠ []), ite_eq_right ho, hc]

private theorem rate_empty (n i : ℕ) : rate n [] i = firstWeight (top n i) := by simp [rate]

private theorem rate_nonempty (n i j : ℕ) (xs : List ℕ) : rate n (j::xs) i = 1 := by simp [rate]

private theorem early_zero (n : ℕ) : debit n 0 = 0 ∧ debit n 1 = 0 := by
  simp [debit, layer, fee, Drop, Charge, PayHigh, PayLow]

private theorem third_fee (hd : dom3 (top n i) (top n j) (top n k)) :
    fee n [i,j] k ≤ cost_three (top n i) (top n j) (top n k) := by
  have hc : ¬ Charge (top n) [i,j] k := by simp [Charge, PayHigh, PayLow]
  rw [fee, ite_eq_right hc]
  by_cases hp : Drop (top n) D [i,j] k
  · have he : CutThree D (top n i + top n j) (top n k) := by
      rcases hp with ⟨x,y,hxy,h⟩ | hn
      · simp only [List.cons.injEq] at hxy
        obtain ⟨rfl,rfl,_⟩ := hxy
        exact h
      · simp at hn
    have hg : top n k ≤ 8305/100000 ∧ 499835/1000000 ≤ top n i + top n j + 2*top n k ∧
        D ≤ top n i + top n j + 3065/1000*top n k := ⟨he.1, he.2.1.le, he.2.2⟩
    rw [ite_eq_left hp, cost_three, ite_eq_left hg]
    simp only [left, List.cons_append, List.nil_append, mass_cons, mass_nil, add_zero, add_assoc,
      le_refl]
  · rw [ite_eq_right hp]
    exact cost_three_nonneg hd

private theorem fourth_scalar {x y z t : ℝ} (hd : dom4 x y z t)
    (hc : ¬ CutThree D (x+y) z) (hh : Hard (x+y+z+t) t)
    (hp : HighFour (x+y+z+t) z t ∨ LowFour (x+y+z+t) z) :
    4 / (if HighFour (x+y+z+t) z t then highLevel (D-(x+y+z+t)) z t
      else lowLevel (D-(x+y+z+t)) t) - 4 / (D-(x+y+z+t)) ≤ cost_four x y z t := by
  have hh' : 582885/1000000 ≤ x+y+z+t+3/2*t := le_of_lt hh
  rw [cost_four]
  by_cases hH : HighFour (x+y+z+t) z t
  · have hg : 582885/1000000 ≤ x+y+z+t+3/2*t ∧ 8305/100000 ≤ t ∧
        499835/1000000 ≤ x+y+z+t+z/2 := ⟨hh', hH.1.le, hH.2.le⟩
    rw [ite_eq_left hH]
    refine le_add_of_le_of_nonneg ?_ (lowCost_nonneg hd)
    simp only [highCost, ite_eq_left hg, le_refl]
  · have hL := hp.resolve_left hH
    have hcut : x+y+3065/1000*z ≤ D := by
      by_contra! h
      exact hc ⟨hL.1, by linarith only [hL.2,hd.2.2], h.le⟩
    have hg : 582885/1000000 ≤ x+y+z+t+3/2*t ∧ z ≤ 8305/100000 ∧
        499835/1000000 ≤ x+y+z+t ∧ x+y+3065/1000*z ≤ D := ⟨hh', hL.1, hL.2.le, hcut⟩
    rw [ite_eq_right hH]
    refine le_add_of_nonneg_of_le (highCost_nonneg hd) ?_
    simp only [lowCost, ite_eq_left hg, le_refl]

private theorem fourth_fee (hd : dom4 (top n i) (top n j) (top n k) (top n l))
    (hk : k ∈ live n [i,j]) :
    fee n [i,j,k] l ≤ cost_four (top n i) (top n j) (top n k) (top n l) := by
  have hc : ¬ CutThree D (top n i + top n j) (top n k) :=
    fun hf => (mem_live.mp hk).2.1 (Or.inl ⟨i,j,rfl,hf⟩)
  have hn : ¬ Drop (top n) D [i,j,k] l := by simp [Drop]
  rw [fee, ite_eq_right hn]
  by_cases hp : Charge (top n) [i,j,k] l
  · rw [ite_eq_left hp]
    let P := top n i + top n j + top n k + top n l
    have hm : mass (top n) [i,j,k,l] = P := by
      simp only [P, mass_cons, mass_nil, add_zero, add_assoc]
    have hb : Hard P (top n l) ∧
        (HighFour P (top n k) (top n l) ∨ LowFour P (top n k)) := by
      rw [← hm]
      rcases hp with ⟨hh,x,y,z,he,hH⟩ | ⟨hh,⟨x,y,z,he,hL⟩ | h⟩
      · simp only [List.cons.injEq] at he
        obtain ⟨_,_,rfl,_⟩ := he
        exact ⟨hh, Or.inl hH⟩
      · simp only [List.cons.injEq] at he
        obtain ⟨_,_,rfl,_⟩ := he
        exact ⟨hh, Or.inr hL⟩
      · simp at h
    simp only [budget, level, left, List.cons_append, List.nil_append, hm]
    exact fourth_scalar hd hc hb.1 hb.2
  · rw [ite_eq_right hp, cost_four]
    exact add_nonneg (highCost_nonneg hd) (lowCost_nonneg hd)

theorem debit_two_le (n : ℕ) : debit n 2 ≤ sum_three n := by
  simp only [debit, layer, List.nil_append, List.cons_append, live_root, live_first,
    rate_empty, rate_nonempty, mul_one, sum_three, ← mul_assoc]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nn n i hi)
    (show 0 ≤ firstWeight (top n i) by simpa only [rate_empty] using (rate_pos n i []).le))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (wt_pos h_pos (edge_h _) hj).le
  rw [next_second hj]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (third_fee (triple_valid hi hj hk))
    (wt_pos h_pos (edge_h _) hk).le

theorem debit_three_le (n : ℕ) : debit n 3 ≤ sum_four n := by
  simp only [debit, layer, List.nil_append, List.cons_append, live_root, live_first,
    rate_empty, rate_nonempty, mul_one, sum_four, ← mul_assoc]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nn n i hi)
    (show 0 ≤ firstWeight (top n i) by simpa only [rate_empty] using (rate_pos n i []).le))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (wt_pos h_pos (edge_h _) hj).le
  have hs : live n [i,j] ⊆ cells n h (min (bot n j) ((D-top n i-top n j)/3)) := by
    rw [← next_second hj]
    exact filter_subset _ _
  have hd (k : ℕ) (hk : k ∈ cells n h (min (bot n j) ((D-top n i-top n j)/3)))
      (l : ℕ) (hl : l ∈ cells n h (bot n k)) :
      dom4 (top n i) (top n j) (top n k) (top n l) :=
    ⟨triple_valid hi hj hk, (mem_cells.mp hl).2.2.1.le,
      (mem_cells.mp hl).2.2.2.trans (bot_lt n k).le⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun k hk _ =>
    mul_nonneg (wt_pos h_pos (edge_h _) hk).le (sum_nonneg fun l hl =>
      mul_nonneg (wt_pos h_pos (edge_h _) hl).le
        (add_nonneg (highCost_nonneg (hd k hk l hl)) (lowCost_nonneg (hd k hk l hl)))))
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_
    (wt_pos h_pos (edge_h _) (hs hk)).le
  rw [next_third hk]
  exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (fourth_fee (hd k (hs hk) l hl) hk)
    (wt_pos h_pos (edge_h _) hl).le

theorem debit_four (n : ℕ) : (∑ j ∈ range 4, debit n j) ≤ sum_three n + sum_four n := by
  obtain ⟨h₀, h₁⟩ := early_zero n
  simp only [sum_range_succ, range_zero, sum_empty, h₀, h₁, zero_add]
  exact add_le_add (debit_two_le n) (debit_three_le n)

end WuChen.Tree

end
