import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore

/-!
SPDX-License-Identifier: Apache-2.0

Geometric checks for ordinary and charged leaves. A paid correction
has a positive lower bound for its level, even on a very fine grid.
Its sieve cutoff stays below each of its marked prime bands.
-/

noncomputable section
namespace WuChen.Leaf
open Mesh WuChen.Tree Pack

structure Size (n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop where
  lower : 1/100000 ≤ z
  upper : z ≤ 152/1000
  gap : 2*z ≤ d
  level : d ≤ 583/1000
  nodup : xs.Nodup
  bot : ∀ i ∈ xs, z ≤ Mesh.bot n i
  top : ∀ i ∈ xs, Mesh.top n i ≤ 1
  cut : z ≤ Tree.cut n xs

variable {n i : ℕ} {xs : List ℕ} {d z : ℝ}

private theorem size_of_cut (s : State n xs) (hl : 1/100000 ≤ z)
    (hd : 2*z ≤ d) (hd' : d ≤ left n xs) (hc : z ≤ cut n xs) : Size n xs d z :=
  ⟨hl, hc.trans (cut_le _ _), hd, hd'.trans (s.left_le.trans (by norm_num [D])),
    s.distinct, fun _ hj => hc.trans (s.cap _ hj),
    fun _ hj => (mem_cells.mp (s.cells _ hj)).2.2.2.trans a_one.le, hc⟩

theorem normal_upper_size (s : State n xs) :
    Size n xs (left n xs) (min h (left n xs / 3)) := by
  have ha := s.floor.trans s.room
  unfold h at ha
  refine size_of_cut s (le_min (by norm_num [h]) (by linarith only [ha])) ?_ le_rfl
    ((min_le_left _ _).trans s.floor)
  linarith only [min_le_right h (left n xs/3),s.drop_pos]

theorem normal_lower_size (s : State n xs) (ho : Odd xs.length) :
    Size n xs (left n xs) h :=
  size_of_cut s (by norm_num [h]) (by linarith only [s.floor,s.negative ho]) le_rfl s.floor

private theorem high_floor {R u t : ℝ} (ht : 8305/100000 < t)
    (htu : t ≤ u) (hu : u ≤ 11650/100000) (hr : u ≤ R) :
    3/100000 ≤ highLevel R u t := by
  simp only [highLevel,baseLevel,le_min_iff]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem low_floor {R t : ℝ} (ht : 8/10000 < t) (hr : 1065/1000*t ≤ R) :
    3/100000 ≤ lowLevel R t := by
  simp only [lowLevel,baseLevel,le_min_iff]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem budget_floor (s : Active n xs) (hi : i ∈ Tree.next n xs)
    (hc : Charge (top n) xs i) : 3/100000 ≤ budget n xs i := by
  have hf := s.toState.frame_snoc hi
  unfold budget
  rcases hc with hu|hl
  · obtain ⟨_,u,v,w,rfl,ha⟩ := hu
    change HighFour (mass (top n) [u,v,w,i]) (top n w) (top n i) at ha
    have h4 : FourData (top n u) (top n v) (top n w) (top n i) D := Frame.four hf
    have hr : top n w ≤ left n [u,v,w,i] := by
      rw [left,mass_four]
      linarith only [h4.cube,h4.zt]
    rw [level_high ha]
    exact high_floor ha.1 h4.zt h4.third hr
  obtain ⟨hr,_,ht⟩ := low_bounds hf s.clear hl (R := left n (xs ++ [i])) rfl
  rw [level_low hf hl]
  exact low_floor ht hr

theorem budget_cut (s : State n xs) (hi : i ∈ Tree.next n xs)
    (hc : Charge (top n) xs i) : budget n xs i / 3 ≤ cut n (xs ++ [i]) := by
  have ho := Nat.not_even_iff_odd.mpr hc.odd
  have hx : xs ≠ [] := by intro hnil; simp [hnil] at ho
  have hf := s.frame_snoc hi
  have hr : left n xs / top n i < 5/2 := by
    rcases hc with hh|hh <;> exact ratio_lt hh.1 hf
  have hu : budget n xs i ≤ left n (xs ++ [i]) := level_le _ _ _ _
  have hb' := bot_ge (edge_h n) hi
  unfold h at hb'
  have hg : top n i - bot n i = step n := by unfold bot; ring
  rw [left_snoc] at hu
  rw [on_snoc hi hx]
  linarith only [hu,(div_lt_iff₀ hf.last_pos).mp hr,hb',hg,step_le n]

theorem shifted_size (s : Active n xs) (hi : i ∈ Tree.next n xs)
    (hc : Charge (top n) xs i) :
    Size n (xs ++ [i]) (budget n xs i) (budget n xs i / 3) := by
  have hB := budget_floor s hi hc
  exact size_of_cut (s.toState.next hi) (by linarith only [hB]) (by linarith only [hB])
    (level_le _ _ _ _) (budget_cut s.toState hi hc)

end WuChen.Leaf
end
