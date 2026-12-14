import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuBridgeCosts

/-!
SPDX-License-Identifier: Apache-2.0
Every retained cell satisfies the continuous constraints at its top corner.
Adding all other cells with the nonnegative extended prices gives an upper sum.
-/

noncomputable section
namespace WuChen.Bridge

open Set Filter MeasureTheory WuChen.Mesh
open WuChen.Pack.Grid (sum_three sum_four integral_three integral_four kernel_three kernel_four)

variable {n i j k l : ℕ} {u : ℝ}

private theorem disc_nonneg (n : ℕ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ disc n f :=
  Finset.sum_nonneg fun _ hi => mul_nonneg (wt_pos h_pos (edge_h n) hi).le (hf _)

private theorem extend (hu : u ≤ a) {r : ℝ} {f : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ i ∈ cells n h u, r * f i ≤ g (top n i)) :
    r * (∑ i ∈ cells n h u, wt n i * f i) ≤ disc n g := by
  have hs : cells n h u ⊆ cells n h a := by
    intro i hi
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cells.mp hi
    exact mem_cells.mpr ⟨h₁, h₂, h₃, h₄.trans hu⟩
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ cells n h u, wt n i * g (top n i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hf i hi) (wt_pos h_pos (edge_h n) hi).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
      mul_nonneg (wt_pos h_pos (edge_h n) hi).le (hg _)

theorem triple_valid (hi : i ∈ cells n h a) (hj : j ∈ cells n h (min b (bot n i)))
    (hk : k ∈ cells n h (min (bot n j) ((D-top n i-top n j)/3))) :
    dom3 (top n i) (top n j) (top n k) := by
  obtain ⟨_, _, hi₁, hi₂⟩ := mem_cells.mp hi
  obtain ⟨_, _, hj₁, hj₂⟩ := mem_cells.mp hj
  obtain ⟨_, _, hk₁, hk₂⟩ := mem_cells.mp hk
  obtain ⟨hj', hj''⟩ := le_min_iff.mp hj₂
  obtain ⟨hk', hk''⟩ := le_min_iff.mp hk₂
  exact ⟨⟨hi₁.le, hi₂⟩, ⟨hj₁.le, le_min (hj''.trans (bot_lt _ _).le) hj'⟩,
    ⟨hk₁.le, le_min (hk'.trans (bot_lt _ _).le) hk''⟩⟩

private theorem z_upper (hj : j ∈ cells n h (min b (bot n i))) :
    min (bot n j) ((D-top n i-top n j)/3) ≤ a :=
  (min_le_left _ _).trans ((bot_lt n j).le.trans
    (((mem_cells.mp hj).2.2.2.trans (min_le_left _ _)).trans ba.le))

theorem three_le (n : ℕ) :
    sum_three n ≤ disc n (foldDisc (foldDisc (fun _ => tri)) n) := by
  obtain ⟨_, _, _, ht⟩ := tri_approx.bounds
  unfold foldDisc
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
    (wt_pos h_pos (edge_h n) hi).le
  refine extend ((min_le_left _ _).trans ba.le) (fun y => disc_nonneg n
    (fun z => (ht ((top n i,y),z)).1)) fun j hj => ?_
  refine extend (z_upper hj) (fun z => (ht ((top n i,top n j),z)).1) fun k hk => ?_
  exact (tri_eq (triple_valid hi hj hk)).symm.le

theorem four_le (n : ℕ) :
    sum_four n ≤ disc n (foldDisc (foldDisc (foldDisc (fun _ => quad))) n) := by
  obtain ⟨_, _, _, ht⟩ := quad_approx.bounds
  unfold foldDisc
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
    (wt_pos h_pos (edge_h n) hi).le
  refine extend ((min_le_left _ _).trans ba.le) (fun y => disc_nonneg n
    (fun z => disc_nonneg n (fun t => (ht (((top n i,y),z),t)).1))) fun j hj => ?_
  refine extend (z_upper hj) (fun z => disc_nonneg n
    (fun t => (ht (((top n i,top n j),z),t)).1)) fun k hk => ?_
  have hk' := (mem_cells.mp hk).2.2.2.trans (z_upper hj)
  refine extend ((bot_lt n k).le.trans hk') (fun t => (ht (((top n i,top n j),top n k),t)).1)
    fun l hl => ?_
  obtain ⟨_, _, hl₁, hl₂⟩ := mem_cells.mp hl
  exact (quad_eq (x := top n i) (y := top n j) (z := top n k) (t := top n l)
    ⟨triple_valid hi hj hk, hl₁.le, hl₂.trans (bot_lt n k).le⟩).symm.le

private theorem shrink (hu : u ≤ a) {f g : ℝ → ℝ}
    (hin : ∀ x ∈ Icc h u, f x = g x)
    (hout : ∀ x ∉ Icc h u, f x = 0) :
    (∫ x in Icc h a, f x) = ∫ x in Icc h u, g x := by
  have hs : Icc h u ⊆ Icc h a := fun _ hx => ⟨hx.1, hx.2.trans hu⟩
  calc
    _ = ∫ x in Icc h a, (Icc h u).indicator g x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      by_cases hx : x ∈ Icc h u
      · rw [indicator_of_mem hx, hin x hx]
      · rw [indicator_of_notMem hx, hout x hx]
    _ = _ := by rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hs]

theorem three_eq : cont (foldCont (foldCont tri)) = integral_three := by
  simp only [cont, foldCont, integral_three, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  refine shrink ((min_le_right x b).trans ba.le) (fun y hy => ?_) (fun y hy => ?_)
  · have hy' := hy.2.trans ((min_le_right x b).trans ba.le)
    refine shrink ((min_le_left y _).trans hy') (fun z hz => ?_) (fun z hz => ?_)
    · rw [tri_eq (x := x) (y := y) (z := z) ⟨hx, hy, hz⟩, kernel_three]
      ring
    · simp [tri_off (x := x) (y := y) (z := z) (fun hd => hz hd.2.2)]
  · have he (z : ℝ) : tri ((x,y),z) = 0 := tri_off (fun hd => hy hd.2.1)
    simp [he]

theorem four_eq : cont (foldCont (foldCont (foldCont quad))) = integral_four := by
  simp only [cont, foldCont, integral_four, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  refine shrink ((min_le_right x b).trans ba.le) (fun y hy => ?_) (fun y hy => ?_)
  · have hy' := hy.2.trans ((min_le_right x b).trans ba.le)
    refine shrink ((min_le_left y _).trans hy') (fun z hz => ?_) (fun z hz => ?_)
    · have hz' := hz.2.trans ((min_le_left y _).trans hy')
      refine shrink hz' (fun t ht => ?_) (fun t ht => ?_)
      · rw [quad_eq (x := x) (y := y) (z := z) (t := t) ⟨⟨hx, hy, hz⟩, ht⟩, kernel_four]
        ring
      · simp [quad_off (x := x) (y := y) (z := z) (t := t) (fun hd => ht hd.2)]
    · have he (t : ℝ) : quad (((x,y),z),t) = 0 := quad_off (fun hd => hz hd.1.2.2)
      simp [he]
  · have he (z t : ℝ) : quad (((x,y),z),t) = 0 := quad_off (fun hd => hy hd.1.2.1)
    simp [he]

end WuChen.Bridge

namespace WuChen.Pack.Grid

open Filter WuChen.Bridge

theorem bridge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, sum_three n + sum_four n ≤ integral_three + integral_four + ε := by
  have h₃ := tri_approx.fold.fold.eventually (integral_three + ε/2)
    (by rw [three_eq]; exact lt_add_of_pos_right _ (half_pos hε))
  have h₄ := quad_approx.fold.fold.fold.eventually (integral_four + ε/2)
    (by rw [four_eq]; exact lt_add_of_pos_right _ (half_pos hε))
  filter_upwards [h₃, h₄] with n hn hm
  exact (add_le_add ((three_le n).trans hn.le) ((four_le n).trans hm.le)).trans_eq (by ring)

end WuChen.Pack.Grid

end
