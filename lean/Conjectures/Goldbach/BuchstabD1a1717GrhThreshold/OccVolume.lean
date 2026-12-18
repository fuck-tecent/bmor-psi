import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolumeCell
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCellIntegral

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Volume.lean.
The last cut has moved to one third.
-/

/-! Convergence of the upper sums by removing the finitely many boundary
hyperplanes and applying dominated convergence on the unit cube. -/

open Finset MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace OC.Grid

variable {d : ℕ} {g : Fin (d+1) → ℕ} {t : Fin d → ℝ}

private theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private theorem width_eq (n : ℕ) (i : Fin d → ℕ) (j : Fin d) :
    right n i j = left n i j + step n := by
  exact add_div _ _ _

private theorem left_limit (ht : InCube t) :
    Tendsto (fun n => left n (boxIndex n t)) atTop (𝓝 t) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h : Tendsto (fun n => t j - step n) atTop (𝓝 (t j)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=t j)).sub step_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hr : t j < right n (boxIndex n t) j :=
      (Set.mem_univ_pi.mp (mem_boxIndex_rect hn ht) j).2
    rw [width_eq] at hr
    exact sub_le_iff_le_add.mpr hr.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Set.mem_univ_pi.mp (mem_boxIndex_rect hn ht) j).1

private theorem right_limit (ht : InCube t) :
    Tendsto (fun n => right n (boxIndex n t)) atTop (𝓝 t) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [width_eq]
  simpa only [add_zero] using (tendsto_pi_nhds.mp (left_limit ht) j).add step_zero

private theorem remLo_limit (ht : InCube t) :
    Tendsto (fun n => remLo n (boxIndex n t)) atTop (𝓝 (lastExp t)) := by
  simpa only [sub_zero, remLo, Function.comp_def] using
    (continuous_lastExp.continuousAt.tendsto.comp (right_limit ht)).sub step_zero

private theorem remHi_limit (ht : InCube t) :
    Tendsto (fun n => remHi n (boxIndex n t)) atTop (𝓝 (lastExp t)) := by
  simpa only [add_zero, remHi, Function.comp_def] using
    (continuous_lastExp.continuousAt.tendsto.comp (left_limit ht)).add step_zero

private theorem band_eventually {a b x : ℝ} (ha : 0.09 ≤ a) (hxa : x ≠ a) (hxb : x ≠ b)
    {l r : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 x)) :
    ∀ᶠ n in atTop, (0.08 ≤ l n ∧ a ≤ r n ∧ l n ≤ b ↔ x ∈ Set.Ico a b) := by
  rcases lt_or_gt_of_ne hxa with h|h
  · filter_upwards [hr.eventually (eventually_lt_nhds h)] with n hn
    exact iff_of_false (fun h' => hn.not_ge h'.2.1) (fun h' => h.not_ge h'.1)
  rcases lt_or_gt_of_ne hxb with h'|h'
  · have hx : 0.08 < x := by linarith
    filter_upwards [hl.eventually (eventually_gt_nhds hx),
      hr.eventually (eventually_gt_nhds h), hl.eventually (eventually_lt_nhds h')]
      with n h1 h2 h3
    exact iff_of_true ⟨h1.le, h2.le, h3.le⟩ ⟨h.le, h'⟩
  · filter_upwards [hl.eventually (eventually_gt_nhds h')] with n hn
    exact iff_of_false (fun hx => hn.not_ge hx.2.2) (fun hx => h'.asymm hx.2)

private theorem keep_eventually (hg : ∀ i, g i ≤ 4) (ht : InCube t)
    (hl : ∀ j : Fin d, t j ≠ edge (g j.castSucc))
    (hr : ∀ j : Fin d, t j ≠ edge (g j.castSucc + 1))
    (hl' : lastExp t ≠ edge (g (Fin.last d))) (hr' : lastExp t ≠ edge (g (Fin.last d)+1)) :
    ∀ᶠ n in atTop, keep g n (boxIndex n t) ↔ t ∈ region g := by
  have hj : ∀ᶠ n in atTop, ∀ j : Fin d,
      (0.08 ≤ left n (boxIndex n t) j ∧ edge (g j.castSucc) ≤ right n (boxIndex n t) j ∧
      left n (boxIndex n t) j ≤ edge (g j.castSucc + 1)) ↔ t j ∈ band (g j.castSucc) := by
    apply eventually_all.mpr
    intro j
    exact band_eventually (l := fun n => left n (boxIndex n t) j)
      (r := fun n => right n (boxIndex n t) j) (edge_bounds (hg j.castSucc)).1 (hl j) (hr j)
      (tendsto_pi_nhds.mp (left_limit ht) j) (tendsto_pi_nhds.mp (right_limit ht) j)
  have hx := band_eventually (edge_bounds (hg (Fin.last d))).1 hl' hr'
    (remLo_limit ht) (remHi_limit ht)
  filter_upwards [hj,hx] with n hn hn'
  exact and_congr (forall_congr' hn) hn'

private theorem cube_of_region (hg : ∀ i, g i ≤ 4) (h : t ∈ region g) : InCube t :=
  fun j => ⟨(by norm_num : (0:ℝ) ≤ 0.09).trans (region_coord_bounds hg h j).1,
    (region_coord_bounds hg h j).2⟩

private theorem value_limit (hg : ∀ i, g i ≤ 4) (h : t ∈ region g) :
    Tendsto (fun n => value n (boxIndex n t)) atTop (𝓝 (density t)) := by
  have ht := cube_of_region hg h
  have hp (i : Fin d) : t i ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.09).trans_le (region_coord_bounds hg h i).1).ne'
  have hf : lastExp t ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.09).trans_le (band_bounds (hg (Fin.last d)) h.2).1).ne'
  have hprod := tendsto_finsetProd (f := fun i n => 1 / left n (boxIndex n t) i)
    (a := fun i => 1 / t i) univ fun i _ =>
      tendsto_const_nhds.div (tendsto_pi_nhds.mp (left_limit ht) i) (hp i)
  exact hprod.mul (tendsto_const_nhds.div (remLo_limit ht) hf)

theorem approx_tendsto_ae (hd : 0 < d) (hg : ∀ i, g i ≤ 4) :
    ∀ᵐ t : Fin d → ℝ, Tendsto (fun n => approx g n t) atTop
      (𝓝 ((region g).indicator density t)) := by
  have hl : ∀ᵐ t : Fin d → ℝ, ∀ j : Fin d, t j ≠ edge (g j.castSucc) :=
    ae_all_iff.mpr fun j => ae_ne_coord j _
  have hr : ∀ᵐ t : Fin d → ℝ, ∀ j : Fin d, t j ≠ edge (g j.castSucc + 1) :=
    ae_all_iff.mpr fun j => ae_ne_coord j _
  filter_upwards [hl,hr,ae_ne_lastExp hd (edge (g (Fin.last d))),
    ae_ne_lastExp hd (edge (g (Fin.last d)+1))] with t hl hr hl' hr'
  by_cases ht : InCube t
  · have hk := keep_eventually hg ht hl hr hl' hr'
    by_cases h : t ∈ region g
    · rw [Set.indicator_of_mem h]
      refine (value_limit hg h).congr' ?_
      filter_upwards [eventually_gt_atTop 0,hk] with n hn hn'
      rw [approx_eval g hn, ite_eq_left ⟨ht, hn'.mpr h⟩]
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0,hk] with n hn hn'
      rw [approx_eval g hn, ite_eq_right (fun hx => h (hn'.mp hx.2))]
  · rw [Set.indicator_of_notMem (mt (cube_of_region hg) ht)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [approx_eval g hn, ite_eq_right (fun hx => ht hx.1)]

theorem total_tendsto {d : ℕ} (hd : 2 ≤ d) {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 4) :
    Tendsto (total g) atTop (𝓝 (mass g)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := approx g) (f := (region g).indicator density) (μ := volume) (l := atTop)
    (envelope d)
    ((eventually_gt_atTop 0).mono fun n hn => (integrable_approx g hn).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun n hn => Eventually.of_forall (approx_bound g hn))
    (integrable_envelope d) (approx_tendsto_ae (by omega) hg)
  rw [integral_indicator (measurableSet_region g)] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun n hn => integral_approx g hn)

end OC.Grid
end
