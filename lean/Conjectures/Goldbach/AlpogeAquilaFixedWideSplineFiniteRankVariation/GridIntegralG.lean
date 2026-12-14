import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridMajors
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.GridChecksG
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.FastGramG

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace FiniteWideG

theorem dyadicReal_pos (i : ℕ) : 0 < dyadicReal i := by
  unfold dyadicReal
  positivity

theorem dyadicReal_step (i : ℕ) : dyadicReal (i + 1) = 2 * dyadicReal i := by
  unfold dyadicReal
  have he : -(18 - ((i + 1 : ℕ) : ℤ)) = -(18 - (i : ℤ)) + 1 := by omega
  rw [he, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem dyadicReal_zero : dyadicReal 0 = 1 / (2 : ℝ) ^ (18 : ℕ) := by
  unfold dyadicReal
  norm_num

theorem dyadicReal_six : dyadicReal 6 = 1 / 4096 := by
  unfold dyadicReal
  norm_num

theorem dyadicReal_le_six {i : ℕ} (hi : i ≤ 6) : dyadicReal i ≤ 1 / 4096 := by
  rw [← dyadicReal_six]
  unfold dyadicReal
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  omega

theorem dyadic_power_G (i : ℕ) (hi : i < 6) :
    (dyadicReal i) ^ (7 / 12 : ℝ) ≤ (dyadicPowQ_G i : ℝ) := by
  have hchk := dyadic_pow_check_G ⟨i, hi⟩
  have hchk_r : (Mesh.powerUnit : ℝ) ^ 12 ≤ ((dyadicPowTickG i : ℝ) ^ 12) * ((2 : ℝ) ^ (7 * (18 - i))) := by
    exact_mod_cast hchk
  have hp_pos : (0 : ℝ) < (Mesh.powerUnit : ℝ) := by norm_num [Mesh.powerUnit]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (7 * (18 - i)) := by positivity
  have hpow : (dyadicReal i) ^ 7 ≤ (dyadicPowQ_G i : ℝ) ^ 12 := by
    unfold dyadicReal dyadicPowQ_G
    push_cast
    rw [div_pow, ← zpow_natCast, ← zpow_mul]
    have hexp : (-(18 - (i : ℤ))) * (7 : ℤ) = -((7 * (18 - i) : ℕ) : ℤ) := by omega
    norm_num only [Nat.cast_ofNat]
    rw [hexp, zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ h2_pos (pow_pos hp_pos 12)]
    linarith
  exact Mesh.rpow_from_power (dyadicReal_pos i).le (by unfold dyadicPowQ_G; positivity) 7 12 (by decide) hpow

theorem tail_power_real_G : (dyadicReal 0) ^ (7 / 12 : ℝ) ≤ 1 / 1448 := by
  have hchk : (1448 : ℝ) ^ 12 ≤ (2 : ℝ) ^ (7 * 18) := by exact_mod_cast tail_power_G
  have hpow : (dyadicReal 0) ^ 7 ≤ (1 / 1448 : ℝ) ^ 12 := by
    rw [dyadicReal_zero, one_div_pow, one_div_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (by simpa only [mul_comm] using hchk)
  exact Mesh.rpow_from_power (dyadicReal_pos 0).le (by norm_num) 7 12 (by decide) hpow

theorem tail_bound_G :
    (∫ s in Ioo (0 : ℝ) (dyadicReal 0), Mesh.outerField tightTwoInner s) ≤ (tailQ_G : ℝ) := by
  apply (tight_twoOuter_tail (dyadicReal_pos 0)).trans
  have hle5 : dyadicReal 0 ≤ 5 := (dyadicReal_le_six (by decide)).trans (by norm_num)
  have hop : tightNodeOp (dyadicReal 0) ≤ 2012 / 1000 :=
    tight_op_bound (dyadicReal_pos 0) hle5
  have hG2 := G2vec_bound
  have hP := tail_power_real_G
  have hn := Real.rpow_nonneg (dyadicReal_pos 0).le (7 / 12 : ℝ)
  unfold tailQ_G opQ_G curvQ_G
  push_cast
  gcongr

theorem dyadic_cell_bound_G (ht : EndpointBoundsG) (i : ℕ) (hi : i < 6) :
    (∫ s in Ioo (dyadicReal i) (dyadicReal (i + 1)), Mesh.outerField tightTwoInner s) ≤
      (dyadicRowQ_G i : ℝ) := by
  rw [dyadicReal_step i]
  have H := tight_twoOuter_dyadic (dyadicReal_pos i)
  apply H.trans
  unfold dyadicRowQ_G
  push_cast
  have hP := dyadic_power_G i hi
  have hS := ht.dyadicShort i hi
  have hS0 : 0 ≤ tightNodeSize (dyadicReal i) (2 * dyadicReal i) G2vec :=
    tightNodeSize_nonneg _ _ _
  have hP0 : 0 ≤ (dyadicPowQ_G i : ℝ) := by unfold dyadicPowQ_G; positivity
  gcongr

theorem split_dyadic_G {F : ℝ → ℝ} (h : IntegrableOn F (Ioo (0 : ℝ) (1 / 4096))) :
    (∫ x in Ioo (0 : ℝ) (1 / 4096 : ℝ), F x) =
      (∫ x in Ioo (0 : ℝ) (dyadicReal 0), F x) +
        ∑ i ∈ Finset.range 6, ∫ x in Ioo (dyadicReal i) (dyadicReal (i + 1)), F x := by
  have h06 : (0 : ℝ) ≤ 1 / 4096 := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le h06).mpr h
  have sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4096) :
      IntervalIntegrable F volume s t := by
    apply hi.mono_set
    rw [uIcc_of_le h06, uIcc_of_le hst]
    exact Icc_subset_Icc hs ht
  have inc (i : ℕ) : dyadicReal i ≤ dyadicReal (i + 1) := by
    rw [dyadicReal_step i]
    linarith [dyadicReal_pos i]
  have hcell (i : ℕ) (hi6 : i < 6) : IntervalIntegrable F volume (dyadicReal i) (dyadicReal (i + 1)) :=
    sub (dyadicReal_pos i).le (inc i) (dyadicReal_le_six hi6)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  have eqn (i : ℕ) (_ : i ∈ Finset.range 6) :
      (∫ x in dyadicReal i..dyadicReal (i + 1), F x) =
        ∫ x in Ioo (dyadicReal i) (dyadicReal (i + 1)), F x := by
    rw [intervalIntegral.integral_of_le (inc i), integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl eqn, dyadicReal_six] at hsum
  rw [hsum, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h06,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (dyadicReal_pos 0).le]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (sub le_rfl (dyadicReal_pos 0).le (dyadicReal_le_six (by decide)))
    (sub (dyadicReal_pos 0).le (dyadicReal_le_six (by decide)) le_rfl)).symm

theorem dyadic_total_cost_G :
    (∑ i ∈ Finset.range 6, (dyadicCostQ_G i : ℝ)) =
      (((dyadicTotalTicksG : ℚ) / Mesh.costUnit : ℚ) : ℝ) := by
  unfold dyadicCostQ_G
  push_cast
  rw [← Finset.sum_div, ← Nat.cast_sum, dyadic_tick_sum_G]

theorem dyadic_tail_bound_G (ht : EndpointBoundsG) :
    (∫ s in Ioo (0 : ℝ) (1 / 4096 : ℝ), Mesh.outerField tightTwoInner s) ≤
      (tailQ_G : ℝ) + (((dyadicTotalTicksG : ℚ) / Mesh.costUnit : ℚ) : ℝ) := by
  have hint : IntegrableOn (Mesh.outerField tightTwoInner) (Ioo (0 : ℝ) (1 / 4096)) :=
    tight_two_mark_outer_integrable.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))
  rw [split_dyadic_G hint, ← dyadic_total_cost_G]
  apply add_le_add tail_bound_G
  apply Finset.sum_le_sum
  intro i hi
  have hi6 : i < 6 := Finset.mem_range.mp hi
  exact (dyadic_cell_bound_G ht i hi6).trans (Rat.cast_le.mpr (dyadic_row_check_G ⟨i, hi6⟩))

theorem total_loss_G (l h : ℝ) (hh : 0 < h) (h5 : h ≤ 5) :
    tightInnerLoss 31 h + tightOuterLoss 31 l h ≤
      (2012 / 1000) * h ^ 2 * (2 * (962244 / 1000000)) * (23 / 40000) +
        (2012 / 1000) * (962244 / 1000000) * (h - l) ^ 2 * 12 / 8 := by
  have hop : tightNodeOp h ≤ 2012 / 1000 := tight_op_bound hh h5
  have hcurv := G2vec_bound
  have hx := Mesh.hatLoss_cap
  have hj := Mesh.rx_cap
  have hhat := Mesh.hatLoss_nonneg 31
  have hmin : min (2 * ‖G2vec‖) (variationNumberG * Real.sqrt h) ≤ 2 * (962244 / 1000000) :=
    (min_le_left ..).trans (by gcongr)
  have hmin0 : 0 ≤ min (2 * ‖G2vec‖) (variationNumberG * Real.sqrt h) := by
    have hv : 0 ≤ variationNumberG := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    positivity
  have hj0 : 0 ≤ Mesh.hatSum 31 Mesh.rxTerm :=
    Mesh.hatSum_nonneg _ (fun _ ↦ by unfold Mesh.rxTerm; positivity)
  apply add_le_add
  · unfold tightInnerLoss
    gcongr
  · have heq : (fun j ↦ 1 + (Fit.nodeFrac 31 j) ^ 2 + (1 + Fit.nodeFrac 31 j) ^ 2) = Mesh.rxTerm := by
      funext j
      norm_num [Fit.nodeFrac, Mesh.rxTerm]
    unfold tightOuterLoss
    rw [heq]
    rw [show (2012 / 1000 : ℝ) * (962244 / 1000000) * (h - l) ^ 2 * 12 / 8 =
        (2012 / 1000) * (962244 / 1000000) * (h - l) ^ 2 / 8 * 12 by ring]
    gcongr

theorem err_cast_G (l h : ℚ) :
    (errQ_G l h : ℝ) =
      (2012 / 1000) * (h : ℝ) ^ 2 * (2 * (962244 / 1000000)) * (23 / 40000) +
        (2012 / 1000) * (962244 / 1000000) * ((h : ℝ) - (l : ℝ)) ^ 2 * 12 / 8 := by
  unfold errQ_G opQ_G curvQ_G hatLossQ_G
  push_cast
  rfl

theorem row_short_cast_G (k : ℕ) (hk : k < 192) :
    (rowQ_G k : ℝ) =
      (Mesh.powerQ k : ℝ) * Mesh.ratioReal k * (1 + Mesh.ratioReal k / 3) *
        (Mesh.tickQ (shortTickG k) : ℝ) := by
  simp only [rowQ_G, ite_eq_left hk, Mesh.ratioReal]
  push_cast
  rfl

theorem row_long_cast_G (k : ℕ) (hk : 192 ≤ k) :
    (rowQ_G k : ℝ) =
      (Mesh.powerQ k : ℝ) * Mesh.ratioReal k *
        (Mesh.outerLeft (5 / 3) (Mesh.ratioReal k) *
            ((Mesh.tickQ (leftTickG k) : ℝ) + (errQ_G (Mesh.gridQ k) (Mesh.gridQ (k + 1)) : ℝ)) +
          Mesh.outerRight (5 / 3) (Mesh.ratioReal k) *
            ((Mesh.tickQ (rightTickG k) : ℝ) + (errQ_G (Mesh.gridQ k) (Mesh.gridQ (k + 1)) : ℝ))) := by
  simp only [rowQ_G, ite_eq_right (by omega : ¬ k < 192), Mesh.ratioReal,
    Rat.cast_add, Rat.cast_mul, Mesh.leftWeight_cast, Mesh.rightWeight_cast]

theorem cell_bound_G (ht : EndpointBoundsG) (k : ℕ) (hk : k < 456) :
    (∫ s in Ioo (Mesh.gridReal k) (Mesh.gridReal k * (1 + Mesh.ratioReal k)),
      Mesh.outerField tightTwoInner s) ≤ (rowQ_G k : ℝ) := by
  let l := Mesh.gridReal k
  let h := Mesh.gridReal (k + 1)
  let r := Mesh.ratioReal k
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) (Mesh.grid_real_bounds _ hk.le).1
  have hh : 0 < h := lt_of_lt_of_le (by norm_num) (Mesh.grid_real_bounds _ hk).1
  have hr : 0 < r := Mesh.ratio_pos k
  have h5 : h ≤ 5 := (Mesh.grid_real_bounds _ hk).2
  have hs : l * (1 + r) = h := (Mesh.grid_real_step k hk).symm
  by_cases hshort : k < 192
  · have H := tight_twoOuter_short hl hr.le
    dsimp only at H
    rw [hs] at H
    change (∫ s in Ioo l (l * (1 + r)), Mesh.outerField tightTwoInner s) ≤ _
    rw [hs, row_short_cast_G k hshort]
    apply H.trans
    change l ^ (7 / 12 : ℝ) * r * (1 + r / 3) * tightNodeSize l h G2vec ≤
      (Mesh.powerQ k : ℝ) * r * (1 + r / 3) * _
    have hA := Mesh.short_power k hshort
    have hB := ht.short k hshort
    have hn := tightNodeSize_nonneg l h G2vec
    have hp := Mesh.powQ_pos k
    gcongr
  · have hlong : 192 ≤ k := by omega
    have H := tight_twoOuter_cell 31 hl hr
    dsimp only at H
    rw [hs] at H
    change (∫ s in Ioo l (l * (1 + r)), Mesh.outerField tightTwoInner s) ≤ _
    rw [hs, row_long_cast_G k hlong]
    apply H.trans
    let e := tightInnerLoss 31 h + tightOuterLoss 31 l h
    let L := Mesh.outerLeft (5 / 3) r
    let R := Mesh.outerRight (5 / 3) r
    have hL : 0 ≤ L := Mesh.outerLeft_nonneg (by norm_num) hr.le
    have hR : 0 ≤ R := Mesh.outerRight_nonneg (by norm_num) hr.le
    have he : 0 ≤ e := add_nonneg (tightInnerLoss_nonneg _ _) (tightOuterLoss_nonneg _ _ _)
    have hlp := Mesh.long_power k hlong hk
    have hle := ht.left k hlong hk
    have hre := ht.right k hlong hk
    have hee : e ≤ (errQ_G (Mesh.gridQ k) (Mesh.gridQ (k + 1)) : ℝ) := by
      rw [err_cast_G]
      exact total_loss_G l h hh h5
    have hn : 0 ≤ L * (tightInnerNodes 31 l h l + e) + R * (tightInnerNodes 31 l h h + e) := by
      exact add_nonneg (mul_nonneg hL (add_nonneg (tightInnerNodes_nonneg ..) he))
        (mul_nonneg hR (add_nonneg (tightInnerNodes_nonneg ..) he))
    change l ^ (-(17 / 12) : ℝ) * r *
        (L * (tightInnerNodes 31 l h l + e) + R * (tightInnerNodes 31 l h h + e)) ≤
      (Mesh.powerQ k : ℝ) * r *
        (L * ((Mesh.tickQ (leftTickG k) : ℝ) + _) + R * ((Mesh.tickQ (rightTickG k) : ℝ) + _))
    apply mul_le_mul (mul_le_mul_of_nonneg_right hlp hr.le) _ hn (mul_nonneg (Mesh.powQ_pos _) hr.le)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hle hee) hL)
      (mul_le_mul_of_nonneg_left (add_le_add hre hee) hR)

theorem total_cost_G :
    (∑ k ∈ Finset.range 456, (costQ_G k : ℝ)) =
      (((gridTotalTicksG : ℚ) / Mesh.costUnit : ℚ) : ℝ) := by
  unfold costQ_G
  push_cast
  rw [← Finset.sum_div, ← Nat.cast_sum, tick_sum_G]

theorem two_integral_bound_G (ht : EndpointBoundsG) :
    (∫ s in Ioo (0 : ℝ) (5 : ℝ), Mesh.outerField tightTwoInner s) ≤
      ((tailQ_G + ((dyadicTotalTicksG + gridTotalTicksG : ℕ) : ℚ) / Mesh.costUnit : ℚ) : ℝ) := by
  have hrhs :
      ((tailQ_G + ((dyadicTotalTicksG + gridTotalTicksG : ℕ) : ℚ) / Mesh.costUnit : ℚ) : ℝ) =
      ((tailQ_G : ℝ) + (((dyadicTotalTicksG : ℚ) / Mesh.costUnit : ℚ) : ℝ)) +
        ∑ k ∈ Finset.range 456, (costQ_G k : ℝ) := by
    rw [total_cost_G]
    push_cast
    ring
  rw [hrhs]
  apply Mesh.grid_majorant tight_two_mark_outer_integrable (dyadic_tail_bound_G ht)
  intro k hk
  exact (cell_bound_G ht k hk).trans (Rat.cast_le.mpr (row_check_G ⟨k, hk⟩))

end FiniteWideG
end AquilaSpline

end
end
