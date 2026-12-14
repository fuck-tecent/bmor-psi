import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.NormalizerTight
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.VetoTight
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.Spline29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.GridChecks29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.NodeEndpoints29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrderedIntegrals
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridIntegral

section

noncomputable section

open Set MeasureTheory AquilaSpline AquilaSpline.Fit AquilaSpline.Mesh
open scoped ENNReal

namespace WideSpline29

theorem spectrum_constant29_upper : spectrumConstant29 ≤ (930 / 10000 : ℝ) := by
  unfold spectrumConstant29
  have h1 : Fit.eps ^ (1 / 12 : ℝ) ≤ (4918 / 10000 : ℝ) := by
    apply rpow_from_power Fit.eps_pos.le (by norm_num) 1 12 (by decide)
    unfold Fit.eps
    norm_num
  have h2 : normalizer (3 / 4) ≤ (5296 / 10000 : ℝ) := normalizer_three_quarters_tight
  have h3 : Real.sqrt (normalizer (4 / 3) * (3468 / 10000) / 2) ≤ (30008 / 100000 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h43 := normalizer_four_thirds_tight
    linarith
  have h4 : (2 / (4993 / 5000 : ℝ)) ^ (1 / 4 : ℝ) ≤ (118963 / 100000 : ℝ) := by
    apply rpow_from_power (by norm_num) (by norm_num) 1 4 (by decide)
    norm_num
  have h01 : 0 ≤ Fit.eps ^ (1 / 12 : ℝ) := Real.rpow_nonneg Fit.eps_pos.le _
  have h02 : 0 ≤ normalizer (3 / 4) := (normalizer_pos (by norm_num)).le
  have h03 : 0 ≤ Real.sqrt (normalizer (4 / 3) * (3468 / 10000) / 2) := Real.sqrt_nonneg _
  have h04 : 0 ≤ (2 / (4993 / 5000 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hmul : Fit.eps ^ (1 / 12 : ℝ) * normalizer (3 / 4) *
      Real.sqrt (normalizer (4 / 3) * (3468 / 10000) / 2) * (2 / (4993 / 5000 : ℝ)) ^ (1 / 4 : ℝ) ≤
      (4918 / 10000 : ℝ) * (5296 / 10000) * (30008 / 100000) * (118963 / 100000) := by
    gcongr
  linarith

private theorem g29_test : intervalTest (physical B29) (1 / 2 - width29 1) (1 / 2 + width29 1) := by
  have h : width29 1 = 15 * Fit.eps := by unfold width29; ring
  rw [h, ← g29_eq_physical]
  exact intervalTest.of_continuous (by have := eps_pos; linarith) g29_contDiff.continuous g29_support_tight

private theorem g29_reflects : reflects 0 1 (physical B29) := by
  intro x
  rw [← g29_eq_physical]
  simpa using g29_odd x

private theorem test_step29 {m : ℕ} {R : ℝ} {f : ℝ → ℝ}
    (hf : intervalTest f (R / 2 - width29 R) (R / 2 + width29 R))
    (hr : reflects m R f) {v : ℝ} (hv : 0 ≤ v) :
    intervalTest (stepDiff v f) ((R - v) / 2 - width29 (R - v)) ((R - v) / 2 + width29 (R - v)) ∧
      reflects (m + 1) (R - v) (stepDiff v f) := by
  refine ⟨⟨hf.field.step _, ?_⟩, reflects_step hr _⟩
  rw [show (R - v) / 2 - width29 (R - v) = R / 2 - width29 R - v by unfold width29; ring,
    show (R - v) / 2 + width29 (R - v) = R / 2 + width29 R by unfold width29; ring]
  exact step_support hv hf.support

private theorem ordered_floor29 :
    floorTotal 0 1 g29 ≤ ENNReal.ofReal (weightBound29 (7 / 2) B29) +
      markIntegral (7 / 2) (fun x ↦ ENNReal.ofReal (weightBound29 (7 / 2) (stepDiff x B29))) +
      markIntegral (7 / 2) (fun s ↦ markIntegral s (fun x ↦
        ENNReal.ofReal (weightBound29 s (stepDiff x (stepDiff s B29))))) := by
  let W := Fit.eps * (7 / 2)
  have hW : W = 7 / 10000 := by norm_num [W, Fit.eps]
  have h0 := floorTotal_two_small (W := W) (by rw [hW]; norm_num) (by rw [hW]; norm_num)
    g29_contDiff.continuous.measurable
  have none := floor_from_event29 0 1 (7 / 2) B29 (by norm_num) le_rfl (by norm_num) le_rfl
    g29_test g29_reflects
  let L := fun v ↦ floorTotal W (1 - v) (stepDiff v g29)
  let M := fun w v ↦ floorTotal w (1 - v - w) (stepDiff w (stepDiff v g29))
  have he : (∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * ENNReal.ofReal w⁻¹ * M w v) =
      markIntegral W (fun w ↦ markIntegral w (M w)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro w _
    change (∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * ENNReal.ofReal w⁻¹ * M w v) =
      ENNReal.ofReal w⁻¹ * ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * M w v
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro v
    ring
  apply h0.trans
  change floorTotal W 1 g29 + markIntegral W L + _ ≤ _
  rw [he, g29_eq_physical]
  apply add_le_add (add_le_add none ?_) ?_
  · rw [show W = Fit.eps * (7 / 2) from rfl, markIntegral_scale eps_pos]
    apply markIntegral_mono
    intro x hx
    have hv0 := mul_nonneg eps_pos.le hx.1.le
    have hv1 := mul_le_mul_of_nonneg_left hx.2.le eps_pos.le
    have hs := test_step29 g29_test g29_reflects hv0
    rw [physical_step] at hs
    change floorTotal (Fit.eps * (7 / 2)) (1 - Fit.eps * x) (stepDiff (Fit.eps * x) g29) ≤ _
    rw [g29_eq_physical, physical_step]
    exact floor_from_event29 1 _ (7 / 2) _ (by norm_num [Fit.eps] at hv1 ⊢; linarith) (by linarith)
      (by norm_num) le_rfl hs.1 hs.2
  · rw [show W = Fit.eps * (7 / 2) from rfl, markIntegral_scale eps_pos]
    apply markIntegral_mono
    intro s hs
    rw [markIntegral_scale eps_pos]
    apply markIntegral_mono
    intro x hx
    have hxp := mul_nonneg eps_pos.le hx.1.le
    have hsp := mul_nonneg eps_pos.le hs.1.le
    have hvx := mul_le_mul_of_nonneg_left (hx.2.le.trans hs.2.le) eps_pos.le
    have hvs := mul_le_mul_of_nonneg_left hs.2.le eps_pos.le
    have h1 := test_step29 g29_test g29_reflects hxp
    have h2 := test_step29 h1.1 h1.2 hsp
    rw [physical_step, physical_step, step_comm B29 s x] at h2
    change floorTotal (Fit.eps * s) (1 - Fit.eps * x - Fit.eps * s)
      (stepDiff (Fit.eps * s) (stepDiff (Fit.eps * x) g29)) ≤ _
    rw [g29_eq_physical, physical_step, physical_step, step_comm B29 s x]
    exact floor_from_event29 2 _ s _ (by norm_num [Fit.eps] at hvx hvs ⊢; linarith) (by linarith)
      hs.1 hs.2.le h2.1 h2.2

def spectralNone29 : ℝ := weightBound29 (7 / 2) B29

def spectralOne29 : ℝ :=
  spectrumConstant29 * (7 / 2 : ℝ) ^ (-(17 / 12) : ℝ) *
    ∫ x in Ioo (0 : ℝ) (7 / 2), spectralSize (7 / 2) (stepDiff x B29) / x

def spectralTwo29 : ℝ :=
  spectrumConstant29 * ∫ s in Ioo (0 : ℝ) (7 / 2), outerField twoInner29 s

private theorem marks_size29_real {t s : ℝ} (hs : 0 < s) (F : ℝ → ℝ → ℝ)
    (hi : IntegrableOn (fun x ↦ spectralSize s (F x) / x) (Ioo 0 t)) :
    markIntegral t (fun x ↦ ENNReal.ofReal (weightBound29 s (F x))) =
      ENNReal.ofReal (spectrumConstant29 * s ^ (-(17 / 12) : ℝ) *
        (∫ x in Ioo 0 t, spectralSize s (F x) / x)) := by
  let C := spectrumConstant29 * s ^ (-(17 / 12) : ℝ)
  have he (x : ℝ) : weightBound29 s (F x) / x = C * (spectralSize s (F x) / x) := by
    unfold weightBound29 C; ring
  have hI : IntegrableOn (fun x ↦ weightBound29 s (F x) / x) (Ioo 0 t) := by
    simp_rw [he]
    exact hi.const_mul C
  rw [markIntegral_real _ (fun x _ ↦ weightBound29_nonneg hs _) hI]
  simp_rw [he]
  rw [integral_const_mul]

private theorem marks_two29_real :
    markIntegral (7 / 2) (fun s ↦ markIntegral s (fun x ↦
      ENNReal.ofReal (weightBound29 s (stepDiff x (stepDiff s B29))))) =
      ENNReal.ofReal spectralTwo29 := by
  let L := fun s ↦ spectrumConstant29 * s ^ (-(17 / 12) : ℝ) * twoInner29 s
  have he (s : ℝ) : L s / s = spectrumConstant29 * outerField twoInner29 s := by
    unfold L outerField; ring
  have hL (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (7 / 2)) : 0 ≤ L s :=
    mul_nonneg (mul_nonneg spectrumConstant29_pos.le (Real.rpow_nonneg hs.1.le _)) twoInner29_nonneg
  have hI : IntegrableOn (fun s ↦ L s / s) (Ioo 0 (7 / 2)) := by
    simp_rw [he]
    exact lastField29_integrable.const_mul _
  calc
    _ = markIntegral (7 / 2) (fun s ↦ ENNReal.ofReal (L s)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact congrArg (ENNReal.ofReal s⁻¹ * ·)
        (marks_size29_real hs.1 (fun x ↦ stepDiff x (stepDiff s B29)) (twoField29_integrable s hs))
    _ = _ := by
      rw [markIntegral_real L hL hI]
      simp_rw [he]
      rw [integral_const_mul]
      rfl

private theorem variation29_le_spectrum :
    ∑' k, variation 1 g29 k ≤ spectralNone29 + spectralOne29 + spectralTwo29 := by
  have h1 : markIntegral (7 / 2) (fun x ↦ ENNReal.ofReal (weightBound29 (7 / 2) (stepDiff x B29))) =
      ENNReal.ofReal spectralOne29 :=
    marks_size29_real (by norm_num) (fun x ↦ stepDiff x B29) oneField29_integrable
  have h0 : 0 ≤ spectralNone29 := weightBound29_nonneg (by norm_num) B29
  have ho1 : 0 ≤ spectralOne29 := mul_nonneg
    (mul_nonneg spectrumConstant29_pos.le (Real.rpow_nonneg (by norm_num) _))
    (integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun x hx ↦ div_nonneg (spectralSize_nonneg _ _) hx.1.le)))
  have ho2 : 0 ≤ spectralTwo29 := mul_nonneg spectrumConstant29_pos.le
    (integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun s hs ↦ mul_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) hs.1.le) twoInner29_nonneg)))
  have hm := ordered_floor29
  rw [h1, marks_two29_real] at hm
  change floorTotal 0 1 g29 ≤ ENNReal.ofReal spectralNone29 + ENNReal.ofReal spectralOne29 +
    ENNReal.ofReal spectralTwo29 at hm
  rw [← ENNReal.ofReal_add h0 ho1, ← ENNReal.ofReal_add (add_nonneg h0 ho1) ho2] at hm
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [floorTotal_original zero_lt_one g29_contDiff,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg h0 ho1) ho2)] at hh

private theorem sevenHalves_power : (7 / 2 : ℝ) ^ (-(17 / 12) : ℝ) ≤ (sevenHalvesQ : ℝ) := by
  apply neg_power (by norm_num) (by norm_num [sevenHalvesQ, powerSevenHalves, Mesh.powerUnit])
  have hh : (((2 / 7 : ℚ) ^ 17 : ℚ) : ℝ) ≤ ((sevenHalvesQ ^ 12 : ℚ) : ℝ) :=
    Rat.cast_le.mpr power_seven_halves_check
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, one_div_div] using hh

private theorem grid_end_440 : gridReal 440 = 7 / 2 := by
  have he : Nat.mod 440 32 = 24 := by decide
  norm_num [gridReal, gridQ, gridNumber, he]

private theorem grid_bounds_440 (k : ℕ) (hk : k ≤ 440) : 1 / 4096 ≤ gridReal k ∧ gridReal k ≤ 7 / 2 := by
  have h1 := (grid_real_bounds k (by omega)).1
  have hcheck : ∀ i : Fin 441, gridQ i ≤ 7 / 2 := by decide +kernel
  have h2 : gridReal k ≤ 7 / 2 := by
    have hh : ((gridQ k : ℚ) : ℝ) ≤ ((7 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr (hcheck ⟨k, by omega⟩)
    simpa only [gridReal, Rat.cast_div, Rat.cast_ofNat] using hh
  exact ⟨h1, h2⟩

private theorem split_grid_440 {F : ℝ → ℝ} (h : IntegrableOn F (Ioo 0 (7 / 2))) :
    (∫ x in Ioo (0 : ℝ) (7 / 2), F x) = (∫ x in Ioo (0 : ℝ) (1 / 4096), F x) +
      ∑ k ∈ Finset.range 440, ∫ x in Ioo (gridReal k) (gridReal (k + 1)), F x := by
  have zeroW : (0 : ℝ) ≤ 7 / 2 := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zeroW).mpr h
  have sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 7 / 2) :
      IntervalIntegrable F volume s t := by
    apply hi.mono_set
    rw [uIcc_of_le zeroW, uIcc_of_le hst]
    exact Icc_subset_Icc hs ht
  have inc (k : ℕ) (hk : k < 440) : gridReal k ≤ gridReal (k + 1) := by
    have hb := (grid_bounds_440 k hk.le).1
    rw [grid_real_step k (by omega)]
    nlinarith only [mul_nonneg (show 0 ≤ gridReal k by linarith) (ratio_pos k).le]
  have hcell (k : ℕ) (hk : k < 440) : IntervalIntegrable F volume (gridReal k) (gridReal (k + 1)) :=
    sub (le_trans (by norm_num) (grid_bounds_440 k hk.le).1) (inc k hk) (grid_bounds_440 _ hk).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  have eqn (k : ℕ) (hk : k ∈ Finset.range 440) : (∫ x in gridReal k..gridReal (k + 1), F x) =
      ∫ x in Ioo (gridReal k) (gridReal (k + 1)), F x := by
    rw [intervalIntegral.integral_of_le (inc _ (Finset.mem_range.mp hk)), integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl eqn, grid_ends.1, grid_end_440] at hsum
  rw [hsum, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zeroW,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4096)]
  exact (intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by norm_num) (by norm_num))
    (sub (by norm_num) (by norm_num) le_rfl)).symm

private theorem total_loss29 (l h : ℝ) (hh : 0 ≤ h) (h5 : h ≤ 5) :
    innerLoss29 31 h + outerLoss29 31 l h ≤
      (203 / 100) * h ^ 2 * (2 * (963 / 1000)) * (23 / 40000) +
        (203 / 100) * (963 / 1000) * (h - l) ^ 2 * 12 / 8 := by
  have hop : nodeOp h ≤ 203 / 100 := op_bound hh h5
  have hcurv : ‖B2_29vec‖ ≤ 963 / 1000 := B2_29vec_bound.trans (by norm_num)
  have hx := hatLoss_cap
  have hj := rx_cap
  have hhat := hatLoss_nonneg 31
  have hmin : min (2 * ‖B2_29vec‖) (variationNumber29 * Real.sqrt h) ≤ 2 * (963 / 1000) :=
    (min_le_left ..).trans (by gcongr)
  have hmin0 : 0 ≤ min (2 * ‖B2_29vec‖) (variationNumber29 * Real.sqrt h) := by
    have hv : 0 ≤ variationNumber29 := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    positivity
  have hj0 : 0 ≤ hatSum 31 rxTerm := hatSum_nonneg _ (fun _ ↦ by unfold rxTerm; positivity)
  apply add_le_add
  · unfold innerLoss29
    gcongr
  · have heq : (fun j ↦ 1 + (nodeFrac 31 j) ^ 2 + (1 + nodeFrac 31 j) ^ 2) = rxTerm := by
      funext j
      norm_num [nodeFrac, rxTerm]
    unfold outerLoss29
    rw [heq]
    rw [show (203 / 100 : ℝ) * (963 / 1000) * (h - l) ^ 2 * 12 / 8 =
      (203 / 100) * (963 / 1000) * (h - l) ^ 2 / 8 * 12 by ring]
    gcongr

private theorem err29_cast (l h : ℚ) : (errQ29 l h : ℝ) =
    (203 / 100) * (h : ℝ) ^ 2 * (2 * (963 / 1000)) * (23 / 40000) +
      (203 / 100) * (963 / 1000) * ((h : ℝ) - (l : ℝ)) ^ 2 * 12 / 8 := by
  unfold errQ29
  push_cast
  rfl

private theorem row29_short_cast (k : ℕ) (hk : k < 192) : (rowQ29 k : ℝ) =
    (powerQ k : ℝ) * ratioReal k * (1 + ratioReal k / 3) * (tickQ (shortTick29 k) : ℝ) := by
  simp only [rowQ29, ite_eq_left hk, ratioReal]
  push_cast
  rfl

private theorem row29_long_cast (k : ℕ) (hk : 192 ≤ k) : (rowQ29 k : ℝ) =
    (powerQ k : ℝ) * ratioReal k * (outerLeft (5 / 3) (ratioReal k) *
        ((tickQ (leftTick29 k) : ℝ) + (errQ29 (gridQ k) (gridQ (k + 1)) : ℝ)) +
      outerRight (5 / 3) (ratioReal k) *
        ((tickQ (rightTick29 k) : ℝ) + (errQ29 (gridQ k) (gridQ (k + 1)) : ℝ))) := by
  simp only [rowQ29, ite_eq_right (by omega : ¬ k < 192), ratioReal,
    Rat.cast_add, Rat.cast_mul, leftWeight_cast, rightWeight_cast]

private theorem cell_bound29 (ht : EndpointBounds29) (k : ℕ) (hk : k < 440) :
    (∫ s in Ioo (gridReal k) (gridReal k * (1 + ratioReal k)), outerField twoInner29 s) ≤
      (rowQ29 k : ℝ) := by
  let l := gridReal k
  let h := gridReal (k + 1)
  let r := ratioReal k
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) (grid_real_bounds _ (by omega)).1
  have hh : 0 < h := lt_of_lt_of_le (by norm_num) (grid_real_bounds _ (by omega)).1
  have hr : 0 < r := ratio_pos k
  have h5 : h ≤ 5 := (grid_real_bounds _ (by omega)).2
  have hs : l * (1 + r) = h := (grid_real_step k (by omega)).symm
  by_cases hshort : k < 192
  · have H := twoOuter29_short hl hr.le
    rw [hs] at H
    change (∫ s in Ioo l (l * (1 + r)), outerField twoInner29 s) ≤ _
    rw [hs, row29_short_cast k hshort]
    apply H.trans
    change l ^ (7 / 12 : ℝ) * r * (1 + r / 3) * nodeSize l h B2_29vec ≤
      (powerQ k : ℝ) * r * (1 + r / 3) * _
    have hA := short_power k hshort
    have hB := ht.short k hshort
    have hn := nodeSize_nonneg l h B2_29vec
    have hp := powQ_pos k
    gcongr
  · have hlong : 192 ≤ k := by omega
    have H := twoOuter29_cell 31 hl hr
    dsimp only at H
    rw [hs] at H
    change (∫ s in Ioo l (l * (1 + r)), outerField twoInner29 s) ≤ _
    rw [hs, row29_long_cast k hlong]
    apply H.trans
    let e := innerLoss29 31 h + outerLoss29 31 l h
    let L := outerLeft (5 / 3) r
    let R := outerRight (5 / 3) r
    have hL : 0 ≤ L := outerLeft_nonneg (by norm_num) hr.le
    have hR : 0 ≤ R := outerRight_nonneg (by norm_num) hr.le
    have he : 0 ≤ e := add_nonneg (innerLoss29_nonneg _ _) (outerLoss29_nonneg _ _ _)
    have hlp := long_power k hlong (by omega)
    have hle := ht.left k hlong hk
    have hre := ht.right k hlong hk
    have hee : e ≤ (errQ29 (gridQ k) (gridQ (k + 1)) : ℝ) := by
      rw [err29_cast]
      exact total_loss29 l h hh.le h5
    have hn : 0 ≤ L * (innerNodes29 31 l h l + e) + R * (innerNodes29 31 l h h + e) := by
      exact add_nonneg (mul_nonneg hL (add_nonneg (innerNodes29_nonneg ..) he))
        (mul_nonneg hR (add_nonneg (innerNodes29_nonneg ..) he))
    change l ^ (-(17 / 12) : ℝ) * r * (L * (innerNodes29 31 l h l + e) + R * (innerNodes29 31 l h h + e)) ≤
      (powerQ k : ℝ) * r * (L * ((tickQ (leftTick29 k) : ℝ) + _) + R * ((tickQ (rightTick29 k) : ℝ) + _))
    apply mul_le_mul (mul_le_mul_of_nonneg_right hlp hr.le) _ hn (mul_nonneg (powQ_pos _) hr.le)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hle hee) hL)
      (mul_le_mul_of_nonneg_left (add_le_add hre hee) hR)

private theorem two_integral_bound29 (ht : EndpointBounds29) :
    (∫ s in Ioo (0 : ℝ) (7 / 2), outerField twoInner29 s) ≤
      ((tailQ29 + (gridTotalTicks29 : ℚ) / costUnit : ℚ) : ℝ) := by
  have hcost : (∑ k ∈ Finset.range 440, (costQ29 k : ℝ)) =
      (((gridTotalTicks29 : ℚ) / costUnit : ℚ) : ℝ) := by
    unfold costQ29
    push_cast
    rw [← Finset.sum_div, ← Nat.cast_sum, tick_sum29]
  rw [Rat.cast_add, ← hcost, split_grid_440 (F := outerField twoInner29) lastField29_integrable]
  apply add_le_add
  · convert twoOuter29_tail using 1
    unfold tailQ29
    push_cast
    ring
  · apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [grid_real_step k (by omega)]
    exact (cell_bound29 ht k hk').trans (Rat.cast_le.mpr (row_check29 ⟨k, hk'⟩))

private theorem none_bound29 (ht : EndpointBounds29) :
    spectralNone29 ≤ spectrumConstant29 * ((sevenHalvesQ * tickQ noneTick29 : ℚ) : ℝ) := by
  unfold spectralNone29 weightBound29
  rw [spectralSize_gauge _ B29_bounded B29_memLp, Rat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul sevenHalves_power ht.none (nodeSize_nonneg ..)
      (le_trans (Real.rpow_nonneg (by norm_num) _) sevenHalves_power))
    spectrumConstant29_pos.le

private theorem one_bound29 (ht : EndpointBounds29) :
    spectralOne29 ≤ spectrumConstant29 * ((sevenHalvesQ * (tickQ oneTick29 + oneErrQ29) : ℚ) : ℝ) := by
  unfold spectralOne29
  rw [Rat.cast_mul, Rat.cast_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ spectrumConstant29_pos.le
  have hmesh := spectralOne29_mesh 31
  have hop : nodeOp (7 / 2) ≤ 203 / 100 := op_bound (by norm_num) (by norm_num)
  have hB : ‖B2_29vec‖ ≤ 963 / 1000 := B2_29vec_bound.trans (by norm_num)
  have hh := hatLoss_cap
  have hx := hatLoss_nonneg 31
  have he : nodeOp (7 / 2) * (7 / 2) ^ 2 * ‖B2_29vec‖ * hatLoss 31 ≤ (oneErrQ29 : ℝ) := by
    unfold oneErrQ29
    push_cast
    have ho : 0 ≤ nodeOp (7 / 2) := Real.sqrt_nonneg _
    gcongr
    norm_num
  have h1 : (∫ x in Ioo (0 : ℝ) (7 / 2), spectralSize (7 / 2) (stepDiff x B29) / x) ≤
      (tickQ oneTick29 : ℝ) + (oneErrQ29 : ℝ) :=
    hmesh.trans (add_le_add ht.one he)
  have hnn : 0 ≤ ∫ x in Ioo (0 : ℝ) (7 / 2), spectralSize (7 / 2) (stepDiff x B29) / x :=
    integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun x hx ↦ div_nonneg (spectralSize_nonneg _ _) hx.1.le))
  exact mul_le_mul sevenHalves_power h1 hnn
    ((Real.rpow_nonneg (by norm_num) _).trans sevenHalves_power)

private theorem two_bound29 (ht : EndpointBounds29) :
    spectralTwo29 ≤ spectrumConstant29 * ((tailQ29 + (gridTotalTicks29 : ℚ) / costUnit : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (two_integral_bound29 ht) spectrumConstant29_pos.le

theorem spectrum_budget29 (ht : EndpointBounds29) :
    spectralNone29 + spectralOne29 + spectralTwo29 ≤ (globalQ29 : ℝ) := by
  let a := sevenHalvesQ * tickQ noneTick29
  let b := sevenHalvesQ * (tickQ oneTick29 + oneErrQ29)
  let c := tailQ29 + (gridTotalTicks29 : ℚ) / costUnit
  have hc : 0 ≤ ((a + b + c : ℚ) : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  calc
    _ ≤ spectrumConstant29 * (a : ℝ) + spectrumConstant29 * (b : ℝ) + spectrumConstant29 * (c : ℝ) := by
      exact add_le_add (add_le_add (none_bound29 ht) (one_bound29 ht)) (two_bound29 ht)
    _ = spectrumConstant29 * ((a + b + c : ℚ) : ℝ) := by push_cast; ring
    _ ≤ (930 / 10000 : ℝ) * ((a + b + c : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_right spectrum_constant29_upper hc
    _ = (globalQ29 : ℝ) := by
      dsimp only [a, b, c, globalQ29]
      push_cast
      ring

theorem variation_checked29 (ht : EndpointBounds29) :
    ∑' k, variation 1 g29 k ≤ (globalQ29 : ℝ) :=
  variation29_le_spectrum.trans (spectrum_budget29 ht)

theorem variation_receipt29 (ht : EndpointBounds29) :
    2 * (∑' k, variation 1 g29 k) < (997414938 / 1000000000 : ℝ) := by
  have h := variation_checked29 ht
  have hq : (((2 * globalQ29) : ℚ) : ℝ) < ((997414938 / 1000000000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr global_margin29
  push_cast at hq
  linarith only [h, hq]

end WideSpline29

end
end
