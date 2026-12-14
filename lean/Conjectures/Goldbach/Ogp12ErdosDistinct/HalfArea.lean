import Conjectures.Goldbach.Ogp12ErdosDistinct.Core

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open MeasureTheory
noncomputable section

def arcHeight (X t : ℝ) := Real.sqrt (X - t ^ 2)

lemma arcHeight_bounds (X t : ℝ) : 0 ≤ arcHeight X t ∧ arcHeight X t ≤ Real.sqrt X :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))⟩

theorem arcHeight_integral {X : ℝ} (hx : 0 ≤ X) :
    ∫ t in (0 : ℝ)..Real.sqrt X, arcHeight X t = Real.pi / 4 * X := by
  let R := Real.sqrt X
  have hR : R ^ 2 = X := Real.sq_sqrt hx
  have hcont : Continuous (arcHeight 1) := by unfold arcHeight; fun_prop
  have hsym := intervalIntegral.integral_comp_neg (arcHeight 1) (a := 0) (b := 1)
  simp only [arcHeight, neg_sq, neg_zero] at hsym
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
  unfold arcHeight at hs
  rw [integral_sqrt_one_sub_sq, ← hsym] at hs
  have he : (∫ t in (0 : ℝ)..1, arcHeight 1 t) = Real.pi / 4 := by
    unfold arcHeight; linarith
  have hscale (t : ℝ) : arcHeight X (R * t) = R * arcHeight 1 t := by
    unfold arcHeight
    rw [show X - (R * t) ^ 2 = R ^ 2 * (1 - t ^ 2) by linear_combination -hR,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg X)]
  have h := intervalIntegral.smul_integral_comp_mul_left (arcHeight X) (a := 0) (b := 1) R
  simp only [hscale, smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_const_mul, he] at h
  change (∫ t in (0 : ℝ)..R, arcHeight X t) = _
  rw [← h]; linear_combination Real.pi / 4 * hR

def arcProfile (X u : ℝ) := arcHeight X u / Real.log u

lemma arcHeight_zero {X u : ℝ} (hu : Real.sqrt X < u) : arcHeight X u = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  exact sub_nonpos.mpr (le_of_not_gt fun h => hu.not_ge (Real.le_sqrt_of_sq_le h.le))

lemma arcProfile_anti (X : ℝ) : AntitoneOn (arcProfile X) (Set.Ici 2) := by
  intro u hu v _ huv
  have hu' : 2 ≤ u := hu
  have hlog := Real.log_pos (show 1 < u by linarith)
  have hm := Real.log_le_log (show 0 < u by linarith) huv
  apply (div_le_div_of_nonneg_left (arcHeight_bounds X v).1 hlog hm).trans
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hlog.le

lemma arcProfile_int (X R : ℝ) : IntegrableOn (arcProfile X) (Set.Icc 2 R) :=
  ((arcProfile_anti X).mono Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc

lemma area_slice (X u : ℝ) (hu : 2 ≤ u) :
    (∫ v : ℝ, if 3 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 ≤ X then 1 / Real.log u else 0) =
      2 * arcProfile X u := by
  by_cases hx : u ^ 2 ≤ X
  · have he (v : ℝ) : (3 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 ≤ X) ↔
        v ∈ Set.Icc (-(arcHeight X u)) (arcHeight X u) := by
      rw [Set.mem_Icc, ← abs_le, arcHeight, Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hx), sq_abs]
      constructor
      · intro h; linarith [h.2]
      · intro h; constructor <;> nlinarith
    have hi (v : ℝ) : (if v ∈ Set.Icc (-(arcHeight X u)) (arcHeight X u) then
        1 / Real.log u else 0) = (Set.Icc (-(arcHeight X u)) (arcHeight X u)).indicator
        (fun _ => 1 / Real.log u) v := by
      by_cases h : v ∈ Set.Icc (-(arcHeight X u)) (arcHeight X u) <;> simp [h]
    simp_rw [he, hi]
    have ha := (arcHeight_bounds X u).1
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul, arcProfile]
    ring
  · have he (v : ℝ) : ¬ (3 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 ≤ X) := by
      intro h; exact hx (by nlinarith [h.2])
    simp [he, arcProfile, arcHeight, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))]

lemma area_eq (X R : ℝ) (hR : Real.sqrt X ≤ R) :
    area X = 2 * ∫ u in Set.Icc 2 R, arcProfile X u := by
  unfold area
  simp only [Nat.cast_one, one_mul]
  calc
    _ = ∫ u in Set.Ici (2 : ℝ), 2 * arcProfile X u :=
      setIntegral_congr_fun measurableSet_Ici fun u hu => area_slice X u hu
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        Set.Icc_subset_Ici_self ?_
      intro u hu
      have h : R < u := lt_of_not_ge fun h => hu.2 ⟨hu.1, h⟩
      rw [arcProfile, arcHeight_zero (hR.trans_lt h), zero_div]

lemma area_zero : area 0 = 0 := by
  rw [area_eq 0 0 (by simp), Set.Icc_eq_empty_of_lt (by norm_num), setIntegral_empty, mul_zero]

lemma height_integral_to {X R : ℝ} (hx : 0 ≤ X) (hR : Real.sqrt X ≤ R) :
    ∫ u in Set.Icc 0 R, arcHeight X u = Real.pi / 4 * X := by
  rw [← arcHeight_integral hx, intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Set.Icc_subset_Icc le_rfl hR) ?_
  exact fun u hu => arcHeight_zero (lt_of_not_ge fun h => hu.2 ⟨hu.1.1, h⟩)

lemma area_mono : Monotone area := by
  intro s t hst
  rw [area_eq s _ (Real.sqrt_le_sqrt hst), area_eq t _ le_rfl]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine setIntegral_mono_on (arcProfile_int _ _) (arcProfile_int _ _) measurableSet_Icc ?_
  intro u hu
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_right hst _))
    (Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) hu.1))

lemma area_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    area t - area s ≤ Real.pi * (t - s) := by
  let R := Real.sqrt t
  have hr : Real.sqrt s ≤ R := Real.sqrt_le_sqrt hst
  have ha (X : ℝ) : Continuous (arcHeight X) := by unfold arcHeight; fun_prop
  have hdiff (u : ℝ) : 0 ≤ arcHeight t u - arcHeight s u :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_right hst _))
  have hi : IntegrableOn (fun u => arcHeight t u - arcHeight s u) (Set.Icc 0 R) :=
    ((ha t).sub (ha s)).integrableOn_Icc
  have hsub : Set.Icc 2 R ⊆ Set.Icc 0 R := Set.Icc_subset_Icc (by norm_num) le_rfl
  rw [area_eq s R hr, area_eq t R le_rfl, ← mul_sub,
    ← integral_sub (arcProfile_int t R) (arcProfile_int s R)]
  calc
    _ ≤ 2 * (2 * ∫ u in Set.Icc 2 R, arcHeight t u - arcHeight s u) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((arcProfile_int t R).sub (arcProfile_int s R))
        ((hi.mono_set hsub).const_mul 2) measurableSet_Icc ?_
      intro u hu
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu.1
      have h1 : 1 ≤ 2 * Real.log u := by linarith [Real.log_two_gt_d9]
      simp only [arcProfile, ← sub_div]
      rw [div_le_iff₀ (by linarith : 0 < Real.log u)]
      linarith only [mul_le_mul_of_nonneg_left h1 (hdiff u)]
    _ ≤ 2 * (2 * ∫ u in Set.Icc 0 R, arcHeight t u - arcHeight s u) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
      exact setIntegral_mono_set hi (Filter.Eventually.of_forall hdiff)
        (Filter.Eventually.of_forall fun _ hu => hsub hu)
    _ = _ := by
      rw [integral_sub (ha t).integrableOn_Icc (ha s).integrableOn_Icc,
        height_integral_to (hs.trans hst) le_rfl, height_integral_to hs hr]
      ring

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
