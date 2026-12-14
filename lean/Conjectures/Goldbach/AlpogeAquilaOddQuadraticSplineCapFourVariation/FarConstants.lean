import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FarMeasure
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NearMoment
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ConstantValues

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

theorem pos_square_power {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x^a)^2 = x^(2*a) := by
  rw [← Real.rpow_natCast (x^a) 2,← Real.rpow_mul hx]
  congr 1
  ring

theorem hard_square_far {c x : ℝ} (hc : 0 < c) (hx : 6*c ≤ x) :
    (hardDensity c (3/4) x)^2 ≤ (3/2)*(normalizer (3/4))^2*c^(-(3/2):ℝ)*x^(-(1/2):ℝ) := by
  let a : ℝ := 3/4
  have hpx : 0 < x := by linarith
  have hxmc : 0 < x-c := by linarith
  have hr := (hardDensity_local (a := a) (by norm_num [a]) hc (by linarith : 3*c ≤ x)).2
  have hp0 : 0 ≤ principal a c x := by unfold principal; positivity
  have hM : 0 ≤ normalizer a := (normalizer_pos (by norm_num [a])).le
  have hrem : (1-c/x)^a ≤ 1 := Real.rpow_le_one (by
    have hh : c/x ≤ 1 := (div_le_one hpx).mpr (by linarith)
    linarith) (by linarith [div_nonneg hc.le hpx.le]) (by norm_num [a])
  have hco : normalizer a*principal a c x*(1-c/x)^a ≤ normalizer a*principal a c x :=
    mul_le_of_le_one_right (mul_nonneg hM hp0) hrem
  have htop := hr.trans (mul_le_mul_of_nonneg_right hco (Real.exp_pos _).le)
  have hsq := (sq_le_sq₀ (hardDensity_nonneg hc (by norm_num [a]) x)
    (mul_nonneg (mul_nonneg hM hp0) (Real.exp_pos _).le)).mpr htop
  have he : 2*(rate a*c/(x-c)) ≤ 3/10 := by
    have hr' : rate a = 3/4 := by norm_num [rate,a]
    rw [hr']
    field_simp [hxmc.ne']
    linarith
  have he' : (Real.exp (rate a*c/(x-c)))^2 ≤ 3/2 := by
    rw [sq,← Real.exp_add,← two_mul]
    apply (Real.exp_le_exp.mpr he).trans
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)).trans
    norm_num
  rw [mul_pow] at hsq
  have hm := hsq.trans (mul_le_mul_of_nonneg_left he' (sq_nonneg _))
  calc
    _ ≤ (normalizer a * principal a c x)^2*(3/2) := hm
    _ = _ := by
      simp only [principal,mul_pow,pos_square_power hc.le,pos_square_power hpx.le]
      norm_num [a]
      ring

theorem clip_square_bound {R c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) (hR : R ≤ 1) :
    fullSq (clipHard R c (3/4)) ≤ (27/8)/c+3*(normalizer (3/4))^2*c^(-(3/2):ℝ) := by
  let U := hardDensity c (3/4)
  let C := (3/2)*(normalizer (3/4))^2*c^(-(3/2):ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h6 : 0 ≤ 6*c := by linarith
  have h6' : 6*c ≤ 1 := by linarith
  have hb : boundedField U :=
    ⟨hardDensity_measurable _ _,(3/4)/c,fun x ↦ by
      rw [abs_of_nonneg (hardDensity_nonneg hc (by norm_num) x)]
      exact hardDensity_uniform hc (by norm_num) (by norm_num) x⟩
  have hS := hb.squared
  have hsi : IntegrableOn (fun x ↦ U x^2) (Icc 0 1) := hS.integrable _
  have he : fullSq (clipHard R c (3/4)) = ∫ x in Icc 0 R, U x^2 := by
    rw [fullSq,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ Icc 0 R <;> simp [clipHard,h,U]
  rw [he]
  calc
    _ ≤ ∫ x in Icc (0:ℝ) 1, U x^2 := setIntegral_mono_set hsi
      (ae_of_all _ (fun x ↦ sq_nonneg _)) (ae_of_all _ (fun x ↦ show x ∈ Icc (0:ℝ) R → x ∈ Icc (0:ℝ) 1 from
        fun hx ↦ ⟨hx.1,hx.2.trans hR⟩))
    _ = (∫ x in (0:ℝ)..6*c, U x^2)+(∫ x in 6*c..1, U x^2) := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_add_adjacent_intervals (hS.interval _ _) (hS.interval _ _)]
    _ ≤ (∫ _ : ℝ in 0..6*c, ((3/4)/c)^2)+(∫ x in 6*c..1, C*x^(-(1/2):ℝ)) := by
      apply add_le_add
      · apply intervalIntegral.integral_mono_on h6 (hS.interval _ _) intervalIntegrable_const
        intro x _
        exact (sq_le_sq₀ (hardDensity_nonneg hc (by norm_num) x) (by positivity)).mpr
          (hardDensity_uniform hc (by norm_num) (by norm_num) x)
      · apply intervalIntegral.integral_mono_on h6' (hS.interval _ _)
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
        intro x hx
        exact hard_square_far hc hx.1
    _ ≤ _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2)))]
      norm_num
      have hsmall : (6*c)*(((3:ℝ)/4)/c)^2 = (27/8)/c := by field_simp; ring
      have hxpow : 0 ≤ (6*c)^(1/2:ℝ) := Real.rpow_nonneg h6 _
      rw [hsmall]
      have hh := mul_nonneg hC hxpow
      dsimp [C] at hh ⊢
      nlinarith only [hh]

end AquilaSpline
