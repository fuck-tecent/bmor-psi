import Conjectures.TriangleLogSaving.N04cV2.Sec5A

open Finset
noncomputable section
open Filter MeasureTheory TriangleLogSavingN04cV2
namespace TriangleLogSavingN04cV2

lemma T_main_pointwise {A B η' z : ℝ} (_hA0 : 0 < A) (_hab : A ≤ B) (hη' : 0 < η')
    (hz : z ∈ Set.Icc A B) :
    |(∫ y in A..B, 2 * η' * Real.sinc (η' * (y - z))) - 2 * Real.pi| ≤
      16 / (1 + η' * (z - A)) + 16 / (1 + η' * (B - z)) := by
  have hc_int : Continuous (fun y : ℝ => 2 * η' * Real.sinc (η' * (y - z))) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := A) (b := z) (c := B) hc_int.continuousOn.intervalIntegrable hc_int.continuousOn.intervalIntegrable
  have hL : ∫ y in A..z, 2 * η' * Real.sinc (η' * (y - z)) = 2 * ∫ u in (0 : ℝ)..(η' * (z - A)), Real.sinc u := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun t => 2 * η' * Real.sinc (η' * (-t))) z (a := A) (b := z)
    simp only [sub_self] at h1
    have h2 : (∫ y in A..z, 2 * η' * Real.sinc (η' * (y - z))) =
        ∫ y in A..z, 2 * η' * Real.sinc (η' * -(z - y)) := by
      refine intervalIntegral.integral_congr fun y _ => by ring_nf
    have h3 : (∫ x in (0 : ℝ)..(z - A), Real.sinc (η' * -x)) =
        ∫ x in (0 : ℝ)..(z - A), Real.sinc (η' * x) :=
      intervalIntegral.integral_congr fun x _ => by simp [mul_neg, Real.sinc_neg]
    rw [h2, h1, intervalIntegral.integral_const_mul, h3,
      intervalIntegral.integral_comp_mul_left (f := Real.sinc) hη'.ne']
    simp only [smul_eq_mul, mul_zero]
    field_simp [hη'.ne']
  have hR : ∫ y in z..B, 2 * η' * Real.sinc (η' * (y - z)) = 2 * ∫ u in (0 : ℝ)..(η' * (B - z)), Real.sinc u := by
    have h1 := intervalIntegral.integral_comp_sub_right (fun t => 2 * η' * Real.sinc (η' * t)) z (a := z) (b := B)
    simp only [sub_self] at h1
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := Real.sinc) hη'.ne']
    simp only [smul_eq_mul, mul_zero]
    field_simp [hη'.ne']
  rw [← hsplit, hL, hR]
  have hD1 := dirichlet_sinc_bound (show 0 ≤ η' * (z - A) by nlinarith [hz.1])
  have hD2 := dirichlet_sinc_bound (show 0 ≤ η' * (B - z) by nlinarith [hz.2])
  have heq : (2 * ∫ u in (0 : ℝ)..(η' * (z - A)), Real.sinc u) +
      (2 * ∫ u in (0 : ℝ)..(η' * (B - z)), Real.sinc u) - 2 * Real.pi =
      2 * ((∫ u in (0 : ℝ)..(η' * (z - A)), Real.sinc u) - Real.pi / 2) +
      2 * ((∫ u in (0 : ℝ)..(η' * (B - z)), Real.sinc u) - Real.pi / 2) := by ring
  rw [heq]
  have htri := abs_add_le (2 * ((∫ u in (0 : ℝ)..(η' * (z - A)), Real.sinc u) - Real.pi / 2))
    (2 * ((∫ u in (0 : ℝ)..(η' * (B - z)), Real.sinc u) - Real.pi / 2))
  rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two] at htri
  refine htri.trans ?_
  calc 2 * |(∫ u in (0 : ℝ)..(η' * (z - A)), Real.sinc u) - Real.pi / 2| +
        2 * |(∫ u in (0 : ℝ)..(η' * (B - z)), Real.sinc u) - Real.pi / 2|
      ≤ 2 * (8 / (1 + η' * (z - A))) + 2 * (8 / (1 + η' * (B - z))) :=
        (add_le_add (mul_le_mul_of_nonneg_left hD1 zero_le_two) (mul_le_mul_of_nonneg_left hD2 zero_le_two))
    _ = 16 / (1 + η' * (z - A)) + 16 / (1 + η' * (B - z)) := by ring

lemma T_diff_tail_log_part {A B p q z : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (ha : 100 ≤ A) (hbN : B ≤ N) (hl2 : 2 ≤ Real.log N)
    (hz : z ∈ Set.Icc A B) (hp : A ≤ p) (hlt : p < q) (hq : q ≤ B)
    (hside : q ≤ z - z / Real.log N ∨ z + z / Real.log N ≤ p) :
    ∫ y in p..q, (y * |y - z|)⁻¹ ≤ 3 * Real.log N / z := by
  have hNp : (0 : ℝ) < N := by positivity
  have hA0 : 0 < A := by linarith only [ha]
  have hz0 : 0 < z := hA0.trans_le hz.1
  have hl0 : 0 ≤ Real.log N := by linarith only [hl2]
  have hl_pos : 0 < Real.log N := by linarith only [hl2]
  have hr_pos : 0 < z / Real.log N := div_pos hz0 hl_pos
  have hsep : ∀ y ∈ Set.Icc p q, z / Real.log N ≤ |y - z| ∧ y ≠ z := fun y hy => by
    rcases hside with hL | hR
    · have hyz : y < z := hy.2.trans_lt (hL.trans_lt (sub_lt_self _ hr_pos))
      exact ⟨by rw [abs_of_neg (sub_neg.mpr hyz)]; linarith only [hy.2, hL], hyz.ne⟩
    · have hzy : z < y := (lt_add_of_pos_right z hr_pos).trans_le (hR.trans hy.1)
      exact ⟨by rw [abs_of_pos (sub_pos.mpr hzy)]; linarith only [hy.1, hR], hzy.ne'⟩
  have hlog_ratio (num den : ℝ) (hnum : 0 < num) (hnum_N : num ≤ N) (hden : z / Real.log N ≤ den) :
      Real.log (num / den) ≤ 2 * Real.log N := by
    have hden_pos : 0 < den := hr_pos.trans_le hden
    have hden_lo : 100 / Real.log N ≤ den := (div_le_div_of_nonneg_right (ha.trans hz.1) hl0).trans hden
    have hrat : num / den ≤ (N : ℝ) ^ 2 := by
      have h1 : num / den ≤ N / (100 / Real.log N) := div_le_div₀ hNp.le hnum_N (by positivity) hden_lo
      have hln : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hNp).trans (by linarith only [hNp])
      calc num / den ≤ N * Real.log N / 100 := by
            refine h1.trans_eq ?_; field_simp [hl_pos.ne']
        _ ≤ N * N / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hln hNp.le) zero_lt_one (by norm_num)
        _ = (N : ℝ) ^ 2 := by ring
    calc Real.log (num / den) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (div_pos hnum hden_pos) hrat
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  rcases hside with hL | hR
  · have hcongr_p : ∫ y in p..q, (y * |y - z|)⁻¹ = ∫ y in p..q, z⁻¹ * (y⁻¹ + (z - y)⁻¹) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hlt.le] at hy
      have hyz : y < z := hy.2.trans_lt (hL.trans_lt (sub_lt_self _ hr_pos))
      have hy0 : 0 < y := hA0.trans_le (hp.trans hy.1)
      rw [abs_of_neg (sub_neg.mpr hyz)]
      have hzy_ne : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
      calc (y * -(y - z))⁻¹ = (y * (z - y))⁻¹ := by ring_nf
        _ = z⁻¹ * (y⁻¹ + (z - y)⁻¹) := by field_simp [hy0.ne', hz0.ne', hzy_ne]; ring
    have hc_pf : ContinuousOn (fun y => z⁻¹ * (y⁻¹ + (z - y)⁻¹)) (Set.uIcc p q) := by
      rw [Set.uIcc_of_le hlt.le]
      refine continuousOn_const.mul (((continuousOn_id (s := Set.Icc p q)).inv₀ fun y hy =>
        (hA0.trans_le (hp.trans hy.1)).ne').add ((continuousOn_const.sub
        (continuousOn_id (s := Set.Icc p q))).inv₀ fun y hy => by
        dsimp; exact (sub_pos.mpr (hy.2.trans_lt (hL.trans_lt (sub_lt_self _ hr_pos)))).ne'))
    have hder : ∀ y ∈ Set.uIcc p q,
        HasDerivAt (fun t => z⁻¹ * (Real.log t - Real.log (z - t))) (z⁻¹ * (y⁻¹ + (z - y)⁻¹)) y :=
      fun y hy => by
        rw [Set.uIcc_of_le hlt.le] at hy
        have hy0 : 0 < y := hA0.trans_le (hp.trans hy.1)
        have hzy : 0 < z - y := by linarith only [hy.2, hL, hr_pos]
        have hd1 := (Real.hasDerivAt_log hy0.ne').sub (((hasDerivAt_id y).const_sub z).log hzy.ne')
        refine (hd1.const_mul z⁻¹).congr_deriv ?_
        simp only [id_eq]; field_simp [hz0.ne', hy0.ne', hzy.ne']; ring
    rw [hcongr_p, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc_pf.intervalIntegrable]
    have hp0 : 0 < p := hA0.trans_le hp
    have hq0 : 0 < q := hp0.trans hlt
    have hzp : 0 < z - p := by linarith only [hlt, hL, hr_pos]
    have hzq : 0 < z - q := by linarith only [hL, hr_pos]
    have heq : z⁻¹ * (Real.log q - Real.log (z - q)) - z⁻¹ * (Real.log p - Real.log (z - p)) =
        z⁻¹ * (Real.log (q / p) + Real.log ((z - p) / (z - q))) := by
      rw [Real.log_div hq0.ne' hp0.ne', Real.log_div hzp.ne' hzq.ne']; ring
    rw [heq]
    have hl_qp : Real.log (q / p) ≤ Real.log N :=
      Real.log_le_log (div_pos hq0 hp0) ((div_le_self hq0.le (by linarith only [hp, ha])).trans (hq.trans hbN))
    have hl_zz : Real.log ((z - p) / (z - q)) ≤ 2 * Real.log N :=
      hlog_ratio (z - p) (z - q) hzp (by linarith only [hz.2, hbN, hp0]) (by linarith only [hL])
    calc z⁻¹ * (Real.log (q / p) + Real.log ((z - p) / (z - q)))
        ≤ z⁻¹ * (Real.log N + 2 * Real.log N) := mul_le_mul_of_nonneg_left (by linarith only [hl_qp, hl_zz]) (by positivity)
      _ = 3 * Real.log N / z := by ring
  · have hi1 : IntervalIntegrable (fun y => (y * |y - z|)⁻¹) volume p q := by
      have hc : ContinuousOn (fun y => (y * |y - z|)⁻¹) (Set.Icc p q) :=
        ((continuousOn_id (s := Set.Icc p q)).mul
          ((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).abs).inv₀ fun y hy =>
          mul_ne_zero (hA0.trans_le (hp.trans hy.1)).ne' (abs_ne_zero.mpr (sub_ne_zero.mpr (hsep y hy).2))
      rw [← Set.uIcc_of_le hlt.le] at hc; exact hc.intervalIntegrable
    have hc2 : ContinuousOn (fun y => z⁻¹ * (y - z)⁻¹) (Set.uIcc p q) := by
      rw [Set.uIcc_of_le hlt.le]
      exact continuousOn_const.mul (((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).inv₀
        fun y hy => by dsimp; exact (sub_pos.mpr ((lt_add_of_pos_right z hr_pos).trans_le (hR.trans hy.1))).ne')
    have hle : ∫ y in p..q, (y * |y - z|)⁻¹ ≤ ∫ y in p..q, z⁻¹ * (y - z)⁻¹ := by
      refine intervalIntegral.integral_mono_on hlt.le hi1 hc2.intervalIntegrable fun y hy => ?_
      have hyz : 0 < y - z := by linarith only [hy.1, hR, hr_pos]
      have hyz_ge : z ≤ y := by linarith only [hyz]
      rw [abs_of_pos hyz]
      have h1 : (y * (y - z))⁻¹ ≤ (z * (y - z))⁻¹ := inv_anti₀ (mul_pos hz0 hyz)
        (mul_le_mul_of_nonneg_right hyz_ge hyz.le)
      refine h1.trans_eq ?_
      field_simp [hz0.ne', hyz.ne']
    have hder : ∀ y ∈ Set.uIcc p q, HasDerivAt (fun t => z⁻¹ * Real.log (t - z)) (z⁻¹ * (y - z)⁻¹) y :=
      fun y hy => by
        rw [Set.uIcc_of_le hlt.le] at hy
        have hyz : 0 < y - z := by linarith only [hy.1, hR, hr_pos]
        refine (((hasDerivAt_id y).sub_const z).log hyz.ne' |>.const_mul z⁻¹).congr_deriv ?_
        simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc2.intervalIntegrable] at hle
    have hpz : 0 < p - z := by linarith only [hR, hr_pos]
    have hqz : 0 < q - z := by linarith only [hpz, hlt]
    have heq : z⁻¹ * Real.log (q - z) - z⁻¹ * Real.log (p - z) = z⁻¹ * Real.log ((q - z) / (p - z)) := by
      rw [Real.log_div hqz.ne' hpz.ne']; ring
    rw [heq] at hle
    have hl_zz : Real.log ((q - z) / (p - z)) ≤ 2 * Real.log N :=
      hlog_ratio (q - z) (p - z) hqz (by linarith only [hq, hbN, hz0]) (by linarith only [hR])
    calc ∫ y in p..q, (y * |y - z|)⁻¹ ≤ z⁻¹ * Real.log ((q - z) / (p - z)) := hle
      _ ≤ z⁻¹ * (2 * Real.log N) := mul_le_mul_of_nonneg_left hl_zz (by positivity)
      _ ≤ 3 * Real.log N / z := by
          rw [show z⁻¹ * (2 * Real.log N) = 2 * Real.log N / z by ring]
          exact div_le_div_of_nonneg_right (by linarith only [hl0]) hz0.le

lemma T_diff_tail_bound {A B p q z η' : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (ha : 100 ≤ A) (hbN : B ≤ N) (hη' : 0 < η')
    (hz : z ∈ Set.Icc A B) (hp : A ≤ p) (hpq : p ≤ q) (hq : q ≤ B)
    (hside : q ≤ z - z / Real.log N ∨ z + z / Real.log N ≤ p) :
    |∫ y in p..q, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤
      10 * (Real.log N) ^ 2 / (z * η') := by
  have hNp : (0 : ℝ) < N := by positivity
  have hA0 : 0 < A := by linarith
  have hz0 : 0 < z := hA0.trans_le hz.1
  have hl2 : 2 ≤ Real.log N := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 : ℝ)]
    have h16 : (9 : ℝ) ≤ N := by exact_mod_cast (by omega : 9 ≤ N)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.le.trans h16)
  have hl0 : 0 ≤ Real.log N := by linarith
  have hl_pos : 0 < Real.log N := by linarith
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same, abs_zero]; positivity
  have hr_pos : 0 < z / Real.log N := div_pos hz0 hl_pos
  have hsep : ∀ y ∈ Set.Icc p q, z / Real.log N ≤ |y - z| ∧ y ≠ z := fun y hy => by
    rcases hside with hL | hR
    · have hyz : y < z := hy.2.trans_lt (hL.trans_lt (sub_lt_self _ hr_pos))
      exact ⟨by rw [abs_of_neg (sub_neg.mpr hyz)]; linarith [hy.2], hyz.ne⟩
    · have hzy : z < y := (lt_add_of_pos_right z hr_pos).trans_le (hR.trans hy.1)
      exact ⟨by rw [abs_of_pos (sub_pos.mpr hzy)]; linarith [hy.1], hzy.ne'⟩
  let u (y : ℝ) : ℝ := (znD y - znD z) / (y - z)
  let u' (y : ℝ) : ℝ := 1 / (2 * Real.pi * y) / (y - z) - (znD y - znD z) / (y - z) ^ 2
  let v (y : ℝ) : ℝ := -2 * Real.cos (η' * (y - z)) / η'
  let v' (y : ℝ) : ℝ := 2 * Real.sin (η' * (y - z))
  have hcongr : (∫ y in p..q, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) =
      ∫ y in p..q, u y * v' y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hpq] at hy
    have hyz : y - z ≠ 0 := sub_ne_zero.mpr (hsep y hy).2
    rw [Real.sinc_of_ne_zero (mul_ne_zero hη'.ne' hyz)]
    dsimp only [u, v']
    field_simp [hη'.ne', hyz]
  have hu : ∀ y ∈ Set.uIcc p q, HasDerivAt u (u' y) y := fun y hy => by
    rw [Set.uIcc_of_le hpq] at hy
    have hy0 : 0 < y := hA0.trans_le (hp.trans hy.1)
    have hyz : y - z ≠ 0 := sub_ne_zero.mpr (hsep y hy).2
    have hd_num : HasDerivAt (fun t => znD t - znD z) (1 / (2 * Real.pi * y)) y := by
      have hd1 := (((hasDerivAt_id y).div_const (2 * Real.pi)).log
        (div_ne_zero hy0.ne' (by positivity))).div_const (2 * Real.pi)
      refine (hd1.sub_const _).congr_deriv ?_
      simp only [id_eq]; field_simp [hy0.ne', Real.pi_ne_zero]
    have hd_den : HasDerivAt (fun t => t - z) 1 y := (hasDerivAt_id y).sub_const z
    have hd := hd_num.div hd_den hyz
    refine hd.congr_deriv ?_
    dsimp only [u']; field_simp [hyz]
  have hv : ∀ y ∈ Set.uIcc p q, HasDerivAt v (v' y) y := fun y _ => by
    have hd := (((hasDerivAt_id y).sub_const z).const_mul η').cos
    have hd2 := (hd.const_mul (-2 : ℝ)).div_const η'
    refine hd2.congr_deriv ?_
    simp only [id_eq, v']
    field_simp [hη'.ne']
  have hu'c : ContinuousOn u' (Set.uIcc p q) := by
    rw [Set.uIcc_of_le hpq]
    have hD_c : ContinuousOn znD (Set.Icc p q) := znD_continuousOn (hA0.trans_le hp) hpq
    have hc1 : ContinuousOn (fun y => 1 / (2 * Real.pi * y)) (Set.Icc p q) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_id (s := Set.Icc p q))) fun y hy =>
        mul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0) (hA0.trans_le (hp.trans hy.1)).ne'
    have hc2 : ContinuousOn (fun y => y - z) (Set.Icc p q) :=
      (continuousOn_id (s := Set.Icc p q)).sub continuousOn_const
    exact (hc1.div hc2 fun y hy => sub_ne_zero.mpr (hsep y hy).2).sub
      ((hD_c.sub continuousOn_const).div (hc2.pow 2) fun y hy =>
        pow_ne_zero 2 (sub_ne_zero.mpr (hsep y hy).2))
  have hv'c : ContinuousOn v' (Set.uIcc p q) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'c.intervalIntegrable hv'c.intervalIntegrable
  have hD_bd {y : ℝ} (hy : y ∈ Set.Icc A B) : 0 ≤ znD y ∧ znD y ≤ Real.log N / (2 * Real.pi) := by
    have hy0 : 0 < y := hA0.trans_le hy.1
    have h100 : 100 ≤ y := ha.trans hy.1
    have hD0 : 0 ≤ znD y := by
      unfold znD
      exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])) (by positivity)
    refine ⟨hD0, ?_⟩
    unfold znD
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Real.log_le_log (div_pos hy0 (by positivity))
      ((div_le_self hy0.le (by linarith [Real.pi_gt_three])).trans (hy.2.trans hbN))
  have hD_diff {y : ℝ} (hy : y ∈ Set.Icc p q) : |znD y - znD z| ≤ Real.log N / (2 * Real.pi) := by
    have h1 := hD_bd ⟨hp.trans hy.1, hy.2.trans hq⟩
    have h2 := hD_bd hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hD_diff' {y : ℝ} (hy : y ∈ Set.Icc p q) : |znD y - znD z| ≤ Real.log N :=
    (hD_diff hy).trans (div_le_self hl0 (by linarith [Real.pi_gt_three]))
  have hv_bd (y : ℝ) : |v y| ≤ 2 / η' := by
    dsimp only [v]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hη']
    exact div_le_div_of_nonneg_right (by linarith [Real.abs_cos_le_one (η' * (y - z))]) hη'.le
  have hu_bd {y : ℝ} (hy : y ∈ Set.Icc p q) : |u y| ≤ (Real.log N) ^ 2 / z := by
    dsimp only [u]
    rw [abs_div]
    calc |znD y - znD z| / |y - z| ≤ Real.log N / (z / Real.log N) :=
          div_le_div₀ hl0 (hD_diff' hy) hr_pos (hsep y hy).1
      _ = (Real.log N) ^ 2 / z := by field_simp [hz0.ne', hl_pos.ne']
  have hq_bd : |u q * v q| ≤ 2 * (Real.log N) ^ 2 / (z * η') := by
    rw [abs_mul]
    exact (mul_le_mul (hu_bd ⟨hlt.le, le_rfl⟩) (hv_bd q) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp_bd : |u p * v p| ≤ 2 * (Real.log N) ^ 2 / (z * η') := by
    rw [abs_mul]
    exact (mul_le_mul (hu_bd ⟨le_rfl, hlt.le⟩) (hv_bd p) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hinv_diff_int : ∫ y in p..q, ((y - z) ^ 2)⁻¹ ≤ Real.log N / z := by
    have hc_inv2 : ContinuousOn (fun y => ((y - z) ^ 2)⁻¹) (Set.uIcc p q) := by
      rw [Set.uIcc_of_le hpq]
      exact (((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).pow 2).inv₀ fun y hy =>
        pow_ne_zero 2 (sub_ne_zero.mpr (hsep y hy).2)
    have hder : ∀ y ∈ Set.uIcc p q, HasDerivAt (fun t => -(t - z)⁻¹) (((y - z) ^ 2)⁻¹) y := fun y hy => by
      rw [Set.uIcc_of_le hpq] at hy
      have hyz : y - z ≠ 0 := sub_ne_zero.mpr (hsep y hy).2
      exact (((hasDerivAt_id y).sub_const z).inv hyz).neg.congr_deriv (by simp only [id_eq]; field_simp [hyz])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc_inv2.intervalIntegrable]
    rcases hside with hL | hR
    · have hq0 : 0 < z - q := by linarith [hr_pos]
      have hp0 : 0 < z - p := by linarith [hr_pos, hlt]
      have h1 : -(q - z)⁻¹ - -(p - z)⁻¹ = (z - q)⁻¹ - (z - p)⁻¹ := by
        rw [show q - z = -(z - q) by ring, show p - z = -(z - p) by ring, inv_neg, inv_neg]; ring
      rw [h1]
      calc (z - q)⁻¹ - (z - p)⁻¹ ≤ (z - q)⁻¹ := by linarith [inv_pos.mpr hp0]
        _ ≤ (z / Real.log N)⁻¹ := inv_anti₀ hr_pos (by linarith)
        _ = Real.log N / z := by field_simp [hz0.ne', hl_pos.ne']
    · have hp0 : 0 < p - z := by linarith [hr_pos]
      have hq0 : 0 < q - z := by linarith [hr_pos, hlt]
      have h1 : -(q - z)⁻¹ - -(p - z)⁻¹ = (p - z)⁻¹ - (q - z)⁻¹ := by ring
      rw [h1]
      calc (p - z)⁻¹ - (q - z)⁻¹ ≤ (p - z)⁻¹ := by linarith [inv_pos.mpr hq0]
        _ ≤ (z / Real.log N)⁻¹ := inv_anti₀ hr_pos (by linarith)
        _ = Real.log N / z := by field_simp [hz0.ne', hl_pos.ne']
  have hlog_part_int : ∫ y in p..q, (y * |y - z|)⁻¹ ≤ 3 * Real.log N / z :=
    T_diff_tail_log_part hN16 ha hbN hl2 hz hp hlt hq hside
  have hI_bd : |∫ y in p..q, u' y * v y| ≤ 6 * (Real.log N) ^ 2 / (z * η') := by
    have hvc : ContinuousOn v (Set.uIcc p q) :=
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).div_const η').continuousOn
    have hi_abs : IntervalIntegrable (fun y => |u' y * v y|) volume p q :=
      ((hu'c.mul hvc).abs).intervalIntegrable
    have hi_maj : IntervalIntegrable (fun y => (2 / η') * ((y * |y - z|)⁻¹ + Real.log N * ((y - z) ^ 2)⁻¹))
        volume p q := by
      have hc : ContinuousOn (fun y => (2 / η') * ((y * |y - z|)⁻¹ + Real.log N * ((y - z) ^ 2)⁻¹)) (Set.Icc p q) :=
        continuousOn_const.mul ((((continuousOn_id (s := Set.Icc p q)).mul
          ((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).abs).inv₀ fun y hy =>
            mul_ne_zero (hA0.trans_le (hp.trans hy.1)).ne' (abs_ne_zero.mpr (sub_ne_zero.mpr (hsep y hy).2))).add
          (continuousOn_const.mul ((((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).pow 2).inv₀
            fun y hy => pow_ne_zero 2 (sub_ne_zero.mpr (hsep y hy).2))))
      rw [← Set.uIcc_of_le hlt.le] at hc; exact hc.intervalIntegrable
    have hnorm_le : |∫ y in p..q, u' y * v y| ≤ ∫ y in p..q, |u' y * v y| := by
      have h0 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun y => u' y * v y) hlt.le
      simp only [Real.norm_eq_abs] at h0
      exact h0
    have hm_mono : ∫ y in p..q, |u' y * v y| ≤
        ∫ y in p..q, (2 / η') * ((y * |y - z|)⁻¹ + Real.log N * ((y - z) ^ 2)⁻¹) :=
      intervalIntegral.integral_mono_on hlt.le hi_abs hi_maj fun y hy => by
        have hy0 : 0 < y := hA0.trans_le (hp.trans hy.1)
        have hyz : |y - z| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hsep y hy).2)
        have ht1 : |1 / (2 * Real.pi * y) / (y - z)| ≤ (y * |y - z|)⁻¹ := by
          rw [abs_div, abs_div, abs_one, abs_of_pos (by positivity : 0 < 2 * Real.pi * y)]
          calc 1 / (2 * Real.pi * y) / |y - z| = (2 * Real.pi * y * |y - z|)⁻¹ := by ring
            _ ≤ (y * |y - z|)⁻¹ := inv_anti₀ (mul_pos hy0 (abs_pos.mpr (sub_ne_zero.mpr (hsep y hy).2)))
                (mul_le_mul_of_nonneg_right
                  (le_mul_of_one_le_left hy0.le (by linarith only [Real.pi_gt_three])) (abs_nonneg _))
        have ht2 : |(znD y - znD z) / (y - z) ^ 2| ≤ Real.log N * ((y - z) ^ 2)⁻¹ := by
          rw [abs_div, abs_of_nonneg (a := (y - z) ^ 2) (sq_nonneg _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hD_diff' hy) (inv_nonneg.mpr (sq_nonneg _))
        have hu'y : |u' y| ≤ (y * |y - z|)⁻¹ + Real.log N * ((y - z) ^ 2)⁻¹ :=
          (abs_sub _ _).trans (add_le_add ht1 ht2)
        rw [abs_mul]
        exact (mul_le_mul hu'y (hv_bd y) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have hm := hnorm_le.trans hm_mono
    have hc1 : IntervalIntegrable (fun y => (y * |y - z|)⁻¹) volume p q := by
      have hc : ContinuousOn (fun y => (y * |y - z|)⁻¹) (Set.Icc p q) :=
        ((continuousOn_id (s := Set.Icc p q)).mul
          ((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).abs).inv₀ fun y hy =>
          mul_ne_zero (hA0.trans_le (hp.trans hy.1)).ne' (abs_ne_zero.mpr (sub_ne_zero.mpr (hsep y hy).2))
      rw [← Set.uIcc_of_le hlt.le] at hc; exact hc.intervalIntegrable
    have hc2 : IntervalIntegrable (fun y => Real.log N * ((y - z) ^ 2)⁻¹) volume p q := by
      have hc : ContinuousOn (fun y => Real.log N * ((y - z) ^ 2)⁻¹) (Set.Icc p q) :=
        continuousOn_const.mul ((((continuousOn_id (s := Set.Icc p q)).sub continuousOn_const).pow 2).inv₀
          fun y hy => pow_ne_zero 2 (sub_ne_zero.mpr (hsep y hy).2))
      rw [← Set.uIcc_of_le hlt.le] at hc; exact hc.intervalIntegrable
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const_mul] at hm
    have hsum_bd : (∫ y in p..q, (y * |y - z|)⁻¹) + Real.log N * ∫ y in p..q, ((y - z) ^ 2)⁻¹ ≤
        3 * (Real.log N) ^ 2 / z := by
      have h1 : 3 * Real.log N / z + Real.log N * (Real.log N / z) ≤ 3 * (Real.log N) ^ 2 / z := by
        have h3 : 3 * Real.log N ≤ 2 * (Real.log N) ^ 2 := by nlinarith only [hl2]
        rw [show Real.log N * (Real.log N / z) = (Real.log N) ^ 2 / z by ring,
          show 3 * Real.log N / z + (Real.log N) ^ 2 / z = (3 * Real.log N + (Real.log N) ^ 2) / z by ring]
        exact div_le_div_of_nonneg_right (by linarith only [h3]) hz0.le
      exact (add_le_add hlog_part_int (mul_le_mul_of_nonneg_left hinv_diff_int hl0)).trans h1
    refine hm.trans ?_
    calc 2 / η' * ((∫ y in p..q, (y * |y - z|)⁻¹) + Real.log N * ∫ y in p..q, ((y - z) ^ 2)⁻¹)
        ≤ 2 / η' * (3 * (Real.log N) ^ 2 / z) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 6 * (Real.log N) ^ 2 / (z * η') := by ring
  rw [hcongr, hibp]
  have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hq_bd hp_bd)) hI_bd)
  exact htri.trans_eq (by ring)

lemma T_diff_pointwise {A B z η' : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (ha : 100 ≤ A) (hab : A ≤ B) (hbN : B ≤ N) (hη' : 0 < η')
    (hz : z ∈ Set.Icc A B) :
    |∫ y in A..B, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤
      2 / Real.log N + 20 * (Real.log N) ^ 2 / (z * η') := by
  have hA0 : 0 < A := by linarith
  have hz0 : 0 < z := hA0.trans_le hz.1
  have hl2 : 2 ≤ Real.log N := by
    have he2 : Real.exp 2 < 9 := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 : ℝ)]
    have h16 : (9 : ℝ) ≤ N := by exact_mod_cast (by omega : 9 ≤ N)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.le.trans h16)
  have hl_pos : 0 < Real.log N := by linarith
  let r := z / Real.log N
  let a_z := max A (z - r)
  let b_z := min B (z + r)
  have hr_pos : 0 < r := div_pos hz0 hl_pos
  have hr_le : r ≤ z / 2 := div_le_div_of_nonneg_left hz0.le zero_lt_two hl2
  have ha_ge : A ≤ a_z := le_max_left _ _
  have ha_le_z : a_z ≤ z := max_le hz.1 (by linarith)
  have hz_le_b : z ≤ b_z := le_min hz.2 (by linarith)
  have hb_le : b_z ≤ B := min_le_left _ _
  have hD_c : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA0 hab
  have hc_int : ContinuousOn (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) (Set.Icc A B) :=
    (hD_c.sub continuousOn_const).mul (continuous_const.mul (Real.continuous_sinc.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  have hsplit : (∫ y in A..B, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) =
      (∫ y in A..a_z, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) +
      (∫ y in a_z..b_z, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) +
      (∫ y in b_z..B, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) := by
    have i1 : IntervalIntegrable (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) volume A a_z :=
      (hc_int.mono (by rw [Set.uIcc_of_le ha_ge]; exact Set.Icc_subset_Icc_right (ha_le_z.trans (hz_le_b.trans hb_le)))).intervalIntegrable
    have i2 : IntervalIntegrable (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) volume a_z b_z :=
      (hc_int.mono (by rw [Set.uIcc_of_le (ha_le_z.trans hz_le_b)]; exact Set.Icc_subset_Icc ha_ge hb_le)).intervalIntegrable
    have i3 : IntervalIntegrable (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) volume b_z B :=
      (hc_int.mono (by rw [Set.uIcc_of_le hb_le]; exact Set.Icc_subset_Icc_left (ha_ge.trans (ha_le_z.trans hz_le_b)))).intervalIntegrable
    have i12 : IntervalIntegrable (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) volume A b_z :=
      (hc_int.mono (by rw [Set.uIcc_of_le (ha_ge.trans (ha_le_z.trans hz_le_b))]; exact Set.Icc_subset_Icc_right hb_le)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals i12 i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hL : |∫ y in A..a_z, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤
      10 * (Real.log N) ^ 2 / (z * η') := by
    rcases ha_ge.eq_or_lt with h_eq | h_lt
    · rw [h_eq, intervalIntegral.integral_same, abs_zero]; positivity
    · have ha_eq : a_z = z - r := max_eq_right (by
        by_contra! h; have he : a_z = A := max_eq_left h.le; linarith)
      exact T_diff_tail_bound hN16 ha hbN hη' hz le_rfl ha_ge (ha_le_z.trans hz.2)
        (Or.inl ha_eq.le)
  have hR : |∫ y in b_z..B, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤
      10 * (Real.log N) ^ 2 / (z * η') := by
    rcases hb_le.eq_or_lt with h_eq | h_lt
    · rw [h_eq, intervalIntegral.integral_same, abs_zero]; positivity
    · have hb_eq : b_z = z + r := min_eq_right (by
        by_contra! h; have he : b_z = B := min_eq_left h.le; linarith)
      exact T_diff_tail_bound hN16 ha hbN hη' hz (hz.1.trans hz_le_b) hb_le le_rfl
        (Or.inr hb_eq.ge)
  have hM : |∫ y in a_z..b_z, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤ 2 / Real.log N := by
    have hab' : a_z ≤ b_z := ha_le_z.trans hz_le_b
    have hi_m : IntervalIntegrable (fun y => |(znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))|) volume a_z b_z := by
      have hc : ContinuousOn (fun y => |(znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))|) (Set.uIcc a_z b_z) := by
        rw [Set.uIcc_of_le hab']
        exact (hc_int.mono (Set.Icc_subset_Icc ha_ge hb_le)).abs
      exact hc.intervalIntegrable
    have hnorm_le : |∫ y in a_z..b_z, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤
        ∫ y in a_z..b_z, |(znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| := by
      have h0 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) hab'
      simp only [Real.norm_eq_abs] at h0
      exact h0
    have hC_int : IntervalIntegrable (fun _ : ℝ => (1 / z : ℝ)) volume a_z b_z := intervalIntegrable_const
    have h_mono : ∫ y in a_z..b_z, |(znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))| ≤
        ∫ _ in a_z..b_z, (1 / z : ℝ) :=
      intervalIntegral.integral_mono_on hab' hi_m hC_int fun y hy => by
      rcases eq_or_ne y z with rfl | hyz
      · simp; positivity
      · have hy_lo : z / 2 ≤ y := by
          have : z - r ≤ a_z := le_max_right _ _
          linarith [hy.1, hr_le]
        have hy_hi : y ≤ 3 * z / 2 := by
          have : b_z ≤ z + r := min_le_right _ _
          linarith [hy.2, hr_le]
        have hy0 : 0 < y := by linarith
        have hw1 : 1 / 2 ≤ y / z := (le_div_iff₀ hz0).mpr (by linarith)
        have hw2 : y / z ≤ 3 / 2 := (div_le_iff₀ hz0).mpr (by linarith)
        have hlog_yz : |Real.log y - Real.log z| ≤ 2 * |y - z| / z := by
          rw [← Real.log_div hy0.ne' hz0.ne']
          have h1 := (abs_log_bounds hw1 hw2).2
          have h2 : |y / z - 1| = |y - z| / z := by
            rw [show y / z - 1 = (y - z) / z by field_simp [hz0.ne'], abs_div, abs_of_pos hz0]
          rw [h2] at h1
          exact h1.trans_eq (by ring)
        have hzn_bd : |znD y - znD z| ≤ |y - z| / (Real.pi * z) := by
          unfold znD
          rw [show Real.log (y / (2 * Real.pi)) / (2 * Real.pi) - Real.log (z / (2 * Real.pi)) / (2 * Real.pi) =
              (Real.log y - Real.log z) / (2 * Real.pi) by
            rw [Real.log_div hy0.ne' (by positivity), Real.log_div hz0.ne' (by positivity)]; ring]
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          calc |Real.log y - Real.log z| / (2 * Real.pi) ≤ (2 * |y - z| / z) / (2 * Real.pi) :=
                div_le_div_of_nonneg_right hlog_yz (by positivity)
            _ = |y - z| / (Real.pi * z) := by ring
        have hsinc_bd : |2 * η' * Real.sinc (η' * (y - z))| ≤ 2 / |y - z| := by
          have hyz_ne : y - z ≠ 0 := sub_ne_zero.mpr hyz
          rw [Real.sinc_of_ne_zero (mul_ne_zero hη'.ne' hyz_ne), abs_mul, abs_mul,
            abs_of_pos zero_lt_two, abs_of_pos hη', abs_div, abs_mul, abs_of_pos hη']
          calc 2 * η' * (|Real.sin (η' * (y - z))| / (η' * |y - z|))
              = 2 * |Real.sin (η' * (y - z))| / |y - z| := by field_simp [hη'.ne', (abs_pos.mpr hyz_ne).ne']
            _ ≤ 2 * 1 / |y - z| := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) zero_le_two) (abs_nonneg _)
            _ = 2 / |y - z| := by ring
        rw [abs_mul]
        calc |znD y - znD z| * |2 * η' * Real.sinc (η' * (y - z))|
            ≤ (|y - z| / (Real.pi * z)) * (2 / |y - z|) := mul_le_mul hzn_bd hsinc_bd (abs_nonneg _) (by positivity)
          _ = 2 / (Real.pi * z) := by field_simp [(abs_pos.mpr (sub_ne_zero.mpr hyz)).ne']
          _ ≤ 1 / z := by
              rw [div_le_div_iff₀ (by positivity) hz0]
              exact (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) hz0.le).trans_eq (by ring)
    have hm := hnorm_le.trans h_mono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : b_z - a_z ≤ 2 * r := by
      have ha_ge2 : z - r ≤ a_z := le_max_right _ _
      have hb_le2 : b_z ≤ z + r := min_le_right _ _
      linarith
    calc |∫ y in a_z..b_z, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))|
        ≤ (b_z - a_z) * (1 / z) := hm
      _ ≤ (2 * r) * (1 / z) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 2 / Real.log N := by dsimp only [r]; field_simp [hz0.ne', hl_pos.ne']
  rw [hsplit]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hL hM)) hR)
  exact htri.trans_eq (by ring)

lemma I_diag_eval {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N) :
    let D : ℝ := (N : ℝ) * (Real.log (B / (2 * Real.pi)) ^ 3 - Real.log (A / (2 * Real.pi)) ^ 3) / (6 * Real.pi)
    ‖(X : ℂ) * I_diag A B η + Complex.I * (D : ℂ) / 2‖ ≤
      80 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A := by
  intro D
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hl1 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by exact_mod_cast (by omega : 3 ≤ N)))
  have hl0 : 0 ≤ Real.log N := by linarith
  let η' := Real.log (1 + η)
  have hη' : 0 < η' := Real.log_pos (by linarith)
  have hη'_lo : η / 2 ≤ η' := by
    have h1 := (abs_log_bounds (by linarith : 1 / 2 ≤ 1 + η) (by linarith : 1 + η ≤ 3 / 2)).1
    rw [abs_of_pos hη', show (1 : ℝ) + η - 1 = η by ring, abs_of_pos hη] at h1
    exact h1
  have hη'_hi : η' ≤ η := by
    simpa [η'] using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)
  have hD_c : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA0 hab
  have hD_bd {y : ℝ} (hy : y ∈ Set.Icc A B) : 0 ≤ znD y ∧ znD y ≤ Real.log N := by
    have hy0 : 0 < y := hA0.trans_le hy.1
    have h100 : 100 ≤ y := ha.trans hy.1
    have hD0 : 0 ≤ znD y := by
      unfold znD
      exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])) (by positivity)
    refine ⟨hD0, ?_⟩
    unfold znD
    have hlog : Real.log (y / (2 * Real.pi)) ≤ Real.log N :=
      Real.log_le_log (div_pos hy0 (by positivity))
        ((div_le_self hy0.le (by linarith [Real.pi_gt_three])).trans (hy.2.trans hBN))
    exact (div_le_self (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four]))
      (by linarith [Real.pi_gt_three])).trans hlog
  have hden_ge {y : ℝ} (hy : A ≤ y) : y ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    have hy0 : 0 < y := hA0.trans_le hy
    have him : (((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im) = y := by simp
    calc y = |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hy0]
      _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have hden_ne {y : ℝ} (hy : A ≤ y) : (1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h; have := hden_ge hy; rw [h, norm_zero] at this; linarith [hA0.trans_le hy]
  let K (z : ℝ) : ℝ := ∫ y in A..B, znD y * (2 * η' * Real.sinc (η' * (y - z)))
  let T_main (z : ℝ) : ℝ := znD z * ((∫ y in A..B, 2 * η' * Real.sinc (η' * (y - z))) - 2 * Real.pi)
  let T_diff (z : ℝ) : ℝ := ∫ y in A..B, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))
  let fac (z : ℝ) : ℂ := (znD z : ℂ) / ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)
  have hfac_c : ContinuousOn fac (Set.Icc A B) :=
    (Complex.continuous_ofReal.comp_continuousOn hD_c).div
      (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id (s := Set.Icc A B))).mul continuousOn_const))
      fun z hz => hden_ne hz.1
  have hK_eq (z : ℝ) : K z = 2 * Real.pi * znD z + T_main z + T_diff z := by
    have hi1 : IntervalIntegrable (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) volume A B := by
      have hcc : ContinuousOn (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) (Set.Icc A B) :=
        (hD_c.sub continuousOn_const).mul (continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
      rw [← Set.uIcc_of_le hab] at hcc; exact hcc.intervalIntegrable
    have hi2 : IntervalIntegrable (fun y => znD z * (2 * η' * Real.sinc (η' * (y - z)))) volume A B :=
      (continuous_const.mul (continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn.intervalIntegrable
    have hadd_eq : K z = T_diff z + ∫ y in A..B, znD z * (2 * η' * Real.sinc (η' * (y - z))) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [hadd_eq, intervalIntegral.integral_const_mul]
    dsimp only [T_main, T_diff]
    ring
  have hTm_c : ContinuousOn T_main (Set.Icc A B) := by
    have hcont : Continuous (fun z : ℝ => ∫ y in Set.Ioc A B, 2 * η' * Real.sinc (η' * (y - z))) := by
      refine continuous_of_dominated (bound := fun _ => 2 * η')
        (fun z => (continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable)
        (fun z => ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * η')]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (by positivity)).trans_eq (mul_one _))
        (integrable_const _) (ae_of_all _ fun y => continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))
    refine hD_c.mul ((hcont.continuousOn.congr fun z _ => intervalIntegral.integral_of_le (μ := volume) hab).sub
      continuousOn_const)
  have hTd_c : ContinuousOn T_diff (Set.Icc A B) := by
    have heq : T_diff = fun z => ∫ y in Set.Ioc A B, (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z))) := by
      ext z; exact intervalIntegral.integral_of_le hab
    rw [heq]
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_of_dominated (bound := fun _ => 2 * Real.log N * (2 * η'))
      (fun z => by
        have hcc : ContinuousOn (fun y => (znD y - znD z) * (2 * η' * Real.sinc (η' * (y - z)))) (Set.Icc A B) :=
          (hD_c.sub continuousOn_const).mul (continuous_const.mul (Real.continuous_sinc.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
        exact (hcc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun z => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
        have hy_bd := hD_bd ⟨hy.1.le, hy.2⟩
        have hz_bd := hD_bd z.2
        have hdiff : |znD y - znD z| ≤ 2 * Real.log N := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * η')]
        calc |znD y - znD z| * (2 * η' * |Real.sinc (η' * (y - z))|)
            ≤ (2 * Real.log N) * (2 * η' * 1) :=
              mul_le_mul hdiff (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring)
      (integrable_const _) (ae_of_all _ fun y => ((continuous_const.sub
        (hD_c.comp_continuous continuous_subtype_val fun z => z.2)).mul
        (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul
          (continuous_const.sub continuous_subtype_val)))))))
  have hMain_c : ContinuousOn (fun z => fac z * ((2 * Real.pi * znD z : ℝ) : ℂ)) (Set.Icc A B) :=
    hfac_c.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hD_c))
  have hT1_c : ContinuousOn (fun z => fac z * (T_main z : ℂ)) (Set.Icc A B) :=
    hfac_c.mul (Complex.continuous_ofReal.comp_continuousOn hTm_c)
  have hT2_c : ContinuousOn (fun z => fac z * (T_diff z : ℂ)) (Set.Icc A B) :=
    hfac_c.mul (Complex.continuous_ofReal.comp_continuousOn hTd_c)
  have hI_split : I_diag A B η =
      (∫ z in A..B, fac z * ((2 * Real.pi * znD z : ℝ) : ℂ)) +
      (∫ z in A..B, fac z * (T_main z : ℂ)) +
      (∫ z in A..B, fac z * (T_diff z : ℂ)) := by
    rw [← Set.uIcc_of_le hab] at hMain_c hT1_c hT2_c
    have hcongr : I_diag A B η = ∫ z in A..B, (fac z * ((2 * Real.pi * znD z : ℝ) : ℂ) +
        fac z * (T_main z : ℂ) + fac z * (T_diff z : ℂ)) := by
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp only [fac]
      change _ * ((K z : ℝ) : ℂ) = _
      rw [hK_eq z]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_add (hMain_c.intervalIntegrable.add hT1_c.intervalIntegrable)
        hT2_c.intervalIntegrable,
      intervalIntegral.integral_add hMain_c.intervalIntegrable hT1_c.intervalIntegrable]
  have hMain_eval : ‖(X : ℂ) * (∫ z in A..B, fac z * ((2 * Real.pi * znD z : ℝ) : ℂ)) + Complex.I * (D : ℂ) / 2‖ ≤
      (N : ℝ) * (Real.log N) ^ 2 / A := by
    have hinv_id (z : ℝ) (hz : z ∈ Set.Icc A B) :
        ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)⁻¹ =
          -Complex.I / (z : ℂ) + (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) := by
      have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hA0.trans_le hz.1).ne'
      have hne := hden_ne hz.1
      rw [inv_eq_one_div, div_add_div _ _ hz0 (mul_ne_zero hz0 hne), div_eq_div_iff hne (mul_ne_zero hz0 (mul_ne_zero hz0 hne))]
      linear_combination (z : ℂ) ^ 2 * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I) * Complex.I_sq
    have hcongr : (∫ z in A..B, fac z * ((2 * Real.pi * znD z : ℝ) : ℂ)) =
        (∫ z in A..B, (-Complex.I * ((2 * Real.pi * znD z ^ 2 / z : ℝ) : ℂ))) +
        (∫ z in A..B, (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ)) := by
      have hcA : ContinuousOn (fun z : ℝ => -Complex.I * ((2 * Real.pi * znD z ^ 2 / z : ℝ) : ℂ)) (Set.Icc A B) :=
        continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul (hD_c.pow 2)).div (continuousOn_id (s := Set.Icc A B)) fun z hz =>
            (hA0.trans_le hz.1).ne'))
      have hcB : ContinuousOn (fun z : ℝ => (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ)) (Set.Icc A B) :=
        (continuousOn_const.div ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id (s := Set.Icc A B))).mul (continuousOn_const.add
            ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
              continuousOn_const))) fun z hz =>
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (hA0.trans_le hz.1).ne') (hden_ne hz.1)).mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hD_c.pow 2)))
      rw [← Set.uIcc_of_le hab] at hcA hcB
      rw [← intervalIntegral.integral_add hcA.intervalIntegrable hcB.intervalIntegrable]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hab] at hz
      have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hA0.trans_le hz.1).ne'
      dsimp only [fac]
      rw [div_eq_mul_inv, hinv_id z hz]
      push_cast; field_simp [hz0]
    have hlead : (X : ℂ) * (∫ z in A..B, (-Complex.I * ((2 * Real.pi * znD z ^ 2 / z : ℝ) : ℂ))) =
        -Complex.I * (D : ℂ) / 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hder : ∀ z ∈ Set.uIcc A B,
          HasDerivAt (fun t : ℝ => (Real.log (t / (2 * Real.pi))) ^ 3 / (6 * Real.pi))
            (2 * Real.pi * znD z ^ 2 / z) z := fun z hz => by
        rw [Set.uIcc_of_le hab] at hz
        have hz0 : 0 < z := hA0.trans_le hz.1
        have hd1 := ((hasDerivAt_id z).div_const (2 * Real.pi)).log (div_ne_zero hz0.ne' (by positivity))
        have hd2 := (hd1.pow 3).div_const (6 * Real.pi)
        refine hd2.congr_deriv ?_
        simp only [id_eq]; unfold znD
        rw [show (3 - 1 : ℕ) = 2 by rfl]; push_cast
        field_simp [hz0.ne', Real.pi_ne_zero]; norm_num; ring
      have hc_f : ContinuousOn (fun z : ℝ => 2 * Real.pi * znD z ^ 2 / z) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact (continuousOn_const.mul (hD_c.pow 2)).div (continuousOn_id (s := Set.Icc A B)) fun z hz =>
          (hA0.trans_le hz.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc_f.intervalIntegrable]
      have heqD : X * (Real.log (B / (2 * Real.pi)) ^ 3 / (6 * Real.pi) -
          Real.log (A / (2 * Real.pi)) ^ 3 / (6 * Real.pi)) = D / 2 := by
        dsimp only [D]; rw [hn]; ring
      calc (X : ℂ) * (-Complex.I * ((Real.log (B / (2 * Real.pi)) ^ 3 / (6 * Real.pi) -
              Real.log (A / (2 * Real.pi)) ^ 3 / (6 * Real.pi) : ℝ) : ℂ))
          = -Complex.I * ((X * (Real.log (B / (2 * Real.pi)) ^ 3 / (6 * Real.pi) -
              Real.log (A / (2 * Real.pi)) ^ 3 / (6 * Real.pi)) : ℝ) : ℂ) := by push_cast; ring
        _ = -Complex.I * ((D / 2 : ℝ) : ℂ) := by rw [heqD]
        _ = -Complex.I * (D : ℂ) / 2 := by push_cast; ring
    have herr : ‖(X : ℂ) * ∫ z in A..B, (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ)‖ ≤ (N : ℝ) * (Real.log N) ^ 2 / A := by
      have hcB : ContinuousOn (fun z : ℝ => (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ)) (Set.Icc A B) :=
        (continuousOn_const.div ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id (s := Set.Icc A B))).mul (continuousOn_const.add
            ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
              continuousOn_const))) fun z hz =>
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (hA0.trans_le hz.1).ne') (hden_ne hz.1)).mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hD_c.pow 2)))
      have hcont_inv2 : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact ((continuousOn_id (s := Set.Icc A B)).pow 2).inv₀ fun y hy =>
          by dsimp; exact pow_ne_zero 2 (hA0.trans_le hy.1).ne'
      have hinv2_int : ∫ y in A..B, (y ^ 2)⁻¹ = A⁻¹ - B⁻¹ := by
        have hder : ∀ y ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((y ^ 2)⁻¹) y := fun y hy => by
          rw [Set.uIcc_of_le hab] at hy
          exact ((hasDerivAt_inv (hA0.trans_le hy.1).ne').neg).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_inv2.intervalIntegrable]
        ring
      rw [← Set.uIcc_of_le hab] at hcB
      have hm_mono : ∫ z in A..B, ‖(Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
            ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ)‖ ≤ ∫ z in A..B, (2 * (Real.log N) ^ 2) * (z ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hab hcB.norm.intervalIntegrable
          (hcont_inv2.const_mul (2 * (Real.log N) ^ 2)).intervalIntegrable fun z hz => by
            have hz0 : 0 < z := hA0.trans_le hz.1
            have hzd_ge : z ^ 2 ≤ ‖(z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
              nlinarith [hden_ge hz.1]
            have hzn_bd : |znD z| ≤ Real.log N / (2 * Real.pi) := by
              have hz_bd := hD_bd hz
              rw [abs_of_nonneg hz_bd.1]
              unfold znD
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact Real.log_le_log (div_pos hz0 (by positivity))
                ((div_le_self hz0.le (by linarith [Real.pi_gt_three])).trans (hz.2.trans hBN))
            rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_pow,
              show ‖Complex.I / 2‖ = 1 / 2 by rw [norm_div, Complex.norm_I]; norm_num]
            have h1 : 1 / 2 / ‖(z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)‖ ≤ (2 * z ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
              calc 1 / 2 * ‖(z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)‖⁻¹
                  ≤ 1 / 2 * (z ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hz0) hzd_ge) (by positivity)
                _ = (2 * z ^ 2)⁻¹ := by ring
            have h2 : 2 * Real.pi * |znD z| ^ 2 ≤ (Real.log N) ^ 2 / (2 * Real.pi) := by
              have hsq := pow_le_pow_left₀ (abs_nonneg _) hzn_bd 2
              calc 2 * Real.pi * |znD z| ^ 2 ≤ 2 * Real.pi * (Real.log N / (2 * Real.pi)) ^ 2 :=
                    mul_le_mul_of_nonneg_left hsq (by positivity)
                _ = (Real.log N) ^ 2 / (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
            calc (1 / 2 / ‖(z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)‖) * (2 * Real.pi * |znD z| ^ 2)
                ≤ (2 * z ^ 2)⁻¹ * ((Real.log N) ^ 2 / (2 * Real.pi)) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ ≤ (2 * z ^ 2)⁻¹ * (Real.log N) ^ 2 := mul_le_mul_of_nonneg_left
                  (div_le_self (sq_nonneg _) (by linarith [Real.pi_gt_three])) (by positivity)
              _ ≤ (2 * (Real.log N) ^ 2) * (z ^ 2)⁻¹ := by
                  have : 0 ≤ (Real.log N) ^ 2 * (z ^ 2)⁻¹ := by positivity
                  linarith [show (2 * z ^ 2)⁻¹ * (Real.log N) ^ 2 = (1 / 2 : ℝ) * ((Real.log N) ^ 2 * (z ^ 2)⁻¹) by ring]
      have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans hm_mono
      rw [intervalIntegral.integral_const_mul, hinv2_int] at hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
      have hsub_le : A⁻¹ - B⁻¹ ≤ A⁻¹ := by linarith [inv_pos.mpr hB0]
      calc X * ‖∫ z in A..B, _‖ ≤ X * (2 * (Real.log N) ^ 2 * A⁻¹) :=
            mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))) hXp.le
        _ = (N : ℝ) * (Real.log N) ^ 2 / A := by rw [hn]; ring
    rw [hcongr, mul_add]
    have hzero : (X : ℂ) * (∫ z in A..B, (-Complex.I * ((2 * Real.pi * znD z ^ 2 / z : ℝ) : ℂ))) +
        (X : ℂ) * (∫ z in A..B, (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ)) + Complex.I * (D : ℂ) / 2 =
        (X : ℂ) * ∫ z in A..B, (Complex.I / 2) / ((z : ℂ) * ((1 / 2 : ℂ) + (z : ℂ) * Complex.I)) *
          ((2 * Real.pi * znD z ^ 2 : ℝ) : ℂ) := by
      rw [hlead]; ring
    rw [hzero]
    exact herr
  have hT1_eval : ‖(X : ℂ) * ∫ z in A..B, fac z * (T_main z : ℂ)‖ ≤
      60 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) := by
    have h1 : IntervalIntegrable (fun z => (1 + η' * (z - A))⁻¹) volume A B := by
      have hc : ContinuousOn (fun z => (1 + η' * (z - A))⁻¹) (Set.Icc A B) :=
        (continuousOn_const.add (continuousOn_const.mul ((continuousOn_id (s := Set.Icc A B)).sub continuousOn_const))).inv₀
          fun z hz => by dsimp; nlinarith [hz.1]
      rw [← Set.uIcc_of_le hab] at hc; exact hc.intervalIntegrable
    have h2 : IntervalIntegrable (fun z => (1 + η' * (B - z))⁻¹) volume A B := by
      have hc : ContinuousOn (fun z => (1 + η' * (B - z))⁻¹) (Set.Icc A B) :=
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id (s := Set.Icc A B))))).inv₀
          fun z hz => by dsimp; nlinarith [hz.2]
      rw [← Set.uIcc_of_le hab] at hc; exact hc.intervalIntegrable
    have hint1 : ∫ z in A..B, (1 + η' * (z - A))⁻¹ ≤ Real.log N / η' := by
      have hder : ∀ z ∈ Set.uIcc A B,
          HasDerivAt (fun t => Real.log (1 + η' * (t - A)) / η') ((1 + η' * (z - A))⁻¹) z := fun z hz => by
        rw [Set.uIcc_of_le hab] at hz
        have hp : 0 < 1 + η' * (z - A) := by nlinarith [hz.1]
        have hd := (((hasDerivAt_id z).sub_const A).const_mul η' |>.const_add 1 |>.log hp.ne').div_const η'
        refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hη'.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder h1, sub_self, mul_zero, add_zero, Real.log_one,
        zero_div, sub_zero]
      refine div_le_div_of_nonneg_right ?_ hη'.le
      have harg : 1 + η' * (B - A) ≤ N := by
        have hsn4 : 4 ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hN16)
        have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNp.le
        nlinarith [Real.sqrt_nonneg N]
      exact Real.log_le_log (by nlinarith) harg
    have hint2 : ∫ z in A..B, (1 + η' * (B - z))⁻¹ ≤ Real.log N / η' := by
      have hder : ∀ z ∈ Set.uIcc A B,
          HasDerivAt (fun t => -Real.log (1 + η' * (B - t)) / η') ((1 + η' * (B - z))⁻¹) z := fun z hz => by
        rw [Set.uIcc_of_le hab] at hz
        have hp : 0 < 1 + η' * (B - z) := by nlinarith [hz.2]
        have hd := (((hasDerivAt_id z).const_sub B).const_mul η' |>.const_add 1 |>.log hp.ne').neg.div_const η'
        refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hη'.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder h2, sub_self, mul_zero, add_zero, Real.log_one,
        neg_zero, zero_div, zero_sub, neg_div, neg_neg]
      refine div_le_div_of_nonneg_right ?_ hη'.le
      have harg : 1 + η' * (B - A) ≤ N := by
        have hsn4 : 4 ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hN16)
        have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNp.le
        nlinarith [Real.sqrt_nonneg N]
      exact Real.log_le_log (by nlinarith) harg
    rw [← Set.uIcc_of_le hab] at hT1_c
    have hi_rhs : IntervalIntegrable (fun z => (16 * (Real.log N) ^ 2 / A) *
        ((1 + η' * (z - A))⁻¹ + (1 + η' * (B - z))⁻¹)) volume A B :=
      (h1.add h2).const_mul _
    have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hT1_c.norm.intervalIntegrable hi_rhs fun z hz => by
        have hzn_bd := hD_bd hz
        have hTm_bd := T_main_pointwise hA0 hab hη' hz
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hfac_bd : ‖fac z‖ ≤ Real.log N / A := by
          dsimp only [fac]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzn_bd.1, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul hzn_bd.2 (inv_anti₀ hA0 (hz.1.trans (hden_ge hz.1))) (inv_nonneg.mpr (norm_nonneg _)) hl0
        have hTm' : |T_main z| ≤ Real.log N * (16 * ((1 + η' * (z - A))⁻¹ + (1 + η' * (B - z))⁻¹)) := by
          dsimp only [T_main]
          rw [abs_mul, abs_of_nonneg hzn_bd.1]
          exact mul_le_mul hzn_bd.2 (hTm_bd.trans_eq (by ring)) (abs_nonneg _) hl0
        exact (mul_le_mul hfac_bd hTm' (abs_nonneg _) (by positivity)).trans_eq (by ring))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2] at hm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
    calc X * ‖∫ z in A..B, fac z * (T_main z : ℂ)‖
        ≤ X * (16 * (Real.log N) ^ 2 / A * (Real.log N / η' + Real.log N / η')) :=
          mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hXp.le
      _ ≤ (N : ℝ) / 2 * (16 * (Real.log N) ^ 2 / A * (2 * Real.log N / (η / 2))) := by
          rw [show X = (N : ℝ) / 2 by linarith]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          rw [show Real.log N / η' + Real.log N / η' = 2 * Real.log N / η' by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hη'_lo
      _ = 32 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) := by field_simp [hA0.ne', hη.ne']; ring
      _ ≤ 60 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) := by
          exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (N : ℝ) * (Real.log N) ^ 3 by positivity])
            (by positivity)
  have hT2_eval : ‖(X : ℂ) * ∫ z in A..B, fac z * (T_diff z : ℂ)‖ ≤
      20 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (N : ℝ) * Real.log N := by
    have hcont_inv1 : ContinuousOn (fun z : ℝ => z⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_id (s := Set.Icc A B)).inv₀ fun y hy => (hA0.trans_le hy.1).ne'
    have hcont_inv2 : ContinuousOn (fun z : ℝ => (z ^ 2)⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact ((continuousOn_id (s := Set.Icc A B)).pow 2).inv₀ fun y hy =>
        by dsimp; exact pow_ne_zero 2 (hA0.trans_le hy.1).ne'
    have hlog_int : ∫ z in A..B, z⁻¹ = Real.log (B / A) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun y => y⁻¹)
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (hA0.trans_le hy.1).ne')
        hcont_inv1.intervalIntegrable, Real.log_div hB0.ne' hA0.ne']
    have hinv2_int : ∫ z in A..B, (z ^ 2)⁻¹ = A⁻¹ - B⁻¹ := by
      have hder : ∀ y ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((y ^ 2)⁻¹) y := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact ((hasDerivAt_inv (hA0.trans_le hy.1).ne').neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_inv2.intervalIntegrable]
      ring
    rw [← Set.uIcc_of_le hab] at hT2_c
    have hi_rhs : IntervalIntegrable (fun z => 2 * z⁻¹ + (20 * (Real.log N) ^ 3 / η') * (z ^ 2)⁻¹) volume A B :=
      (hcont_inv1.const_mul 2).intervalIntegrable.add (hcont_inv2.const_mul _).intervalIntegrable
    have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hT2_c.norm.intervalIntegrable hi_rhs fun z hz => by
        have hz0 : 0 < z := hA0.trans_le hz.1
        have hzn_bd := hD_bd hz
        have hTd_bd := T_diff_pointwise hN16 ha hab hBN hη' hz
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hfac_bd : ‖fac z‖ ≤ Real.log N * z⁻¹ := by
          dsimp only [fac]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzn_bd.1, div_eq_mul_inv]
          exact mul_le_mul hzn_bd.2 (inv_anti₀ hz0 (hden_ge hz.1)) (inv_nonneg.mpr (norm_nonneg _)) hl0
        calc ‖fac z‖ * |T_diff z|
            ≤ (Real.log N * z⁻¹) * (2 / Real.log N + 20 * (Real.log N) ^ 2 / (z * η')) :=
              mul_le_mul hfac_bd hTd_bd (abs_nonneg _) (by positivity)
          _ = 2 * z⁻¹ + (20 * (Real.log N) ^ 3 / η') * (z ^ 2)⁻¹ := by
              field_simp [hz0.ne', (by linarith : (0 : ℝ) < Real.log N), hη'.ne'])
    rw [intervalIntegral.integral_add (hcont_inv1.const_mul 2).intervalIntegrable (hcont_inv2.const_mul _).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlog_int, hinv2_int] at hm
    have hlogBA : Real.log (B / A) ≤ Real.log N :=
      Real.log_le_log (div_pos hB0 hA0) ((div_le_self hB0.le (by linarith)).trans hBN)
    have hsub_le : A⁻¹ - B⁻¹ ≤ A⁻¹ := by linarith [inv_pos.mpr hB0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
    calc X * ‖∫ z in A..B, fac z * (T_diff z : ℂ)‖
        ≤ X * (2 * Real.log N + 20 * (Real.log N) ^ 3 / (A * η')) := by
          refine mul_le_mul_of_nonneg_left (hm.trans ?_) hXp.le
          have h1 : 2 * Real.log (B / A) ≤ 2 * Real.log N := by linarith
          have h2 : 20 * (Real.log N) ^ 3 / η' * (A⁻¹ - B⁻¹) ≤ 20 * (Real.log N) ^ 3 / (A * η') := by
            calc 20 * (Real.log N) ^ 3 / η' * (A⁻¹ - B⁻¹) ≤ 20 * (Real.log N) ^ 3 / η' * A⁻¹ :=
                  mul_le_mul_of_nonneg_left hsub_le (by positivity)
              _ = _ := by ring
          linarith
      _ ≤ (N : ℝ) / 2 * (2 * Real.log N + 20 * (Real.log N) ^ 3 / (A * (η / 2))) := by
          rw [show X = (N : ℝ) / 2 by linarith]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hη'_lo hA0.le)
      _ = 20 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (N : ℝ) * Real.log N := by
          field_simp [hA0.ne', hη.ne']; ring
  have heq : (X : ℂ) * I_diag A B η + Complex.I * (D : ℂ) / 2 =
      ((X : ℂ) * (∫ z in A..B, fac z * ((2 * Real.pi * znD z : ℝ) : ℂ)) + Complex.I * (D : ℂ) / 2) +
      ((X : ℂ) * (∫ z in A..B, fac z * (T_main z : ℂ)) +
        (X : ℂ) * (∫ z in A..B, fac z * (T_diff z : ℂ))) := by
    rw [hI_split]; ring
  rw [heq]
  have htri := (norm_add_le _ _).trans (add_le_add hMain_eval ((norm_add_le _ _).trans (add_le_add hT1_eval hT2_eval)))
  have hcomb : (N : ℝ) * (Real.log N) ^ 2 / A +
      (60 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (20 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (N : ℝ) * Real.log N)) =
      80 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A := by ring
  exact htri.trans_eq hcomb

lemma sec5_smooth_eval {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hNη : 1 / Real.sqrt N ≤ η) (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N) :
    let D : ℝ := (N : ℝ) * (Real.log (B / (2 * Real.pi)) ^ 3 - Real.log (A / (2 * Real.pi)) ^ 3) / (6 * Real.pi)
    ‖I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X) + Complex.I * (D : ℂ) / 2‖ ≤
      96 * (N : ℝ) * η * (Real.log N) ^ 3 + 92 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) +
        (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A := by
  intro D
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hA0 : 0 < A := by linarith
  have h1 := I_tri_to_I_mul hN16 hn hη hη4 hNη ha hab hB
  have hsplit := I_mul_split hA0 hab hXp hη
  have h2 := I_bot_bound hN16 hn hη hη4 ha hab hB
  have h3 := I_diag_eval hN16 hn hη hη4 ha hab hB
  dsimp only at h3
  have heq : I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X) + Complex.I * (D : ℂ) / 2 =
      (I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X) - I_mul A B X η) +
      (((X : ℂ) * I_diag A B η + Complex.I * (D : ℂ) / 2) - (X : ℂ) * I_bot A B η) := by
    rw [hsplit]; ring
  rw [heq]
  have htri := (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h3 h2)))
  have hcomb : 96 * (N : ℝ) * η * (Real.log N) ^ 3 +
      ((80 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) + (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A) +
        12 * (N : ℝ) * (Real.log N) ^ 3 / (A * η)) =
      96 * (N : ℝ) * η * (Real.log N) ^ 3 + 92 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) +
        (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A := by ring
  exact htri.trans_eq hcomb








end TriangleLogSavingN04cV2
