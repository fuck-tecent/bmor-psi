import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Prop43Explicit
import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5bGreenMarkov1
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner1
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner3

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Interval Classical

lemma exp_ten_ge_20000 : (20000 : ℝ) ≤ Real.exp 10 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  norm_num at h3; linarith

lemma prop43MinDeg_le_exp {K a δ B t_lo t_hi Q_lo Q_hi : ℝ}
    (hK : 10 ≤ K)
    (ha_lo : Real.exp (-K) ≤ a) (ha_hi : a ≤ 1)
    (hδ_lo : Real.exp (-K) ≤ δ) (hδ_hi : δ ≤ 1)
    (hB_lo : 0 ≤ B) (hB_hi : B ≤ Real.exp K)
    (_ht_lo : 0 < t_lo) (_ht_lo1 : t_lo ≤ 1) (ht_hi1 : 1 ≤ t_hi) (ht_hi : t_hi ≤ Real.exp K)
    (hQ_lo : Real.exp (-K) ≤ Q_lo) (_hQ_lo1 : Q_lo ≤ 1) (_hQ_hi1 : 1 ≤ Q_hi) (hQ_hi : Q_hi ≤ Real.exp K) :
    prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi ≤ Real.exp (1000 * K) := by
  set E : ℝ := Real.exp K
  have hE_pos : 0 < E := Real.exp_pos K
  have hE_ge : (20000 : ℝ) ≤ E := exp_ten_ge_20000.trans (Real.exp_le_exp.mpr hK)
  have hE_ge1 : 1 ≤ E := by linarith only [hE_ge]
  have hE_inv : Real.exp (-K) = E⁻¹ := Real.exp_neg K
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha_lo
  have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.exp_pos _) hδ_lo
  have hQlo_pos : 0 < Q_lo := lt_of_lt_of_le (Real.exp_pos _) hQ_lo
  have ha_inv : a⁻¹ ≤ E := by
    rw [inv_le_comm₀ ha_pos hE_pos]; rwa [← hE_inv]
  have hδ_inv : δ⁻¹ ≤ E := by
    rw [inv_le_comm₀ hδ_pos hE_pos]; rwa [← hE_inv]
  have hQ_inv : Q_lo⁻¹ ≤ E := by
    rw [inv_le_comm₀ hQlo_pos hE_pos]; rwa [← hE_inv]
  have ha4_inv : (a ^ 4)⁻¹ ≤ E ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv 4
  set m : ℝ := min a (min δ 1) / 1000
  have hm_lo : E⁻¹ / 1000 ≤ m := by
    dsimp [m]
    have h1 : E⁻¹ ≤ min a (min δ 1) :=
      le_min (hE_inv ▸ ha_lo) (le_min (hE_inv ▸ hδ_lo) (inv_le_one_of_one_le₀ hE_ge1))
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  have hm_hi : m ≤ 1 / 1000 := by
    dsimp [m]
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hV_hi : B + t_hi ≤ 2 * E := by linarith only [hB_hi, ht_hi]
  have h2Vd_hi : 2 * (B + t_hi) + δ ≤ 5 * E := by linarith only [hV_hi, hδ_hi, hE_ge1]
  have h2V1_hi : 2 * (B + t_hi) + 1 ≤ 5 * E := by linarith only [hV_hi, hE_ge1]
  set T : ℝ := prop43T a δ B t_hi Q_hi
  have hT_ge1 : 1 ≤ T := by
    dsimp [T, prop43T]
    have : 0 ≤ 16 * t_hi / δ := by positivity
    exact (by linarith only [this] : 1 ≤ 16 * t_hi / δ + 1).trans (le_max_left _ _)
  have hT_hi : T ≤ 1000 * E ^ 9 := by
    dsimp [T, prop43T]
    have hE2_le9 : E ^ 2 ≤ E ^ 9 := pow_le_pow_right₀ hE_ge1 (by norm_num)
    apply max_le
    · have h1 : 16 * t_hi / δ ≤ 16 * E * E := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (by linarith only [ht_hi]) hδ_inv (inv_nonneg.mpr hδ_pos.le) (by positivity)
      have h2 : 16 * E * E = 16 * E ^ 2 := by ring
      have h3 : 1 ≤ E ^ 9 := one_le_pow₀ hE_ge1
      linarith only [h1, h2, hE2_le9, h3]
    · have ht2 : t_hi ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith only [ht_hi1]) ht_hi 2
      have hv2 : (2 * (B + t_hi) + δ) ^ 2 ≤ (5 * E) ^ 2 := pow_le_pow_left₀ (by positivity) h2Vd_hi 2
      have hnum : 32 * t_hi ^ 2 * Q_hi * (2 * (B + t_hi) + δ) ^ 2 ≤ 32 * E ^ 2 * E * (5 * E) ^ 2 := by
        have hQ_nn : 0 ≤ Q_hi := by linarith only [_hQ_hi1]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by norm_num)) hQ_hi hQ_nn (by positivity))
          hv2 (by positivity) (by positivity)
      have hdiv : 32 * t_hi ^ 2 * Q_hi * (2 * (B + t_hi) + δ) ^ 2 / a ^ 4 ≤
          (32 * E ^ 2 * E * (5 * E) ^ 2) * E ^ 4 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hnum ha4_inv (by positivity) (by positivity)
      have hrew : (32 * E ^ 2 * E * (5 * E) ^ 2) * E ^ 4 = 800 * E ^ 9 := by ring
      have h3 : 1 ≤ E ^ 9 := one_le_pow₀ hE_ge1
      linarith only [hdiv, hrew, h3]
  set r₀ : ℝ := prop43R0 a δ B t_hi Q_lo Q_hi
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_hi : r₀ ≤ (10 : ℝ) ^ 7 * E ^ 20 := by
    dsimp [r₀, prop43R0]
    set s_test : ℝ := 1 - 1 / (T + 2)
    have hs_le1 : s_test ≤ 1 := by
      dsimp [s_test]; have : 0 ≤ 1 / (T + 2) := by positivity
      linarith only [this]
    have hs_nn : 0 ≤ s_test := by
      dsimp [s_test]
      have : 1 / (T + 2) ≤ 1 := div_le_one_of_le₀ (by linarith only [hT_ge1]) (by positivity)
      linarith only [this]
    have hst_ratio : s_test / (1 - s_test) ^ 2 ≤ 2 * (10 : ℝ) ^ 6 * E ^ 18 := by
      have h1m : 1 - s_test = 1 / (T + 2) := by dsimp [s_test]; ring
      rw [h1m]
      have hrew : s_test / (1 / (T + 2)) ^ 2 = s_test * (T + 2) ^ 2 := by
        have hT2_ne : T + 2 ≠ 0 := by linarith only [hT_ge1]
        field_simp [hT2_ne]
      rw [hrew]
      have h1 : s_test * (T + 2) ^ 2 ≤ 1 * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hs_le1 (sq_nonneg _)
      have hE9 : 1 ≤ E ^ 9 := one_le_pow₀ hE_ge1
      have hT2 : T + 2 ≤ 1002 * E ^ 9 := by linarith only [hT_hi, hE9]
      have hsq : (T + 2) ^ 2 ≤ (1002 * E ^ 9) ^ 2 := pow_le_pow_left₀ (by linarith only [hT_ge1]) hT2 2
      have hnum : (1002 * E ^ 9) ^ 2 ≤ 2 * (10 : ℝ) ^ 6 * E ^ 18 := by
        have : (1002 * E ^ 9) ^ 2 = 1004004 * E ^ 18 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, hsq, hnum]
    have hE20 : 1 ≤ E ^ 20 := one_le_pow₀ hE_ge1
    apply max_le (by linarith only [hE20])
    apply max_le
    · have htQ : t_hi / Q_lo ≤ E ^ 2 := by
        rw [div_eq_mul_inv]
        calc t_hi * Q_lo⁻¹ ≤ E * E := mul_le_mul ht_hi hQ_inv (by positivity) hE_pos.le
          _ = E ^ 2 := (sq E).symm
      have hmul : (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2) ≤ E ^ 2 * (2 * (10 : ℝ) ^ 6 * E ^ 18) :=
        mul_le_mul htQ hst_ratio (by positivity) (by positivity)
      have hB_le20 : B ≤ E ^ 20 := hB_hi.trans (by simpa using pow_le_pow_right₀ hE_ge1 (by norm_num : 1 ≤ 20))
      have hrew : E ^ 2 * (2 * (10 : ℝ) ^ 6 * E ^ 18) = 2 * (10 : ℝ) ^ 6 * E ^ 20 := by ring
      linarith only [hmul, hB_le20, hrew, hE20]
    · have hv2 : (2 * (B + t_hi) + 1) ^ 2 ≤ (5 * E) ^ 2 := pow_le_pow_left₀ (by positivity) h2V1_hi 2
      have h2a4 : 2 / a ^ 4 ≤ 2 * E ^ 4 := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left ha4_inv (by norm_num)
      have h1 : 2 * m * (2 / a ^ 4) * (2 * (B + t_hi) + 1) ^ 2 ≤
          2 * (1 / 1000) * (2 * E ^ 4) * (5 * E) ^ 2 := by
        have hp1 : 2 * m ≤ 2 * (1 / 1000) := by linarith only [hm_hi]
        exact mul_le_mul (mul_le_mul hp1 h2a4 (by positivity) (by norm_num)) hv2 (by positivity) (by positivity)
      have hrew : 2 * (1 / 1000 : ℝ) * (2 * E ^ 4) * (5 * E) ^ 2 = (1 / 10 : ℝ) * E ^ 6 := by ring
      have hE6_20 : E ^ 6 ≤ E ^ 20 := pow_le_pow_right₀ hE_ge1 (by norm_num)
      have hfin : (1 / 10 : ℝ) * E ^ 6 + 1 ≤ (10 : ℝ) ^ 7 * E ^ 20 := by
        norm_num; linarith only [hE6_20, hE20]
      change 2 * m * (2 / a ^ 4) * (2 * (B + t_hi) + 1) ^ 2 + 1 ≤ (10 : ℝ) ^ 7 * E ^ 20
      linarith only [h1, hrew, hfin]
  set c_min : ℝ := (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2
  have hc_min_lo : 1 / 512 ≤ c_min := by
    dsimp [c_min]
    have hpi : 1 / (8 * (4 : ℝ)) ≤ 1 / (8 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_four])
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsq : ((1 / 2 : ℝ) / 2) ^ 2 ≤ (Real.log 2 / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hlog2]) 2
    have hmul := mul_le_mul hpi hsq (by norm_num) (by positivity)
    have h512 : (1 / 512 : ℝ) = (1 / (8 * (4 : ℝ))) * ((1 / 2 : ℝ) / 2) ^ 2 := by norm_num
    rwa [← h512] at hmul
  have hc_min_pos : 0 < c_min := lt_of_lt_of_le (by norm_num) hc_min_lo
  have hc_min_inv : c_min⁻¹ ≤ 512 := by
    rw [inv_le_comm₀ hc_min_pos (by norm_num)]
    simpa only [one_div] using hc_min_lo
  set Y : ℝ := Real.exp (30 * K)
  have hY_eq : Y = E ^ 30 := by
    dsimp [Y, E]; rw [← Real.exp_nat_mul]; push_cast; ring
  have hY_pos : 0 < Y := Real.exp_pos _
  have hlogY : Real.log Y = 30 * K := Real.log_exp (30 * K)
  have h10_4_E : (10 : ℝ) ^ 4 ≤ E := by norm_num; linarith only [hE_ge]
  have hBtel_hi : prop43BTel a δ B t_hi Q_lo Q_hi ≤ 1350 * K := by
    unfold prop43BTel
    change 9 * Real.log (16 * (18 : ℝ) ^ 4 * r₀) +
      Real.log (((48 * Real.pi / 7) * (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ))) ^ 2) / c_min) +
      2 * Real.log (max 1 ((48 * Real.pi / 7) / c_min)) +
      2 * Real.log (max 1 ((4 * (48 * Real.pi / 7)) / c_min)) +
      2 * Real.log (max 1 (((48 * Real.pi / 7) * (50 * (14 : ℝ)) ^ 2) / c_min)) +
      28 * Real.log (11 + Real.sqrt (400 * t_hi / m) + Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)) + 1 ≤ 1350 * K
    have h1 : 16 * (18 : ℝ) ^ 4 * r₀ ≤ Y := by
      have ha1 : 16 * (18 : ℝ) ^ 4 * r₀ ≤ (10 : ℝ) ^ 16 * E ^ 20 := by
        have hmul_r0 := mul_le_mul_of_nonneg_left hr₀_hi (by norm_num : (0 : ℝ) ≤ 16 * (18 : ℝ) ^ 4)
        have hcoef : 16 * (18 : ℝ) ^ 4 * ((10 : ℝ) ^ 7 * E ^ 20) ≤ (10 : ℝ) ^ 16 * E ^ 20 := by
          have hc1 : 16 * (18 : ℝ) ^ 4 * (10 : ℝ) ^ 7 ≤ (10 : ℝ) ^ 16 := by norm_num
          calc 16 * (18 : ℝ) ^ 4 * ((10 : ℝ) ^ 7 * E ^ 20)
              = (16 * (18 : ℝ) ^ 4 * (10 : ℝ) ^ 7) * E ^ 20 := by ring
            _ ≤ (10 : ℝ) ^ 16 * E ^ 20 := mul_le_mul_of_nonneg_right hc1 (by positivity)
        exact hmul_r0.trans hcoef
      have ha2 : (10 : ℝ) ^ 16 ≤ E ^ 4 := by
        calc (10 : ℝ) ^ 16 = ((10 : ℝ) ^ 4) ^ 4 := by norm_num
          _ ≤ E ^ 4 := pow_le_pow_left₀ (by norm_num) h10_4_E 4
      have ha3 : (10 : ℝ) ^ 16 * E ^ 20 ≤ E ^ 24 := by
        calc (10 : ℝ) ^ 16 * E ^ 20 ≤ E ^ 4 * E ^ 20 := mul_le_mul_of_nonneg_right ha2 (by positivity)
          _ = E ^ 24 := by ring
      rw [hY_eq]
      exact ha1.trans (ha3.trans (pow_le_pow_right₀ hE_ge1 (by norm_num)))
    have hCP_hi : max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ)) ≤
        (10 : ℝ) ^ 5 * E ^ 4 := by
      have hl1 : max 0 (Real.log (2 / a ^ 4)) ≤ 2 * E ^ 4 := by
        apply max_le (by positivity)
        have hpos : 0 < 2 / a ^ 4 := by positivity
        have hle := Real.log_le_sub_one_of_pos hpos
        have h2a : 2 / a ^ 4 ≤ 2 * E ^ 4 := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left ha4_inv (by norm_num)
        linarith only [hle, h2a]
      have hl2 : Real.log ((B + t_hi) + 2) ≤ 2 * E + 2 := by
        have hle := Real.log_le_sub_one_of_pos (by linarith only [hB_lo, ht_hi1] : 0 < (B + t_hi) + 2)
        linarith only [hle, hV_hi]
      have hE4_ge : 1 ≤ E ^ 4 := one_le_pow₀ hE_ge1
      have hE_le_E4 : E ≤ E ^ 4 := by simpa using pow_le_pow_right₀ hE_ge1 (by norm_num : 1 ≤ 4)
      linarith only [hl1, hl2, hE4_ge, hE_le_E4]
    have h2 : (48 * Real.pi / 7) * (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ))) ^ 2 / c_min ≤ Y := by
      have hnn : 0 ≤ max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log ((B + t_hi) + 2) := Real.log_nonneg (by linarith only [hB_lo, ht_hi1])
        have hmax_nn : 0 ≤ max 0 (Real.log (2 / a ^ 4)) := le_max_left _ _
        linarith only [hlog_nn, hmax_nn]
      have hsq : (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ))) ^ 2 ≤
          ((10 : ℝ) ^ 5 * E ^ 4) ^ 2 := pow_le_pow_left₀ hnn hCP_hi 2
      have hpi_fac : 48 * Real.pi / 7 ≤ 30 := by linarith [Real.pi_lt_four]
      rw [div_eq_mul_inv]
      have hprod : (48 * Real.pi / 7) * (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ))) ^ 2 * c_min⁻¹ ≤
          30 * ((10 : ℝ) ^ 5 * E ^ 4) ^ 2 * 512 :=
        mul_le_mul (mul_le_mul hpi_fac hsq (sq_nonneg _) (by norm_num)) hc_min_inv (inv_nonneg.mpr hc_min_pos.le) (by positivity)
      have ha2 : 30 * ((10 : ℝ) ^ 5 * E ^ 4) ^ 2 * 512 ≤ (10 : ℝ) ^ 16 * E ^ 8 := by
        have : 30 * ((10 : ℝ) ^ 5 * E ^ 4) ^ 2 * 512 = 15360 * (10 : ℝ) ^ 10 * E ^ 8 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have ha3 : (10 : ℝ) ^ 16 ≤ E ^ 4 := by
        calc (10 : ℝ) ^ 16 = ((10 : ℝ) ^ 4) ^ 4 := by norm_num
          _ ≤ E ^ 4 := pow_le_pow_left₀ (by norm_num) h10_4_E 4
      have ha4 : (10 : ℝ) ^ 16 * E ^ 8 ≤ E ^ 12 := by
        calc (10 : ℝ) ^ 16 * E ^ 8 ≤ E ^ 4 * E ^ 8 := mul_le_mul_of_nonneg_right ha3 (by positivity)
          _ = E ^ 12 := by ring
      rw [hY_eq]
      exact hprod.trans (ha2.trans (ha4.trans (pow_le_pow_right₀ hE_ge1 (by norm_num))))
    have hconst_Y : (10 : ℝ) ^ 12 ≤ Y := by
      have ha : (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 4) ^ 3 := by norm_num
      rw [ha, hY_eq]
      exact (pow_le_pow_left₀ (by norm_num) h10_4_E 3).trans (pow_le_pow_right₀ hE_ge1 (by norm_num))
    have h3 : max 1 ((48 * Real.pi / 7) / c_min) ≤ Y := by
      refine (max_le (by norm_num) ?_).trans hconst_Y
      rw [div_eq_mul_inv]
      have : (48 * Real.pi / 7) * c_min⁻¹ ≤ 30 * 512 :=
        mul_le_mul (by linarith [Real.pi_lt_four]) hc_min_inv (inv_nonneg.mpr hc_min_pos.le) (by norm_num)
      linarith only [this]
    have h4 : max 1 (4 * (48 * Real.pi / 7) / c_min) ≤ Y := by
      refine (max_le (by norm_num) ?_).trans hconst_Y
      rw [div_eq_mul_inv]
      have : 4 * (48 * Real.pi / 7) * c_min⁻¹ ≤ 120 * 512 :=
        mul_le_mul (by linarith [Real.pi_lt_four]) hc_min_inv (inv_nonneg.mpr hc_min_pos.le) (by norm_num)
      linarith only [this]
    have h5 : max 1 ((48 * Real.pi / 7) * (50 * (14 : ℝ)) ^ 2 / c_min) ≤ Y := by
      refine (max_le (by norm_num) ?_).trans hconst_Y
      rw [div_eq_mul_inv]
      have : (48 * Real.pi / 7) * (50 * (14 : ℝ)) ^ 2 * c_min⁻¹ ≤ 30 * (700 : ℝ) ^ 2 * 512 :=
        mul_le_mul (by linarith [Real.pi_lt_four]) hc_min_inv (inv_nonneg.mpr hc_min_pos.le) (by norm_num)
      norm_num at this ⊢; linarith only [this]
    have h6 : 11 + Real.sqrt (400 * t_hi / m) + Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) ≤ Y := by
      have hsqrt_le : ∀ u : ℝ, 0 ≤ u → Real.sqrt u ≤ u + 1 := fun u hu => by
        rw [Real.sqrt_le_left (by linarith only [hu])]
        nlinarith only [hu]
      have hs1 : Real.sqrt (400 * t_hi / m) ≤ 4 * (10 : ℝ) ^ 5 * E ^ 2 + 1 := by
        refine (hsqrt_le _ (by positivity)).trans ?_
        have htm : 400 * t_hi / m ≤ 400 * E / (E⁻¹ / 1000) :=
          div_le_div₀ (by positivity) (by linarith only [ht_hi]) (by positivity) hm_lo
        have hrew : 400 * E / (E⁻¹ / 1000) = 4 * (10 : ℝ) ^ 5 * E ^ 2 := by
          field_simp [hE_pos.ne']; ring
        linarith only [htm, hrew]
      have hs2 : Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) ≤ (10 : ℝ) ^ 8 := by
        refine (hsqrt_le _ (by positivity)).trans ?_
        rw [div_eq_mul_inv]
        have : 4 * (4 * (48 * Real.pi / 7)) * 72 * c_min⁻¹ ≤ 4 * 120 * 72 * 512 :=
          mul_le_mul (by linarith [Real.pi_lt_four]) hc_min_inv (inv_nonneg.mpr hc_min_pos.le) (by norm_num)
        norm_num at this ⊢; linarith only [this]
      have htot : 11 + Real.sqrt (400 * t_hi / m) + Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) ≤
          (10 : ℝ) ^ 12 * E ^ 2 := by
        have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE_ge1
        linarith only [hs1, hs2, hE2]
      have ha : (10 : ℝ) ^ 12 * E ^ 2 ≤ E ^ 5 := by
        have ha1 : (10 : ℝ) ^ 12 ≤ E ^ 3 := by
          calc (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 4) ^ 3 := by norm_num
            _ ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) h10_4_E 3
        calc (10 : ℝ) ^ 12 * E ^ 2 ≤ E ^ 3 * E ^ 2 := mul_le_mul_of_nonneg_right ha1 (by positivity)
          _ = E ^ 5 := by ring
      rw [hY_eq]
      exact htot.trans (ha.trans (pow_le_pow_right₀ hE_ge1 (by norm_num)))
    have hCP_pos : 0 < max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log ((B + t_hi) + 2) := Real.log_nonneg (by linarith only [hB_lo, ht_hi1])
      have hmax_nn : 0 ≤ max 0 (Real.log (2 / a ^ 4)) := le_max_left _ _
      linarith only [hlog_nn, hmax_nn]
    have hl1 := Real.log_le_log (by positivity) h1
    have hl2 := Real.log_le_log (by positivity) h2
    have hl3 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h3
    have hl4 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h4
    have hl5 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h5
    have hl6 := Real.log_le_log (by positivity) h6
    rw [hlogY] at hl1 hl2 hl3 hl4 hl5 hl6
    calc 9 * Real.log (16 * (18 : ℝ) ^ 4 * r₀) +
        Real.log (((48 * Real.pi / 7) * (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ))) ^ 2) / c_min) +
        2 * Real.log (max 1 ((48 * Real.pi / 7) / c_min)) +
        2 * Real.log (max 1 ((4 * (48 * Real.pi / 7)) / c_min)) +
        2 * Real.log (max 1 (((48 * Real.pi / 7) * (50 * (14 : ℝ)) ^ 2) / c_min)) +
        28 * Real.log (11 + Real.sqrt (400 * t_hi / m) + Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)) + 1
        ≤ 9 * (30 * K) + (30 * K) + 2 * (30 * K) + 2 * (30 * K) + 2 * (30 * K) + 28 * (30 * K) + 1 := by gcongr
      _ ≤ 1350 * K := by linarith only [hK]
  have hCfinal_hi : prop43CFinal a δ B t_lo t_hi Q_lo Q_hi ≤ Real.exp (230 * K) := by
    unfold prop43CFinal
    change max (200 / a * (16 * r₀ + 1)) (8 * Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) + 128 * r₀ + 1) ≤ _
    have hE20_eq : E ^ 20 = Real.exp (20 * K) := by
      dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; ring
    have hr₀_exp : r₀ ≤ Real.exp (22 * K) := by
      have ha : (10 : ℝ) ^ 7 ≤ E ^ 2 := by
        calc (10 : ℝ) ^ 7 ≤ ((10 : ℝ) ^ 4) ^ 2 := by norm_num
          _ ≤ E ^ 2 := pow_le_pow_left₀ (by norm_num) h10_4_E 2
      calc r₀ ≤ (10 : ℝ) ^ 7 * E ^ 20 := hr₀_hi
        _ ≤ E ^ 2 * E ^ 20 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = Real.exp (2 * K) * Real.exp (20 * K) := by
            rw [← hE20_eq]; dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
        _ = Real.exp (22 * K) := by rw [← Real.exp_add]; congr 1; ring
    apply max_le
    · rw [div_eq_mul_inv]
      have h1 : 200 * a⁻¹ * (16 * r₀ + 1) ≤ 200 * E * (17 * Real.exp (22 * K)) := by
        have hr1 : 1 ≤ Real.exp (22 * K) := Real.one_le_exp (by linarith only [hK])
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha_inv (by norm_num))
          (by linarith only [hr₀_exp, hr1]) (by positivity) (by positivity)
      have h2 : (3400 : ℝ) ≤ E := by linarith only [hE_ge]
      calc 200 * a⁻¹ * (16 * r₀ + 1)
          ≤ 3400 * E * Real.exp (22 * K) := by linarith only [h1]
        _ ≤ E * E * Real.exp (22 * K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hE_pos.le) (Real.exp_pos _).le
        _ = Real.exp (24 * K) := by
            dsimp [E]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (230 * K) := Real.exp_le_exp.mpr (by linarith only [hK])
    · have hexp_b : Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) ≤ Real.exp (225 * K) :=
        Real.exp_le_exp.mpr (by linarith only [hBtel_hi])
      have hr225 : Real.exp (22 * K) ≤ Real.exp (225 * K) := Real.exp_le_exp.mpr (by linarith only [hK])
      have h1_225 : 1 ≤ Real.exp (225 * K) := Real.one_le_exp (by linarith only [hK])
      have hsum : 8 * Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) + 128 * r₀ + 1 ≤
          137 * Real.exp (225 * K) := by linarith only [hexp_b, hr₀_exp, hr225, h1_225]
      have h137 : (137 : ℝ) ≤ Real.exp (5 * K) :=
        (by linarith only [hE_ge] : (137 : ℝ) ≤ E).trans (Real.exp_le_exp.mpr (by linarith only [hK]))
      calc 8 * Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) + 128 * r₀ + 1
          ≤ 137 * Real.exp (225 * K) := hsum
        _ ≤ Real.exp (5 * K) * Real.exp (225 * K) := mul_le_mul_of_nonneg_right h137 (Real.exp_pos _).le
        _ = Real.exp (230 * K) := by rw [← Real.exp_add]; congr 1; ring
  unfold prop43MinDeg
  change max 3 (max (a / (50 * r₀) + 3) (max (200 * (16 * r₀ + 2) / a)
    ((200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2) ^ 4))) ≤ _
  have h1000_ge : (20000 : ℝ) ≤ Real.exp (1000 * K) :=
    hE_ge.trans (Real.exp_le_exp.mpr (by linarith only [hK]))
  apply max_le (by linarith only [h1000_ge])
  apply max_le
  · have : a / (50 * r₀) ≤ 1 := div_le_one_of_le₀ (by linarith only [ha_hi, hr₀_ge1]) (by positivity)
    linarith only [this, h1000_ge]
  apply max_le
  · rw [div_eq_mul_inv]
    have ha : (10 : ℝ) ^ 7 ≤ E ^ 2 := by
      calc (10 : ℝ) ^ 7 ≤ ((10 : ℝ) ^ 4) ^ 2 := by norm_num
        _ ≤ E ^ 2 := pow_le_pow_left₀ (by norm_num) h10_4_E 2
    have hr1 : r₀ ≤ Real.exp (22 * K) := by
      calc r₀ ≤ (10 : ℝ) ^ 7 * E ^ 20 := hr₀_hi
        _ ≤ E ^ 2 * E ^ 20 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = Real.exp (22 * K) := by
            dsimp [E]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hr1_ge1 : 1 ≤ Real.exp (22 * K) := Real.one_le_exp (by linarith only [hK])
    have h1 : 200 * (16 * r₀ + 2) * a⁻¹ ≤ 3600 * Real.exp (22 * K) * E :=
      mul_le_mul (by linarith only [hr1, hr1_ge1]) ha_inv (inv_nonneg.mpr ha_pos.le) (by positivity)
    have h2 : 3600 * Real.exp (22 * K) * E ≤ E * Real.exp (22 * K) * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hE_ge]) (Real.exp_pos _).le) hE_pos.le
    have h3 : E * Real.exp (22 * K) * E = Real.exp (24 * K) := by
      dsimp [E]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (h1.trans (h2.trans h3.le)).trans (Real.exp_le_exp.mpr (by linarith only [hK]))
  · have hbase : 200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2 ≤ Real.exp (250 * K) := by
      rw [div_eq_mul_inv]
      have h1 : 200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi * a⁻¹ ≤
          (10 : ℝ) ^ 9 * Real.exp (230 * K) * E :=
        mul_le_mul (mul_le_mul (by norm_num) hCfinal_hi prop43CFinal_pos.le (by norm_num))
          ha_inv (inv_nonneg.mpr ha_pos.le) (by positivity)
      have h10_9 : (10 : ℝ) ^ 9 ≤ E ^ 3 := by
        calc (10 : ℝ) ^ 9 ≤ ((10 : ℝ) ^ 4) ^ 3 := by norm_num
          _ ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) h10_4_E 3
      have h2 : (10 : ℝ) ^ 9 * Real.exp (230 * K) * E ≤ E ^ 3 * Real.exp (230 * K) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10_9 (Real.exp_pos _).le) hE_pos.le
      have h3 : E ^ 3 * Real.exp (230 * K) * E = Real.exp (234 * K) := by
        dsimp [E]; rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4 : 2 * Real.exp (234 * K) ≤ Real.exp (250 * K) := by
        calc 2 * Real.exp (234 * K) ≤ E * Real.exp (234 * K) :=
              mul_le_mul_of_nonneg_right (by linarith only [hE_ge]) (Real.exp_pos _).le
          _ = Real.exp (235 * K) := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (250 * K) := Real.exp_le_exp.mpr (by linarith only [hK])
      have hge2 : 2 ≤ Real.exp (234 * K) := by
        have := hE_ge.trans (Real.exp_le_exp.mpr (by linarith only [hK] : K ≤ 234 * K))
        linarith only [this]
      linarith only [h1, h2, h3, h4, hge2]
    have hcf_nn : 0 ≤ prop43CFinal a δ B t_lo t_hi Q_lo Q_hi := prop43CFinal_pos.le
    calc (200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2) ^ 4
        ≤ (Real.exp (250 * K)) ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
      _ = Real.exp (1000 * K) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma halfplane_schwarz_pick_blaschke {B : ℂ → ℂ} {u : ℝ} (hu : 0 < u)
    (hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1))
    (hB_lt1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B ζ‖ < 1)
    (hB_nz : ∀ ζ ∈ Metric.ball (0 : ℂ) (1 / 2), B ζ ≠ 0)
    (hB0 : ‖B 0‖ = Real.exp (-u)) :
    ‖deriv B 0‖ ≤ 4 * u * Real.exp (-u) := by
  let g : ℂ → ℂ := fun w => B (w / 2)
  have hmaps_half : MapsTo (fun w : ℂ => w / 2) (Metric.ball 0 1) (Metric.ball 0 (1 / 2)) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [norm_div, Complex.norm_ofNat]; linarith only [hw]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hB_diff.comp (differentiableOn_id.div_const 2) (hmaps_half.mono_right (Metric.ball_subset_ball (by norm_num)))
  have hg_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 := fun w hw => hB_nz _ (hmaps_half hw)
  obtain ⟨Λ, hΛ_diff, hΛ_spec⟩ := exists_holomorphic_neg_log_ball zero_lt_one hg_diff hg_nz
  have hΛ_re_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (Λ w).re := fun w hw => by
    rw [(hΛ_spec w hw).2]
    have hlt : ‖g w‖ < 1 := hB_lt1 _ (Metric.ball_subset_ball (by norm_num) (hmaps_half hw))
    have hpos : 0 < ‖g w‖ := norm_pos_iff.mpr (hg_nz w hw)
    exact neg_pos.mpr (Real.log_neg hpos hlt)
  have hΛ0_re : (Λ 0).re = u := by
    have h1 := (hΛ_spec 0 (mem_ball_self zero_lt_one)).2
    dsimp [g] at h1; rw [zero_div, hB0, Real.log_exp, neg_neg] at h1; exact h1
  let C : ℂ → ℂ := fun w => (Λ w - Λ 0) / (Λ w + star (Λ 0))
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, Λ w + star (Λ 0) ≠ 0 := fun w hw h0 => by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith only [hre, hΛ_re_pos w hw, hΛ0_re, hu]
  have hC_diff : DifferentiableOn ℂ C (Metric.ball 0 1) :=
    (hΛ_diff.sub (differentiableOn_const _)).div (hΛ_diff.add (differentiableOn_const _)) hden_ne
  have hC_maps : MapsTo C (Metric.ball 0 1) (Metric.closedBall (C 0) 1) := fun w hw => by
    have hC0 : C 0 = 0 := by simp [C]
    rw [hC0, mem_closedBall_zero_iff]
    dsimp [C]; rw [norm_div]
    change ‖Λ w - Λ 0‖ / ‖Λ w + star (Λ 0)‖ ≤ 1
    rw [div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
    have hsq : ‖Λ w + star (Λ 0)‖ ^ 2 - ‖Λ w - Λ 0‖ ^ 2 = 4 * (Λ w).re * (Λ 0).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have h1 := hΛ_re_pos w hw
    nlinarith only [hsq, h1, hΛ0_re, hu, norm_nonneg (Λ w + star (Λ 0)), norm_nonneg (Λ w - Λ 0)]
  have hC_deriv_le1 : ‖deriv C 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hC_diff hC_maps zero_lt_one
  have hC_deriv_eq : deriv C 0 = deriv Λ 0 / (2 * (u : ℂ)) := by
    have hΛd := (hΛ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hsum0 : Λ 0 + star (Λ 0) = 2 * (u : ℂ) := by
      apply Complex.ext
      · simp [Complex.star_def, hΛ0_re]; ring
      · simp [Complex.star_def]
    have hd := ((hΛd.sub_const (Λ 0)).div (hΛd.add_const (star (Λ 0))) (hden_ne 0 (mem_ball_self zero_lt_one))).deriv
    change deriv ((fun x => Λ x - Λ 0) / fun x => Λ x + star (Λ 0)) 0 = _
    rw [hd, sub_self, zero_mul, sub_zero, hsum0]
    have hu_ne : (2 : ℂ) * (u : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
    field_simp [hu_ne]
  have hΛ'_le : ‖deriv Λ 0‖ ≤ 2 * u := by
    rw [hC_deriv_eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hu.le, div_le_one (by positivity)] at hC_deriv_le1
    exact hC_deriv_le1
  have hg_deriv : deriv B 0 / 2 = -deriv Λ 0 * B 0 := by
    have hBd : HasDerivAt B (deriv B 0) ((0 : ℂ) / 2) := by
      rw [zero_div]
      exact (hB_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hgd1 : HasDerivAt g (deriv B 0 * (1 / 2 : ℂ)) 0 :=
      hBd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).div_const 2 |>.congr_deriv (by ring))
    have hΛd := (hΛ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hexpd : HasDerivAt (fun w => Complex.exp (-Λ w)) (Complex.exp (-Λ 0) * (-deriv Λ 0)) 0 :=
      hΛd.neg.cexp
    have hev : (fun w => Complex.exp (-Λ w)) =ᶠ[𝓝 (0 : ℂ)] g :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (fun w hw => (hΛ_spec w hw).1)
    have heq := (hexpd.congr_of_eventuallyEq hev.symm).unique hgd1
    have hexp0 : Complex.exp (-Λ 0) = B 0 := by
      have := (hΛ_spec 0 (mem_ball_self zero_lt_one)).1
      dsimp [g] at this; rwa [zero_div] at this
    rw [hexp0] at heq
    linear_combination -heq
  have h1 := congrArg norm hg_deriv
  rw [norm_div, Complex.norm_ofNat, norm_mul, norm_neg, hB0, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)] at h1
  calc ‖deriv B 0‖ = ‖deriv Λ 0‖ * Real.exp (-u) * 2 := h1
    _ ≤ (2 * u) * Real.exp (-u) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ'_le (Real.exp_pos _).le) (by norm_num)
    _ = 4 * u * Real.exp (-u) := by ring

set_option maxHeartbeats 1600000 in
theorem blaschke_zero_free_on_half_ball
    {d : ℕ} {P : ℂ[X]} (hP : IsNormalized d P)
    (hweak_crit : ∀ z : ℂ, P.derivative.eval z = 0 → ‖P.eval z‖ ≤ ‖z‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch P f_c 1)
    (hfc_sing : IsFirstSingularTarget P f_c 1 A_d c₁)
    {S u : ℝ} (hS : 100 ≤ S) (hu : 100 ≤ u)
    (hd_big : Real.exp (35000 * (S + u)) ≤ (d : ℝ))
    {φ_V ψ_V : ℂ → ℂ}
    (hφV_diff : DifferentiableOn ℂ φ_V
      (connectedComponentIn (P.eval ⁻¹' Metric.ball A_d (Real.exp (-S)))
        (f_c (((1 - Real.exp (-(S + u)) : ℝ) : ℂ) * A_d))))
    (hψV_diff : DifferentiableOn ℂ ψ_V (Metric.ball 0 1))
    (hφV_bij : BijOn φ_V
      (connectedComponentIn (P.eval ⁻¹' Metric.ball A_d (Real.exp (-S)))
        (f_c (((1 - Real.exp (-(S + u)) : ℝ) : ℂ) * A_d))) (Metric.ball 0 1))
    (hψV_bij : BijOn ψ_V (Metric.ball 0 1)
      (connectedComponentIn (P.eval ⁻¹' Metric.ball A_d (Real.exp (-S)))
        (f_c (((1 - Real.exp (-(S + u)) : ℝ) : ℂ) * A_d))))
    (hψφ : ∀ z ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A_d (Real.exp (-S)))
        (f_c (((1 - Real.exp (-(S + u)) : ℝ) : ℂ) * A_d)), ψ_V (φ_V z) = z)
    (hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ_V (ψ_V ζ) = ζ)
    (hφV_Y0 : φ_V (f_c (((1 - Real.exp (-(S + u)) : ℝ) : ℂ) * A_d)) = 0) :
    ∀ ζ ∈ Metric.ball (0 : ℂ) (1 / 2),
      (P.eval (ψ_V ζ) - A_d) / ((Real.exp (-S) : ℝ) : ℂ) ≠ 0 := by
  set δ : ℝ := Real.exp (-S)
  set x : ℝ := S + u
  have hx_ge : 200 ≤ x := by dsimp [x]; linarith only [hS, hu]
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt : δ < 1 / 100 := by
    dsimp [δ]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (100 : ℝ) < Real.exp 100 := by linarith [Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)]
    have h2 : Real.exp 100 ≤ Real.exp S := Real.exp_le_exp.mpr hS
    linarith only [h1, h2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hd_big
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  set w₀ : ℂ := ((1 - Real.exp (-x) : ℝ) : ℂ) * A_d
  set Y : ℂ := f_c w₀
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ) Y
  have hV_open : IsOpen V := (isOpen_ball.preimage P.continuous).connectedComponentIn
  have hw₀_norm : ‖w₀‖ = 1 - Real.exp (-x) := by
    dsimp [w₀]; rw [norm_mul, Complex.norm_real, hA, mul_one,
      Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hx_ge] : -x < 0)])]
  have hw₀_B : w₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw₀_norm]; linarith [Real.exp_pos (-x)]
  have hPY : P.eval Y = w₀ := hfc_inv.2.2.2.1 w₀ hw₀_B
  have hPY_in : ‖P.eval Y - A_d‖ < δ := by
    rw [hPY]; dsimp [w₀]
    have hsub : ((1 - Real.exp (-x) : ℝ) : ℂ) * A_d - A_d = -(((Real.exp (-x) : ℝ) : ℂ) * A_d) := by
      push_cast; ring
    rw [hsub, norm_neg, norm_mul, hA, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [δ, x]; exact Real.exp_lt_exp.mpr (by linarith only [hu])
  have hY_in_V : Y ∈ V := mem_connectedComponentIn (by simpa [mem_ball, dist_eq_norm] using hPY_in)
  have hψV_0 : ψ_V 0 = Y := by rw [← hφV_Y0]; exact hψφ Y hY_in_V
  have hfc_inj : InjOn f_c (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [← hfc_inv.2.2.2.1 u₁ hu₁, ← hfc_inv.2.2.2.1 u₂ hu₂, heq]
  have hdf_c0 : deriv f_c 0 = 1 := by
    have h1 := (P.hasDerivAt (f_c 0)).comp (0 : ℂ)
      ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
    have h2 : HasDerivAt (fun w => P.eval (f_c w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hfc_inv.2.2.2.1)
    have h3 := h1.unique h2
    simpa [Function.comp_def, hfc_inv.2.2.1, hP.2.2] using h3
  have hY_norm : ‖Y‖ ≤ Real.exp (2 * x) := by
    have hgr := (koebe_growth hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hw₀_B).2
    rw [hw₀_norm] at hgr
    have h1 : 1 - (1 - Real.exp (-x)) = Real.exp (-x) := by ring
    rw [h1] at hgr
    have h2 : (1 - Real.exp (-x)) / (Real.exp (-x)) ^ 2 ≤ 1 / (Real.exp (-x)) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-x)]) (sq_nonneg _)
    have h3 : 1 / (Real.exp (-x)) ^ 2 = Real.exp (2 * x) := by
      rw [sq, ← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring
    exact hgr.trans (h2.trans h3.le)
  have hdf_w0_lo : Real.exp (-x) / 8 ≤ ‖deriv f_c w₀‖ := by
    have hdist := (koebe_distortion hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hw₀_B).1
    rw [hw₀_norm] at hdist
    have h1 : 1 - (1 - Real.exp (-x)) = Real.exp (-x) := by ring
    rw [h1] at hdist
    have h2 : (1 + (1 - Real.exp (-x))) ^ 3 ≤ (2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hx_ge] : -x < 0)])
        (by linarith [Real.exp_pos (-x)]) 3
    have h3 : Real.exp (-x) / (2 : ℝ) ^ 3 ≤ Real.exp (-x) / (1 + (1 - Real.exp (-x))) ^ 3 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (pow_pos (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hx_ge] : -x < 0)]) 3) h2
    norm_num at h3; exact h3.trans hdist
  have hPY'_df : P.derivative.eval Y * deriv f_c w₀ = 1 := by
    have h1 := (P.hasDerivAt Y).comp w₀ ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds hw₀_B)).hasDerivAt)
    have h2 : HasDerivAt (fun w => P.eval (f_c w)) 1 w₀ :=
      (hasDerivAt_id w₀).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀_B) hfc_inv.2.2.2.1)
    simpa [Function.comp_def] using h1.unique h2
  have hPY'_hi : ‖P.derivative.eval Y‖ ≤ 8 * Real.exp x := by
    have h1 := congrArg norm hPY'_df
    rw [norm_mul, norm_one] at h1
    have hdf_pos : 0 < ‖deriv f_c w₀‖ := lt_of_lt_of_le (by positivity) hdf_w0_lo
    have h2 : ‖P.derivative.eval Y‖ = 1 / ‖deriv f_c w₀‖ := eq_one_div_of_mul_eq_one_left h1
    rw [h2]
    have h3 : 1 / ‖deriv f_c w₀‖ ≤ 1 / (Real.exp (-x) / 8) :=
      one_div_le_one_div_of_le (by positivity) hdf_w0_lo
    have h4 : 1 / (Real.exp (-x) / 8) = 8 * Real.exp x := by
      rw [div_div_eq_mul_div, one_mul, div_eq_mul_inv, Real.exp_neg, inv_inv]
    exact h3.trans h4.le
  have h0_not_V : (0 : ℂ) ∉ V := fun h0V => by
    have h0b := connectedComponentIn_subset _ _ h0V
    rw [mem_preimage, mem_ball, dist_eq_norm, hP.2.1, zero_sub, norm_neg, hA] at h0b
    linarith only [h0b, hδ_lt]
  have hdψ0_ne : deriv ψ_V 0 ≠ 0 :=
    deriv_ne_zero_of_injOn isOpen_ball hψV_diff hψV_bij.injOn 0 (mem_ball_self zero_lt_one)
  have hdψ0_hi : ‖deriv ψ_V 0‖ ≤ 4 * Real.exp (2 * x) := by
    let g_ψ : ℂ → ℂ := fun ζ => (ψ_V ζ - Y) / deriv ψ_V 0
    have hg_diff : DifferentiableOn ℂ g_ψ (Metric.ball 0 1) :=
      (hψV_diff.sub (differentiableOn_const Y)).div_const _
    have hg_inj : InjOn g_ψ (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      hψV_bij.injOn hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ hdψ0_ne).mp heq))
    have hg0 : g_ψ 0 = 0 := by simp [g_ψ, hψV_0]
    have hdg0 : deriv g_ψ 0 = 1 := by
      have h1 := (((hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt.sub_const Y).div_const (deriv ψ_V 0)).deriv
      change deriv g_ψ 0 = 1; rw [h1, div_self hdψ0_ne]
    have hnot_img : -Y / deriv ψ_V 0 ∉ g_ψ '' Metric.ball (0 : ℂ) 1 := by
      rintro ⟨ζ, hζ, heq⟩
      dsimp [g_ψ] at heq
      have h1 : ψ_V ζ - Y = -Y := (div_left_inj₀ hdψ0_ne).mp heq
      have h2 : ψ_V ζ = 0 := by linear_combination h1
      exact h0_not_V (h2 ▸ hψV_bij.mapsTo hζ)
    have hge : (1 / 4 : ℝ) ≤ ‖-Y / deriv ψ_V 0‖ := by
      by_contra hlt; push Not at hlt
      exact hnot_img (DUKSB.koebe_quarter (hg_diff.analyticOnNhd isOpen_ball) hg_inj hg0 hdg0
        (by rwa [mem_ball_zero_iff]))
    rw [norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.mpr hdψ0_ne)] at hge
    linarith only [hge, hY_norm]
  have hdψ_dφ : deriv ψ_V 0 * deriv φ_V Y = 1 := by
    have h1 := ((hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
    rw [← hφV_Y0] at h1
    have hcomp := h1.comp Y ((hφV_diff.differentiableAt (hV_open.mem_nhds hY_in_V)).hasDerivAt)
    have hid : HasDerivAt (fun z => ψ_V (φ_V z)) 1 Y :=
      (hasDerivAt_id Y).congr_of_eventuallyEq (Filter.eventually_of_mem (hV_open.mem_nhds hY_in_V) hψφ)
    simpa [Function.comp_def, hφV_Y0] using hcomp.unique hid
  let B_d : ℂ → ℂ := fun ζ => (P.eval (ψ_V ζ) - A_d) / (δ : ℂ)
  have hB_diff : DifferentiableOn ℂ B_d (Metric.ball 0 1) :=
    ((P.differentiable.differentiableOn.comp hψV_diff (mapsTo_univ _ _)).sub (differentiableOn_const A_d)).div_const _
  have hB_lt1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B_d ζ‖ < 1 := fun ζ hζ => by
    dsimp [B_d]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, div_lt_one hδ_pos]
    simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ (hψV_bij.mapsTo hζ)
  have hB'_formula : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      deriv B_d ζ = P.derivative.eval (ψ_V ζ) * deriv ψ_V ζ / (δ : ℂ) := fun ζ hζ => by
    have h1 := ((P.hasDerivAt (ψ_V ζ)).comp ζ
      ((hψV_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt)).sub_const A_d |>.div_const (δ : ℂ)
    exact h1.deriv
  have hdB0_lo : Real.exp (-u) / 8 ≤ ‖deriv B_d 0‖ := by
    have hball_w0_B : Metric.ball w₀ (Real.exp (-x)) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_ball_zero_iff]
      have h1 : ‖w - w₀‖ < Real.exp (-x) := by simpa [mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by ring_nf
        _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
        _ < (1 - Real.exp (-x)) + Real.exp (-x) := by rw [hw₀_norm]; linarith only [h1]
        _ = 1 := by ring
    have himg_V : f_c '' Metric.ball w₀ (Real.exp (-x)) ⊆ V := by
      have hconn : IsPreconnected (f_c '' Metric.ball w₀ (Real.exp (-x))) :=
        (convex_ball w₀ (Real.exp (-x))).isPreconnected.image f_c (hfc_inv.2.1.continuousOn.mono hball_w0_B)
      have hsub : f_c '' Metric.ball w₀ (Real.exp (-x)) ⊆ P.eval ⁻¹' Metric.ball A_d δ := by
        rintro _ ⟨w, hw, rfl⟩
        rw [mem_preimage, mem_ball, dist_eq_norm, hfc_inv.2.2.2.1 w (hball_w0_B hw)]
        have h1 : ‖w - w₀‖ < Real.exp (-x) := by simpa [mem_ball, dist_eq_norm] using hw
        have h2 : ‖w₀ - A_d‖ = Real.exp (-x) := by
          dsimp [w₀]
          have : ((1 - Real.exp (-x) : ℝ) : ℂ) * A_d - A_d = -(((Real.exp (-x) : ℝ) : ℂ) * A_d) := by push_cast; ring
          rw [this, norm_neg, norm_mul, hA, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have htri : ‖w - A_d‖ ≤ ‖w - w₀‖ + ‖w₀ - A_d‖ := by
          calc ‖w - A_d‖ = ‖(w - w₀) + (w₀ - A_d)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have h2ex_lt : 2 * Real.exp (-x) < δ := by
          dsimp [δ, x]; rw [neg_add, Real.exp_add, mul_comm (Real.exp (-S)), ← mul_assoc]
          have h2eu : 2 * Real.exp (-u) < 1 := by
            rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos u), one_mul]
            have : (100 : ℝ) < Real.exp u :=
              (by linarith [Real.add_one_lt_exp (by norm_num : (100 : ℝ) ≠ 0)] : (100 : ℝ) < Real.exp 100).trans_le
                (Real.exp_le_exp.mpr hu)
            linarith only [this]
          nlinarith only [h2eu, Real.exp_pos (-S)]
        linarith only [htri, h1, h2, h2ex_lt]
      exact hconn.subset_connectedComponentIn ⟨w₀, mem_ball_self (Real.exp_pos _), rfl⟩ hsub
    have hk4 := (koebe_quarter_general (Real.exp_pos (-x)) (hfc_inv.2.1.mono hball_w0_B) (hfc_inj.mono hball_w0_B)).trans himg_V
    set r_in : ℝ := Real.exp (-x) * ‖deriv f_c w₀‖ / 8
    have hrin_pos : 0 < r_in := by
      dsimp [r_in]; exact div_pos (mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by positivity) hdf_w0_lo)) (by norm_num)
    have hcb_V : Metric.closedBall Y r_in ⊆ V :=
      (closedBall_subset_ball (by
        have hpos : 0 < Real.exp (-x) * ‖deriv f_c w₀‖ :=
          mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by positivity) hdf_w0_lo)
        dsimp [r_in]; linarith only [hpos])).trans hk4
    have hdφ_le : ‖deriv φ_V Y‖ ≤ 1 / r_in := by
      have hdiff_cl : DiffContOnCl ℂ φ_V (Metric.ball Y r_in) :=
        ⟨hφV_diff.mono (ball_subset_closedBall.trans hcb_V),
          (hφV_diff.mono hcb_V).continuousOn.mono closure_ball_subset_closedBall⟩
      have hsph : ∀ z ∈ Metric.sphere Y r_in, ‖φ_V z‖ ≤ 1 := fun z hz =>
        (mem_ball_zero_iff.mp (hφV_bij.mapsTo (hcb_V (sphere_subset_closedBall hz)))).le
      simpa [div_eq_inv_mul] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrin_pos hdiff_cl hsph
    have hprod_one : ‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ * ‖deriv f_c w₀‖ * ‖deriv φ_V Y‖ = 1 := by
      have h1 := congrArg norm hPY'_df; rw [norm_mul, norm_one] at h1
      have h2 := congrArg norm hdψ_dφ; rw [norm_mul, norm_one] at h2
      calc ‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ * ‖deriv f_c w₀‖ * ‖deriv φ_V Y‖
          = (‖P.derivative.eval Y‖ * ‖deriv f_c w₀‖) * (‖deriv ψ_V 0‖ * ‖deriv φ_V Y‖) := by ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1
    rw [hB'_formula 0 (mem_ball_self zero_lt_one), hψV_0, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, le_div_iff₀ hδ_pos]
    have hdφ_pos : 0 < ‖deriv φ_V Y‖ := by
      by_contra h0; push Not at h0
      have h1 : ‖deriv φ_V Y‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [h1, mul_zero] at hprod_one; norm_num at hprod_one
    have hrin_le : r_in * ‖deriv φ_V Y‖ ≤ 1 := (le_div_iff₀' hrin_pos).mp hdφ_le
    have hkey : Real.exp (-x) / 8 ≤ ‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ := by
      calc Real.exp (-x) / 8
          = (Real.exp (-x) / 8) * 1 := (mul_one _).symm
        _ = (Real.exp (-x) / 8) * (‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ * ‖deriv f_c w₀‖ * ‖deriv φ_V Y‖) := by
            rw [hprod_one]
        _ = (‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖) * (r_in * ‖deriv φ_V Y‖) := by dsimp [r_in]; ring
        _ ≤ (‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖) * 1 :=
            mul_le_mul_of_nonneg_left hrin_le (by positivity)
        _ = ‖P.derivative.eval Y‖ * ‖deriv ψ_V 0‖ := mul_one _
    have hexp_split : Real.exp (-u) / 8 * δ = Real.exp (-x) / 8 := by
      dsimp [δ, x]; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    rwa [hexp_split]
  have hdψ0_lo : Real.exp (-2 * x) / 64 ≤ ‖deriv ψ_V 0‖ := by
    have h1 := hdB0_lo
    rw [hB'_formula 0 (mem_ball_self zero_lt_one), hψV_0, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, le_div_iff₀ hδ_pos] at h1
    have h2 : Real.exp (-u) / 8 * δ ≤ (8 * Real.exp x) * ‖deriv ψ_V 0‖ :=
      h1.trans (mul_le_mul_of_nonneg_right hPY'_hi (norm_nonneg _))
    have h3 : Real.exp (-u) / 8 * δ = Real.exp (-x) / 8 := by
      dsimp [δ, x]; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    rw [h3] at h2
    have h4 := (div_le_iff₀' (by positivity : 0 < 8 * Real.exp x)).mpr h2
    have h5 : (Real.exp (-x) / 8) / (8 * Real.exp x) = Real.exp (-2 * x) / 64 := by
      have : (Real.exp (-x) / 8) / (8 * Real.exp x) = (Real.exp (-x) / Real.exp x) / 64 := by ring
      rw [this, ← Real.exp_sub]; congr 2; ring
    rwa [h5] at h4
  have hψ_78_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) (7 / 8), ‖ψ_V ζ‖ ≤ 225 * Real.exp (2 * x) := fun ζ hζ => by
    let g_ψ : ℂ → ℂ := fun w => (ψ_V w - Y) / deriv ψ_V 0
    have hg_diff : DifferentiableOn ℂ g_ψ (Metric.ball 0 1) :=
      (hψV_diff.sub (differentiableOn_const Y)).div_const _
    have hg_inj : InjOn g_ψ (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      hψV_bij.injOn hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ hdψ0_ne).mp heq))
    have hg0 : g_ψ 0 = 0 := by simp [g_ψ, hψV_0]
    have hdg0 : deriv g_ψ 0 = 1 := by
      have h1 := (((hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt.sub_const Y).div_const (deriv ψ_V 0)).deriv
      change deriv g_ψ 0 = 1; rw [h1, div_self hdψ0_ne]
    have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hζ
    have hgr := (koebe_growth hg_diff hg_inj hg0 hdg0 hζ1).2
    dsimp [g_ψ] at hgr
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hdψ0_ne)] at hgr
    have hζ_lt : ‖ζ‖ < 7 / 8 := mem_ball_zero_iff.mp hζ
    have h56 : ‖ζ‖ / (1 - ‖ζ‖) ^ 2 ≤ 56 := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hζ_lt]))]
      have h1 : (1 / 8 : ℝ) ^ 2 ≤ (1 - ‖ζ‖) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hζ_lt]) 2
      nlinarith only [h1, hζ_lt, norm_nonneg ζ]
    have hdiff_le : ‖ψ_V ζ - Y‖ ≤ 224 * Real.exp (2 * x) := by
      calc ‖ψ_V ζ - Y‖ ≤ (‖ζ‖ / (1 - ‖ζ‖) ^ 2) * ‖deriv ψ_V 0‖ := hgr
        _ ≤ 56 * (4 * Real.exp (2 * x)) :=
            mul_le_mul h56 hdψ0_hi (norm_nonneg _) (by norm_num)
        _ = 224 * Real.exp (2 * x) := by ring
    calc ‖ψ_V ζ‖ = ‖Y + (ψ_V ζ - Y)‖ := by ring_nf
      _ ≤ ‖Y‖ + ‖ψ_V ζ - Y‖ := norm_add_le _ _
      _ ≤ 225 * Real.exp (2 * x) := by linarith only [hY_norm, hdiff_le]
  have hB'_nz_78 : ∀ ζ ∈ Metric.ball (0 : ℂ) (7 / 8), deriv B_d ζ ≠ 0 := fun ζ hζ => by
    have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hζ
    rw [hB'_formula ζ hζ1]
    have hdψ_nz : deriv ψ_V ζ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψV_diff hψV_bij.injOn ζ hζ1
    refine div_ne_zero (mul_ne_zero ?_ hdψ_nz) (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
    intro hcrit
    have hzV : ψ_V ζ ∈ V := hψV_bij.mapsTo hζ1
    have hPb : ‖P.eval (ψ_V ζ) - A_d‖ < δ := by
      simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hzV
    have hP_lo : 1 - δ < ‖P.eval (ψ_V ζ)‖ := by
      have htri := norm_sub_norm_le A_d (P.eval (ψ_V ζ))
      rw [norm_sub_rev, hA] at htri; linarith only [htri, hPb]
    have hnorm_lo : (1 - δ) * (d : ℝ) < ‖ψ_V ζ‖ :=
      (lt_div_iff₀ hd_pos).mp (lt_of_lt_of_le hP_lo (hweak_crit (ψ_V ζ) hcrit))
    have hd_half : (d : ℝ) / 2 ≤ (1 - δ) * (d : ℝ) := by
      have : (1 / 2 : ℝ) ≤ 1 - δ := by linarith only [hδ_lt]
      nlinarith only [this, hd_pos]
    have h225_lt : 225 * Real.exp (2 * x) < (d : ℝ) / 2 := by
      have h450 : (450 : ℝ) < Real.exp x := by
        have h1 : (450 : ℝ) < Real.exp 10 := by linarith [exp_ten_ge_20000]
        exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr (by linarith only [hx_ge]))
      have hmul : 450 * Real.exp (2 * x) < Real.exp (35000 * x) := by
        calc 450 * Real.exp (2 * x) < Real.exp x * Real.exp (2 * x) :=
              mul_lt_mul_of_pos_right h450 (Real.exp_pos _)
          _ = Real.exp (3 * x) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (35000 * x) := Real.exp_le_exp.mpr (by linarith only [hx_ge])
      have hd_big' : Real.exp (35000 * x) ≤ (d : ℝ) := hd_big
      linarith only [hmul, hd_big']
    have hbd := hψ_78_bound ζ hζ
    linarith only [hnorm_lo, hd_half, h225_lt, hbd]
  have hdB_le8 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (3 / 4), ‖deriv B_d ζ‖ ≤ 8 := fun ζ hζ => by
    have hsub : Metric.closedBall ζ (1 / 8) ⊆ Metric.ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_ball_zero_iff]
      have h1 : ‖w - ζ‖ ≤ 1 / 8 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖ζ‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hζ
      calc ‖w‖ = ‖ζ + (w - ζ)‖ := by ring_nf
        _ ≤ ‖ζ‖ + ‖w - ζ‖ := norm_add_le _ _
        _ < 1 := by linarith only [h1, h2]
    have hdiff_cl : DiffContOnCl ℂ B_d (Metric.ball ζ (1 / 8)) :=
      ⟨hB_diff.mono (ball_subset_closedBall.trans hsub),
        (hB_diff.mono hsub).continuousOn.mono closure_ball_subset_closedBall⟩
    have hsph : ∀ w ∈ Metric.sphere ζ (1 / 8), ‖B_d w‖ ≤ 1 := fun w hw =>
      (hB_lt1 w (hsub (sphere_subset_closedBall hw))).le
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8) hdiff_cl hsph
    norm_num at h1; exact h1
  have hd2B_le64 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (5 / 8), ‖deriv (deriv B_d) ζ‖ ≤ 64 := fun ζ hζ => by
    have hsub_34 : Metric.closedBall ζ (1 / 8) ⊆ Metric.closedBall (0 : ℂ) (3 / 4) := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖w - ζ‖ ≤ 1 / 8 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖ζ‖ ≤ 5 / 8 := mem_closedBall_zero_iff.mp hζ
      calc ‖w‖ = ‖ζ + (w - ζ)‖ := by ring_nf
        _ ≤ ‖ζ‖ + ‖w - ζ‖ := norm_add_le _ _
        _ ≤ 3 / 4 := by linarith only [h1, h2]
    have hdB_diff : DifferentiableOn ℂ (deriv B_d) (Metric.ball 0 1) :=
      (hB_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hsub1 : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ Metric.ball (0 : ℂ) 1 :=
      closedBall_subset_ball (by norm_num)
    have hdiff_cl : DiffContOnCl ℂ (deriv B_d) (Metric.ball ζ (1 / 8)) :=
      ⟨hdB_diff.mono (ball_subset_closedBall.trans (hsub_34.trans hsub1)),
        (hdB_diff.mono (hsub_34.trans hsub1)).continuousOn.mono closure_ball_subset_closedBall⟩
    have hsph : ∀ w ∈ Metric.sphere ζ (1 / 8), ‖deriv B_d w‖ ≤ 8 := fun w hw =>
      hdB_le8 w (hsub_34 (sphere_subset_closedBall hw))
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8) hdiff_cl hsph
    norm_num at h1; exact h1
  set η₁ : ℝ := Real.exp (-12 * u)
  have hη₁_pos : 0 < η₁ := Real.exp_pos _
  have hdB_ge_η₁ : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (5 / 8), η₁ ≤ ‖deriv B_d ζ‖ := by
    let h_dB : ℂ → ℂ := fun ζ => deriv B_d ζ / 16
    have hh_diff : DifferentiableOn ℂ h_dB (Metric.ball 0 (3 / 4)) :=
      (((hB_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn).mono
        (Metric.ball_subset_ball (by norm_num))).div_const 16
    have hh_nz : ∀ ζ ∈ Metric.ball (0 : ℂ) (3 / 4), h_dB ζ ≠ 0 := fun ζ hζ =>
      div_ne_zero (hB'_nz_78 ζ (Metric.ball_subset_ball (by norm_num) hζ)) (by norm_num)
    obtain ⟨H, hH_diff, hH_spec⟩ := exists_holomorphic_neg_log_ball (by norm_num : (0 : ℝ) < 3 / 4) hh_diff hh_nz
    have hH_re_nn : ∀ ζ ∈ Metric.ball (0 : ℂ) (3 / 4), 0 ≤ (H ζ).re := fun ζ hζ => by
      rw [(hH_spec ζ hζ).2]
      have hle : ‖h_dB ζ‖ ≤ 1 / 2 := by
        dsimp [h_dB]; rw [norm_div, Complex.norm_ofNat]
        linarith [hdB_le8 ζ (ball_subset_closedBall hζ)]
      have hpos : 0 < ‖h_dB ζ‖ := norm_pos_iff.mpr (hh_nz ζ hζ)
      exact neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith only [hle]))
    have hH0_pos : 0 < (H 0).re := by
      rw [(hH_spec 0 (mem_ball_self (by norm_num))).2]
      have hle : ‖h_dB 0‖ ≤ 1 / 2 := by
        dsimp [h_dB]; rw [norm_div, Complex.norm_ofNat]
        linarith [hdB_le8 0 (mem_closedBall_self (by norm_num))]
      have hpos : 0 < ‖h_dB 0‖ := norm_pos_iff.mpr (hh_nz 0 (mem_ball_self (by norm_num)))
      exact neg_pos.mpr (Real.log_neg hpos (by linarith only [hle]))
    have hH0_hi : (H 0).re ≤ u + 5 := by
      rw [(hH_spec 0 (mem_ball_self (by norm_num))).2]
      have hlo : Real.exp (-u) / 128 ≤ ‖h_dB 0‖ := by
        dsimp [h_dB]; rw [norm_div, Complex.norm_ofNat]; linarith only [hdB0_lo]
      have hlog := Real.log_le_log (by positivity) hlo
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
      have hlog128 : Real.log 128 ≤ 5 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : (20000 : ℝ) ≤ Real.exp 10 := exp_ten_ge_20000
        have hsq : Real.exp 10 = (Real.exp 5) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [hsq] at this
        nlinarith only [this, Real.exp_pos 5]
      linarith only [hlog, hlog128]
    intro ζ hζ
    have hζ34 : ζ ∈ Metric.ball (0 : ℂ) (3 / 4) := closedBall_subset_ball (by norm_num) hζ
    have hharn := (harnack_re_holomorphic_ball (by norm_num : (0 : ℝ) < 3 / 4) hH_diff hH_re_nn hH0_pos ζ hζ34).2
    have hζ_le : ‖ζ‖ ≤ 5 / 8 := mem_closedBall_zero_iff.mp hζ
    have hrat : (3 / 4 + ‖ζ‖) / (3 / 4 - ‖ζ‖) ≤ 11 := by
      rw [div_le_iff₀ (by linarith only [hζ_le])]; linarith only [hζ_le]
    have hH_le : (H ζ).re ≤ 12 * u := by
      have h1 : (H ζ).re ≤ 11 * (u + 5) :=
        hharn.trans (mul_le_mul hrat hH0_hi hH0_pos.le (by norm_num))
      linarith only [h1, hu]
    have hnorm_eq : ‖deriv B_d ζ‖ = 16 * Real.exp (-(H ζ).re) := by
      have h1 := congrArg norm (hH_spec ζ hζ34).1
      rw [Complex.norm_exp, Complex.neg_re] at h1
      dsimp [h_dB] at h1; rw [norm_div, Complex.norm_ofNat] at h1
      linarith only [h1]
    rw [hnorm_eq]; dsimp [η₁]
    calc Real.exp (-12 * u) ≤ Real.exp (-(H ζ).re) := Real.exp_le_exp.mpr (by linarith only [hH_le])
      _ ≤ 16 * Real.exp (-(H ζ).re) := by linarith [Real.exp_pos (-(H ζ).re)]
  intro ζs hζs hB_zero
  have hζ_le12 : ‖ζs‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hζs).le
  have hζ_58 : ζs ∈ Metric.closedBall (0 : ℂ) (5 / 8) :=
    mem_closedBall_zero_iff.mpr (by linarith only [hζ_le12])
  set zs : ℂ := ψ_V ζs
  have hzs_V : zs ∈ V := hψV_bij.mapsTo (Metric.ball_subset_ball (by norm_num) hζs)
  have hPzs : P.eval zs = A_d :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hB_zero).resolve_right (Complex.ofReal_ne_zero.mpr hδ_pos.ne'))
  have hP'zs_ne : P.derivative.eval zs ≠ 0 := by
    have h1 := hB'_nz_78 ζs (Metric.ball_subset_ball (by norm_num) hζs)
    rw [hB'_formula ζs (Metric.ball_subset_ball (by norm_num) hζs)] at h1
    intro h0; rw [h0, zero_mul, zero_div] at h1; exact h1 rfl
  set α_B : ℂ := deriv B_d ζs
  have hαB_lo : η₁ ≤ ‖α_B‖ := hdB_ge_η₁ ζs (mem_closedBall_zero_iff.mpr (by linarith only [hζ_le12]))
  have hαB_hi : ‖α_B‖ ≤ 8 := hdB_le8 ζs (mem_closedBall_zero_iff.mpr (by linarith only [hζ_le12]))
  have hαB_ne : α_B ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hη₁_pos hαB_lo)
  set R_loc : ℝ := η₁ / 128
  have hRloc_pos : 0 < R_loc := by dsimp [R_loc]; positivity
  have hη₁_le1 : η₁ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu])
  have hRloc_lt : R_loc < 1 / 8 := by dsimp [R_loc]; linarith only [hη₁_le1]
  have hshift_58 : ∀ u_c ∈ Metric.ball (0 : ℂ) R_loc, ζs + u_c ∈ Metric.closedBall (0 : ℂ) (5 / 8) := fun u_c hu_c => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖u_c‖ < R_loc := mem_ball_zero_iff.mp hu_c
    calc ‖ζs + u_c‖ ≤ ‖ζs‖ + ‖u_c‖ := norm_add_le _ _
      _ ≤ 5 / 8 := by linarith only [hζ_le12, h1, hRloc_lt]
  let f_loc : ℂ → ℂ := fun u_c => B_d (ζs + u_c) / α_B
  have hfloc_diff : DifferentiableOn ℂ f_loc (Metric.ball 0 R_loc) :=
    (hB_diff.comp ((differentiableOn_const ζs).add differentiableOn_id)
      (fun u_c hu_c => closedBall_subset_ball (by norm_num) (hshift_58 u_c hu_c))).div_const α_B
  have hfloc_0 : f_loc 0 = 0 := by dsimp [f_loc, B_d]; rw [add_zero, hB_zero, zero_div]
  have hfloc_deriv : ∀ u_c ∈ Metric.ball (0 : ℂ) R_loc, ‖deriv f_loc u_c - 1‖ ≤ 1 / 2 := fun u_c hu_c => by
    have hz_in : ζs + u_c ∈ Metric.ball (0 : ℂ) 1 :=
      closedBall_subset_ball (by norm_num) (hshift_58 u_c hu_c)
    have hdf : deriv f_loc u_c = deriv B_d (ζs + u_c) / α_B := by
      have h1 := ((hB_diff.differentiableAt (isOpen_ball.mem_nhds hz_in)).hasDerivAt.comp u_c
        ((hasDerivAt_id u_c).const_add ζs)).div_const α_B
      simpa [f_loc, Function.comp_def] using h1.deriv
    rw [hdf]
    have hrew : deriv B_d (ζs + u_c) / α_B - 1 = (deriv B_d (ζs + u_c) - deriv B_d ζs) / α_B := by
      rw [sub_div]; dsimp [α_B]; rw [div_self hαB_ne]
    rw [hrew, norm_div, div_le_iff₀ (lt_of_lt_of_le hη₁_pos hαB_lo)]
    have hdB_an := (hB_diff.analyticOnNhd isOpen_ball).deriv
    have hseg : ∀ t ∈ Metric.closedBall (0 : ℂ) (5 / 8),
        HasDerivWithinAt (deriv B_d) (deriv (deriv B_d) t) (Metric.closedBall 0 (5 / 8)) t := fun t ht =>
      (hdB_an t (closedBall_subset_ball (by norm_num) ht)).differentiableAt.hasDerivAt.hasDerivWithinAt
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hseg hd2B_le64
      (convex_closedBall 0 (5 / 8)) hζ_58
      (hshift_58 u_c hu_c)
    rw [add_sub_cancel_left] at hlip
    have hu_lt : ‖u_c‖ < η₁ / 128 := mem_ball_zero_iff.mp hu_c
    linarith only [hlip, hu_lt, hαB_lo]
  obtain ⟨_, g_loc, hg_loc0, hg_loc_diff, hg_loc_spec, _, _⟩ :=
    holomorphic_quantitative_inverse hRloc_pos hfloc_diff hfloc_0 hfloc_deriv
  set t_lo : ℝ := δ * ‖α_B‖ * (R_loc / 2)
  have ht_lo_pos : 0 < t_lo := by dsimp [t_lo]; positivity
  have ht_lo_le1 : t_lo ≤ 1 := by
    dsimp [t_lo]
    have h1 : δ * ‖α_B‖ ≤ 1 * 8 := mul_le_mul (by linarith only [hδ_lt]) hαB_hi (norm_nonneg _) zero_le_one
    have h2 : R_loc / 2 ≤ 1 / 16 := by linarith only [hRloc_lt]
    nlinarith only [h1, h2, hRloc_pos, hδ_pos]
  have ht_lo_ge : Real.exp (-35 * x) ≤ t_lo := by
    dsimp [t_lo, R_loc, η₁, δ]
    have h1 : Real.exp (-S) * η₁ * (η₁ / 256) ≤ Real.exp (-S) * ‖α_B‖ * (η₁ / 128 / 2) := by
      have : η₁ / 128 / 2 = η₁ / 256 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαB_lo (Real.exp_pos _).le) (by dsimp [η₁]; positivity)
    have h256 : (256 : ℝ) ≤ Real.exp x := by
      have : (256 : ℝ) ≤ Real.exp 10 := by linarith [exp_ten_ge_20000]
      exact this.trans (Real.exp_le_exp.mpr (by linarith only [hx_ge]))
    have h2 : Real.exp (-S - 24 * u - x) ≤ Real.exp (-S) * Real.exp (-12 * u) * (Real.exp (-12 * u) / 256) := by
      have ha : Real.exp (-12 * u) / Real.exp x ≤ Real.exp (-12 * u) / 256 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h256
      have hb : Real.exp (-S - 24 * u - x) = Real.exp (-S) * Real.exp (-12 * u) * (Real.exp (-12 * u) / Real.exp x) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hb]; exact mul_le_mul_of_nonneg_left ha (by positivity)
    have h3 : Real.exp (-35 * x) ≤ Real.exp (-S - 24 * u - x) :=
      Real.exp_le_exp.mpr (by dsimp [x]; linarith only [hS, hu])
    exact h3.trans (h2.trans h1)
  let ψ_loc : ℂ → ℂ := fun w => ψ_V (ζs + g_loc ((w - A_d) / ((δ : ℂ) * α_B)))
  have hmaps_w : MapsTo (fun w : ℂ => (w - A_d) / ((δ : ℂ) * α_B)) (Metric.ball A_d t_lo)
      (Metric.ball 0 (R_loc / 2)) := fun w hw => by
    rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hw_lt : ‖w - A_d‖ < δ * ‖α_B‖ * (R_loc / 2) := by simpa [mem_ball, dist_eq_norm, t_lo] using hw
    exact (div_lt_iff₀' (mul_pos hδ_pos (lt_of_lt_of_le hη₁_pos hαB_lo))).mpr hw_lt
  have hmaps_g : MapsTo (fun w : ℂ => ζs + g_loc ((w - A_d) / ((δ : ℂ) * α_B))) (Metric.ball A_d t_lo)
      (Metric.ball 0 1) := fun w hw =>
    closedBall_subset_ball (by norm_num) (hshift_58 _ (hg_loc_spec _ (hmaps_w hw)).1)
  have hψloc_diff : DifferentiableOn ℂ ψ_loc (Metric.ball (P.eval zs) t_lo) := by
    rw [hPzs]
    exact hψV_diff.comp ((differentiableOn_const ζs).add
      (hg_loc_diff.comp ((differentiableOn_id.sub (differentiableOn_const A_d)).div_const _) hmaps_w)) hmaps_g
  have hψloc_y : ψ_loc (P.eval zs) = zs := by
    rw [hPzs]; dsimp [ψ_loc, zs]; rw [sub_self, zero_div, hg_loc0, add_zero]
  have hψloc_inv : ∀ w ∈ Metric.ball (P.eval zs) t_lo, P.eval (ψ_loc w) = w := fun w hw => by
    rw [hPzs] at hw
    have h1 := (hg_loc_spec _ (hmaps_w hw)).2.1
    dsimp [f_loc, B_d] at h1
    have h2 : (P.eval (ψ_loc w) - A_d) / (δ : ℂ) = ((w - A_d) / ((δ : ℂ) * α_B)) * α_B :=
      (div_eq_iff hαB_ne).mp h1
    have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have h3 : (P.eval (ψ_loc w) - A_d) / (δ : ℂ) = (w - A_d) / (δ : ℂ) := by
      rw [h2]; field_simp [hδ_ne, hαB_ne]
    exact sub_left_inj.mp ((div_left_inj₀ hδ_ne).mp h3)
  have hdψ_ζ : Real.exp (-2 * x) / 500 ≤ ‖deriv ψ_V ζs‖ ∧ ‖deriv ψ_V ζs‖ ≤ 48 * Real.exp (2 * x) := by
    let g_ψ : ℂ → ℂ := fun w => (ψ_V w - Y) / deriv ψ_V 0
    have hg_diff : DifferentiableOn ℂ g_ψ (Metric.ball 0 1) :=
      (hψV_diff.sub (differentiableOn_const Y)).div_const _
    have hg_inj : InjOn g_ψ (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      hψV_bij.injOn hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ hdψ0_ne).mp heq))
    have hg0 : g_ψ 0 = 0 := by simp [g_ψ, hψV_0]
    have hdg0 : deriv g_ψ 0 = 1 := by
      have h1 := (((hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt.sub_const Y).div_const (deriv ψ_V 0)).deriv
      change deriv g_ψ 0 = 1; rw [h1, div_self hdψ0_ne]
    have hζ1 : ζs ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hζs
    have hdist := koebe_distortion hg_diff hg_inj hg0 hdg0 hζ1
    have hdg_eq : deriv g_ψ ζs = deriv ψ_V ζs / deriv ψ_V 0 := by
      have h1 := (((hψV_diff.differentiableAt (isOpen_ball.mem_nhds hζ1)).hasDerivAt.sub_const Y).div_const (deriv ψ_V 0)).deriv
      exact h1
    rw [hdg_eq, norm_div] at hdist
    constructor
    · have hlo1 : (4 / 27 : ℝ) ≤ (1 - ‖ζs‖) / (1 + ‖ζs‖) ^ 3 := by
        rw [le_div_iff₀ (pow_pos (by linarith [norm_nonneg ζs]) 3)]
        have hp : (1 + ‖ζs‖) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hζ_le12]) 3
        nlinarith only [hp, hζ_le12]
      have hlo2 : (4 / 27 : ℝ) * ‖deriv ψ_V 0‖ ≤ ‖deriv ψ_V ζs‖ :=
        (le_div_iff₀ (norm_pos_iff.mpr hdψ0_ne)).mp (hlo1.trans hdist.1)
      have hlo3 := (mul_le_mul_of_nonneg_left hdψ0_lo (by norm_num : (0 : ℝ) ≤ 4 / 27)).trans hlo2
      linarith [hlo3, Real.exp_pos (-2 * x)]
    · have hhi1 : (1 + ‖ζs‖) / (1 - ‖ζs‖) ^ 3 ≤ 12 := by
        rw [div_le_iff₀ (pow_pos (by linarith only [hζ_le12]) 3)]
        have hp : (1 / 2 : ℝ) ^ 3 ≤ (1 - ‖ζs‖) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hζ_le12]) 3
        nlinarith only [hp, hζ_le12]
      have hhi2 : ‖deriv ψ_V ζs‖ ≤ 12 * ‖deriv ψ_V 0‖ :=
        (div_le_iff₀ (norm_pos_iff.mpr hdψ0_ne)).mp (hdist.2.trans hhi1)
      linarith only [hhi2, hdψ0_hi]
  have hP'z_bounds : Real.exp (-35 * x) ≤ ‖P.derivative.eval zs‖ ∧ ‖P.derivative.eval zs‖ ≤ Real.exp (35 * x) := by
    have hζ1 : ζs ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hζs
    have hform := congrArg norm (hB'_formula ζs hζ1)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at hform
    change ‖α_B‖ = ‖P.derivative.eval zs‖ * ‖deriv ψ_V ζs‖ / δ at hform
    have hdψ_pos : 0 < ‖deriv ψ_V ζs‖ := lt_of_lt_of_le (by positivity) hdψ_ζ.1
    have hP'_eq : ‖P.derivative.eval zs‖ = δ * ‖α_B‖ / ‖deriv ψ_V ζs‖ := by
      have := (eq_div_iff hδ_pos.ne').mp hform
      exact eq_div_of_mul_eq hdψ_pos.ne' (by linarith only [this])
    rw [hP'_eq]
    constructor
    · have h1 : δ * η₁ / (48 * Real.exp (2 * x)) ≤ δ * ‖α_B‖ / ‖deriv ψ_V ζs‖ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hαB_lo hδ_pos.le) hdψ_pos hdψ_ζ.2
      have h48 : (48 : ℝ) ≤ Real.exp x :=
        (by linarith [exp_ten_ge_20000] : (48 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr (by linarith only [hx_ge]))
      have h2 : Real.exp (-S - 12 * u - 3 * x) ≤ δ * η₁ / (48 * Real.exp (2 * x)) := by
        dsimp [δ, η₁]
        have ha : Real.exp (-S) * Real.exp (-12 * u) / (Real.exp x * Real.exp (2 * x)) ≤
            Real.exp (-S) * Real.exp (-12 * u) / (48 * Real.exp (2 * x)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right h48 (Real.exp_pos _).le)
        have hb : Real.exp (-S - 12 * u - 3 * x) =
            Real.exp (-S) * Real.exp (-12 * u) / (Real.exp x * Real.exp (2 * x)) := by
          rw [div_eq_mul_inv, ← Real.exp_add (x) (2 * x), ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hb]; exact ha
      have h3 : Real.exp (-35 * x) ≤ Real.exp (-S - 12 * u - 3 * x) :=
        Real.exp_le_exp.mpr (by dsimp [x]; linarith only [hS, hu])
      exact h3.trans (h2.trans h1)
    · have h1 : δ * ‖α_B‖ / ‖deriv ψ_V ζs‖ ≤ 1 * 8 / (Real.exp (-2 * x) / 500) :=
        div_le_div₀ (by positivity) (mul_le_mul (by linarith only [hδ_lt]) hαB_hi (norm_nonneg _) zero_le_one)
          (by positivity) hdψ_ζ.1
      have hrew : (1 : ℝ) * 8 / (Real.exp (-2 * x) / 500) = 4000 * Real.exp (2 * x) := by
        rw [one_mul, div_div_eq_mul_div, div_eq_mul_inv]
        have hneg_eq : -2 * x = -(2 * x) := by ring
        rw [hneg_eq, Real.exp_neg, inv_inv]; ring
      rw [hrew] at h1
      have h4000 : (4000 : ℝ) ≤ Real.exp x :=
        (by linarith [exp_ten_ge_20000] : (4000 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr (by linarith only [hx_ge]))
      have h2 : 4000 * Real.exp (2 * x) ≤ Real.exp (35 * x) := by
        calc 4000 * Real.exp (2 * x) ≤ Real.exp x * Real.exp (2 * x) :=
              mul_le_mul_of_nonneg_right h4000 (Real.exp_pos _).le
          _ = Real.exp (3 * x) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (35 * x) := Real.exp_le_exp.mpr (by linarith only [hx_ge])
      exact h1.trans h2
  set K_p : ℝ := 35 * x
  have hKp_ge10 : 10 ≤ K_p := by dsimp [K_p]; linarith only [hx_ge]
  have ha_lo_K : Real.exp (-K_p) ≤ 1 / 4 := by
    have : Real.exp (-K_p) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith only [hKp_ge10])
    have h2 : Real.exp (-10) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
      linarith [exp_ten_ge_20000]
    exact this.trans h2
  have hB_le_K : 225 * Real.exp (2 * x) ≤ Real.exp K_p := by
    have h225 : (225 : ℝ) ≤ Real.exp x :=
      (by linarith [exp_ten_ge_20000] : (225 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr (by linarith only [hx_ge]))
    calc 225 * Real.exp (2 * x) ≤ Real.exp x * Real.exp (2 * x) :=
          mul_le_mul_of_nonneg_right h225 (Real.exp_pos _).le
      _ = Real.exp (3 * x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K_p := Real.exp_le_exp.mpr (by dsimp [K_p]; linarith only [hx_ge])
  have hd_min : prop43MinDeg (1 / 4) t_lo (225 * Real.exp (2 * x)) t_lo 1
      (Real.exp (-K_p)) (Real.exp K_p) ≤ (d : ℝ) := by
    refine (prop43MinDeg_le_exp hKp_ge10 ha_lo_K (by norm_num)
      (by dsimp [K_p]; simpa [neg_mul] using ht_lo_ge) ht_lo_le1
      (by positivity) hB_le_K ht_lo_pos ht_lo_le1 le_rfl (Real.one_le_exp (by linarith only [hKp_ge10]))
      le_rfl (Real.exp_le_one_iff.mpr (by linarith only [hKp_ge10]))
      (Real.one_le_exp (by linarith only [hKp_ge10])) le_rfl).trans ?_
    have : 1000 * K_p = 35000 * (S + u) := by dsimp [K_p, x]; ring
    rw [this]; exact hd_big
  have ht_lo_34 : t_lo ≤ 3 / 4 := by
    dsimp [t_lo]
    have h1 : δ * ‖α_B‖ ≤ (1 / 100) * 8 := mul_le_mul hδ_lt.le hαB_hi (norm_nonneg _) (by norm_num)
    have h2 : R_loc / 2 ≤ 1 / 16 := by linarith only [hRloc_lt]
    nlinarith only [h1, h2, hRloc_pos, hδ_pos]
  have hzs_B : ‖zs‖ ≤ 225 * Real.exp (2 * x) :=
    hψ_78_bound ζs (Metric.ball_subset_ball (by norm_num) hζs)
  have hPzs_B : ‖P.eval zs‖ ≤ 225 * Real.exp (2 * x) := by
    rw [hPzs, hA]
    have : (1 : ℝ) ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith only [hx_ge])
    linarith only [this]
  obtain ⟨Ψs, hΨ_diff, hΨ_inj, hΨ_y, hΨ_inv⟩ :=
    univalent_inverse_ball_of_local (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) ht_lo_pos
      (by positivity) ht_lo_pos ht_lo_le1 le_rfl
      (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith only [hKp_ge10]))
      (Real.one_le_exp (by linarith only [hKp_ge10]))
      hd_min hP hweak_crit hcount hfc_inv hfc_sing
      ht_lo_34 (by norm_num : (3 / 4 : ℝ) ≤ 1) hzs_B hPzs_B
      (by dsimp [K_p]; simpa [neg_mul] using hP'z_bounds.1) hP'z_bounds.2
      hψloc_diff hψloc_y hψloc_inv
      (fun v hv_lo hv_hi => by
        rw [hPzs] at hv_lo hv_hi
        have htri := norm_sub_norm_le A_d v
        rw [norm_sub_rev, hA] at htri
        exact ⟨by linarith only [htri, hv_hi], hv_lo⟩)
  rw [hPzs] at hΨ_diff hΨ_inj hΨ_y hΨ_inv
  have hδ_lt_34 : δ < 3 / 4 := by linarith only [hδ_lt]
  let W : Set ℂ := Ψs '' Metric.ball A_d δ
  have hzs_W : zs ∈ W := ⟨A_d, mem_ball_self hδ_pos, hΨ_y⟩
  have hW_sub_V : W ⊆ V := by
    have hconn : IsPreconnected W :=
      (convex_ball A_d δ).isPreconnected.image Ψs (hΨ_diff.continuousOn.mono (Metric.ball_subset_ball hδ_lt_34.le))
    have hsub : W ⊆ P.eval ⁻¹' Metric.ball A_d δ := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_preimage, hΨ_inv w (Metric.ball_subset_ball hδ_lt_34.le hw)]; exact hw
    have hV_eq : V = connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ) zs :=
      connectedComponentIn_eq hzs_V
    rw [hV_eq]; exact hconn.subset_connectedComponentIn hzs_W hsub
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]; rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r', hr', hbr'⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    have hbr_34 : Metric.ball w r' ⊆ Metric.ball A_d (3 / 4) :=
      hbr'.trans (Metric.ball_subset_ball hδ_lt_34.le)
    have hd_ne := deriv_ne_zero_of_injOn isOpen_ball (hΨ_diff.mono hbr_34) (hΨ_inj.mono hbr_34) w (mem_ball_self hr')
    exact ⟨r' * ‖deriv Ψs w‖ / 4, by positivity,
      (koebe_quarter_general hr' (hΨ_diff.mono hbr_34) (hΨ_inj.mono hbr_34)).trans (image_mono hbr')⟩
  have hW_cl_in_V : V ∩ closure W ⊆ W := by
    rintro z ⟨hzV, hzcl⟩
    have hPz_B : P.eval z ∈ Metric.ball A_d δ :=
      (connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A_d δ) Y) hzV
    have hPz_34 : P.eval z ∈ Metric.ball A_d (3 / 4) := Metric.ball_subset_ball hδ_lt_34.le hPz_B
    suffices z = Ψs (P.eval z) by rw [this]; exact ⟨P.eval z, hPz_B, rfl⟩
    rw [mem_closure_iff_seq_limit] at hzcl
    rcases hzcl with ⟨zn, hzn_W, hzn_lim⟩
    choose wn hwn_B hΨ_wn using hzn_W
    have hwn_lim : Tendsto wn atTop (𝓝 (P.eval z)) := by
      have h1 := (P.continuous.tendsto z).comp hzn_lim
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply, ← hΨ_wn n, hΨ_inv (wn n) (Metric.ball_subset_ball hδ_lt_34.le (hwn_B n))]
    have hΨ_lim : Tendsto (fun n => Ψs (wn n)) atTop (𝓝 (Ψs (P.eval z))) :=
      ((hΨ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hPz_34)).tendsto).comp hwn_lim
    have hΨ_lim' : Tendsto zn atTop (𝓝 (Ψs (P.eval z))) := hΨ_lim.congr hΨ_wn
    exact tendsto_nhds_unique hzn_lim hΨ_lim'
  have hV_sub_W : V ⊆ W := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨z₀, hz₀_V, hz₀_notW⟩
    have hU1 : IsOpen W := hW_open
    have hU2 : IsOpen (closure W)ᶜ := isClosed_closure.isOpen_compl
    have hcov : V ⊆ W ∪ (closure W)ᶜ := fun z hz => by
      by_cases hzW : z ∈ W
      · exact Or.inl hzW
      · exact Or.inr fun hcl => hzW (hW_cl_in_V ⟨hz, hcl⟩)
    have h1 : (V ∩ W).Nonempty := ⟨zs, hzs_V, hzs_W⟩
    have h2 : (V ∩ (closure W)ᶜ).Nonempty :=
      ⟨z₀, hz₀_V, fun hcl => hz₀_notW (hW_cl_in_V ⟨hz₀_V, hcl⟩)⟩
    have hinter := isPreconnected_connectedComponentIn W (closure W)ᶜ hU1 hU2 hcov h1 h2
    rcases hinter with ⟨y, _, hyW, hy_not_cl⟩
    exact hy_not_cl (subset_closure hyW)
  have hV_inv : ∀ z ∈ V, z = Ψs (P.eval z) := fun z hz => by
    rcases hV_sub_W hz with ⟨w, hw, rfl⟩
    rw [hΨ_inv w (Metric.ball_subset_ball hδ_lt_34.le hw)]
  have hray_in_V : ∀ t ∈ Set.Ico (1 - Real.exp (-x)) 1, f_c ((t : ℂ) * A_d) ∈ V := by
    have hmaps_B : MapsTo (fun t : ℝ => (t : ℂ) * A_d) (Set.Ico (1 - Real.exp (-x)) 1) (Metric.ball 0 1) := fun t ht => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hA, mul_one,
        Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hx_ge] : -x < 0), ht.1])]
      exact ht.2
    have hconn : IsPreconnected ((fun t : ℝ => f_c ((t : ℂ) * A_d)) '' Set.Ico (1 - Real.exp (-x)) 1) :=
      (convex_Ico _ _).isPreconnected.image _
        (hfc_inv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps_B)
    have hsub : (fun t : ℝ => f_c ((t : ℂ) * A_d)) '' Set.Ico (1 - Real.exp (-x)) 1 ⊆ P.eval ⁻¹' Metric.ball A_d δ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_preimage, mem_ball, dist_eq_norm, hfc_inv.2.2.2.1 _ (hmaps_B ht)]
      have hsub_t : (t : ℂ) * A_d - A_d = -(((1 - t : ℝ) : ℂ) * A_d) := by push_cast; ring
      rw [hsub_t, norm_neg, norm_mul, hA, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      have hex_lt : Real.exp (-x) < δ := by dsimp [δ, x]; exact Real.exp_lt_exp.mpr (by linarith only [hu])
      linarith only [ht.1, hex_lt]
    intro t ht
    exact hconn.subset_connectedComponentIn
      ⟨1 - Real.exp (-x), ⟨le_rfl, by linarith [Real.exp_pos (-x)]⟩, rfl⟩ hsub ⟨t, ht, rfl⟩
  have hΨ_tend : Tendsto (fun t : ℝ => Ψs ((t : ℂ) * A_d)) (𝓝[<] (1 : ℝ)) (𝓝 zs) := by
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) * A_d) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    have h2 : ContinuousAt Ψs (((1 : ℝ) : ℂ) * A_d) := by
      rw [Complex.ofReal_one, one_mul]
      exact hΨ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    have h3 : Tendsto (fun t : ℝ => Ψs ((t : ℂ) * A_d)) (𝓝[<] (1 : ℝ)) (𝓝 (Ψs (((1 : ℝ) : ℂ) * A_d))) :=
      (ContinuousAt.comp (g := Ψs) (f := fun t : ℝ => (t : ℂ) * A_d) h2 h1).tendsto.mono_left nhdsWithin_le_nhds
    rwa [Complex.ofReal_one, one_mul, hΨ_y] at h3
  have hfc_tend : Tendsto (fun t : ℝ => f_c ((t : ℂ) * A_d)) (𝓝[<] (1 : ℝ)) (𝓝 zs) := by
    refine hΨ_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.exp_pos (-x)] : 1 - Real.exp (-x) < 1)] with t ht
    have ht_Ico : t ∈ Set.Ico (1 - Real.exp (-x)) 1 := ⟨ht.1.le, ht.2⟩
    have h1 := hV_inv (f_c ((t : ℂ) * A_d)) (hray_in_V t ht_Ico)
    have ht_B : (t : ℂ) * A_d ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hA, mul_one,
        Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hx_ge] : -x < 0), ht.1])]
      exact ht.2
    rw [hfc_inv.2.2.2.1 _ ht_B] at h1
    exact h1.symm
  have hc1_eq : c₁ = zs := tendsto_nhds_unique hfc_sing.2.2.2 hfc_tend
  exact hP'zs_ne (hc1_eq ▸ hfc_sing.2.1)

end DualSmale.Step5a
end
