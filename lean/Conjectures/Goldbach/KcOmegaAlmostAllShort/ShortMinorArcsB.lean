import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcsA

namespace KcAAS
namespace SMA

noncomputable section

open Finset Filter MeasureTheory Goldbach GoldbachSmoothing
open scoped BigOperators Interval Classical


lemma grh_F_L2_bound
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {C_G X' δ δs : ℝ}
    (hC_G : 0 < C_G) (hX' : 100 ≤ X') (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδs : 0 < δs) (hδs_le : δs ≤ δ)
    (hF_int : Integrable (fun γ : ℝ => contourLog χ (((1 / 2 + 1 / Real.log X' : ℝ) : ℂ) + (γ : ℂ) * Complex.I) *
      kKern δ δs (((1 / 2 + 1 / Real.log X' : ℝ) : ℂ) + (γ : ℂ) * Complex.I)))
    (hG_bd : ∀ γ : ℝ, ‖contourLog χ (((1 / 2 + 1 / Real.log X' : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
      C_G * logHeight q γ * (1 + Real.log X')) :
    let σ : ℝ := 1 / 2 + 1 / Real.log X'
    let F : ℝ → ℂ := fun γ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)
    Integrable (fun γ : ℝ => ‖F γ‖ ^ 2) ∧
      ∫ γ : ℝ, ‖F γ‖ ^ 2 ≤ (C_G * (1 + Real.log X')) ^ 2 * (8258 * (Real.log (4 * (q : ℝ) / δ)) ^ 2 * δ) := by
  intro σ F
  set L : ℝ := Real.log X'; set c_G : ℝ := C_G * (1 + L); set M_log : ℝ := Real.log (4 * (q : ℝ) / δ)
  have hL4 : 4 < L := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith [div_pos zero_lt_one (by linarith : 0 < L)]
  have hσ_lt : σ < 3 / 4 := by have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) hL4; dsimp [σ]; linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hMlog1 : 1 ≤ M_log := by
    have h16 : (16 : ℝ) ≤ 4 * (q : ℝ) / δ := by rw [le_div_iff₀ hδ]; nlinarith only [hq1, hδ, hδ4]
    have := Real.log_le_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h16).le
    rwa [Real.log_exp] at this
  let tail : ℝ → ℝ := fun u => c_G ^ 2 * (32 * M_log ^ 2 * u ^ (-(2 : ℝ)) + 2048 * δ ^ ((1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2))
  have hF_mid : ∀ γ ∈ Set.Icc (-(1 / δ)) (1 / δ), ‖F γ‖ ^ 2 ≤ (c_G * M_log * δ) ^ 2 := fun γ hγ => by
    have h2g : 2 + |γ| ≤ 2 / δ := by
      have : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith [abs_le.mpr hγ, show 1 / δ + 1 / δ = 2 / δ by ring]
    have hlog : logHeight q γ ≤ M_log := Real.log_le_log (by positivity)
      ((mul_le_mul_of_nonneg_left h2g (by positivity)).trans_eq (by ring))
    have hk := norm_kKern_le_delta hδ hδs (s := (σ : ℂ) + (γ : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    dsimp [F, c_G]; rw [norm_mul]
    have hM0 : 0 ≤ M_log := by linarith
    have hG1 : ‖contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ C_G * M_log * (1 + L) :=
      (hG_bd γ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC_G.le) (by linarith))
    exact (mul_le_mul hG1 hk (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hF_tail : ∀ γ : ℝ, 1 / δ < |γ| → ‖F γ‖ ^ 2 ≤ tail |γ| := fun γ hγ => by
    have hg_pos : 0 < |γ| := lt_trans (div_pos zero_lt_one hδ) hγ
    have hdg_gt : 1 < δ * |γ| := by have := mul_lt_mul_of_pos_left hγ hδ; rwa [mul_one_div_cancel hδ.ne'] at this
    have hlog_split : logHeight q γ ≤ M_log + Real.log (1 + δ * |γ|) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [show (4 * (q : ℝ) / δ) * (1 + δ * |γ|) = 2 * (q : ℝ) * (2 / δ + 2 * |γ|) by field_simp [hδ.ne']; ring]
      have : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
      nlinarith only [this, hq1, abs_nonneg γ]
    have hlog_t : Real.log (1 + δ * |γ|) ≤ 8 * (δ * |γ|) ^ ((1 : ℝ) / 4) := by
      have h1 := log_le_four_rpow_quarter (show 0 < 1 + δ * |γ| by positivity)
      have h2 : (1 + δ * |γ|) ^ ((1 : ℝ) / 4) ≤ 2 * (δ * |γ|) ^ ((1 : ℝ) / 4) :=
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans
          ((Real.mul_rpow (by norm_num) (by positivity)).le.trans (mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)) (by positivity)))
      linarith
    have hk2 : ‖kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ 4 / |γ| :=
      (norm_kKern_le_four_div_norm hδ hδ4 hδs hδs_le (by simp; linarith) (by simp; linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) hg_pos (by
          simpa using Complex.abs_im_le_norm ((σ : ℂ) + (γ : ℂ) * Complex.I)))
    have hFbd : ‖F γ‖ ≤ c_G * (4 * (M_log + 8 * (δ * |γ|) ^ ((1 : ℝ) / 4)) / |γ|) := by
      dsimp [F, c_G]; rw [norm_mul]
      have hM0 : 0 ≤ M_log := by linarith
      have hG1 : ‖contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
          C_G * (M_log + 8 * (δ * |γ|) ^ ((1 : ℝ) / 4)) * (1 + L) :=
        (hG_bd γ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_G.le) (by linarith))
      exact (mul_le_mul hG1 hk2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsq1 : (4 * (M_log + 8 * (δ * |γ|) ^ ((1 : ℝ) / 4)) / |γ|) ^ 2 ≤
        32 * M_log ^ 2 * |γ| ^ (-(2 : ℝ)) + 2048 * δ ^ ((1 : ℝ) / 2) * |γ| ^ (-(3 : ℝ) / 2) := by
      have ham : (M_log + 8 * (δ * |γ|) ^ ((1 : ℝ) / 4)) ^ 2 ≤ 2 * M_log ^ 2 + 128 * ((δ * |γ|) ^ ((1 : ℝ) / 4)) ^ 2 := by
        nlinarith only [sq_nonneg (M_log - 8 * (δ * |γ|) ^ ((1 : ℝ) / 4))]
      have hph : ((δ * |γ|) ^ ((1 : ℝ) / 4)) ^ 2 = δ ^ ((1 : ℝ) / 2) * |γ| ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num; exact Real.mul_rpow hδ.le hg_pos.le
      calc _ = 16 * (M_log + 8 * (δ * |γ|) ^ ((1 : ℝ) / 4)) ^ 2 / |γ| ^ 2 := by ring
        _ ≤ 16 * (2 * M_log ^ 2 + 128 * ((δ * |γ|) ^ ((1 : ℝ) / 4)) ^ 2) / |γ| ^ 2 := by gcongr
        _ = 32 * M_log ^ 2 * (1 / |γ| ^ 2) + 2048 * δ ^ ((1 : ℝ) / 2) * (|γ| ^ ((1 : ℝ) / 2) / |γ| ^ 2) := by rw [hph]; ring
        _ = _ := by
            rw [show (1 : ℝ) / |γ| ^ 2 = |γ| ^ (-(2 : ℝ)) by rw [Real.rpow_neg hg_pos.le, one_div]; norm_cast,
              show |γ| ^ ((1 : ℝ) / 2) / |γ| ^ 2 = |γ| ^ (-(3 : ℝ) / 2) by
                rw [show |γ| ^ 2 = |γ| ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hg_pos]; congr 1; norm_num]
    calc ‖F γ‖ ^ 2 ≤ c_G ^ 2 * (4 * (M_log + 8 * (δ * |γ|) ^ ((1 : ℝ) / 4)) / |γ|) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hFbd 2
      _ ≤ tail |γ| := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
  have hF2_meas : AEStronglyMeasurable (fun γ : ℝ => ‖F γ‖ ^ 2) volume :=
    (continuous_pow 2).comp_aestronglyMeasurable hF_int.norm.aestronglyMeasurable
  have hF2_mid : IntegrableOn (fun γ : ℝ => ‖F γ‖ ^ 2) (Set.Icc (-(1 / δ)) (1 / δ)) volume :=
    (integrableOn_const (C := (c_G * M_log * δ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hF2_meas.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with γ hγ; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hF_mid γ hγ)
  have ht1 := (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := 1 / δ) (by norm_num) (by positivity)).const_mul (32 * M_log ^ 2)
  have ht2 := (integrableOn_Ioi_rpow_of_lt (a := -(3 : ℝ) / 2) (c := 1 / δ) (by norm_num) (by positivity)).const_mul (2048 * δ ^ ((1 : ℝ) / 2))
  have htail_pos : IntegrableOn tail (Set.Ioi (1 / δ)) volume := (ht1.add ht2).const_mul (c_G ^ 2)
  have htail_neg : IntegrableOn (fun γ => tail (-γ)) (Set.Iio (-(1 / δ))) volume := by
    convert htail_pos.comp_neg using 1; ext x; simp [lt_neg]
  have hF2_pos : IntegrableOn (fun γ : ℝ => ‖F γ‖ ^ 2) (Set.Ioi (1 / δ)) volume :=
    htail_pos.mono' hF2_meas.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
      have hp : 0 < γ := lt_trans (div_pos zero_lt_one hδ) hγ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simpa [abs_of_pos hp] using hF_tail γ (by rwa [abs_of_pos hp]))
  have hF2_neg : IntegrableOn (fun γ : ℝ => ‖F γ‖ ^ 2) (Set.Iio (-(1 / δ))) volume :=
    htail_neg.mono' hF2_meas.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with γ hγ
      have hn : γ < 0 := lt_trans hγ (neg_lt_zero.mpr (div_pos zero_lt_one hδ))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa [abs_of_neg hn] using hF_tail γ (by rw [abs_of_neg hn]; linarith [Set.mem_Iio.mp hγ]))
  have hun : Set.Iio (-(1 / δ)) ∪ Set.Icc (-(1 / δ)) (1 / δ) ∪ Set.Ioi (1 / δ) = Set.univ := by
    ext γ; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge γ (-(1 / δ)) with h1 | h1
    · exact Or.inl (Or.inl h1)
    rcases le_or_gt γ (1 / δ) with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr h2
  refine ⟨by rw [← integrableOn_univ, ← hun]; exact (hF2_neg.union hF2_mid).union hF2_pos, ?_⟩
  have htail_val : ∫ γ in Set.Ioi (1 / δ), tail γ ≤ c_G ^ 2 * (4128 * M_log ^ 2 * δ) := by
    dsimp [tail]
    rw [integral_const_mul, integral_add ht1 ht2, integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) (by positivity), integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
    have hp1 : -(1 / δ) ^ (-(2 : ℝ) + 1) / (-(2 : ℝ) + 1) = δ := by
      rw [show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv]; ring
    have hp2 : -(1 / δ) ^ (-(3 : ℝ) / 2 + 1) / (-(3 : ℝ) / 2 + 1) = 2 * δ ^ ((1 : ℝ) / 2) := by
      rw [show -(3 : ℝ) / 2 + 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (by positivity), one_div, Real.inv_rpow hδ.le, inv_inv]; ring
    have hdsq : δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2) = δ := by rw [← Real.rpow_add hδ]; norm_num
    have h4096 : 2048 * δ ^ ((1 : ℝ) / 2) * (2 * δ ^ ((1 : ℝ) / 2)) = 4096 * δ := by
      rw [show 2048 * δ ^ ((1 : ℝ) / 2) * (2 * δ ^ ((1 : ℝ) / 2)) = 4096 * (δ ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2)) by ring, hdsq]
    rw [hp1, hp2, h4096]
    have hM2 : 1 ≤ M_log ^ 2 := by nlinarith only [hMlog1]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hM2, hδ]) (sq_nonneg _)
  rw [← setIntegral_univ, ← hun,
    setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with h | h
      · linarith [Set.mem_Iio.mp h, Set.mem_Ioi.mp h2, div_pos zero_lt_one hδ]
      · linarith [h.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi (hF2_neg.union hF2_mid) hF2_pos,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [Set.mem_Iio.mp h1, h2.1]) measurableSet_Icc hF2_neg hF2_mid]
  have hmid_le : ∫ γ in Set.Icc (-(1 / δ)) (1 / δ), ‖F γ‖ ^ 2 ≤ c_G ^ 2 * (2 * M_log ^ 2 * δ) :=
    (setIntegral_mono_on hF2_mid (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hF_mid).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [div_pos zero_lt_one hδ])]; field_simp [hδ.ne']; ring)
  have hpos_le : ∫ γ in Set.Ioi (1 / δ), ‖F γ‖ ^ 2 ≤ c_G ^ 2 * (4128 * M_log ^ 2 * δ) :=
    (setIntegral_mono_on hF2_pos htail_pos measurableSet_Ioi fun γ hγ => by
      have hp : 0 < γ := lt_trans (div_pos zero_lt_one hδ) hγ
      simpa [abs_of_pos hp] using hF_tail γ (by rwa [abs_of_pos hp])).trans htail_val
  have hneg_le : ∫ γ in Set.Iio (-(1 / δ)), ‖F γ‖ ^ 2 ≤ c_G ^ 2 * (4128 * M_log ^ 2 * δ) :=
    (setIntegral_mono_on hF2_neg htail_neg measurableSet_Iio fun γ hγ => by
      have hn : γ < 0 := lt_trans hγ (neg_lt_zero.mpr (div_pos zero_lt_one hδ))
      simpa [abs_of_neg hn] using hF_tail γ (by rw [abs_of_neg hn]; linarith [Set.mem_Iio.mp hγ])).trans
      (by rw [setIntegral_Iio_neg_eq_Ioi tail (1 / δ)]; exact htail_val)
  linarith


lemma grh_short_interval_L2_variance :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X' δ δs : ℝ), 100 ≤ X' → 0 < δ → δ ≤ 1 / 4 → 0 < δs → δs ≤ δ →
      ∫ t in X'..(2 * X'), ‖smoothedDiff χ δ δs t‖ ^ 2 ≤
        C_V * X' ^ 2 * δ * (Real.log X') ^ 2 * (Real.log (4 * (q : ℝ) / δ)) ^ 2 := by
  obtain ⟨C_G, hC_G, hG_all⟩ := grh_contourLog_bound
  set C_V : ℝ := (4 * Real.exp 4) * (4 * Real.pi) * (2 * C_G ^ 2 * 8258) / (2 * Real.pi) ^ 2
  refine ⟨C_V, by dsimp [C_V]; positivity, fun q _ χ X' δ δs hX' hδ hδ4 hδs hδs_le => ?_⟩
  set L : ℝ := Real.log X'; set σ : ℝ := 1 / 2 + 1 / Real.log X'; set M_log : ℝ := Real.log (4 * (q : ℝ) / δ)
  have hL4 : 4 < L := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have hX'pos : 0 < X' := by linarith
  have hσ_lt : σ < 3 / 4 := by have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) hL4; dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by
    have : 0 < Real.log X' := by linarith
    dsimp [σ]; positivity
  let F : ℝ → ℂ := fun γ => contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)
  let F1 : ℝ → ℂ := fun γ => F γ * Complex.exp (Complex.I * (γ : ℂ) * (L : ℂ))
  have hF_int : Integrable F := (smoothedDiff_eq_left_vertical χ hX' hδ hδ4 hδs hδs_le (t := X') (by linarith)).1
  have hF1_norm : ∀ γ, ‖F1 γ‖ = ‖F γ‖ := fun γ => by
    dsimp [F1]; rw [norm_mul, show Complex.I * (γ : ℂ) * (L : ℂ) = ((γ * L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF1_int : Integrable F1 := hF_int.norm.mono'
    (hF_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun γ => le_of_eq (hF1_norm γ))
  have hG_bd : ∀ γ : ℝ, ‖contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ C_G * logHeight q γ * (1 + L) := fun γ =>
    hG_all q χ L σ γ hL4.le le_rfl (by linarith) (by
      have hre : ((σ : ℂ) + (γ : ℂ) * Complex.I - 1).re = σ - 1 := by simp
      calc (1 / 4 : ℝ) ≤ |σ - 1| := by rw [abs_of_neg (by linarith)]; linarith
        _ = |((σ : ℂ) + (γ : ℂ) * Complex.I - 1).re| := by rw [hre]
        _ ≤ _ := Complex.abs_re_le_norm _)
  have hFL2 := grh_F_L2_bound χ hC_G hX' hδ hδ4 hδs hδs_le hF_int hG_bd
  have hF12_int : Integrable (fun γ : ℝ => ‖F1 γ‖ ^ 2) := hFL2.1.congr (Eventually.of_forall fun γ => by dsimp only; rw [hF1_norm])
  let g1 : ℝ → ℂ := fun v => ∫ γ : ℝ, F1 γ * Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))
  have hsm_val : ∀ v : ℝ, 0 ≤ v → smoothedDiff χ δ δs (X' * Real.exp v) =
      (1 / (2 * Real.pi)) • (((X' * Real.exp v) ^ σ : ℝ) : ℂ) * g1 v := fun v hv => by
    have ht2 : 2 ≤ X' * Real.exp v := by have := Real.one_le_exp hv; nlinarith
    have htpos : 0 < X' * Real.exp v := by linarith
    rw [(smoothedDiff_eq_left_vertical χ hX' hδ hδ4 hδs hδs_le ht2).2]
    have hpt : ∀ γ : ℝ, contourLog χ ((σ : ℂ) + (γ : ℂ) * Complex.I) *
        (((X' * Real.exp v : ℝ) : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I) * kKern δ δs ((σ : ℂ) + (γ : ℂ) * Complex.I)) =
        (((X' * Real.exp v) ^ σ : ℝ) : ℂ) * (F1 γ * Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))) := fun γ => by
      have hcpow : ((X' * Real.exp v : ℝ) : ℂ) ^ ((σ : ℂ) + (γ : ℂ) * Complex.I) =
          (((X' * Real.exp v) ^ σ : ℝ) : ℂ) * (Complex.exp (Complex.I * (γ : ℂ) * (L : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ))) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr htpos.ne'), ← Complex.ofReal_log htpos.le,
          Real.rpow_def_of_pos htpos, Real.log_mul hX'pos.ne' (Real.exp_pos v).ne', Real.log_exp,
          Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [L]; push_cast; ring
      rw [hcpow]; dsimp [F1, F]; ring
    exact (congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Eventually.of_forall hpt))).trans
      (by rw [integral_const_mul, smul_mul_assoc])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hsm_cont : ContinuousOn (fun t : ℝ => ‖smoothedDiff χ δ δs t‖ ^ 2) ((fun v => X' * Real.exp v) '' Set.uIcc 0 (Real.log 2)) :=
    (smoothedDiff_sq_continuousOn χ hX' hδ hδ4 hδs hδs_le).mono (by
      rintro _ ⟨v, hv, rfl⟩; rw [Set.uIcc_of_le hlog2_pos.le] at hv
      have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1
      have h2 : Real.exp v ≤ 2 := (Real.exp_le_exp.mpr hv.2).trans_eq (Real.exp_log (by norm_num))
      exact ⟨by nlinarith, by nlinarith⟩)
  have hchg : ∫ t in X'..(2 * X'), ‖smoothedDiff χ δ δs t‖ ^ 2 =
      ∫ v in (0 : ℝ)..(Real.log 2), (X' * Real.exp v) * ‖smoothedDiff χ δ δs (X' * Real.exp v)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.log 2)
      (f := fun v => X' * Real.exp v) (f' := fun v => X' * Real.exp v) (g := fun t => ‖smoothedDiff χ δ δs t‖ ^ 2)
      (fun v _ => (Real.hasDerivAt_exp v).const_mul X') (continuous_const.mul Real.continuous_exp).continuousOn hsm_cont
    rw [Real.exp_zero, mul_one, Real.exp_log (by norm_num), show X' * 2 = 2 * X' by ring] at h
    rw [← h]; exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  rw [hchg]
  have h2X_pow : (2 * X') ^ (2 * σ) ≤ 2 * Real.exp 4 * X' := by
    rw [show 2 * σ = 1 + 2 / L by dsimp [σ]; ring, Real.rpow_add (by positivity), Real.rpow_one]
    have h2 : (2 * X') ^ (2 / L) ≤ Real.exp 4 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by norm_num) hX'pos.ne', show (Real.log 2 + L) * (2 / L) = 2 + 2 * Real.log 2 / L by field_simp [(by linarith : L ≠ 0)]; ring]
      have : 2 * Real.log 2 / L ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    calc (2 * X') * (2 * X') ^ (2 / L) ≤ (2 * X') * Real.exp 4 := by gcongr
      _ = _ := by ring
  set Ac : ℝ := (2 * X') * ((2 * Real.exp 4 * X') / (2 * Real.pi) ^ 2) * 2
  have hg1_cont : Continuous g1 := continuous_of_dominated (bound := fun γ => ‖F1 γ‖)
    (fun _ => hF1_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    (fun v => Eventually.of_forall fun γ => by
      rw [norm_mul, show Complex.I * (γ : ℂ) * (v : ℂ) = ((γ * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]) hF1_int.norm
    (Eventually.of_forall fun _ => continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hg1_int : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2) :=
    (integrable_exp_neg_sq_div_two.mul_const ((∫ γ : ℝ, ‖F1 γ‖) ^ 2)).mono'
      ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).mul ((continuous_pow 2).comp hg1_cont.norm)).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        have hbd : ‖g1 v‖ ≤ ∫ γ : ℝ, ‖F1 γ‖ := (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun γ => by
            dsimp only; rw [norm_mul, show Complex.I * (γ : ℂ) * (v : ℂ) = ((γ * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (Real.exp_pos _).le)
  have hstep1 : ∫ v in (0 : ℝ)..(Real.log 2), (X' * Real.exp v) * ‖smoothedDiff χ δ δs (X' * Real.exp v)‖ ^ 2 ≤
      Ac * ∫ v : ℝ, Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hlog2_pos.le]
    have hcontL : ContinuousOn (fun v : ℝ => (X' * Real.exp v) * ‖smoothedDiff χ δ δs (X' * Real.exp v)‖ ^ 2) (Set.Icc 0 (Real.log 2)) :=
      (continuous_const.mul Real.continuous_exp).continuousOn.mul
        (hsm_cont.comp (continuous_const.mul Real.continuous_exp).continuousOn fun v hv => ⟨v, by rwa [Set.uIcc_of_le hlog2_pos.le], rfl⟩)
    calc ∫ v in Set.Ioc 0 (Real.log 2), (X' * Real.exp v) * ‖smoothedDiff χ δ δs (X' * Real.exp v)‖ ^ 2
        ≤ ∫ v in Set.Ioc 0 (Real.log 2), Ac * (Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2) :=
          setIntegral_mono_on (hcontL.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hg1_int.integrableOn.const_mul _)
            measurableSet_Ioc fun v hv => by
              have hXv : X' * Real.exp v ≤ 2 * X' := by
                have := (Real.exp_le_exp.mpr hv.2).trans_eq (Real.exp_log (by norm_num)); nlinarith
              rw [hsm_val v hv.1.le, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)),
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hX'pos (Real.exp_pos v)) _)]
              have hpow_le : ((X' * Real.exp v) ^ σ) ^ 2 ≤ 2 * Real.exp 4 * X' := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), show σ * (2 : ℕ) = 2 * σ by push_cast; ring]
                exact (Real.rpow_le_rpow (by positivity) hXv (by positivity)).trans h2X_pow
              have h12 : ‖g1 v‖ ^ 2 ≤ 2 * (Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2) := by
                have hge := half_le_exp_neg_half.trans (Real.exp_le_exp.mpr (by nlinarith only [hv.1, hv.2, hlog2_le1] : -(1 / 2 : ℝ) ≤ -(v ^ 2) / 2))
                nlinarith only [hge, sq_nonneg ‖g1 v‖]
              calc _ = (X' * Real.exp v) * (((X' * Real.exp v) ^ σ) ^ 2 / (2 * Real.pi) ^ 2) * ‖g1 v‖ ^ 2 := by ring
                _ ≤ (2 * X') * ((2 * Real.exp 4 * X') / (2 * Real.pi) ^ 2) * (2 * (Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2)) :=
                    mul_le_mul (mul_le_mul hXv (div_le_div_of_nonneg_right hpow_le (by positivity)) (by positivity) (by positivity)) h12 (sq_nonneg _) (by positivity)
                _ = Ac * (Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2) := by dsimp [Ac]; ring
      _ = Ac * ∫ v in Set.Ioc 0 (Real.log 2), Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2 := integral_const_mul _ _
      _ ≤ Ac * ∫ v : ℝ, Real.exp (-(v ^ 2) / 2) * ‖g1 v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [Ac]; positivity)
          conv_rhs => rw [← setIntegral_univ]
          exact setIntegral_mono_set (s := Set.Ioc 0 (Real.log 2)) (t := Set.univ) (hg1_int.integrableOn (s := Set.univ))
            (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Eventually.of_forall (Set.subset_univ _))
  have hplanch := gaussian_plancherel_le F1 hF1_int hF12_int
  have hF1_int_eq : ∫ γ : ℝ, ‖F1 γ‖ ^ 2 = ∫ γ : ℝ, ‖F γ‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun γ => by dsimp only; rw [hF1_norm])
  rw [hF1_int_eq] at hplanch
  have hF2_le2 : ∫ γ : ℝ, ‖F γ‖ ^ 2 ≤ (2 * C_G ^ 2 * 8258) * L ^ 2 * M_log ^ 2 * δ := by
    have h1L : (1 + L) ^ 2 ≤ 2 * L ^ 2 := by nlinarith only [hL4]
    have hFL2' : ∫ γ : ℝ, ‖F γ‖ ^ 2 ≤ (C_G * (1 + L)) ^ 2 * (8258 * M_log ^ 2 * δ) := hFL2.2
    calc ∫ γ : ℝ, ‖F γ‖ ^ 2 ≤ C_G ^ 2 * (1 + L) ^ 2 * (8258 * M_log ^ 2 * δ) := by rwa [mul_pow] at hFL2'
      _ ≤ C_G ^ 2 * (2 * L ^ 2) * (8258 * M_log ^ 2 * δ) := by gcongr
      _ = _ := by ring
  calc ∫ v in (0 : ℝ)..(Real.log 2), (X' * Real.exp v) * ‖smoothedDiff χ δ δs (X' * Real.exp v)‖ ^ 2
      ≤ Ac * (2 * Real.pi * ((2 * C_G ^ 2 * 8258) * L ^ 2 * M_log ^ 2 * δ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hplanch.trans (mul_le_mul_of_nonneg_left hF2_le2 (by positivity))) (by dsimp [Ac]; positivity))
    _ = C_V * X' ^ 2 * δ * L ^ 2 * M_log ^ 2 := by dsimp [Ac, C_V]; ring


lemma odd_le_totient_sq : ∀ m : ℕ, Odd m → m ≤ (Nat.totient m) ^ 2 := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hm)
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne2 : p ≠ 2 := fun h2 => by rw [h2] at hp_dvd; exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hp_dvd)
      omega
    set k := m.factorization p; set r := m / p ^ k
    have hk_pos : 0 < k := hp.factorization_pos_of_dvd hm_pos.ne' hp_dvd
    have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
    have hcop : Nat.Coprime (p ^ k) r := Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hpr => by
      have h1 : p ^ (k + 1) ∣ m := by rw [hm_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpr
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp hm_pos.ne').mp h1; omega)
    have hr_odd : Odd r := by
      by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
      exact Nat.not_even_iff_odd.mpr hm (by rw [hm_eq]; exact hnot.mul_left _)
    have hr_lt : r < m := by
      have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm_eq; omega
      nlinarith
    have hpk_le : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow hp hk_pos]
      have hp_sq : p ≤ (p - 1) ^ 2 := by rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht⟩; rw [ht, show 3 + t - 1 = 2 + t by omega]; nlinarith
      calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) hp_sq
        _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
    calc m = p ^ k * r := hm_eq
      _ ≤ (Nat.totient (p ^ k)) ^ 2 * (Nat.totient r) ^ 2 := Nat.mul_le_mul hpk_le (ih r hr_lt hr_odd)
      _ = (Nat.totient (p ^ k) * Nat.totient r) ^ 2 := by ring
      _ = (Nat.totient m) ^ 2 := by rw [← Nat.totient_mul hcop, ← hm_eq]


lemma totient_sq_ge_half {q : ℕ} (hq : 0 < q) : (q : ℝ) / 2 ≤ (Nat.totient q : ℝ) ^ 2 := by
  have hnat : q ≤ 2 * (Nat.totient q) ^ 2 := by
    set k := q.factorization 2; set m := q / 2 ^ k
    have hq_eq : q = 2 ^ k * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)).symm
    have h2n : ¬ 2 ∣ m := fun h2m => by
      have h1 : 2 ^ (k + 1) ∣ q := by rw [hq_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ k) h2m
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq.ne').mp h1; omega
    have hm_le := odd_le_totient_sq m (Nat.odd_iff.mpr (by omega))
    have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr h2n)
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hqm : q = m := by rw [hq_eq, hk0, pow_zero, one_mul]
      rw [hqm]; omega
    · have h2_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
        rw [Nat.totient_prime_pow Nat.prime_two hkpos, show (2 : ℕ) - 1 = 1 by rfl, mul_one]
        calc 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hkpos]
          _ ≤ 2 * (2 ^ (k - 1)) ^ 2 := Nat.mul_le_mul_left 2 (Nat.le_self_pow (by norm_num) _)
      calc q = 2 ^ k * m := hq_eq
        _ ≤ (2 * (Nat.totient (2 ^ k)) ^ 2) * (Nat.totient m) ^ 2 := Nat.mul_le_mul h2_le hm_le
        _ = 2 * (Nat.totient (2 ^ k) * Nat.totient m) ^ 2 := by ring
        _ = 2 * (Nat.totient q) ^ 2 := by rw [← Nat.totient_mul hcop, ← hq_eq]
  have hR : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith


def eQ (q : ℕ) (x : ZMod q) : ℂ := eC ((x.val : ℝ) / (q : ℝ))


lemma eQ_int_mul {q : ℕ} [NeZero q] (a : ℤ) (n : ℕ) :
    eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) = eQ q ((a : ZMod q) * (n : ZMod q)) := by
  set x : ZMod q := (a : ZMod q) * (n : ZMod q)
  have hdvd : (q : ℤ) ∣ (a * (n : ℤ) - (x.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp [x]
  rcases hdvd with ⟨m, hm⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hmR : ((a * (n : ℤ) : ℤ) : ℝ) - (x.val : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
  unfold eQ
  rw [show ((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ) = (x.val : ℝ) / (q : ℝ) + (m : ℝ) by field_simp [hq0]; linarith,
    eC_add, eC_int, mul_one]


def gaussUnitSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r : ZMod q, χ r * eQ q r


lemma norm_dirichlet_apply_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  rcases ha with ⟨u, rfl⟩
  have hpow : (χ (u : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnp : ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [pow_lt_one₀ (norm_nonneg _) hlt (Fintype.card_pos (α := (ZMod q)ˣ)).ne']
  · linarith [one_lt_pow₀ hgt (Fintype.card_pos (α := (ZMod q)ˣ)).ne']


lemma star_dirichlet_inv_apply {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    starRingEnd ℂ (χ⁻¹ a) = χ a := by
  by_cases ha : IsUnit a
  · have h1 := norm_dirichlet_apply_eq_one χ ha
    have hmul : χ a * starRingEnd ℂ (χ a) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
    rw [MulChar.inv_apply_eq_inv' χ a, ← eq_inv_of_mul_eq_one_right hmul, starRingEnd_self_apply]
  · rw [MulChar.map_nonunit χ⁻¹ ha, MulChar.map_nonunit χ ha, map_zero]


lemma inv_dirichlet_eq_apply_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : χ⁻¹ a = χ a⁻¹ := by
  rw [MulChar.inv_apply_eq_inv' χ a]
  exact (eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one])).symm


lemma eQ_eq_char_sum {q : ℕ} [NeZero q] {u : ZMod q} (hu : IsUnit u) :
    eQ q u = (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, gaussUnitSum χ⁻¹ * χ u := by
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hsum : (∑ χ : DirichletCharacter ℂ q, gaussUnitSum χ⁻¹ * χ u) = (Nat.totient q : ℂ) * eQ q u := by
    unfold gaussUnitSum; simp_rw [sum_mul]; rw [sum_comm]
    have hinner : ∀ r : ZMod q, (∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * eQ q r * χ u) =
        if r = u then (Nat.totient q : ℂ) * eQ q r else 0 := fun r => by
      rw [show (∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * eQ q r * χ u) = eQ q r * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * χ u by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
      by_cases hr : IsUnit r
      · rw [sum_congr rfl fun χ _ => by rw [inv_dirichlet_eq_apply_inv χ hr], DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr u]
        split_ifs <;> ring
      · have hne : r ≠ u := fun h => hr (h ▸ hu)
        rw [sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ⁻¹ hr, zero_mul], mul_zero, ite_eq_right hne]
    simp_rw [hinner]; simp
  rw [hsum]; field_simp [hphi_ne]


lemma sum_norm_sq_gaussUnitSum (q : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖gaussUnitSum χ⁻¹‖ ^ 2 = (Nat.totient q : ℝ) ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum]
  have hterm : ∀ χ : DirichletCharacter ℂ q, ((‖gaussUnitSum χ⁻¹‖ ^ 2 : ℝ) : ℂ) =
      ∑ r₁ : ZMod q, ∑ r₂ : ZMod q, eQ q r₁ * starRingEnd ℂ (eQ q r₂) * (χ⁻¹ r₁ * χ r₂) := fun χ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; unfold gaussUnitSum; rw [map_sum, sum_mul]
    refine sum_congr rfl fun r₁ _ => ?_; rw [mul_sum]
    exact sum_congr rfl fun r₂ _ => by rw [map_mul, star_dirichlet_inv_apply]; ring
  simp_rw [hterm]; rw [sum_comm]
  have hswap : ∀ r₁ : ZMod q, (∑ χ : DirichletCharacter ℂ q, ∑ r₂ : ZMod q,
      eQ q r₁ * starRingEnd ℂ (eQ q r₂) * (χ⁻¹ r₁ * χ r₂)) = if IsUnit r₁ then (Nat.totient q : ℂ) else 0 := fun r₁ => by
    rw [sum_comm]
    have hinner : ∀ r₂ : ZMod q, (∑ χ : DirichletCharacter ℂ q, eQ q r₁ * starRingEnd ℂ (eQ q r₂) * (χ⁻¹ r₁ * χ r₂)) =
        if IsUnit r₁ ∧ r₁ = r₂ then (Nat.totient q : ℂ) * (eQ q r₁ * starRingEnd ℂ (eQ q r₂)) else 0 := fun r₂ => by
      rw [← mul_sum]
      by_cases hr₁ : IsUnit r₁
      · rw [sum_congr rfl fun χ _ => by rw [inv_dirichlet_eq_apply_inv χ hr₁], DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr₁ r₂]
        by_cases heq : r₁ = r₂
        · subst heq; rw [ite_eq_left rfl, ite_eq_left ⟨hr₁, rfl⟩]; ring
        · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.2), mul_zero]
      · have h0 : (∑ χ : DirichletCharacter ℂ q, χ⁻¹ r₁ * χ r₂) = 0 :=
          sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ⁻¹ hr₁, zero_mul]
        simp [hr₁, h0]
    simp_rw [hinner]
    by_cases hr₁ : IsUnit r₁
    · simp only [hr₁, true_and, ite_true, sum_ite_eq, mem_univ]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖eQ q r₁‖ = 1 from norm_eC _]; norm_num
    · simp [hr₁]
  simp_rw [hswap]
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    show (univ.filter fun r : ZMod q => IsUnit r).card = Nat.totient q by
      rw [← ZMod.card_units_eq_totient]
      exact (card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
        (fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩) (fun _ _ _ _ h => Units.ext h)
        (fun r hr => by rcases (mem_filter.mp hr).2 with ⟨u, rfl⟩; exact ⟨u, mem_univ u, rfl⟩)).symm]
  push_cast; ring


lemma norm_gaussUnitSum_one_le_one (q : ℕ) [NeZero q] :
    ‖gaussUnitSum (1 : DirichletCharacter ℂ q)‖ ≤ 1 := by
  let ram : ℕ → ℂ := fun d => if d = 0 then 0 else ∑ r ∈ (range d).filter (fun r => Nat.Coprime r d), eC ((r : ℝ) / (d : ℝ))
  have hsum_div : ∀ n > 0, ∑ d ∈ n.divisors, ram d = if n = 1 then (1 : ℂ) else 0 := fun n hn => by
    have hgeom : ∑ k ∈ range n, eC ((k : ℝ) / (n : ℝ)) = if n = 1 then (1 : ℂ) else 0 := by
      by_cases hn1 : n = 1
      · subst hn1; simp [eC_zero]
      · simp only [hn1, ite_false]
        have hpow : ∀ k : ℕ, eC ((k : ℝ) / (n : ℝ)) = (eC (1 / (n : ℝ))) ^ k := fun k => by
          induction k with
          | zero => simp [eC_zero]
          | succ k ih => rw [pow_succ, ← ih, ← eC_add]; congr 1; push_cast; ring
        simp_rw [hpow]
        have hne : eC (1 / (n : ℝ)) ≠ 1 := fun h1 => by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          have hge := norm_eC_sub_one_ge (u := 1 / (n : ℝ)) (by rw [abs_of_pos (by positivity), one_div_le_one_div (by positivity) (by norm_num)]; exact hn2)
          rw [h1, sub_self, norm_zero, abs_of_pos (by positivity)] at hge
          linarith [show (0 : ℝ) < 4 * (1 / (n : ℝ)) by positivity]
        rw [geom_sum_eq hne, ← hpow n, div_self (by exact_mod_cast hn.ne'), show eC 1 = 1 from by simpa using eC_int 1, sub_self, zero_div]
    have hfib : (∑ k ∈ range n, eC ((k : ℝ) / (n : ℝ))) =
        ∑ d ∈ n.divisors, ∑ k ∈ (range n).filter (fun k => n / Nat.gcd k n = d), eC ((k : ℝ) / (n : ℝ)) := by
      rw [← sum_fiberwise_of_maps_to (g := fun k => n / Nat.gcd k n) (t := n.divisors)]
      intro k _; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), hn.ne'⟩
    rw [← hgeom, hfib]
    refine sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    dsimp [ram]; rw [ite_eq_right hd_pos.ne']
    set g := n / d
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    have hgd : g * d = n := Nat.div_mul_cancel hd_dvd
    refine sum_bij (fun r _ => g * r) (fun r hr => ?_) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg_pos h)
      (fun k hk => ?_) (fun r _ => by congr 1; rw [← hgd]; push_cast; field_simp [(by positivity : (g : ℝ) ≠ 0)])
    · rcases mem_filter.mp hr with ⟨hrlt, hrcop⟩; rw [mem_range] at hrlt
      exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith), by rw [← hgd, Nat.gcd_mul_left, hrcop, mul_one, Nat.mul_div_cancel_left d hg_pos]⟩
    · rcases mem_filter.mp hk with ⟨hklt, hkg⟩; rw [mem_range] at hklt
      have h1 : Nat.gcd k n * d = n := by rw [← hkg]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right k n)
      have hgcd_eq : Nat.gcd k n = g := Nat.eq_of_mul_eq_mul_right hd_pos (h1.trans hgd.symm)
      have hgdvd : g ∣ k := hgcd_eq ▸ Nat.gcd_dvd_left k n
      refine ⟨k / g, mem_filter.mpr ⟨mem_range.mpr (by have := Nat.mul_div_cancel' hgdvd; nlinarith),
        Nat.eq_of_mul_eq_mul_left hg_pos (by rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hgdvd, hgd, hgcd_eq, mul_one])⟩,
        Nat.mul_div_cancel' hgdvd⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hram_eq : ram q = (ArithmeticFunction.moebius q : ℂ) := by
    rw [← (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).mp hsum_div q hq_pos]
    rw [sum_eq_single (q, 1)]
    · simp
    · intro x hx hne
      have hne1 : x.snd ≠ 1 := fun h => hne (Prod.ext (by have := (Nat.mem_divisorsAntidiagonal.mp hx).1; rwa [h, mul_one] at this) h)
      simp [hne1]
    · intro h; exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q, hq_pos.ne'⟩) h
  have hgauss_eq : gaussUnitSum (1 : DirichletCharacter ℂ q) = ram q := by
    dsimp [gaussUnitSum, ram]; rw [ite_eq_right hq_pos.ne']
    have h1 : (∑ r : ZMod q, (1 : DirichletCharacter ℂ q) r * eQ q r) =
        ∑ r ∈ univ.filter (fun r : ZMod q => IsUnit r), eQ q r := by
      rw [sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r
      · rw [MulChar.one_apply hr, one_mul, ite_eq_left hr]
      · rw [MulChar.map_nonunit _ hr, zero_mul, ite_eq_right hr]
    rw [h1]
    exact sum_bij (fun r _ => r.val)
      (fun r hr => mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt r), by rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact (mem_filter.mp hr).2⟩)
      (fun _ _ _ _ h => ZMod.val_injective q h)
      (fun k hk => ⟨(k : ZMod q), mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime k q).mpr (mem_filter.mp hk).2⟩,
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hk).1)⟩) (fun _ _ => rfl)
  rw [hgauss_eq, hram_eq, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)


lemma norm_interval_eC_ge {H1 θ : ℝ} (hH1 : 0 < H1) (hθ : |θ| ≤ 1 / H1) :
    H1 / Real.pi ≤ ‖∫ s in (-(H1 / 2 / 2))..(H1 / 2 / 2), eC (-(s * θ))‖ := by
  set Δ : ℝ := H1 / 2
  have hΔ_pos : 0 < Δ := by positivity
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp only [mul_zero, neg_zero, eC_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    rw [show Δ / 2 - -(Δ / 2) = Δ by ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos, div_le_iff₀ Real.pi_pos]
    dsimp [Δ]; nlinarith [Real.pi_gt_three]
  · set c0 : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)
    have hc0 : c0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hθ0)
    have hderiv : ∀ x ∈ Set.uIcc (-(Δ / 2)) (Δ / 2),
        HasDerivAt (fun s : ℝ => Complex.exp (c0 * (s : ℂ)) / c0) (eC (-(x * θ))) x := fun x _ => by
      have h1 : HasDerivAt (fun s : ℝ => c0 * (s : ℂ)) c0 x := by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c0
      have h2 := (HasDerivAt.cexp h1).div_const c0
      rwa [mul_div_cancel_right₀ _ hc0, show Complex.exp (c0 * (x : ℂ)) = eC (-(x * θ)) by unfold eC; congr 1; dsimp [c0]; push_cast; ring] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((eC_continuous.comp (continuous_id.mul continuous_const).neg).intervalIntegrable _ _)]
    have hval : Complex.exp (c0 * ((Δ / 2 : ℝ) : ℂ)) / c0 - Complex.exp (c0 * ((-(Δ / 2) : ℝ) : ℂ)) / c0 =
        ((Real.sin (Real.pi * Δ * θ) / (Real.pi * θ) : ℝ) : ℂ) := by
      rw [← sub_div, show c0 * ((Δ / 2 : ℝ) : ℂ) = (((-(Real.pi * Δ * θ) : ℝ) : ℂ)) * Complex.I by dsimp [c0]; push_cast; ring,
        show c0 * ((-(Δ / 2) : ℝ) : ℂ) = ((Real.pi * Δ * θ : ℝ) : ℂ) * Complex.I by dsimp [c0]; push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul]
      dsimp [c0]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.ofReal_ne_zero.mpr hθ0, Complex.I_ne_zero]; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    have harg : |Δ * θ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hΔ_pos]; dsimp [Δ]
      calc H1 / 2 * |θ| ≤ H1 / 2 * (1 / H1) := mul_le_mul_of_nonneg_left hθ (by positivity)
        _ = 1 / 2 := by field_simp [hH1.ne']
    have hsin : 2 * (Δ * |θ|) ≤ |Real.sin (Real.pi * Δ * θ)| := by
      rw [show Real.pi * Δ * θ = Real.pi * (Δ * θ) by ring, (show Δ * |θ| = |Δ * θ| by rw [abs_mul, abs_of_pos hΔ_pos])]
      exact two_mul_abs_le_abs_sin_pi_mul harg
    rw [div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos (abs_pos.mpr hθ0))]
    dsimp [Δ] at hsin ⊢; nlinarith only [hsin, Real.pi_pos]


lemma gallagher_L2_bound (I : Finset ℕ) (c : ℕ → ℂ) {H1 : ℝ} (hH1 : 2 * Real.pi ≤ H1) :
    ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I, c n * eC ((n : ℝ) * θ)‖ ^ 2 ≤
      (2 * Real.pi ^ 2 / H1 ^ 2) *
        ∫ t : ℝ, ‖∑ n ∈ I.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), c n‖ ^ 2 := by
  have hH1_pos : 0 < H1 := lt_of_lt_of_le (by positivity) hH1
  set Δ : ℝ := H1 / 2
  let A : ℝ → ℂ := fun t => ∑ n ∈ I, c n * (Set.Ico ((n : ℝ) - Δ) (n : ℝ)).indicator (fun _ => (1 : ℂ)) t
  have hA_eq : ∀ t : ℝ, A t = ∑ n ∈ I.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + Δ), c n := fun t => by
    dsimp [A]; rw [sum_filter]
    exact sum_congr rfl fun n _ => by
      by_cases h : t < (n : ℝ) ∧ (n : ℝ) ≤ t + Δ
      · have hm : t ∈ Set.Ico ((n : ℝ) - Δ) (n : ℝ) := ⟨by linarith [h.2], h.1⟩
        rw [Set.indicator_of_mem hm, mul_one, ite_eq_left h]
      · have hm : t ∉ Set.Ico ((n : ℝ) - Δ) (n : ℝ) := fun hx => h ⟨hx.2, by linarith [hx.1]⟩
        rw [Set.indicator_of_notMem hm, mul_zero, ite_eq_right h]
  have hterm_int : ∀ n : ℕ, Integrable (fun t : ℝ => c n * (Set.Ico ((n : ℝ) - Δ) (n : ℝ)).indicator (fun _ => (1 : ℂ)) t) := fun n =>
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico).const_mul (c n)
  have hA_int : Integrable A := integrable_finsetSum I fun n _ => hterm_int n
  have hA2_int : Integrable (fun t : ℝ => ‖A t‖ ^ 2) :=
    (hA_int.norm.mul_const (∑ n ∈ I, ‖c n‖)).mono' ((continuous_pow 2).comp_aestronglyMeasurable hA_int.norm.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [hA_eq]; exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _))
  let gA : ℝ → ℂ := fun u => ∫ t : ℝ, A t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
  have hgA_val : ∀ θ : ℝ, gA (-2 * Real.pi * θ) =
      (∫ s in (-(Δ / 2))..(Δ / 2), eC (-(s * θ))) * eC ((Δ / 2) * θ) * ∑ n ∈ I, c n * eC (-((n : ℝ) * θ)) := fun θ => by
    dsimp [gA, A]
    have hfn : (fun t : ℝ => (∑ n ∈ I, c n * (Set.Ico ((n : ℝ) - Δ) (n : ℝ)).indicator (fun _ => (1 : ℂ)) t) *
        Complex.exp (Complex.I * (t : ℂ) * ((-2 * Real.pi * θ : ℝ) : ℂ))) =
        fun t => ∑ n ∈ I, c n * (Set.Ico ((n : ℝ) - Δ) (n : ℝ)).indicator (fun t => eC (-(t * θ))) t := funext fun t => by
      rw [sum_mul]; refine sum_congr rfl fun n _ => ?_
      have hexp : Complex.exp (Complex.I * (t : ℂ) * ((-2 * Real.pi * θ : ℝ) : ℂ)) = eC (-(t * θ)) := by unfold eC; congr 1; push_cast; ring
      rw [hexp]; by_cases hm : t ∈ Set.Ico ((n : ℝ) - Δ) (n : ℝ) <;> simp [hm]
    have hint_n : ∀ n ∈ I, Integrable (fun t : ℝ => c n * (Set.Ico ((n : ℝ) - Δ) (n : ℝ)).indicator (fun t => eC (-(t * θ))) t) := fun n _ =>
      (hterm_int n).norm.mono'
        (continuous_const.aestronglyMeasurable.mul ((eC_continuous.comp (continuous_id.mul continuous_const).neg).aestronglyMeasurable.indicator measurableSet_Ico))
        (Eventually.of_forall fun t => by by_cases hm : t ∈ Set.Ico ((n : ℝ) - Δ) (n : ℝ) <;> simp [hm, norm_eC])
    rw [hfn, integral_finsetSum I hint_n]
    have htv : ∀ n : ℕ, (∫ t : ℝ, c n * (Set.Ico ((n : ℝ) - Δ) (n : ℝ)).indicator (fun t => eC (-(t * θ))) t) =
        c n * eC (-((n : ℝ) * θ)) * (eC ((Δ / 2) * θ) * ∫ s in (-(Δ / 2))..(Δ / 2), eC (-(s * θ))) := fun n => by
      rw [integral_const_mul, integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by dsimp [Δ]; linarith)]
      have hsh := intervalIntegral.integral_comp_add_right (fun t : ℝ => eC (-(t * θ))) ((n : ℝ) - Δ / 2) (a := -(Δ / 2)) (b := Δ / 2)
      rw [show -(Δ / 2) + ((n : ℝ) - Δ / 2) = (n : ℝ) - Δ by ring, show Δ / 2 + ((n : ℝ) - Δ / 2) = (n : ℝ) by ring] at hsh
      rw [← hsh, show (fun s : ℝ => eC (-((s + ((n : ℝ) - Δ / 2)) * θ))) =
        fun s => (eC (-((n : ℝ) * θ)) * eC ((Δ / 2) * θ)) * eC (-(s * θ)) from funext fun s => by rw [← eC_add, ← eC_add]; congr 1; ring,
        intervalIntegral.integral_const_mul]; ring
    simp_rw [htv]; rw [← sum_mul]; ring
  have hsym_int : ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I, c n * eC ((n : ℝ) * θ)‖ ^ 2 =
      ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I, c n * eC (-((n : ℝ) * θ))‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => ‖∑ n ∈ I, c n * eC ((n : ℝ) * θ)‖ ^ 2) (a := -(1 / H1)) (b := 1 / H1)
    rw [neg_neg] at h; rw [← h]
    exact intervalIntegral.integral_congr fun _ _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (sum_congr rfl fun _ _ => congrArg (_ * ·) (congrArg eC (by ring)))
  rw [hsym_int]
  have hgA_cont : Continuous gA := continuous_of_dominated (bound := fun t => ‖A t‖)
    (fun _ => hA_int.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun t => by
      rw [norm_mul, show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
    hA_int.norm (Eventually.of_forall fun _ => continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hgA_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2) * ‖gA u‖ ^ 2) :=
    (integrable_exp_neg_sq_div_two.mul_const ((∫ t : ℝ, ‖A t‖) ^ 2)).mono'
      ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).mul ((continuous_pow 2).comp hgA_cont.norm)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        have hbd : ‖gA u‖ ≤ ∫ t : ℝ, ‖A t‖ := (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun t => by
            dsimp only; rw [norm_mul, show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (Real.exp_pos _).le)
  have hstep1 : (H1 / Real.pi) ^ 2 * ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I, c n * eC (-((n : ℝ) * θ))‖ ^ 2 ≤
      ∫ θ in (-(1 / H1))..(1 / H1), ‖gA (-2 * Real.pi * θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [div_pos zero_lt_one hH1_pos])
      ((continuous_const.mul ((continuous_pow 2).comp (cont_finset_sum I _ fun _ _ =>
        continuous_const.mul (eC_continuous.comp (continuous_const.mul continuous_id).neg)).norm)).intervalIntegrable _ _)
      (((continuous_pow 2).comp (hgA_cont.comp (continuous_const.mul continuous_id)).norm).intervalIntegrable _ _) fun θ hθ => ?_
    rw [hgA_val θ, norm_mul, norm_mul, norm_eC, mul_one, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (norm_interval_eC_ge hH1_pos (abs_le.mpr hθ)) 2) (sq_nonneg _)
  have hstep2 : ∫ θ in (-(1 / H1))..(1 / H1), ‖gA (-2 * Real.pi * θ)‖ ^ 2 ≤
      (1 / Real.pi) * ∫ u : ℝ, Real.exp (-(u ^ 2) / 2) * ‖gA u‖ ^ 2 := by
    have hchg : ∫ θ in (-(1 / H1))..(1 / H1), ‖gA (-2 * Real.pi * θ)‖ ^ 2 =
        (1 / (2 * Real.pi)) * ∫ u in (-(2 * Real.pi / H1))..(2 * Real.pi / H1), ‖gA u‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ => ‖gA u‖ ^ 2) (c := -2 * Real.pi) (a := -(1 / H1)) (b := 1 / H1) (by linarith [Real.pi_pos])
      rw [show -2 * Real.pi * -(1 / H1) = 2 * Real.pi / H1 by ring, show -2 * Real.pi * (1 / H1) = -(2 * Real.pi / H1) by ring, smul_eq_mul] at h
      rw [h, intervalIntegral.integral_symm]; field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [hchg]
    have hle1 : 2 * Real.pi / H1 ≤ 1 := (div_le_one hH1_pos).mpr hH1
    have hdom : ∫ u in (-(2 * Real.pi / H1))..(2 * Real.pi / H1), ‖gA u‖ ^ 2 ≤ 2 * ∫ u : ℝ, Real.exp (-(u ^ 2) / 2) * ‖gA u‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith [show 0 < 2 * Real.pi / H1 by positivity])]
      calc ∫ u in Set.Ioc (-(2 * Real.pi / H1)) (2 * Real.pi / H1), ‖gA u‖ ^ 2
          ≤ ∫ u in Set.Ioc (-(2 * Real.pi / H1)) (2 * Real.pi / H1), 2 * (Real.exp (-(u ^ 2) / 2) * ‖gA u‖ ^ 2) :=
            setIntegral_mono_on (((continuous_pow 2).comp hgA_cont.norm).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (hgA_int.integrableOn.const_mul 2) measurableSet_Ioc fun u hu => by
                have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
                have hsq : u ^ 2 ≤ 1 := by rw [← sq_abs u]; nlinarith only [hu_abs, abs_nonneg u]
                nlinarith only [half_le_exp_neg_half.trans (Real.exp_le_exp.mpr (by linarith : -(1 / 2 : ℝ) ≤ -(u ^ 2) / 2)), sq_nonneg ‖gA u‖]
        _ = 2 * ∫ u in Set.Ioc (-(2 * Real.pi / H1)) (2 * Real.pi / H1), Real.exp (-(u ^ 2) / 2) * ‖gA u‖ ^ 2 := integral_const_mul _ _
        _ ≤ 2 * ∫ u : ℝ, Real.exp (-(u ^ 2) / 2) * ‖gA u‖ ^ 2 := mul_le_mul_of_nonneg_left (by
              conv_rhs => rw [← setIntegral_univ]
              exact setIntegral_mono_set (hgA_int.integrableOn (s := Set.univ))
                (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Eventually.of_forall (Set.subset_univ _))) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hdom (by positivity)).trans_eq (by ring)
  have hcomb : (H1 / Real.pi) ^ 2 * ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I, c n * eC (-((n : ℝ) * θ))‖ ^ 2 ≤ 2 * ∫ t : ℝ, ‖A t‖ ^ 2 :=
    hstep1.trans (hstep2.trans ((mul_le_mul_of_nonneg_left (gaussian_plancherel_le A hA_int hA2_int) (by positivity)).trans_eq
      (by field_simp [Real.pi_pos.ne'])))
  have hA_eq_int : ∫ t : ℝ, ‖A t‖ ^ 2 = ∫ t : ℝ, ‖∑ n ∈ I.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), c n‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hA_eq t])
  rw [hA_eq_int] at hcomb
  calc ∫ θ in (-(1 / H1))..(1 / H1), ‖∑ n ∈ I, c n * eC (-((n : ℝ) * θ))‖ ^ 2
      ≤ (2 * ∫ t : ℝ, ‖∑ n ∈ I.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), c n‖ ^ 2) / (H1 / Real.pi) ^ 2 :=
        (le_div_iff₀' (by positivity : 0 < (H1 / Real.pi) ^ 2)).mpr hcomb
    _ = (2 * Real.pi ^ 2 / H1 ^ 2) * ∫ t : ℝ, ‖∑ n ∈ I.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), c n‖ ^ 2 := by
        rw [mul_div_right_comm]; congr 1; field_simp [hH1_pos.ne', Real.pi_pos.ne']


lemma noncoprime_vonMangoldt_sum_bound {q : ℕ} (hq : 0 < q) {X' : ℝ} (hX' : 100 ≤ X')
    (hq_le : (q : ℝ) ≤ 2 * X') (a : ℤ) (θ : ℝ) :
    ‖∑ n ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun n => ¬ Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ)‖ ≤
      32 * (Real.log X') ^ 3 := by
  set M := ⌊2 * X'⌋₊; set Klog := Nat.log 2 M
  have hX'pos : 0 < X' := by linarith
  have hL4 : 4 < Real.log X' := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have hlog2X : Real.log (2 * X') ≤ 2 * Real.log X' := by
    rw [Real.log_mul (by norm_num) hX'pos.ne']
    have : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  set S_nz := ((Ioc ⌊X'⌋₊ M).filter (fun n => ¬ Nat.Coprime n q)).filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq : (∑ n ∈ (Ioc ⌊X'⌋₊ M).filter (fun n => ¬ Nat.Coprime n q),
      (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ)) =
    ∑ n ∈ S_nz, (ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ) := by
    symm; dsimp [S_nz]; rw [sum_filter]; exact sum_congr rfl fun n _ => by by_cases h0 : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h0]
  rw [hsum_eq]
  have hsub : S_nz ⊆ (q.primeFactors ×ˢ Icc 1 Klog).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := fun n hn => by
    rcases mem_filter.mp hn with ⟨h1, hvnz⟩; rcases mem_filter.mp h1 with ⟨hI, hncop⟩
    rcases (by by_contra hnot; exact hvnz (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot) : IsPrimePow n) with ⟨p, k, hp_pr, hk, rfl⟩
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_pr
    have hp_dvd : p ∣ q := by by_contra hnd; exact hncop ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have h2k : 2 ^ k ≤ M := (Nat.pow_le_pow_left hp.two_le k).trans (mem_Ioc.mp hI).2
    exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hq.ne'⟩,
      mem_Icc.mpr ⟨hk, (Nat.le_log_iff_pow_le (by norm_num) (lt_of_lt_of_le (by positivity) h2k).ne').mpr h2k⟩⟩, rfl⟩
  have hcard_pf : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (2 * X') := by
    have hpow : 2 ^ q.primeFactors.card ≤ q :=
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := (prod_const _).symm
        _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hlog := Real.log_le_log (by positivity) ((show (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) by exact_mod_cast hpow).trans hq_le)
    rw [Real.log_pow] at hlog; nlinarith only [hlog, Real.log_two_gt_d9]
  have hcard_k : ((Icc 1 Klog).card : ℝ) ≤ 2 * Real.log (2 * X') := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h2K : (2 : ℝ) ^ Klog ≤ 2 * X' := (show (2 : ℝ) ^ Klog ≤ (M : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne').trans (Nat.floor_le (by positivity))
    have hlog := Real.log_le_log (by positivity) h2K
    rw [Real.log_pow] at hlog; nlinarith only [hlog, Real.log_two_gt_d9]
  have hlog2X_nn : 0 ≤ Real.log (2 * X') := Real.log_nonneg (by linarith)
  have hcard_S : (S_nz.card : ℝ) ≤ 4 * (Real.log (2 * X')) ^ 2 := by
    have h1 : (S_nz.card : ℝ) ≤ (q.primeFactors.card : ℝ) * ((Icc 1 Klog).card : ℝ) := by
      exact_mod_cast ((card_le_card hsub).trans card_image_le).trans_eq (card_product _ _)
    exact h1.trans ((mul_le_mul hcard_pf hcard_k (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
  calc ‖∑ n ∈ S_nz, _‖ ≤ ∑ n ∈ S_nz, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * eC (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S_nz, Real.log (2 * X') := sum_le_sum fun n hn => by
        rw [norm_mul, norm_mul, norm_eC, norm_eC, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hm := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm.1)
          ((show (n : ℝ) ≤ (M : ℝ) by exact_mod_cast hm.2).trans (Nat.floor_le (by positivity))))
    _ = (S_nz.card : ℝ) * Real.log (2 * X') := by simp
    _ ≤ 4 * (Real.log (2 * X')) ^ 3 := (mul_le_mul_of_nonneg_right hcard_S hlog2X_nn).trans_eq (by ring)
    _ ≤ 4 * (2 * Real.log X') ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2X_nn hlog2X 3) (by norm_num)
    _ = 32 * (Real.log X') ^ 3 := by ring


lemma main_term_L2_bound {q : ℕ} [NeZero q] (a : ℤ) (hcop : Nat.Coprime a.natAbs q)
    {X' U V H1 : ℝ} (hX' : 100 ≤ X') (_hU : 0 < U) (_hV : 0 < V) (hH1 : 2 ≤ H1) :
    let I_X : Finset ℕ := Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊
    let I_M : Set ℝ := {θ : ℝ | (a : ℝ) / (q : ℝ) + θ ∉ Mset X' U V ∧ |θ| ≤ 1 / H1}
    ∫ θ in I_M, ‖(gaussUnitSum (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)) * ∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2 ≤
      4 * X' * ((Real.log X') ^ (-U) + (Real.log X') ^ (-V)) := by
  intro I_X I_M
  have hX'pos : 0 < X' := by linarith
  have hLpos : 0 < Real.log X' := Real.log_pos (by linarith)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hIM_meas : MeasurableSet I_M :=
    (((Mset_measurable X' U V).compl).preimage (measurable_const.add measurable_id)).inter (isClosed_le continuous_abs continuous_const).measurableSet
  have hIM_half : I_M ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := fun _ hθ => abs_le.mp (hθ.2.trans (one_div_le_one_div_of_le (by norm_num) hH1))
  have hS_cont : Continuous (fun θ : ℝ => ∑ n ∈ I_X, eC ((n : ℝ) * θ)) := cont_finset_sum I_X _ fun _ _ => eC_continuous.comp (continuous_const.mul continuous_id)
  have hS_int : IntegrableOn (fun θ : ℝ => ‖∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2) I_M volume :=
    ((continuous_pow 2).comp hS_cont.norm).continuousOn.integrableOn_Icc.mono_set hIM_half
  have hcoeff_le : ‖gaussUnitSum (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ^ 2 ≤ 1 / (Nat.totient q : ℝ) ^ 2 := by
    rw [norm_div, Complex.norm_natCast, div_pow]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_gaussUnitSum_one_le_one q) 2) (sq_nonneg _)
  simp_rw [norm_mul, mul_pow]; rw [integral_const_mul]
  rcases lt_or_ge ((Real.log X') ^ U) (q : ℝ) with hq_big | hq_small
  · have hS_L2 : ∫ θ in I_M, ‖∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2 ≤ 2 * X' := by
      let c_ind : ℤ → ℂ := fun n => if 0 ≤ n ∧ n.toNat ∈ I_X then 1 else 0
      have hsupp : Function.support c_ind ⊆ (I_X.image (fun n : ℕ => (n : ℤ)) : Set ℤ) := fun z hz => by
        simp only [Function.mem_support, c_ind, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
        exact mem_coe.mpr (mem_image.mpr ⟨z.toNat, hz.2, Int.toNat_of_nonneg hz.1⟩)
      have hc_fin : (Function.support c_ind).Finite := (I_X.image (fun n : ℕ => (n : ℤ))).finite_toSet.subset hsupp
      have hexp_eq : ∀ θ : ℝ, expSum c_ind θ = ∑ n ∈ I_X, eC ((n : ℝ) * θ) := fun θ => by
        rw [expSum_eq_sum_of_subset hsupp, sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
        exact sum_congr rfl fun n hn => by simp [c_ind, hn]
      have hcard_le : (I_X.card : ℝ) ≤ 2 * X' := by
        dsimp [I_X]; rw [Nat.card_Ioc]
        exact (show ((⌊2 * X'⌋₊ - ⌊X'⌋₊ : ℕ) : ℝ) ≤ (⌊2 * X'⌋₊ : ℝ) by exact_mod_cast Nat.sub_le _ _).trans (Nat.floor_le (by positivity))
      have hparseval : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2 = (I_X.card : ℝ) := by
        simp_rw [← hexp_eq]
        have hper : Function.Periodic (fun θ : ℝ => ‖expSum c_ind θ‖ ^ 2) 1 := fun θ => by dsimp only; rw [expSum_periodic hc_fin θ]
        have h1 := setIntegral_periodic_Icc hper (-(1 / 2 : ℝ))
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h1
        rw [h1, expSum_parseval hc_fin, tsum_eq_sum (s := I_X.image (fun n : ℕ => (n : ℤ)))
          (fun z hz => by have : c_ind z = 0 := by_contra fun h => hz (hsupp h); simp [this]),
          sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
        have hones : ∑ n ∈ I_X, ‖c_ind (n : ℤ)‖ ^ 2 = ∑ _n ∈ I_X, (1 : ℝ) := sum_congr rfl fun n hn => by simp [c_ind, hn]
        rw [hones]; simp
      exact (setIntegral_mono_set ((continuous_pow 2).comp hS_cont.norm).continuousOn.integrableOn_Icc
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hIM_half)).trans (hparseval.le.trans hcard_le)
    have hinv : 1 / (Nat.totient q : ℝ) ^ 2 ≤ 2 * (Real.log X') ^ (-U) := by
      have h1 : 1 / (Nat.totient q : ℝ) ^ 2 ≤ 2 / (q : ℝ) := by rw [div_le_div_iff₀ (sq_pos_of_pos hphi_pos) (by positivity)]; linarith [totient_sq_ge_half hq_pos]
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos U) hq_big.le)
    calc _ ≤ (2 * (Real.log X') ^ (-U)) * (2 * X') := mul_le_mul (hcoeff_le.trans hinv) hS_L2 (setIntegral_nonneg hIM_meas fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ 4 * X' * ((Real.log X') ^ (-U) + (Real.log X') ^ (-V)) := by nlinarith only [show 0 ≤ (Real.log X') ^ (-V) from (Real.rpow_pos_of_pos hLpos _).le, hX'pos]
  · set r : ℝ := (Real.log X') ^ V / X'
    have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos hLpos V) hX'pos
    have hIM_gt : ∀ θ ∈ I_M, r < |θ| := fun θ hθ => by
      by_contra hle; push Not at hle; exact hθ.1 ⟨a, q, hq_pos, hq_small, hcop, by simpa [r] using hle⟩
    have hIM_sub : I_M ⊆ Set.Ioi r ∪ Set.Iio (-r) := fun θ hθ => by
      have hgt := hIM_gt θ hθ
      rcases le_or_gt 0 θ with h0 | h0
      · exact Or.inl (by rwa [abs_of_nonneg h0] at hgt)
      · exact Or.inr (by rw [abs_of_neg h0] at hgt; show θ < -r; linarith)
    have hS_geom : ∀ θ ∈ I_M, ‖∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2 ≤ (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ)) := fun θ hθ => by
      have hgt := hIM_gt θ hθ
      have hθ0 : θ ≠ 0 := fun h => by rw [h, abs_zero] at hgt; linarith
      have hshift : (∑ n ∈ I_X, eC ((n : ℝ) * θ)) = eC (((⌊X'⌋₊ + 1 : ℕ) : ℝ) * θ) * ∑ k ∈ range I_X.card, eC ((k : ℝ) * θ) := by
        rw [mul_sum]
        refine sum_bij (fun n _ => n - (⌊X'⌋₊ + 1)) (fun n hn => by rcases mem_Ioc.mp hn with ⟨h1, h2⟩; rw [mem_range, Nat.card_Ioc]; omega)
          (fun _ hn₁ _ hn₂ h => by have := (mem_Ioc.mp hn₁).1; have := (mem_Ioc.mp hn₂).1; omega)
          (fun k hk => by rw [mem_range, Nat.card_Ioc] at hk; exact ⟨k + (⌊X'⌋₊ + 1), mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun n hn => by
            rw [← eC_add]; congr 1; have h1 := (mem_Ioc.mp hn).1
            have hR : ((⌊X'⌋₊ + 1 : ℕ) : ℝ) + ((n - (⌊X'⌋₊ + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show (⌊X'⌋₊ + 1) + (n - (⌊X'⌋₊ + 1)) = n by omega)
            rw [← add_mul, hR])
      rw [hshift, norm_mul, norm_eC, one_mul]
      calc ‖∑ k ∈ range I_X.card, eC ((k : ℝ) * θ)‖ ^ 2
          ≤ (1 / (2 * |θ|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_geom_eC_le hθ0 (abs_le.mpr (hIM_half hθ)) I_X.card) 2
        _ = (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ)) := by rw [Real.rpow_neg (abs_nonneg _), ← one_div, show |θ| ^ (2 : ℝ) = |θ| ^ 2 by norm_cast]; ring
    have hdom_pos : IntegrableOn (fun θ : ℝ => (1 / 4 : ℝ) * θ ^ (-(2 : ℝ))) (Set.Ioi r) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := r) (by norm_num) hr_pos).const_mul _
    have hdom_neg : IntegrableOn (fun θ : ℝ => (1 / 4 : ℝ) * (-θ) ^ (-(2 : ℝ))) (Set.Iio (-r)) volume := by
      convert hdom_pos.comp_neg using 1; ext x; simp [lt_neg]
    have hdom_abs : IntegrableOn (fun θ : ℝ => (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ))) (Set.Ioi r ∪ Set.Iio (-r)) volume :=
      (hdom_pos.congr_fun (fun _ h => by rw [abs_of_pos (lt_trans hr_pos h)]) measurableSet_Ioi).union
        (hdom_neg.congr_fun (fun _ h => by rw [abs_of_neg (lt_trans h (neg_lt_zero.mpr hr_pos))]) measurableSet_Iio)
    have hIoi_val : ∫ θ in Set.Ioi r, (1 / 4 : ℝ) * θ ^ (-(2 : ℝ)) = 1 / (4 * r) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr_pos, show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    have hS_int_le : ∫ θ in I_M, ‖∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2 ≤ 1 / (2 * r) := by
      calc ∫ θ in I_M, ‖∑ n ∈ I_X, eC ((n : ℝ) * θ)‖ ^ 2
          ≤ ∫ θ in I_M, (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ)) := setIntegral_mono_on hS_int (hdom_abs.mono_set hIM_sub) hIM_meas hS_geom
        _ ≤ ∫ θ in Set.Ioi r ∪ Set.Iio (-r), (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ)) :=
            setIntegral_mono_set hdom_abs (Eventually.of_forall fun _ => mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)) (Eventually.of_forall hIM_sub)
        _ = (∫ θ in Set.Ioi r, (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ))) + (∫ θ in Set.Iio (-r), (1 / 4 : ℝ) * |θ| ^ (-(2 : ℝ))) :=
            setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2]) measurableSet_Iio
              (hdom_abs.mono_set Set.subset_union_left) (hdom_abs.mono_set Set.subset_union_right)
        _ = (∫ θ in Set.Ioi r, (1 / 4 : ℝ) * θ ^ (-(2 : ℝ))) + (∫ θ in Set.Iio (-r), (1 / 4 : ℝ) * (-θ) ^ (-(2 : ℝ))) :=
            congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioi fun _ h => by rw [abs_of_pos (lt_trans hr_pos h)])
              (setIntegral_congr_fun measurableSet_Iio fun _ h => by rw [abs_of_neg (lt_trans h (neg_lt_zero.mpr hr_pos))])
        _ = 1 / (2 * r) := by rw [setIntegral_Iio_neg_eq_Ioi (fun t => (1 / 4 : ℝ) * t ^ (-(2 : ℝ))) r, hIoi_val]; ring
    have hcoeff1 : ‖gaussUnitSum (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ^ 2 ≤ 1 := by
      have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
      exact hcoeff_le.trans ((div_le_one (sq_pos_of_pos hphi_pos)).mpr (by nlinarith only [hphi1]))
    have h12r : 1 / (2 * r) = (1 / 2) * X' * (Real.log X') ^ (-V) := by
      dsimp [r]; rw [Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos V).ne', hX'pos.ne']
    calc _ ≤ 1 * (1 / (2 * r)) := mul_le_mul hcoeff1 hS_int_le (setIntegral_nonneg hIM_meas fun _ _ => sq_nonneg _) zero_le_one
      _ = (1 / 2) * X' * (Real.log X') ^ (-V) := by rw [one_mul, h12r]
      _ ≤ 4 * X' * ((Real.log X') ^ (-U) + (Real.log X') ^ (-V)) := by
          nlinarith only [show 0 ≤ (Real.log X') ^ (-U) from (Real.rpow_pos_of_pos hLpos _).le,
            show 0 ≤ (Real.log X') ^ (-V) from (Real.rpow_pos_of_pos hLpos _).le, hX'pos]


lemma norm_twistedCoefficient_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X' : ℝ} (hX' : 100 ≤ X')
    {n : ℕ} (hn : (n : ℝ) ≤ 4 * X') : ‖twistedCoefficient χ n‖ ≤ 2 * Real.log X' := by
  have hX'pos : 0 < X' := by linarith
  have hL4 : 4 < Real.log X' := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  unfold twistedCoefficient
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log X' := by
    by_cases hn0 : n = 0
    · subst hn0; simp; linarith
    have hlog4 : Real.log (4 * X') ≤ 2 * Real.log X' := by
      rw [Real.log_mul (by norm_num) hX'pos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn).trans hlog4)
  exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) hΛ ArithmeticFunction.vonMangoldt_nonneg zero_le_one).trans_eq (one_mul _)


lemma norm_cutoff_sub_floor (a : ℕ → ℂ) {x h M : ℝ} (hx : 0 < x) (hh : 0 < h) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ x + h → ‖a n‖ ≤ M) :
    ‖(∑' n : ℕ, a n * cutoff x h n) - ∑ n ∈ range (⌊x⌋₊ + 1), a n‖ ≤ (h + 1) * M := by
  set B := ⌊x + h⌋₊ + 1
  have hts : (∑' n : ℕ, a n * cutoff x h n) = ∑ n ∈ range B, a n * cutoff x h n :=
    tsum_eq_sum fun n hn => by
      rw [mem_range] at hn
      have hB : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show B ≤ n by omega)
      dsimp [B] at hB; push_cast at hB
      rw [cutoff_eq_zero hh.le (by linarith [Nat.lt_floor_add_one (x + h)]), mul_zero]
  have hsub : range (⌊x⌋₊ + 1) ⊆ range B := range_mono (Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1)
  have hdiff : (∑ n ∈ range B, a n * cutoff x h n) - ∑ n ∈ range (⌊x⌋₊ + 1), a n =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * cutoff x h n := by
    rw [← sum_sdiff hsub]
    have heq1 : ∑ n ∈ range (⌊x⌋₊ + 1), a n * cutoff x h n = ∑ n ∈ range (⌊x⌋₊ + 1), a n :=
      sum_congr rfl fun n hn => by
        rw [mem_range] at hn
        rw [cutoff_eq_one hh ((show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast (show n ≤ ⌊x⌋₊ by omega)).trans (Nat.floor_le hx.le)), mul_one]
    have hsdiff : range B \ range (⌊x⌋₊ + 1) = Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by ext n; simp [B]; omega
    rw [heq1, hsdiff, add_sub_cancel_right]
  rw [hts, hdiff]
  calc ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * cutoff x h n‖
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n * cutoff x h n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, M := sum_le_sum fun n hn => by
        rw [norm_mul]
        have hnle : (n : ℝ) ≤ x + h := (show (n : ℝ) ≤ (⌊x + h⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
        exact (mul_le_mul (ha n hnle) (norm_cutoff_le_one x hh n) (norm_nonneg _) hM).trans_eq (mul_one M)
    _ = ((Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * M := by simp
    _ ≤ (h + 1) * M := mul_le_mul_of_nonneg_right (by
        rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
        linarith [Nat.floor_le (by linarith : 0 ≤ x + h), Nat.lt_floor_add_one x]) hM


lemma short_interval_compare_smoothedDiff
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X' H1 : ℝ} (hX' : 100 ≤ X') (hH1_lo : 1 ≤ H1) (hH1_hi : H1 ≤ X' / 4)
    {K : ℕ} (hK : 1 ≤ K) (j : Fin K) {t : ℝ}
    (ht_lo : X' + (j : ℝ) * (X' / (K : ℝ)) ≤ t)
    (ht_hi : t ≤ X' + ((j : ℝ) + 1) * (X' / (K : ℝ)))
    (ht_in : t ≤ 2 * X' - H1 / 2) :
    let tj : ℝ := X' + (j : ℝ) * (X' / (K : ℝ))
    let δj : ℝ := (H1 / 2) / tj
    let δsj : ℝ := δj / (K : ℝ)
    ‖(∑ n ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2),
        (twistedCoefficient χ n - principalFlag χ)) - smoothedDiff χ δj δsj t‖ ≤
      24 * (H1 / (K : ℝ) + 1) * Real.log X' := by
  intro tj δj δsj
  have hX'pos : 0 < X' := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hL4 : 4 < Real.log X' := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have htj_ge : X' ≤ tj := by dsimp [tj]; linarith [show 0 ≤ (j : ℝ) * (X' / (K : ℝ)) by positivity]
  have ht_ge : X' ≤ t := le_trans htj_ge ht_lo
  have ht_pos : 0 < t := lt_of_lt_of_le hX'pos ht_ge
  have hδj_pos : 0 < δj := by dsimp [δj]; positivity
  have hδsj_pos : 0 < δsj := by dsimp [δsj]; positivity
  have htd_ge : H1 / 2 ≤ t * δj := by
    dsimp [δj]; exact (show H1 / 2 = tj * ((H1 / 2) / tj) by field_simp [(by linarith : tj ≠ 0)]).le.trans (mul_le_mul_of_nonneg_right ht_lo (by positivity))
  have htd_diff : t * δj - H1 / 2 ≤ H1 / (2 * (K : ℝ)) := by
    dsimp [δj]
    have h1 : t * ((H1 / 2) / tj) - H1 / 2 = (H1 / 2) * ((t - tj) / tj) := by field_simp [(by linarith : tj ≠ 0)]
    rw [h1]
    have htsub : t - tj ≤ X' / (K : ℝ) := by dsimp [tj]; linarith
    have hdiv : (t - tj) / tj ≤ 1 / (K : ℝ) :=
      calc (t - tj) / tj ≤ (X' / (K : ℝ)) / tj := div_le_div_of_nonneg_right htsub (by linarith)
        _ ≤ (X' / (K : ℝ)) / X' := div_le_div_of_nonneg_left (by positivity) hX'pos htj_ge
        _ = 1 / (K : ℝ) := by field_simp [hX'pos.ne', hKpos.ne']
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
  have htds_le : t * δsj ≤ H1 / (K : ℝ) := by
    dsimp [δsj, δj]
    rw [show t * ((H1 / 2) / tj / (K : ℝ)) = (H1 / (2 * (K : ℝ))) * (t / tj) by ring]
    have ht_div : t / tj ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left ht_div (by positivity)).trans_eq (by ring)
  set F_sharp := (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2)
  have hF_eq : F_sharp = Ioc ⌊t⌋₊ ⌊t + H1 / 2⌋₊ := by
    ext n; simp only [F_sharp, mem_filter, mem_Ioc]; constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨(Nat.floor_lt (by linarith)).mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have h1R := (Nat.floor_lt (by linarith)).mp h1; have h2R := (Nat.le_floor_iff (by linarith)).mp h2
      exact ⟨⟨(Nat.floor_lt hX'pos.le).mpr (lt_of_le_of_lt ht_ge h1R), Nat.le_floor (h2R.trans (by linarith))⟩, h1R, h2R⟩
  have hmain_diff : ‖(∑ _n ∈ F_sharp, principalFlag χ) - principalFlag χ * (t : ℂ) * (δj : ℂ)‖ ≤ H1 / (2 * (K : ℝ)) + 1 := by
    rw [sum_const, nsmul_eq_mul, hF_eq, Nat.card_Ioc,
      show ((⌊t + H1 / 2⌋₊ - ⌊t⌋₊ : ℕ) : ℂ) * principalFlag χ - principalFlag χ * (t : ℂ) * (δj : ℂ) =
        principalFlag χ * (((((⌊t + H1 / 2⌋₊ : ℝ) - (⌊t⌋₊ : ℝ)) - t * δj : ℝ) : ℂ)) by
          rw [Nat.cast_sub (Nat.floor_mono (by linarith))]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hfl : ‖principalFlag χ‖ ≤ 1 := by unfold principalFlag; split_ifs <;> simp
    have habs : |((⌊t + H1 / 2⌋₊ : ℝ) - (⌊t⌋₊ : ℝ)) - t * δj| ≤ H1 / (2 * (K : ℝ)) + 1 :=
      abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (t + H1 / 2), Nat.floor_le (by linarith : 0 ≤ t)],
        by linarith [Nat.floor_le (by linarith : 0 ≤ t + H1 / 2), Nat.lt_floor_add_one t]⟩
    exact (mul_le_mul hfl habs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have htop : t * (1 + δj) + t * δsj ≤ 4 * X' := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h1 : H1 / (2 * (K : ℝ)) ≤ H1 / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    have h2 : H1 / (K : ℝ) ≤ H1 := div_le_self (by linarith) hK1
    linarith
  have hsumm : ∀ x > 0, Summable (fun n : ℕ => twistedCoefficient χ n * cutoff x (t * δsj) n) := fun x _ =>
    summable_of_ne_finset_zero (s := range (⌊x + t * δsj⌋₊ + 1)) fun n hn => by
      rw [mem_range] at hn
      have hB : ((⌊x + t * δsj⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show _ ≤ n by omega)
      push_cast at hB; rw [cutoff_eq_zero (by positivity) (by linarith [Nat.lt_floor_add_one (x + t * δsj)]), mul_zero]
  have hts_split : (∑' n : ℕ, twistedCoefficient χ n * (cutoff (t * (1 + δj)) (t * δsj) n - cutoff t (t * δsj) n)) =
      (∑' n : ℕ, twistedCoefficient χ n * cutoff (t * (1 + δj)) (t * δsj) n) - (∑' n : ℕ, twistedCoefficient χ n * cutoff t (t * δsj) n) := by
    simp_rw [mul_sub]; exact (hsumm (t * (1 + δj)) (by positivity)).tsum_sub (hsumm t (by linarith))
  have hc1 := norm_cutoff_sub_floor (twistedCoefficient χ) (x := t * (1 + δj)) (h := t * δsj) (M := 2 * Real.log X')
    (by positivity) (by positivity) (by linarith) (fun n hn => norm_twistedCoefficient_le χ hX' (hn.trans htop))
  have hc2 := norm_cutoff_sub_floor (twistedCoefficient χ) (x := t) (h := t * δsj) (M := 2 * Real.log X')
    (by linarith) (by positivity) (by linarith) (fun n hn => norm_twistedCoefficient_le χ hX' (by nlinarith only [hn, htop, hδj_pos, ht_ge, hX'pos]))
  have hsharp_sub : (∑ n ∈ range (⌊t * (1 + δj)⌋₊ + 1), twistedCoefficient χ n) - (∑ n ∈ range (⌊t⌋₊ + 1), twistedCoefficient χ n) -
      (∑ n ∈ F_sharp, twistedCoefficient χ n) = ∑ n ∈ Ioc ⌊t + H1 / 2⌋₊ ⌊t * (1 + δj)⌋₊, twistedCoefficient χ n := by
    have hsub1 : range (⌊t⌋₊ + 1) ⊆ range (⌊t * (1 + δj)⌋₊ + 1) := range_mono (Nat.add_le_add_right (Nat.floor_mono (by nlinarith only [hδj_pos, ht_ge, hX'pos])) 1)
    have hsub2 : F_sharp ⊆ Ioc ⌊t⌋₊ ⌊t * (1 + δj)⌋₊ := by rw [hF_eq]; exact Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))
    rw [← sum_sdiff hsub1, add_sub_cancel_right,
      show range (⌊t * (1 + δj)⌋₊ + 1) \ range (⌊t⌋₊ + 1) = Ioc ⌊t⌋₊ ⌊t * (1 + δj)⌋₊ by ext n; simp; omega,
      ← sum_sdiff hsub2, add_sub_cancel_right]
    congr 1; ext n; rw [hF_eq]; simp only [Finset.mem_sdiff, mem_Ioc]
    have hfl : ⌊t⌋₊ ≤ ⌊t + H1 / 2⌋₊ := Nat.floor_mono (by linarith); omega
  have htail_bd : ‖∑ n ∈ Ioc ⌊t + H1 / 2⌋₊ ⌊t * (1 + δj)⌋₊, twistedCoefficient χ n‖ ≤ (H1 / (2 * (K : ℝ)) + 1) * (2 * Real.log X') := by
    calc ‖∑ n ∈ Ioc ⌊t + H1 / 2⌋₊ ⌊t * (1 + δj)⌋₊, twistedCoefficient χ n‖
        ≤ ∑ n ∈ Ioc ⌊t + H1 / 2⌋₊ ⌊t * (1 + δj)⌋₊, ‖twistedCoefficient χ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc ⌊t + H1 / 2⌋₊ ⌊t * (1 + δj)⌋₊, (2 * Real.log X') := sum_le_sum fun n hn =>
          norm_twistedCoefficient_le χ hX' ((show (n : ℝ) ≤ (⌊t * (1 + δj)⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hn).2).trans
            ((Nat.floor_le (by positivity)).trans (by linarith [show 0 ≤ t * δsj by positivity])))
      _ = ((Ioc ⌊t + H1 / 2⌋₊ ⌊t * (1 + δj)⌋₊).card : ℝ) * (2 * Real.log X') := by simp
      _ ≤ (H1 / (2 * (K : ℝ)) + 1) * (2 * Real.log X') := mul_le_mul_of_nonneg_right (by
          rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
          linarith [Nat.floor_le (by positivity : 0 ≤ t * (1 + δj)), Nat.lt_floor_add_one (t + H1 / 2)]) (by linarith)
  rw [sum_sub_distrib]; unfold smoothedDiff; rw [hts_split]
  set A1 := (∑' n : ℕ, twistedCoefficient χ n * cutoff (t * (1 + δj)) (t * δsj) n) - ∑ n ∈ range (⌊t * (1 + δj)⌋₊ + 1), twistedCoefficient χ n
  set A2 := (∑' n : ℕ, twistedCoefficient χ n * cutoff t (t * δsj) n) - ∑ n ∈ range (⌊t⌋₊ + 1), twistedCoefficient χ n
  set A3 := (∑ n ∈ range (⌊t * (1 + δj)⌋₊ + 1), twistedCoefficient χ n) - (∑ n ∈ range (⌊t⌋₊ + 1), twistedCoefficient χ n) - ∑ n ∈ F_sharp, twistedCoefficient χ n
  set A4 := (∑ _n ∈ F_sharp, principalFlag χ) - principalFlag χ * (t : ℂ) * (δj : ℂ)
  rw [show (∑ n ∈ F_sharp, twistedCoefficient χ n) - (∑ _n ∈ F_sharp, principalFlag χ) -
      ((∑' n : ℕ, twistedCoefficient χ n * cutoff (t * (1 + δj)) (t * δsj) n) -
        (∑' n : ℕ, twistedCoefficient χ n * cutoff t (t * δsj) n) - principalFlag χ * (t : ℂ) * (δj : ℂ)) =
      (A2 - A1) - A3 - A4 by dsimp [A1, A2, A3, A4]; ring]
  have htri : ‖(A2 - A1) - A3 - A4‖ ≤ ‖A2‖ + ‖A1‖ + ‖A3‖ + ‖A4‖ := by
    have h1 := norm_sub_le ((A2 - A1) - A3) A4
    have h2 := norm_sub_le (A2 - A1) A3
    have h3 := norm_sub_le A2 A1
    linarith
  rw [← hsharp_sub] at htail_bd
  have hHK : 0 ≤ H1 / (K : ℝ) := by positivity
  have h12 : H1 / (2 * (K : ℝ)) = (1 / 2) * (H1 / (K : ℝ)) := by ring
  nlinarith only [htri, hc1, hc2, htail_bd, hmain_diff, htds_le, hL4, hHK, h12]


lemma log_rpow_le_rpow_threshold {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ X' : ℝ, X0 ≤ X' → (Real.log X') ^ p ≤ X' ^ c := by
  set α : ℝ := c / (2 * p); set M : ℝ := (1 / α) ^ p
  have hα : 0 < α := by positivity
  have hM : 0 < M := by positivity
  refine ⟨max 100 (M ^ (2 / c)), le_max_left _ _, fun X' hX' => ?_⟩
  have hX'100 : 100 ≤ X' := le_trans (le_max_left _ _) hX'
  have hX'pos : 0 < X' := by linarith
  have hlog : Real.log X' ≤ (1 / α) * X' ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX'pos α); rw [Real.log_rpow hX'pos] at h1
    exact (show Real.log X' = (1 / α) * (α * Real.log X') by field_simp [hα.ne']).le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hpow : (Real.log X') ^ p ≤ M * X' ^ (c / 2) :=
    calc (Real.log X') ^ p ≤ ((1 / α) * X' ^ α) ^ p := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog hp.le
      _ = M * (X' ^ α) ^ p := Real.mul_rpow (by positivity) (by positivity)
      _ = M * X' ^ (c / 2) := by rw [← Real.rpow_mul hX'pos.le]; congr 2; dsimp [α]; field_simp [hp.ne']
  have hMle : M ≤ X' ^ (c / 2) := by
    have hM1 : M = (M ^ (2 / c)) ^ (c / 2) := by
      rw [← Real.rpow_mul hM.le, (show (2 / c) * (c / 2) = 1 by field_simp [hc.ne']), Real.rpow_one]
    rw [hM1]
    exact Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hX') (by positivity)
  calc (Real.log X') ^ p ≤ X' ^ (c / 2) * X' ^ (c / 2) := hpow.trans (mul_le_mul_of_nonneg_right hMle (by positivity))
    _ = X' ^ c := by rw [← Real.rpow_add hX'pos]; congr 1; ring


lemma norm_sq_le_two_sub_add (x y : ℂ) : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x - y‖ - ‖y‖)]


lemma char_error_single_bound
    {C_V : ℝ} (hCV : 0 < C_V)
    (hVar : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X' δ δs : ℝ),
      100 ≤ X' → 0 < δ → δ ≤ 1 / 4 → 0 < δs → δs ≤ δ →
      ∫ t in X'..(2 * X'), ‖smoothedDiff χ δ δs t‖ ^ 2 ≤
        C_V * X' ^ 2 * δ * (Real.log X') ^ 2 * (Real.log (4 * (q : ℝ) / δ)) ^ 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X' H H1 : ℝ} {K : ℕ}
    (hX' : 100 ≤ X') (hH_hi : H ≤ X' ^ ((1 : ℝ) / 3))
    (hq_le : (q : ℝ) ≤ Real.sqrt H) (hH1_ge2pi : 2 * Real.pi ≤ H1)
    (hH1_le_X4 : H1 ≤ X' / 4) (hK_ge1 : 1 ≤ K) :
    let I_X : Finset ℕ := Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊
    let L : ℝ := Real.log X'
    ∫ θ in (-(1 / H1))..(1 / H1),
      ‖∑ n ∈ I_X, (twistedCoefficient χ n - principalFlag χ) * eC ((n : ℝ) * θ)‖ ^ 2 ≤
    (2 * Real.pi ^ 2 / H1 ^ 2) *
      (10 * H1 ^ 3 * L ^ 2 + 2304 * X' * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 +
        16 * C_V * (K : ℝ) * X' * H1 * L ^ 4) := by
  intro I_X L
  have hX'pos : 0 < X' := by linarith
  have hH1_pos : 0 < H1 := lt_of_lt_of_le (by positivity) hH1_ge2pi
  have hL4 : 4 < L := lt_of_lt_of_le log_hundred_gt_four (Real.log_le_log (by norm_num) hX')
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine (gallagher_L2_bound I_X _ hH1_ge2pi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let cχ : ℕ → ℂ := fun n => twistedCoefficient χ n - principalFlag χ
  let Aχ : ℝ → ℂ := fun t => ∑ n ∈ I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), cχ n
  have hc_le : ∀ n ∈ I_X, ‖cχ n‖ ≤ 3 * L := fun n hn => by
    have hn_le : (n : ℝ) ≤ 4 * X' :=
      ((show (n : ℝ) ≤ (⌊2 * X'⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))).trans (by linarith)
    have hfl : ‖principalFlag χ‖ ≤ 1 := by unfold principalFlag; split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith [norm_twistedCoefficient_le χ hX' hn_le])
  have hA_supp : ∀ t : ℝ, t ∉ Set.Icc (X' - H1 / 2) (2 * X') → Aχ t = 0 := fun t ht =>
    sum_eq_zero fun n hn => by
      rcases mem_filter.mp hn with ⟨hI, h1, h2⟩
      have hlo : X' < (n : ℝ) := (Nat.floor_lt hX'pos.le).mp (mem_Ioc.mp hI).1
      have hhi : (n : ℝ) ≤ 2 * X' := (show (n : ℝ) ≤ (⌊2 * X'⌋₊ : ℝ) by exact_mod_cast (mem_Ioc.mp hI).2).trans (Nat.floor_le (by positivity))
      exact absurd ⟨by linarith, by linarith⟩ ht
  have hA_pt : ∀ t : ℝ, ‖Aχ t‖ ≤ 3 * H1 * L := fun t => by
    have hcard : ((I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2)).card : ℝ) ≤ H1 := by
      by_cases ht0 : t + H1 / 2 < 0
      · have hemp : I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2) = ∅ := by
          ext n; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨_, _, h2⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [hemp]; simp; linarith
      · push Not at ht0
        have hsub : I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2) ⊆
            Ioc (if 0 ≤ t then ⌊t⌋₊ else 0) ⌊t + H1 / 2⌋₊ := fun n hn => by
          rcases mem_filter.mp hn with ⟨hI, h1, h2⟩; rw [mem_Ioc]; refine ⟨?_, Nat.le_floor h2⟩
          split_ifs with h0
          · exact (Nat.floor_lt h0).mpr h1
          · exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hI).1
        have hc := card_le_card hsub; rw [Nat.card_Ioc] at hc
        split_ifs at hc with h0
        · have hcR : ((I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2)).card : ℝ) ≤ (⌊t + H1 / 2⌋₊ : ℝ) - (⌊t⌋₊ : ℝ) := by
            rw [← Nat.cast_sub (Nat.floor_mono (by linarith))]; exact_mod_cast hc
          linarith [Nat.floor_le ht0, Nat.lt_floor_add_one t, Real.pi_gt_three]
        · push Not at h0
          have hcR : ((I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2)).card : ℝ) ≤ (⌊t + H1 / 2⌋₊ : ℝ) := by
            simpa using (show ((I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2)).card : ℝ) ≤ ((⌊t + H1 / 2⌋₊ - 0 : ℕ) : ℝ) by exact_mod_cast hc)
          linarith [Nat.floor_le ht0]
    calc ‖Aχ t‖ ≤ ∑ n ∈ I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), ‖cχ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2), (3 * L) := sum_le_sum fun n hn => hc_le n (mem_filter.mp hn).1
      _ = ((I_X.filter (fun n : ℕ => t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2)).card : ℝ) * (3 * L) := by simp
      _ ≤ 3 * H1 * L := (mul_le_mul_of_nonneg_right hcard (by linarith)).trans_eq (by ring)
  have hA_meas : AEStronglyMeasurable Aχ volume := by
    have hEq : Aχ = fun t => ∑ n ∈ I_X, cχ n * (Set.Ico ((n : ℝ) - H1 / 2) (n : ℝ)).indicator (fun _ => (1 : ℂ)) t := funext fun t => by
      dsimp [Aχ]; rw [sum_filter]
      exact sum_congr rfl fun n _ => by
        by_cases h : t < (n : ℝ) ∧ (n : ℝ) ≤ t + H1 / 2
        · have hm : t ∈ Set.Ico ((n : ℝ) - H1 / 2) (n : ℝ) := ⟨by linarith [h.2], h.1⟩
          rw [Set.indicator_of_mem hm, mul_one, ite_eq_left h]
        · have hm : t ∉ Set.Ico ((n : ℝ) - H1 / 2) (n : ℝ) := fun hx => h ⟨hx.2, by linarith [hx.1]⟩
          rw [Set.indicator_of_notMem hm, mul_zero, ite_eq_right h]
    rw [hEq]
    exact (integrable_finsetSum I_X fun n _ =>
      ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico).const_mul (cχ n)).aestronglyMeasurable
  have hA2_int_on : ∀ s : Set ℝ, s ⊆ Set.Icc (X' - H1 / 2) (2 * X') → IntegrableOn (fun t => ‖Aχ t‖ ^ 2) s volume := fun s hs =>
    ((integrableOn_const (C := (3 * H1 * L) ^ 2) (hs := measure_Icc_lt_top.ne)).mono_set hs).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hA_meas.norm).restrict
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hA_pt t) 2)
  have hfull_eq : ∫ t : ℝ, ‖Aχ t‖ ^ 2 = ∫ t in Set.Icc (X' - H1 / 2) (2 * X'), ‖Aχ t‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Icc]; congr 1; funext t
    by_cases ht : t ∈ Set.Icc (X' - H1 / 2) (2 * X')
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hA_supp t ht, norm_zero, zero_pow (by norm_num)]
  rw [hfull_eq]
  have hu3 : Set.Ico (X' - H1 / 2) X' ∪ Set.Icc X' (2 * X' - H1 / 2) ∪ Set.Ioc (2 * X' - H1 / 2) (2 * X') = Set.Icc (X' - H1 / 2) (2 * X') := by
    ext t; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge t X' with h3 | h3
      · exact Or.inl (Or.inl ⟨h1, h3⟩)
      rcases le_or_gt t (2 * X' - H1 / 2) with h4 | h4
      · exact Or.inl (Or.inr ⟨h3, h4⟩)
      · exact Or.inr ⟨h4, h2⟩
  have hd1 : Disjoint (Set.Ico (X' - H1 / 2) X' ∪ Set.Icc X' (2 * X' - H1 / 2)) (Set.Ioc (2 * X' - H1 / 2) (2 * X')) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with h | h <;> linarith [h.2, h2.1]
  have hd2 : Disjoint (Set.Ico (X' - H1 / 2) X') (Set.Icc X' (2 * X' - H1 / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  rw [← hu3, setIntegral_union hd1 measurableSet_Ioc
      (hA2_int_on _ fun _ ht => by rcases ht with h | h <;> constructor <;> linarith [h.1, h.2])
      (hA2_int_on _ fun _ ht => ⟨by linarith [ht.1], ht.2⟩),
    setIntegral_union hd2 measurableSet_Icc
      (hA2_int_on _ fun _ ht => ⟨ht.1, by linarith [ht.2]⟩)
      (hA2_int_on _ fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  have hbd_strip : ∀ a b : ℝ, a ≤ b → b - a = H1 / 2 → Set.Icc a b ⊆ Set.Icc (X' - H1 / 2) (2 * X') →
      ∀ s : Set ℝ, s ⊆ Set.Icc a b → MeasurableSet s → ∫ t in s, ‖Aχ t‖ ^ 2 ≤ 5 * H1 ^ 3 * L ^ 2 := fun a b hab hlen hsub1 s hs hsm =>
    calc ∫ t in s, ‖Aχ t‖ ^ 2 ≤ ∫ _t in s, (3 * H1 * L) ^ 2 :=
          setIntegral_mono_on (hA2_int_on s (hs.trans hsub1)) (integrableOn_const (hs := ((measure_mono hs).trans_lt measure_Icc_lt_top).ne))
            hsm fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hA_pt t) 2
      _ ≤ ∫ _t in Set.Icc a b, (3 * H1 * L) ^ 2 :=
          setIntegral_mono_set (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs)
      _ = (9 / 2) * H1 ^ 3 * L ^ 2 := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab, hlen]; ring
      _ ≤ 5 * H1 ^ 3 * L ^ 2 := by nlinarith only [sq_nonneg L, pow_pos hH1_pos 3]
  have hleft_le := hbd_strip (X' - H1 / 2) X' (by linarith) (by ring) (fun _ ht => ⟨ht.1, by linarith [ht.2]⟩) _ Set.Ico_subset_Icc_self measurableSet_Ico
  have hright_le := hbd_strip (2 * X' - H1 / 2) (2 * X') (by linarith) (by ring) (fun _ ht => ⟨by linarith [ht.1], ht.2⟩) _ Set.Ioc_subset_Icc_self measurableSet_Ioc
  let Jset : Fin K → Set ℝ := fun j => Set.Icc (X' + (j : ℝ) * (X' / (K : ℝ))) (X' + ((j : ℝ) + 1) * (X' / (K : ℝ))) ∩ Set.Icc X' (2 * X' - H1 / 2)
  have hcover : Set.Icc X' (2 * X' - H1 / 2) ⊆ ⋃ j ∈ (univ : Finset (Fin K)), Jset j := fun t ht => by
    set idx := min (K - 1) ⌊(t - X') * (K : ℝ) / X'⌋₊
    refine Set.mem_biUnion (mem_univ ⟨idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)⟩) ⟨⟨?_, ?_⟩, ht⟩
    · have h1 : (idx : ℝ) ≤ (t - X') * (K : ℝ) / X' :=
        (show (idx : ℝ) ≤ (⌊(t - X') * (K : ℝ) / X'⌋₊ : ℝ) by exact_mod_cast Nat.min_le_right _ _).trans
          (Nat.floor_le (div_nonneg (mul_nonneg (by linarith [ht.1]) hKpos.le) hX'pos.le))
      have h2 : (idx : ℝ) * (X' / (K : ℝ)) ≤ t - X' :=
        (mul_le_mul_of_nonneg_right h1 (div_nonneg hX'pos.le hKpos.le)).trans_eq (by field_simp [hX'pos.ne', hKpos.ne'])
      linarith
    · by_cases hm : ⌊(t - X') * (K : ℝ) / X'⌋₊ ≤ K - 1
      · have h1 : (t - X') * (K : ℝ) / X' < (idx : ℝ) + 1 := by dsimp [idx]; rw [Nat.min_eq_right hm]; exact Nat.lt_floor_add_one _
        have h2 := mul_lt_mul_of_pos_right h1 (div_pos hX'pos hKpos)
        have h3 : (t - X') * (K : ℝ) / X' * (X' / (K : ℝ)) = t - X' := by field_simp [hX'pos.ne', hKpos.ne']
        linarith
      · have : ((idx : ℝ) + 1) * (X' / (K : ℝ)) = X' := by dsimp [idx]; rw [Nat.min_eq_left (by omega), Nat.cast_sub hK_ge1, Nat.cast_one]; field_simp [hKpos.ne']; ring
        linarith [ht.2]
  have hsub_union : ∫ t in Set.Icc X' (2 * X' - H1 / 2), ‖Aχ t‖ ^ 2 ≤ ∑ j : Fin K, ∫ t in Jset j, ‖Aχ t‖ ^ 2 :=
    (setIntegral_mono_set (integrableOn_finset_iUnion.mpr fun _ _ => hA2_int_on _ (Set.inter_subset_right.trans fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hcover)).trans
      (setIntegral_finset_biUnion_le univ Jset (fun t => ‖Aχ t‖ ^ 2) (fun _ => sq_nonneg _)
        (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)
        (fun _ _ => hA2_int_on _ (Set.inter_subset_right.trans fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
  have hpiece : ∀ j : Fin K, ∫ t in Jset j, ‖Aχ t‖ ^ 2 ≤
      2304 * (X' / (K : ℝ)) * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 16 * C_V * X' * H1 * L ^ 4 := fun j => by
    set tj : ℝ := X' + (j : ℝ) * (X' / (K : ℝ)); set δj : ℝ := (H1 / 2) / tj; set δsj : ℝ := δj / (K : ℝ)
    have htj_ge : X' ≤ tj := by dsimp [tj]; linarith [show 0 ≤ (j : ℝ) * (X' / (K : ℝ)) by positivity]
    have htj_le : tj ≤ 2 * X' := by
      have h1 : (j : ℝ) * (X' / (K : ℝ)) ≤ X' :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by positivity)).trans_eq (mul_div_cancel₀ X' hKpos.ne')
      dsimp [tj]; linarith
    have hδj_pos : 0 < δj := by dsimp [δj]; positivity
    have hδj_le4 : δj ≤ 1 / 4 := by dsimp [δj]; rw [div_le_iff₀ (by linarith)]; linarith
    have hδsj_pos : 0 < δsj := by dsimp [δsj]; positivity
    have hδsj_le : δsj ≤ δj := div_le_self hδj_pos.le (by exact_mod_cast hK_ge1)
    have hsm_int_on : IntegrableOn (fun t => ‖smoothedDiff χ δj δsj t‖ ^ 2) (Set.Icc X' (2 * X')) volume :=
      (smoothedDiff_sq_continuousOn χ hX' hδj_pos hδj_le4 hδsj_pos hδsj_le).integrableOn_Icc
    have hJ_sub_X : Jset j ⊆ Set.Icc X' (2 * X') := Set.inter_subset_right.trans fun _ ht => ⟨ht.1, by linarith [ht.2]⟩
    have hpt_sq : ∀ t ∈ Jset j, ‖Aχ t‖ ^ 2 ≤ 2304 * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 2 * ‖smoothedDiff χ δj δsj t‖ ^ 2 := fun t ht => by
      have hcomp := short_interval_compare_smoothedDiff χ hX' (by linarith [Real.pi_gt_three]) hH1_le_X4 hK_ge1 j ht.1.1 ht.1.2 ht.2.2
      have h1 := norm_sq_le_two_sub_add (Aχ t) (smoothedDiff χ δj δsj t)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
      have h3 : (H1 / (K : ℝ) + 1) ^ 2 ≤ 2 * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) := by
        rw [← div_pow]; nlinarith only [sq_nonneg (H1 / (K : ℝ) - 1)]
      have h4 : 2 * (24 * (H1 / (K : ℝ) + 1) * L) ^ 2 = 1152 * (H1 / (K : ℝ) + 1) ^ 2 * L ^ 2 := by ring
      nlinarith only [h1, h2, h3, h4, sq_nonneg L]
    have hJ_vol : volume.real (Jset j) ≤ X' / (K : ℝ) :=
      (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq
        (by rw [Real.volume_real_Icc_of_le (by linarith [show 0 ≤ X' / (K : ℝ) by positivity])]; ring)
    have hvar_bd : ∫ t in Jset j, ‖smoothedDiff χ δj δsj t‖ ^ 2 ≤ 8 * C_V * X' * H1 * L ^ 4 := by
      have hδ_le : δj ≤ H1 / (2 * X') := by dsimp [δj]; rw [div_div]; exact div_le_div_of_nonneg_left hH1_pos.le (by positivity) (by linarith)
      have hlog_le : Real.log (4 * (q : ℝ) / δj) ≤ 4 * L := by
        have hqX : (q : ℝ) ≤ X' := hq_le.trans (Real.sqrt_le_iff.mpr ⟨hX'pos.le, by
          have := Real.rpow_le_rpow_of_exponent_le (x := X') (by linarith) (by norm_num : (1 : ℝ) / 3 ≤ 2)
          norm_cast at this; linarith⟩)
        have harg : 4 * (q : ℝ) / δj ≤ X' ^ 4 := by
          rw [show 4 * (q : ℝ) / δj = 8 * (q : ℝ) * tj / H1 by dsimp [δj]; field_simp [hH1_pos.ne', (by linarith : tj ≠ 0)]; ring]
          have hnum : 8 * (q : ℝ) * tj / H1 ≤ 16 * X' ^ 2 := (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans (by nlinarith only [hqX, htj_le, hX'pos])
          have : 16 * X' ^ 2 ≤ X' ^ 4 := (mul_le_mul_of_nonneg_right (by nlinarith only [hX'] : 16 ≤ X' ^ 2) (sq_nonneg _)).trans_eq (by ring)
          linarith
        have h4 := Real.log_le_log (by positivity) harg; rwa [Real.log_pow] at h4
      have hlog_nn : 0 ≤ Real.log (4 * (q : ℝ) / δj) :=
        Real.log_nonneg (by rw [le_div_iff₀ hδj_pos]; nlinarith only [show (1 : ℝ) ≤ q by exact_mod_cast hq_pos, hδj_le4, hδj_pos])
      calc ∫ t in Jset j, ‖smoothedDiff χ δj δsj t‖ ^ 2
          ≤ ∫ t in Set.Icc X' (2 * X'), ‖smoothedDiff χ δj δsj t‖ ^ 2 :=
            setIntegral_mono_set hsm_int_on (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hJ_sub_X)
        _ = ∫ t in X'..(2 * X'), ‖smoothedDiff χ δj δsj t‖ ^ 2 := by rw [intervalIntegral.integral_of_le (by linarith)]; exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
        _ ≤ C_V * X' ^ 2 * δj * L ^ 2 * (Real.log (4 * (q : ℝ) / δj)) ^ 2 := hVar q χ X' δj δsj hX' hδj_pos hδj_le4 hδsj_pos hδsj_le
        _ ≤ C_V * X' ^ 2 * (H1 / (2 * X')) * L ^ 2 * (4 * L) ^ 2 := by gcongr
        _ = 8 * C_V * X' * H1 * L ^ 4 := by field_simp [hX'pos.ne']; ring
    have hc_int : IntegrableOn (fun _ => 2304 * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2) (Jset j) volume :=
      integrableOn_const (hs := ((measure_mono hJ_sub_X).trans_lt measure_Icc_lt_top).ne)
    calc ∫ t in Jset j, ‖Aχ t‖ ^ 2
        ≤ ∫ t in Jset j, (2304 * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 2 * ‖smoothedDiff χ δj δsj t‖ ^ 2) :=
          setIntegral_mono_on (hA2_int_on _ (hJ_sub_X.trans fun _ ht => ⟨by linarith [ht.1], ht.2⟩))
            (hc_int.add ((hsm_int_on.mono_set hJ_sub_X).const_mul 2)) (measurableSet_Icc.inter measurableSet_Icc) hpt_sq
      _ = volume.real (Jset j) * (2304 * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2) + 2 * ∫ t in Jset j, ‖smoothedDiff χ δj δsj t‖ ^ 2 := by
          rw [integral_add hc_int ((hsm_int_on.mono_set hJ_sub_X).const_mul 2), setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ 2304 * (X' / (K : ℝ)) * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 16 * C_V * X' * H1 * L ^ 4 :=
          (add_le_add (mul_le_mul_of_nonneg_right hJ_vol (by positivity)) (mul_le_mul_of_nonneg_left hvar_bd (by norm_num))).trans_eq (by ring)
  have hinterior_le : ∫ t in Set.Icc X' (2 * X' - H1 / 2), ‖Aχ t‖ ^ 2 ≤
      2304 * X' * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 16 * C_V * (K : ℝ) * X' * H1 * L ^ 4 :=
    calc ∫ t in Set.Icc X' (2 * X' - H1 / 2), ‖Aχ t‖ ^ 2
        ≤ ∑ _j : Fin K, (2304 * (X' / (K : ℝ)) * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 16 * C_V * X' * H1 * L ^ 4) :=
          hsub_union.trans (sum_le_sum fun j _ => hpiece j)
      _ = 2304 * X' * (H1 ^ 2 / (K : ℝ) ^ 2 + 1) * L ^ 2 + 16 * C_V * (K : ℝ) * X' * H1 * L ^ 4 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hKpos.ne']
  linarith

end
end SMA
end KcAAS
